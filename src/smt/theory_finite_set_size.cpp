
/*++
Copyright (c) 2025 Microsoft Corporation

Module Name:

    theory_finite_set_size.cpp

Abstract:

    Theory solver for finite sets.
    Implements axiom schemas for finite set operations.

--*/

#include "smt/theory_finite_set.h"
#include "smt/theory_finite_set_size.h"
#include "smt/smt_context.h"
#include "smt/smt_model_generator.h"
#include "smt/smt_arith_value.h"
#include "ast/ast_pp.h"

namespace smt {

    theory_finite_set_size::theory_finite_set_size(theory_finite_set& th): 
        m(th.m), ctx(th.ctx), th(th), u(m), bs(m), m_assumption(m), m_slacks(m), m_all_slacks(m), m_pinned(m) {}

    void theory_finite_set_size::add_set_size(func_decl* f) {
        if (!m_set_size_decls.contains(f)) {
            m_set_size_decls.push_back(f);
            ctx.push_trail(push_back_trail(m_set_size_decls));
        }
    }

    void theory_finite_set_size::reset_solver() {
        m_solver = nullptr;
        m_solver_ran = false;
        n2b.reset();
        m_assumptions.reset();
        bs.reset();
        m_slacks.reset();
        m_slack_members.reset();
        m_slack_singletons.reset();
        m_size_eq_lits.reset();
        m_core_lits.reset();
        m_num_eqs = 0;
        m_num_diseqs = 0;
        m_pinned.reset();
        m_unique_values.reset();
    }

    void theory_finite_set_size::push_clear_solver() {
        struct clear_solver : public trail {
            theory_finite_set_size &s;
        public:
            clear_solver(theory_finite_set_size &s) : s(s) {}
            void undo() override {
                s.reset_solver();
            }
        };
        ctx.push_trail(clear_solver(*this));
    }

    void theory_finite_set_size::add_at_most_one(expr_ref_vector const& lits) {
        unsigned sz = lits.size();
        if (sz <= 1)
            return;
        if (sz <= 4) {
            for (unsigned i = 0; i < sz; ++i)
                for (unsigned j = i + 1; j < sz; ++j)
                    m_solver->assert_expr(m.mk_not(m.mk_and(lits[i], lits[j])));
            return;
        }
        expr* prev = lits[0];
        for (unsigned i = 1; i < sz; ++i) {
            m_solver->assert_expr(m.mk_not(m.mk_and(prev, lits[i])));
            if (i + 1 < sz) {
                expr* cur = m.mk_fresh_const("amo", m.mk_bool_sort());
                bs.push_back(cur);
                m_solver->assert_expr(m.mk_implies(prev, cur));
                m_solver->assert_expr(m.mk_implies(lits[i], cur));
                prev = cur;
            }
        }
    }

    void theory_finite_set_size::initialize_solver() {
        push_clear_solver();
        m_solver = alloc(context, m, ctx.get_fparams(), ctx.get_params());
        // collect all expressons that use cardinality constraints
        // collect cone of influence of sets terminals used in cardinality constraints
        // for every visited uninterpreted set variable add a Boolean variable
        // for every visited set expression add definitions as constraints to m_cardinality solver
        // introduce fresh variables for set membership constraints
        // assume that distinct enodes in set memberships produce different sets
        // assert added disequalities
        // assert equalities based on union-find equalities
        // assert set membership constraints by in

        enode_vector ns;
        collect_subexpressions(ns);

        //
        // we now got all subexpressions from equalities, disequalities, set.in
        //        
        // associate a Boolean variable with every set enode
        for (auto n : ns) {
            std::ostringstream strm;
            strm << "|" << enode_pp(n, ctx) << "|";
            symbol name = symbol(strm.str());
            expr_ref b(m.mk_const(name, m.mk_bool_sort()), m);
            bs.push_back(b);
            n2b.insert(n, b);
            TRACE(finite_set, tout << "assoc " << name << " to " << enode_pp(n, ctx) << " " << enode_pp(n->get_root(), ctx) << "\n";);
        }

        add_def_axioms(ns);  
        // b_{s u t} <-> b_{s} or b_{t}, 
        // b_{s n t} <-> b_{s} and b_{t}, 
        // b_{s\t}   <-> b_{s} and not b_{t}
        add_singleton_axioms(ns);  // (set.in x s) -> b_{x} => b_s          - for occurrences of (set.in x s)
        add_diseq_axioms(ns);      // s = t or |s\t| > 0 or |t\s| > 0       - for disqualities
        add_eq_axioms(ns);         // s = t -> b_{s} <=> b_{t}              - for equalities
        m_num_eqs = th.m_eqs.size();
        m_num_diseqs = th.m_diseqs.size();

        TRACE(finite_set, display(tout));
    }

    /**
    * For every (supported) set expression ensure associated Boolean expressions follow semantics
    */
    void theory_finite_set_size::add_def_axioms(enode_vector const& ns) {
        arith_util a(m);
        obj_map<sort, unsigned> sort_to_idx;
        vector<enode_vector> singletons_by_sort;
        for (auto n : ns) {
            expr *e = n->get_expr();
            if (u.is_empty(e)) {
                m_solver->assert_expr(m.mk_not(n2b[n]));
            }
            else if (u.is_singleton(e)) {
                // Ensure every singleton in the cone of influence has |{x}| = 1
                // so its region slacks sum to 1.
                expr_ref lhs(u.mk_size(e), m);
                expr_ref rhs(a.mk_int(1), m);
                auto l = th.mk_literal(m.mk_eq(lhs, rhs));
                ctx.mk_th_axiom(th.get_id(), l);

                sort* s = e->get_sort();
                unsigned idx = 0;
                if (!sort_to_idx.find(s, idx)) {
                    idx = singletons_by_sort.size();
                    sort_to_idx.insert(s, idx);
                    singletons_by_sort.push_back(enode_vector());
                }
                singletons_by_sort[idx].push_back(n);
            }
            else if (u.is_union(e)) {
                auto a = n2b[n->get_arg(0)];
                auto b = n2b[n->get_arg(1)];
                m_solver->assert_expr(m.mk_iff(n2b[n], m.mk_or(a, b)));
            }
            else if (u.is_intersect(e)) {
                auto a = n2b[n->get_arg(0)];
                auto b = n2b[n->get_arg(1)];
                m_solver->assert_expr(m.mk_iff(n2b[n], m.mk_and(a, b)));
            }
            else if (u.is_difference(e)) {
                auto a = n2b[n->get_arg(0)];
                auto not_b = m.mk_not(n2b[n->get_arg(1)]);
                m_solver->assert_expr(m.mk_iff(n2b[n], m.mk_and(a, not_b)));
            }
        }

        // Distinct elements cannot occupy the same Venn region.
        // Group distinct singletons by set equivalence class:
        // - Unique value singletons of the same sort form a pairwise-distinct
        //   clique encoded with an O(k) at-most-one constraint.
        // - Other singleton pairs with distinct element roots are excluded
        //   unconditionally if syntactically distinct, or under a tracked
        //   elem_diseq assumption if already known disequal in ctx. Unknown
        //   symbolic pairs are checked lazily in final_check() if they share
        //   a positive-slack region.
        for (auto const& singletons : singletons_by_sort) {
            if (singletons.size() <= 1)
                continue;
            obj_map<enode, enode*> root_to_rep;
            enode_vector roots;
            for (auto n : singletons) {
                enode* r = n->get_root();
                enode* prev = nullptr;
                if (!root_to_rep.find(r, prev)) {
                    root_to_rep.insert(r, n);
                    roots.push_back(r);
                }
                else if (!m.is_unique_value(prev->get_arg(0)->get_expr()) &&
                         m.is_unique_value(n->get_arg(0)->get_expr())) {
                    root_to_rep.insert(r, n);
                }
            }
            enode_vector unique_vals, others;
            expr_ref_vector uv_lits(m);
            for (auto r : roots) {
                enode* rep = root_to_rep[r];
                if (m.is_unique_value(rep->get_arg(0)->get_expr())) {
                    unique_vals.push_back(rep);
                    uv_lits.push_back(n2b[rep]);
                }
                else {
                    others.push_back(rep);
                }
            }
            add_at_most_one(uv_lits);

            auto add_pair_exclusion = [&](enode* n1, enode* n2) {
                enode* a1 = n1->get_arg(0);
                enode* a2 = n2->get_arg(0);
                if (a1->get_root() == a2->get_root())
                    return;
                expr* e1 = a1->get_expr();
                expr* e2 = a2->get_expr();
                expr* excl = m.mk_not(m.mk_and(n2b[n1], n2b[n2]));
                if (m.are_distinct(e1, e2)) {
                    m_solver->assert_expr(excl);
                }
                else if (ctx.is_diseq(a1, a2)) {
                    std::ostringstream strm;
                    strm << "|" << enode_pp(a1, ctx) << " != " << enode_pp(a2, ctx) << "|";
                    expr* t = m.mk_const(symbol(strm.str()), m.mk_bool_sort());
                    bs.push_back(t);
                    m_assumptions.insert(t, elem_diseq{e1, e2});
                    m_solver->assert_expr(m.mk_implies(t, excl));
                }
            };
            for (unsigned i = 0; i < others.size(); ++i) {
                for (unsigned j = 0; j < unique_vals.size(); ++j)
                    add_pair_exclusion(others[i], unique_vals[j]);
                for (unsigned j = 0; j < i; ++j)
                    add_pair_exclusion(others[i], others[j]);
            }
        }
    }

    enode* theory_finite_set_size::mk_singleton(enode* n) {
        expr_ref s(u.mk_singleton(n->get_expr()), m);
        ctx.ensure_internalized(s);
        ctx.mark_as_relevant(s.get());
        return ctx.get_enode(s);
    }

    enode* theory_finite_set_size::mk_diff(enode* a, enode* b) {
        expr_ref d(u.mk_difference(a->get_expr(), b->get_expr()), m);
        ctx.ensure_internalized(d);
        ctx.mark_as_relevant(d.get());
        return ctx.get_enode(d);
    }

    /**
     * For every set membership (set.in x s) track propositional 
     * (set.in x S) => b_{x} => b_S
     * ~(set.in x S) => b_{x} => not b_S
     * 
     * Constrain singletons with cardinality constraints:
     * |{x}| = 1
     */

    void theory_finite_set_size::add_singleton_axioms(enode_vector const &ns) {
        for (auto n : ns) {
            for (auto p : enode::parents(n)) {
                if (!u.is_in(p->get_expr()))
                    continue;
                if (!ctx.is_relevant(p))
                    continue;
                auto v = ctx.get_assignment(p);
                if (v == l_undef)
                    continue;
                auto e = p->get_arg(0)->get_root();
                TRACE(finite_set, tout << "singleton axiom for " << enode_pp(e, ctx) << " in " << enode_pp(p, ctx) 
                      << " is " << v << "\n";);
                auto s = mk_singleton(e);
                SASSERT(n2b.contains(p->get_arg(1)));
                SASSERT(n2b.contains(s));
                auto X = n2b[s];
                auto S = n2b[p->get_arg(1)];
                if (v == l_false)
                    S = m.mk_not(S);
                auto is_in = m.mk_implies(X, S);
                in lit(p, v == l_true);
                std::ostringstream strm;
                strm << "|" << (v == l_false ? "~":"") << enode_pp(p, ctx) << "|";
                symbol name = symbol(strm.str());
                expr* t = m.mk_const(name, m.mk_bool_sort());
                bs.push_back(t);
                m_assumptions.insert(t, lit);
                m_solver->assert_expr(m.mk_implies(t, is_in));
            }
        }
    }

    /**
    * For every asserted equality ensure equivalence
    */
    void theory_finite_set_size::add_eq_axioms(enode_vector const &ns) {
        for (auto [a, b] : th.m_eqs) {
            auto x = th.get_enode(a);
            auto y = th.get_enode(b);
            if (n2b.contains(x) && n2b.contains(y)) {
                eq e = {a, b};
                std::ostringstream strm;
                strm << "|" << enode_pp(x, ctx) << " == " << enode_pp(y, ctx) << "|";
                symbol name = symbol(strm.str());
                auto t = m.mk_const(name, m.mk_bool_sort());
                bs.push_back(t);
                m_assumptions.insert(t, e);
                m_solver->assert_expr(m.mk_implies(t, m.mk_iff(n2b[x], n2b[y])));
            }
        }
    }

    /*
    * For every disequality include the assertions x = y or |x\y| >= 1 or |y\z| >= 1
    * The expressions x\y and y\x are created when ns is created.
    */
    void theory_finite_set_size::add_diseq_axioms(enode_vector const &ns) {
        for (auto [a, b] : th.m_diseqs) {
            auto x = th.get_enode(a);
            auto y = th.get_enode(b);
            if (n2b.contains(x) && n2b.contains(y)) {
                arith_util a(m);
                auto d1 = mk_diff(x, y);
                auto d2 = mk_diff(y, x);
                expr_ref sz1(u.mk_size(d1->get_expr()), m);
                expr_ref sz2(u.mk_size(d2->get_expr()), m);
                literal l_eq = th.mk_literal(m.mk_eq(x->get_expr(), y->get_expr()));
                literal l1 = th.mk_literal(a.mk_ge(sz1, a.mk_int(1)));
                literal l2 = th.mk_literal(a.mk_ge(sz2, a.mk_int(1)));
                ctx.mk_th_axiom(th.get_id(), l_eq, l1, l2);
            }
        }
    }

    /**
    * Walk the cone of influence of expresions that depend on ns
    */
    void theory_finite_set_size::collect_subexpressions(enode_vector &ns) {
        // initialize disequality watch list
        u_map<unsigned_vector> v2diseqs, v2eqs;
        for (auto [a, b] : th.m_diseqs) {
            v2diseqs.insert_if_not_there(a, unsigned_vector()).push_back(b);
            v2diseqs.insert_if_not_there(b, unsigned_vector()).push_back(a);
        }
        for (auto [a, b] : th.m_eqs) {
            v2eqs.insert_if_not_there(a, unsigned_vector()).push_back(b);
            v2eqs.insert_if_not_there(b, unsigned_vector()).push_back(a);
        }

        auto add_expression = [&](enode *e) {
            if (!ctx.is_relevant(e))
                return;
            if (e->is_marked())
                return;
            e->set_mark();
            ns.push_back(e);
        };

        auto is_setop = [&](enode *n) {
            auto e = n->get_expr();
            return u.is_union(e) || u.is_intersect(e) || u.is_difference(e);
        };

        for (auto f : m_set_size_decls) {
            for (auto n : ctx.enodes_of(f)) {
                SASSERT(u.is_size(n->get_expr()));
                add_expression(n->get_arg(0));
            }
        }
        for (unsigned i = 0; i < ns.size(); ++i) {
            auto n = ns[i];
            // add children under set operations
            if (is_setop(n))
                for (auto arg : enode::args(n))
                    add_expression(arg);
            // add parents that are operations and use n
            for (auto p : enode::parents(n))
                if (is_setop(p) && any_of(enode::args(p), [n](auto a) { return a == n; }))
                    add_expression(p);
            // add equalities and disequalities
            auto v = th.get_th_var(n);
            if (v2eqs.contains(v)) {
                auto const &other = v2eqs[v];
                for (auto w : other)
                    add_expression(th.get_enode(w));
            }
            if (v2diseqs.contains(v)) {
                auto const &other = v2diseqs[v];
                for (auto w : other) {
                    auto n2 = th.get_enode(w);
                    add_expression(n2);
                    auto D1 = mk_diff(n, n2);
                    auto D2 = mk_diff(n2, n);
                    ctx.mark_as_relevant(D1->get_expr());
                    ctx.mark_as_relevant(D2->get_expr());
                    add_expression(D1);
                    add_expression(D2);
                }
            }
            for (auto p : enode::parents(n)) {
                if (!u.is_in(p->get_expr()))
                    continue;
                if (!ctx.is_relevant(p))
                    continue;
                auto x = p->get_arg(0)->get_root();
                auto X = mk_singleton(x);
                ctx.mark_as_relevant(X->get_expr());
                add_expression(X);
            }
        }
        for (auto n : ns)
            n->unset_mark();
    }
    

    /**
    * 1. Base implementation:
    *    Enumerate all satisfying assignments to m_solver for atoms based on |s|
    *    Extract Core from enumeration
    *    Assert Core => |s_i| = sum_ij n_ij for each |s_i| cardinality expression
    *    NB. Soundness of using Core has not been rigorously established.   
    * 2. We can check with theory_lra if slack_sums constraints are linear
    *    feasible. If they are we can possibly terminate by extracting a model
    *    If they are infeasible, temporarily strengthen m_solver using the negation of unsat core
    *    that comes from infeasible slack propositions. Then the next model releaxes at least one
    *    slack variable that is part of the infeasible subset.
    */
    lbool theory_finite_set_size::run_solver() {
        expr_ref_vector asms(m);
        for (auto [k, v] : m_assumptions)
            asms.push_back(k);

        m_slacks.reset();
        m_slack_members.reset();
        m_slack_singletons.reset();
        m_size_eq_lits.reset();
        m_core_lits.reset();
        expr_ref_vector slack_exprs(m);
        obj_map<expr, expr *> slack_sums;
        arith_util a(m);
        expr_ref z(a.mk_int(0), m);
        enode_vector size_nodes;
        for (auto f : m_set_size_decls) {
            for (auto n : ctx.enodes_of(f)) {
                if (n2b.contains(n->get_arg(0)) && !slack_sums.contains(n->get_expr())) {
                    slack_sums.insert(n->get_expr(), z);
                    size_nodes.push_back(n);
                }
            }
        }
        std::sort(size_nodes.begin(), size_nodes.end(),
                  [](enode* x, enode* y) { return x->get_expr()->get_id() < y->get_expr()->get_id(); });

        auto extract_core_lits = [&](literal_vector& lits) {
            for (auto c : m_solver->unsat_core()) {
                tracking_literal exp;
                if (!m_assumptions.find(c, exp))
                    continue;
                if (std::holds_alternative<eq>(exp)) {
                    auto [a, b] = std::get<eq>(exp);
                    expr_ref eq(m.mk_eq(th.get_expr(a), th.get_expr(b)), m);
                    lits.push_back(~th.mk_literal(eq));
                }
                else if (std::holds_alternative<diseq>(exp)) {
                    auto [a, b] = std::get<diseq>(exp);
                    expr_ref eq(m.mk_eq(th.get_expr(a), th.get_expr(b)), m);
                    lits.push_back(th.mk_literal(eq));
                }
                else if (std::holds_alternative<in>(exp)) {
                    auto [n, is_pos] = std::get<in>(exp);
                    auto lit = th.mk_literal(n->get_expr());
                    lits.push_back(is_pos ? ~lit : lit);
                }
                else if (std::holds_alternative<elem_diseq>(exp)) {
                    auto [x, y] = std::get<elem_diseq>(exp);
                    expr_ref eq(m.mk_eq(x, y), m);
                    lits.push_back(th.mk_literal(eq));
                }
            }
        };

        // Fast slack-free checks for violated emptiness (|S_i| > 0 when S_i = empty)
        // and subset monotonicity (|S_i| > |S_j| when S_i subseteq S_j). These
        // produce minimal cores without mixing in unrelated membership assumptions.
        arith_value av(m);
        av.init(&ctx);
        vector<rational> size_vals(size_nodes.size());
        bool_vector has_val(size_nodes.size(), false);
        for (unsigned i = 0; i < size_nodes.size(); ++i)
            has_val[i] = av.get_value_equiv(size_nodes[i]->get_expr(), size_vals[i]);

        auto add_th_lemma = [&](literal_vector& lemma) {
            justification* js = nullptr;
            if (m.proofs_enabled())
                js = alloc(theory_lemma_justification, th.get_id(), ctx, lemma.size(), lemma.data());
            ctx.mk_clause(lemma.size(), lemma.data(), js, CLS_TH_LEMMA, nullptr);
        };

        bool emitted_fast_lemma = false;
        unsigned base_asms = asms.size();
        for (unsigned i = 0; i < size_nodes.size(); ++i) {
            if (!has_val[i] || size_vals[i] <= 0)
                continue;
            asms.push_back(n2b[size_nodes[i]->get_arg(0)]);
            lbool r = m_solver->check(asms.size(), asms.data());
            asms.shrink(base_asms);
            if (r == l_false) {
                literal_vector lemma;
                extract_core_lits(lemma);
                lemma.push_back(th.mk_literal(a.mk_le(size_nodes[i]->get_expr(), z)));
                add_th_lemma(lemma);
                emitted_fast_lemma = true;
            }
        }
        if (emitted_fast_lemma)
            return l_false;

        for (unsigned i = 0; i < size_nodes.size(); ++i) {
            if (!has_val[i])
                continue;
            sort* si = size_nodes[i]->get_arg(0)->get_sort();
            expr* bi = n2b[size_nodes[i]->get_arg(0)];
            for (unsigned j = 0; j < size_nodes.size(); ++j) {
                if (i == j || !has_val[j] || size_vals[i] <= size_vals[j])
                    continue;
                if (size_nodes[j]->get_arg(0)->get_sort() != si)
                    continue;
                expr* bj = n2b[size_nodes[j]->get_arg(0)];
                asms.push_back(bi);
                asms.push_back(m.mk_not(bj));
                lbool r = m_solver->check(asms.size(), asms.data());
                asms.shrink(base_asms);
                if (r == l_false) {
                    literal_vector lemma;
                    extract_core_lits(lemma);
                    lemma.push_back(th.mk_literal(a.mk_le(size_nodes[i]->get_expr(), size_nodes[j]->get_expr())));
                    add_th_lemma(lemma);
                    emitted_fast_lemma = true;
                }
            }
        }
        if (emitted_fast_lemma)
            return l_false;

        // Tie the solved cardinality state to the current scope level so
        // backtracking past run_solver() clears both m_solver and m_solver_ran
        // in lockstep with the scoped solver state.
        push_clear_solver();

        while (true) {
            lbool r = m_solver->check(asms.size(), asms.data());
            if (r == l_false) {
                literal_vector lits;
                extract_core_lits(lits);
                m_core_lits.append(lits);
                for (auto slack : m_slacks) {
                    literal slack_ge = th.mk_literal(a.mk_ge(slack, z));
                    m_size_eq_lits.push_back(slack_ge);
                    literal_vector lemma(lits);
                    lemma.push_back(slack_ge);
                    add_th_lemma(lemma);
                }
                for (auto n : size_nodes) {
                    expr_ref eq(m.mk_eq(n->get_expr(), slack_sums[n->get_expr()]), m);
                    auto lit = th.mk_literal(eq);
                    m_size_eq_lits.push_back(lit);
                    literal_vector lemma(lits);
                    lemma.push_back(lit);
                    TRACE(finite_set, tout << "Asserting cardinality lemma\n";
                          for (auto lit : lemma) tout << ctx.literal2expr(lit) << "\n";);
                    add_th_lemma(lemma);
                }
                TRACE(finite_set, ctx.display(tout << "Core " << m_solver->unsat_core() << "\n"));
                m_solver_ran = true;
                return l_false;
            }
            if (r != l_true)
                return r;

            model_ref mdl;
            m_solver->get_model(mdl);

            // A singleton can occur in several candidate regions. Its size
            // axiom constrains their sum to one, not each individual region.
            std::ostringstream key_strm;
            bool any_true = false;
            expr_ref_vector props(m);
            for (auto n : size_nodes) {
                auto arg = n->get_arg(0);
                auto b = n2b[arg];
                bool b_is_true = mdl->is_true(b);
                props.push_back(b_is_true ? b : m.mk_not(b));
                key_strm << arg->get_expr()->get_id() << (b_is_true ? '+' : '-') << ';';
                if (b_is_true)
                    any_true = true;
            }
            if (any_true) {
                symbol key(key_strm.str());
                expr* slack = nullptr;
                if (!m_region_slacks.find(key, slack)) {
                    for (auto n : size_nodes)
                        m_all_slacks.push_back(n->get_arg(0)->get_expr());
                    slack = m.mk_fresh_const(symbol("slack"), a.mk_int());
                    m_all_slacks.push_back(slack);
                    m_region_slacks.insert(key, slack);
                }
                for (auto n : size_nodes) {
                    if (mdl->is_true(n2b[n->get_arg(0)])) {
                        auto s = slack_sums[n->get_expr()];
                        s = s == z ? slack : a.mk_add(s, slack);
                        slack_exprs.push_back(s);
                        slack_sums.insert(n->get_expr(), s);
                    }
                }
                m_slacks.push_back(slack);
                ptr_vector<expr> members;
                ptr_vector<enode> singletons;
                for (auto [n, b] : n2b) {
                    expr *e = n->get_expr();
                    if (!mdl->is_true(b))
                        continue;
                    if (is_uninterp_const(e))
                        members.push_back(e);
                    if (u.is_singleton(e)) {
                        enode* elem = n->get_arg(0);
                        if (all_of(singletons, [&](enode* prev) { return prev->get_root() != elem->get_root(); }))
                            singletons.push_back(elem);
                    }
                }
                m_slack_members.push_back(members);
                m_slack_singletons.push_back(singletons);
            }
            TRACE(finite_set, tout << *mdl << "\nPropositional model:\n" << props << "\n");
            m_solver->assert_expr(m.mk_not(m.mk_and(props)));           
        }
        return l_undef;
    }

    bool theory_finite_set_size::is_solution_valid() const {
        if (m_num_eqs != th.m_eqs.size() || m_num_diseqs != th.m_diseqs.size())
            return false;
        for (auto lit : m_size_eq_lits)
            if (ctx.get_assignment(lit) != l_true)
                return false;
        for (auto lit : m_core_lits)
            if (ctx.get_assignment(lit) == l_true)
                return false;
        for (auto f : m_set_size_decls)
            for (auto n : ctx.enodes_of(f))
                if (ctx.is_relevant(n->get_arg(0)) && !n2b.contains(n->get_arg(0)))
                    return false;
        return true;
    }

    bool theory_finite_set_size::resolve_singleton_collisions() {
        arith_value av(m);
        av.init(&ctx);
        for (unsigned i = 0; i < m_slacks.size(); ++i) {
            auto const& singletons = m_slack_singletons[i];
            if (singletons.size() < 2)
                continue;
            rational val;
            if (av.get_value_equiv(m_slacks.get(i), val) && val == 0)
                continue;
            for (unsigned j = 0; j < singletons.size(); ++j) {
                enode* a1 = singletons[j];
                for (unsigned k = j + 1; k < singletons.size(); ++k) {
                    enode* a2 = singletons[k];
                    if (a1->get_root() == a2->get_root() || a1->get_sort() != a2->get_sort())
                        continue;
                    if (ctx.is_diseq(a1, a2)) {
                        reset_solver();
                        return true;
                    }
                    if (ctx.assume_eq(a1, a2))
                        return true;
                    reset_solver();
                    return true;
                }
            }
        }
        return false;
    }

    lbool theory_finite_set_size::final_check() {
        if (m_set_size_decls.empty())
            return l_true;
        if (m_solver && m_solver_ran && !is_solution_valid())
            reset_solver();
        if (!m_solver) {
            initialize_solver();
            return l_false;
        }
        if (!m_solver_ran)
            return run_solver();
        if (resolve_singleton_collisions())
            return l_false;

        //
        // at this point we assume that 
        // cardinality constraints are satisfied 
        // by arithmetic solver.
        // 
        // a refinement checks if this is really necessary
        //
        return l_true;
    }

    //
    // construct model based on set variables that have cardinality constraints
    // In this case the model construction is not explicit. It uses unique sets
    // to represent sets of given cardinality.
    // 
    void theory_finite_set_size::init_model(model_generator &mg) {
        if (!m_solver || !m_solver_ran)
            return;
        TRACE(finite_set, tout << "Constructing model for finite set cardinalities\n";);
        //
        // construct model based on set variables that have cardinality constraints
        // slack -> (set variable x truth assignment)*
        // slack -> integer assignment from arithmetic solver
        // u.mk_unique_set(unique_index, slack_value, type);
        // add to model of set variables that are true for slack.
        // 
        arith_value av(m);
        av.init(&ctx);
        rational value;
        arith_util a(m);
        SASSERT(m_slacks.size() == m_slack_members.size());
        unsigned unique_index = 0;
        for (unsigned i = 0; i < m_slacks.size(); ++i) {
            auto s = m_slacks.get(i);
            //
            // slack s is equivalent to some integer value
            // create a unique set corresponding to this slack value.
            // The signature of the unique set is given by the sets that are 
            // satisfiable in the propositional assignment where the slack variable
            // was introduced.
            // 
            if (av.get_value_equiv(s, value)) {
                if (value == 0)
                    continue;
                if (m_slack_members[i].empty())                    
                    continue;
                
                ++unique_index;
                for (auto e : m_slack_members[i]) {
                    expr_ref lhs(a.mk_int(unique_index), m);
                    expr_ref rhs(a.mk_int(value), m);
                    app *unique_value = u.mk_unique_set(lhs, rhs, e->get_sort());
                    if (m_unique_values.contains(e)) 
                        unique_value = u.mk_union(m_unique_values[e], unique_value);
                    m_unique_values.insert(e, unique_value);
                    m_pinned.push_back(unique_value);
                }
            }
        }
    }


    std::ostream& theory_finite_set_size::display(std::ostream& out) const {
        if (m_solver)
            m_solver->display(out << "set.size-solver\n");
        return out;
    }
}  // namespace smt
