# Fixed-Parameter Tractability of Private Synthetic Data Generation (`arXiv:2606.11283`)

Lean 4 (`v4.36.0`) formalization of the sound definitions, upstream lemmas, repaired statements,
and logically independent theorems from *Fixed-Parameter Tractability of Private Synthetic Data
Generation* (`arXiv:2606.11283`), together with machine-checked disproofs of several key claims
that are false as stated in the preprint. Every declaration is verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Fixed-Parameter Tractability of Private Synthetic Data Generation*
- **Author(s)**: Badih Ghazi, Cristóbal Guzmán, Pritish Kamath, Alexander Knop, Ravi Kumar, Pasin Manurangsi
- **Copyright**: Copyright © 2026 Badih Ghazi, Cristóbal Guzmán, Pritish Kamath, Alexander Knop, Ravi Kumar, Pasin Manurangsi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11283 (`arXiv:2606.11283`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under all standing and local hypotheses of `arXiv:2606.11283`, the following compiled claims are
formally disproved on standard Lean axioms (paired with public standing-hypothesis non-vacuity
witnesses `Papers.arxiv_2606_11283.orNiceTD_standing_hypotheses_witness` and
`Papers.arxiv_2606_11283.hierarchical_singleton_standing_witness`):

- `lem:scope_bag_function` (`main.tex:1102-1108`, `arXiv:2606.11283`) — disproved by
  `Papers.arxiv_2606_11283.not_scope_bag_function`.
- `cor:verify_residuals` (`main.tex:590-592`, `arXiv:2606.11283`) — disproved by
  `Papers.arxiv_2606_11283.not_verify_residuals`.
- `prop:dynamic_program_consistent_assignment` (`main.tex:615-622`, `arXiv:2606.11283`) — disproved
  by `Papers.arxiv_2606_11283.not_dynamic_program_consistent_assignment`.
- `thm:correctness_dyn_prog` (`main.tex:689-691`, `arXiv:2606.11283`) — disproved in both the
  sum-product and max-plus semirings by
  `Papers.arxiv_2606_11283.not_correctness_dyn_prog_sumProduct` and
  `Papers.arxiv_2606_11283.not_correctness_dyn_prog_maxPlus`.
- `lem:cond_proba` (`main.tex:714-718`, `arXiv:2606.11283`) — disproved by
  `Papers.arxiv_2606_11283.not_cond_proba`.
- `thm:Gibbs_sampler_correctness_runtime` (`main.tex:780-782`, `arXiv:2606.11283`) — disproved
  both when fed Algorithm 2's DP table and when fed the exact `def:value_function` table by
  `Papers.arxiv_2606_11283.not_gibbs_sampler_exact_of_dpTable` and
  `Papers.arxiv_2606_11283.not_gibbs_sampler_exact_of_valueFunc`.
- `thm:noisy_LP_hierarchical_queries` (`main.tex:837-842`, `arXiv:2606.11283`) — disproved
  unconditionally over the paper's domain `{0, 1}^d` by
  `Papers.arxiv_2606_11283.not_noisy_LP_hierarchical_queries`.

Downstream results not formalized (depend on refuted `thm:correctness_dyn_prog` and
`thm:Gibbs_sampler_correctness_runtime`): `lem:dual_LP` (`main.tex:421-424`),
`thm:DP_synth_data_noisy_LP` (`main.tex:426-428`), `thm:IPMWU_run_time_accuracy`
(`main.tex:544-546`).

## Formalization Notes

### Discrepancies Repaired with Counterexamples and Sharp Statements

1. **Dual LP simplex multiplier (`eqn:dual_LP_histogram`, `main.tex:412-414`, `arXiv:2606.11283`)**:
   The written dual LP `(D)` omits the free scalar dual variable `λ ∈ ℝ` dual to the simplex
   constraint `∑_{x ∈ {0,1}^d} h(x) = 1` in primal LP `(P)` (`main.tex:406-410`), leaving the
   constraint `∑_f (y_f - z_f) f(x) ≤ 0` for all `x`. As witnessed by `paper_dual_duality_gap`,
   on a 1-variable query instance where the primal optimal error is `1 / 2`, every feasible point
   of the written dual `(D)` has objective `≤ 0` (strict duality gap `1 / 2`). Adding the free
   multiplier `λ ∈ ℝ` (`RepairedDualFeasible`, `repairedDualObj`) restores exact weak and strong
   duality (`repaired_weak_duality`, `repaired_strong_duality`) together with Carathéodory
   sparsity `≤ |F| + 1` (`exists_sparse_primal_opt`).
2. **Multi-dimensional Laplace tail bound (`prop:Laplace_mech`, `main.tex:925`, `arXiv:2606.11283`)**:
   The bound `Pr[max_i |Y_i - f_i(X)| ≥ τ] < |F| exp(-ε τ / Δ)` uses strict inequality `<`
   (which fails at `τ = 0` for `|F| = 1`, where `Pr[|Y| ≥ 0] = 1 = 1 · exp(0)`, witnessed by
   `not_laplacePi_lt_bound`) and refers to `|F|` for a `k`-dimensional vector query. The sharp
   non-strict bound `≤ k · exp(-ε τ / Δ)` and expected sup-norm bound `(Δ / ε)(ln k + 1)` are
   proved in `laplacePiMech_tail_le` and `laplacePiMech_expect_sup_le`.
3. **Exponential mechanism Gumbel-max scaling (`alg:exp_mech`, `main.tex:931,951`,
   `arXiv:2606.11283`)**:
   Algorithm `alg:exp_mech` adds `Gumbel(0, Δ / ε)` noise, which implements the softmax
   `∝ exp(ε · score(y, X) / Δ)` (`gumbelMax_prob_eq_softmax`). Without the standard factor of `2`
   in the scale (`2 Δ / ε`), the resulting mechanism only satisfies `(2 ε, 0)`-DP and violates
   `(ε, 0)`-DP in general (`not_dp_expMech_without_factor_two`). Halving the temperature (`exp(ε · score / (2 Δ))`,
   matching `CslibFrontier`'s `exponentialMechanism`) satisfies `(ε, 0)`-DP (`expMech_dp`) and the
   utility bound of `prop:exp_mech` (`expMech_utility_tail`).
4. **Tree-decomposition boundary wording (`lem:tree_decomposition`, `main.tex:1096-1098`,
   `arXiv:2606.11283`)**:
   With the paper's external vertex boundary definition `∂(A) = {v ∈ V \ A : ∃ u ∈ A, {u, v} ∈ E}`
   (`main.tex:375`) and bag unions `A = ⋃_{t ∈ T_a} X_t`, `B = ⋃_{t ∈ T_b} X_t`, the literal
   inclusion `∂(A), ∂(B) ⊆ X_a ∩ X_b` fails on the 3-vertex path `0 - 1 - 2` with bags `{0, 1}`
   and `{1, 2}` (`not_boundary_subset_inter_of_treeDecomp`: vertex `2` lies in `∂(A) \ {1}`).
   The standard separator property (Cygan et al. Lemma 7.3) is `A ∩ B = X_a ∩ X_b` and
   `∂(A \ B), ∂(B \ A) ⊆ X_a ∩ X_b`, proved in `treeDecomp_edge_separation`.
5. **IPMWU parameter constants (`thm:implicit_pmwu_accuracy`, `main.tex:502-540`,
   `arXiv:2606.11283`)**:
   The theorem holds as stated (`implicit_pmwu_accuracy_pure`, `implicit_pmwu_accuracy_approx`,
   jointly inhabited by `ipmwu_accuracy_nonvacuity_witness`). To clear the `τ / 3` margin in the
   Hoeffding subsampling step cleanly, the formalization takes
   `m = ⌈(9 / τ²) ln(6 |F| T / ζ)⌉ + 1` (polynomially bounded as stated), and for approximate DP
   uses the standard `ε ≤ 8 ln(1 / δ)` regime of `CslibFrontier`'s advanced composition theorem
   `advancedComposition_of_target` (for larger `ε`, pure `(ε, 0)`-DP already achieves a strictly
   stronger bound).

### Refuted Claims and Mathematical Root Causes

1. **`lem:scope_bag_function` (`main.tex:1102-1108`) and `cor:verify_residuals` (`main.tex:590-592`)**:
   Lemma `lem:scope_bag_function` asserts that if `f ∈ X_t` and `i ∈ scope[f]` lies outside the
   subtree `T_t`, then `i ∈ X_t`. However, in any valid tree decomposition, edge `{i, f}` may be
   covered strictly *above* `t` in the tree, so `i` need not appear in `X_t` or `X_t^↓` at all.
   On the single-variable identity query `f(x_0) = x_0` with the optimal width-1 nice tree
   decomposition `∅ → {f} → {x_0, f} → {x_0} → ∅`, at node `t` with bag `{f}` we have `f ∈ X_t`
   and `x_0 ∈ scope[f] ∩ B` yet `x_0 ∉ X_t` (`not_scope_bag_function`), and downward-only
   assignments on `I_t^↓ = ∅` cannot recover both values of `R_f(t, x) = {0, 1}`
   (`not_verify_residuals`). The sound direction—that *forgotten* functions (`f ∈ X_t^↓ \ X_t`)
   have their entire scope inside `X_t^↓`—is proved in `scope_subset_subtreeVerts_of_forgotten`.
2. **`prop:dynamic_program_consistent_assignment` (`main.tex:615-622`) and
   `thm:correctness_dyn_prog` (`main.tex:689-691`)**:
   In `def:value_function` (`main.tex:595-603`), `val[t, σ]` sums over all downward feature
   assignments `y ∈ {0, 1}^{I_t^↓}` matching `x = σ|_{I_t}` without constraining `y` to satisfy
   `f(y) = u_f` for active (not-yet-forgotten) queries `f ∈ F_t`. Moreover, Algorithm 2
   (`alg:dp_nice_td`) only checks *local* bag consistency `u_f ∈ R_f(t, x)` at each node rather
   than tracking the full ROBDD state of `f` across forgotten coordinates. On the two-variable
   monotone disjunction `f(x_0, x_1) = x_0 ∨ x_1` (which belongs to Appendix A.2's monotone
   disjunction class and has optimal width-1 nice tree decomposition
   `∅ → {f} → {x_0, f} → {f} → {x_1, f} → {f} → ∅`, verified by
   `orNiceTD_standing_hypotheses_witness`), for every `z ∈ ℝ`:
   - The true partition function (`valueFunc` at the root) is `1 + 3 e^{z_0}`.
   - The recurrence RHS of `prop:dynamic_program_consistent_assignment` evaluates to
     `4 + 4 e^{z_0} ≠ 1 + 3 e^{z_0}` (`not_dynamic_program_consistent_assignment`).
   - Algorithm 2 (`dpNiceTree`) outputs `1 + 4 e^{z_0} ≠ 1 + 3 e^{z_0}` because it allows
     `u_f = 1` simultaneously with `x_0 = 0` (witnessed by `x_1 = 1`) and with `x_1 = 0` (witnessed
     by `x_0 = 1`), double-counting `(x_0, x_1) = (0, 0)` under `u_f = 1`
     (`not_correctness_dyn_prog_sumProduct`).
   - In the max-plus semiring, on `{x_0 ∨ x_1, x_0, x_1}` with weights `z = (1, -10, -10)`, the
     true maximum is `0` (at `(0, 0)`), whereas Algorithm 2 outputs `+1`
     (`not_correctness_dyn_prog_maxPlus`).
3. **`lem:cond_proba` (`main.tex:714-718`) and `thm:Gibbs_sampler_correctness_runtime`
   (`main.tex:780-782`)**:
   On the same optimal width-1 instance `or2Query` and `orNiceTD`, for every `β ∈ ℝ` (in
   particular every `β > 0`) and `r ∈ ℤ` (setting `a = exp(-β r) > 0`):
   - The true Gibbs probability of `f(Y) = 0` is `1 / (1 + 3 a)`, whereas the RHS of
     `lem:cond_proba` equals `1 / (1 + a)` (`not_cond_proba`).
   - Top-down Algorithm 3 (`gibbsSamplerTree`) outputs `(0, 0)` with probability
     `(1 + a) / (1 + 4 a)` when given Algorithm 2's table (`not_gibbs_sampler_exact_of_dpTable`)
     and `(4 + a) / (4 + 4 a)` even when given the exact `valueFunc` table
     (`not_gibbs_sampler_exact_of_valueFunc`), neither of which equals `1 / (1 + 3 a)`.
4. **`thm:noisy_LP_hierarchical_queries` (`main.tex:837-842`)**:
   The proof asserts that the `ℓ₁`-sensitivity of `(f(X))_{f ∈ F}` for a depth-`h` laminar family
   of monotone disjunctions on `{0, 1}^d` is at most `2 h / n`. That bound holds for one-hot
   categorical records (where each record activates at most one leaf), but fails on `{0, 1}^d`
   where changing a single record from `0^d` to `1^d` flips all `d` one-way marginals
   simultaneously. Taking the depth-`1` singleton laminar family `S = {{0}, ..., {d - 1}}`
   (`hierarchical_singleton_standing_witness`), every `(1, 0)`-DP mechanism answering all `d`
   one-way marginals within `< 1 / 2` with probability `≥ 1 / 2` must satisfy
   `(d - 1) ln 2 ≤ n` by the standard packing lower bound
   (`Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals`), contradicting
   `O(ln d / n)` accuracy for every constant `C > 0` (`not_noisy_LP_hierarchical_queries`).

## Module Organization

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2606_11283/Defs.lean) | Domains, datasets, Boolean queries, scopes, incidence graphs, treewidth, differential privacy, and semiring objectives (`MaxPlus`, sum-product). |
| [ROBDD.lean](Papers/arxiv_2606_11283/ROBDD.lean) | Reduced OBDDs, `lem:scope_computation`, Appendix A.2 OBDD constructions (monotone disjunctions, marginals, range queries), and Figure 1 witness. |
| [PrivacyBackground.lean](Papers/arxiv_2606_11283/PrivacyBackground.lean) | `lem:subsampling`, Laplace & exponential mechanisms (with Case-1 counterexamples and repairs), Gumbel-max equivalence, and adaptive composition. |
| [LinearProgramming.lean](Papers/arxiv_2606_11283/LinearProgramming.lean) | Primal/dual LPs, `paper_dual_duality_gap` counterexample, repaired strong duality, Carathéodory sparsity (`≤ \|F\| + 1`), and LP post-processing. |
| [IPMWU.lean](Papers/arxiv_2606_11283/IPMWU.lean) | Algorithm 1 (`alg:IPMWU`), pure & approximate DP (`ipmwu_pure_dp`, `ipmwu_approx_dp`), and core transcript/Hedge accuracy bound (`ipmwu_expected_error_le`). |
| [IPMWUAccuracy.lean](Papers/arxiv_2606_11283/IPMWUAccuracy.lean) | Theorem 1 (`thm:implicit_pmwu_accuracy`) for both pure and approximate DP plus joint non-vacuity witness. |
| [DynamicProgram.lean](Papers/arxiv_2606_11283/DynamicProgram.lean) | Appendix A.3 tree separators, Section 5 Algorithm 2 (`thm:run_time_dynamic_program`), and Case-2 refutations of `lem:scope_bag_function`, `cor:verify_residuals`, `prop:dynamic_program_consistent_assignment`, and `thm:correctness_dyn_prog`. |
| [GibbsSampler.lean](Papers/arxiv_2606_11283/GibbsSampler.lean) | Section 6 Algorithm 3 (`gibbsSamplerTree`) and Case-2 refutations of `lem:cond_proba` and `thm:Gibbs_sampler_correctness_runtime`. |
| [HierarchicalQueries.lean](Papers/arxiv_2606_11283/HierarchicalQueries.lean) | `tw(K_{a,b}) = min a b`, Section 7.1 `prop:treewidth_laminar` (upper bound & tightness), `\|S\| ≤ 2 d - 1`, and Case-2 refutation of `thm:noisy_LP_hierarchical_queries`. |
| [Applications.lean](Papers/arxiv_2606_11283/Applications.lean) | Sections 7.2–7.4: partitioned marginals (`tw = k`), tree-structured MRFs (`tw ≤ 6`), and `d`-dimensional lattice queries (`tw ≤ 2 ∏_{k < d-1} I_k`). |

## Mapping from Source Paper to Lean Declarations

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2606_11283` | Status |
| :--- | :--- | :--- |
| Lemma 1 (`lem:subsampling`, L330-337) | `subsampling_single_query_tail`, `subsampling_bad_event_le`, `subsampling_accuracy` | Formalized |
| Scope Definition (L358-362) | `scope`, `mem_scope`, `eq_of_eqOn_scope` | Formalized |
| Lemma 3 (`lem:scope_computation`, L370-372) | `scope_eq_usedVars_of_isReduced` | Formalized |
| Incidence Graph & Treewidth Defs (L377-392) | `incidenceGraph`, `TreeDecomposition`, `treewidth`, `familyTreewidth` | Formalized |
| Primal / Dual LP (L406-419) | `PrimalFeasible`, `PaperDualFeasible`, `paper_dual_duality_gap`, `RepairedDualFeasible`, `repaired_weak_duality`, `repaired_strong_duality`, `exists_sparse_primal_opt`, `lp_postprocessing_dp_and_accuracy` | Repaired (Case 1) |
| Lemma (`lem:dual_LP`, L421-424) | *(Omitted; depends on refuted `thm:correctness_dyn_prog`)* | Downstream of refuted |
| Theorem (`thm:DP_synth_data_noisy_LP`, L426-428) | *(Omitted; depends on refuted `lem:dual_LP` / `thm:correctness_dyn_prog`)* | Downstream of refuted |
| Algorithm 1 (`alg:IPMWU`, L449-487) | `gibbsPMF`, `ipmwuRounds`, `ipmwuEpsStep`, `ipmwuScore`, `ipmwuHalfStep`, `ipmwu`, `ipmwuDataset` | Formalized |
| Privacy Proposition (L491-493) | `ipmwu_pure_dp`, `ipmwu_approx_dp` | Formalized |
| Theorem 1 (`thm:implicit_pmwu_accuracy`, L502-510) | `implicit_pmwu_accuracy_pure`, `implicit_pmwu_accuracy_approx`, `ipmwu_accuracy_nonvacuity_witness` | Formalized |
| Theorem (`thm:IPMWU_run_time_accuracy`, L544-546) | *(Omitted; depends on refuted `thm:Gibbs_sampler_correctness_runtime`)* | Downstream of refuted |
| Semiring objective (L562, L1110-1120) | `MaxPlus`, `toMaxPlus`, `semiringObj`, `semiringObj_sumProduct`, `semiringObj_maxPlus` | Formalized |
| Nice Tree Decomp & Residuals Defs (L567-588) | `NiceTreeDecomposition`, `BagState`, `residuals`, `IsConsistent` | Formalized |
| Corollary (`cor:verify_residuals`, L590-592) | `not_verify_residuals` | Refuted (Case 2) |
| Value Function & Local Score Defs (L595-612) | `valueFunc`, `valueFunc_root_eq_semiringObj`, `localScore` | Formalized |
| Proposition (`prop:dynamic_program_consistent_assignment`, L615-622) | `not_dynamic_program_consistent_assignment` | Refuted (Case 2) |
| Algorithm 2 (`alg:dp_nice_td`, L625-687) | `dpNiceTree`, `dpNiceTreeStateVisits` | Formalized |
| Theorem (`thm:correctness_dyn_prog`, L689-691) | `not_correctness_dyn_prog_sumProduct`, `not_correctness_dyn_prog_maxPlus` | Refuted (Case 2) |
| Theorem (`thm:run_time_dynamic_program`, L694-700) | `dpNiceTree_stepCount_bound` | Formalized |
| Lemma (`lem:cond_proba`, L714-718) | `not_cond_proba` | Refuted (Case 2) |
| Algorithm 3 (`alg:perfect_gibbs_sampler`, L722-779) | `sampleBoolWeighted`, `gibbsSamplerTree` | Formalized |
| Theorem (`thm:Gibbs_sampler_correctness_runtime`, L780-782) | `not_gibbs_sampler_exact_of_dpTable`, `not_gibbs_sampler_exact_of_valueFunc` | Refuted (Case 2) |
| Proposition (`prop:treewidth_laminar`, L823-833) | `treewidth_laminar_le_depth`, `treewidth_laminar_tight`, `card_laminar_le` | Formalized |
| Theorem (`thm:noisy_LP_hierarchical_queries`, L837-842) | `not_noisy_LP_hierarchical_queries`, `hierarchical_singleton_standing_witness` | Refuted (Case 2) |
| Partitioned Marginals (Sec. 7.2, L857-858) | `partitionedMarginal`, `card_partitionedMarginal`, `treewidth_partitioned_marginals` | Formalized |
| Tree-MRF Proposition (Sec. 7.3, L874-876) | `treeMRFQueries`, `treewidth_treeMRF_le_six` | Formalized |
| Lattice Queries Proposition (Sec. 7.4, L890-892) | `latticeQueries`, `treewidth_lattice_queries_le` | Formalized |
| Proposition (`prop:Laplace_mech`, L916-928) | `measureDP_laplaceMech`, `laplaceMech_tail`, `laplaceMech_expect`, `measureDP_laplacePiMech`, `not_laplacePi_lt_bound`, `laplacePiMech_tail_le`, `laplacePiMech_expect_sup_le` | Repaired (Case 1) |
| Algorithm & Prop (`alg:exp_mech`, `prop:exp_mech`, L934-962) | `gumbelMax_prob_eq_softmax`, `not_dp_expMech_without_factor_two`, `expMech_dp`, `expMech_utility_tail` | Repaired (Case 1) |
| Adaptive Composition Proposition (L966-968) | `dp_adaptiveComposition_basic`, `dp_adaptiveComposition_advanced` | Formalized |
| Appendix A.2 OBDDs & Figure 1 (L970-1088) | `exists_robdd_monotoneDisj`, `exists_robdd_marginalQuery`, `exists_obdd_rangeQuery`, `majority3_robdd_witness` | Formalized |
| Lemma (`lem:tree_decomposition`, L1096-1098) | `not_boundary_subset_inter_of_treeDecomp`, `treeDecomp_edge_separation` | Repaired (Case 1) |
| Lemma (`lem:scope_bag_function`, L1102-1108) | `not_scope_bag_function`, `scope_subset_subtreeVerts_of_forgotten` | Refuted (Case 2) |

## Upstream Libraries Reused

- **`Cslib` & `CslibFrontier`**:
  - `Cslib.Privacy.DifferentiallyPrivate`, `Cslib.Privacy.HammingAdjacent`,
    `Cslib.Privacy.DifferentiallyPrivate.advancedComposition_of_target`,
    `Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals`,
    `Cslib.Privacy.exponentialMechanism`, `Cslib.Privacy.exponentialMechanism_le_optUtility`.
  - `Cslib.MachineLearning.OnlineLearning.Experts.hedge_regret_le_of_nonneg`.
  - `SimpleGraph.TreeDecomposition`, `SimpleGraph.RootedTreeDecomposition`,
    `SimpleGraph.NiceTreeDecomposition`, `SimpleGraph.treewidth`,
    `SimpleGraph.TreeDecomposition.exists_niceTreeDecomposition`,
    `SimpleGraph.minDegree_le_treewidth`, `SimpleGraph.treewidth_le_of_hom`.
- **`TauCeti`**:
  - `TauCeti.pi_withDensity` (`TauCeti.MeasureTheory.Measure.PiWithDensity`).
  - `Finset.NestedOrDisjoint` (`TauCeti.Data.Finset.Laminar`).
- **`Mathlib`**:
  - `ProbabilityTheory.laplaceMeasure`, `ProbabilityTheory.HasSubgaussianMGF`,
    Carathéodory's theorem (`convexHull_eq_union`), Farkas's lemma / hyperplane separation
    (`geometric_hahn_banach_point_closed`), and `PMF` probability infrastructure.
