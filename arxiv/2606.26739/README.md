# Sinkhorn-Knopp Balancing with Generalised Martingale-Type Constraints

Lean 4 formalization of Abigail Langbridge, Martin Corless, and Robert Shorten,
*"Sinkhorn-Knopp balancing with generalised martingale-type constraints"* (`arXiv:2606.26739v1`).

## Formalization Notes

The notes below record boundary-feasibility hypothesis omissions identified during the Lean 4
formalization of Abigail Langbridge, Martin Corless, and Robert Shorten, *"Sinkhorn-Knopp
balancing with generalised martingale-type constraints"* (`arXiv:2606.26739v1`, compiled source
`arxiv.tex`).

### 1. Lemma 2 (Section 4.2)

- **Source statement**: Lemma 2 states that if `\tilde{x} \in \mathbb{R}^q_{++}` and, for each
  coordinate `i \in \{1, \dots, q\}`, there exists `x \in \mathbb{R}^q` (not constrained to
  `\mathbb{R}^q_+`) satisfying `\sum_{j=1}^q a^l_j x_j = \tilde{b}^l` for all `l` with `x_i > 0`,
  then `x^* \in \mathbb{R}^q_+` minimizes `\sum_i \gamma_i \operatorname{kl}(x_i \mid \tilde{x}_i)`
  over `\{x \in \mathbb{R}^q_+ : A x = \tilde{b}\}` if and only if
  `x^*_i = \bigl(\prod_{l=1}^N d_l^{a^l_i / \gamma_i}\bigr) \tilde{x}_i` for some `d_1, \dots, d_N > 0`.
- **Note**: Requiring `x_i > 0` only on unconstrained affine solutions `x \in \mathbb{R}^q`
  does not prevent the nonnegative feasible set `\{x \in \mathbb{R}^q_+ : A x = \tilde{b}\}` from
  forcing `x_i = 0` for every nonnegative feasible point. At any boundary minimizer with
  `x^*_i = 0`, no positive scalars `d_1, \dots, d_N > 0` can satisfy
  `x^*_i = \bigl(\prod_{l=1}^N d_l^{a^l_i / \gamma_i}\bigr) \tilde{x}_i > 0`.
- **Counterexample**: [`lemma2_counterexample`](Papers/arxiv_2606_26739/ErrataCounterexamples.lean) constructs a `3`-variable,
  `2`-constraint instance (`\tilde{x} = (1, 1, 1)`, `\gamma = (1, 1, 1)`, `x_0 + x_1 + x_2 = 1`,
  `-x_0 + x_1 + x_2 = -1`) where every coordinate is strictly positive on an unconstrained affine
  solution (`(1, 1, -1)` and `(1, -1, 1)`), the unique nonnegative feasible point and unique
  minimizer is `x^* = (1, 0, 0)`, and no positive multipliers `d_0, d_1 > 0` exist.
- **Formalized statement**: [`isMinOn_weightedKL_iff_exists_scaling`](Papers/arxiv_2606_26739/InteriorCharacterization.lean)
  strengthens the coordinate-positivity hypothesis to require `x \in \mathbb{R}^q_+` (`NonnegOrthant ι`)
  alongside `A x = \tilde{b}` and `x_i > 0`, under which Lemma 1 forces `x^* \in \mathbb{R}^q_{++}`
  and the multiplier characterization holds as an equivalence.

### 2. Theorem 1 (Section 3)

- **Source statement**: Theorem 1 states that whenever the general optimal transport problem
  Eq. `(12)` has a feasible plan `T \in \mathcal{T}` (with `K_{ij} > 0` on `Z`,
  `\tilde{b}^l > 0`, and `\gamma_l > 0`), Algorithm 1 converges to the unique minimizer `T^*` of
  Eq. `(12)`.
- **Note**: Because Algorithm 1 initializes `T(0) = K|_Z` strictly positive on `Z` and updates
  entries multiplicatively by `c_l(k+1)^{a^l_{ij}}` with `c_l(k+1) > 0`, every iterate satisfies
  `T(k)_{ij} > 0` on `Z`. When `\mathcal{T}` is feasible only on the boundary (forcing `T_{ij} = 0`
  on some `(i, j) \in Z`), the single-constraint multiplier equation `f_l(c) = 0` can fail to have a
  positive root `c > 0`, and no sequence of positive scalings on `Z` can converge to `T^*`.
- **Counterexample**: [`theorem1_boundary_counterexample`](Papers/arxiv_2606_26739/ErrataCounterexamples.lean) constructs a
  `1 \times 2` instance (`Z = \operatorname{univ}`, `N_1 = 0`, `N = 2`, `K = [[1, 1]]`,
  `t_{0,0} = 0`, `t_{0,1} = 1`) whose unique feasible plan is `T^* = [[0, 1]]`, where Algorithm 1's
  first multiplier equation has no solution `c > 0` and `(T(k))_{0,0} = 1` for all `k`.
- **Formalized statement**: [`tendsto_alg1Seq_and_isMinOn`](Papers/arxiv_2606_26739/GeneralAlgorithms.lean) and
  [`tendsto_alg2PlanSeq_and_isMinOn`](Papers/arxiv_2606_26739/GeneralAlgorithms.lean) explicitly assume single-constraint
  interior feasibility on `Z` (`\exists T_l \in \mathcal{T}_{++}` satisfying each hard constraint
  `l \ge N_1`, together with `a^l_{ij} \ge 0` and `\exists (i, j) \in Z,\, a^l_{ij} > 0` for soft
  constraints `l < N_1`), matching Assumption 1 of Section 5.

### 3. Theorem 3 (Section 5)

- **Source statement**: Theorem 3 states that whenever the convex program Eq. `(62)` is
  feasible on `\mathbb{R}^q_+` (with `\tilde{x} \in \mathbb{R}^q_{++}` and `\gamma > 0`),
  Algorithm 5 converges to the unique minimizer `x^* \in \mathbb{R}^q_+`.
- **Note**: As in Theorem 1, Algorithm 5 starts at `x(0) = \tilde{x} \in \mathbb{R}^q_{++}`
  and updates coordinates multiplicatively by `c_{l_k}(k+1)^{a^{l_k}_i / \gamma_i}` with
  `c_{l_k}(k+1) > 0`, so `x(k) \in \mathbb{R}^q_{++}` for all `k`. If a single constraint hyperplane
  has no strictly positive solution `x_0 \in \mathbb{R}^q_{++}` (for instance, `x_0 = 0`), the
  one-dimensional step equation has no root `c > 0` and the iterates cannot converge to a boundary
  minimizer `x^*` with `x^*_0 = 0`.
- **Counterexample**: [`theorem3_boundary_counterexample`](Papers/arxiv_2606_26739/ErrataCounterexamples.lean) constructs a
  `2`-variable, `2`-constraint instance (`\tilde{x} = (1, 1)`, `\gamma = (1, 1)`, `x_0 = 0`,
  `x_1 = 1`) with unique feasible point `x^* = (0, 1)`, where Algorithm 5's first multiplier
  equation has no solution `c > 0` and `x_0(k) = 1` for all `k`.
- **Formalized statement**: [`tendsto_alg5Seq_and_isMinOn`](Papers/arxiv_2606_26739/GeneralAlgorithms.lean) and
  [`tendsto_alg6PrimalSeq_and_isMinOn`](Papers/arxiv_2606_26739/GeneralAlgorithms.lean) explicitly assume single-constraint
  strictly positive feasibility (`\forall l,\, \exists x_0 \in \mathbb{R}^q_{++},\, \sum_i a^l_i x_{0,i} = \tilde{b}^l`)
  alongside joint feasibility on `\mathbb{R}^q_+`, matching Assumption 1 (Section 5).

## Source & Attribution

- **Title**: Sinkhorn-Knopp balancing with generalised martingale-type constraints
- **Authors**: Abigail Langbridge, Martin Corless, Robert Shorten
- **arXiv Identifier**: `arXiv:2606.26739v1` (`math.OC`, 2026-06-25)
- **Source URL**: <https://arxiv.org/abs/2606.26739>
- **Copyright & License**: Original paper copyright (c) 2026 the author(s), distributed under the
  Creative Commons Attribution 4.0 International License (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization is an adapted work translating
  the definitions, statements, algorithms, and proofs of `arXiv:2606.26739v1` into Lean 4. No
  endorsement by the original authors is implied.

## Scope & Verification

Every compiled definition, lemma, proposition, theorem, corollary, iterative scaling algorithm
(Algorithms 1–6), and worked example in `arxiv.tex`
(`arXiv:2606.26739v1`) is formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2606_26739`.

Three statements in `arXiv:2606.26739v1` (Lemma 2, Theorem 1, and Theorem 3) omit an
interior-feasibility hypothesis needed to exclude boundary minimizers where positive multiplicative
scalings cannot reach zero coordinates. Each discrepancy is documented with a compiling Lean
counterexample on genuine carriers and a sharp amended theorem in `## Formalization Notes` and
[`ErrataCounterexamples.lean`](Papers/arxiv_2606_26739/ErrataCounterexamples.lean).

## Canonical Mathematical Carriers

- Transport plans and constraint matrices: `Matrix ι κ ℝ` (`Mathlib.Data.Matrix.Basic`)
- Scalar Kullback–Leibler divergence and entropic Lyapunov bounds:
  `Optimization.klDivergenceScalar`, `Optimization.regEntropicLyapunov`
  (`PaperLib.Optimization.FirstOrder.EntropicMirror`)
- Classical prescribed marginals and diagonal matrix scaling: `Matrix.HasMarginals`,
  `Matrix.IsDiagonalScaling` (`TauCeti.Data.Matrix.Scaling.Basic`)

## Section-to-Module Map

| Paper Section / Results | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2 (Eqs. `(1)`–`(20)`, Example `(7)`), Section 4.1 (Example `(36)`), Applications (subgroup fairness constraint) | [`Basic.lean`](Papers/arxiv_2606_26739/Basic.lean) | `PosOrthant`, `NonnegOrthant`, `weightedKL`, `AllowablePlans`, `PosSupportPlans`, `HasNonemptyRowsCols`, `matrixKL`, `gibbsKernel`, `cost_add_kl_eq_gibbs_kl`, `isMinOn_cost_add_kl_iff`, `genOTObj`, `GenOTFeasibleSet`, `genOTSlackObj`, `isMinOn_genOTObj_iff_slack`, `relaxedMarginalsObj`, `RelaxedMarginalsFeasibleSet`, `satisfiesRelaxedMarginals_univ_iff`, `martingaleConstraint_iff`, `equalUtilityConstraint_iff`, `exsimple_infeasible`, `exsimple2_unique_feasible_boundary` |
| Section 4.1 (Lemma 1, Corollary 1), Section 4.2 (Lemma 2), Section 5 (Lemma 5, Remark 3) | [`InteriorCharacterization.lean`](Papers/arxiv_2606_26739/InteriorCharacterization.lean) | `klDivergenceScalar_three_point`, `weightedKL_three_point`, `hasDerivAt_weightedKL_line`, `boundary_zero_of_isMinOn_weightedKL`, `pos_of_isMinOn_weightedKL`, `genOT_boundary_zero_of_isMinOn`, `isMinOn_weightedKL_iff_exists_scaling`, `isMinOn_singleConstraint_weightedKL_iff`, `existsUnique_singleStep_root_of_pos`, `existsUnique_slackStep_root` |
| Section 5 (Assumption 1, Theorem 2) | [`CyclicBregman.lean`](Papers/arxiv_2606_26739/CyclicBregman.lean) | `weightedKL_pythagorean_hyperplane`, `coord_le_of_weightedKL_le`, `sq_sub_le_of_weightedKL_le`, `left_coord_le_of_weightedKL_le`, `HasInteriorKLProjections`, `hasInteriorKLProjections_of_exists_pos`, `klProjection`, `cyclicKLSeq`, `tendsto_cyclicKLSeq_and_isMinOn`, `isMinOn_eq_limit_cyclicKLSeq` |
| Section 3 (Algorithms 1–2, Theorem 1), Section 4.2 (Lemma 3), Section 5 (Algorithms 5–6, Theorem 3, proof of Theorem 1) | [`GeneralAlgorithms.lean`](Papers/arxiv_2606_26739/GeneralAlgorithms.lean) | `isMinOn_genOTObj_iff_exists_scaling`, `alg5StepMult`, `alg5Seq`, `alg5Seq_eq_cyclicKLSeq`, `tendsto_alg5Seq_and_isMinOn`, `alg6DualSeq`, `alg6PrimalSeq`, `alg6PrimalSeq_eq_alg5Seq`, `tendsto_alg6PrimalSeq_and_isMinOn`, `alg1StepMult`, `alg1Seq`, `tendsto_alg1Seq_and_isMinOn`, `alg2DualSeq`, `alg2PlanSeq`, `alg2PlanSeq_eq_alg1Seq`, `tendsto_alg2PlanSeq_and_isMinOn` |
| Section 3 (Algorithms 3–4, Eqs. `(29)`–`(35)`), Section 4.2 (Lemma 4), Section 5 (derivation of Algorithm 3 from Algorithm 1) | [`MarginalAlgorithms.lean`](Papers/arxiv_2606_26739/MarginalAlgorithms.lean) | `isMinOn_relaxedMarginalsObj_iff_exists_scaling`, `isDiagonalScaling_of_univ_scaling`, `relaxedMarginals_boundary_zero_of_isMinOn`, `alg3RowMult`, `alg3ColMult`, `alg3Seq`, `alg1_hardRow_step`, `alg1_softRow_step`, `alg1_hardCol_step`, `alg1_softCol_step`, `alg4DualSeq`, `alg4RowDualSeq`, `alg4ColDualSeq`, `alg4PlanSeq`, `alg4PlanSeq_eq_alg3Seq`, `alg4PlanSeq_isDiagonalScaling` |
| Section 5 (convergence of Algorithms 3 and 4) | [`MarginalConvergence.lean`](Papers/arxiv_2606_26739/MarginalConvergence.lean) | `margConstraintEquiv`, `alg3Seq_embed_eq_cyclicKLSeq`, `tendsto_alg3Seq_and_isMinOn`, `tendsto_alg4PlanSeq_and_isMinOn` |
| Counterexamples & non-vacuity (Lemma 2, Theorem 1, Theorem 3) | [`ErrataCounterexamples.lean`](Papers/arxiv_2606_26739/ErrataCounterexamples.lean) | `lemma2_counterexample`, `theorem3_boundary_counterexample`, `theorem1_boundary_counterexample`, `intended_domain_joint_nonvacuity` |
| Root export module | [`../arxiv_2606_26739.lean`](Papers/arxiv_2606_26739/) | Re-exports all seven modules above |
