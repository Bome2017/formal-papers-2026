# Formalization of arXiv:2607.12369v1

Lean 4 formalization of *Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering* by Imon Banerjee, Jiaqi Lei, and Sanjay Mehrotra (`arXiv:2607.12369v1`).

## Source & Attribution

- **Title**: *Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering*
- **Author(s)**: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra
- **Copyright**: Copyright © 2026 Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.12369 (`arXiv:2607.12369v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations reside strictly inside `namespace Papers.arxiv_2607_12369` and are re-exported by `Papers/arxiv_2607_12369.lean`:

- `Papers/arxiv_2607_12369/Defs.lean`: Core definitions, Nummelin split-chain regeneration assumptions, empirical clustering-variance risk, BIC estimators, localization sets, scaled order-in-probability predicates, and standing multi-change-point assumptions.
- `Papers/arxiv_2607_12369/Optimization.lean`: Exact bijection between contiguous binary segment assignments and ordered change-point tuples, nonlinear fractional binary program (Eq. (10)), and bilinear reformulation (Eq. (11)) (Propositions 1 and 2).
- `Papers/arxiv_2607_12369/HalfIntervalVC.lean`: Population single-change-point variance unimodality, rational-threshold reductions for half-interval and Kolmogorov–Smirnov discrepancies, VC-type class definition, exact VC dimension and growth function of rational half-intervals on `[0, 1]`, and Lemma 10.
- `Papers/arxiv_2607_12369/RegenerativeOrlicz.lean`: Exponential-moment and Orlicz `ψ₁` bounds for Nummelin split-chain regeneration times and stationary delay times.
- `Papers/arxiv_2607_12369/RegenerativeTalagrand.lean`: Monotone-class empirical process bounds and truncated-plus-unbounded i.i.d. excursion block tail inequalities via Bousquet, chaining, symmetrization, Montgomery–Smith, and Hoffmann–Jørgensen inequalities.
- `Papers/arxiv_2607_12369/RegenerativeExcursionTail.lean`: Regenerative excursion decomposition, stationary moment comparisons, and excursion Talagrand concentration.
- `Papers/arxiv_2607_12369/RegenerativeDKW.lean`: Lemma 9 (`lemma_talagrand`), Theorem 1 (`theorem_dkw_regenerative`, `theorem_dkw_regenerative_uniform`), whole-line Kolmogorov–Smirnov regenerative DKW (`theorem_ks_dkw_regenerative_uniform`), Corollary 1 (`corollary_dkw_iid`, `corollary_ks_dkw_iid`), and uniform intra-segment subblock tail bounds (`subblockTail_of_isMultiChangeRegenerative`).
- `Papers/arxiv_2607_12369/DeterministicRisk.lean`: Exact two-segment empirical CDF splitting and variance merge identities, multi-segment partition concavity, local subsegment splicing, and refinement monotonicity (Lemma 5).
- `Papers/arxiv_2607_12369/RiskMasterBounds.lean`: Master deterministic risk lower bounds, missed-change-point signal-minus-deviation inequalities, pigeonhole localization, and uniform Fubini/Helly squared-CDF jump approximation.
- `Papers/arxiv_2607_12369/ConsistencyCore.lean`: Repaired logarithmic within-segment deviation scale (`segmentRateScale`), subblock union bounds, uniform empirical-to-population CDF convergence in probability, and probabilistic consistency transfer theorems.
- `Papers/arxiv_2607_12369/Counterexamples.lean`: Concrete counterexamples on canonical Markov-kernel and empirical-process carriers for the Orlicz `ψ₁` / `ρ_o` scale and single-constant DKW statements (Notes 1 and 2).
- `Papers/arxiv_2607_12369/CounterexamplesConsistency.lean`: Concrete multi-segment continuous-CDF models and finite-sample instances establishing the necessity of the repaired logarithmic scales, localization/BIC rate conditions, and optimization scaling/length constraints (Notes 3, 4, and 5).
- `Papers/arxiv_2607_12369/ChangePointConsistency.lean`: Lemmas 3–8, Theorem 2 (`theorem_changePoint_localization`, `theorem_changePoint_consistency`), Corollary 2 (`corollary_changePoint_consistency_iid`), and unconditional non-degenerate joint-hypothesis non-vacuity witnesses (`nonvacuity_theorem_dkw_regenerative`, `nonvacuity_theorem_changePoint_consistency`).

## Source-to-Lean Correspondence

| Paper Item (`preprint.tex`, `arXiv:2607.12369v1`) | Lean Declaration (`Papers.arxiv_2607_12369.*`) |
|---|---|
| Section 1 population variance unimodality (`L118–131`) | `popSingleChangeClusterVar_self_le`, `popSingleChangeClusterVar_mono_right`, `popSingleChangeClusterVar_anti_left` |
| Definition 1 (`L271–279`) | `IsAtomicMarkovKernel`, `isAtomicMarkovKernel_singleton` |
| Assumption 1 (`L340–357`) | `IsRegenerativeExpMoment`, `regenKappaLambda`, `regenOrliczMax` |
| Theorem 1 (`L375–386`) | `theorem_dkw_regenerative`, `theorem_dkw_regenerative_uniform`, `theorem_ks_dkw_regenerative_uniform` |
| Corollary 1 (`L390–396`) | `corollary_dkw_iid`, `corollary_ks_dkw_iid` |
| Assumption 2 (`L412–414`) | `IsMultiChangeRegenerative` |
| Assumption 3 (`L421–427`) | `IsConsistentChangeGrid`, `minSegmentGap` |
| Assumption 4 (`L429–435`) | `IsIdentifiableChangeDist`, `adjacentCdfSqDist`, `minSignalStrength` |
| Theorem 2 (`L458–468`) | `theorem_changePoint_localization`, `theorem_changePoint_consistency` |
| Corollary 2 (`L476–486`) | `isMultiChangeRegenerative_of_iIndepFun`, `corollary_changePoint_consistency_iid` |
| Proposition 1 (`L548–562`) | `nonlinearObj_eq_mul_clusterVarRisk`, `proposition_optimization_equiv`, `proposition_optimization_minLenThree`, `proposition_optimization_unconstrained` |
| Proposition 2 (`L564–615`) | `bilinearObj_eq_nonlinearObj_of_feasible`, `isFeasibleBilinear_liftToBilinear`, `proposition_bilinear_equiv` |
| Definition 2 (`L839–845`) | `IsOrderInProbAt`, `IsOrderInProb` |
| Lemma 3 (`L848–858`) | `lemma_kld_bound` |
| Lemma 4 (`L865–872`) | `lemma_monotne` |
| Lemma 5 (`L875–881`) | `lemma_monotone3` |
| Lemma 6 (`L889–905`) | `lemma_monotone2` |
| Lemma 7 (`L909–911`) | `lemma_bic_minimalRecovery` |
| Lemma 8 (`L1107–1109`) | `lemma_bic_exactRecovery` |
| Lemma 9 (`L1539–1553`) | `lemma_talagrand` |
| Lemma 10 (`L1646–1648`) | `lemma_vc_halfInterval`, `growthFunction_openLeftHalfRaysOn_unitRat` |
| Definition 3 (`L1684–1694`) | `IsVCTypeClass` |

Section 5.1 (Simulation, including Figure 1 `nonstationaryMarkov_PELT.png`) consists of empirical simulation experiments and runtime benchmarks and contains no additional mathematical claims.

## Formalization Notes

During formalization of `arXiv:2607.12369v1`, five statement-level precision issues in `preprint.tex` were identified, each accompanied by a formal counterexample on canonical carriers and a sharp repaired theorem with all downstream consequences proved:

1. **Orlicz `ψ₁` modular shift and initial hitting-time scale** (`preprint.tex:176, 361–368, 1547`, Eq. (7)):
   - *Issue*: For any random variable `ρ ≥ 1` almost surely, `E[exp(ρ / λ)] > 1` for every `λ > 0`, so the unshifted modular set `{λ > 0 : E[exp(ρ / λ)] ≤ 1}` in `preprint.tex:365–366` is empty (`counterexample_orlicz_without_sub_one_empty`, `counterexample_regenCycle_orlicz_without_sub_one_empty`). Moreover, defining `ρ_o := min(‖ρ_A(1)‖_{ψ₁}, ‖ρ_A(2)‖_{ψ₁})` in Eq. (7) leaves the initial hitting-time scale `‖ρ_A(1)‖_{ψ₁}` uncontrolled when the chain starts away from the atom (`counterexample_min_rho_o_unbounded_initial`).
   - *Repair*: We use the standard Luxemburg `ψ₁(u) = exp(|u|) - 1` norm (`ProbabilityTheory.psiOrliczNorm 1`) and `regenOrliczMax := max(‖ρ_A(1)‖_{ψ₁}, ‖ρ_A(2)‖_{ψ₁})`, under which Lemma 9 and Theorem 1 hold unconditionally.

2. **Separate prefactor and exponent constants in regenerative and i.i.d. DKW bounds** (`preprint.tex:382, 393`, Theorem 1, Corollary 1, Eqs. (8)–(9)):
   - *Issue*: Using the same constant `c` as both prefactor and exponential rate in `P(Z_n > t) ≤ c * exp(-c * n * t^2 / log n)` is impossible simultaneously across all `n ≥ 2` and `t > 0`: small `(n, t)` forces `c > 1`, whereas moderate `(n, t)` contradicts the resulting decay rate for both a stationary lazy-redraw Markov chain (`counterexample_single_constant_dkw`) and i.i.d. `Uniform[0, 1]` samples (`counterexample_single_constant_dkw_iid`).
   - *Repair*: Theorem 1 (`theorem_dkw_regenerative`, `theorem_dkw_regenerative_uniform`) and Corollary 1 (`corollary_dkw_iid`) are formalized with two positive constants `C₁, C₂ > 0` in `C₁ * exp(-C₂ * n * t^2 / log n)` (universal for i.i.d., uniform in `(lamMin, M)` for regenerating chains).

3. **Logarithmic within-segment union-bound scale in Lemma 3 and Lemmas 4, 6** (`preprint.tex:856, 871, 897, 1239–1244`, Lemma 3):
   - *Issue*: Taking the supremum of `ξ_m(k, l)` over all `τ_{m-1} ≤ k < l ≤ τ_m` involves `Θ(n^2)` candidate subblocks; at constant `K_n = 2` and `δ_n = 2`, the stated scale `u_n = 8 log(K_n δ_n^2) log(δ_n)` is constant in `n`, whereas `sup_{k < l} ξ_m(k, l) → ∞` in probability (`counterexample_lemma3_full_segment_window_rate`).
   - *Repair*: Replacing `u_n` by `segmentRateScale K n := 8 * log((K n + 1) * n^2) * log n` yields sharp union-bound control in `lemma_kld_bound`, `lemma_monotne`, and `lemma_monotone2`.

4. **Localization accuracy `δ_n` and BIC penalty `ζ_n` rate conditions in Theorem 2 and Corollary 2** (`preprint.tex:458–486`, Theorem 2, Corollary 2):
   - *Issue*: Under all standing assumptions (`IsMultiChangeRegenerative`, `IsConsistentChangeGrid`, `IsIdentifiableChangeDist`), constant localization radius `δ_n = 2` with `K_n = 2` satisfies the stated `K_n^3 (log K_n)^2 (log δ_n)^2 / δ_n = O(1)` and `δ_n / β_n → 0`, yet `P(𝒢_n(2) ∈ 𝒞_2(2))` stays bounded away from `1` (`counterexample_theorem2_constant_delta_localization_fails`). Likewise, the stated BIC penalty `ζ_n = κ_n K̄^3 (log K̄)^2 (log β_n)^2 / β_n → 0` (indeed any `ζ_n → 0`) causes over-segmentation `K̂_n > K_n` with positive limiting probability (`counterexample_theorem2_bic_penalty_overestimates`).
   - *Repair*: Theorem 2 (`theorem_changePoint_localization`, `theorem_changePoint_consistency`) and Corollary 2 (`corollary_changePoint_consistency_iid`) are proved under the sharp rate conditions `((K_n + 1) * segmentRateScale K n) / δ_n → 0`, `δ_n / β_n → 0`, `(K_n * ζ_n) / β_n → 0`, and `((K_n + K̄ + 1) * segmentRateScale K n) / ζ_n → 0`, jointly witnessed on a non-degenerate continuous-CDF 2-change-point model with `δ_n = ζ_n = (log n)^3` in `nonvacuity_theorem_changePoint_consistency`.

5. **Objective scaling `n` and minimum segment length `mMin = 3` in Proposition 1** (`preprint.tex:548–562, 1750–1769`, Proposition 1, Eq. (10)):
   - *Issue*: The objective in Eq. (10) omits the `n⁻¹` normalization from `dF̂_n(u)`, so it equals `n * R_n(τ')` rather than `R_n(τ')` (`counterexample_optimization_missing_inv_n`). In addition, the constraint `∑_i z_{i, l} ≥ 3` restricts feasible change points to segments of length at least `3`, which can strictly exclude the unconstrained minimizer of `R_n` (`counterexample_optimization_minLenThree_strict`).
   - *Repair*: `nonlinearObj_eq_mul_clusterVarRisk` establishes the exact identity `nonlinearObj x z = n * clusterVarRisk x (inducedChangePoints z)`, and `proposition_optimization_equiv` establishes exact optimality equivalence for arbitrary minimum segment length `1 ≤ mMin`, specialized to both `mMin = 3` (`proposition_optimization_minLenThree`) and unconstrained `mMin = 1` (`proposition_optimization_unconstrained`).
