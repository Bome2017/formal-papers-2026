# Improving ML Attacks on LWE with Data Repetition and Stepwise Regression (`arXiv:2604.03903`)

Lean 4 (`v4.36.0`) formalization of the analytical derivations, algebraic and combinatorial
identities, and stepwise-regression algorithm in Alberto Alfarano, Eshika Saxena, Emily Wenger,
François Charton, and Kristin Lauter, *Improving ML Attacks on LWE with Data Repetition and Stepwise
Regression* (`arXiv:2604.03903v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Improving ML Attacks on LWE with Data Repetition and Stepwise Regression*
- **Author(s)**: Alberto Alfarano, Eshika Saxena, Emily Wenger, François Charton, Kristin Lauter
- **Copyright**: Copyright © 2026 Alberto Alfarano, Eshika Saxena, Emily Wenger, François Charton, Kristin Lauter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03903 (`arXiv:2604.03903v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source preprint is primarily an empirical machine-learning cryptanalysis study (Sections 1, 2,
4, 6, 7 and Appendices A, C, F, G report transformer training experiments, ablation tables, and
bootstrapped empirical fits on BKZ-reduced and synthetic LWE datasets, which are experimental
measurements outside deductive formalization). This package formalizes every analytical derivation,
algebraic and probabilistic identity, and explicit algorithm from the compiled TeX source
(`main.tex`, `arXiv:2604.03903v1`) inside
`namespace Papers.arxiv_2604_03903`, reusing canonical shared carriers from `Mathlib`, `TauCeti`,
`CslibFrontier`, and `PaperLib`.

## Modules & Formalized Results

### 1. `Papers/arxiv_2604_03903/AngularBias.lean` (Section 3, `main.tex:145-150`; Appendix D, `main.tex:919-937`)

* **Angular embedding geometry & closest-point decoding (`main.tex:145-147, 921-924`)**:
  `polarPoint`, `angularEmbedding`, `dist_polarPoint_unit_sq`, `angularMseLoss_eq`,
  `angularMseLoss_eq_coord`, `dist_polarPoint_le_iff_circleAngleDist_le`,
  `dist_polarPoint_le_iff_abs_sub_le`, `angularEmbedding_isMin_dist_iff`, and
  `naive_abs_angle_wraparound_counterexample`.
* **Clueless-model origin collapse (`main.tex:150, 926-928`)**:
  `cluelessLoss_eq` (`L(r) = 1 + r²`), `cluelessLoss_arc_integral_eq`,
  `cluelessLoss_unique_minimizer` (unique global minimum at `r = 0`), and
  `angularMseLoss_zero_indep` (loss at `r = 0` is identically `1`, independent of the target `b`).
* **Partially trained non-collapse & symmetric unimodal distributions (`main.tex:930-932`)**:
  `localAngularLoss_eq` (`L_ε(r) = 1 + r² - 2 r sin(ε)/ε`), `localAngularLoss_eq_shifted`,
  `localAngularLoss_unique_minimizer` (unique positive minimizer `sin(ε)/ε ∈ (0, 1)` for
  `ε ∈ (0, π)`), `tendsto_localAngularLoss_minimizer` (`sin(ε)/ε → 1` as `ε → 0`),
  `expectedAngularLoss_unique_minimizer` (for arbitrary probability measures `μ`),
  `integral_cos_pos_of_symmetric_unimodal` (confirming `main.tex:932` for non-constant even
  continuous unimodal densities on `[-π, π]`), and `symmetric_unimodal_triangular_witness`.
* **Penalized clueless loss (`main.tex:150, 934-937`)**:
  `penalizedCluelessLoss_eq` (`1 + (1 + α) r² + β / r²`), `hasDerivAt_penalizedCluelessLoss`,
  `penalizedCluelessLoss_deriv_eq_zero_iff` (`r⁴ = β / (1 + α)`),
  `penalizedCluelessLoss_unique_minimizer`, `penalizedCluelessLoss_unit_circle_setting`
  (`α = 0, β = 1 ⇒ r* = 1`), and `penalizedCluelessLoss_saxena_setting`
  (`α = β = 0.1 ⇒ r*⁴ = 1/11`).

### 2. `Papers/arxiv_2604_03903/LWEAttack.lean` (Sections 1, 3, 5, 6, 7 & Appendices A–B)

* **LWE linear reduction & embedding lattice (`main.tex:48-56, 129-140`)**:
  `IsBinarySecret`, `IsTernarySecret`, `linearReduction_publicMatrix` (bridged directly to
  `Cslib.Crypto.LWE.publicMatrix` in `CslibFrontier.Crypto.Computational.LWE.Basic`),
  `embeddingLattice`, `det_embeddingLattice` (`q^n ω^m`),
  `mul_embeddingLattice_leftBlock_modEq`, `uniformCenteredVariance_eq` (`q²/12`), and
  `uniformCenteredStd_eq` (`q/√12`).
* **Distinguisher shift, cruel/cool split & dual residual (`main.tex:253-264`)**:
  `distinguisher_shift_diff`, `distinguisher_shift_diff_binary`, `dotProduct_split_cruel_cool`,
  `coolResidual_eq`, `dualSecret_involutive`, `hammingNorm_dualSecret` (using `Mathlib`'s
  `hammingNorm`), `dualResidual_eq`, and `binarySecret_nonvacuity_witness`.
* **Hypergeometric expected recovery rate (`main.tex:268, 450`)**:
  `expectedRecoveryRate` bridged to `TauCeti.Probability.hypergeometricWeight` and
  `TauCeti.Probability.hypergeometricMeasure` (`expectedRecoveryRate_eq_integral`,
  `expectedRecoveryRate_const`, `expectedRecoveryRate_mono`, `expectedRecoveryRate_mem_Icc`,
  `expectedCruelBits_eq`), together with the combinatorial fiber count
  `card_powersetCard_filter_cruelBitCount` and `expectedRecoveryRate_eq_uniform_secret_average`
  proving exact equality with the uniform average over all `n.choose h` binary secrets of Hamming
  weight `h`.
* **Orthogonal sample augmentation & scaling law (`main.tex:802, 881-892`)**:
  `orthogonal_left_mul_preserves_gram`, `orthogonal_left_mul_preserves_noise_sqNorm`,
  `right_mul_orthogonal_breaks_binary_witness`, `log_attempts_eq_iff_powerLaw`, and
  `powerLaw_crossover_iff`.

### 3. `Papers/arxiv_2604_03903/StepwiseRegression.lean` (Section 5, `main.tex:258-266`; Appendix E Algorithm 1, `main.tex:963-1008`)

* **Canonical OLS step & normalization invariance (`main.tex:984-990`)**:
  `activeSubmatrix`, `olsCoef` (built on `Matrix.pinv` from
  `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`), `olsCoef_isLeastSquares`,
  `olsCoef_eq_of_mulVec_eq`, `olsCoef_unique_minimizer`, and `isWeakestFeature_normalized_iff`.
* **Algorithm 1 invariants, schedule & exact noiseless recovery (`main.tex:264-265, 967-1008`)**:
  `StepwiseState`, `stepwiseBackwardReduction`, `stepwiseBackwardReduction_hammingWeight` (exact
  termination and output Hamming weight `h_cool`), `dualSchedule_direct_phase`,
  `dualSchedule_alternating_phase`, `dualSchedule_example_ten_five` (matching the `10` zeros / `5`
  ones example in `main.tex:265`), `stepwiseBackwardReduction_recovers_exact` (exact recovery
  `g = s` for both direct and active-column dual modes on every full-column-rank matrix `A`), and
  `stepwiseBackwardReduction_recovers_modular_no_wrap`.
* **Counterexample & non-vacuity witness (`main.tex:982`)**:
  `allCol_dual_stepwise_counterexample` on a concrete `4 × 4` unitriangular matrix (`det = 1`).

## Formalization Notes

All observations below refer to the compiled source `main.tex` (`arXiv:2604.03903v1`).

1. **Dual residual and real-arithmetic loop in Algorithm 1 (`main.tex:965, 982, 995`, `arXiv:2604.03903v1`)**:
   Line 982 writes `b ← use_dual ? (a_cool^T 1 - b_primal) mod q : b_primal`, where `a_cool` is
   `m × cool` and `b_primal` has length `m`. First, `a_cool^T 1` has length `cool` rather than `m`
   (the row-sum vector is `a_cool 1`, extending the single-row dot product in `main.tex:264`).
   Second, to flip only the *remaining* cool bits (`main.tex:264`) after earlier bits have been
   deactivated, the dual target must sum strictly over the active columns (`activeDualTarget`:
   `a_cool[:, active] 1 - b_primal`) rather than all columns (`allColDualTarget`: `a_cool 1 - b_primal`).
   Theorem `Papers.arxiv_2604_03903.allCol_dual_stepwise_counterexample` proves that on the
   noiseless invertible `4 × 4` system `counterexampleMatrix` (`det = 1`, `s = (0, 0, 1, 1)`),
   the literal all-column dual residual misclassifies coordinate `1` (`g 1 = true ≠ false = s 1`),
   whereas active-column `stepwiseBackwardReduction` recovers every binary secret exactly on any
   full-column-rank matrix (`Papers.arxiv_2604_03903.stepwiseBackwardReduction_recovers_exact`).
   Third, whereas Algorithm 1 (`main.tex:965, 982, 995`) specifies per-step `ZMod q` inputs and
   `mod q` reductions in the dual-target and primal-residual updates, `stepwiseBackwardReduction`
   replaces those per-step modular operations with real arithmetic (`ℝ`) throughout the loop,
   connected back to modular `ZMod q` samples via `centeredLift` under the explicit no-wraparound
   assumption in `Papers.arxiv_2604_03903.stepwiseBackwardReduction_recovers_modular_no_wrap`.
2. **Embedding lattice block dimensions (`main.tex:131-136`, `arXiv:2604.03903v1`)**:
   For `A ∈ ℤ_q^{m × n}` with `m ≤ n` (`m = 0.875 n` in `main.tex:130`), the displayed block matrix
   `[[q I_m, 0], [A, ω I_n]]` swaps the block dimensions `m` and `n` on the diagonal (leaving `q I_m`
   with `m` columns above `A` of `n` columns). Using the compatible `(n + m) × (n + m)` matrix
   `embeddingLattice q ω A = [[q I_n, 0], [A, ω I_m]]` gives `det = q^n ω^m` (`det_embeddingLattice`)
   and `[K | R] Λ = [q K + R A | ω R]` so that `R ∈ ℤ^{(n+m) × m}` produces `n + m` reduced LWE
   pairs `(R A, R b)` modulo `q` (`mul_embeddingLattice_leftBlock_modEq`).
3. **Orthogonal augmentation matrix dimensions (`main.tex:881-892`, `arXiv:2604.03903v1`)**:
   Appendix B writes `O = diag(Ω₁, Ω₂)` with `Ω₁` of size `c × c` and `Ω₂` of size
   `(n - c) × (n - c)` and forms `O R A` and `O R b`. Left-multiplication of an `m × n` sample
   matrix `R A` requires an `m × m` orthogonal matrix `O` acting on samples, which preserves the
   secret `s`, the exact empirical Gram/covariance matrix `(O A)ᵀ (O A) = Aᵀ A`
   (`orthogonal_left_mul_preserves_gram`), and the squared noise `ℓ²`-norm
   (`orthogonal_left_mul_preserves_noise_sqNorm`). By contrast, right-multiplication by an `n × n`
   orthogonal matrix transforms `s` to `Oᵀ s` and does not preserve binary secrets, as witnessed by
   `Papers.arxiv_2604_03903.right_mul_orthogonal_breaks_binary_witness`.
4. **Closest-point angular distance wraparound (`main.tex:921`, `arXiv:2604.03903v1`)**:
   Interpreting `argmin_i |θ - 2π i / q|` in `main.tex:921` requires circular (modulo-`2π`) angular
   distance `circleAngleDist θ φ = arccos(cos(θ - φ))` (`dist_polarPoint_le_iff_circleAngleDist_le`,
   `angularEmbedding_isMin_dist_iff`), which agrees with real absolute value whenever
   `|θ - 2π i / q| ≤ π` (`dist_polarPoint_le_iff_abs_sub_le`). Theorem
   `Papers.arxiv_2604_03903.naive_abs_angle_wraparound_counterexample` records a concrete
   modulo-`2π` wraparound witness (`q = 4`, `r = 1`, `θ = -3π/8`) where raw real absolute value
   picks `B_0` instead of the strictly closer point `B_3`.
