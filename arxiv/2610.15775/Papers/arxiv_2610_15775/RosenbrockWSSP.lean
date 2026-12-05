module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Artiano, Andrés M. Rueda-Ramírez, Oswald Knoth, Hendrik Ranocha, and Gregor Gassner,
"GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods",
arXiv:2610.15775 (2026-10-11), https://arxiv.org/abs/2610.15775. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.WMethods

/-!
# Three-Stage $L$-Stable SSP-Based Rosenbrock–W Method

Formalization of the three-stage, second-order, $L$-stable Rosenbrock–W method with constant
diagonal parameter $\hat{\gamma} = 1 - 1 / \sqrt{2}$ whose purely explicit limit ($J = 0$) is the
three-stage, third-order strong stability preserving Runge–Kutta scheme of Shu–Osher, following
Section 3.2 (Table 1) and Appendix A of Artiano, Rueda-Ramírez, Knoth, Ranocha, and Gassner,
*GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods*
(`arXiv:2610.15775`, `main.tex`).

## Main declarations

- `Papers.arxiv_2610_15775.sspGammaHat`, `sspGammaHat_pos`, `sspGammaHat_lt_one`,
  `sspGammaHat_ne_zero`, `sspGammaHat_quadratic`, `sspGammaHat_inv`: diagonal parameter
  $\hat{\gamma} = 1 - 1 / \sqrt{2}$ and its algebraic properties.
- `Papers.arxiv_2610_15775.sspRosW3Tableau`, `sspRosW3Tableau_isStrictlyLowerAlpha`,
  `sspRosW3Tableau_isLowerGammaWithDiag`, `sspRosW3Tableau_isLinearlyImplicit`,
  `sspRosW3Tableau_explicitButcher_eq`, `sspRosW3Tableau_transformedUpdate_zero_jacobian`,
  `sspRosW3Tableau_transformedUpdate_zero_jacobian_ssp`: Table 1 tableau, structural properties,
  exact reduction to `shuOsherRK3Tableau` at $J = 0$, and strong stability preservation.
- `sspRosW3Tableau_gamma_inv`, `sspRosW3Tableau_transformedAlpha_one_zero`,
  `sspRosW3Tableau_transformedAlpha_two_zero`, `sspRosW3Tableau_transformedAlpha_two_one`,
  `sspRosW3Tableau_transformedC_one_zero`, `sspRosW3Tableau_transformedC_two_zero`,
  `sspRosW3Tableau_transformedC_two_one`, `sspRosW3Tableau_transformedWeights_zero`,
  `sspRosW3Tableau_transformedWeights_one`, `sspRosW3Tableau_transformedWeights_two`: exact
  Jacobian-free transformed coefficients $(\tilde{a}_{ij})$, $(c_{ij})$, $(m_i)$ from Table 1.
- `ssprk3Family_isStrictlyLowerAlpha`, `ssprk3Family_isWOrderTwo_iff`,
  `ssprk3Family_order3_gamma_entries`, `ssprk3Family_gamma_sq_div_two_eq_zero_of_isWOrderThree`,
  `ssprk3Family_diag_eq_zero_of_isWOrderThree`, `ssprk3Family_not_isWOrderThree_of_ne_zero`,
  `sspRosW3Tableau_isWOrderTwo`, `sspRosW3Tableau_order3_first_cond`,
  `not_sspRosW3Tableau_isWOrderThree`: order-2 characterization and order-3 impossibility for
  three-stage constant-diagonal $W$-methods extending `shuOsherRK3Tableau`.

## Source correspondence

- `main.tex`:
  - Section 3.2: `sspGammaHat`,
    `sspRosW3Tableau`, `sspRosW3Tableau_isLinearlyImplicit`, `sspRosW3Tableau_explicitButcher_eq`,
    `sspRosW3Tableau_transformedUpdate_zero_jacobian`,
    `sspRosW3Tableau_transformedUpdate_zero_jacobian_ssp`, and exact Table 1 entries for
    `transformedAlpha`, `transformedC sspGammaHat`, and `transformedWeights`.
  - Appendix A:
    `ssprk3Family_isWOrderTwo_iff`, `ssprk3Family_order3_gamma_entries`,
    `ssprk3Family_gamma_sq_div_two_eq_zero_of_isWOrderThree`,
    `ssprk3Family_diag_eq_zero_of_isWOrderThree`, `ssprk3Family_not_isWOrderThree_of_ne_zero`,
    `sspRosW3Tableau_isWOrderTwo`, `sspRosW3Tableau_order3_first_cond`,
    `not_sspRosW3Tableau_isWOrderThree`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

open NumericalAnalysis

namespace Papers.arxiv_2610_15775

/-! ### 1. Diagonal Parameter `sspGammaHat` -/

section GammaHat

/-- Constant diagonal parameter `γ̂ = 1 - 1 / √2` of the three-stage $L$-stable SSP-based
Rosenbrock–W tableau. -/
noncomputable def sspGammaHat : ℝ := 1 - 1 / Real.sqrt 2

/-- Definitional unfolding of `sspGammaHat`. -/
lemma sspGammaHat_def : sspGammaHat = 1 - 1 / Real.sqrt 2 := by rfl

private lemma sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'

private lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma one_div_sqrt_two : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  field_simp [hne]
  linarith [sq_sqrt_two]

/-- Positivity `0 < sspGammaHat`. -/
theorem sspGammaHat_pos : 0 < sspGammaHat := by
  rw [sspGammaHat_def, sub_pos, div_lt_one sqrt_two_pos]
  exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)

/-- Strict upper bound `sspGammaHat < 1`. -/
theorem sspGammaHat_lt_one : sspGammaHat < 1 := by
  rw [sspGammaHat_def]
  have hpos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one sqrt_two_pos
  linarith

/-- Nonvanishing `sspGammaHat ≠ 0`. -/
theorem sspGammaHat_ne_zero : sspGammaHat ≠ 0 := sspGammaHat_pos.ne'

/-- Defining quadratic equation `2 * γ̂^2 - 4 * γ̂ + 1 = 0` satisfied by `sspGammaHat`. -/
theorem sspGammaHat_quadratic : 2 * sspGammaHat ^ 2 - 4 * sspGammaHat + 1 = 0 := by
  rw [sspGammaHat_def, one_div_sqrt_two]
  linear_combination (1 / 2 : ℝ) * sq_sqrt_two

/-- Exact reciprocal `sspGammaHat⁻¹ = 2 + √2`. -/
theorem sspGammaHat_inv : sspGammaHat⁻¹ = 2 + Real.sqrt 2 := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [sspGammaHat_def, one_div_sqrt_two]
  linear_combination -(1 / 2 : ℝ) * sq_sqrt_two

private lemma one_sub_two_sspGammaHat : 1 - 2 * sspGammaHat = Real.sqrt 2 * sspGammaHat := by
  rw [sspGammaHat_def, one_div_sqrt_two]
  linear_combination (1 / 2 : ℝ) * sq_sqrt_two

end GammaHat

/-! ### 2. Table 1 Three-Stage SSP Rosenbrock–W Tableau and Explicit Reduction -/

section TableauDef

/-- Three-stage, second-order, $L$-stable Rosenbrock–W tableau with constant diagonal
`sspGammaHat = 1 - 1 / √2` whose explicit part (`J = 0`) is `shuOsherRK3Tableau`. -/
noncomputable def sspRosW3Tableau : NumericalAnalysis.RosenbrockWannerTableau 3 where
  alpha := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1
    | 2, 0 => 1 / 4
    | 2, 1 => 1 / 4
    | _, _ => 0
  gamma := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => sspGammaHat
    | 1, 0 => 3 / Real.sqrt 2 - 3
    | 1, 1 => sspGammaHat
    | 2, 0 => (3 * Real.sqrt 2 - 4) / 8
    | 2, 1 => -(1 / 4)
    | 2, 2 => sspGammaHat
    | _, _ => 0
  b := ![1 / 6, 1 / 6, 2 / 3]
  bHat := ![1 / 6, 1 / 6, 2 / 3]

/-- Definitional unfolding of `sspRosW3Tableau`. -/
lemma sspRosW3Tableau_def :
    sspRosW3Tableau =
      { alpha := Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 0 => 1
          | 2, 0 => 1 / 4
          | 2, 1 => 1 / 4
          | _, _ => 0
        gamma := Matrix.of fun i j ↦
          match i.1, j.1 with
          | 0, 0 => sspGammaHat
          | 1, 0 => 3 / Real.sqrt 2 - 3
          | 1, 1 => sspGammaHat
          | 2, 0 => (3 * Real.sqrt 2 - 4) / 8
          | 2, 1 => -(1 / 4)
          | 2, 2 => sspGammaHat
          | _, _ => 0
        b := ![1 / 6, 1 / 6, 2 / 3]
        bHat := ![1 / 6, 1 / 6, 2 / 3] } := by rfl

@[simp, grind =] lemma sspRosW3Tableau_alpha_zero_zero :
    sspRosW3Tableau.alpha 0 0 = 0 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_alpha_zero_one :
    sspRosW3Tableau.alpha 0 1 = 0 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_alpha_zero_two :
    sspRosW3Tableau.alpha 0 2 = 0 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_alpha_one_zero :
    sspRosW3Tableau.alpha 1 0 = 1 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_alpha_one_one :
    sspRosW3Tableau.alpha 1 1 = 0 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_alpha_one_two :
    sspRosW3Tableau.alpha 1 2 = 0 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_alpha_two_zero :
    sspRosW3Tableau.alpha 2 0 = 1 / 4 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_alpha_two_one :
    sspRosW3Tableau.alpha 2 1 = 1 / 4 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_alpha_two_two :
    sspRosW3Tableau.alpha 2 2 = 0 := by rfl

@[simp, grind =] lemma sspRosW3Tableau_gamma_zero_zero :
    sspRosW3Tableau.gamma 0 0 = sspGammaHat := by rfl
@[simp, grind =] lemma sspRosW3Tableau_gamma_zero_one :
    sspRosW3Tableau.gamma 0 1 = 0 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_gamma_zero_two :
    sspRosW3Tableau.gamma 0 2 = 0 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_gamma_one_zero :
    sspRosW3Tableau.gamma 1 0 = 3 / Real.sqrt 2 - 3 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_gamma_one_one :
    sspRosW3Tableau.gamma 1 1 = sspGammaHat := by rfl
@[simp, grind =] lemma sspRosW3Tableau_gamma_one_two :
    sspRosW3Tableau.gamma 1 2 = 0 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_gamma_two_zero :
    sspRosW3Tableau.gamma 2 0 = (3 * Real.sqrt 2 - 4) / 8 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_gamma_two_one :
    sspRosW3Tableau.gamma 2 1 = -(1 / 4) := by rfl
@[simp, grind =] lemma sspRosW3Tableau_gamma_two_two :
    sspRosW3Tableau.gamma 2 2 = sspGammaHat := by rfl

@[simp, grind =] lemma sspRosW3Tableau_b_zero : sspRosW3Tableau.b 0 = 1 / 6 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_b_one : sspRosW3Tableau.b 1 = 1 / 6 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_b_two : sspRosW3Tableau.b 2 = 2 / 3 := by rfl

@[simp, grind =] lemma sspRosW3Tableau_bHat_zero : sspRosW3Tableau.bHat 0 = 1 / 6 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_bHat_one : sspRosW3Tableau.bHat 1 = 1 / 6 := by rfl
@[simp, grind =] lemma sspRosW3Tableau_bHat_two : sspRosW3Tableau.bHat 2 = 2 / 3 := by rfl

/-- The explicit coefficient matrix of `sspRosW3Tableau` equals `shuOsherRK3Tableau.matrix`. -/
theorem sspRosW3Tableau_alpha_eq : sspRosW3Tableau.alpha = shuOsherRK3Tableau.matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The primary quadrature weights of `sspRosW3Tableau` equal `shuOsherRK3Tableau.weights`. -/
theorem sspRosW3Tableau_b_eq : sspRosW3Tableau.b = shuOsherRK3Tableau.weights := by
  ext i
  fin_cases i <;> simp

/-- `sspRosW3Tableau` has strictly lower-triangular evaluation matrix `alpha`. -/
theorem sspRosW3Tableau_isStrictlyLowerAlpha : sspRosW3Tableau.IsStrictlyLowerAlpha := by
  rw [RosenbrockWannerTableau.isStrictlyLowerAlpha_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `sspRosW3Tableau` has lower-triangular `gamma` with constant diagonal `sspGammaHat`. -/
theorem sspRosW3Tableau_isLowerGammaWithDiag :
    sspRosW3Tableau.IsLowerGammaWithDiag sspGammaHat := by
  rw [RosenbrockWannerTableau.isLowerGammaWithDiag_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> rfl

/-- `sspRosW3Tableau` is linearly implicit with constant diagonal `sspGammaHat ≠ 0`. -/
theorem sspRosW3Tableau_isLinearlyImplicit :
    sspRosW3Tableau.IsLinearlyImplicit sspGammaHat := by
  rw [RosenbrockWannerTableau.isLinearlyImplicit_iff]
  exact ⟨sspRosW3Tableau_isStrictlyLowerAlpha, sspRosW3Tableau_isLowerGammaWithDiag,
    sspGammaHat_ne_zero⟩

/-- Any three-stage Rosenbrock–W tableau matching `shuOsherRK3Tableau`'s `matrix` and `weights`
has `explicitButcher = shuOsherRK3Tableau`. -/
theorem ssprk3Family_explicitButcher_eq {T : RosenbrockWannerTableau 3}
    (hα : T.alpha = shuOsherRK3Tableau.matrix) (hb : T.b = shuOsherRK3Tableau.weights) :
    T.explicitButcher = shuOsherRK3Tableau := by
  ext i j
  · simp [RosenbrockWannerTableau.explicitButcher_matrix, hα]
  · simp [RosenbrockWannerTableau.explicitButcher_weights, hb]
  · rw [RosenbrockWannerTableau.explicitButcher_nodes, RosenbrockWannerTableau.alphaRowSum_apply,
      hα, Fin.sum_univ_three]
    fin_cases i <;> norm_num

/-- The explicit Butcher tableau obtained from `sspRosW3Tableau` at `J = 0` is exactly
`shuOsherRK3Tableau`. -/
theorem sspRosW3Tableau_explicitButcher_eq :
    sspRosW3Tableau.explicitButcher = shuOsherRK3Tableau :=
  ssprk3Family_explicitButcher_eq sspRosW3Tableau_alpha_eq sspRosW3Tableau_b_eq

/-- The explicit limit tableau `sspRosW3Tableau.explicitButcher` has classical Runge–Kutta
order three. -/
theorem sspRosW3Tableau_explicitButcher_isOrderThree :
    sspRosW3Tableau.explicitButcher.IsOrderThree :=
  sspRosW3Tableau_explicitButcher_eq ▸ shuOsherRK3Tableau_isOrderThree

/-- **Explicit Shu–Osher RK3 reduction at `J = 0`**: for any `dt ≠ 0`, any solution `K` of the
transformed stage equations of `sspRosW3Tableau` with `J = 0` produces the exact explicit step
`shuOsherRK3Tableau.explicitStep R dt y₀`. -/
theorem sspRosW3Tableau_transformedUpdate_zero_jacobian {n : Type*} [Fintype n] [DecidableEq n]
    {dt : ℝ} (hdt : dt ≠ 0) {R : (n → ℝ) → n → ℝ} {y₀ : n → ℝ} {K : Fin 3 → n → ℝ}
    (hK : sspRosW3Tableau.IsTransformedStageSol sspGammaHat R 0 dt y₀ K) :
    sspRosW3Tableau.transformedUpdate y₀ K = shuOsherRK3Tableau.explicitStep R dt y₀ := by
  rw [RosenbrockWannerTableau.transformedUpdate_zero_jacobian
    sspRosW3Tableau_isStrictlyLowerAlpha sspRosW3Tableau_isLowerGammaWithDiag
    sspGammaHat_ne_zero hdt hK, sspRosW3Tableau_explicitButcher_eq]

/-- **Strong stability preservation in the purely explicit limit (`J = 0`)**: if a convex
functional `Φ : (n → ℝ) → ℝ` is stabilized by forward Euler on `[0, τ_FE]` and `0 < dt ≤ τ_FE`,
then any transformed stage solution `K` of `sspRosW3Tableau` with `J = 0` satisfies
`Φ (sspRosW3Tableau.transformedUpdate y₀ K) ≤ Φ y₀`. -/
theorem sspRosW3Tableau_transformedUpdate_zero_jacobian_ssp {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : (n → ℝ) → ℝ} {R : (n → ℝ) → n → ℝ} {τ_FE dt : ℝ} {y₀ : n → ℝ} {K : Fin 3 → n → ℝ}
    (hΦ : ConvexOn ℝ Set.univ Φ)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : n → ℝ, Φ (forwardEulerStep R τ u) ≤ Φ u)
    (hdt_pos : 0 < dt) (hdt_le : dt ≤ τ_FE)
    (hK : sspRosW3Tableau.IsTransformedStageSol sspGammaHat R 0 dt y₀ K) :
    Φ (sspRosW3Tableau.transformedUpdate y₀ K) ≤ Φ y₀ := by
  rw [sspRosW3Tableau_transformedUpdate_zero_jacobian hdt_pos.ne' hK]
  have hstages :
      (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta R dt y₀ i) =
        shuOsherRK3Tableau.explicitStages R dt y₀ :=
    shuOsherRK3Tableau.eq_explicitStages_of_isStageSolution shuOsherRK3Tableau_isExplicit
      (shuOsherRK3Tableau_isStageSolution R dt y₀)
  have hstep :
      shuOsherRK3Tableau.explicitStep R dt y₀ =
        shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta R dt y₀ 3 := by
    rw [shuOsherStages_three_eq_stageOut, hstages, ButcherTableau.explicitStep_apply]
  rw [hstep]
  exact (shuOsherRK3_strong_stability y₀ hΦ hFE hdt_pos.le hdt_le).2

end TableauDef

/-! ### 3. Exact Transformed Coefficients of Table 1 -/

section TransformedTable1

private noncomputable def sspGammaInvMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 2 + Real.sqrt 2
    | 1, 0 => 3 * (2 + Real.sqrt 2)
    | 1, 1 => 2 + Real.sqrt 2
    | 2, 0 => (18 + 11 * Real.sqrt 2) / 4
    | 2, 1 => (3 + 2 * Real.sqrt 2) / 2
    | 2, 2 => 2 + Real.sqrt 2
    | _, _ => 0

/-- Exact inverse `sspRosW3Tableau.gamma⁻¹` of the lower-triangular coefficient matrix `Γ`. -/
theorem sspRosW3Tableau_gamma_inv :
    sspRosW3Tableau.gamma⁻¹ =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 2 + Real.sqrt 2
        | 1, 0 => 3 * (2 + Real.sqrt 2)
        | 1, 1 => 2 + Real.sqrt 2
        | 2, 0 => (18 + 11 * Real.sqrt 2) / 4
        | 2, 1 => (3 + 2 * Real.sqrt 2) / 2
        | 2, 2 => 2 + Real.sqrt 2
        | _, _ => 0 := by
  change sspRosW3Tableau.gamma⁻¹ = sspGammaInvMatrix
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sspRosW3Tableau_gamma_zero_zero,
      sspRosW3Tableau_gamma_zero_one, sspRosW3Tableau_gamma_zero_two,
      sspRosW3Tableau_gamma_one_zero, sspRosW3Tableau_gamma_one_one,
      sspRosW3Tableau_gamma_one_two, sspRosW3Tableau_gamma_two_zero,
      sspRosW3Tableau_gamma_two_one, sspRosW3Tableau_gamma_two_two, sspGammaInvMatrix,
      Matrix.of_apply, Matrix.one_apply, sspGammaHat_def, one_div_sqrt_two] <;>
    norm_num <;>
    try (rw [show (3 : ℝ) / Real.sqrt 2 = 3 * (Real.sqrt 2 / 2) by
      rw [← one_div_sqrt_two]; ring])
  · linear_combination -(1 / 2 : ℝ) * sq_sqrt_two
  · ring
  · linear_combination -(1 / 2 : ℝ) * sq_sqrt_two
  · linear_combination -(1 : ℝ) * sq_sqrt_two
  · linear_combination -(1 / 2 : ℝ) * sq_sqrt_two
  · linear_combination -(1 / 2 : ℝ) * sq_sqrt_two

/-- Transformed stage matrix entry `ã₁₀ = 2 + √2`. -/
theorem sspRosW3Tableau_transformedAlpha_one_zero :
    sspRosW3Tableau.transformedAlpha 1 0 = 2 + Real.sqrt 2 := by
  rw [RosenbrockWannerTableau.transformedAlpha_apply, Matrix.mul_apply, Fin.sum_univ_three,
    sspRosW3Tableau_gamma_inv]
  simp

/-- Transformed stage matrix entry `ã₂₀ = 2 + √2`. -/
theorem sspRosW3Tableau_transformedAlpha_two_zero :
    sspRosW3Tableau.transformedAlpha 2 0 = 2 + Real.sqrt 2 := by
  rw [RosenbrockWannerTableau.transformedAlpha_apply, Matrix.mul_apply, Fin.sum_univ_three,
    sspRosW3Tableau_gamma_inv]
  simp
  ring

/-- Transformed stage matrix entry `ã₂₁ = (2 + √2) / 4`. -/
theorem sspRosW3Tableau_transformedAlpha_two_one :
    sspRosW3Tableau.transformedAlpha 2 1 = (2 + Real.sqrt 2) / 4 := by
  rw [RosenbrockWannerTableau.transformedAlpha_apply, Matrix.mul_apply, Fin.sum_univ_three,
    sspRosW3Tableau_gamma_inv]
  simp
  ring

/-- Upper-triangular entries `i ≤ j` of `sspRosW3Tableau.transformedAlpha` vanish. -/
theorem sspRosW3Tableau_transformedAlpha_of_le {i j : Fin 3} (hij : i ≤ j) :
    sspRosW3Tableau.transformedAlpha i j = 0 :=
  RosenbrockWannerTableau.transformedAlpha_eq_zero_of_le
    sspRosW3Tableau_isStrictlyLowerAlpha sspRosW3Tableau_isLowerGammaWithDiag
    sspGammaHat_ne_zero hij

/-- Transformed stage combination entry `c₁₀ = -3 * (2 + √2)`. -/
theorem sspRosW3Tableau_transformedC_one_zero :
    sspRosW3Tableau.transformedC sspGammaHat 1 0 = -3 * (2 + Real.sqrt 2) := by
  rw [RosenbrockWannerTableau.transformedC_apply, sspRosW3Tableau_gamma_inv]
  simp

/-- Transformed stage combination entry `c₂₀ = -(18 + 11 * √2) / 4`. -/
theorem sspRosW3Tableau_transformedC_two_zero :
    sspRosW3Tableau.transformedC sspGammaHat 2 0 = -(18 + 11 * Real.sqrt 2) / 4 := by
  rw [RosenbrockWannerTableau.transformedC_apply, sspRosW3Tableau_gamma_inv]
  simp
  ring

/-- Transformed stage combination entry `c₂₁ = -(3 + 2 * √2) / 2`. -/
theorem sspRosW3Tableau_transformedC_two_one :
    sspRosW3Tableau.transformedC sspGammaHat 2 1 = -(3 + 2 * Real.sqrt 2) / 2 := by
  rw [RosenbrockWannerTableau.transformedC_apply, sspRosW3Tableau_gamma_inv]
  simp
  ring

/-- Upper-triangular entries `i ≤ j` of `sspRosW3Tableau.transformedC sspGammaHat` vanish. -/
theorem sspRosW3Tableau_transformedC_of_le {i j : Fin 3} (hij : i ≤ j) :
    sspRosW3Tableau.transformedC sspGammaHat i j = 0 :=
  RosenbrockWannerTableau.transformedC_eq_zero_of_le
    sspRosW3Tableau_isLowerGammaWithDiag sspGammaHat_ne_zero hij

private lemma sspRosW3Tableau_transformedWeights_expand (i : Fin 3) :
    sspRosW3Tableau.transformedWeights i =
      sspGammaInvMatrix 0 i * (1 / 6) + sspGammaInvMatrix 1 i * (1 / 6) +
        sspGammaInvMatrix 2 i * (2 / 3) := by
  rw [RosenbrockWannerTableau.transformedWeights_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  simp only [Matrix.transpose_apply, sspRosW3Tableau_gamma_inv, sspGammaInvMatrix,
    sspRosW3Tableau_b_zero, sspRosW3Tableau_b_one, sspRosW3Tableau_b_two]
  rfl

/-- Transformed update weight `m₀ = (26 + 15 * √2) / 6`. -/
theorem sspRosW3Tableau_transformedWeights_zero :
    sspRosW3Tableau.transformedWeights 0 = (26 + 15 * Real.sqrt 2) / 6 := by
  rw [sspRosW3Tableau_transformedWeights_expand]
  simp only [sspGammaInvMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Transformed update weight `m₁ = (8 + 5 * √2) / 6`. -/
theorem sspRosW3Tableau_transformedWeights_one :
    sspRosW3Tableau.transformedWeights 1 = (8 + 5 * Real.sqrt 2) / 6 := by
  rw [sspRosW3Tableau_transformedWeights_expand]
  simp only [sspGammaInvMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Transformed update weight `m₂ = 2 * (2 + √2) / 3`. -/
theorem sspRosW3Tableau_transformedWeights_two :
    sspRosW3Tableau.transformedWeights 2 = 2 * (2 + Real.sqrt 2) / 3 := by
  rw [sspRosW3Tableau_transformedWeights_expand]
  simp only [sspGammaInvMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

end TransformedTable1

/-! ### 4. Order-2 Characterization and Order-3 Impossibility for the SSPRK3 Family -/

section OrderAnalysis

/-- Any three-stage Rosenbrock–W tableau whose explicit matrix equals `shuOsherRK3Tableau.matrix`
is strictly lower triangular. -/
theorem ssprk3Family_isStrictlyLowerAlpha {T : RosenbrockWannerTableau 3}
    (hα : T.alpha = shuOsherRK3Tableau.matrix) : T.IsStrictlyLowerAlpha := by
  rw [RosenbrockWannerTableau.isStrictlyLowerAlpha_iff, hα]
  exact shuOsherRK3Tableau_isExplicit

private lemma ssprk3Family_alphaRowSum {T : RosenbrockWannerTableau 3}
    (hα : T.alpha = shuOsherRK3Tableau.matrix) :
    T.alphaRowSum 0 = 0 ∧ T.alphaRowSum 1 = 1 ∧ T.alphaRowSum 2 = 1 / 2 := by
  simp only [RosenbrockWannerTableau.alphaRowSum_apply, hα, Fin.sum_univ_three]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

private lemma ssprk3Family_gammaRowSum {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) :
    T.gammaRowSum 0 = γ₀ ∧ T.gammaRowSum 1 = T.gamma 1 0 + γ₀ ∧
      T.gammaRowSum 2 = T.gamma 2 0 + T.gamma 2 1 + γ₀ := by
  rw [RosenbrockWannerTableau.isLowerGammaWithDiag_iff] at hγ
  simp only [RosenbrockWannerTableau.gammaRowSum_apply, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩
  · rw [hγ.2 0, hγ.1 0 1 (by decide), hγ.1 0 2 (by decide)]; ring
  · rw [hγ.2 1, hγ.1 1 2 (by decide)]; ring
  · rw [hγ.2 2]

private lemma ssprk3Family_order2_sum {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hb : T.b = shuOsherRK3Tableau.weights) :
    (∑ i : Fin 3, T.b i * T.gammaRowSum i) =
      (6 * γ₀ + T.gamma 1 0 + 4 * (T.gamma 2 0 + T.gamma 2 1)) / 6 := by
  obtain ⟨hg0, hg1, hg2⟩ := ssprk3Family_gammaRowSum hγ
  rw [Fin.sum_univ_three, hb, hg0, hg1, hg2]
  simp only [shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two]
  ring

private lemma ssprk3Family_order3_first_sum {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hα : T.alpha = shuOsherRK3Tableau.matrix)
    (hb : T.b = shuOsherRK3Tableau.weights) :
    (∑ i : Fin 3, ∑ j : Fin 3, T.b i * T.alpha i j * T.gammaRowSum j) =
      (3 * γ₀ + T.gamma 1 0) / 6 := by
  obtain ⟨hg0, hg1, hg2⟩ := ssprk3Family_gammaRowSum hγ
  simp only [Fin.sum_univ_three, hα, hb, hg0, hg1, hg2,
    shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two, shuOsherRK3Tableau_matrix_one_zero,
    shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (le_refl (0 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (show (0 : Fin 3) ≤ 1 by decide),
    shuOsherRK3Tableau_matrix_of_le (show (0 : Fin 3) ≤ 2 by decide),
    shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 by decide),
    shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3))]
  ring

private lemma ssprk3Family_order3_second_sum {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hα : T.alpha = shuOsherRK3Tableau.matrix)
    (hb : T.b = shuOsherRK3Tableau.weights) :
    (∑ i : Fin 3, ∑ j : Fin 3, T.b i * T.gamma i j * T.alphaRowSum j) =
      (3 * γ₀ + 4 * T.gamma 2 1) / 6 := by
  obtain ⟨ha0, ha1, ha2⟩ := ssprk3Family_alphaRowSum hα
  rw [RosenbrockWannerTableau.isLowerGammaWithDiag_iff] at hγ
  simp only [Fin.sum_univ_three, hb, ha0, ha1, ha2,
    shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two, hγ.2 0, hγ.2 1, hγ.2 2,
    hγ.1 0 1 (by decide), hγ.1 0 2 (by decide), hγ.1 1 2 (by decide)]
  ring

/-- **Order-2 characterization for the SSPRK3 Rosenbrock–W family**: any three-stage tableau
matching `shuOsherRK3Tableau`'s `alpha` and `b` with constant-diagonal lower-triangular `gamma`
satisfies `IsWOrderTwo` iff `6 * γ₀ + γ₁₀ + 4 * (γ₂₀ + γ₂₁) = 0`. -/
theorem ssprk3Family_isWOrderTwo_iff {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hα : T.alpha = shuOsherRK3Tableau.matrix)
    (hb : T.b = shuOsherRK3Tableau.weights) :
    T.IsWOrderTwo ↔ 6 * γ₀ + T.gamma 1 0 + 4 * (T.gamma 2 0 + T.gamma 2 1) = 0 := by
  rw [RosenbrockWannerTableau.isWOrderTwo_iff, ssprk3Family_explicitButcher_eq hα hb,
    ssprk3Family_order2_sum hγ hb]
  refine ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨shuOsherRK3Tableau_isOrderThree.isOrderTwo, ?_⟩⟩
  linarith

/-- Characterization of the first order-3 $W$-method condition (`R' J R`) for the SSPRK3 family:
`∑_{i,j} b_i a_{ij} γ_j = 0 ↔ T.gamma 1 0 = -3 * γ₀`. -/
theorem ssprk3Family_order3_first_iff {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hα : T.alpha = shuOsherRK3Tableau.matrix)
    (hb : T.b = shuOsherRK3Tableau.weights) :
    (∑ i : Fin 3, ∑ j : Fin 3, T.b i * T.alpha i j * T.gammaRowSum j) = 0 ↔
      T.gamma 1 0 = -3 * γ₀ := by
  rw [ssprk3Family_order3_first_sum hγ hα hb]
  constructor <;> intro h <;> linarith

/-- Characterization of the second order-3 $W$-method condition (`J R' R`) for the SSPRK3 family:
`∑_{i,j} b_i γ_{ij} a_j = 0 ↔ T.gamma 2 1 = -(3 / 4) * γ₀`. -/
theorem ssprk3Family_order3_second_iff {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hα : T.alpha = shuOsherRK3Tableau.matrix)
    (hb : T.b = shuOsherRK3Tableau.weights) :
    (∑ i : Fin 3, ∑ j : Fin 3, T.b i * T.gamma i j * T.alphaRowSum j) = 0 ↔
      T.gamma 2 1 = -(3 / 4 : ℝ) * γ₀ := by
  rw [ssprk3Family_order3_second_sum hγ hα hb]
  constructor <;> intro h <;> linarith

/-- **Parameter determination and residual third-order defect**: for any three-stage tableau
matching `shuOsherRK3Tableau` with constant-diagonal lower-triangular `gamma`, imposing
`IsWOrderTwo` together with the first two order-3 $W$-conditions forces `γ₁₀ = -3 γ₀`,
`γ₂₁ = -(3/4) γ₀`, `γ₂₀ = 0`, and evaluates the third order-3 sum `∑ b_i γ_{ij} γ_j` to
`γ₀ ^ 2 / 2`. -/
theorem ssprk3Family_order3_gamma_entries {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hα : T.alpha = shuOsherRK3Tableau.matrix)
    (hb : T.b = shuOsherRK3Tableau.weights) (h2 : T.IsWOrderTwo)
    (h3a : (∑ i : Fin 3, ∑ j : Fin 3, T.b i * T.alpha i j * T.gammaRowSum j) = 0)
    (h3b : (∑ i : Fin 3, ∑ j : Fin 3, T.b i * T.gamma i j * T.alphaRowSum j) = 0) :
    T.gamma 1 0 = -3 * γ₀ ∧ T.gamma 2 1 = -(3 / 4 : ℝ) * γ₀ ∧ T.gamma 2 0 = 0 ∧
      (∑ i : Fin 3, ∑ j : Fin 3, T.b i * T.gamma i j * T.gammaRowSum j) = γ₀ ^ 2 / 2 := by
  have h10 : T.gamma 1 0 = -3 * γ₀ := (ssprk3Family_order3_first_iff hγ hα hb).mp h3a
  have h21 : T.gamma 2 1 = -(3 / 4 : ℝ) * γ₀ := (ssprk3Family_order3_second_iff hγ hα hb).mp h3b
  have hord2 := (ssprk3Family_isWOrderTwo_iff hγ hα hb).mp h2
  have h20 : T.gamma 2 0 = 0 := by linarith
  refine ⟨h10, h21, h20, ?_⟩
  obtain ⟨hg0, hg1, hg2⟩ := ssprk3Family_gammaRowSum hγ
  rw [RosenbrockWannerTableau.isLowerGammaWithDiag_iff] at hγ
  simp only [Fin.sum_univ_three, hb, hg0, hg1, hg2, h10, h21, h20,
    shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two, hγ.2 0, hγ.2 1, hγ.2 2,
    hγ.1 0 1 (by decide), hγ.1 0 2 (by decide), hγ.1 1 2 (by decide)]
  ring

/-- **Order-3 obstruction (`γ₀^2 / 2 = 0`)**: any order-3 constant-diagonal $W$-method extending
`shuOsherRK3Tableau` satisfies `γ₀ ^ 2 / 2 = 0`. -/
theorem ssprk3Family_gamma_sq_div_two_eq_zero_of_isWOrderThree {T : RosenbrockWannerTableau 3}
    {γ₀ : ℝ} (hγ : T.IsLowerGammaWithDiag γ₀) (hα : T.alpha = shuOsherRK3Tableau.matrix)
    (hb : T.b = shuOsherRK3Tableau.weights) (h3 : T.IsWOrderThree) :
    γ₀ ^ 2 / 2 = 0 := by
  rw [RosenbrockWannerTableau.isWOrderThree_iff] at h3
  have hres := (ssprk3Family_order3_gamma_entries hγ hα hb h3.1 h3.2.2.1 h3.2.2.2.1).2.2.2
  linarith [h3.2.2.2.2]

/-- **Order-3 impossibility for nonzero constant diagonal**: any order-3 constant-diagonal
$W$-method extending `shuOsherRK3Tableau` must have `γ₀ = 0`. -/
theorem ssprk3Family_diag_eq_zero_of_isWOrderThree {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hα : T.alpha = shuOsherRK3Tableau.matrix)
    (hb : T.b = shuOsherRK3Tableau.weights) (h3 : T.IsWOrderThree) :
    γ₀ = 0 := by
  have hsq : γ₀ ^ 2 = 0 := by
    linarith [ssprk3Family_gamma_sq_div_two_eq_zero_of_isWOrderThree hγ hα hb h3]
  exact sq_eq_zero_iff.mp hsq

/-- No three-stage Rosenbrock–W tableau extending `shuOsherRK3Tableau` with nonzero constant
diagonal `γ₀ ≠ 0` satisfies the order-3 $W$-method conditions. -/
theorem ssprk3Family_not_isWOrderThree_of_ne_zero {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0)
    (hα : T.alpha = shuOsherRK3Tableau.matrix) (hb : T.b = shuOsherRK3Tableau.weights) :
    ¬ T.IsWOrderThree := fun h3 ↦
  hγ₀ (ssprk3Family_diag_eq_zero_of_isWOrderThree hγ hα hb h3)

/-- `sspRosW3Tableau` satisfies the second-order $W$-method conditions. -/
theorem sspRosW3Tableau_isWOrderTwo : sspRosW3Tableau.IsWOrderTwo := by
  rw [ssprk3Family_isWOrderTwo_iff sspRosW3Tableau_isLowerGammaWithDiag
    sspRosW3Tableau_alpha_eq sspRosW3Tableau_b_eq]
  simp only [sspRosW3Tableau_gamma_one_zero, sspRosW3Tableau_gamma_two_zero,
    sspRosW3Tableau_gamma_two_one, sspGammaHat_def]
  rw [show (3 : ℝ) / Real.sqrt 2 = 3 * (Real.sqrt 2 / 2) by rw [← one_div_sqrt_two]; ring,
    one_div_sqrt_two]
  ring

/-- `sspRosW3Tableau` additionally satisfies the first third-order $W$-method condition
`∑_{i,j} b_i a_{ij} γ_j = 0`, cancelling the leading `R' J R` error term. -/
theorem sspRosW3Tableau_order3_first_cond :
    (∑ i : Fin 3, ∑ j : Fin 3,
      sspRosW3Tableau.b i * sspRosW3Tableau.alpha i j * sspRosW3Tableau.gammaRowSum j) = 0 := by
  rw [ssprk3Family_order3_first_iff sspRosW3Tableau_isLowerGammaWithDiag
    sspRosW3Tableau_alpha_eq sspRosW3Tableau_b_eq]
  simp only [sspRosW3Tableau_gamma_one_zero, sspGammaHat_def]
  ring

/-- `sspRosW3Tableau` does not satisfy the third-order $W$-method conditions. -/
theorem not_sspRosW3Tableau_isWOrderThree : ¬ sspRosW3Tableau.IsWOrderThree :=
  ssprk3Family_not_isWOrderThree_of_ne_zero sspRosW3Tableau_isLowerGammaWithDiag
    sspGammaHat_ne_zero sspRosW3Tableau_alpha_eq sspRosW3Tableau_b_eq

end OrderAnalysis

end Papers.arxiv_2610_15775
