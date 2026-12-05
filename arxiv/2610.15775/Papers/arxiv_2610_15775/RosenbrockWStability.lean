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

public import Papers.arxiv_2610_15775.RosenbrockWSSP

/-!
# Stability Function, $L$-Stability, and Stiff Witness for the SSP Rosenbrock–W Method

Formalization of the linear stability derivation, $E$-polynomial nonnegativity, $A$-stability, and
$L$-stability of the three-stage SSP-based Rosenbrock–W tableau `sspRosW3Tableau`, following
Appendix A of Artiano, Rueda-Ramírez, Knoth, Ranocha, and Gassner,
*GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods*
(`arXiv:2610.15775`, `main.tex`).

## Main declarations

- `ssprk3Family_stabilityNumerator_det`, `ssprk3Family_tendsto_stabilityFunction_cobounded`,
  `ssprk3Family_tendsto_stabilityFunction_zero_iff`,
  `ssprk3Family_gamma_eq_sspRosW3Tableau_gamma`: general $R(\infty)$ formula, $L$-stability
  criterion, and unique coefficient determination for the SSPRK3 Rosenbrock–W family.
- `det_sspRosW3Tableau_stabilityPencil`, `det_sspRosW3Tableau_stabilityNumerator`,
  `sspRosW3Tableau_stabilityFunction`, `sspRosW3Tableau_stabilityFunction_factored`,
  `sspRosW3Tableau_ePolynomial`, `sspRosW3Tableau_ePolynomial_nonneg`,
  `sspRosW3Tableau_isAStable`, `norm_sspRosW3Tableau_stabilityFunction_lt_one_of_re_neg`,
  `sspRosW3Tableau_isLStable`: closed-form and factored stability function, $E$-polynomial
  nonnegativity, $A$-stability, and $L$-stability of `sspRosW3Tableau`.
- `sspRosW3Tableau_stiffLinear_witness`, `sspRosW3Tableau_stiffLinear_unitStep_witness`:
  concrete stiff linear ODE witness ($R(u) = -100 u$, $J = -100 I$) verifying unique transformed
  stage solvability, exact stability-function agreement, and strict damping $|R(-100)| < 1$.

## Source correspondence

- `main.tex`:
  - Appendix A: `ssprk3Family_stabilityNumerator_det`,
    `ssprk3Family_tendsto_stabilityFunction_cobounded`,
    `ssprk3Family_tendsto_stabilityFunction_zero_iff`,
    `ssprk3Family_gamma_eq_sspRosW3Tableau_gamma`, `det_sspRosW3Tableau_stabilityPencil`,
    `det_sspRosW3Tableau_stabilityNumerator`, `sspRosW3Tableau_stabilityFunction`,
    `sspRosW3Tableau_stabilityFunction_factored`, `sspRosW3Tableau_ePolynomial`,
    `sspRosW3Tableau_ePolynomial_nonneg`, `sspRosW3Tableau_isAStable`,
    `norm_sspRosW3Tableau_stabilityFunction_lt_one_of_re_neg`, `sspRosW3Tableau_isLStable`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Topology

open NumericalAnalysis

namespace Papers.arxiv_2610_15775

private lemma sq_sqrt_two' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma one_div_sqrt_two' : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  linarith [sq_sqrt_two']

private lemma one_sub_two_sspGammaHat' : 1 - 2 * sspGammaHat = Real.sqrt 2 * sspGammaHat := by
  rw [sspGammaHat_def, one_div_sqrt_two']
  linear_combination (1 / 2 : ℝ) * sq_sqrt_two'

/-! ### 1. Stability Function, $R(\infty)$, and $L$-Stability Criterion -/

section FamilyStability

/-- **Exact cubic stability numerator for the second-order SSPRK3 Rosenbrock–W family**: for any
`T` matching `shuOsherRK3Tableau` with constant-diagonal lower-triangular `gamma` and
`IsWOrderTwo`, the determinant numerator `P(z) = det(I - z (α + Γ) + z 1 bᵀ)` equals
`1 + (1 - 3 γ₀) z + (3 γ₀² - 3 γ₀ + 1/2) z² + c₃ z³` with
`c₃ = ((1 + γ₁₀)(1 + 4 γ₂₁) - 3 γ₀ (2 γ₀² - 4 γ₀ + 1)) / 6`. -/
theorem ssprk3Family_stabilityNumerator_det {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hα : T.alpha = shuOsherRK3Tableau.matrix)
    (hb : T.b = shuOsherRK3Tableau.weights) (h2 : T.IsWOrderTwo) (z : ℂ) :
    (T.stabilityButcher.stabilityPencil z +
        z • Matrix.vecMulVec 1 T.stabilityButcher.complexWeights).det =
      1 + (1 - 3 * (γ₀ : ℂ)) * z + (3 * (γ₀ : ℂ) ^ 2 - 3 * (γ₀ : ℂ) + 1 / 2) * z ^ 2 +
        (((1 + T.gamma 1 0) * (1 + 4 * T.gamma 2 1) -
            3 * γ₀ * (2 * γ₀ ^ 2 - 4 * γ₀ + 1)) / 6 : ℝ) * z ^ 3 := by
  have hord2_real := (ssprk3Family_isWOrderTwo_iff hγ hα hb).mp h2
  have hord2 :
      6 * (γ₀ : ℂ) + (T.gamma 1 0 : ℂ) + 4 * ((T.gamma 2 0 : ℂ) + (T.gamma 2 1 : ℂ)) = 0 := by
    exact_mod_cast hord2_real
  rw [RosenbrockWannerTableau.isLowerGammaWithDiag_iff] at hγ
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply,
    RosenbrockWannerTableau.stabilityButcher_matrix,
    RosenbrockWannerTableau.stabilityButcher_weights,
    smul_eq_mul, Matrix.one_apply, Fin.isValue, hα, hb,
    shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two, shuOsherRK3Tableau_matrix_one_zero,
    shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (le_refl (0 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (show (0 : Fin 3) ≤ 1 by decide),
    shuOsherRK3Tableau_matrix_of_le (show (0 : Fin 3) ≤ 2 by decide),
    shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 by decide),
    shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)),
    hγ.2 0, hγ.2 1, hγ.2 2,
    hγ.1 0 1 (by decide), hγ.1 0 2 (by decide), hγ.1 1 2 (by decide)]
  norm_num
  linear_combination (1 / 6 : ℂ) * (z ^ 2 - (γ₀ : ℂ) * z ^ 3) * hord2

/-- **Asymptotic limit `R(∞)` for the second-order SSPRK3 Rosenbrock–W family**: for any `T`
matching `shuOsherRK3Tableau` with constant-diagonal lower-triangular `gamma`, `γ₀ ≠ 0`, and
`IsWOrderTwo`, `R(z)` converges along `Bornology.cobounded ℂ` to
`-((1 + γ₁₀)(1 + 4 γ₂₁) - 3 γ₀ (2 γ₀² - 4 γ₀ + 1)) / (6 γ₀³)`. -/
theorem ssprk3Family_tendsto_stabilityFunction_cobounded {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0)
    (hα : T.alpha = shuOsherRK3Tableau.matrix) (hb : T.b = shuOsherRK3Tableau.weights)
    (h2 : T.IsWOrderTwo) :
    Filter.Tendsto T.stabilityButcher.stabilityFunction (Bornology.cobounded ℂ)
      (𝓝 (((-((1 + T.gamma 1 0) * (1 + 4 * T.gamma 2 1) -
          3 * γ₀ * (2 * γ₀ ^ 2 - 4 * γ₀ + 1)) / (6 * γ₀ ^ 3) : ℝ) : ℂ))) := by
  let c1 : ℂ := 1 - 3 * (γ₀ : ℂ)
  let c2 : ℂ := 3 * (γ₀ : ℂ) ^ 2 - 3 * (γ₀ : ℂ) + 1 / 2
  let c3R : ℝ := ((1 + T.gamma 1 0) * (1 + 4 * T.gamma 2 1) -
    3 * γ₀ * (2 * γ₀ ^ 2 - 4 * γ₀ + 1)) / 6
  let g : ℂ → ℂ := fun z ↦ (z⁻¹ ^ 3 + c1 * z⁻¹ ^ 2 + c2 * z⁻¹ + (c3R : ℂ)) / (z⁻¹ - (γ₀ : ℂ)) ^ 3
  have hinv : Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded
  have hnum : Filter.Tendsto (fun z : ℂ ↦ z⁻¹ ^ 3 + c1 * z⁻¹ ^ 2 + c2 * z⁻¹ + (c3R : ℂ))
      (Bornology.cobounded ℂ) (𝓝 (c3R : ℂ)) := by
    simpa only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      zero_add] using
      ((((hinv.pow 3).add ((hinv.pow 2).const_mul c1)).add (hinv.const_mul c2)).add
        tendsto_const_nhds)
  have hden : Filter.Tendsto (fun z : ℂ ↦ (z⁻¹ - (γ₀ : ℂ)) ^ 3) (Bornology.cobounded ℂ)
      (𝓝 ((0 - (γ₀ : ℂ)) ^ 3)) := (hinv.sub_const (γ₀ : ℂ)).pow 3
  have hden_ne : (0 - (γ₀ : ℂ)) ^ 3 ≠ 0 := by
    rw [zero_sub]
    exact pow_ne_zero 3 (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hγ₀))
  have hg : Filter.Tendsto g (Bornology.cobounded ℂ) (𝓝 ((c3R : ℂ) / (0 - (γ₀ : ℂ)) ^ 3)) :=
    hnum.div hden hden_ne
  have hlim_eq : (c3R : ℂ) / (0 - (γ₀ : ℂ)) ^ 3 =
      (((-((1 + T.gamma 1 0) * (1 + 4 * T.gamma 2 1) -
        3 * γ₀ * (2 * γ₀ ^ 2 - 4 * γ₀ + 1)) / (6 * γ₀ ^ 3) : ℝ) : ℂ)) := by
    dsimp only [c3R]
    have hγC : (γ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ₀
    push_cast
    field_simp [hγC]
    ring
  rw [hlim_eq] at hg
  refine hg.congr' ?_
  have hz_ne_ev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz h0
    subst h0
    norm_num at hz
  have hlin_ne_ev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 1 - (γ₀ : ℂ) * z ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) (|γ₀|⁻¹ + 1)] with z hz h0
    have hmul_eq : (γ₀ : ℂ) * z = 1 := by linear_combination -h0
    have hnorm1 : |γ₀| * ‖z‖ = 1 := by
      have hn := congrArg norm hmul_eq
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hn
    have hpos : 0 < |γ₀| := abs_pos.mpr hγ₀
    have hgt : 1 < |γ₀| * ‖z‖ := by
      calc
        (1 : ℝ) < 1 + |γ₀| := by linarith
        _ = |γ₀| * (|γ₀|⁻¹ + 1) := by field_simp [hpos.ne']
        _ ≤ |γ₀| * ‖z‖ := mul_le_mul_of_nonneg_left hz hpos.le
    linarith
  have hα_sl := ssprk3Family_isStrictlyLowerAlpha hα
  filter_upwards [hz_ne_ev, hlin_ne_ev] with z hz hlin
  have hdet_ne : (T.stabilityButcher.stabilityPencil z).det ≠ 0 := by
    rw [RosenbrockWannerTableau.det_stabilityButcher_stabilityPencil hα_sl hγ]
    exact pow_ne_zero 3 hlin
  rw [T.stabilityButcher.stabilityFunction_eq_det_div hdet_ne,
    RosenbrockWannerTableau.det_stabilityButcher_stabilityPencil hα_sl hγ,
    ssprk3Family_stabilityNumerator_det hγ hα hb h2 z]
  dsimp only [g, c1, c2, c3R]
  have hinv_sub : z⁻¹ - (γ₀ : ℂ) ≠ 0 := by
    intro h0
    apply hlin
    have hmul := congrArg (fun w : ℂ ↦ z * w) h0
    simp only [mul_sub, mul_inv_cancel₀ hz, mul_zero] at hmul
    linear_combination hmul
  field_simp [hz, hlin, hinv_sub]

/-- **Vanishing-at-infinity (`R(∞) = 0`) criterion for the second-order SSPRK3 Rosenbrock–W
family**: `lim_{|z| → ∞} R(z) = 0` iff `(1 + γ₁₀)(1 + 4 γ₂₁) = 3 γ₀ (2 γ₀² - 4 γ₀ + 1)`. -/
theorem ssprk3Family_tendsto_stabilityFunction_zero_iff {T : RosenbrockWannerTableau 3} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0)
    (hα : T.alpha = shuOsherRK3Tableau.matrix) (hb : T.b = shuOsherRK3Tableau.weights)
    (h2 : T.IsWOrderTwo) :
    Filter.Tendsto T.stabilityButcher.stabilityFunction (Bornology.cobounded ℂ) (𝓝 0) ↔
      (1 + T.gamma 1 0) * (1 + 4 * T.gamma 2 1) = 3 * γ₀ * (2 * γ₀ ^ 2 - 4 * γ₀ + 1) := by
  have hlim := ssprk3Family_tendsto_stabilityFunction_cobounded hγ hγ₀ hα hb h2
  constructor
  · intro h0
    have hseq : Filter.Tendsto (fun n : ℕ ↦ (n : ℂ)) Filter.atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_natCast_atTop_atTop (R := ℝ)
    have heqC := tendsto_nhds_unique (hlim.comp hseq) (h0.comp hseq)
    have heqR :
        -((1 + T.gamma 1 0) * (1 + 4 * T.gamma 2 1) - 3 * γ₀ * (2 * γ₀ ^ 2 - 4 * γ₀ + 1)) /
          (6 * γ₀ ^ 3) = 0 := Complex.ofReal_eq_zero.mp heqC
    have hden : 6 * γ₀ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hγ₀)
    have hnum : -((1 + T.gamma 1 0) * (1 + 4 * T.gamma 2 1) -
        3 * γ₀ * (2 * γ₀ ^ 2 - 4 * γ₀ + 1)) = 0 := (div_eq_zero_iff.mp heqR).resolve_right hden
    linarith
  · intro hcrit
    have hval :
        (((-((1 + T.gamma 1 0) * (1 + 4 * T.gamma 2 1) -
          3 * γ₀ * (2 * γ₀ ^ 2 - 4 * γ₀ + 1)) / (6 * γ₀ ^ 3) : ℝ) : ℂ)) = 0 := by
      rw [hcrit, sub_self, neg_zero, zero_div, Complex.ofReal_zero]
    rwa [hval] at hlim

/-- **Unique derivation of the `sspRosW3Tableau` `Γ` matrix**: any three-stage Rosenbrock–W
tableau with explicit part `shuOsherRK3Tableau` and constant diagonal `sspGammaHat` satisfying
`IsWOrderTwo`, the first order-3 $W$-condition (`R' J R`), and `R(∞) = 0` must satisfy
`T.gamma = sspRosW3Tableau.gamma`. -/
theorem ssprk3Family_gamma_eq_sspRosW3Tableau_gamma {T : RosenbrockWannerTableau 3}
    (hγ : T.IsLowerGammaWithDiag sspGammaHat) (hα : T.alpha = shuOsherRK3Tableau.matrix)
    (hb : T.b = shuOsherRK3Tableau.weights) (h2 : T.IsWOrderTwo)
    (h3a : (∑ i : Fin 3, ∑ j : Fin 3, T.b i * T.alpha i j * T.gammaRowSum j) = 0)
    (hinf : Filter.Tendsto T.stabilityButcher.stabilityFunction (Bornology.cobounded ℂ) (𝓝 0)) :
    T.gamma = sspRosW3Tableau.gamma := by
  have h10 : T.gamma 1 0 = 3 / Real.sqrt 2 - 3 := by
    have h := (ssprk3Family_order3_first_iff hγ hα hb).mp h3a
    rw [h, sspGammaHat_def]
    ring
  have h10_ne : 1 + T.gamma 1 0 ≠ 0 := by
    intro h0
    have hsq1 : (3 / Real.sqrt 2) ^ 2 = 4 := by
      have h3 : 3 / Real.sqrt 2 = 2 := by linarith [h10, h0]
      rw [h3]
      norm_num
    have hsq2 : (3 / Real.sqrt 2) ^ 2 = 9 / 2 := by
      rw [div_pow, sq_sqrt_two']
      norm_num
    linarith
  have hcrit := (ssprk3Family_tendsto_stabilityFunction_zero_iff hγ sspGammaHat_ne_zero
    hα hb h2).mp hinf
  rw [sspGammaHat_quadratic, mul_zero] at hcrit
  have h21 : T.gamma 2 1 = -(1 / 4) := by
    have hfac : 1 + 4 * T.gamma 2 1 = 0 := (mul_eq_zero.mp hcrit).resolve_left h10_ne
    linarith
  have h20 : T.gamma 2 0 = (3 * Real.sqrt 2 - 4) / 8 := by
    have hord2 := (ssprk3Family_isWOrderTwo_iff hγ hα hb).mp h2
    rw [h10, h21, sspGammaHat_def, one_div_sqrt_two'] at hord2
    have h3s : (3 : ℝ) / Real.sqrt 2 = 3 * (Real.sqrt 2 / 2) := by
      rw [← one_div_sqrt_two']; ring
    rw [h3s] at hord2
    linarith
  rw [RosenbrockWannerTableau.isLowerGammaWithDiag_iff] at hγ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hγ.2, hγ.1 0 1 (by decide), hγ.1 0 2 (by decide), hγ.1 1 2 (by decide), h10, h20, h21]

end FamilyStability

/-! ### 2. Closed-Form Stability Function, $E$-Polynomial, $A$-Stability, and $L$-Stability -/

section StabilityProof

/-- Determinant of the `sspRosW3Tableau` stability pencil: `det(I₃ - z (α + Γ)) = (1 - γ̂ z)³`. -/
theorem det_sspRosW3Tableau_stabilityPencil (z : ℂ) :
    (sspRosW3Tableau.stabilityButcher.stabilityPencil z).det =
      (1 - (sspGammaHat : ℂ) * z) ^ 3 :=
  RosenbrockWannerTableau.det_stabilityButcher_stabilityPencil
    sspRosW3Tableau_isStrictlyLowerAlpha sspRosW3Tableau_isLowerGammaWithDiag z

/-- Exact stability numerator polynomial for `sspRosW3Tableau`:
`det(I₃ - z (α + Γ) + z 1 bᵀ) = 1 + (1 - 3 γ̂) z (1 - z)`. -/
theorem det_sspRosW3Tableau_stabilityNumerator (z : ℂ) :
    (sspRosW3Tableau.stabilityButcher.stabilityPencil z +
        z • Matrix.vecMulVec 1 sspRosW3Tableau.stabilityButcher.complexWeights).det =
      1 + (1 - 3 * (sspGammaHat : ℂ)) * z * (1 - z) := by
  rw [ssprk3Family_stabilityNumerator_det sspRosW3Tableau_isLowerGammaWithDiag
    sspRosW3Tableau_alpha_eq sspRosW3Tableau_b_eq sspRosW3Tableau_isWOrderTwo z]
  simp only [sspRosW3Tableau_gamma_two_one]
  have hquad : 2 * (sspGammaHat : ℂ) ^ 2 - 4 * (sspGammaHat : ℂ) + 1 = 0 := by
    exact_mod_cast sspGammaHat_quadratic
  rw [sspGammaHat_quadratic]
  norm_num
  linear_combination (3 / 2 : ℂ) * z ^ 2 * hquad

/-- Closed-form stability function of `sspRosW3Tableau`: whenever `1 - γ̂ z ≠ 0`,
`R(z) = (1 + (1 - 3 γ̂) z (1 - z)) / (1 - γ̂ z)³`. -/
theorem sspRosW3Tableau_stabilityFunction {z : ℂ} (hz : 1 - (sspGammaHat : ℂ) * z ≠ 0) :
    sspRosW3Tableau.stabilityButcher.stabilityFunction z =
      (1 + (1 - 3 * (sspGammaHat : ℂ)) * z * (1 - z)) / (1 - (sspGammaHat : ℂ) * z) ^ 3 := by
  have hdet_ne : (sspRosW3Tableau.stabilityButcher.stabilityPencil z).det ≠ 0 := by
    rw [det_sspRosW3Tableau_stabilityPencil]
    exact pow_ne_zero 3 hz
  rw [sspRosW3Tableau.stabilityButcher.stabilityFunction_eq_det_div hdet_ne,
    det_sspRosW3Tableau_stabilityPencil, det_sspRosW3Tableau_stabilityNumerator]

/-- Factored rational form of the `sspRosW3Tableau` stability function: cancelling the common
factor `1 - γ̂ z` gives `R(z) = (1 + (1 - 2 γ̂) z) / (1 - γ̂ z)²` whenever `1 - γ̂ z ≠ 0`. -/
theorem sspRosW3Tableau_stabilityFunction_factored {z : ℂ} (hz : 1 - (sspGammaHat : ℂ) * z ≠ 0) :
    sspRosW3Tableau.stabilityButcher.stabilityFunction z =
      (1 + (1 - 2 * (sspGammaHat : ℂ)) * z) / (1 - (sspGammaHat : ℂ) * z) ^ 2 := by
  rw [sspRosW3Tableau_stabilityFunction hz]
  have hquad : 2 * (sspGammaHat : ℂ) ^ 2 - 4 * (sspGammaHat : ℂ) + 1 = 0 := by
    exact_mod_cast sspGammaHat_quadratic
  have hfac :
      1 + (1 - 3 * (sspGammaHat : ℂ)) * z * (1 - z) =
        (1 - (sspGammaHat : ℂ) * z) * (1 + (1 - 2 * (sspGammaHat : ℂ)) * z) := by
    linear_combination -z ^ 2 * hquad
  rw [hfac, show (1 - (sspGammaHat : ℂ) * z) ^ 3 =
    (1 - (sspGammaHat : ℂ) * z) * (1 - (sspGammaHat : ℂ) * z) ^ 2 by ring,
    mul_div_mul_left _ _ hz]

/-- **Exact $E$-polynomial identity** for `sspRosW3Tableau`:
`E(y) = |Q(i y)|² - |P(i y)|² = γ̂⁴ y⁴ + γ̂⁶ y⁶` for all `y : ℝ`. -/
theorem sspRosW3Tableau_ePolynomial (y : ℝ) :
    ‖(1 - (sspGammaHat : ℂ) * (Complex.I * y)) ^ 3‖ ^ 2 -
        ‖1 + (1 - 3 * (sspGammaHat : ℂ)) * (Complex.I * y) * (1 - Complex.I * y)‖ ^ 2 =
      sspGammaHat ^ 4 * y ^ 4 + sspGammaHat ^ 6 * y ^ 6 := by
  rw [norm_pow, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  linear_combination
    (-(3 : ℝ) * y ^ 2 + (sspGammaHat ^ 2 + 2 * sspGammaHat - 1) * y ^ 4) *
      sspGammaHat_quadratic

/-- Nonnegativity of the $E$-polynomial `E(y) ≥ 0` on the imaginary axis for all `y : ℝ`. -/
theorem sspRosW3Tableau_ePolynomial_nonneg (y : ℝ) :
    0 ≤ ‖(1 - (sspGammaHat : ℂ) * (Complex.I * y)) ^ 3‖ ^ 2 -
      ‖1 + (1 - 3 * (sspGammaHat : ℂ)) * (Complex.I * y) * (1 - Complex.I * y)‖ ^ 2 := by
  rw [sspRosW3Tableau_ePolynomial]
  positivity

private lemma sspRosW3Tableau_denom_re_pos {z : ℂ} (hz : z.re ≤ 0) :
    0 < (1 - (sspGammaHat : ℂ) * z).re := by
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith [sspGammaHat_pos]

private lemma sspRosW3Tableau_denom_ne_zero {z : ℂ} (hz : z.re ≤ 0) :
    1 - (sspGammaHat : ℂ) * z ≠ 0 := fun h0 ↦ by
  have hre := sspRosW3Tableau_denom_re_pos hz
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

private lemma sspRosW3Tableau_normSq_diff (z : ℂ) :
    let u : ℝ := -sspGammaHat * z.re
    let v : ℝ := sspGammaHat ^ 2 * z.im ^ 2
    ‖(1 - (sspGammaHat : ℂ) * z) ^ 2‖ ^ 2 - ‖1 + (1 - 2 * (sspGammaHat : ℂ)) * z‖ ^ 2 =
      (4 + 2 * Real.sqrt 2) * u + (2 * u + u ^ 2 + v) ^ 2 := by
  intro u v
  rw [norm_pow, ← pow_mul, pow_mul, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  dsimp only [u, v]
  have h12 := one_sub_two_sspGammaHat'
  have hsq : (1 - 2 * sspGammaHat) ^ 2 = 2 * sspGammaHat ^ 2 := by
    linear_combination sspGammaHat_quadratic
  linear_combination -2 * z.re * h12 - (z.re ^ 2 + z.im ^ 2) * hsq

/-- **`sspRosW3Tableau` is $A$-stable**: `(I₃ - z (α + Γ))` is nonsingular and `‖R(z)‖ ≤ 1`
throughout the closed left half-plane `Re(z) ≤ 0`. -/
theorem sspRosW3Tableau_isAStable : sspRosW3Tableau.stabilityButcher.IsAStable := by
  rw [ButcherTableau.isAStable_iff]
  intro z hz
  have hlin_ne : 1 - (sspGammaHat : ℂ) * z ≠ 0 := sspRosW3Tableau_denom_ne_zero hz
  have hdet_ne : (sspRosW3Tableau.stabilityButcher.stabilityPencil z).det ≠ 0 := by
    rw [det_sspRosW3Tableau_stabilityPencil]
    exact pow_ne_zero 3 hlin_ne
  refine ⟨hdet_ne, ?_⟩
  rw [sspRosW3Tableau_stabilityFunction_factored hlin_ne, norm_div]
  have hden_pos : 0 < ‖(1 - (sspGammaHat : ℂ) * z) ^ 2‖ :=
    norm_pos_iff.mpr (pow_ne_zero 2 hlin_ne)
  rw [div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) hden_pos.le]
  have hdiff := sspRosW3Tableau_normSq_diff z
  dsimp only at hdiff
  have hu : 0 ≤ -sspGammaHat * z.re := by nlinarith [sspGammaHat_pos]
  have hcoef : 0 ≤ 4 + 2 * Real.sqrt 2 := by positivity
  have hge : 0 ≤ (4 + 2 * Real.sqrt 2) * (-sspGammaHat * z.re) +
      (2 * (-sspGammaHat * z.re) + (-sspGammaHat * z.re) ^ 2 + sspGammaHat ^ 2 * z.im ^ 2) ^ 2 :=
    add_nonneg (mul_nonneg hcoef hu) (sq_nonneg _)
  linarith

/-- Strict stability contraction `‖R(z)‖ < 1` throughout the open left half-plane `Re(z) < 0`. -/
theorem norm_sspRosW3Tableau_stabilityFunction_lt_one_of_re_neg {z : ℂ} (hz : z.re < 0) :
    ‖sspRosW3Tableau.stabilityButcher.stabilityFunction z‖ < 1 := by
  have hlin_ne : 1 - (sspGammaHat : ℂ) * z ≠ 0 := sspRosW3Tableau_denom_ne_zero hz.le
  rw [sspRosW3Tableau_stabilityFunction_factored hlin_ne, norm_div]
  have hden_pos : 0 < ‖(1 - (sspGammaHat : ℂ) * z) ^ 2‖ :=
    norm_pos_iff.mpr (pow_ne_zero 2 hlin_ne)
  rw [div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) hden_pos.le]
  have hdiff := sspRosW3Tableau_normSq_diff z
  dsimp only at hdiff
  have hu : 0 < -sspGammaHat * z.re := by nlinarith [sspGammaHat_pos]
  have hcoef : 0 < 4 + 2 * Real.sqrt 2 := by positivity
  have hgt : 0 < (4 + 2 * Real.sqrt 2) * (-sspGammaHat * z.re) +
      (2 * (-sspGammaHat * z.re) + (-sspGammaHat * z.re) ^ 2 + sspGammaHat ^ 2 * z.im ^ 2) ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos hcoef hu) (sq_nonneg _)
  linarith

/-- **`sspRosW3Tableau` is $L$-stable**: it is $A$-stable and satisfies `lim_{|z| → ∞} R(z) = 0`. -/
theorem sspRosW3Tableau_isLStable : sspRosW3Tableau.stabilityButcher.IsLStable := by
  rw [ButcherTableau.isLStable_iff]
  refine ⟨sspRosW3Tableau_isAStable, ?_⟩
  rw [ssprk3Family_tendsto_stabilityFunction_zero_iff sspRosW3Tableau_isLowerGammaWithDiag
    sspGammaHat_ne_zero sspRosW3Tableau_alpha_eq sspRosW3Tableau_b_eq
    sspRosW3Tableau_isWOrderTwo]
  simp only [sspRosW3Tableau_gamma_two_one, sspGammaHat_quadratic]
  norm_num

end StabilityProof

/-! ### 3. Non-Vacuity Witness on a Stiff Linear ODE -/

section StiffLinearWitness

/-- **Stiff linear ODE non-vacuity witness**: on the stiff scalar system `R(u) = -100 • u` with
exact Jacobian `J = -100 • I` and any positive step size `dt > 0`, `sspRosW3Tableau` admits a
unique transformed stage solution `K`, whose update equals `R(-100 * dt).re • y₀` with strict
damping `‖R(-100 * dt)‖ < 1`. -/
theorem sspRosW3Tableau_stiffLinear_witness {dt : ℝ} (hdt : 0 < dt) (y₀ : Fin 1 → ℝ) :
    let R : (Fin 1 → ℝ) → Fin 1 → ℝ := fun u ↦ (-100 : ℝ) • u
    let J : Matrix (Fin 1) (Fin 1) ℝ := (-100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (∃! K : Fin 3 → Fin 1 → ℝ,
      sspRosW3Tableau.IsTransformedStageSol sspGammaHat R J dt y₀ K) ∧
    (∀ K : Fin 3 → Fin 1 → ℝ,
      sspRosW3Tableau.IsTransformedStageSol sspGammaHat R J dt y₀ K →
        sspRosW3Tableau.transformedUpdate y₀ K =
          (sspRosW3Tableau.stabilityButcher.stabilityFunction ((-100 * dt : ℝ) : ℂ)).re • y₀) ∧
    ‖sspRosW3Tableau.stabilityButcher.stabilityFunction ((-100 * dt : ℝ) : ℂ)‖ < 1 := by
  intro R J
  have hz_pos : 0 < 1 - sspGammaHat * (-100 * dt) := by nlinarith [sspGammaHat_pos]
  have hz_ne : 1 - sspGammaHat * (-100 * dt) ≠ 0 := hz_pos.ne'
  have hW : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - (sspGammaHat * dt) • J) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, J]
    exact isUnit_iff_ne_zero.mpr (by linarith)
  have huniq_mat := sspRosW3Tableau.existsUnique_isMatrixStageSol
    sspRosW3Tableau_isLowerGammaWithDiag (fun u _ ↦ R u) 0 y₀ 0 dt hW
  obtain ⟨Ktilde, hKtilde, hKtilde_uniq⟩ := huniq_mat
  have huniq_tr : ∃! K : Fin 3 → Fin 1 → ℝ,
      sspRosW3Tableau.IsTransformedStageSol sspGammaHat R J dt y₀ K := by
    refine ⟨sspRosW3Tableau.gammaMulStages Ktilde, ?_, fun K hK ↦ ?_⟩
    · exact (RosenbrockWannerTableau.isTransformedStageSol_iff_isMatrixStageSol
        sspRosW3Tableau_isStrictlyLowerAlpha sspRosW3Tableau_isLowerGammaWithDiag
        sspGammaHat_ne_zero hdt.ne' R J y₀ Ktilde).mpr hKtilde
    · have hKeq : K = sspRosW3Tableau.gammaMulStages (sspRosW3Tableau.gammaInvMulStages K) :=
        (sspRosW3Tableau.gammaMulStages_gammaInvMulStages
          sspRosW3Tableau_isLowerGammaWithDiag sspGammaHat_ne_zero K).symm
      have hmatK := (RosenbrockWannerTableau.isTransformedStageSol_iff_isMatrixStageSol
        sspRosW3Tableau_isStrictlyLowerAlpha sspRosW3Tableau_isLowerGammaWithDiag
        sspGammaHat_ne_zero hdt.ne' R J y₀ (sspRosW3Tableau.gammaInvMulStages K)).mp
        (hKeq ▸ hK)
      rw [hKeq, hKtilde_uniq _ hmatK]
  refine ⟨huniq_tr, fun K hK ↦ ?_, ?_⟩
  · exact RosenbrockWannerTableau.transformedUpdate_scalar_linear_eq_stabilityFunction
      sspRosW3Tableau_isStrictlyLowerAlpha sspRosW3Tableau_isLowerGammaWithDiag
      sspGammaHat_ne_zero hdt.ne' hz_ne hK
  · refine norm_sspRosW3Tableau_stabilityFunction_lt_one_of_re_neg ?_
    simp only [Complex.ofReal_re]
    linarith

/-- Concrete unit-step (`dt = 1`, `z = -100`) specialization of
`sspRosW3Tableau_stiffLinear_witness` on `R(u) = -100 • u` with `J = -100 • I`, showing unique
stage solvability, exact update agreement with `R(-100)`, and `‖R(-100)‖ < 1`. -/
theorem sspRosW3Tableau_stiffLinear_unitStep_witness (y₀ : Fin 1 → ℝ) :
    let R : (Fin 1 → ℝ) → Fin 1 → ℝ := fun u ↦ (-100 : ℝ) • u
    let J : Matrix (Fin 1) (Fin 1) ℝ := (-100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (∃! K : Fin 3 → Fin 1 → ℝ,
      sspRosW3Tableau.IsTransformedStageSol sspGammaHat R J 1 y₀ K) ∧
    (∀ K : Fin 3 → Fin 1 → ℝ,
      sspRosW3Tableau.IsTransformedStageSol sspGammaHat R J 1 y₀ K →
        sspRosW3Tableau.transformedUpdate y₀ K =
          (sspRosW3Tableau.stabilityButcher.stabilityFunction (-100)).re • y₀) ∧
    ‖sspRosW3Tableau.stabilityButcher.stabilityFunction (-100)‖ < 1 := by
  simpa using sspRosW3Tableau_stiffLinear_witness zero_lt_one y₀

end StiffLinearWitness

end Papers.arxiv_2610_15775
