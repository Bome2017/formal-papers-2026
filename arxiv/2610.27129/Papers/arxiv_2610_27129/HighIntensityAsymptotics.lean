module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Yarovaya, "Supercritical Branching
   Random Walks on Nested Lattices", arXiv:2610.27129, https://arxiv.org/abs/2610.27129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_27129.BranchingOperator
public import Papers.arxiv_2610_27129.CubeIntegral
public import Papers.arxiv_2610_27129.GreenFunction
public import Papers.arxiv_2610_27129.NestedWalk

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# High-Intensity Asymptotics of the Principal Eigenvalue

This module establishes the high-intensity asymptotic expansion of the principal positive
eigenvalue `λ_0(d, β)` of the single-source branching random walk evolution operator
`ℋ_β = 𝒜_d + β 𝒱_0` as `β → ∞`, proved under standard Lean axioms.

Introducing the rescaled variables `τ = β⁻¹` and `γ = τ λ`, the eigenvalue equation
`G_λ(d, 0) = β⁻¹` becomes `\tilde{F}(γ, τ) = 1`, where
`\tilde{F}(γ, τ) = (2π)^{-d} ∫_{[-π, π]^d} (γ - τ ϕ_d(θ))⁻¹ dθ`.
We compute the cube average `(2π)^{-d} ∫_{[-π, π]^d} ϕ_d(θ) dθ = a_d(0)` and the partial
derivatives of `\tilde{F}`, obtain explicit two-sided quadratic remainder bounds for the rescaled
eigenvalue `γ(d, τ) = τ λ_0(d, τ⁻¹)` near `τ = 0⁺`, and deduce the asymptotic expansion
`λ_0(d, β) = β + a_d(0) + O(β⁻¹)` as `β → ∞` together with the limiting eigenvalue gap
`lim_{β → ∞} (λ_0(d₁, β) - λ_0(d₂, β)) = a_{d₁}(0) - a_{d₂}(0)`. Because the arguments depend only
on `IsLatticeRateMatrix`, they cover both the finite-variance and heavy-tail regimes uniformly.

## Main declarations

- `Papers.arxiv_2610_27129.rescaledGreen`,
  `Papers.arxiv_2610_27129.rescaledGreen_one_zero`,
  `Papers.arxiv_2610_27129.rescaledGreen_eq_mul_greenFunctionZero`,
  `Papers.arxiv_2610_27129.greenFunctionZero_eq_inv_iff_rescaledGreen`: rescaled Green's function
  `\tilde{F}(γ, τ)` and change-of-variables equivalence with `G_λ(d, 0) = β⁻¹`.
- `Papers.arxiv_2610_27129.cubeAvg_fourierSymbol`,
  `Papers.arxiv_2610_27129.hasDerivAt_rescaledGreen_gamma`,
  `Papers.arxiv_2610_27129.hasDerivAt_rescaledGreen_gamma_one_zero`,
  `Papers.arxiv_2610_27129.hasDerivAt_rescaledGreen_tau`,
  `Papers.arxiv_2610_27129.hasDerivAt_rescaledGreen_tau_one_zero`: Fourier symbol cube average
  and partial derivatives of `\tilde{F}` in `γ` and `τ`.
- `Papers.arxiv_2610_27129.rescaledEigenvalue`,
  `Papers.arxiv_2610_27129.rescaledGreen_rescaledEigenvalue`,
  `Papers.arxiv_2610_27129.rescaledEigenvalue_bounds`,
  `Papers.arxiv_2610_27129.rescaledEigenvalue_remainder_bound`,
  `Papers.arxiv_2610_27129.hasDerivWithinAt_rescaledEigenvalue_zero`,
  `Papers.arxiv_2610_27129.rescaledEigenvalue_isBigO`: implicit solution `γ(d, τ)` and its
  right-hand expansion `γ(d, τ) = 1 + a_d(0) τ + O(τ²)` as `τ → 0⁺`.
- `Papers.arxiv_2610_27129.principalEigenvalue_asymptotic_bound`,
  `Papers.arxiv_2610_27129.theorem_T7_general`,
  `Papers.arxiv_2610_27129.corollary_C3_diff_tendsto`,
  `Papers.arxiv_2610_27129.corollary_C3_dim_one`: high-intensity expansion
  `λ_0(d, β) = β + a_d(0) + O(β⁻¹)` and limiting high-intensity eigenvalue gaps.

## Source correspondence

- `Nestedlattices.tex` (`arXiv:2610.27129`, Section `\label{S:4}`):
  - Equations `\eqref{eq:varchange}` and `\eqref{E:DefF}`: `rescaledGreen`,
    `rescaledGreen_one_zero`, `rescaledGreen_eq_mul_greenFunctionZero`,
    `greenFunctionZero_eq_inv_iff_rescaledGreen`.
  - Equation `\eqref{F:prime tau}` and partial derivatives of `\tilde{F}`:
    `cubeAvg_fourierSymbol`, `hasDerivAt_rescaledGreen_gamma`,
    `hasDerivAt_rescaledGreen_gamma_one_zero`, `hasDerivAt_rescaledGreen_tau`,
    `hasDerivAt_rescaledGreen_tau_one_zero`.
  - Equations `\eqref{E:Fimplicit}` and `\eqref{E:gamma tau}`: `rescaledEigenvalue`,
    `rescaledGreen_rescaledEigenvalue`, `rescaledEigenvalue_bounds`,
    `rescaledEigenvalue_remainder_bound`, `hasDerivWithinAt_rescaledEigenvalue_zero`,
    `rescaledEigenvalue_isBigO`.
  - Theorem `\label{T:7}`: `principalEigenvalue_asymptotic_bound`, `theorem_T7_general`.
  - Corollary `\label{C:3}`: `corollary_C3_diff_tendsto`, `corollary_C3_dim_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_27129

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Real Asymptotics

/-! ### Rescaled Green's Function and Change of Variables -/

section RescaledGreen

/-- Rescaled Green's function
`\tilde{F}(γ, τ) = (2π)^{-d} ∫_{[-π, π]^d} (γ - τ ϕ_d(θ))⁻¹ dθ`. -/
def rescaledGreen {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (γ τ : ℝ) : ℝ :=
  cubeAvg d (fun θ ↦ (γ - τ * fourierSymbol A θ)⁻¹)

/-- Definitional unfolding of `rescaledGreen`. -/
theorem rescaledGreen_def {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (γ τ : ℝ) :
    rescaledGreen A γ τ = cubeAvg d (fun θ ↦ (γ - τ * fourierSymbol A θ)⁻¹) := by
  rfl

/-- Evaluation of the rescaled Green's function at `(γ, τ) = (1, 0)`. -/
@[simp]
theorem rescaledGreen_one_zero {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) :
    rescaledGreen A 1 0 = 1 := by
  simp [rescaledGreen_def, cubeAvg_const]

/-- Change-of-variables identity `\tilde{F}(β⁻¹ λ, β⁻¹) = β G_λ(d, 0)`. -/
theorem rescaledGreen_eq_mul_greenFunctionZero {d : ℕ}
    (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (β lam : ℝ) :
    rescaledGreen A (β⁻¹ * lam) β⁻¹ = β * greenFunctionZero A lam := by
  rw [rescaledGreen_def, greenFunctionZero_def, ← cubeAvg_const_mul]
  congr 1
  funext θ
  rw [← mul_sub, mul_inv, inv_inv]

/-- Equivalence between `G_λ(d, 0) = β⁻¹` and `\tilde{F}(β⁻¹ λ, β⁻¹) = 1` for `β > 0`. -/
theorem greenFunctionZero_eq_inv_iff_rescaledGreen {d : ℕ}
    (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) {β : ℝ} (hβ : 0 < β) (lam : ℝ) :
    greenFunctionZero A lam = β⁻¹ ↔ rescaledGreen A (β⁻¹ * lam) β⁻¹ = 1 := by
  rw [rescaledGreen_eq_mul_greenFunctionZero]
  constructor
  · intro h
    rw [h, mul_inv_cancel₀ hβ.ne']
  · intro h
    exact eq_inv_of_mul_eq_one_right h

end RescaledGreen

/-! ### Cube Average of the Fourier Symbol and Partial Derivatives of `\tilde{F}` -/

section Derivatives

private lemma abs_fourierSymbol_le {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (θ : Fin d → ℝ) :
    |fourierSymbol A θ| ≤ 2 * |reducedRate A 0| := by
  rw [abs_of_nonpos (fourierSymbol_nonpos hA θ)]
  linarith [neg_two_mul_abs_le_fourierSymbol hA θ]

/-- The normalized cube average of the Fourier symbol `ϕ_d` equals the holding rate `a_d(0)`. -/
theorem cubeAvg_fourierSymbol {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    cubeAvg d (fourierSymbol A) = reducedRate A 0 := by
  classical
  let g : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun x θ ↦
    reducedRate A x * Real.cos (latticeInner x θ)
  have hpt : ∀ θ : Fin d → ℝ, fourierSymbol A θ = ∑' x : Fin d → ℤ, g x θ := by
    intro θ
    rw [fourierSymbol_eq_tsum_cos hA θ]
    refine tsum_congr fun x ↦ ?_
    simp [g, latticeInner_def]
  have hg_meas : ∀ x : Fin d → ℤ,
      AEStronglyMeasurable (g x) (volume.restrict (fourierCube d)) := by
    intro x
    refine (continuous_const.mul (Real.continuous_cos.comp ?_)).aestronglyMeasurable
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hg_enorm : ∀ x : Fin d → ℤ, ∀ θ : Fin d → ℝ,
      ‖g x θ‖ₑ ≤ ENNReal.ofReal |reducedRate A x| := by
    intro x θ
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [g]
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hg_lint : ∑' x : Fin d → ℤ, ∫⁻ θ in fourierCube d, ‖g x θ‖ₑ ≠ ⊤ := by
    have hle :
        (∑' x : Fin d → ℤ, ∫⁻ θ in fourierCube d, ‖g x θ‖ₑ) ≤
          ∑' x : Fin d → ℤ, ENNReal.ofReal |reducedRate A x| *
            MeasureTheory.volume (fourierCube d) := by
      refine tsum_le_tsum fun x ↦ ?_
      calc
        ∫⁻ θ in fourierCube d, ‖g x θ‖ₑ ≤
            ∫⁻ _θ in fourierCube d, ENNReal.ofReal |reducedRate A x| :=
          lintegral_mono (hg_enorm x)
        _ = ENNReal.ofReal |reducedRate A x| * MeasureTheory.volume (fourierCube d) :=
          setLIntegral_const _ _
    refine (lt_of_le_of_lt hle ?_).ne
    rw [ENNReal.tsum_mul_right, volume_fourierCube]
    refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (summable_abs_reducedRate hA)]
    exact ENNReal.ofReal_lt_top
  have havg :
      cubeAvg d (fourierSymbol A) =
        ∑' x : Fin d → ℤ, reducedRate A x * cubeAvg d (fun θ ↦ Real.cos (latticeInner x θ)) := by
    simp_rw [cubeAvg_def, hpt]
    rw [integral_tsum hg_meas hg_lint, ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    dsimp [g]
    rw [integral_const_mul]
    ring
  rw [havg]
  have hterm :
      (fun x : Fin d → ℤ ↦ reducedRate A x * cubeAvg d (fun θ ↦ Real.cos (latticeInner x θ))) =
        fun x ↦ if x = 0 then reducedRate A 0 else 0 := by
    funext x
    rw [cubeAvg_cos_latticeInner]
    split_ifs with hx
    · subst hx
      simp
    · simp
  rw [hterm, tsum_ite_eq]

/-- Partial derivative of `\tilde{F}(γ, τ)` with respect to `γ` for `γ > 0` and `τ ≥ 0`. -/
theorem hasDerivAt_rescaledGreen_gamma {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) :
    HasDerivAt (fun g ↦ rescaledGreen A g τ)
      (-cubeAvg d (fun θ ↦ ((γ - τ * fourierSymbol A θ) ^ 2)⁻¹)) γ := by
  let F : ℝ → (Fin d → ℝ) → ℝ := fun g θ ↦ (g - τ * fourierSymbol A θ)⁻¹
  let F' : ℝ → (Fin d → ℝ) → ℝ := fun g θ ↦ -(((g - τ * fourierSymbol A θ) ^ 2)⁻¹)
  have hdenom : ∀ g ∈ Metric.ball γ (γ / 2), ∀ θ : Fin d → ℝ,
      γ / 2 < g - τ * fourierSymbol A θ := by
    intro g hg θ
    rw [Metric.mem_ball, Real.dist_eq] at hg
    have hg_gt : γ / 2 < g := by linarith [(abs_lt.mp hg).1]
    have hτphi : τ * fourierSymbol A θ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hτ (fourierSymbol_nonpos hA θ)
    linarith
  have hF_meas : ∀ᶠ g in 𝓝 γ,
      AEStronglyMeasurable (F g) (volume.restrict (fourierCube d)) := by
    filter_upwards [Metric.ball_mem_nhds γ (half_pos hγ)] with g hg
    have hcont : Continuous (F g) :=
      (continuous_const.sub (continuous_const.mul (continuous_fourierSymbol hA))).inv₀ fun θ ↦
        ((half_pos hγ).trans (hdenom g hg θ)).ne'
    exact hcont.aestronglyMeasurable
  have hF_int : IntegrableOn (F γ) (fourierCube d) := by
    have hcont : Continuous (F γ) :=
      (continuous_const.sub (continuous_const.mul (continuous_fourierSymbol hA))).inv₀ fun θ ↦
        ((half_pos hγ).trans (hdenom γ (Metric.mem_ball_self (half_pos hγ)) θ)).ne'
    exact hcont.continuousOn.integrableOn_compact (isCompact_fourierCube d)
  have hF'_meas : AEStronglyMeasurable (F' γ) (volume.restrict (fourierCube d)) := by
    have hcont : Continuous (F' γ) :=
      (((continuous_const.sub (continuous_const.mul (continuous_fourierSymbol hA))).pow 2).inv₀
        fun θ ↦ pow_ne_zero 2
          ((half_pos hγ).trans (hdenom γ (Metric.mem_ball_self (half_pos hγ)) θ)).ne').neg
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ θ ∂(volume.restrict (fourierCube d)),
      ∀ g ∈ Metric.ball γ (γ / 2), ‖F' g θ‖ ≤ ((γ / 2) ^ 2)⁻¹ := by
    refine Filter.Eventually.of_forall fun θ g hg ↦ ?_
    have hd_gt : γ / 2 < g - τ * fourierSymbol A θ := hdenom g hg θ
    have hsq_pos : 0 < (γ / 2) ^ 2 := sq_pos_of_pos (half_pos hγ)
    have hsq_le : (γ / 2) ^ 2 ≤ (g - τ * fourierSymbol A θ) ^ 2 :=
      pow_le_pow_left₀ (half_pos hγ).le hd_gt.le 2
    dsimp [F']
    rw [abs_neg, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hsq_pos hsq_le))]
    exact inv_anti₀ hsq_pos hsq_le
  have hbound_int : IntegrableOn (fun _ : Fin d → ℝ ↦ ((γ / 2) ^ 2)⁻¹) (fourierCube d) := by
    refine integrableOn_const (hs := ?_)
    rw [volume_fourierCube]
    exact ENNReal.ofReal_ne_top
  have hdiff : ∀ᵐ θ ∂(volume.restrict (fourierCube d)),
      ∀ g ∈ Metric.ball γ (γ / 2), HasDerivAt (fun u ↦ F u θ) (F' g θ) g := by
    refine Filter.Eventually.of_forall fun θ g hg ↦ ?_
    have hne : g - τ * fourierSymbol A θ ≠ 0 := ((half_pos hγ).trans (hdenom g hg θ)).ne'
    have hsub : HasDerivAt (fun u : ℝ ↦ u - τ * fourierSymbol A θ) 1 g :=
      (hasDerivAt_id g).sub_const (τ * fourierSymbol A θ)
    convert hsub.inv hne using 1
    dsimp [F']
    ring
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds γ (half_pos hγ)) hF_meas hF_int hF'_meas hbound hbound_int hdiff
  have hscaled := hderiv.2.const_mul ((2 * Real.pi) ^ (-(d : ℝ)))
  have heq_val :
      (2 * Real.pi) ^ (-(d : ℝ)) * ∫ θ in fourierCube d, F' γ θ =
        -cubeAvg d (fun θ ↦ ((γ - τ * fourierSymbol A θ) ^ 2)⁻¹) := by
    dsimp [F']
    rw [integral_neg, mul_neg, cubeAvg_def]
  rw [heq_val] at hscaled
  simpa only [rescaledGreen_def, cubeAvg_def, F] using hscaled

/-- Partial derivative `\tilde{F}'_γ(1, 0) = -1`. -/
theorem hasDerivAt_rescaledGreen_gamma_one_zero {d : ℕ}
    (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) :
    HasDerivAt (fun g ↦ rescaledGreen A g 0) (-1) 1 := by
  have hfn : (fun g : ℝ ↦ rescaledGreen A g 0) = fun g ↦ g⁻¹ := by
    funext g
    simp [rescaledGreen_def, cubeAvg_const]
  rw [hfn]
  simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)

/-- Partial derivative of `\tilde{F}(γ, τ)` with respect to `τ` for `γ > 0` and `τ ≥ 0`. -/
theorem hasDerivAt_rescaledGreen_tau {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) :
    HasDerivAt (fun t ↦ rescaledGreen A γ t)
      (cubeAvg d (fun θ ↦ fourierSymbol A θ / (γ - τ * fourierSymbol A θ) ^ 2)) τ := by
  let M : ℝ := 2 * |reducedRate A 0|
  have hM_pos : 0 < M := mul_pos two_pos (abs_pos.mpr (reducedRate_zero_neg hA).ne)
  let ε : ℝ := γ / (2 * M)
  have hε_pos : 0 < ε := div_pos hγ (mul_pos two_pos hM_pos)
  let F : ℝ → (Fin d → ℝ) → ℝ := fun t θ ↦ (γ - t * fourierSymbol A θ)⁻¹
  let F' : ℝ → (Fin d → ℝ) → ℝ :=
    fun t θ ↦ fourierSymbol A θ / (γ - t * fourierSymbol A θ) ^ 2
  have hdenom : ∀ t ∈ Metric.ball τ ε, ∀ θ : Fin d → ℝ,
      γ / 2 ≤ γ - t * fourierSymbol A θ := by
    intro t ht θ
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hτphi : τ * fourierSymbol A θ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hτ (fourierSymbol_nonpos hA θ)
    have hpert : (t - τ) * fourierSymbol A θ ≤ γ / 2 := by
      calc
        (t - τ) * fourierSymbol A θ ≤ |(t - τ) * fourierSymbol A θ| := le_abs_self _
        _ = |t - τ| * |fourierSymbol A θ| := abs_mul _ _
        _ ≤ ε * M := mul_le_mul ht.le (abs_fourierSymbol_le hA θ) (abs_nonneg _) hε_pos.le
        _ = γ / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
    have hsplit : γ - t * fourierSymbol A θ =
        γ - τ * fourierSymbol A θ - (t - τ) * fourierSymbol A θ := by ring
    linarith
  have hF_meas : ∀ᶠ t in 𝓝 τ,
      AEStronglyMeasurable (F t) (volume.restrict (fourierCube d)) := by
    filter_upwards [Metric.ball_mem_nhds τ hε_pos] with t ht
    have hcont : Continuous (F t) :=
      (continuous_const.sub (continuous_const.mul (continuous_fourierSymbol hA))).inv₀ fun θ ↦
        (lt_of_lt_of_le (half_pos hγ) (hdenom t ht θ)).ne'
    exact hcont.aestronglyMeasurable
  have hF_int : IntegrableOn (F τ) (fourierCube d) := by
    have hcont : Continuous (F τ) :=
      (continuous_const.sub (continuous_const.mul (continuous_fourierSymbol hA))).inv₀ fun θ ↦
        (lt_of_lt_of_le (half_pos hγ) (hdenom τ (Metric.mem_ball_self hε_pos) θ)).ne'
    exact hcont.continuousOn.integrableOn_compact (isCompact_fourierCube d)
  have hF'_meas : AEStronglyMeasurable (F' τ) (volume.restrict (fourierCube d)) := by
    have hcont : Continuous (F' τ) :=
      (continuous_fourierSymbol hA).div
        ((continuous_const.sub (continuous_const.mul (continuous_fourierSymbol hA))).pow 2)
        fun θ ↦ pow_ne_zero 2
          (lt_of_lt_of_le (half_pos hγ) (hdenom τ (Metric.mem_ball_self hε_pos) θ)).ne'
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ θ ∂(volume.restrict (fourierCube d)),
      ∀ t ∈ Metric.ball τ ε, ‖F' t θ‖ ≤ M / (γ / 2) ^ 2 := by
    refine Filter.Eventually.of_forall fun θ t ht ↦ ?_
    have hd_ge : γ / 2 ≤ γ - t * fourierSymbol A θ := hdenom t ht θ
    have hsq_pos : 0 < (γ / 2) ^ 2 := sq_pos_of_pos (half_pos hγ)
    have hsq_le : (γ / 2) ^ 2 ≤ (γ - t * fourierSymbol A θ) ^ 2 :=
      pow_le_pow_left₀ (half_pos hγ).le hd_ge 2
    dsimp [F']
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hsq_pos hsq_le)]
    calc
      |fourierSymbol A θ| / (γ - t * fourierSymbol A θ) ^ 2 ≤
          M / (γ - t * fourierSymbol A θ) ^ 2 :=
        div_le_div_of_nonneg_right (abs_fourierSymbol_le hA θ) (lt_of_lt_of_le hsq_pos hsq_le).le
      _ ≤ M / (γ / 2) ^ 2 :=
        div_le_div_of_nonneg_left hM_pos.le hsq_pos hsq_le
  have hbound_int : IntegrableOn (fun _ : Fin d → ℝ ↦ M / (γ / 2) ^ 2) (fourierCube d) := by
    refine integrableOn_const (hs := ?_)
    rw [volume_fourierCube]
    exact ENNReal.ofReal_ne_top
  have hdiff : ∀ᵐ θ ∂(volume.restrict (fourierCube d)),
      ∀ t ∈ Metric.ball τ ε, HasDerivAt (fun u ↦ F u θ) (F' t θ) t := by
    refine Filter.Eventually.of_forall fun θ t ht ↦ ?_
    have hne : γ - t * fourierSymbol A θ ≠ 0 :=
      (lt_of_lt_of_le (half_pos hγ) (hdenom t ht θ)).ne'
    have hmul : HasDerivAt (fun u : ℝ ↦ u * fourierSymbol A θ) (fourierSymbol A θ) t := by
      simpa using (hasDerivAt_id t).mul_const (fourierSymbol A θ)
    have hsub : HasDerivAt (fun u : ℝ ↦ γ - u * fourierSymbol A θ) (-fourierSymbol A θ) t := by
      simpa using hmul.const_sub γ
    convert hsub.inv hne using 1
    dsimp [F']
    ring
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds τ hε_pos) hF_meas hF_int hF'_meas hbound hbound_int hdiff
  simpa only [rescaledGreen_def, cubeAvg_def, F, F'] using
    hderiv.2.const_mul ((2 * Real.pi) ^ (-(d : ℝ)))

/-- Partial derivative `\tilde{F}'_τ(1, 0) = a_d(0)`. -/
theorem hasDerivAt_rescaledGreen_tau_one_zero {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A) :
    HasDerivAt (fun t ↦ rescaledGreen A 1 t) (reducedRate A 0) 0 := by
  have h := hasDerivAt_rescaledGreen_tau hA zero_lt_one le_rfl
  simpa [cubeAvg_fourierSymbol hA] using h

end Derivatives

/-! ### Implicit Rescaled Eigenvalue `γ(d, τ)` and Right-Hand Expansion -/

section RescaledEigenvalue

/-- Rescaled principal eigenvalue `γ(d, τ) = τ λ_0(d, τ⁻¹)` for `τ ≠ 0`, with `γ(d, 0) = 1`. -/
def rescaledEigenvalue {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (τ : ℝ) : ℝ :=
  if τ = 0 then 1 else τ * principalEigenvalue A τ⁻¹

/-- Definitional unfolding of `rescaledEigenvalue`. -/
theorem rescaledEigenvalue_def {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (τ : ℝ) :
    rescaledEigenvalue A τ = if τ = 0 then 1 else τ * principalEigenvalue A τ⁻¹ := by
  rfl

/-- Evaluation of the rescaled principal eigenvalue at `τ = 0`. -/
@[simp]
theorem rescaledEigenvalue_zero {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) :
    rescaledEigenvalue A 0 = 1 := by
  simp [rescaledEigenvalue_def]

/-- Implicit equation `\tilde{F}(γ(d, τ), τ) = 1` for `0 < τ < (2 |a_d(0)|)⁻¹`. -/
theorem rescaledGreen_rescaledEigenvalue {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < (2 * |reducedRate A 0|)⁻¹) :
    rescaledGreen A (rescaledEigenvalue A τ) τ = 1 := by
  have hpos_a : 0 < 2 * |reducedRate A 0| :=
    mul_pos two_pos (abs_pos.mpr (reducedRate_zero_neg hA).ne)
  have hβ_pos : 0 < τ⁻¹ := inv_pos.mpr hτ0
  have hβ_gt : 2 * |reducedRate A 0| < τ⁻¹ := (lt_inv_comm₀ hpos_a hτ0).mpr hτ1
  have hsuper : criticalIntensity A < τ⁻¹ := (criticalIntensity_le_two_mul_abs hA).trans_lt hβ_gt
  have hG : greenFunctionZero A (principalEigenvalue A τ⁻¹) = (τ⁻¹)⁻¹ :=
    greenFunctionZero_principalEigenvalue hA hβ_pos hsuper
  have hF := (greenFunctionZero_eq_inv_iff_rescaledGreen A hβ_pos _).mp hG
  rw [rescaledEigenvalue_def, ite_eq_right_iff.mpr fun h ↦ absurd h hτ0.ne']
  simpa only [inv_inv] using hF

/-- Two-sided linear bounds `1 - 2 |a_d(0)| τ ≤ γ(d, τ) < 1` for `0 < τ < (2 |a_d(0)|)⁻¹`. -/
theorem rescaledEigenvalue_bounds {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < (2 * |reducedRate A 0|)⁻¹) :
    1 - 2 * |reducedRate A 0| * τ ≤ rescaledEigenvalue A τ ∧ rescaledEigenvalue A τ < 1 := by
  have hpos_a : 0 < 2 * |reducedRate A 0| :=
    mul_pos two_pos (abs_pos.mpr (reducedRate_zero_neg hA).ne)
  have hβ_pos : 0 < τ⁻¹ := inv_pos.mpr hτ0
  have hβ_gt : 2 * |reducedRate A 0| < τ⁻¹ := (lt_inv_comm₀ hpos_a hτ0).mpr hτ1
  have hsuper : criticalIntensity A < τ⁻¹ := (criticalIntensity_le_two_mul_abs hA).trans_lt hβ_gt
  have hlo : τ⁻¹ - 2 * |reducedRate A 0| ≤ principalEigenvalue A τ⁻¹ :=
    sub_two_mul_abs_le_principalEigenvalue hA hβ_gt
  have hhi : principalEigenvalue A τ⁻¹ < τ⁻¹ := principalEigenvalue_lt hA hβ_pos hsuper
  rw [rescaledEigenvalue_def, ite_eq_right_iff.mpr fun h ↦ absurd h hτ0.ne']
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlo hτ0.le
    have hsimp : τ * (τ⁻¹ - 2 * |reducedRate A 0|) = 1 - 2 * |reducedRate A 0| * τ := by
      rw [mul_sub, mul_inv_cancel₀ hτ0.ne']
      ring
    linarith
  · have hmul := mul_lt_mul_of_pos_left hhi hτ0
    rwa [mul_inv_cancel₀ hτ0.ne'] at hmul

/-- Quantitative second-order remainder bounds
`0 ≤ γ(d, τ) - (1 + a_d(0) τ) ≤ 6 |a_d(0)|² τ²` for `0 < τ ≤ (8 |a_d(0)|)⁻¹`. -/
theorem rescaledEigenvalue_remainder_bound {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : 8 * |reducedRate A 0| * τ ≤ 1) :
    0 ≤ rescaledEigenvalue A τ - (1 + reducedRate A 0 * τ) ∧
      rescaledEigenvalue A τ - (1 + reducedRate A 0 * τ) ≤
        6 * |reducedRate A 0| ^ 2 * τ ^ 2 := by
  have ha_pos : 0 < |reducedRate A 0| := abs_pos.mpr (reducedRate_zero_neg hA).ne
  have hτ_small : τ < (2 * |reducedRate A 0|)⁻¹ := by
    rw [lt_inv_comm₀ hτ0 (mul_pos two_pos ha_pos)]
    have hmul : 2 * |reducedRate A 0| * τ < 1 := by nlinarith
    have hdiv := (lt_div_iff₀ hτ0).mpr hmul
    simpa only [one_div] using hdiv
  let γ : ℝ := rescaledEigenvalue A τ
  have hF : rescaledGreen A γ τ = 1 := rescaledGreen_rescaledEigenvalue hA hτ0 hτ_small
  have hbounds : 1 - 2 * |reducedRate A 0| * τ ≤ γ ∧ γ < 1 :=
    rescaledEigenvalue_bounds hA hτ0 hτ_small
  let u : (Fin d → ℝ) → ℝ := fun θ ↦ (1 - γ) + τ * fourierSymbol A θ
  have hu_abs : ∀ θ : Fin d → ℝ, |u θ| ≤ 2 * |reducedRate A 0| * τ := by
    intro θ
    have h1 : 0 < 1 - γ := sub_pos.mpr hbounds.2
    have h2 : 1 - γ ≤ 2 * |reducedRate A 0| * τ := by linarith [hbounds.1]
    have h3 : -2 * |reducedRate A 0| * τ ≤ τ * fourierSymbol A θ := by
      have hphi := neg_two_mul_abs_le_fourierSymbol hA θ
      nlinarith
    have h4 : τ * fourierSymbol A θ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hτ0.le (fourierSymbol_nonpos hA θ)
    rw [abs_le]
    dsimp [u]
    constructor <;> linarith
  have h1mu : ∀ θ : Fin d → ℝ, (3 / 4 : ℝ) ≤ 1 - u θ := by
    intro θ
    have hle : u θ ≤ 2 * |reducedRate A 0| * τ := (abs_le.mp (hu_abs θ)).2
    linarith
  have h_id : ∀ θ : Fin d → ℝ,
      (γ - τ * fourierSymbol A θ)⁻¹ = (1 + u θ) + u θ ^ 2 / (1 - u θ) := by
    intro θ
    have hden_eq : γ - τ * fourierSymbol A θ = 1 - u θ := by dsimp [u]; ring
    have hne : 1 - u θ ≠ 0 := by linarith [h1mu θ]
    rw [hden_eq]
    field_simp [hne]
    ring
  have hu_cont : Continuous u :=
    continuous_const.add (continuous_const.mul (continuous_fourierSymbol hA))
  have hint_lin : IntegrableOn (fun θ ↦ 1 + u θ) (fourierCube d) :=
    (continuous_const.add hu_cont).continuousOn.integrableOn_compact (isCompact_fourierCube d)
  have hint_rem : IntegrableOn (fun θ ↦ u θ ^ 2 / (1 - u θ)) (fourierCube d) := by
    have hcont : Continuous (fun θ ↦ u θ ^ 2 / (1 - u θ)) :=
      (hu_cont.pow 2).div (continuous_const.sub hu_cont) fun θ ↦ by linarith [h1mu θ]
    exact hcont.continuousOn.integrableOn_compact (isCompact_fourierCube d)
  have havg_lin : cubeAvg d (fun θ ↦ 1 + u θ) = (2 - γ) + reducedRate A 0 * τ := by
    have hsplit : (fun θ : Fin d → ℝ ↦ 1 + u θ) =
        fun θ ↦ (2 - γ) + τ * fourierSymbol A θ := by
      funext θ
      dsimp [u]
      ring
    rw [hsplit]
    have hint1 : IntegrableOn (fun _ : Fin d → ℝ ↦ 2 - γ) (fourierCube d) :=
      continuousOn_const.integrableOn_compact (isCompact_fourierCube d)
    have hint2 : IntegrableOn (fun θ : Fin d → ℝ ↦ τ * fourierSymbol A θ) (fourierCube d) :=
      (continuous_const.mul (continuous_fourierSymbol hA)).continuousOn.integrableOn_compact
        (isCompact_fourierCube d)
    rw [cubeAvg_add hint1 hint2, cubeAvg_const, cubeAvg_const_mul, cubeAvg_fourierSymbol hA]
    ring
  have hrem_eq :
      γ - (1 + reducedRate A 0 * τ) = cubeAvg d (fun θ ↦ u θ ^ 2 / (1 - u θ)) := by
    have havg :
        rescaledGreen A γ τ =
          cubeAvg d (fun θ ↦ 1 + u θ) + cubeAvg d (fun θ ↦ u θ ^ 2 / (1 - u θ)) := by
      rw [rescaledGreen_def]
      simp_rw [h_id]
      exact cubeAvg_add hint_lin hint_rem
    rw [hF, havg_lin] at havg
    linarith
  rw [show rescaledEigenvalue A τ = γ from rfl, hrem_eq]
  constructor
  · refine cubeAvg_nonneg fun θ _ ↦ ?_
    exact div_nonneg (sq_nonneg _) (by linarith [h1mu θ])
  · rw [← cubeAvg_const d (6 * |reducedRate A 0| ^ 2 * τ ^ 2)]
    refine cubeAvg_mono hint_rem
      (continuousOn_const.integrableOn_compact (isCompact_fourierCube d)) fun θ _ ↦ ?_
    have hsq : u θ ^ 2 ≤ (2 * |reducedRate A 0| * τ) ^ 2 := by
      rw [← sq_abs (u θ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu_abs θ) 2
    have hden_pos : 0 < 1 - u θ := by linarith [h1mu θ]
    rw [div_le_iff₀ hden_pos]
    have hle1 : u θ ^ 2 ≤ 4 * |reducedRate A 0| ^ 2 * τ ^ 2 := by nlinarith
    have hle2 : (3 / 4 : ℝ) * (6 * |reducedRate A 0| ^ 2 * τ ^ 2) ≤
        6 * |reducedRate A 0| ^ 2 * τ ^ 2 * (1 - u θ) := by
      have hnn : 0 ≤ 6 * |reducedRate A 0| ^ 2 * τ ^ 2 := by positivity
      nlinarith [h1mu θ]
    nlinarith

/-- Quadratic right-hand asymptotic expansion `γ(d, τ) - (1 + a_d(0) τ) = O(τ²)` as `τ → 0⁺`. -/
theorem rescaledEigenvalue_isBigO {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    (fun τ : ℝ ↦ rescaledEigenvalue A τ - (1 + reducedRate A 0 * τ)) =O[nhdsWithin 0 (Set.Ici 0)]
      (fun τ ↦ τ ^ 2) := by
  have ha_pos : 0 < |reducedRate A 0| := abs_pos.mpr (reducedRate_zero_neg hA).ne
  let δ : ℝ := (8 * |reducedRate A 0|)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (mul_pos (by norm_num) ha_pos)
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 * |reducedRate A 0| ^ 2, ?_⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun {τ} hdist hτ_mem ↦ ?_⟩
  have hτ_nn : 0 ≤ τ := hτ_mem
  rcases eq_or_lt_of_le hτ_nn with rfl | hτ_pos
  · simp [rescaledEigenvalue_zero]
  · rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hdist
    have h8 : 8 * |reducedRate A 0| * τ ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hdist.le (show (0 : ℝ) ≤ 8 * |reducedRate A 0| by
        positivity)
      dsimp [δ] at hmul
      rwa [mul_inv_cancel₀ (mul_pos (by norm_num) ha_pos).ne'] at hmul
    have hrem := rescaledEigenvalue_remainder_bound hA hτ_pos h8
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrem.1, abs_of_nonneg (sq_nonneg τ)]
    exact hrem.2

/-- Right-hand derivative `γ'_+(d, 0) = a_d(0)` of the rescaled eigenvalue at `τ = 0`. -/
theorem hasDerivWithinAt_rescaledEigenvalue_zero {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A) :
    HasDerivWithinAt (rescaledEigenvalue A) (reducedRate A 0) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have hO := rescaledEigenvalue_isBigO hA
  have hsq : (fun τ : ℝ ↦ τ ^ 2) =o[nhdsWithin 0 (Set.Ici 0)] (fun τ : ℝ ↦ τ - 0) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨c, hc, fun {τ} hdist _ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
    exact mul_le_mul_of_nonneg_right hdist.le (abs_nonneg τ)
  have ho := hO.trans_isLittleO hsq
  convert ho using 1
  funext τ
  simp only [rescaledEigenvalue_zero, sub_zero, smul_eq_mul]
  ring

end RescaledEigenvalue

/-! ### High-Intensity Asymptotics of `λ_0(d, β)` and Limiting Eigenvalue Gaps -/

section HighIntensity

/-- Quantitative high-intensity bounds
`0 ≤ λ_0(d, β) - (β + a_d(0)) ≤ 6 |a_d(0)|² β⁻¹` whenever `β ≥ 8 |a_d(0)|`. -/
theorem principalEigenvalue_asymptotic_bound {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    {β : ℝ} (hβ : 8 * |reducedRate A 0| ≤ β) :
    0 ≤ principalEigenvalue A β - (β + reducedRate A 0) ∧
      principalEigenvalue A β - (β + reducedRate A 0) ≤
        6 * |reducedRate A 0| ^ 2 * β⁻¹ := by
  have ha_pos : 0 < |reducedRate A 0| := abs_pos.mpr (reducedRate_zero_neg hA).ne
  have hβ_pos : 0 < β := lt_of_lt_of_le (mul_pos (by norm_num) ha_pos) hβ
  have hτ_pos : 0 < β⁻¹ := inv_pos.mpr hβ_pos
  have h8 : 8 * |reducedRate A 0| * β⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hβ_pos]
    exact hβ
  have hrem := rescaledEigenvalue_remainder_bound hA hτ_pos h8
  rw [rescaledEigenvalue_def, ite_eq_right_iff.mpr fun h ↦ absurd h hτ_pos.ne', inv_inv] at hrem
  have hscale :
      β * (β⁻¹ * principalEigenvalue A β - (1 + reducedRate A 0 * β⁻¹)) =
        principalEigenvalue A β - (β + reducedRate A 0) := by
    field_simp [hβ_pos.ne']
  constructor
  · have hmul := mul_nonneg hβ_pos.le hrem.1
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hrem.2 hβ_pos.le
    have hrhs : β * (6 * |reducedRate A 0| ^ 2 * β⁻¹ ^ 2) =
        6 * |reducedRate A 0| ^ 2 * β⁻¹ := by
      field_simp [hβ_pos.ne']
    linarith

/-- High-intensity asymptotic expansion `λ_0(d, β) = β + a_d(0) + O(β⁻¹)` as `β → ∞`, valid
uniformly for every symmetric, irreducible, spatially homogeneous lattice random walk. -/
theorem theorem_T7_general {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    (fun β : ℝ ↦ principalEigenvalue A β - (β + reducedRate A 0)) =O[Filter.atTop]
      (fun β ↦ β⁻¹) := by
  have ha_pos : 0 < |reducedRate A 0| := abs_pos.mpr (reducedRate_zero_neg hA).ne
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 * |reducedRate A 0| ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop (8 * |reducedRate A 0|)] with β hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (mul_pos (by norm_num) ha_pos) hβ
  have hbound := principalEigenvalue_asymptotic_bound hA hβ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hbound.1,
    abs_of_pos (inv_pos.mpr hβ_pos)]
  exact hbound.2

/-- High-intensity limit `λ_0(d, β) - β → a_d(0)` as `β → ∞`. -/
theorem tendsto_principalEigenvalue_sub_atTop {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A) :
    Filter.Tendsto (fun β : ℝ ↦ principalEigenvalue A β - β) Filter.atTop
      (nhds (reducedRate A 0)) := by
  have hrem_zero :
      Filter.Tendsto (fun β : ℝ ↦ principalEigenvalue A β - (β + reducedRate A 0))
        Filter.atTop (nhds 0) :=
    (theorem_T7_general hA).trans_tendsto tendsto_inv_atTop_zero
  have hadd := hrem_zero.add_const (reducedRate A 0)
  simpa only [zero_add, sub_add_eq_sub_sub, sub_add_cancel] using hadd

/-- High-intensity limit of the eigenvalue gap `λ_0(d₁, β) - λ_0(d₂, β) → a_{d₁}(0) - a_{d₂}(0)`
as `β → ∞` for any two lattice random walks. -/
theorem corollary_C3_diff_tendsto {d₁ d₂ : ℕ}
    {A₁ : (Fin d₁ → ℤ) → (Fin d₁ → ℤ) → ℝ}
    {A₂ : (Fin d₂ → ℤ) → (Fin d₂ → ℤ) → ℝ}
    (hA₁ : IsLatticeRateMatrix A₁) (hA₂ : IsLatticeRateMatrix A₂) :
    Filter.Tendsto (fun β : ℝ ↦ principalEigenvalue A₁ β - principalEigenvalue A₂ β)
      Filter.atTop (nhds (reducedRate A₁ 0 - reducedRate A₂ 0)) := by
  have hsub := (tendsto_principalEigenvalue_sub_atTop hA₁).sub
    (tendsto_principalEigenvalue_sub_atTop hA₂)
  refine hsub.congr fun β ↦ ?_
  ring

/-- High-intensity limit of the eigenvalue gap `λ_0(1, β) - λ_0(d, β) → a_1(0) - a_d(0)` as
`β → ∞` for a family of lattice random walks indexed by dimension. -/
theorem corollary_C3_dim_one {d : ℕ}
    (A : (k : ℕ) → (Fin k → ℤ) → (Fin k → ℤ) → ℝ)
    (hA1 : IsLatticeRateMatrix (A 1)) (hAd : IsLatticeRateMatrix (A d)) :
    Filter.Tendsto (fun β : ℝ ↦ principalEigenvalue (A 1) β - principalEigenvalue (A d) β)
      Filter.atTop (nhds (reducedRate (A 1) 0 - reducedRate (A d) 0)) :=
  corollary_C3_diff_tendsto hA1 hAd

end HighIntensity

end Papers.arxiv_2610_27129
