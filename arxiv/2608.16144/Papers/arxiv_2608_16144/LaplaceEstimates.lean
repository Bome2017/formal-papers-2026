module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.MGFAnalytic
public import Papers.arxiv_2608_16144.Basic

import Mathlib.Analysis.Calculus.Taylor

/-!
# Laplace Transform Estimates, Curvature Conditions, and Exponential Tilting

This module formalizes the Laplace defect $A(t) = t^2 / 2 - K(t)$, the infinite-order Rényi CLT
conditions `(SG)`, `(C)`, `(C1)`, `(C2)`, `(US)`, and Section 9 of Zhen Fu and Jiange Li,
*"Central limit theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`):

## Main declarations

* `Papers.arxiv_2608_16144.laplaceDefectA` ($A(t) = t^2 / 2 - K(t)$), `CondSG`, `CondC`,
  `CondC1`, `CondC2` (with `CondC2_iff_exists_R`), and `CondUS`.
* Entire MGF and analyticity (`lem:entire-mgf`): `integrableExpSet_id_eq_univ`,
  `differentiable_complexMGF_id`, `analyticOnNhd_complexMGF_id`, `iteratedDeriv_complexMGF_id`,
  `analyticOnNhd_cgf_id`, `deriv_cgf_id`, `iteratedDeriv_two_cgf_id_nonneg`,
  `iteratedDeriv_two_cgf_id_pos`, `analyticOnNhd_laplaceDefectA`, `continuous_laplaceDefectA`,
  `deriv_laplaceDefectA`, and `iteratedDeriv_two_laplaceDefectA`.
* Defect bounds (`lem:A-bound`): `laplaceDefectA_nonneg`,
  `iteratedDeriv_two_laplaceDefectA_le_one`, and `deriv_laplaceDefectA_sq_le`.
* Curvature equivalence (`rem:curvature`): `condC_iff_condC1_and_condC2`.
* Exponential tilting and uniform characteristic expansion (`lem:uniform-characteristic-expansion`):
  `expTiltMeasure`, `isProbabilityMeasure_expTiltMeasure`, `integral_expTiltMeasure`,
  `complexMGF_expTiltMeasure`, `integral_id_expTiltMeasure`,
  `integral_sub_deriv_cgf_sq_expTiltMeasure`, `integral_abs_sub_deriv_cgf_cube_le`,
  `norm_tilted_charFun_sub_quad_le`, and `norm_tilted_charFun_sub_gaussian_le`.

## Source correspondence

* Section 1.2 (`thm:main1`, `eq:SG`, `eq:C`, `eq:U`, `rem:Th1.2`, `eq:C1`, `eq:C2`), lines 267--287
  and 342--351 of `Renyi_CLT.tex` (`arXiv:2608.16144`).
* Section 9 (`sec:Laplace transform estimates`, `lem:entire-mgf`, `lem:A-bound`, `rem:curvature`,
  `lem:uniform-characteristic-expansion`, `eq:characteristic-expansion`,
  `eq:uniform-characteristic-expansion 1`), lines 2051--2210 of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2608_16144

/-! ### 1. Laplace Defect `A(t)` and Conditions `(SG)`, `(C)`, `(C1)`, `(C2)`, `(US)` -/

/-- Gaussian Laplace defect function `A(t) = t^2 / 2 - K(t)`, where `K = cgf id μ`. -/
def laplaceDefectA (μ : Measure ℝ) (t : ℝ) : ℝ := t ^ 2 / 2 - cgf id μ t

/-- Definitional unfolding of `laplaceDefectA`. -/
theorem laplaceDefectA_def (μ : Measure ℝ) (t : ℝ) :
    laplaceDefectA μ t = t ^ 2 / 2 - cgf id μ t := rfl

/-- At `t = 0`, `laplaceDefectA μ 0 = 0` for any zero or probability measure `μ`. -/
@[simp] theorem laplaceDefectA_zero (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] :
    laplaceDefectA μ 0 = 0 := by
  rw [laplaceDefectA_def, zero_pow two_ne_zero, zero_div, cgf_zero, sub_self]

/-- Sub-Gaussian condition `(SG)`: `exp (t * x)` is `μ`-integrable and `mgf id μ t ≤ exp (t^2 / 2)`
for all `t : ℝ`. -/
def CondSG (μ : Measure ℝ) : Prop :=
  (∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) ∧
    (∀ t : ℝ, mgf id μ t ≤ Real.exp (t ^ 2 / 2))

/-- Definitional unfolding of `CondSG`. -/
theorem condSG_def (μ : Measure ℝ) :
    CondSG μ = ((∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) ∧
      (∀ t : ℝ, mgf id μ t ≤ Real.exp (t ^ 2 / 2))) := rfl

/-- Exponential integrability at every real parameter `t` extracted from `CondSG`. -/
theorem CondSG.integrable_exp {μ : Measure ℝ} (hSG : CondSG μ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ :=
  hSG.1 t

/-- Sub-Gaussian MGF upper bound `mgf id μ t ≤ exp (t^2 / 2)` extracted from `CondSG`. -/
theorem CondSG.mgf_le {μ : Measure ℝ} (hSG : CondSG μ) (t : ℝ) :
    mgf id μ t ≤ Real.exp (t ^ 2 / 2) :=
  hSG.2 t

/-- Curvature condition `(C)`: `lim_{A(t) → 0} (A''(t))_+ = 0`. -/
def CondC (μ : Measure ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ,
    laplaceDefectA μ t ≤ δ → max (iteratedDeriv 2 (laplaceDefectA μ) t) 0 ≤ ε

/-- Definitional unfolding of `CondC`. -/
theorem condC_def (μ : Measure ℝ) :
    CondC μ = (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ,
      laplaceDefectA μ t ≤ δ → max (iteratedDeriv 2 (laplaceDefectA μ) t) 0 ≤ ε) := rfl

/-- Characterization of `CondC` without `max · 0`: since `ε > 0`, `max a 0 ≤ ε ↔ a ≤ ε`. -/
theorem condC_iff (μ : Measure ℝ) :
    CondC μ ↔ ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ,
      laplaceDefectA μ t ≤ δ → iteratedDeriv 2 (laplaceDefectA μ) t ≤ ε := by
  rw [condC_def]
  refine forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun t _ ↦ ?_
  exact ⟨fun h ↦ (le_max_left _ _).trans h, fun h ↦ max_le h hε.le⟩

/-- Zero-locus curvature condition `(C1)`: `A(t) = 0 → A''(t) = 0`. -/
def CondC1 (μ : Measure ℝ) : Prop :=
  ∀ t : ℝ, laplaceDefectA μ t = 0 → iteratedDeriv 2 (laplaceDefectA μ) t = 0

/-- Definitional unfolding of `CondC1`. -/
theorem condC1_def (μ : Measure ℝ) :
    CondC1 μ =
      (∀ t : ℝ, laplaceDefectA μ t = 0 → iteratedDeriv 2 (laplaceDefectA μ) t = 0) := rfl

/-- Asymptotic curvature condition `(C2)`: if `|t_j| → ∞` and `A(t_j) → 0`, then
`limsup_{j → ∞} A''(t_j) ≤ 0`. -/
def CondC2 (μ : Measure ℝ) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto (fun j ↦ |t j|) atTop atTop →
    Tendsto (fun j ↦ laplaceDefectA μ (t j)) atTop (𝓝 0) →
    ∀ ε > 0, ∀ᶠ j in atTop, iteratedDeriv 2 (laplaceDefectA μ) (t j) ≤ ε

/-- Definitional unfolding of `CondC2`. -/
theorem condC2_def (μ : Measure ℝ) :
    CondC2 μ = (∀ t : ℕ → ℝ, Tendsto (fun j ↦ |t j|) atTop atTop →
      Tendsto (fun j ↦ laplaceDefectA μ (t j)) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ j in atTop, iteratedDeriv 2 (laplaceDefectA μ) (t j) ≤ ε) := rfl

/-- Uniform threshold reformulation of `CondC2` when `laplaceDefectA μ` is everywhere nonnegative.
-/
theorem CondC2_iff_exists_R {μ : Measure ℝ} (h_nonneg : ∀ t : ℝ, 0 ≤ laplaceDefectA μ t) :
    CondC2 μ ↔ ∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ t : ℝ,
      R ≤ |t| → laplaceDefectA μ t ≤ δ → iteratedDeriv 2 (laplaceDefectA μ) t ≤ ε := by
  rw [condC2_def]
  constructor
  · intro hC2 ε hε
    by_contra hnot
    push Not at hnot
    choose t ht_R ht_A ht_gt using
      fun j : ℕ ↦ hnot (1 / ((j : ℝ) + 1)) (by positivity) ((j : ℝ) + 1) (by positivity)
    have ht_inf : Tendsto (fun j : ℕ ↦ |t j|) atTop atTop :=
      tendsto_atTop_mono ht_R (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hA_zero : Tendsto (fun j : ℕ ↦ laplaceDefectA μ (t j)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun j ↦ h_nonneg (t j)) ht_A
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hC2 t ht_inf hA_zero ε hε)
    exact (ht_gt N).not_ge (hN N le_rfl)
  · intro h t ht_inf hA_zero ε hε
    obtain ⟨δ, hδ, R, _, hbound⟩ := h ε hε
    filter_upwards [tendsto_atTop.mp ht_inf R, hA_zero.eventually (Iio_mem_nhds hδ)] with j hjR hj
    exact hbound (t j) hjR hj.le

/-- Uniform separation condition `(US)` on the fundamental lattice frequency band `(0, π / h]`. -/
def CondUS (μ : Measure ℝ) (h : ℝ) : Prop :=
  ∀ η ∈ Set.Ioo 0 (Real.pi / h), ∃ δ > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ t : ℝ, laplaceDefectA μ t ≤ δ →
      ∀ u : ℝ, η ≤ |u| → |u| ≤ Real.pi / h →
        ‖complexMGF id μ (t + u * Complex.I)‖ / mgf id μ t ≤ ρ

/-- Definitional unfolding of `CondUS`. -/
theorem condUS_def (μ : Measure ℝ) (h : ℝ) :
    CondUS μ h = (∀ η ∈ Set.Ioo 0 (Real.pi / h), ∃ δ > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t : ℝ, laplaceDefectA μ t ≤ δ →
        ∀ u : ℝ, η ≤ |u| → |u| ≤ Real.pi / h →
          ‖complexMGF id μ (t + u * Complex.I)‖ / mgf id μ t ≤ ρ) := rfl

/-- Uniform unit upper bound `‖L(t + iu)‖ / L(t) ≤ 1` for any `t, u : ℝ`. -/
theorem norm_complexMGF_div_mgf_le_one (μ : Measure ℝ) (t u : ℝ) :
    ‖complexMGF id μ (t + u * Complex.I)‖ / mgf id μ t ≤ 1 := by
  have hle : ‖complexMGF id μ (t + u * Complex.I)‖ ≤ mgf id μ t := by
    simpa using (norm_complexMGF_le_mgf (X := id) (μ := μ) (z := t + u * Complex.I))
  exact div_le_one_of_le₀ hle mgf_nonneg

/-! ### 2. Entire Extension of `L`, Analyticity of `K` and `A`, and Strict Positivity of `K''` -/

/-- If `exp (t * x)` is `μ`-integrable for all `t : ℝ`, then `integrableExpSet id μ = Set.univ`. -/
theorem integrableExpSet_id_eq_univ {μ : Measure ℝ}
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) :
    integrableExpSet id μ = Set.univ :=
  Set.ext fun t ↦ ⟨fun _ ↦ Set.mem_univ t, fun _ ↦ h t⟩

/-- Under all-real exponential integrability, `complexMGF id μ` is complex differentiable on `ℂ`. -/
theorem differentiable_complexMGF_id {μ : Measure ℝ}
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) :
    Differentiable ℂ (complexMGF id μ) := by
  rw [← differentiableOn_univ]
  simpa [integrableExpSet_id_eq_univ h] using (differentiableOn_complexMGF (X := id) (μ := μ))

/-- Under all-real exponential integrability, `complexMGF id μ` is entire (`AnalyticOnNhd` on
`Set.univ`). -/
theorem analyticOnNhd_complexMGF_id {μ : Measure ℝ}
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) :
    AnalyticOnNhd ℂ (complexMGF id μ) Set.univ := by
  simpa [integrableExpSet_id_eq_univ h] using (analyticOnNhd_complexMGF (X := id) (μ := μ))

/-- Under all-real exponential integrability, the `m`-th complex derivative of `complexMGF id μ`
is `∫ x, (x : ℂ)^m * exp (z * x) ∂μ`. -/
theorem iteratedDeriv_complexMGF_id {μ : Measure ℝ}
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) (m : ℕ) (z : ℂ) :
    iteratedDeriv m (complexMGF id μ) z =
      ∫ x : ℝ, (x : ℂ) ^ m * Complex.exp (z * (x : ℂ)) ∂μ := by
  simpa using iteratedDeriv_complexMGF (X := id) (μ := μ) (z := z)
    (by simp [integrableExpSet_id_eq_univ h]) m

/-- Under all-real exponential integrability, the cumulant generating function `cgf id μ` is real
analytic on `Set.univ`. -/
theorem analyticOnNhd_cgf_id {μ : Measure ℝ}
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) :
    AnalyticOnNhd ℝ (cgf id μ) Set.univ := by
  simpa [integrableExpSet_id_eq_univ h] using (analyticOnNhd_cgf (X := id) (μ := μ))

/-- First derivative formula `K'(t) = (∫ x, x * exp (t * x) ∂μ) / mgf id μ t`. -/
theorem deriv_cgf_id {μ : Measure ℝ}
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) (t : ℝ) :
    deriv (cgf id μ) t = (∫ x : ℝ, x * Real.exp (t * x) ∂μ) / mgf id μ t := by
  simpa using deriv_cgf (X := id) (μ := μ) (v := t) (by simp [integrableExpSet_id_eq_univ h])

/-- Nonnegativity `K''(t) ≥ 0` under all-real exponential integrability. -/
theorem iteratedDeriv_two_cgf_id_nonneg {μ : Measure ℝ}
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) (t : ℝ) :
    0 ≤ iteratedDeriv 2 (cgf id μ) t := by
  rw [iteratedDeriv_two_cgf_eq_integral (X := id) (μ := μ) (v := t)
    (by simp [integrableExpSet_id_eq_univ h])]
  exact div_nonneg (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    mgf_nonneg

/-- Strict convexity `K''(t) > 0` for every non-degenerate probability measure (`Var[id; μ] ≠ 0`)
with all-real exponential moments. -/
theorem iteratedDeriv_two_cgf_id_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ)
    (hvar : Var[id; μ] ≠ 0) (t : ℝ) :
    0 < iteratedDeriv 2 (cgf id μ) t := by
  refine lt_of_le_of_ne (iteratedDeriv_two_cgf_id_nonneg h t) fun hzero ↦ hvar ?_
  have ht : t ∈ interior (integrableExpSet id μ) := by simp [integrableExpSet_id_eq_univ h]
  let c : ℝ := deriv (cgf id μ) t
  have hint_zero : ∫ x : ℝ, (x - c) ^ 2 * Real.exp (t * x) ∂μ = 0 := by
    have hdiv : (∫ x : ℝ, (x - c) ^ 2 * Real.exp (t * x) ∂μ) / mgf id μ t = 0 := by
      simpa [c] using (iteratedDeriv_two_cgf_eq_integral ht).symm.trans hzero.symm
    exact (div_eq_zero_iff.mp hdiv).resolve_right (mgf_pos (h t)).ne'
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (t * x)) μ := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 2
  have hint1 : Integrable (fun x : ℝ ↦ x * Real.exp (t * x)) μ := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 1
  have hint : Integrable (fun x : ℝ ↦ (x - c) ^ 2 * Real.exp (t * x)) μ := by
    have h_eq : (fun x : ℝ ↦ (x - c) ^ 2 * Real.exp (t * x)) = fun x : ℝ ↦
        x ^ 2 * Real.exp (t * x) - (2 * c) * (x * Real.exp (t * x)) + c ^ 2 * Real.exp (t * x) := by
      ext x; ring
    rw [h_eq]
    exact (hint2.sub (hint1.const_mul (2 * c))).add ((h t).const_mul (c ^ 2))
  have hae0 : ∀ᵐ x ∂μ, (x - c) ^ 2 * Real.exp (t * x) = 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hint).mp hint_zero
  have hae_const : id =ᵐ[μ] fun _ : ℝ ↦ c := by
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hx).resolve_right (Real.exp_pos _).ne'))
  rw [variance_congr hae_const, variance_eq_integral aemeasurable_const, integral_const,
    probReal_univ, one_smul]
  simp

/-- Strict convexity `K''(t) > 0` for a probability lattice law with maximal span `h > 0` and
all-real exponential moments. -/
theorem iteratedDeriv_two_cgf_id_pos_of_isMaximalLatticeSpan {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h)
    (hint : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) (t : ℝ) :
    0 < iteratedDeriv 2 (cgf id μ) t :=
  iteratedDeriv_two_cgf_id_pos hint (hmax.variance_pos
    (memLp_of_mem_interior_integrableExpSet (by simp [integrableExpSet_id_eq_univ hint]) 2)).ne' t

/-- Real analyticity of `laplaceDefectA μ` on `Set.univ` under all-real exponential
integrability. -/
theorem analyticOnNhd_laplaceDefectA {μ : Measure ℝ}
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) :
    AnalyticOnNhd ℝ (laplaceDefectA μ) Set.univ := by
  rw [show laplaceDefectA μ = fun t : ℝ ↦ t ^ 2 / 2 - cgf id μ t from funext (laplaceDefectA_def μ)]
  have hquad : AnalyticOnNhd ℝ (fun t : ℝ ↦ t ^ 2 / 2) Set.univ :=
    fun t _ ↦ ((analyticAt_id (𝕜 := ℝ) (z := t)).pow 2).div_const
  exact hquad.sub (analyticOnNhd_cgf_id h)

/-- Continuity of `laplaceDefectA μ` under all-real exponential integrability. -/
theorem continuous_laplaceDefectA {μ : Measure ℝ}
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) :
    Continuous (laplaceDefectA μ) :=
  continuousOn_univ.mp (analyticOnNhd_laplaceDefectA h).continuousOn

/-- Continuity of every `m`-th derivative `iteratedDeriv m (laplaceDefectA μ)` under all-real
exponential integrability. -/
theorem continuous_iteratedDeriv_laplaceDefectA {μ : Measure ℝ}
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) (m : ℕ) :
    Continuous (iteratedDeriv m (laplaceDefectA μ)) := by
  rw [iteratedDeriv_eq_iterate]
  exact continuousOn_univ.mp ((analyticOnNhd_laplaceDefectA h).iterated_deriv m).continuousOn

/-- First derivative formula `A'(t) = t - K'(t)` under all-real exponential integrability. -/
theorem deriv_laplaceDefectA {μ : Measure ℝ}
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) (t : ℝ) :
    deriv (laplaceDefectA μ) t = t - deriv (cgf id μ) t := by
  have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1; ring
  have hc : HasDerivAt (cgf id μ) (deriv (cgf id μ) t) t :=
    (analyticOnNhd_cgf_id h t (Set.mem_univ t)).differentiableAt.hasDerivAt
  have hA : (fun s : ℝ ↦ s ^ 2 / 2 - cgf id μ s) = laplaceDefectA μ :=
    funext fun s ↦ (laplaceDefectA_def μ s).symm
  simpa [hA] using (hq.fun_sub hc).deriv

/-- Second derivative formula `A''(t) = 1 - K''(t)` under all-real exponential integrability. -/
theorem iteratedDeriv_two_laplaceDefectA {μ : Measure ℝ}
    (h : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) (t : ℝ) :
    iteratedDeriv 2 (laplaceDefectA μ) t = 1 - iteratedDeriv 2 (cgf id μ) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hc1 : DifferentiableAt ℝ (deriv (cgf id μ)) t := by
    simpa [Function.iterate_one] using
      ((analyticOnNhd_cgf_id h).iterated_deriv 1 t (Set.mem_univ t)).differentiableAt
  have hsub : HasDerivAt (fun s : ℝ ↦ s - deriv (cgf id μ) s) (1 - deriv (deriv (cgf id μ)) t) t :=
    (hasDerivAt_id t).fun_sub hc1.hasDerivAt
  rw [show deriv (laplaceDefectA μ) = fun s ↦ s - deriv (cgf id μ) s from
    funext (deriv_laplaceDefectA h), hsub.deriv, iteratedDeriv_succ, iteratedDeriv_one]

/-! ### 3. Bounds on `A`, `A'`, and `A''` under `(SG)` (`lem:A-bound`) -/

/-- Under `CondSG μ`, the Laplace defect satisfies `0 ≤ A(t)` for all `t : ℝ`. -/
theorem laplaceDefectA_nonneg {μ : Measure ℝ} (hSG : CondSG μ) (t : ℝ) :
    0 ≤ laplaceDefectA μ t := by
  rw [laplaceDefectA_def, sub_nonneg]
  by_cases hμ : μ = 0
  · rw [hμ, cgf_zero_measure, Pi.zero_apply]; positivity
  · have hlog := Real.log_le_log (mgf_pos' hμ (hSG.integrable_exp t)) (hSG.mgf_le t)
    rwa [Real.log_exp] at hlog

/-- Under `CondSG μ`, `CondC2 μ` is equivalent to the explicit uniform `(δ, R)` threshold form. -/
theorem CondC2_iff_exists_R_of_condSG {μ : Measure ℝ} (hSG : CondSG μ) :
    CondC2 μ ↔ ∀ ε > 0, ∃ δ > 0, ∃ R > 0, ∀ t : ℝ,
      R ≤ |t| → laplaceDefectA μ t ≤ δ → iteratedDeriv 2 (laplaceDefectA μ) t ≤ ε :=
  CondC2_iff_exists_R (laplaceDefectA_nonneg hSG)

/-- Under `CondSG μ`, `A''(t) ≤ 1` for all `t : ℝ`. -/
theorem iteratedDeriv_two_laplaceDefectA_le_one {μ : Measure ℝ} (hSG : CondSG μ) (t : ℝ) :
    iteratedDeriv 2 (laplaceDefectA μ) t ≤ 1 := by
  rw [iteratedDeriv_two_laplaceDefectA hSG.integrable_exp t]
  linarith [iteratedDeriv_two_cgf_id_nonneg hSG.integrable_exp t]

private lemma exists_taylor_two_laplaceDefectA {μ : Measure ℝ}
    (h : ∀ s : ℝ, Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ) {t y : ℝ} (hty : t ≠ y) :
    ∃ ξ ∈ Set.uIoo t y,
      laplaceDefectA μ y - (laplaceDefectA μ t + (y - t) * deriv (laplaceDefectA μ) t) =
        iteratedDeriv 2 (laplaceDefectA μ) ξ * (y - t) ^ 2 / 2 := by
  have hcont : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (laplaceDefectA μ) (Set.uIcc t y) :=
    (analyticOnNhd_laplaceDefectA h).contDiff.contDiffOn
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hty hcont
  refine ⟨ξ, hξ, ?_⟩
  have hdw : derivWithin (laplaceDefectA μ) (Set.uIcc t y) t = deriv (laplaceDefectA μ) t :=
    (analyticOnNhd_laplaceDefectA h t (Set.mem_univ t)).differentiableAt.derivWithin
      (uniqueDiffOn_uIcc hty t Set.left_mem_uIcc)
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one] at hrem
  simp only [Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDerivWithin_zero, pow_one,
    iteratedDerivWithin_one, smul_eq_mul, hdw, one_mul, Nat.factorial] at hrem
  simpa using hrem

/-- Under `CondSG μ`, `(A'(t))^2 ≤ 2 A(t)` for all `t : ℝ`. -/
theorem deriv_laplaceDefectA_sq_le {μ : Measure ℝ} (hSG : CondSG μ) (t : ℝ) :
    (deriv (laplaceDefectA μ) t) ^ 2 ≤ 2 * laplaceDefectA μ t := by
  let d : ℝ := deriv (laplaceDefectA μ) t
  by_cases hd : d = 0
  · change d ^ 2 ≤ 2 * laplaceDefectA μ t
    rw [hd]; linarith [laplaceDefectA_nonneg hSG t]
  · obtain ⟨ξ, _, hrem⟩ := exists_taylor_two_laplaceDefectA hSG.integrable_exp
      (show t ≠ t - d from fun heq ↦ hd (by linarith))
    have hA_nonneg : 0 ≤ laplaceDefectA μ (t - d) := laplaceDefectA_nonneg hSG (t - d)
    have hmul : iteratedDeriv 2 (laplaceDefectA μ) ξ * d ^ 2 ≤ 1 * d ^ 2 :=
      mul_le_mul_of_nonneg_right (iteratedDeriv_two_laplaceDefectA_le_one hSG ξ) (sq_nonneg d)
    have hdiff : t - d - t = -d := by ring
    rw [hdiff] at hrem
    change laplaceDefectA μ (t - d) - (laplaceDefectA μ t + -d * d) =
      iteratedDeriv 2 (laplaceDefectA μ) ξ * (-d) ^ 2 / 2 at hrem
    change d ^ 2 ≤ 2 * laplaceDefectA μ t
    linarith

/-! ### 4. Equivalence `(C) ↔ (C1) ∧ (C2)` under `(SG)` (`rem:curvature`) -/

/-- Under `CondSG μ`, the curvature condition `(C)` holds if and only if both `(C1)` and `(C2)`
hold (`rem:curvature`). -/
theorem condC_iff_condC1_and_condC2 {μ : Measure ℝ} (hSG : CondSG μ) :
    CondC μ ↔ CondC1 μ ∧ CondC2 μ := by
  have hint := hSG.integrable_exp
  constructor
  · intro hC
    rw [condC_iff] at hC
    refine ⟨?_, ?_⟩
    · intro t₀ ht₀
      have h_le : iteratedDeriv 2 (laplaceDefectA μ) t₀ ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ, hbound⟩ := hC ε hε
        simpa using hbound t₀ (by linarith)
      have hd0 : deriv (laplaceDefectA μ) t₀ = 0 := by
        have hsq := deriv_laplaceDefectA_sq_le hSG t₀
        rw [ht₀, mul_zero] at hsq
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      let y : ℕ → ℝ := fun k ↦ t₀ + 1 / ((k : ℝ) + 1)
      have hlt : ∀ k : ℕ, t₀ < y k := fun k ↦ by
        dsimp [y]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have hξ_exists : ∀ k : ℕ, ∃ ξ ∈ Set.Ioo t₀ (y k),
          0 ≤ iteratedDeriv 2 (laplaceDefectA μ) ξ := fun k ↦ by
        obtain ⟨ξ, hξ, hrem⟩ := exists_taylor_two_laplaceDefectA hint (hlt k).ne
        refine ⟨ξ, (Set.uIoo_of_lt (hlt k)) ▸ hξ, ?_⟩
        have hy_pos : 0 < (y k - t₀) ^ 2 / 2 := by
          have : y k - t₀ = 1 / ((k : ℝ) + 1) := by dsimp [y]; ring
          rw [this]; positivity
        have hlhs : 0 ≤ laplaceDefectA μ (y k) -
            (laplaceDefectA μ t₀ + (y k - t₀) * deriv (laplaceDefectA μ) t₀) := by
          rw [ht₀, hd0, mul_zero, add_zero, sub_zero]
          exact laplaceDefectA_nonneg hSG (y k)
        exact nonneg_of_mul_nonneg_left (by linarith) hy_pos
      choose ξ hξ_mem hξ_nonneg using hξ_exists
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hy_tendsto : Tendsto y atTop (𝓝 t₀) := by
        simpa [y] using tendsto_const_nhds.add h0
      have hξ_tendsto : Tendsto ξ atTop (𝓝 t₀) := tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hy_tendsto (fun k ↦ (hξ_mem k).1.le) (fun k ↦ (hξ_mem k).2.le)
      have h_ge : 0 ≤ iteratedDeriv 2 (laplaceDefectA μ) t₀ :=
        ge_of_tendsto ((continuous_iteratedDeriv_laplaceDefectA hint 2).continuousAt.tendsto.comp
          hξ_tendsto) (Eventually.of_forall hξ_nonneg)
      exact le_antisymm h_le h_ge
    · intro t _ hA_zero ε hε
      obtain ⟨δ, hδ, hbound⟩ := hC ε hε
      filter_upwards [hA_zero.eventually (Iio_mem_nhds hδ)] with j hj
      exact hbound (t j) hj.le
  · rintro ⟨hC1, hC2⟩
    rw [condC_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    choose t ht_A ht_gt using fun j : ℕ ↦ hbad (1 / ((j : ℝ) + 1)) (by positivity)
    have hA_zero : Tendsto (fun j : ℕ ↦ laplaceDefectA μ (t j)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun j ↦ laplaceDefectA_nonneg hSG (t j)) ht_A
    by_cases hbdd : ∃ R : ℝ, ∃ᶠ j in atTop, |t j| ≤ R
    · obtain ⟨R, hR⟩ := hbdd
      obtain ⟨ψ, hψ_mono, hψ_le⟩ := extraction_of_frequently_atTop hR
      obtain ⟨t₀, _, φ, hφ_mono, hφ_tendsto⟩ :=
        isCompact_Icc.tendsto_subseq (fun k : ℕ ↦ abs_le.mp (hψ_le k) : ∀ k, t (ψ k) ∈ Icc (-R) R)
      have hAt₀ : laplaceDefectA μ t₀ = 0 := tendsto_nhds_unique
        ((continuous_laplaceDefectA hint).continuousAt.tendsto.comp hφ_tendsto)
        (hA_zero.comp (hψ_mono.comp hφ_mono).tendsto_atTop)
      have hA''_tendsto : Tendsto (fun k ↦ iteratedDeriv 2 (laplaceDefectA μ) (t (ψ (φ k))))
          atTop (𝓝 0) := by
        rw [← hC1 t₀ hAt₀]
        exact (continuous_iteratedDeriv_laplaceDefectA hint 2).continuousAt.tendsto.comp
          hφ_tendsto
      linarith [ge_of_tendsto hA''_tendsto (Eventually.of_forall fun k ↦ (ht_gt (ψ (φ k))).le)]
    · push Not at hbdd
      have ht_inf : Tendsto (fun j : ℕ ↦ |t j|) atTop atTop := tendsto_atTop.mpr fun R ↦
        (hbdd R).mono fun j hj ↦ hj.le
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hC2 t ht_inf hA_zero (ε / 2) (half_pos hε))
      linarith [ht_gt N, hN N le_rfl]

/-! ### 5. Exponentially Tilted Measure and Uniform Characteristic Expansion
(`lem:uniform-characteristic-expansion`) -/

/-- Exponentially tilted measure `expTiltMeasure μ t` with density `exp (t * x) / mgf id μ t`
with respect to `μ`. -/
def expTiltMeasure (μ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (t * x) / mgf id μ t))

/-- Definitional unfolding of `expTiltMeasure`. -/
theorem expTiltMeasure_def (μ : Measure ℝ) (t : ℝ) :
    expTiltMeasure μ t =
      μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (t * x) / mgf id μ t)) := rfl

/-- Identification of `expTiltMeasure μ t` with Mathlib's `MeasureTheory.Measure.tilted`. -/
theorem expTiltMeasure_eq_tilted (μ : Measure ℝ) (t : ℝ) :
    expTiltMeasure μ t = μ.tilted (fun x : ℝ ↦ t * x) := rfl

/-- When `μ` is a probability measure and `exp (t * x)` is `μ`-integrable, `expTiltMeasure μ t`
is a probability measure. -/
theorem isProbabilityMeasure_expTiltMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ}
    (ht : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) :
    IsProbabilityMeasure (expTiltMeasure μ t) := by
  rw [expTiltMeasure_eq_tilted]
  exact isProbabilityMeasure_tilted ht

/-- Bochner integration formula against `expTiltMeasure μ t`. -/
theorem integral_expTiltMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (t : ℝ) (g : ℝ → E) :
    ∫ x : ℝ, g x ∂expTiltMeasure μ t =
      ∫ x : ℝ, (Real.exp (t * x) / mgf id μ t) • g x ∂μ := by
  rw [expTiltMeasure_eq_tilted, integral_tilted]
  rfl

/-- Integrability criterion with respect to `expTiltMeasure μ t`. -/
theorem integrable_expTiltMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {t : ℝ} (ht : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) (g : ℝ → E) :
    Integrable g (expTiltMeasure μ t) ↔
      Integrable (fun x : ℝ ↦ Real.exp (t * x) • g x) μ := by
  rw [expTiltMeasure_eq_tilted]
  exact integrable_tilted_iff ht g

/-- Complex MGF of the exponentially tilted measure `expTiltMeasure μ t`. -/
theorem complexMGF_expTiltMeasure (μ : Measure ℝ) (t : ℝ) (z : ℂ) :
    complexMGF id (expTiltMeasure μ t) z =
      complexMGF id μ (t + z) / (mgf id μ t : ℂ) := by
  rw [complexMGF, integral_expTiltMeasure]
  simp only [id_eq]
  have hfn : (fun x : ℝ ↦ (Real.exp (t * x) / mgf id μ t) • Complex.exp (z * (x : ℂ))) =
      fun x : ℝ ↦ (mgf id μ t : ℂ)⁻¹ * Complex.exp (((t : ℂ) + z) * (x : ℂ)) := by
    ext x
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp]
    rw [show (((t : ℂ) + z) * (x : ℂ)) = ((t * x : ℝ) : ℂ) + z * (x : ℂ) by push_cast; ring,
      Complex.exp_add]
    ring
  rw [hfn, integral_const_mul, div_eq_inv_mul]
  rfl

/-- Real MGF of the exponentially tilted measure `expTiltMeasure μ t`. -/
theorem mgf_expTiltMeasure (μ : Measure ℝ) (t s : ℝ) :
    mgf id (expTiltMeasure μ t) s = mgf id μ (t + s) / mgf id μ t := by
  rw [← re_complexMGF_ofReal, complexMGF_expTiltMeasure, ← Complex.ofReal_add,
    complexMGF_ofReal, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Mean of the exponentially tilted measure `expTiltMeasure μ t` equals `K'(t)`. -/
theorem integral_id_expTiltMeasure {μ : Measure ℝ} {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id μ)) :
    ∫ x : ℝ, x ∂expTiltMeasure μ t = deriv (cgf id μ) t := by
  rw [integral_expTiltMeasure, deriv_cgf ht, div_eq_mul_inv, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, smul_eq_mul]
  ring

/-- Centered expectation `∫ (x - K'(t)) ∂(expTiltMeasure μ t) = 0`. -/
theorem integral_sub_deriv_cgf_expTiltMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {t : ℝ} (ht : t ∈ interior (integrableExpSet id μ)) :
    ∫ x : ℝ, (x - deriv (cgf id μ) t) ∂expTiltMeasure μ t = 0 := by
  have hν : IsProbabilityMeasure (expTiltMeasure μ t) :=
    isProbabilityMeasure_expTiltMeasure (interior_subset ht)
  have hint_id : Integrable (fun x : ℝ ↦ x) (expTiltMeasure μ t) := by
    rw [integrable_expTiltMeasure_iff (interior_subset ht)]
    have h1 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 1
    simpa [mul_comm] using h1
  rw [integral_sub hint_id (integrable_const _), integral_id_expTiltMeasure ht, integral_const,
    probReal_univ, one_smul, sub_self]

/-- Second central moment of `expTiltMeasure μ t` equals `K''(t)`. -/
theorem integral_sub_deriv_cgf_sq_expTiltMeasure {μ : Measure ℝ} {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id μ)) :
    ∫ x : ℝ, (x - deriv (cgf id μ) t) ^ 2 ∂expTiltMeasure μ t =
      iteratedDeriv 2 (cgf id μ) t := by
  rw [integral_expTiltMeasure, iteratedDeriv_two_cgf_eq_integral ht, div_eq_mul_inv,
    ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, smul_eq_mul]
  ring

/-- Variance of `expTiltMeasure μ t` equals `K''(t)`. -/
theorem variance_id_expTiltMeasure {μ : Measure ℝ} {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id μ)) :
    Var[id; expTiltMeasure μ t] = iteratedDeriv 2 (cgf id μ) t := by
  rw [variance_eq_integral aemeasurable_id]
  simpa [integral_id_expTiltMeasure ht] using integral_sub_deriv_cgf_sq_expTiltMeasure ht

private lemma abs_cube_le_six_mul_exp_add_exp_neg (y : ℝ) :
    |y| ^ 3 ≤ 6 * (Real.exp y + Real.exp (-y)) := by
  have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg y) 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hsum
  norm_num [Nat.factorial] at hsum
  have hpow3 : |y| ^ 3 / 6 ≤ Real.exp |y| := by linarith [sq_nonneg y, abs_nonneg y]
  have hexp : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hy]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  linarith

private lemma integrable_exp_shift_expTiltMeasure {μ : Measure ℝ}
    (h : ∀ s : ℝ, Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ) (t c s : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (s * (x - c))) (expTiltMeasure μ t) := by
  rw [integrable_expTiltMeasure_iff (h t)]
  have h_eq : (fun x : ℝ ↦ Real.exp (t * x) • Real.exp (s * (x - c))) =
      fun x : ℝ ↦ Real.exp (-s * c) * Real.exp ((t + s) * x) := by
    ext x; rw [smul_eq_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [h_eq]
  exact (h (t + s)).const_mul _

private lemma integrable_abs_cube_shift_expTiltMeasure {μ : Measure ℝ}
    (h : ∀ s : ℝ, Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ) (t c : ℝ) :
    Integrable (fun x : ℝ ↦ |x - c| ^ 3) (expTiltMeasure μ t) := by
  have hdom : Integrable (fun x : ℝ ↦ 6 * (Real.exp (1 * (x - c)) +
      Real.exp ((-1) * (x - c)))) (expTiltMeasure μ t) :=
    ((integrable_exp_shift_expTiltMeasure h t c 1).add
      (integrable_exp_shift_expTiltMeasure h t c (-1))).const_mul 6
  refine hdom.mono (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3), Real.norm_of_nonneg (by positivity)]
  simpa using abs_cube_le_six_mul_exp_add_exp_neg (x - c)

/-- Uniform third absolute central moment bound `E |Y_t|^3 ≤ 12 exp(3/2 + √2)` when `CondSG μ`
and `A(t) ≤ 1`. -/
theorem integral_abs_sub_deriv_cgf_cube_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hSG : CondSG μ) {t : ℝ} (ht : laplaceDefectA μ t ≤ 1) :
    ∫ x : ℝ, |x - deriv (cgf id μ) t| ^ 3 ∂expTiltMeasure μ t ≤
      12 * Real.exp (3 / 2 + Real.sqrt 2) := by
  let ν : Measure ℝ := expTiltMeasure μ t
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_expTiltMeasure (hSG.integrable_exp t)
  let c : ℝ := deriv (cgf id μ) t
  have hc_abs : |t - c| ≤ Real.sqrt 2 := by
    have hsq := deriv_laplaceDefectA_sq_le hSG t
    rw [deriv_laplaceDefectA hSG.integrable_exp t] at hsq
    rw [← Real.sqrt_sq (abs_nonneg (t - c)), sq_abs]
    exact Real.sqrt_le_sqrt (hsq.trans (by linarith))
  have hint_exp := integrable_exp_shift_expTiltMeasure hSG.integrable_exp t c
  have hexp_bound : ∀ s : ℝ, |s| ≤ 1 →
      ∫ x : ℝ, Real.exp (s * (x - c)) ∂ν ≤ Real.exp (3 / 2 + Real.sqrt 2) := by
    intro s hs
    have hint_eq : ∫ x : ℝ, Real.exp (s * (x - c)) ∂ν =
        Real.exp (-s * c) * (mgf id μ (t + s) / mgf id μ t) := by
      have hfn : (fun x : ℝ ↦ Real.exp (s * (x - c))) =
          fun x : ℝ ↦ Real.exp (-s * c) * Real.exp (s * x) := by
        ext x; rw [← Real.exp_add]; congr 1; ring
      rw [hfn, integral_const_mul, ← mgf_expTiltMeasure μ t s]
      rfl
    rw [hint_eq]
    have hmgf_eq : mgf id μ t = Real.exp (t ^ 2 / 2 - laplaceDefectA μ t) := by
      rw [laplaceDefectA_def, sub_sub_cancel, exp_cgf (X := id) (hSG.integrable_exp t)]
    have hfrac_le : mgf id μ (t + s) / mgf id μ t ≤
        Real.exp ((t + s) ^ 2 / 2 - (t ^ 2 / 2 - laplaceDefectA μ t)) := by
      rw [hmgf_eq]
      exact (div_le_div_of_nonneg_right (hSG.mgf_le (t + s)) (Real.exp_pos _).le).trans_eq
        (Real.exp_sub _ _).symm
    have hmul_le : Real.exp (-s * c) * (mgf id μ (t + s) / mgf id μ t) ≤
        Real.exp (s ^ 2 / 2 + laplaceDefectA μ t + s * (t - c)) :=
      (mul_le_mul_of_nonneg_left hfrac_le (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    refine hmul_le.trans (Real.exp_le_exp.mpr ?_)
    have hs_sq : s ^ 2 ≤ 1 := by rw [← sq_abs s]; exact pow_le_one₀ (abs_nonneg s) hs
    have hsc : s * (t - c) ≤ Real.sqrt 2 :=
      (le_abs_self _).trans <| (abs_mul s (t - c)).symm ▸
        (mul_le_mul hs hc_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith
  have hmono : ∫ x : ℝ, |x - c| ^ 3 ∂ν ≤
      ∫ x : ℝ, 6 * (Real.exp (1 * (x - c)) + Real.exp ((-1) * (x - c))) ∂ν := by
    refine integral_mono (integrable_abs_cube_shift_expTiltMeasure hSG.integrable_exp t c)
      (((hint_exp 1).add (hint_exp (-1))).const_mul 6) fun x ↦ ?_
    simpa using abs_cube_le_six_mul_exp_add_exp_neg (x - c)
  have hsum_int :
      ∫ x : ℝ, 6 * (Real.exp (1 * (x - c)) + Real.exp ((-1) * (x - c))) ∂ν =
        6 * (∫ x : ℝ, Real.exp (1 * (x - c)) ∂ν + ∫ x : ℝ, Real.exp ((-1) * (x - c)) ∂ν) := by
    rw [integral_const_mul, integral_add (hint_exp 1) (hint_exp (-1))]
  have h1 := hexp_bound 1 (by norm_num)
  have h2 := hexp_bound (-1) (by norm_num)
  change ∫ x : ℝ, |x - c| ^ 3 ∂ν ≤ 12 * Real.exp (3 / 2 + Real.sqrt 2)
  linarith

private lemma norm_cexp_I_mul_sub_quad_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ) + (θ : ℂ) ^ 2 / 2‖ ≤
      |θ| ^ 3 / 6 := by
  let w : ℂ := Complex.I * (θ : ℂ)
  let H : ℝ → ℂ := fun r ↦ Complex.exp (w * (r : ℂ)) *
    (1 + w * ((1 - r : ℝ) : ℂ) + w ^ 2 * ((1 - r : ℝ) : ℂ) ^ 2 / 2)
  let F : ℝ → ℂ := fun r ↦ (w ^ 3 / 2) * ((1 - r : ℝ) : ℂ) ^ 2 * Complex.exp (w * (r : ℂ))
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (F r) r := fun r _ ↦ by
    have hc : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
    have hwr : HasDerivAt (fun x : ℝ ↦ w * (x : ℂ)) w r := by simpa using hc.const_mul w
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (w * (x : ℂ)))
        (Complex.exp (w * (r : ℂ)) * w) r := hwr.cexp
    have h1r : HasDerivAt (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) (-1) r := by
      have hsub : (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) = fun x : ℝ ↦ (1 : ℂ) - (x : ℂ) := by
        ext x; push_cast; ring
      rw [hsub]
      simpa using (hasDerivAt_const r (1 : ℂ)).fun_sub hc
    have hpoly := ((hasDerivAt_const r (1 : ℂ)).fun_add (h1r.const_mul w)).fun_add
      (((h1r.pow 2).const_mul (w ^ 2)).div_const 2)
    convert hexp.mul hpoly using 1; dsimp [F]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hw2 : w ^ 2 = -((θ : ℂ) ^ 2) := by dsimp [w]; rw [mul_pow, Complex.I_sq]; ring
  have hdiff : H 1 - H 0 =
      Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ) + (θ : ℂ) ^ 2 / 2 := by
    have h1 : H 1 = Complex.exp w := by simp [H]
    have h0 : H 0 = 1 + w + w ^ 2 / 2 := by simp [H]
    rw [h1, h0, hw2]; dsimp [w]; ring
  rw [← hdiff, ← hftc]
  have hnorm_le : ‖∫ r in (0 : ℝ)..1, F r‖ ≤ ∫ r in (0 : ℝ)..1, ‖F r‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hnorm_eq : (fun r : ℝ ↦ ‖F r‖) = fun r : ℝ ↦ (|θ| ^ 3 / 2) * (1 - r) ^ 2 := by
    ext r; dsimp [F, w]
    have hnorm_exp : ‖Complex.exp (Complex.I * (θ : ℂ) * (r : ℂ))‖ = 1 := by
      rw [show Complex.I * (θ : ℂ) * (r : ℂ) = ((θ * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, hnorm_exp, mul_one]
    norm_num
  have hint_sq : ∫ r in (0 : ℝ)..1, (1 - r) ^ 2 = (1 : ℝ) / 3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ 2) 1]
    simp [integral_pow]; norm_num
  rw [hnorm_eq, intervalIntegral.integral_const_mul, hint_sq] at hnorm_le
  linarith

private lemma abs_exp_neg_sub_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - 1 + x| ≤ x ^ 2 / 2 := by
  have h_nonneg : 0 ≤ Real.exp (-x) - 1 + x := by linarith [Real.add_one_le_exp (-x)]
  rw [abs_of_nonneg h_nonneg]
  let g : ℝ → ℝ := fun y ↦ y ^ 2 / 2 - (Real.exp (-y) - 1 + y)
  have hmono : Monotone g := monotone_of_deriv_nonneg (by fun_prop) fun y ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
      convert ((hasDerivAt_pow 2 y).div_const (2 : ℝ)) using 1; ring
    have hd2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z) - 1 + z) (1 - Real.exp (-y)) y :=
      (((hasDerivAt_neg y).exp.sub_const 1).fun_add (hasDerivAt_id y)).congr_deriv (by ring)
    rw [(hd1.fun_sub hd2).deriv]
    linarith [Real.add_one_le_exp (-y)]
  have hgx := hmono hx
  dsimp [g] at hgx
  norm_num at hgx
  linarith

/-- Uniform quadratic expansion of the centered tilted characteristic function under `CondSG μ`
for `A(t) ≤ 1` (`lem:uniform-characteristic-expansion`, eq. `eq:characteristic-expansion`). -/
theorem norm_tilted_charFun_sub_quad_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hSG : CondSG μ) {t : ℝ} (ht : laplaceDefectA μ t ≤ 1) (u : ℝ) :
    ‖Complex.exp (-Complex.I * (u : ℂ) * deriv (cgf id μ) t) *
        (complexMGF id μ (t + u * Complex.I) / (mgf id μ t : ℂ)) -
        (1 - ((iteratedDeriv 2 (cgf id μ) t * u ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      (2 * Real.exp (3 / 2 + Real.sqrt 2)) * |u| ^ 3 := by
  let ν : Measure ℝ := expTiltMeasure μ t
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_expTiltMeasure (hSG.integrable_exp t)
  have ht_int : t ∈ interior (integrableExpSet id μ) := by
    simp [integrableExpSet_id_eq_univ hSG.integrable_exp]
  let c : ℝ := deriv (cgf id μ) t
  let σ2 : ℝ := iteratedDeriv 2 (cgf id μ) t
  have hm1 : Integrable (fun x : ℝ ↦ x * Real.exp (t * x)) μ := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht_int 1
  have hm2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (t * x)) μ := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht_int 2
  have hint_cexp : Integrable
      (fun x : ℝ ↦ Complex.exp (Complex.I * ((u * (x - c) : ℝ) : ℂ))) ν :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  have hint_sub : Integrable (fun x : ℝ ↦ x - c) ν := by
    rw [integrable_expTiltMeasure_iff (hSG.integrable_exp t)]
    have h_eq : (fun x : ℝ ↦ Real.exp (t * x) • (x - c)) =
        fun x : ℝ ↦ x * Real.exp (t * x) - c * Real.exp (t * x) := by
      ext x; rw [smul_eq_mul]; ring
    rw [h_eq]; exact hm1.sub ((hSG.integrable_exp t).const_mul c)
  have hint_sq_real : Integrable (fun x : ℝ ↦ (x - c) ^ 2) ν := by
    rw [integrable_expTiltMeasure_iff (hSG.integrable_exp t)]
    have h_eq : (fun x : ℝ ↦ Real.exp (t * x) • (x - c) ^ 2) =
        fun x : ℝ ↦ x ^ 2 * Real.exp (t * x) - (2 * c) * (x * Real.exp (t * x)) +
          c ^ 2 * Real.exp (t * x) := by ext x; rw [smul_eq_mul]; ring
    rw [h_eq]
    exact (hm2.sub (hm1.const_mul (2 * c))).add ((hSG.integrable_exp t).const_mul (c ^ 2))
  have h_lin_eq : (fun x : ℝ ↦ Complex.I * ((u * (x - c) : ℝ) : ℂ)) =
      fun x : ℝ ↦ (Complex.I * (u : ℂ)) * ((x - c : ℝ) : ℂ) := by ext x; push_cast; ring
  have h_quad_eq : (fun x : ℝ ↦ ((u * (x - c) : ℝ) : ℂ) ^ 2 / 2) =
      fun x : ℝ ↦ ((u : ℂ) ^ 2 / 2) * (((x - c) ^ 2 : ℝ) : ℂ) := by ext x; push_cast; ring
  have hint_lin : Integrable (fun x : ℝ ↦ Complex.I * ((u * (x - c) : ℝ) : ℂ)) ν :=
    h_lin_eq ▸ hint_sub.ofReal.const_mul (Complex.I * (u : ℂ))
  have hint_quad : Integrable (fun x : ℝ ↦ ((u * (x - c) : ℝ) : ℂ) ^ 2 / 2) ν :=
    h_quad_eq ▸ hint_sq_real.ofReal.const_mul ((u : ℂ) ^ 2 / 2)
  have h1 : ∫ x : ℝ, Complex.exp (Complex.I * ((u * (x - c) : ℝ) : ℂ)) ∂ν =
      Complex.exp (-Complex.I * (u : ℂ) * (c : ℂ)) *
        (complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ t : ℂ)) := by
    have hfn : (fun x : ℝ ↦ Complex.exp (Complex.I * ((u * (x - c) : ℝ) : ℂ))) =
        fun x : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) * (c : ℂ)) *
          Complex.exp (((u : ℂ) * Complex.I) * (x : ℂ)) := by
      ext x; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfn, integral_const_mul, ← complexMGF_expTiltMeasure μ t ((u : ℂ) * Complex.I)]; rfl
  have h3 : ∫ x : ℝ, Complex.I * ((u * (x - c) : ℝ) : ℂ) ∂ν = 0 := by
    rw [h_lin_eq, integral_const_mul, integral_complex_ofReal,
      integral_sub_deriv_cgf_expTiltMeasure ht_int, Complex.ofReal_zero, mul_zero]
  have h4 : ∫ x : ℝ, ((u * (x - c) : ℝ) : ℂ) ^ 2 / 2 ∂ν = ((σ2 * u ^ 2 / 2 : ℝ) : ℂ) := by
    rw [h_quad_eq, integral_const_mul, integral_complex_ofReal,
      integral_sub_deriv_cgf_sq_expTiltMeasure ht_int]
    push_cast; ring
  have hint12 : Integrable
      (fun x : ℝ ↦ Complex.exp (Complex.I * ((u * (x - c) : ℝ) : ℂ)) - 1) ν :=
    hint_cexp.sub (integrable_const (1 : ℂ))
  have hint123 : Integrable (fun x : ℝ ↦
      Complex.exp (Complex.I * ((u * (x - c) : ℝ) : ℂ)) - 1 -
        Complex.I * ((u * (x - c) : ℝ) : ℂ)) ν :=
    hint12.sub hint_lin
  let f : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((u * (x - c) : ℝ) : ℂ)) - 1 -
    Complex.I * ((u * (x - c) : ℝ) : ℂ) + ((u * (x - c) : ℝ) : ℂ) ^ 2 / 2
  have h_id :
      Complex.exp (-Complex.I * (u : ℂ) * (c : ℂ)) *
          (complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ t : ℂ)) -
          (1 - ((σ2 * u ^ 2 / 2 : ℝ) : ℂ)) = ∫ x : ℝ, f x ∂ν := by
    dsimp [f]
    rw [integral_add hint123 hint_quad, integral_sub hint12 hint_lin,
      integral_sub hint_cexp (integrable_const (1 : ℂ)), integral_const, probReal_univ, one_smul,
      h1, h3, h4]
    ring
  change ‖Complex.exp (-Complex.I * (u : ℂ) * (c : ℂ)) *
      (complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ t : ℂ)) -
      (1 - ((σ2 * u ^ 2 / 2 : ℝ) : ℂ))‖ ≤ _
  rw [h_id]
  have hint_rhs : Integrable (fun x : ℝ ↦ (|u| ^ 3 / 6) * |x - c| ^ 3) ν :=
    (integrable_abs_cube_shift_expTiltMeasure hSG.integrable_exp t c).const_mul _
  have hle_int : ∫ x : ℝ, ‖f x‖ ∂ν ≤ ∫ x : ℝ, (|u| ^ 3 / 6) * |x - c| ^ 3 ∂ν :=
    integral_mono (hint123.add hint_quad).norm hint_rhs fun x ↦ by
      have h_eq : |u * (x - c)| ^ 3 / 6 = (|u| ^ 3 / 6) * |x - c| ^ 3 := by
        rw [abs_mul, mul_pow]; ring
      exact (norm_cexp_I_mul_sub_quad_le (u * (x - c))).trans_eq h_eq
  calc ‖∫ x : ℝ, f x ∂ν‖ ≤ ∫ x : ℝ, ‖f x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (|u| ^ 3 / 6) * |x - c| ^ 3 ∂ν := hle_int
    _ = (|u| ^ 3 / 6) * ∫ x : ℝ, |x - c| ^ 3 ∂ν := integral_const_mul _ _
    _ ≤ (|u| ^ 3 / 6) * (12 * Real.exp (3 / 2 + Real.sqrt 2)) :=
        mul_le_mul_of_nonneg_left (integral_abs_sub_deriv_cgf_cube_le hSG ht) (by positivity)
    _ = (2 * Real.exp (3 / 2 + Real.sqrt 2)) * |u| ^ 3 := by ring

/-- Uniform Gaussian approximation of the centered tilted characteristic function under `CondSG μ`
for `A(t) ≤ 1` (`lem:uniform-characteristic-expansion`,
eq. `eq:uniform-characteristic-expansion 1`). -/
theorem norm_tilted_charFun_sub_gaussian_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hSG : CondSG μ) {t : ℝ} (ht : laplaceDefectA μ t ≤ 1) (u : ℝ) :
    ‖Complex.exp (-Complex.I * (u : ℂ) * deriv (cgf id μ) t) *
        (complexMGF id μ (t + u * Complex.I) / (mgf id μ t : ℂ)) -
        Complex.exp (-((iteratedDeriv 2 (cgf id μ) t * u ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      (2 * Real.exp (3 / 2 + Real.sqrt 2)) * |u| ^ 3 +
        (iteratedDeriv 2 (cgf id μ) t) ^ 2 * u ^ 4 / 8 := by
  let x : ℝ := iteratedDeriv 2 (cgf id μ) t * u ^ 2 / 2
  have hx_nonneg : 0 ≤ x := div_nonneg (mul_nonneg
    (iteratedDeriv_two_cgf_id_nonneg hSG.integrable_exp t) (sq_nonneg u)) two_pos.le
  have hgauss : ‖(1 - (x : ℂ)) - Complex.exp (-(x : ℂ))‖ ≤
      (iteratedDeriv 2 (cgf id μ) t) ^ 2 * u ^ 4 / 8 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp,
      show (1 - (x : ℂ)) - ((Real.exp (-x) : ℝ) : ℂ) =
        ((-(Real.exp (-x) - 1 + x) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg]
    refine (abs_exp_neg_sub_one_add_le hx_nonneg).trans_eq ?_
    dsimp [x]; ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ (1 - (x : ℂ)) _).trans
    (add_le_add (norm_tilted_charFun_sub_quad_le hSG ht u) hgauss)

end Papers.arxiv_2608_16144
