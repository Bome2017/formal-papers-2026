module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.TransformOperators

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Radial `k`-Plane and Dual `k`-Plane Transform Formulas on Real Hyperbolic Space

This module formalizes the radial reduction formulas and hyperbolic cosine rule from Section 3 of
Datta, Deshmukh, and Kumar (`arXiv:2610.39502v1`), under standard Lean axioms:

1. **Radial functions on `ℍ^{m+1}` and weighted polar norm formulas**:
   `radialHypOf`, `IsRadialHyp`, and one-dimensional polar formulas on `hypWeightMeasure` and
   `xiKWeightMeasure`.
2. **Hyperbolic cosine rule and right-angled Pythagorean theorem**:
   `cosh_hypDist_eq_cosine_rule` and `cosh_hypDist_eq_mul_of_angle_eq_pi_div_two`.
3. **One-dimensional integral representation of `R_α` on radial functions**:
   `eWeightedKPlaneTransform_radialHypOf_r`, `eWeightedKPlaneTransform_radialHypOf`,
   `isWeightedKPlaneIntegrableAt_radialHypOf_iff`, `weightedKPlaneTransform_radialHypOf_r`, and
   `weightedKPlaneTransform_radialHypOf`.
4. **Radial functions on `Ξ_k(ℍ^{m+1})` and one-dimensional representation of `R_α^*`**:
   `radialXiKOf`, `IsRadialXiK`, `eDualWeightedKPlaneTransform_radialXiKOf`, and
   `dualWeightedKPlaneTransform_radialXiKOf`.

## Main declarations

* `Papers.arxiv_2610_39502.radialHypOf`, `Papers.arxiv_2610_39502.IsRadialHyp`,
  `Papers.arxiv_2610_39502.lintegral_hypWeightMeasure_radialHypOf_r`,
  `Papers.arxiv_2610_39502.lintegral_hypWeightMeasure_radialHypOf`,
  `Papers.arxiv_2610_39502.lintegral_xiKWeightMeasure_dist`.
* `Papers.arxiv_2610_39502.cosh_hypDist_eq_cosine_rule`,
  `Papers.arxiv_2610_39502.cosh_hypDist_eq_mul_of_angle_eq_pi_div_two`.
* `Papers.arxiv_2610_39502.eWeightedKPlaneTransform_radialHypOf`,
  `Papers.arxiv_2610_39502.weightedKPlaneTransform_radialHypOf`.
* `Papers.arxiv_2610_39502.radialXiKOf`, `Papers.arxiv_2610_39502.IsRadialXiK`,
  `Papers.arxiv_2610_39502.eDualWeightedKPlaneTransform_radialXiKOf`,
  `Papers.arxiv_2610_39502.dualWeightedKPlaneTransform_radialXiKOf`.

## Source correspondence

* Section 3 (`\label{TransfosmPreliminariesSection}`, lines 304–402):
  * Definition 3.8: `radialHypOf`, `IsRadialHyp`.
  * Theorem 3.9 (`\label{CosineRuleHn}`, Eqs. `(3.7)`–`(3.8)`): `cosh_hypDist_eq_cosine_rule`,
    `cosh_hypDist_eq_mul_of_angle_eq_pi_div_two`.
  * Proposition 3.10 (`\label{FormulaForRadialFunctionsRAlpha}`, Eq. `(3.9)`):
    `eWeightedKPlaneTransform_radialHypOf`, `weightedKPlaneTransform_radialHypOf`.
  * Definition 3.11: `radialXiKOf`, `IsRadialXiK`.
  * Proposition 3.12 (`\label{RadialFunctionsDualFormula}`, Eq. `(3.11)`):
    `eDualWeightedKPlaneTransform_radialXiKOf`, `dualWeightedKPlaneTransform_radialXiKOf`.

## Formalization Notes

None in this module (Proposition 3.13 / Erratum 1 is formalized in `RadialPowerDual`).
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Private Measure-Theoretic Reduction from `lintegral` to Banach-Space Bochner Integral -/

private lemma measurable_hypDist_origin (m : ℕ) :
    Measurable (fun x : HypSpace m ↦ hypDist (hypOrigin m) x) := by
  have heq : (fun x : HypSpace m ↦ hypDist (hypOrigin m) x) =
      fun x ↦ Real.arsinh ‖x.ofWithMetric‖ := funext fun x ↦ hypDist_hypOrigin x
  rw [heq]
  exact Real.continuous_arsinh.measurable.comp WithMetric.continuous_ofWithMetric.norm.measurable

private lemma integrable_iff_of_lintegral_eq
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {ν : Measure Y}
    {p : X → ℝ} {q : Y → ℝ} (hp : Measurable p) (hq : Measurable q)
    {w₁ : X → ℝ} {w₂ : Y → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁_nn : ∀ᵐ x ∂μ, 0 ≤ w₁ x) (hw₂_nn : ∀ᵐ y ∂ν, 0 ≤ w₂ y)
    {c : ℝ} (hc : 0 < c)
    (hL : ∀ F₀ : ℝ → ℝ≥0∞, Measurable F₀ →
      ∫⁻ x, F₀ (p x) * ENNReal.ofReal (w₁ x) ∂μ =
        ENNReal.ofReal c * ∫⁻ y, F₀ (q y) * ENNReal.ofReal (w₂ y) ∂ν)
    {f₀ : ℝ → E} (hf₀ : StronglyMeasurable f₀) :
    Integrable (fun x ↦ w₁ x • f₀ (p x)) μ ↔ Integrable (fun y ↦ w₂ y • f₀ (q y)) ν := by
  have hsm₁ : AEStronglyMeasurable (fun x ↦ w₁ x • f₀ (p x)) μ :=
    hw₁.aestronglyMeasurable.smul (hf₀.comp_measurable hp).aestronglyMeasurable
  have hsm₂ : AEStronglyMeasurable (fun y ↦ w₂ y • f₀ (q y)) ν :=
    hw₂.aestronglyMeasurable.smul (hf₀.comp_measurable hq).aestronglyMeasurable
  rw [Integrable, Integrable, and_iff_right hsm₁, and_iff_right hsm₂,
    HasFiniteIntegral, HasFiniteIntegral]
  have he₁ : (∫⁻ x, ‖w₁ x • f₀ (p x)‖ₑ ∂μ) =
      ∫⁻ x, ‖f₀ (p x)‖ₑ * ENNReal.ofReal (w₁ x) ∂μ :=
    lintegral_congr_ae (hw₁_nn.mono fun x hx ↦ by
      dsimp only; rw [eNorm_smul, Real.eNorm_of_nonneg hx, mul_comm])
  have he₂ : (∫⁻ y, ‖w₂ y • f₀ (q y)‖ₑ ∂ν) =
      ∫⁻ y, ‖f₀ (q y)‖ₑ * ENNReal.ofReal (w₂ y) ∂ν :=
    lintegral_congr_ae (hw₂_nn.mono fun y hy ↦ by
      dsimp only; rw [eNorm_smul, Real.eNorm_of_nonneg hy, mul_comm])
  rw [he₁, he₂, hL (fun t ↦ ‖f₀ t‖ₑ) hf₀.eNorm]
  have hc_pos : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
  constructor
  · intro hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc_pos.ne'] at hlt
    exact lt_irrefl _ hlt
  · intro hlt
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

private lemma integral_real_eq_of_lintegral_eq
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {p : X → ℝ} {q : Y → ℝ}
    {w₁ : X → ℝ} {w₂ : Y → ℝ}
    (hw₁_nn : ∀ᵐ x ∂μ, 0 ≤ w₁ x) (hw₂_nn : ∀ᵐ y ∂ν, 0 ≤ w₂ y)
    {c : ℝ} (hc : 0 ≤ c)
    (hL : ∀ F₀ : ℝ → ℝ≥0∞, Measurable F₀ →
      ∫⁻ x, F₀ (p x) * ENNReal.ofReal (w₁ x) ∂μ =
        ENNReal.ofReal c * ∫⁻ y, F₀ (q y) * ENNReal.ofReal (w₂ y) ∂ν)
    {g₀ : ℝ → ℝ} (hg₀ : Measurable g₀)
    (hi₁ : Integrable (fun x ↦ w₁ x * g₀ (p x)) μ)
    (hi₂ : Integrable (fun y ↦ w₂ y * g₀ (q y)) ν) :
    ∫ x, w₁ x * g₀ (p x) ∂μ = c * ∫ y, w₂ y * g₀ (q y) ∂ν := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi₁,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi₂]
  have hpos₁ : (∫⁻ x, ENNReal.ofReal (w₁ x * g₀ (p x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (g₀ (p x)) * ENNReal.ofReal (w₁ x) ∂μ :=
    lintegral_congr_ae (hw₁_nn.mono fun x hx ↦ by
      dsimp only; rw [ENNReal.ofReal_mul hx, mul_comm])
  have hpos₂ : (∫⁻ y, ENNReal.ofReal (w₂ y * g₀ (q y)) ∂ν) =
      ∫⁻ y, ENNReal.ofReal (g₀ (q y)) * ENNReal.ofReal (w₂ y) ∂ν :=
    lintegral_congr_ae (hw₂_nn.mono fun y hy ↦ by
      dsimp only; rw [ENNReal.ofReal_mul hy, mul_comm])
  have hneg₁ : (∫⁻ x, ENNReal.ofReal (-(w₁ x * g₀ (p x))) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (-g₀ (p x)) * ENNReal.ofReal (w₁ x) ∂μ :=
    lintegral_congr_ae (hw₁_nn.mono fun x hx ↦ by
      dsimp only; rw [← mul_neg, ENNReal.ofReal_mul hx, mul_comm])
  have hneg₂ : (∫⁻ y, ENNReal.ofReal (-(w₂ y * g₀ (q y))) ∂ν) =
      ∫⁻ y, ENNReal.ofReal (-g₀ (q y)) * ENNReal.ofReal (w₂ y) ∂ν :=
    lintegral_congr_ae (hw₂_nn.mono fun y hy ↦ by
      dsimp only; rw [← mul_neg, ENNReal.ofReal_mul hy, mul_comm])
  rw [hpos₁, hpos₂, hneg₁, hneg₂,
    hL (fun t ↦ ENNReal.ofReal (g₀ t)) hg₀.ennreal_ofReal,
    hL (fun t ↦ ENNReal.ofReal (-g₀ t)) hg₀.neg.ennreal_ofReal,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  ring

private lemma integral_eq_smul_of_lintegral_eq
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {ν : Measure Y}
    {p : X → ℝ} {q : Y → ℝ} (hp : Measurable p) (hq : Measurable q)
    {w₁ : X → ℝ} {w₂ : Y → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁_nn : ∀ᵐ x ∂μ, 0 ≤ w₁ x) (hw₂_nn : ∀ᵐ y ∂ν, 0 ≤ w₂ y)
    {c : ℝ} (hc : 0 < c)
    (hL : ∀ F₀ : ℝ → ℝ≥0∞, Measurable F₀ →
      ∫⁻ x, F₀ (p x) * ENNReal.ofReal (w₁ x) ∂μ =
        ENNReal.ofReal c * ∫⁻ y, F₀ (q y) * ENNReal.ofReal (w₂ y) ∂ν)
    {f₀ : ℝ → E} (hf₀ : StronglyMeasurable f₀) :
    ∫ x, w₁ x • f₀ (p x) ∂μ = c • ∫ y, w₂ y • f₀ (q y) ∂ν := by
  by_cases hcomp : CompleteSpace E
  · have hiff := integrable_iff_of_lintegral_eq hp hq hw₁ hw₂ hw₁_nn hw₂_nn hc hL hf₀
    by_cases hint : Integrable (fun x ↦ w₁ x • f₀ (p x)) μ
    · have hint₂ : Integrable (fun y ↦ w₂ y • f₀ (q y)) ν := hiff.mp hint
      by_contra hne
      obtain ⟨L, _, hL_norm⟩ := exists_dual_vector ℝ
        ((∫ x, w₁ x • f₀ (p x) ∂μ) - c • ∫ y, w₂ y • f₀ (q y) ∂ν)
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
      have hLf₀ : Measurable (fun t ↦ L (f₀ t)) :=
        (L.continuous.comp_stronglyMeasurable hf₀).measurable
      have hLHS : L (∫ x, w₁ x • f₀ (p x) ∂μ) = ∫ x, w₁ x * L (f₀ (p x)) ∂μ := by
        rw [← L.integral_comp_comm hint]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [L.map_smul, smul_eq_mul]
      have hRHS : L (c • ∫ y, w₂ y • f₀ (q y) ∂ν) = c * ∫ y, w₂ y * L (f₀ (q y)) ∂ν := by
        rw [L.map_smul, smul_eq_mul, ← L.integral_comp_comm hint₂]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [L.map_smul, smul_eq_mul]
      have hi₁_L : Integrable (fun x ↦ w₁ x * L (f₀ (p x))) μ := by
        simpa only [L.map_smul, smul_eq_mul] using L.integrable_comp hint
      have hi₂_L : Integrable (fun y ↦ w₂ y * L (f₀ (q y))) ν := by
        simpa only [L.map_smul, smul_eq_mul] using L.integrable_comp hint₂
      have heq_real := integral_real_eq_of_lintegral_eq hw₁_nn hw₂_nn hc.le hL hLf₀ hi₁_L hi₂_L
      have hzero : L ((∫ x, w₁ x • f₀ (p x) ∂μ) - c • ∫ y, w₂ y • f₀ (q y) ∂ν) = 0 := by
        rw [map_sub, hLHS, hRHS, heq_real, sub_self]
      rw [hzero] at hL_norm
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne) hL_norm.symm
    · have hint₂ : ¬ Integrable (fun y ↦ w₂ y • f₀ (q y)) ν := fun h ↦ hint (hiff.mpr h)
      rw [integral_undef hint, integral_undef hint₂, smul_zero]
  · rw [integral_of_not_completeSpace hcomp, integral_of_not_completeSpace hcomp, smul_zero]

/-! ### 2. Radial Functions on `ℍ^{m+1}` and Polar Norm Formulas (Definition 3.8) -/

/-- Radial function `x ↦ f₀ (cosh d(0, x))` on `ℍ^{m+1}` (`HypSpace m`) associated to a
one-variable profile `f₀ : ℝ → E`. -/
def radialHypOf {E : Type*} (m : ℕ) (f₀ : ℝ → E) (x : HypSpace m) : E :=
  f₀ (Real.cosh (hypDist (hypOrigin m) x))

theorem radialHypOf_def {E : Type*} (m : ℕ) (f₀ : ℝ → E) :
    radialHypOf m f₀ = fun x ↦ f₀ (Real.cosh (hypDist (hypOrigin m) x)) := by rfl

@[simp]
theorem radialHypOf_apply {E : Type*} (m : ℕ) (f₀ : ℝ → E) (x : HypSpace m) :
    radialHypOf m f₀ x = f₀ (Real.cosh (hypDist (hypOrigin m) x)) := by rfl

theorem radialHypOf_hypOrigin {E : Type*} (m : ℕ) (f₀ : ℝ → E) :
    radialHypOf m f₀ (hypOrigin m) = f₀ 1 := by
  simp [radialHypOf]

theorem radialHypOf_hypPolarOrigin {E : Type*} (m : ℕ) (f₀ : ℝ → E) (r : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    radialHypOf m f₀ (hypPolarOrigin r ω) = f₀ (Real.cosh r) := by
  rw [radialHypOf_apply, cosh_hypDist_eq, ofWithMetric_hypOrigin, hypTime_zero, one_mul,
    inner_zero_left, sub_zero, hypTime_hypPolarOrigin]

@[fun_prop]
theorem measurable_radialHypOf {E : Type*} [MeasurableSpace E] (m : ℕ) {f₀ : ℝ → E}
    (hf₀ : Measurable f₀) : Measurable (radialHypOf m f₀) :=
  hf₀.comp (Real.continuous_cosh.measurable.comp (measurable_hypDist_origin m))

theorem stronglyMeasurable_radialHypOf {E : Type*} [TopologicalSpace E] {m : ℕ} {f₀ : ℝ → E}
    (hf₀ : StronglyMeasurable f₀) : StronglyMeasurable (radialHypOf m f₀) :=
  hf₀.comp_measurable (Real.continuous_cosh.measurable.comp (measurable_hypDist_origin m))

/-- A function `f : HypSpace m → E` is **radial** around `hypOrigin m` if it factors as
`x ↦ f₀ (cosh d(0, x))` for some profile `f₀ : ℝ → E`. -/
def IsRadialHyp {E : Type*} {m : ℕ} (f : HypSpace m → E) : Prop :=
  ∃ f₀ : ℝ → E, f = radialHypOf m f₀

theorem isRadialHyp_def {E : Type*} {m : ℕ} (f : HypSpace m → E) :
    IsRadialHyp f ↔ ∃ f₀ : ℝ → E, f = radialHypOf m f₀ := by rfl

theorem isRadialHyp_radialHypOf {E : Type*} (m : ℕ) (f₀ : ℝ → E) :
    IsRadialHyp (radialHypOf m f₀) :=
  ⟨f₀, rfl⟩

/-- Equivalence of `IsRadialHyp` with a profile defined on `[1, ∞)`. -/
theorem isRadialHyp_iff_ici {E : Type*} {m : ℕ} (f : HypSpace m → E) :
    IsRadialHyp f ↔
      ∃ g : Set.Ici (1 : ℝ) → E,
        ∀ x : HypSpace m, f x = g ⟨Real.cosh (hypDist (hypOrigin m) x), Real.one_le_cosh _⟩ := by
  classical
  constructor
  · rintro ⟨f₀, rfl⟩
    exact ⟨fun t ↦ f₀ t.1, fun _ ↦ rfl⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun t ↦ if ht : 1 ≤ t then g ⟨t, ht⟩ else g ⟨1, le_rfl⟩, funext fun x ↦ ?_⟩
    rw [hg x, radialHypOf_apply, dite_eq_left (Real.one_le_cosh _)]

/-- Polar lower Lebesgue integral formula on `hypWeightMeasure m μ₁ μ₂` for a function of
hyperbolic distance `d(0, x)`. -/
theorem lintegral_hypWeightMeasure_dist {m : ℕ} (μ₁ μ₂ : ℝ) {Ψ : ℝ → ℝ≥0∞}
    (hΨ : Measurable Ψ) :
    ∫⁻ x, Ψ (hypDist (hypOrigin m) x) ∂hypWeightMeasure m μ₁ μ₂ =
      ENNReal.ofReal (sphereArea (m + 1)) *
        ∫⁻ r in Set.Ioi (0 : ℝ),
          Ψ r * ENNReal.ofReal (Real.sinh r ^ (μ₁ + (m : ℝ)) * Real.cosh r ^ μ₂) := by
  have hΨx : Measurable (fun x : HypSpace m ↦ Ψ (hypDist (hypOrigin m) x)) :=
    hΨ.comp (measurable_hypDist_origin m)
  have hw : Measurable (fun x : HypSpace m ↦ ENNReal.ofReal (hypWeight m μ₁ μ₂ x)) :=
    (measurable_hypWeight m μ₁ μ₂).ennreal_ofReal
  rw [hypWeightMeasure_def, lintegral_withDensity_eq_lintegral_mul₀' hw.aemeasurable
    hΨx.aemeasurable,
    lintegral_hypSpace_polar (hypOrigin m)
      (F := (fun x ↦ ENNReal.ofReal (hypWeight m μ₁ μ₂ x)) *
        fun x ↦ Ψ (hypDist (hypOrigin m) x))
      (hw.mul hΨx)]
  have hconst : ∀ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      (∫⁻ t in Set.Ioi (0 : ℝ),
        ((fun x ↦ ENNReal.ofReal (hypWeight m μ₁ μ₂ x)) *
          fun x ↦ Ψ (hypDist (hypOrigin m) x)) (hypPolarAt (hypOrigin m) t ω) *
          ENNReal.ofReal (Real.sinh t ^ m)) =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        Ψ r * ENNReal.ofReal (Real.sinh r ^ (μ₁ + (m : ℝ)) * Real.cosh r ^ μ₂) := fun ω ↦ by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hsh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
    have hch : 0 < Real.cosh r := Real.cosh_pos r
    rw [Pi.mul_apply, hypPolarAt_hypOrigin, hypWeight_def,
      hypDist_hypOrigin_hypPolarOrigin hr.le ω, mul_comm (ENNReal.ofReal _), mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (Real.sinh r) m,
      show Real.sinh r ^ μ₁ * Real.cosh r ^ μ₂ * Real.sinh r ^ (m : ℝ) =
        (Real.sinh r ^ μ₁ * Real.sinh r ^ (m : ℝ)) * Real.cosh r ^ μ₂ by ring,
      ← Real.rpow_add hsh]
  rw [lintegral_congr hconst, lintegral_const, ← ofReal_sphereArea (m + 1), mul_comm]

/-- Polar lower Lebesgue integral formula on `hypWeightMeasure m μ₁ μ₂` for `radialHypOf m F₀` in
the geodesic radius `r ∈ (0, ∞)`. -/
theorem lintegral_hypWeightMeasure_radialHypOf_r {m : ℕ} (μ₁ μ₂ : ℝ) {F₀ : ℝ → ℝ≥0∞}
    (hF₀ : Measurable F₀) :
    ∫⁻ x, radialHypOf m F₀ x ∂hypWeightMeasure m μ₁ μ₂ =
      ENNReal.ofReal (sphereArea (m + 1)) *
        ∫⁻ r in Set.Ioi (0 : ℝ),
          F₀ (Real.cosh r) * ENNReal.ofReal (Real.sinh r ^ (μ₁ + (m : ℝ)) * Real.cosh r ^ μ₂) :=
  lintegral_hypWeightMeasure_dist μ₁ μ₂ (hF₀.comp Real.continuous_cosh.measurable)

private lemma image_cosh_Ioi_zero : Real.cosh '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [← Real.cosh_zero]
    exact Real.cosh_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr.le) hr
  · intro ht
    exact ⟨Real.arcosh t, Real.arcosh_pos ht, Real.cosh_arcosh ht.le⟩

/-- One-dimensional `t = cosh r ∈ (1, ∞)` formula on `hypWeightMeasure m μ₁ μ₂` for
`radialHypOf m F₀`. -/
theorem lintegral_hypWeightMeasure_radialHypOf {m : ℕ} (μ₁ μ₂ : ℝ) {F₀ : ℝ → ℝ≥0∞}
    (hF₀ : Measurable F₀) :
    ∫⁻ x, radialHypOf m F₀ x ∂hypWeightMeasure m μ₁ μ₂ =
      ENNReal.ofReal (sphereArea (m + 1)) *
        ∫⁻ t in Set.Ioi (1 : ℝ),
          F₀ t * ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) := by
  rw [lintegral_hypWeightMeasure_radialHypOf_r μ₁ μ₂ hF₀]
  congr 1
  rw [← image_cosh_Ioi_zero,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
      (fun r _ ↦ (Real.hasDerivAt_cosh r).hasDerivWithinAt)
      (Real.cosh_strictMonoOn.monotoneOn.mono Set.Ioi_subset_Ici_self)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hsh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hsq : Real.cosh r ^ 2 - 1 = Real.sinh r ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq r]
  have hrpow : (Real.sinh r ^ 2) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) =
      Real.sinh r ^ (μ₁ + (m : ℝ) - 1) := by
    rw [← Real.rpow_natCast (Real.sinh r) 2, ← Real.rpow_mul hsh.le]
    congr 1
    ring
  rw [hsq, hrpow, mul_comm (ENNReal.ofReal (Real.sinh r)), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  calc
    Real.sinh r ^ (μ₁ + (m : ℝ)) * Real.cosh r ^ μ₂
      = (Real.sinh r ^ (μ₁ + (m : ℝ) - 1) * Real.sinh r ^ (1 : ℝ)) * Real.cosh r ^ μ₂ := by
          rw [← Real.rpow_add hsh]
          ring_nf
    _ = Real.sinh r ^ (μ₁ + (m : ℝ) - 1) * Real.cosh r ^ μ₂ * Real.sinh r := by
          rw [Real.rpow_one]
          ring

/-- Polar lower Lebesgue integral formula on `xiKWeightMeasure m k hk ν₁ ν₂` for a function of
`distOriginXiK ξ`. -/
theorem lintegral_xiKWeightMeasure_dist {m k : ℕ} (hk : k ≤ m) (ν₁ ν₂ : ℝ)
    {Ψ : ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ξ, Ψ (distOriginXiK ξ) ∂xiKWeightMeasure m k hk ν₁ ν₂ =
      ENNReal.ofReal (sphereArea (m - k + 1)) *
        ∫⁻ h in Set.Ioi (0 : ℝ),
          Ψ h * ENNReal.ofReal
            (Real.sinh h ^ (ν₁ + (m - k : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ))) := by
  have hΨξ : Measurable (fun ξ : XiK m k ↦ Ψ (distOriginXiK ξ)) :=
    hΨ.comp (measurable_distOriginXiK m k)
  have hw : Measurable (fun ξ : XiK m k ↦ ENNReal.ofReal (xiKWeight ν₁ ν₂ ξ)) :=
    (measurable_xiKWeight m k ν₁ ν₂).ennreal_ofReal
  rw [xiKWeightMeasure_def]
  have hd : ∫⁻ ξ, Ψ (distOriginXiK ξ)
      ∂(xiKMeasure m k hk).withDensity (fun ξ ↦ ENNReal.ofReal (xiKWeight ν₁ ν₂ ξ)) =
      ∫⁻ ξ : XiK m k, ENNReal.ofReal (xiKWeight ν₁ ν₂ ξ) * Ψ (distOriginXiK ξ)
        ∂xiKMeasure m k hk :=
    (lintegral_withDensity_eq_lintegral_mul₀' (μ := xiKMeasure m k hk)
      hw.aemeasurable hΨξ.aemeasurable).trans (lintegral_congr fun _ ↦ rfl)
  have hmul_meas : Measurable (fun ξ : XiK m k ↦
      ENNReal.ofReal (xiKWeight ν₁ ν₂ ξ) * Ψ (distOriginXiK ξ)) := by fun_prop
  rw [hd, lintegral_xiKMeasure m k hk hmul_meas]
  congr 1
  have hconst : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      (∫⁻ θ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (xiKWeight ν₁ ν₂ (orthActXiK Q (stdXiKAt m k hk θ))) *
          Ψ (distOriginXiK (orthActXiK Q (stdXiKAt m k hk θ))) *
          ENNReal.ofReal (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k)) =
      ∫⁻ h in Set.Ioi (0 : ℝ),
        Ψ h * ENNReal.ofReal
          (Real.sinh h ^ (ν₁ + (m - k : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ))) :=
    fun Q ↦ by
      refine setLIntegral_congr_fun measurableSet_Ioi fun h (hh : 0 < h) ↦ ?_
      have hsh : 0 < Real.sinh h := Real.sinh_pos_iff.mpr hh
      have hch : 0 < Real.cosh h := Real.cosh_pos h
      rw [xiKWeight_def, distOriginXiK_orthActXiK,
        distOriginXiK_stdXiKAt m k hk hh.le, mul_comm (ENNReal.ofReal _), mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_natCast (Real.sinh h) (m - k), Nat.cast_sub hk,
        ← Real.rpow_natCast (Real.cosh h) k,
        show Real.sinh h ^ ν₁ * Real.cosh h ^ ν₂ *
            (Real.sinh h ^ ((m : ℝ) - (k : ℝ)) * Real.cosh h ^ (k : ℝ)) =
          (Real.sinh h ^ ν₁ * Real.sinh h ^ ((m : ℝ) - (k : ℝ))) *
            (Real.cosh h ^ ν₂ * Real.cosh h ^ (k : ℝ)) by ring,
        ← Real.rpow_add hsh, ← Real.rpow_add hch]
  rw [lintegral_congr hconst, lintegral_const, measure_univ, mul_one]

/-! ### 3. Hyperbolic Cosine Rule and Pythagorean Theorem (Theorem 3.9) -/

/-- **Hyperbolic first law of cosines on `ℍ^{m+1}`**: for any points `p, q, r ∈ HypSpace m`,
`cosh d(q, r) = cosh d(p, q) cosh d(p, r) - sinh d(p, q) sinh d(p, r) cos ∠_p(q, r)`. -/
theorem cosh_hypDist_eq_cosine_rule {m : ℕ} (p q r : HypSpace m) :
    Real.cosh (hypDist q r) =
      Real.cosh (hypDist p q) * Real.cosh (hypDist p r) -
        Real.sinh (hypDist p q) * Real.sinh (hypDist p r) *
          Real.cos (TauCeti.Hyperboloid.hyperboloidAngle
            (hypSpaceToHyperboloid m p)
            (hypSpaceToHyperboloid m q)
            (hypSpaceToHyperboloid m r)) := by
  simpa only [hyperboloidDist_hypSpaceToHyperboloid] using
    TauCeti.Hyperboloid.cosh_hyperboloidDist_eq_first_law_of_cosines
      (hypSpaceToHyperboloid m p) (hypSpaceToHyperboloid m q) (hypSpaceToHyperboloid m r)

/-- **Hyperbolic Pythagorean theorem on `ℍ^{m+1}`**: when the geodesic angle at `p` equals
`π / 2`, `cosh d(q, r) = cosh d(p, q) * cosh d(p, r)`. -/
theorem cosh_hypDist_eq_mul_of_angle_eq_pi_div_two {m : ℕ} {p q r : HypSpace m}
    (hright : TauCeti.Hyperboloid.hyperboloidAngle
      (hypSpaceToHyperboloid m p)
      (hypSpaceToHyperboloid m q)
      (hypSpaceToHyperboloid m r) = Real.pi / 2) :
    Real.cosh (hypDist q r) = Real.cosh (hypDist p q) * Real.cosh (hypDist p r) := by
  rw [cosh_hypDist_eq_cosine_rule p q r, hright, Real.cos_pi_div_two, mul_zero, sub_zero]

/-- Right-angle equivalence on `HypSpace m` for distinct vertices `q ≠ p` and `r ≠ p`. -/
theorem hyperboloidAngle_hypSpaceToHyperboloid_eq_pi_div_two_iff {m : ℕ} {p q r : HypSpace m}
    (hq : q ≠ p) (hr : r ≠ p) :
    TauCeti.Hyperboloid.hyperboloidAngle
        (hypSpaceToHyperboloid m p)
        (hypSpaceToHyperboloid m q)
        (hypSpaceToHyperboloid m r) = Real.pi / 2 ↔
      Real.cosh (hypDist q r) = Real.cosh (hypDist p q) * Real.cosh (hypDist p r) := by
  have hq' : hypSpaceToHyperboloid m q ≠ hypSpaceToHyperboloid m p :=
    fun h ↦ hq ((hypSpaceToHyperboloid m).injective h)
  have hr' : hypSpaceToHyperboloid m r ≠ hypSpaceToHyperboloid m p :=
    fun h ↦ hr ((hypSpaceToHyperboloid m).injective h)
  simpa only [hyperboloidDist_hypSpaceToHyperboloid] using
    TauCeti.Hyperboloid.hyperboloidAngle_eq_pi_div_two_iff hq' hr'

/-! ### 4. Radial Formula for `R_α` (Proposition 3.10) -/

/-- Polar `r ∈ (0, ∞)` formula for `eWeightedKPlaneTransform` on a radial function
`radialHypOf m F₀`. -/
theorem eWeightedKPlaneTransform_radialHypOf_r {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ)
    {F₀ : ℝ → ℝ≥0∞} (hF₀ : Measurable F₀) (ξ : XiK m k) :
    eWeightedKPlaneTransform hk1 α (radialHypOf m F₀) ξ =
      ENNReal.ofReal (sphereArea k) *
        ∫⁻ r in Set.Ioi (0 : ℝ),
          F₀ (Real.cosh (distOriginXiK ξ) * Real.cosh r) *
            ENNReal.ofReal (Real.sinh r ^ (α - 1)) := by
  have hw : Measurable (fun x : HypSpace m ↦
      ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))) := by
    have hc : Continuous (fun x : HypSpace m ↦ hypDist x (originFoot ξ)) := by
      simpa only [hypDist_comm _ (originFoot ξ)] using continuous_hypDist_right (originFoot ξ)
    exact ((Real.continuous_sinh.measurable.comp hc.measurable).pow_const _).ennreal_ofReal
  have hG : Measurable (fun x : HypSpace m ↦
      radialHypOf m F₀ x *
        ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))) :=
    (measurable_radialHypOf m hF₀).mul hw
  rw [eWeightedKPlaneTransform_def, lintegral_xiKSubmanifoldMeasure_polar hk1 ξ hG]
  have h_inner : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin ((k - 1) + 1))) 1,
        (radialHypOf m F₀ ((xiKIsoParam hk1 ξ (hypPolarOrigin r ω)).1) *
          ENNReal.ofReal
            (Real.sinh (hypDist ((xiKIsoParam hk1 ξ (hypPolarOrigin r ω)).1) (originFoot ξ)) ^
              (α - (k : ℝ))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin ((k - 1) + 1)))).toSphere) *
        ENNReal.ofReal (Real.sinh r ^ (k - 1)) =
      ENNReal.ofReal (sphereArea k) *
        (F₀ (Real.cosh (distOriginXiK ξ) * Real.cosh r) *
          ENNReal.ofReal (Real.sinh r ^ (α - 1))) := by
    intro r (hr : 0 < r)
    have hsh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
    have hconst : ∀ ω : sphere (0 : EuclideanSpace ℝ (Fin ((k - 1) + 1))) 1,
        radialHypOf m F₀ ((xiKIsoParam hk1 ξ (hypPolarOrigin r ω)).1) *
          ENNReal.ofReal
            (Real.sinh (hypDist ((xiKIsoParam hk1 ξ (hypPolarOrigin r ω)).1) (originFoot ξ)) ^
              (α - (k : ℝ))) =
        F₀ (Real.cosh (distOriginXiK ξ) * Real.cosh r) *
          ENNReal.ofReal (Real.sinh r ^ (α - (k : ℝ))) := fun ω ↦ by
      have hx_mem : (xiKIsoParam hk1 ξ (hypPolarOrigin r ω)).1 ∈ xiKSet ξ :=
        (xiKIsoParam hk1 ξ (hypPolarOrigin r ω)).2
      have hdist : hypDist (originFoot ξ) (xiKIsoParam hk1 ξ (hypPolarOrigin r ω)).1 = r := by
        rw [hypDist_originFoot_xiKIsoParam, hypDist_hypOrigin_hypPolarOrigin hr.le]
      rw [radialHypOf_apply, cosh_hypDist_origin_eq_cosh_distOriginXiK_mul ξ hx_mem, hdist,
        hypDist_comm _ (originFoot ξ), hdist]
    rw [lintegral_congr hconst, lintegral_const, ← ofReal_sphereArea ((k - 1) + 1),
      Nat.sub_add_cancel hk1, mul_comm (F₀ _ * _), mul_assoc, mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← Real.rpow_natCast (Real.sinh r) (k - 1), ← Real.rpow_add hsh,
      Nat.cast_sub hk1, Nat.cast_one,
      show α - (k : ℝ) + ((k : ℝ) - 1) = α - 1 by ring]
  rw [setLIntegral_congr_fun measurableSet_Ioi h_inner]
  exact lintegral_const_mul _
    ((hF₀.comp ((continuous_const.mul Real.continuous_cosh).measurable)).mul
      ((Real.continuous_sinh.measurable.pow_const _).ennreal_ofReal))

private lemma image_const_mul_cosh_Ioi_zero {c : ℝ} (hc : 0 < c) :
    (fun r ↦ c * Real.cosh r) '' Set.Ioi (0 : ℝ) = Set.Ioi c := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h1 : 1 < Real.cosh r := by
      rw [← Real.cosh_zero]
      exact Real.cosh_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr.le) hr
    nlinarith
  · intro hct
    have hdiv : 1 < t / c := (one_lt_div hc).mpr hct
    refine ⟨Real.arcosh (t / c), Real.arcosh_pos hdiv, ?_⟩
    rw [Real.cosh_arcosh hdiv.le, mul_div_cancel₀ _ hc.ne']

/-- **Radial formula for `R_α` in `ℝ≥0∞`**: for any measurable radial profile `F₀ : ℝ → ℝ≥0∞`
and any `ξ ∈ Ξ_k(ℍ^{m+1})` (`1 ≤ k`),
`R_α(F₀ ∘ cosh d(0, ·))(ξ) = (|S^{k-1}| / cosh^{α - 1} d(0, ξ)) *
∫_{cosh d(0, ξ)}^∞ F₀(t) (t^2 - cosh^2 d(0, ξ))^{α/2 - 1} dt`. -/
theorem eWeightedKPlaneTransform_radialHypOf {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ)
    {F₀ : ℝ → ℝ≥0∞} (hF₀ : Measurable F₀) (ξ : XiK m k) :
    eWeightedKPlaneTransform hk1 α (radialHypOf m F₀) ξ =
      ENNReal.ofReal (sphereArea k / Real.cosh (distOriginXiK ξ) ^ (α - 1)) *
        ∫⁻ t in Set.Ioi (Real.cosh (distOriginXiK ξ)),
          F₀ t * ENNReal.ofReal
            ((t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ (α / 2 - 1)) := by
  set c := Real.cosh (distOriginXiK ξ)
  have hc_pos : 0 < c := Real.cosh_pos _
  have hc_pow_pos : 0 < c ^ (α - 1) := Real.rpow_pos_of_pos hc_pos _
  have hmono : MonotoneOn (fun r ↦ c * Real.cosh r) (Set.Ioi 0) :=
    fun _ hr₁ _ hr₂ hle ↦ mul_le_mul_of_nonneg_left
      (Real.cosh_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (le_of_lt hr₁))
        (Set.mem_Ici.mpr (le_of_lt hr₂)) hle) hc_pos.le
  rw [eWeightedKPlaneTransform_radialHypOf_r hk1 α hF₀ ξ,
    ← image_const_mul_cosh_Ioi_zero hc_pos,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
      (fun r _ ↦ ((Real.hasDerivAt_cosh r).const_mul c).hasDerivWithinAt) hmono]
  have hcongr : (∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (c * Real.sinh r) *
        (F₀ (c * Real.cosh r) *
          ENNReal.ofReal (((c * Real.cosh r) ^ 2 - c ^ 2) ^ (α / 2 - 1)))) =
      ENNReal.ofReal (c ^ (α - 1)) *
        ∫⁻ r in Set.Ioi (0 : ℝ),
          F₀ (c * Real.cosh r) * ENNReal.ofReal (Real.sinh r ^ (α - 1)) := by
    trans ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (c ^ (α - 1)) *
          (F₀ (c * Real.cosh r) * ENNReal.ofReal (Real.sinh r ^ (α - 1)))
    · refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hsh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
      have hcs : 0 < c * Real.sinh r := mul_pos hc_pos hsh
      have hdiff : (c * Real.cosh r) ^ 2 - c ^ 2 = (c * Real.sinh r) ^ 2 := by
        have h1 := Real.cosh_sq_sub_sinh_sq r
        nlinarith
      have hrpow : ((c * Real.sinh r) ^ 2) ^ (α / 2 - 1) = (c * Real.sinh r) ^ (α - 2) := by
        rw [← Real.rpow_natCast (c * Real.sinh r) 2, ← Real.rpow_mul hcs.le]
        congr 1
        ring
      have hprod : (c * Real.sinh r) * (c * Real.sinh r) ^ (α - 2) =
          c ^ (α - 1) * Real.sinh r ^ (α - 1) := by
        calc
          (c * Real.sinh r) * (c * Real.sinh r) ^ (α - 2)
            = (c * Real.sinh r) ^ (1 : ℝ) * (c * Real.sinh r) ^ (α - 2) := by rw [Real.rpow_one]
          _ = (c * Real.sinh r) ^ (α - 1) := by
                rw [← Real.rpow_add hcs]
                congr 1
                ring
          _ = c ^ (α - 1) * Real.sinh r ^ (α - 1) := Real.mul_rpow hc_pos.le hsh.le
      rw [hdiff, hrpow, mul_comm (ENNReal.ofReal (c * Real.sinh r)), mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), mul_comm ((c * Real.sinh r) ^ _), hprod,
        ENNReal.ofReal_mul hc_pow_pos.le, ← mul_assoc, mul_comm (F₀ _), mul_assoc]
    · exact lintegral_const_mul _
        ((hF₀.comp ((continuous_const.mul Real.continuous_cosh).measurable)).mul
          ((Real.continuous_sinh.measurable.pow_const _).ennreal_ofReal))
  rw [hcongr, div_eq_mul_inv, ENNReal.ofReal_mul (sphereArea_nonneg k),
    ENNReal.ofReal_inv_of_pos hc_pow_pos, mul_assoc, ← mul_assoc _⁻¹ _,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pow_pos).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- Integrability of `radialHypOf m f₀` along `ξ` in the geodesic radius `r ∈ (0, ∞)`. -/
theorem isWeightedKPlaneIntegrableAt_radialHypOf_r_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) {f₀ : ℝ → E} (hf₀ : StronglyMeasurable f₀) (ξ : XiK m k) :
    IsWeightedKPlaneIntegrableAt hk1 α (radialHypOf m f₀) ξ ↔
      IntegrableOn
        (fun r ↦ Real.sinh r ^ (α - 1) • f₀ (Real.cosh (distOriginXiK ξ) * Real.cosh r))
        (Set.Ioi 0) := by
  have hc : Continuous (fun x : HypSpace m ↦ hypDist x (originFoot ξ)) := by
    simpa only [hypDist_comm _ (originFoot ξ)] using continuous_hypDist_right (originFoot ξ)
  rw [isWeightedKPlaneIntegrableAt_def, IntegrableOn]
  exact integrable_iff_of_lintegral_eq
    (p := fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x))
    (q := fun r : ℝ ↦ Real.cosh (distOriginXiK ξ) * Real.cosh r)
    (w₁ := fun x : HypSpace m ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
    (w₂ := fun r : ℝ ↦ Real.sinh r ^ (α - 1))
    (Real.continuous_cosh.measurable.comp (measurable_hypDist_origin m))
    (continuous_const.mul Real.continuous_cosh).measurable
    ((Real.continuous_sinh.measurable.comp hc.measurable).pow_const _)
    (Real.continuous_sinh.measurable.pow_const _)
    (Filter.Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦
      Real.rpow_nonneg (Real.sinh_pos_iff.mpr hr).le _)
    (sphereArea_pos hk1)
    (fun F₀ hF₀ ↦ by
      simpa only [eWeightedKPlaneTransform_def, radialHypOf_apply] using
        eWeightedKPlaneTransform_radialHypOf_r hk1 α hF₀ ξ)
    hf₀

/-- Integrability of `radialHypOf m f₀` along `ξ` in `t ∈ (cosh d(0, ξ), ∞)`. -/
theorem isWeightedKPlaneIntegrableAt_radialHypOf_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) {f₀ : ℝ → E} (hf₀ : StronglyMeasurable f₀) (ξ : XiK m k) :
    IsWeightedKPlaneIntegrableAt hk1 α (radialHypOf m f₀) ξ ↔
      IntegrableOn
        (fun t ↦ (t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ (α / 2 - 1) • f₀ t)
        (Set.Ioi (Real.cosh (distOriginXiK ξ))) := by
  have hc : Continuous (fun x : HypSpace m ↦ hypDist x (originFoot ξ)) := by
    simpa only [hypDist_comm _ (originFoot ξ)] using continuous_hypDist_right (originFoot ξ)
  have hc_pos : 0 < sphereArea k / Real.cosh (distOriginXiK ξ) ^ (α - 1) :=
    div_pos (sphereArea_pos hk1) (Real.rpow_pos_of_pos (Real.cosh_pos _) _)
  rw [isWeightedKPlaneIntegrableAt_def, IntegrableOn]
  exact integrable_iff_of_lintegral_eq
    (p := fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x))
    (q := fun t : ℝ ↦ t)
    (w₁ := fun x : HypSpace m ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
    (w₂ := fun t : ℝ ↦ (t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ (α / 2 - 1))
    (Real.continuous_cosh.measurable.comp (measurable_hypDist_origin m))
    measurable_id
    ((Real.continuous_sinh.measurable.comp hc.measurable).pow_const _)
    (((continuous_id.pow 2).sub continuous_const).measurable.pow_const _)
    (Filter.Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : Real.cosh (distOriginXiK ξ) < t) ↦ by
      have hpos : 0 ≤ t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2 := by
        nlinarith [Real.cosh_pos (distOriginXiK ξ)]
      exact Real.rpow_nonneg hpos _)
    hc_pos
    (fun F₀ hF₀ ↦ by
      simpa only [eWeightedKPlaneTransform_def, radialHypOf_apply] using
        eWeightedKPlaneTransform_radialHypOf hk1 α hF₀ ξ)
    hf₀

/-- Bochner radial formula for `weightedKPlaneTransform` in geodesic radius `r ∈ (0, ∞)`. -/
theorem weightedKPlaneTransform_radialHypOf_r
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) {f₀ : ℝ → E} (hf₀ : StronglyMeasurable f₀) (ξ : XiK m k) :
    weightedKPlaneTransform hk1 α (radialHypOf m f₀) ξ =
      sphereArea k •
        ∫ r in Set.Ioi (0 : ℝ),
          Real.sinh r ^ (α - 1) • f₀ (Real.cosh (distOriginXiK ξ) * Real.cosh r) := by
  have hc : Continuous (fun x : HypSpace m ↦ hypDist x (originFoot ξ)) := by
    simpa only [hypDist_comm _ (originFoot ξ)] using continuous_hypDist_right (originFoot ξ)
  rw [weightedKPlaneTransform_def]
  exact integral_eq_smul_of_lintegral_eq
    (p := fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x))
    (q := fun r : ℝ ↦ Real.cosh (distOriginXiK ξ) * Real.cosh r)
    (w₁ := fun x : HypSpace m ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
    (w₂ := fun r : ℝ ↦ Real.sinh r ^ (α - 1))
    (Real.continuous_cosh.measurable.comp (measurable_hypDist_origin m))
    (continuous_const.mul Real.continuous_cosh).measurable
    ((Real.continuous_sinh.measurable.comp hc.measurable).pow_const _)
    (Real.continuous_sinh.measurable.pow_const _)
    (Filter.Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦
      Real.rpow_nonneg (Real.sinh_pos_iff.mpr hr).le _)
    (sphereArea_pos hk1)
    (fun F₀ hF₀ ↦ by
      simpa only [eWeightedKPlaneTransform_def, radialHypOf_apply] using
        eWeightedKPlaneTransform_radialHypOf_r hk1 α hF₀ ξ)
    hf₀

/-- **Bochner radial formula for `R_α`**: for any strongly measurable profile `f₀ : ℝ → E` into
a real normed space `E` and any `ξ ∈ Ξ_k(ℍ^{m+1})` (`1 ≤ k`),
`R_α(f₀ ∘ cosh d(0, ·))(ξ) = (|S^{k-1}| / cosh^{α - 1} d(0, ξ)) •
∫_{cosh d(0, ξ)}^∞ (t^2 - cosh^2 d(0, ξ))^{α/2 - 1} • f₀(t) dt`. -/
theorem weightedKPlaneTransform_radialHypOf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) {f₀ : ℝ → E} (hf₀ : StronglyMeasurable f₀) (ξ : XiK m k) :
    weightedKPlaneTransform hk1 α (radialHypOf m f₀) ξ =
      (sphereArea k / Real.cosh (distOriginXiK ξ) ^ (α - 1)) •
        ∫ t in Set.Ioi (Real.cosh (distOriginXiK ξ)),
          ((t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ (α / 2 - 1)) • f₀ t := by
  have hc : Continuous (fun x : HypSpace m ↦ hypDist x (originFoot ξ)) := by
    simpa only [hypDist_comm _ (originFoot ξ)] using continuous_hypDist_right (originFoot ξ)
  have hc_pos : 0 < sphereArea k / Real.cosh (distOriginXiK ξ) ^ (α - 1) :=
    div_pos (sphereArea_pos hk1) (Real.rpow_pos_of_pos (Real.cosh_pos _) _)
  rw [weightedKPlaneTransform_def]
  exact integral_eq_smul_of_lintegral_eq
    (p := fun x : HypSpace m ↦ Real.cosh (hypDist (hypOrigin m) x))
    (q := fun t : ℝ ↦ t)
    (w₁ := fun x : HypSpace m ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
    (w₂ := fun t : ℝ ↦ (t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ (α / 2 - 1))
    (Real.continuous_cosh.measurable.comp (measurable_hypDist_origin m))
    measurable_id
    ((Real.continuous_sinh.measurable.comp hc.measurable).pow_const _)
    (((continuous_id.pow 2).sub continuous_const).measurable.pow_const _)
    (Filter.Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : Real.cosh (distOriginXiK ξ) < t) ↦ by
      have hpos : 0 ≤ t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2 := by
        nlinarith [Real.cosh_pos (distOriginXiK ξ)]
      exact Real.rpow_nonneg hpos _)
    hc_pos
    (fun F₀ hF₀ ↦ by
      simpa only [eWeightedKPlaneTransform_def, radialHypOf_apply] using
        eWeightedKPlaneTransform_radialHypOf hk1 α hF₀ ξ)
    hf₀

/-! ### 5. Radial Functions on `Ξ_k(ℍ^{m+1})` and Formula for `R_α^*` (Def. 3.11 & Prop. 3.12) -/

/-- Radial function `ξ ↦ φ₀ (sinh d(0, ξ))` on `Ξ_k(ℍ^{m+1})` (`XiK m k`) associated to a
one-variable profile `φ₀ : ℝ → E`. -/
def radialXiKOf {E : Type*} {m k : ℕ} (φ₀ : ℝ → E) (ξ : XiK m k) : E :=
  φ₀ (Real.sinh (distOriginXiK ξ))

theorem radialXiKOf_def {E : Type*} {m k : ℕ} (φ₀ : ℝ → E) :
    radialXiKOf (m := m) (k := k) φ₀ = fun ξ ↦ φ₀ (Real.sinh (distOriginXiK ξ)) := by rfl

@[simp]
theorem radialXiKOf_apply {E : Type*} {m k : ℕ} (φ₀ : ℝ → E) (ξ : XiK m k) :
    radialXiKOf φ₀ ξ = φ₀ (Real.sinh (distOriginXiK ξ)) := by rfl

@[fun_prop]
theorem measurable_radialXiKOf {E : Type*} [MeasurableSpace E] {m k : ℕ} {φ₀ : ℝ → E}
    (hφ₀ : Measurable φ₀) : Measurable (radialXiKOf (m := m) (k := k) φ₀) :=
  hφ₀.comp (Real.continuous_sinh.measurable.comp (measurable_distOriginXiK m k))

theorem stronglyMeasurable_radialXiKOf {E : Type*} [TopologicalSpace E] {m k : ℕ} {φ₀ : ℝ → E}
    (hφ₀ : StronglyMeasurable φ₀) : StronglyMeasurable (radialXiKOf (m := m) (k := k) φ₀) :=
  hφ₀.comp_measurable (Real.continuous_sinh.measurable.comp (measurable_distOriginXiK m k))

/-- A function `φ : XiK m k → E` is **radial** if it factors as `ξ ↦ φ₀ (sinh d(0, ξ))`. -/
def IsRadialXiK {E : Type*} {m k : ℕ} (φ : XiK m k → E) : Prop :=
  ∃ φ₀ : ℝ → E, φ = radialXiKOf φ₀

theorem isRadialXiK_def {E : Type*} {m k : ℕ} (φ : XiK m k → E) :
    IsRadialXiK φ ↔ ∃ φ₀ : ℝ → E, φ = radialXiKOf φ₀ := by rfl

theorem isRadialXiK_radialXiKOf {E : Type*} {m k : ℕ} (φ₀ : ℝ → E) :
    IsRadialXiK (radialXiKOf (m := m) (k := k) φ₀) :=
  ⟨φ₀, rfl⟩

/-- Equivalence of `IsRadialXiK` with a profile defined on `[0, ∞)`. -/
theorem isRadialXiK_iff_ici {E : Type*} {m k : ℕ} (φ : XiK m k → E) :
    IsRadialXiK φ ↔
      ∃ g : Set.Ici (0 : ℝ) → E,
        ∀ ξ : XiK m k,
          φ ξ = g ⟨Real.sinh (distOriginXiK ξ),
            Real.sinh_nonneg_iff.mpr (distOriginXiK_nonneg ξ)⟩ := by
  classical
  constructor
  · rintro ⟨φ₀, rfl⟩
    exact ⟨fun s ↦ φ₀ s.1, fun _ ↦ rfl⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun s ↦ if hs : 0 ≤ s then g ⟨s, hs⟩ else g ⟨0, le_rfl⟩, funext fun ξ ↦ ?_⟩
    rw [hg ξ, radialXiKOf_apply,
      dite_eq_left (Real.sinh_nonneg_iff.mpr (distOriginXiK_nonneg ξ))]

/-- Polar lower Lebesgue integral formula on `xiKWeightMeasure` for `radialXiKOf Φ₀` in
hyperbolic distance `h ∈ (0, ∞)`. -/
theorem lintegral_xiKWeightMeasure_radialXiKOf_h {m k : ℕ} (hk : k ≤ m) (ν₁ ν₂ : ℝ)
    {Φ₀ : ℝ → ℝ≥0∞} (hΦ₀ : Measurable Φ₀) :
    ∫⁻ ξ, radialXiKOf Φ₀ ξ ∂xiKWeightMeasure m k hk ν₁ ν₂ =
      ENNReal.ofReal (sphereArea (m - k + 1)) *
        ∫⁻ h in Set.Ioi (0 : ℝ),
          Φ₀ (Real.sinh h) *
            ENNReal.ofReal (Real.sinh h ^ (ν₁ + (m - k : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ))) :=
  lintegral_xiKWeightMeasure_dist hk ν₁ ν₂ (hΦ₀.comp Real.continuous_sinh.measurable)

private lemma image_sinh_Ioi_zero : Real.sinh '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext s
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact Real.sinh_pos_iff.mpr hh
  · intro hs
    exact ⟨Real.arsinh s, by rwa [← Real.sinh_pos_iff, Real.sinh_arsinh], Real.sinh_arsinh s⟩

/-- One-dimensional `s = sinh h ∈ (0, ∞)` formula on `xiKWeightMeasure` for `radialXiKOf Φ₀`. -/
theorem lintegral_xiKWeightMeasure_radialXiKOf {m k : ℕ} (hk : k ≤ m) (ν₁ ν₂ : ℝ)
    {Φ₀ : ℝ → ℝ≥0∞} (hΦ₀ : Measurable Φ₀) :
    ∫⁻ ξ, radialXiKOf Φ₀ ξ ∂xiKWeightMeasure m k hk ν₁ ν₂ =
      ENNReal.ofReal (sphereArea (m - k + 1)) *
        ∫⁻ s in Set.Ioi (0 : ℝ),
          Φ₀ s * ENNReal.ofReal
            (s ^ (ν₁ + (m - k : ℝ)) * (1 + s ^ 2) ^ ((ν₂ + (k : ℝ) - 1) / 2)) := by
  rw [lintegral_xiKWeightMeasure_radialXiKOf_h hk ν₁ ν₂ hΦ₀]
  congr 1
  symm
  conv_lhs =>
    rw [← image_sinh_Ioi_zero,
      lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
        (fun h _ ↦ (Real.hasDerivAt_sinh h).hasDerivWithinAt)
        (Real.sinh_strictMono.monotone.monotoneOn _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun h (hh : 0 < h) ↦ ?_
  have hsh : 0 < Real.sinh h := Real.sinh_pos_iff.mpr hh
  have hch : 0 < Real.cosh h := Real.cosh_pos h
  have h1s : 1 + Real.sinh h ^ 2 = Real.cosh h ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq h]
  have hrpow : (Real.cosh h ^ 2) ^ ((ν₂ + (k : ℝ) - 1) / 2) =
      Real.cosh h ^ (ν₂ + (k : ℝ) - 1) := by
    rw [← Real.rpow_natCast (Real.cosh h) 2, ← Real.rpow_mul hch.le]
    congr 1
    norm_num; ring
  have hnn_int : 0 ≤ Real.sinh h ^ (ν₁ + (m - k : ℝ)) *
      (1 + Real.sinh h ^ 2) ^ ((ν₂ + (k : ℝ) - 1) / 2) :=
    mul_nonneg (Real.rpow_nonneg hsh.le _) (Real.rpow_nonneg (by positivity) _)
  have heq_alg : Real.sinh h ^ (ν₁ + (m - k : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ)) =
      Real.sinh h ^ (ν₁ + (m - k : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ) - 1) * Real.cosh h := by
    calc
      Real.sinh h ^ (ν₁ + (m - k : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ))
        = Real.sinh h ^ (ν₁ + (m - k : ℝ)) *
            (Real.cosh h ^ (ν₂ + (k : ℝ) - 1) * Real.cosh h ^ (1 : ℝ)) := by
            rw [← Real.rpow_add hch]
            congr 1; congr 1
            ring
      _ = Real.sinh h ^ (ν₁ + (m - k : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ) - 1) * Real.cosh h := by
            rw [Real.rpow_one]; ring
  rw [mul_comm (ENNReal.ofReal (Real.cosh h)), mul_assoc, ← ENNReal.ofReal_mul hnn_int,
    h1s, hrpow, heq_alg]

/-- Evaluation of `eDualWeightedKPlaneTransform` on `radialXiKOf Φ₀` at `hypOrigin m`. -/
theorem eDualWeightedKPlaneTransform_radialXiKOf_hypOrigin {m k : ℕ} (hk : k ≤ m) (α : ℝ)
    {Φ₀ : ℝ → ℝ≥0∞} (hΦ₀ : Measurable Φ₀) :
    eDualWeightedKPlaneTransform hk α (radialXiKOf Φ₀) (hypOrigin m) =
      Φ₀ 0 * ENNReal.ofReal ((0 : ℝ) ^ (α - (k : ℝ))) := by
  rw [eDualWeightedKPlaneTransform_eq_lintegral_orth hk α (measurable_radialXiKOf hΦ₀)
    (g := 1) (one_smul _ _)]
  have hconst : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      radialXiKOf Φ₀ (lorentzActXiK 1 (orthActXiK Q (stdXiK m k hk))) *
        ENNReal.ofReal
          (Real.sinh (hypDist ((1 : LorentzGroup m) • hypOrigin m)
            (originFoot (lorentzActXiK 1 (orthActXiK Q (stdXiK m k hk))))) ^ (α - (k : ℝ))) =
      Φ₀ 0 * ENNReal.ofReal ((0 : ℝ) ^ (α - (k : ℝ))) := fun Q ↦ by
    have h0 : LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q) •
        hypOrigin m = hypOrigin m := by
      apply WithMetric.ofWithMetric_injective
      rw [LorentzGroup.ofOrthogonal_smul, ofWithMetric_hypOrigin, map_zero]
    rw [lorentzActXiK_one, one_smul, radialXiKOf_apply, distOriginXiK_orthActXiK,
      distOriginXiK_eq_zero_iff.mpr (hypOrigin_mem_stdXiK m k hk), Real.sinh_zero,
      originFoot_orthActXiK, originFoot_stdXiK, h0, hypDist_self, Real.sinh_zero]
  rw [lintegral_congr hconst, lintegral_const, measure_univ, mul_one]

/-- Evaluation of `dualWeightedKPlaneTransform` on `radialXiKOf φ₀` at `hypOrigin m`. -/
theorem dualWeightedKPlaneTransform_radialXiKOf_hypOrigin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m k : ℕ} (hk : k ≤ m) (α : ℝ) {φ₀ : ℝ → E} (hφ₀ : StronglyMeasurable φ₀) :
    dualWeightedKPlaneTransform hk α (radialXiKOf φ₀) (hypOrigin m) =
      ((0 : ℝ) ^ (α - (k : ℝ))) • φ₀ 0 := by
  rw [dualWeightedKPlaneTransform_eq_integral_orth hk α
    (stronglyMeasurable_radialXiKOf hφ₀).aestronglyMeasurable (g := 1) (one_smul _ _)]
  have hconst : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      Real.sinh (hypDist ((1 : LorentzGroup m) • hypOrigin m)
        (originFoot (lorentzActXiK 1 (orthActXiK Q (stdXiK m k hk))))) ^ (α - (k : ℝ)) •
        radialXiKOf φ₀ (lorentzActXiK 1 (orthActXiK Q (stdXiK m k hk))) =
      ((0 : ℝ) ^ (α - (k : ℝ))) • φ₀ 0 := fun Q ↦ by
    have h0 : LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q) •
        hypOrigin m = hypOrigin m := by
      apply WithMetric.ofWithMetric_injective
      rw [LorentzGroup.ofOrthogonal_smul, ofWithMetric_hypOrigin, map_zero]
    rw [lorentzActXiK_one, one_smul, radialXiKOf_apply, distOriginXiK_orthActXiK,
      distOriginXiK_eq_zero_iff.mpr (hypOrigin_mem_stdXiK m k hk), Real.sinh_zero,
      originFoot_orthActXiK, originFoot_stdXiK, h0, hypDist_self, Real.sinh_zero]
  rw [integral_congr_ae (Filter.Eventually.of_forall hconst), integral_const,
    probReal_univ, one_smul]

private lemma norm_splitEquiv_snd_le_one {m k : ℕ} (hk : k ≤ m)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ‖(splitEquiv m k hk (ω : EuclideanSpace ℝ (Fin (m + 1)))).snd‖ ≤ 1 := by
  have hsq : ‖(splitEquiv m k hk (ω : EuclideanSpace ℝ (Fin (m + 1)))).fst‖ ^ 2 +
      ‖(splitEquiv m k hk (ω : EuclideanSpace ℝ (Fin (m + 1)))).snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, (splitEquiv m k hk).norm_map,
      norm_eq_of_mem_sphere, one_pow]
  nlinarith [norm_nonneg (splitEquiv m k hk (ω : EuclideanSpace ℝ (Fin (m + 1)))).fst,
    norm_nonneg (splitEquiv m k hk (ω : EuclideanSpace ℝ (Fin (m + 1)))).snd]

private lemma norm_splitEquiv_snd_bisphericalMap {m k : ℕ} (hk : k ≤ m)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    ‖(splitEquiv m k hk (bisphericalMap m k hk ζ η θ :
        EuclideanSpace ℝ (Fin (m + 1)))).snd‖ = Real.sin θ := by
  have hs_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  rw [coe_bisphericalMap, (splitEquiv m k hk).apply_symm_apply]
  change ‖Real.sin θ • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ = Real.sin θ
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hs_pos]

private lemma image_const_mul_sin_Ioo {S : ℝ} (hS : 0 < S) :
    (fun θ ↦ S * Real.sin θ) '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo (0 : ℝ) S := by
  ext s
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
    have hs_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ1 (by linarith [Real.pi_pos])
    have hs_lt : Real.sin θ < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos, hθ1], hθ2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ2
    exact ⟨mul_pos hS hs_pos, by nlinarith⟩
  · rintro ⟨hs0, hsS⟩
    have hdiv0 : 0 < s / S := div_pos hs0 hS
    have hdiv1 : s / S < 1 := (div_lt_one hS).mpr hsS
    refine ⟨Real.arcsin (s / S),
      ⟨Real.arcsin_pos.mpr hdiv0, Real.arcsin_lt_pi_div_two.mpr hdiv1⟩, ?_⟩
    rw [Real.sin_arcsin (by linarith) hdiv1.le, mul_div_cancel₀ _ hS.ne']

/-- Radial formula for `R_α^*` in `ℝ≥0∞`: for `1 ≤ k ≤ m`, `x ≠ hypOrigin m`, and measurable
`Φ₀ : ℝ → ℝ≥0∞`, `R_α^*(Φ₀ ∘ sinh d(0, ·))(x)` reduces to a one-dimensional integral over
`s ∈ (0, sinh d(0, x))`. -/
theorem eDualWeightedKPlaneTransform_radialXiKOf {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α : ℝ) {Φ₀ : ℝ → ℝ≥0∞} (hΦ₀ : Measurable Φ₀) {x : HypSpace m} (hx : x ≠ hypOrigin m) :
    eDualWeightedKPlaneTransform hk α (radialXiKOf Φ₀) x =
      ENNReal.ofReal ((sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) /
          Real.sinh (hypDist (hypOrigin m) x) ^ ((m : ℝ) - 1)) *
        ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sinh (hypDist (hypOrigin m) x)),
          Φ₀ s * ENNReal.ofReal
            ((1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * s ^ (m - k) *
              (Real.sinh (hypDist (hypOrigin m) x) ^ 2 - s ^ 2) ^ (α / 2 - 1)) := by
  set r := hypDist (hypOrigin m) x
  have hr_pos : 0 < r :=
    lt_of_le_of_ne (hypDist_nonneg _ _) fun h ↦ hx (hypDist_eq_zero.mp h.symm).symm
  set S := Real.sinh r
  have hS_pos : 0 < S := Real.sinh_pos_iff.mpr hr_pos
  have hnorm_x : ‖x.ofWithMetric‖ = S := by
    dsimp only [S, r]
    rw [hypDist_hypOrigin, Real.sinh_arsinh]
  let u₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨S⁻¹ • (-x.ofWithMetric), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_neg, hnorm_x, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hS_pos), inv_mul_cancel₀ hS_pos.ne']⟩
  have hu₀_eq : -x.ofWithMetric = S • (u₀ : EuclideanSpace ℝ (Fin (m + 1))) := by
    change -x.ofWithMetric = S • (S⁻¹ • (-x.ofWithMetric))
    rw [smul_inv_smul₀ hS_pos.ne']
  let g := LorentzGroup.boostTo x.ofWithMetric
  have hg : g • hypOrigin m = x := by
    rw [LorentzGroup.boostTo_smul_hypOrigin, WithMetric.toWithMetric_ofWithMetric]
  let sOf : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ :=
    fun ω ↦ S * ‖(splitEquiv m k hk (ω : EuclideanSpace ℝ (Fin (m + 1)))).snd‖
  have hsOf_cont : Continuous sOf :=
    continuous_const.mul ((((WithLp.prod_continuous_ofLp 2 _ _).snd.comp
      ((splitEquiv m k hk).continuous.comp continuous_subtype_val)).norm))
  let H : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ≥0∞ :=
    fun ω ↦ Φ₀ (sOf ω) *
      ENNReal.ofReal (Real.sqrt ((S ^ 2 - sOf ω ^ 2) / (1 + sOf ω ^ 2)) ^ (α - (k : ℝ)))
  have hH_meas : Measurable H := by
    have hc_arg : Continuous (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        (S ^ 2 - sOf ω ^ 2) / (1 + sOf ω ^ 2)) :=
      (continuous_const.sub (hsOf_cont.pow 2)).div (continuous_const.add (hsOf_cont.pow 2))
        fun ω ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (sOf ω)))
    exact (hΦ₀.comp hsOf_cont.measurable).mul
      ((hc_arg.sqrt.measurable.pow_const _).ennreal_ofReal)
  rw [eDualWeightedKPlaneTransform_eq_lintegral_orth hk α (measurable_radialXiKOf hΦ₀) hg]
  have hQ_congr : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      radialXiKOf Φ₀ (lorentzActXiK g (orthActXiK Q (stdXiK m k hk))) *
        ENNReal.ofReal
          (Real.sinh (hypDist (g • hypOrigin m)
            (originFoot (lorentzActXiK g (orthActXiK Q (stdXiK m k hk))))) ^ (α - (k : ℝ))) =
      H (orthSphereAct Q⁻¹ u₀) := fun Q ↦ by
    let gQ := g * LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q)
    have hact : lorentzActXiK g (orthActXiK Q (stdXiK m k hk)) =
        lorentzActXiK gQ (stdXiK m k hk) := by
      rw [orthActXiK_def, lorentzActXiK_mul]
    have hgQ_inv : (gQ⁻¹ • hypOrigin m).ofWithMetric =
        S • (orthSphereAct Q⁻¹ u₀ : EuclideanSpace ℝ (Fin (m + 1))) := by
      dsimp only [gQ, g]
      rw [mul_inv_rev, ofOrthogonal_inv, LorentzGroup.boostTo_inv, mul_smul,
        LorentzGroup.boostTo_smul_hypOrigin, LorentzGroup.ofOrthogonal_smul,
        WithMetric.ofWithMetric_toWithMetric, hu₀_eq, map_smul]
      have hsymm : (MeasureTheory.orthToLinearIsometryEquiv Q).symm ↑u₀ =
          ↑(orthSphereAct Q⁻¹ u₀) := by
        rw [coe_orthSphereAct, map_inv]
        rfl
      rw [hsymm]
    have hsinh_ξ : Real.sinh (distOriginXiK (lorentzActXiK g (orthActXiK Q (stdXiK m k hk)))) =
        sOf (orthSphereAct Q⁻¹ u₀) := by
      rw [hact, sinh_distOriginXiK_lorentzActXiK_stdXiK hk gQ, hgQ_inv, map_smul]
      change ‖S • (splitEquiv m k hk _).snd‖ = sOf (orthSphereAct Q⁻¹ u₀)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hS_pos]
    have hx_mem : x ∈ xiKSet (lorentzActXiK g (orthActXiK Q (stdXiK m k hk))) :=
      mem_xiKSet_lorentzActXiK_boostTo_orthActXiK_stdXiK hk x Q
    have hpyth := cosh_hypDist_origin_eq_cosh_distOriginXiK_mul
      (lorentzActXiK g (orthActXiK Q (stdXiK m k hk))) hx_mem
    have hsinh_foot : Real.sinh (hypDist x
        (originFoot (lorentzActXiK g (orthActXiK Q (stdXiK m k hk))))) =
        Real.sqrt ((S ^ 2 - sOf (orthSphereAct Q⁻¹ u₀) ^ 2) /
          (1 + sOf (orthSphereAct Q⁻¹ u₀) ^ 2)) := by
      set d_foot := hypDist x (originFoot (lorentzActXiK g (orthActXiK Q (stdXiK m k hk))))
      set d_ξ := distOriginXiK (lorentzActXiK g (orthActXiK Q (stdXiK m k hk)))
      have hsh_nn : 0 ≤ Real.sinh d_foot := Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)
      have hnum_nn : 0 ≤ S ^ 2 - sOf (orthSphereAct Q⁻¹ u₀) ^ 2 := by
        have hle := norm_splitEquiv_snd_le_one hk (orthSphereAct Q⁻¹ u₀)
        have hs_le : sOf (orthSphereAct Q⁻¹ u₀) ≤ S := by
          dsimp only [sOf]; nlinarith
        have hs_nn : 0 ≤ sOf (orthSphereAct Q⁻¹ u₀) := by
          dsimp only [sOf]; positivity
        nlinarith
      have hdiv_nn : 0 ≤ (S ^ 2 - sOf (orthSphereAct Q⁻¹ u₀) ^ 2) /
          (1 + sOf (orthSphereAct Q⁻¹ u₀) ^ 2) := div_nonneg hnum_nn (by positivity)
      rw [← sq_eq_sq₀ hsh_nn (Real.sqrt_nonneg _), Real.sq_sqrt hdiv_nn]
      have hcs_r := Real.cosh_sq_sub_sinh_sq r
      have hcs_ξ := Real.cosh_sq_sub_sinh_sq d_ξ
      have hcs_f := Real.cosh_sq_sub_sinh_sq d_foot
      have hpyth' : Real.cosh r = Real.cosh d_ξ * Real.cosh d_foot := by
        simpa only [r, d_ξ, d_foot, hypDist_comm (originFoot _) x] using hpyth
      have hc_ξ_pos : 0 < Real.cosh d_ξ ^ 2 := by positivity
      have h1s_pos : 0 < 1 + sOf (orthSphereAct Q⁻¹ u₀) ^ 2 := by positivity
      rw [hsinh_ξ] at hcs_ξ
      have h1s_eq : Real.cosh d_ξ ^ 2 = 1 + sOf (orthSphereAct Q⁻¹ u₀) ^ 2 := by linarith
      rw [eq_div_iff h1s_pos.ne', ← h1s_eq]
      have hsq_pyth : Real.cosh r ^ 2 = Real.cosh d_ξ ^ 2 * Real.cosh d_foot ^ 2 := by
        rw [hpyth', mul_pow]
      dsimp only [S]
      nlinarith
    rw [hg, radialXiKOf_apply, hsinh_ξ, hsinh_foot]
  rw [lintegral_congr hQ_congr,
    lintegral_inv_eq_self (fun Q ↦ H (orthSphereAct Q u₀)),
    lintegral_orthSphereAct (Nat.le_add_left 1 m) u₀ hH_meas,
    lintegral_toSphere_bispherical hk1 hk hH_meas]
  have hbi_congr : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
        (∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
          (∫⁻ η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1,
            H (bisphericalMap m k hk ζ η θ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1 - k)))).toSphere)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere) =
      ENNReal.ofReal (sphereArea k * sphereArea (m + 1 - k)) *
        (Φ₀ (S * Real.sin θ) *
          ENNReal.ofReal
            (S ^ (α - (k : ℝ)) * (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
              Real.sin θ ^ (m - k) * Real.cos θ ^ (α - 1))) := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hH_const : ∀ (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
        (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1),
        H (bisphericalMap m k hk ζ η θ) =
        Φ₀ (S * Real.sin θ) *
          ENNReal.ofReal ((S * Real.cos θ / Real.sqrt (1 + (S * Real.sin θ) ^ 2)) ^
            (α - (k : ℝ))) := fun ζ η ↦ by
      dsimp only [H, sOf]
      rw [norm_splitEquiv_snd_bisphericalMap hk ζ η hθ]
      congr 3
      have hnum : S ^ 2 - (S * Real.sin θ) ^ 2 = (S * Real.cos θ) ^ 2 := by
        have hcs := Real.sin_sq_add_cos_sq θ
        nlinarith
      rw [hnum, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have h_eta : ∀ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        (∫⁻ η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1,
          H (bisphericalMap m k hk ζ η θ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1 - k)))).toSphere) =
        ENNReal.ofReal (sphereArea (m + 1 - k)) *
          (Φ₀ (S * Real.sin θ) *
            ENNReal.ofReal ((S * Real.cos θ / Real.sqrt (1 + (S * Real.sin θ) ^ 2)) ^
              (α - (k : ℝ)))) := fun ζ ↦ by
      rw [lintegral_congr (hH_const ζ), lintegral_const, ← ofReal_sphereArea (m + 1 - k),
        mul_comm]
    rw [lintegral_congr h_eta, lintegral_const, ← ofReal_sphereArea k,
      mul_comm (_ * _) (ENNReal.ofReal (sphereArea k))]
    have hpow_alg : (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
        ((S * Real.cos θ / Real.sqrt (1 + (S * Real.sin θ) ^ 2)) ^ (α - (k : ℝ))) =
        S ^ (α - (k : ℝ)) * (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
          Real.sin θ ^ (m - k) * Real.cos θ ^ (α - 1) := by
      have h1s_pos : 0 < 1 + (S * Real.sin θ) ^ 2 := by positivity
      have hdiv_rpow : (S * Real.cos θ / Real.sqrt (1 + (S * Real.sin θ) ^ 2)) ^ (α - (k : ℝ)) =
          S ^ (α - (k : ℝ)) * Real.cos θ ^ (α - (k : ℝ)) *
            (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) := by
        rw [Real.div_rpow (by positivity) (Real.sqrt_pos.mpr h1s_pos).le,
          Real.mul_rpow hS_pos.le hcos_pos.le, Real.sqrt_eq_rpow,
          ← Real.rpow_mul h1s_pos.le, div_eq_mul_inv, ← Real.rpow_neg h1s_pos.le]
        congr 2
        ring
      have hcos_rpow : Real.cos θ ^ (k - 1) * Real.cos θ ^ (α - (k : ℝ)) =
          Real.cos θ ^ (α - 1) := by
        rw [← Real.rpow_natCast (Real.cos θ) (k - 1), ← Real.rpow_add hcos_pos,
          Nat.cast_sub hk1, Nat.cast_one]
        congr 1
        ring
      rw [hdiv_rpow]
      calc
        Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1) *
            (S ^ (α - (k : ℝ)) * Real.cos θ ^ (α - (k : ℝ)) *
              (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)))
          = S ^ (α - (k : ℝ)) * (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
              Real.sin θ ^ (m - k) * (Real.cos θ ^ (k - 1) * Real.cos θ ^ (α - (k : ℝ))) := by
                ring
        _ = S ^ (α - (k : ℝ)) * (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
              Real.sin θ ^ (m - k) * Real.cos θ ^ (α - 1) := by rw [hcos_rpow]
    have harea_mul : ENNReal.ofReal (sphereArea k) * ENNReal.ofReal (sphereArea (m + 1 - k)) =
        ENNReal.ofReal (sphereArea k * sphereArea (m + 1 - k)) :=
      (ENNReal.ofReal_mul (sphereArea_nonneg k)).symm
    calc
      ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
          (ENNReal.ofReal (sphereArea k) *
            (ENNReal.ofReal (sphereArea (m + 1 - k)) *
              (Φ₀ (S * Real.sin θ) *
                ENNReal.ofReal ((S * Real.cos θ / Real.sqrt (1 + (S * Real.sin θ) ^ 2)) ^
                  (α - (k : ℝ))))))
        = (ENNReal.ofReal (sphereArea k) * ENNReal.ofReal (sphereArea (m + 1 - k))) *
            (Φ₀ (S * Real.sin θ) *
              (ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
                ENNReal.ofReal ((S * Real.cos θ / Real.sqrt (1 + (S * Real.sin θ) ^ 2)) ^
                  (α - (k : ℝ))))) := by ring
      _ = ENNReal.ofReal (sphereArea k * sphereArea (m + 1 - k)) *
            (Φ₀ (S * Real.sin θ) *
              ENNReal.ofReal
                (S ^ (α - (k : ℝ)) * (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
                  Real.sin θ ^ (m - k) * Real.cos θ ^ (α - 1))) := by
            rw [harea_mul, ← ENNReal.ofReal_mul (by positivity), hpow_alg]
  have hmeas_θ : Measurable (fun θ : ℝ ↦
      Φ₀ (S * Real.sin θ) *
        ENNReal.ofReal
          (S ^ (α - (k : ℝ)) * (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
            Real.sin θ ^ (m - k) * Real.cos θ ^ (α - 1))) := by
    have hsin_m : Measurable (fun θ : ℝ ↦ S * Real.sin θ) :=
      (continuous_const.mul Real.continuous_sin).measurable
    have h1_m : Measurable (fun θ : ℝ ↦
        S ^ (α - (k : ℝ)) * (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2))) :=
      measurable_const.mul
        ((continuous_const.add
          ((continuous_const.mul Real.continuous_sin).pow 2)).measurable.pow_const _)
    exact (hΦ₀.comp hsin_m).mul
      (((h1_m.mul (Real.continuous_sin.pow (m - k)).measurable).mul
        (Real.continuous_cos.measurable.pow_const _)).ennreal_ofReal)
  rw [setLIntegral_congr_fun measurableSet_Ioo hbi_congr, lintegral_const_mul _ hmeas_θ]
  have hmono_sin : MonotoneOn (fun θ ↦ S * Real.sin θ) (Set.Ioo 0 (Real.pi / 2)) :=
    fun _ h₁ _ h₂ hle ↦ mul_le_mul_of_nonneg_left
      (Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [h₁.1, Real.pi_pos], h₁.2.le⟩
        ⟨by linarith [h₂.1, Real.pi_pos], h₂.2.le⟩ hle) hS_pos.le
  have hsub_s : ∫⁻ s in Set.Ioo (0 : ℝ) S,
      Φ₀ s * ENNReal.ofReal
        ((1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * s ^ (m - k) * (S ^ 2 - s ^ 2) ^ (α / 2 - 1)) =
      ENNReal.ofReal (S ^ ((m : ℝ) - 1)) *
        ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          Φ₀ (S * Real.sin θ) *
            ENNReal.ofReal
              (S ^ (α - (k : ℝ)) * (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
                Real.sin θ ^ (m - k) * Real.cos θ ^ (α - 1)) := by
    conv_lhs =>
      rw [← image_const_mul_sin_Ioo hS_pos,
        lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
          (fun θ _ ↦ ((Real.hasDerivAt_sin θ).const_mul S).hasDerivWithinAt) hmono_sin]
    trans ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (S ^ ((m : ℝ) - 1)) *
          (Φ₀ (S * Real.sin θ) *
            ENNReal.ofReal
              (S ^ (α - (k : ℝ)) * (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
                Real.sin θ ^ (m - k) * Real.cos θ ^ (α - 1)))
    · refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hScos_pos : 0 < S * Real.cos θ := mul_pos hS_pos hcos_pos
      have hdiff : S ^ 2 - (S * Real.sin θ) ^ 2 = (S * Real.cos θ) ^ 2 := by
        have hcs := Real.sin_sq_add_cos_sq θ
        nlinarith
      have hrpow_Scos : ((S * Real.cos θ) ^ 2) ^ (α / 2 - 1) =
          S ^ (α - 2) * Real.cos θ ^ (α - 2) := by
        rw [← Real.rpow_natCast (S * Real.cos θ) 2, ← Real.rpow_mul hScos_pos.le,
          show ((2 : ℕ) : ℝ) * (α / 2 - 1) = α - 2 by norm_num; ring,
          Real.mul_rpow hS_pos.le hcos_pos.le]
      have hpow_Ssin : (S * Real.sin θ) ^ (m - k) =
          S ^ ((m : ℝ) - (k : ℝ)) * Real.sin θ ^ (m - k) := by
        rw [mul_pow, ← Real.rpow_natCast S (m - k), Nat.cast_sub hk]
      have hS_comb : S * S ^ ((m : ℝ) - (k : ℝ)) * S ^ (α - 2) =
          S ^ ((m : ℝ) - 1) * S ^ (α - (k : ℝ)) := by
        calc
          S * S ^ ((m : ℝ) - (k : ℝ)) * S ^ (α - 2)
            = S ^ (1 : ℝ) * S ^ ((m : ℝ) - (k : ℝ)) * S ^ (α - 2) := by rw [Real.rpow_one]
          _ = S ^ (((m : ℝ) - 1) + (α - (k : ℝ))) := by
                rw [← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]
                congr 1
                ring
          _ = S ^ ((m : ℝ) - 1) * S ^ (α - (k : ℝ)) := Real.rpow_add hS_pos _ _
      have hcos_comb : Real.cos θ * Real.cos θ ^ (α - 2) = Real.cos θ ^ (α - 1) := by
        calc
          Real.cos θ * Real.cos θ ^ (α - 2)
            = Real.cos θ ^ (1 : ℝ) * Real.cos θ ^ (α - 2) := by rw [Real.rpow_one]
          _ = Real.cos θ ^ (α - 1) := by
                rw [← Real.rpow_add hcos_pos]
                congr 1
                ring
      have hjac_alg : (S * Real.cos θ) *
          ((1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
            (S * Real.sin θ) ^ (m - k) * (S ^ 2 - (S * Real.sin θ) ^ 2) ^ (α / 2 - 1)) =
          S ^ ((m : ℝ) - 1) *
            (S ^ (α - (k : ℝ)) * (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
              Real.sin θ ^ (m - k) * Real.cos θ ^ (α - 1)) := by
        rw [hdiff, hrpow_Scos, hpow_Ssin]
        calc
          S * Real.cos θ *
              ((1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
                (S ^ ((m : ℝ) - (k : ℝ)) * Real.sin θ ^ (m - k)) *
                (S ^ (α - 2) * Real.cos θ ^ (α - 2)))
            = (S * S ^ ((m : ℝ) - (k : ℝ)) * S ^ (α - 2)) *
                (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
                Real.sin θ ^ (m - k) * (Real.cos θ * Real.cos θ ^ (α - 2)) := by ring
          _ = S ^ ((m : ℝ) - 1) *
                (S ^ (α - (k : ℝ)) * (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
                  Real.sin θ ^ (m - k) * Real.cos θ ^ (α - 1)) := by
                rw [hS_comb, hcos_comb]; ring
      have hnn_integrand :
          0 ≤ (1 + (S * Real.sin θ) ^ 2) ^ (-((α - (k : ℝ)) / 2)) *
            (S * Real.sin θ) ^ (m - k) * (S ^ 2 - (S * Real.sin θ) ^ 2) ^ (α / 2 - 1) := by
        rw [hdiff]
        exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (mul_pos hS_pos hsin_pos).le _))
          (Real.rpow_nonneg (sq_nonneg _) _)
      rw [mul_comm (ENNReal.ofReal (S * Real.cos θ)), mul_assoc,
        ← ENNReal.ofReal_mul hnn_integrand,
        mul_comm (_ * _ * _) (S * Real.cos θ), hjac_alg,
        ENNReal.ofReal_mul (Real.rpow_nonneg hS_pos.le _), ← mul_assoc, mul_comm (Φ₀ _),
        mul_assoc]
    · exact lintegral_const_mul _ hmeas_θ
  have hSm_pos : 0 < S ^ ((m : ℝ) - 1) := Real.rpow_pos_of_pos hS_pos _
  have harea_m_pos : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.le_add_left 1 m)
  rw [hsub_s]
  have hconst_eq : (ENNReal.ofReal (sphereArea (m + 1)))⁻¹ *
      ENNReal.ofReal (sphereArea k * sphereArea (m + 1 - k)) =
      ENNReal.ofReal ((sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) /
        S ^ ((m : ℝ) - 1)) * ENNReal.ofReal (S ^ ((m : ℝ) - 1)) := by
    rw [← ENNReal.ofReal_inv_of_pos harea_m_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr harea_m_pos.le),
      ← ENNReal.ofReal_mul (div_nonneg (div_nonneg
        (mul_nonneg (sphereArea_nonneg _) (sphereArea_nonneg _)) harea_m_pos.le) hSm_pos.le)]
    congr 1
    field_simp [harea_m_pos.ne', hSm_pos.ne']
  rw [← mul_assoc, hconst_eq, mul_assoc]

/-- Integrability equivalence for `dualWeightedKPlaneTransform` on `radialXiKOf φ₀` at
`x ≠ hypOrigin m`. -/
theorem integrable_dualWeightedKPlaneTransform_radialXiKOf_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ)
    {φ₀ : ℝ → E} (hφ₀ : StronglyMeasurable φ₀) {x : HypSpace m} (hx : x ≠ hypOrigin m) :
    Integrable
        (fun ξ ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • radialXiKOf φ₀ ξ)
        (xiKThroughMeasure m k hk x) ↔
      IntegrableOn
        (fun s ↦ ((1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * s ^ (m - k) *
            (Real.sinh (hypDist (hypOrigin m) x) ^ 2 - s ^ 2) ^ (α / 2 - 1)) • φ₀ s)
        (Set.Ioo 0 (Real.sinh (hypDist (hypOrigin m) x))) := by
  have hr_pos : 0 < hypDist (hypOrigin m) x :=
    lt_of_le_of_ne (hypDist_nonneg _ _) fun h ↦ hx (hypDist_eq_zero.mp h.symm).symm
  have hS_pos : 0 < Real.sinh (hypDist (hypOrigin m) x) := Real.sinh_pos_iff.mpr hr_pos
  have hc_pos : 0 < (sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) /
      Real.sinh (hypDist (hypOrigin m) x) ^ ((m : ℝ) - 1) :=
    div_pos (div_pos (mul_pos (sphereArea_pos hk1) (sphereArea_pos (by omega)))
      (sphereArea_pos (Nat.le_add_left 1 m))) (Real.rpow_pos_of_pos hS_pos _)
  have hw₁ : Measurable (fun ξ : XiK m k ↦
      Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))) :=
    ((Real.continuous_sinh.comp ((continuous_hypDist_right x).comp
      (continuous_originFoot m k))).measurable).pow_const _
  have hw₂ : Measurable (fun s : ℝ ↦
      (1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * s ^ (m - k) *
        (Real.sinh (hypDist (hypOrigin m) x) ^ 2 - s ^ 2) ^ (α / 2 - 1)) :=
    ((((continuous_const.add (continuous_id.pow 2)).measurable).pow_const _).mul
      (continuous_id.pow (m - k)).measurable).mul
      (((continuous_const.sub (continuous_id.pow 2)).measurable).pow_const _)
  rw [IntegrableOn]
  exact integrable_iff_of_lintegral_eq
    (p := fun ξ : XiK m k ↦ Real.sinh (distOriginXiK ξ))
    (q := fun s : ℝ ↦ s)
    (Real.continuous_sinh.measurable.comp (measurable_distOriginXiK m k))
    measurable_id hw₁ hw₂
    (Filter.Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      have h1 : 0 ≤ (1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) := by positivity
      have h2 : 0 ≤ s ^ (m - k) := pow_nonneg hs.1.le _
      have h3 : 0 ≤ (Real.sinh (hypDist (hypOrigin m) x) ^ 2 - s ^ 2) ^ (α / 2 - 1) :=
        Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
      exact mul_nonneg (mul_nonneg h1 h2) h3)
    hc_pos
    (fun F₀ hF₀ ↦ by
      simpa only [eDualWeightedKPlaneTransform_def, radialXiKOf_apply] using
        eDualWeightedKPlaneTransform_radialXiKOf hk1 hk α hF₀ hx)
    hφ₀

/-- Bochner radial formula for `R_α^*`: for any strongly measurable profile `φ₀ : ℝ → E` into a
real normed space `E`, `1 ≤ k ≤ m`, and `x ≠ hypOrigin m`, `R_α^*(φ₀ ∘ sinh d(0, ·))(x)` equals
the one-dimensional Bochner integral over `s ∈ (0, sinh d(0, x))`. -/
theorem dualWeightedKPlaneTransform_radialXiKOf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ)
    {φ₀ : ℝ → E} (hφ₀ : StronglyMeasurable φ₀) {x : HypSpace m} (hx : x ≠ hypOrigin m) :
    dualWeightedKPlaneTransform hk α (radialXiKOf φ₀) x =
      ((sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) /
          Real.sinh (hypDist (hypOrigin m) x) ^ ((m : ℝ) - 1)) •
        ∫ s in Set.Ioo (0 : ℝ) (Real.sinh (hypDist (hypOrigin m) x)),
          ((1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * s ^ (m - k) *
            (Real.sinh (hypDist (hypOrigin m) x) ^ 2 - s ^ 2) ^ (α / 2 - 1)) • φ₀ s := by
  have hr_pos : 0 < hypDist (hypOrigin m) x :=
    lt_of_le_of_ne (hypDist_nonneg _ _) fun h ↦ hx (hypDist_eq_zero.mp h.symm).symm
  have hS_pos : 0 < Real.sinh (hypDist (hypOrigin m) x) := Real.sinh_pos_iff.mpr hr_pos
  have hc_pos : 0 < (sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) /
      Real.sinh (hypDist (hypOrigin m) x) ^ ((m : ℝ) - 1) :=
    div_pos (div_pos (mul_pos (sphereArea_pos hk1) (sphereArea_pos (by omega)))
      (sphereArea_pos (Nat.le_add_left 1 m))) (Real.rpow_pos_of_pos hS_pos _)
  have hw₁ : Measurable (fun ξ : XiK m k ↦
      Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))) :=
    ((Real.continuous_sinh.comp ((continuous_hypDist_right x).comp
      (continuous_originFoot m k))).measurable).pow_const _
  have hw₂ : Measurable (fun s : ℝ ↦
      (1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * s ^ (m - k) *
        (Real.sinh (hypDist (hypOrigin m) x) ^ 2 - s ^ 2) ^ (α / 2 - 1)) :=
    ((((continuous_const.add (continuous_id.pow 2)).measurable).pow_const _).mul
      (continuous_id.pow (m - k)).measurable).mul
      (((continuous_const.sub (continuous_id.pow 2)).measurable).pow_const _)
  rw [dualWeightedKPlaneTransform_def]
  exact integral_eq_smul_of_lintegral_eq
    (p := fun ξ : XiK m k ↦ Real.sinh (distOriginXiK ξ))
    (q := fun s : ℝ ↦ s)
    (Real.continuous_sinh.measurable.comp (measurable_distOriginXiK m k))
    measurable_id hw₁ hw₂
    (Filter.Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      have h1 : 0 ≤ (1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) := by positivity
      have h2 : 0 ≤ s ^ (m - k) := pow_nonneg hs.1.le _
      have h3 : 0 ≤ (Real.sinh (hypDist (hypOrigin m) x) ^ 2 - s ^ 2) ^ (α / 2 - 1) :=
        Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
      exact mul_nonneg (mul_nonneg h1 h2) h3)
    hc_pos
    (fun F₀ hF₀ ↦ by
      simpa only [eDualWeightedKPlaneTransform_def, radialXiKOf_apply] using
        eDualWeightedKPlaneTransform_radialXiKOf hk1 hk α hF₀ hx)
    hφ₀

end Papers.arxiv_2610_39502

end
