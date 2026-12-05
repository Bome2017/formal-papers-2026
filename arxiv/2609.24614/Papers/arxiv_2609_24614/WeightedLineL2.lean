module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_24614.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Hilbert Space $X = L^2(\mathbb{R}, (1 + x^2)^{-4}\,\mathrm{d}x)$ and Disk Averages

This module formalizes the functional-analytic framework for Section 3.2
(`\label{lem:halfplane-unique}`) of Guangfu Cao, Li He, and Shuqing Zhang, *Compactness of
Toeplitz Operators on the Bergman Space* (`arXiv:2609.24614`):

1. **Weighted Hilbert space $X = L^2(\mathbb{R}, w(x)\,\mathrm{d}x)$**: finite Borel measure
   `halfPlaneWeightMeasure` with density $w(x) = (1 + x^2)^{-4}$, Hilbert space
   `WeightedLineL2 := Lp ℂ 2 halfPlaneWeightMeasure`, and dominated convergence under polynomial
   growth bounds $M(1 + x^2)$.
2. **Horizontal translation and Schwartz convolution on $X$**: quantitative operator bound
   $\|\tau_h v\|_X \le 4(1 + h^2)^2 \|v\|_X$ (`norm_weightedTranslate_le`) and bounded
   convolution `schwartzWeightedConvCLM` for $K \in \mathcal{S}(\mathbb{R}, \mathbb{C})$.
3. **Weighted disk averages and directional derivatives in $X$**: `weightedDiskAvgFun`,
   `weightedDiskAvgWeighted`, directional differentiability in $(t, r)$
   (`hasDerivAt_weightedDiskAvgWeighted_dir`), and commutation with Schwartz convolution
   (`schwartzWeightedConvCLM_weightedDiskAvg`).

## Source correspondence

* `arXiv:2609.24614`:
  - Section 3.2 (`\label{lem:halfplane-unique}`): `halfPlaneWeightMeasure`, `WeightedLineL2`,
    `one_add_sq_le_two_mul`, `norm_weightedTranslate_le`, `schwartzWeightedConvCLM`,
    `hasDerivAt_weightedDiskAvgWeighted_dir`, `schwartzWeightedConvCLM_weightedDiskAvg`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate SchwartzMap Interval

namespace Papers.arxiv_2609_24614

/-! ### 1. Weighted Hilbert Space $X = L^2(\mathbb{R}, (1 + x^2)^{-4}\,\mathrm{d}x)$ -/

section WeightedSpace

/-- Polynomial weight $w(x) = (1 + x^2)^{-4}$ on $\mathbb{R}$. -/
@[expose] def halfPlaneWeight (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹ ^ 4

theorem halfPlaneWeight_def (x : ℝ) : halfPlaneWeight x = (1 + x ^ 2)⁻¹ ^ 4 := rfl

@[simp, grind =]
theorem halfPlaneWeight_apply (x : ℝ) : halfPlaneWeight x = (1 + x ^ 2)⁻¹ ^ 4 := rfl

/-- Positivity of `halfPlaneWeight x` for every `x : ℝ`. -/
theorem halfPlaneWeight_pos (x : ℝ) : 0 < halfPlaneWeight x := by
  rw [halfPlaneWeight_apply]; positivity

/-- Upper bound `halfPlaneWeight x ≤ (1 + x ^ 2)⁻¹` for every `x : ℝ`. -/
theorem halfPlaneWeight_le_inv_one_add_sq (x : ℝ) : halfPlaneWeight x ≤ (1 + x ^ 2)⁻¹ := by
  rw [halfPlaneWeight_apply]
  have h1 : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hinv0 : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
  calc (1 + x ^ 2)⁻¹ ^ 4 = (1 + x ^ 2)⁻¹ ^ 3 * (1 + x ^ 2)⁻¹ := by ring
    _ ≤ 1 * (1 + x ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hinv0 (inv_le_one_of_one_le₀ h1)) hinv0
    _ = (1 + x ^ 2)⁻¹ := one_mul _

/-- Upper bound `halfPlaneWeight x ≤ 1` for every `x : ℝ`. -/
theorem halfPlaneWeight_le_one (x : ℝ) : halfPlaneWeight x ≤ 1 :=
  (halfPlaneWeight_le_inv_one_add_sq x).trans (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x]))

/-- `halfPlaneWeight` is measurable. -/
@[fun_prop]
theorem measurable_halfPlaneWeight : Measurable halfPlaneWeight := by
  change Measurable fun x : ℝ ↦ (1 + x ^ 2)⁻¹ ^ 4; fun_prop

/-- `halfPlaneWeight` is Lebesgue integrable on `ℝ`. -/
theorem integrable_halfPlaneWeight : Integrable halfPlaneWeight volume :=
  integrable_inv_one_add_sq.mono' measurable_halfPlaneWeight.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (halfPlaneWeight_pos x).le]
      exact halfPlaneWeight_le_inv_one_add_sq x)

/-- Finite Borel measure $w(x)\,\mathrm{d}x = (1 + x^2)^{-4}\,\mathrm{d}x$ on $\mathbb{R}$. -/
@[expose] def halfPlaneWeightMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal ((1 + x ^ 2)⁻¹ ^ 4)

theorem halfPlaneWeightMeasure_def :
    halfPlaneWeightMeasure = volume.withDensity fun x ↦ ENNReal.ofReal ((1 + x ^ 2)⁻¹ ^ 4) := rfl

/-- `halfPlaneWeightMeasure` is a finite measure on `ℝ`. -/
instance instIsFiniteMeasureHalfPlaneWeightMeasure : IsFiniteMeasure halfPlaneWeightMeasure := by
  refine ⟨?_⟩
  rw [halfPlaneWeightMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ x, ENNReal.ofReal (halfPlaneWeight x) ∂volume) < ∞
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_halfPlaneWeight
    (Eventually.of_forall fun x ↦ (halfPlaneWeight_pos x).le)]
  exact ENNReal.ofReal_lt_top

/-- Weighted Hilbert space $X = L^2(\mathbb{R}, (1 + x^2)^{-4}\,\mathrm{d}x)$. -/
abbrev WeightedLineL2 := Lp ℂ 2 halfPlaneWeightMeasure

theorem WeightedLineL2_def : WeightedLineL2 = Lp ℂ 2 halfPlaneWeightMeasure := rfl

/-- Lebesgue measure on `ℝ` is absolutely continuous with respect to `halfPlaneWeightMeasure`. -/
theorem volume_absolutelyContinuous_halfPlaneWeightMeasure :
    volume ≪ halfPlaneWeightMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hws ↦ ?_
  rw [halfPlaneWeightMeasure_def, withDensity_apply _ hs] at hws
  change (∫⁻ x in s, ENNReal.ofReal (halfPlaneWeight x)) = 0 at hws
  rw [lintegral_eq_zero_iff (by fun_prop)] at hws
  have hemp : ∀ᵐ x ∂volume.restrict s, False := by
    filter_upwards [hws] with x h1
    exact absurd h1 (ENNReal.ofReal_pos.mpr (halfPlaneWeight_pos x)).ne'
  rw [← Measure.restrict_eq_zero]
  exact ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp hemp)

private lemma eLpNorm_halfPlaneWeightMeasure_sq {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 halfPlaneWeightMeasure ^ 2 =
      ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2 * halfPlaneWeight x) ∂volume := by
  have hw_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2)⁻¹ ^ 4) :=
    ENNReal.measurable_ofReal.comp measurable_halfPlaneWeight
  rw [halfPlaneWeightMeasure_def, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
      (hg.mono_ac (withDensity_absolutelyContinuous _ _)), eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
    inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
    lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable (hg.eNorm.pow_const 2)]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.mul_apply, mul_comm, halfPlaneWeight_apply, ENNReal.ofReal_mul (sq_nonneg _),
    ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast, Nat.cast_ofNat]

private lemma memLp_weighted_iff_integrable {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    MemLp g 2 halfPlaneWeightMeasure ↔
      Integrable (fun x ↦ ‖g x‖ ^ 2 * halfPlaneWeight x) volume := by
  have heq : (∫⁻ x, ‖‖g x‖ ^ 2 * halfPlaneWeight x‖ₑ ∂volume) =
      eLpNorm g 2 halfPlaneWeightMeasure ^ 2 := by
    rw [eLpNorm_halfPlaneWeightMeasure_sq hg]
    exact lintegral_congr fun x ↦
      Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos x).le)
  refine ⟨fun h ↦ ⟨(hg.norm.pow 2).mul measurable_halfPlaneWeight.aestronglyMeasurable, by
    rw [HasFiniteIntegral, heq]; exact ENNReal.pow_lt_top h.eLpNorm_lt_top⟩, fun h ↦ ?_⟩
  have hfin : eLpNorm g 2 halfPlaneWeightMeasure ^ 2 < ∞ := by rw [← heq]; exact h.hasFiniteIntegral
  by_contra htop; simp only [MemLp, not_lt, top_le_iff] at htop; simp [htop] at hfin

private lemma norm_toLp_weighted_sq {g : ℝ → ℂ} (hg : MemLp g 2 halfPlaneWeightMeasure) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 * halfPlaneWeight x := by
  have hg_vol := hg.aestronglyMeasurable.mono_ac volume_absolutelyContinuous_halfPlaneWeightMeasure
  rw [Lp.norm_toLp g hg, ← ENNReal.toReal_pow, eLpNorm_halfPlaneWeightMeasure_sq hg_vol,
    ← ofReal_integral_eq_lintegral_ofReal ((memLp_weighted_iff_integrable hg_vol).mp hg)
      (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos x).le),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦
      mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos x).le)]

private lemma norm_sq_mul_halfPlaneWeight_le {z : ℂ} {M x : ℝ}
    (hbound : ‖z‖ ≤ M * (1 + x ^ 2)) :
    ‖z‖ ^ 2 * halfPlaneWeight x ≤ M ^ 2 * (1 + x ^ 2)⁻¹ := by
  have h1 : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hpos : 0 < 1 + x ^ 2 := by linarith
  have hsq : ‖z‖ ^ 2 ≤ M ^ 2 * (1 + x ^ 2) ^ 2 := by nlinarith [norm_nonneg z, hbound]
  rw [halfPlaneWeight_apply]
  calc ‖z‖ ^ 2 * (1 + x ^ 2)⁻¹ ^ 4
      ≤ (M ^ 2 * (1 + x ^ 2) ^ 2) * (1 + x ^ 2)⁻¹ ^ 4 :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = M ^ 2 * ((1 + x ^ 2)⁻¹ * (1 + x ^ 2)⁻¹) := by field_simp [hpos.ne']
    _ ≤ M ^ 2 * (1 * (1 + x ^ 2)⁻¹) := by gcongr; exact inv_le_one_of_one_le₀ h1
    _ = M ^ 2 * (1 + x ^ 2)⁻¹ := by ring

/-- Functions bounded by $M(1 + x^2)$ belong to `MemLp g 2 halfPlaneWeightMeasure`. -/
theorem memLp_weighted_of_poly_bound {g : ℝ → ℂ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hbound : ∀ x : ℝ, ‖g x‖ ≤ M * (1 + x ^ 2)) :
    MemLp g 2 halfPlaneWeightMeasure := by
  rw [memLp_weighted_iff_integrable hg]
  refine (integrable_inv_one_add_sq.const_mul (M ^ 2)).mono'
    ((hg.norm.pow 2).mul measurable_halfPlaneWeight.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos x).le)]
  exact norm_sq_mul_halfPlaneWeight_le (hbound x)

/-- Canonical embedding of functions `ℝ → ℂ` into `WeightedLineL2`, taking `0` outside `MemLp`. -/
@[expose] def toWeightedLineL2 (g : ℝ → ℂ) : WeightedLineL2 := by
  classical exact if hg : MemLp g 2 halfPlaneWeightMeasure then hg.toLp g else 0

/-- `toWeightedLineL2 g` agrees with `hg.toLp g` whenever `hg : MemLp g 2 halfPlaneWeightMeasure`.
-/
theorem toWeightedLineL2_eq_toLp {g : ℝ → ℂ} (hg : MemLp g 2 halfPlaneWeightMeasure) :
    toWeightedLineL2 g = hg.toLp g := by
  unfold toWeightedLineL2; split_ifs
  · rfl
  · contradiction

/-- Almost-everywhere evaluation of `toWeightedLineL2 g` for
`hg : MemLp g 2 halfPlaneWeightMeasure`. -/
theorem toWeightedLineL2_coeFn_ae {g : ℝ → ℂ} (hg : MemLp g 2 halfPlaneWeightMeasure) :
    (toWeightedLineL2 g : ℝ → ℂ) =ᵐ[halfPlaneWeightMeasure] g := by
  rw [toWeightedLineL2_eq_toLp hg]; exact hg.coeFn_toLp

private lemma norm_toWeightedLineL2_le_of_poly_bound {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x : ℝ, ‖g x‖ ≤ M * (1 + x ^ 2)) :
    ‖toWeightedLineL2 g‖ ≤ M * √(∫ x : ℝ, (1 + x ^ 2)⁻¹) := by
  have hmem := memLp_weighted_of_poly_bound hg hbound
  rw [toWeightedLineL2_eq_toLp hmem,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (Real.sqrt_nonneg _)),
    norm_toLp_weighted_sq hmem, mul_pow,
    Real.sq_sqrt (integral_nonneg fun x ↦ inv_nonneg.mpr (by positivity)), ← integral_const_mul]
  exact integral_mono ((memLp_weighted_iff_integrable hg).mp hmem)
    (integrable_inv_one_add_sq.const_mul (M ^ 2)) fun x ↦ norm_sq_mul_halfPlaneWeight_le (hbound x)

/-- Dominated convergence in `WeightedLineL2` under uniform polynomial growth bounds
$M(1 + x^2)$. -/
theorem tendsto_toWeightedLineL2_of_dominated {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) volume) (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hbound : ∀ n (x : ℝ), ‖F n x‖ ≤ M * (1 + x ^ 2))
    (htendsto : ∀ x : ℝ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ toWeightedLineL2 (F n)) atTop (𝓝 (toWeightedLineL2 f)) := by
  have hf_bound : ∀ x : ℝ, ‖f x‖ ≤ M * (1 + x ^ 2) := fun x ↦
    le_of_tendsto' ((htendsto x).norm) fun n ↦ hbound n x
  have hF_mem : ∀ n, MemLp (F n) 2 halfPlaneWeightMeasure := fun n ↦
    memLp_weighted_of_poly_bound (hF_meas n) (hbound n)
  have hf_mem := memLp_weighted_of_poly_bound hf_meas hf_bound
  have hnorm_sq : ∀ n, ‖toWeightedLineL2 (F n) - toWeightedLineL2 f‖ ^ 2 =
      ∫ x, ‖F n x - f x‖ ^ 2 * halfPlaneWeight x := fun n ↦ by
    rw [toWeightedLineL2_eq_toLp (hF_mem n), toWeightedLineL2_eq_toLp hf_mem,
      ← MemLp.toLp_sub (hF_mem n) hf_mem]
    exact norm_toLp_weighted_sq ((hF_mem n).sub hf_mem)
  have hlim_sq :
      Tendsto (fun n ↦ ‖toWeightedLineL2 (F n) - toWeightedLineL2 f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]; rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * M) ^ 2 * (1 + x ^ 2)⁻¹)
      (fun n ↦ (((hF_meas n).sub hf_meas).norm.pow 2).mul
        measurable_halfPlaneWeight.aestronglyMeasurable)
      (integrable_inv_one_add_sq.const_mul ((2 * M) ^ 2))
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos x).le)]
      refine norm_sq_mul_halfPlaneWeight_le ?_
      calc ‖F n x - f x‖ ≤ ‖F n x‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ M * (1 + x ^ 2) + M * (1 + x ^ 2) := add_le_add (hbound n x) (hf_bound x)
        _ = 2 * M * (1 + x ^ 2) := by ring
    · simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (htendsto x)).pow 2).mul_const
        (halfPlaneWeight x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq).congr fun n ↦
    Real.sqrt_sq (norm_nonneg _)

end WeightedSpace

/-! ### 2. Horizontal Translation and Bounded Schwartz Convolution on $X$ -/

section Operators

/-- Elementary quadratic shift inequality $1 + u^2 \le 2(1 + (u + h)^2)(1 + h^2)$. -/
theorem one_add_sq_le_two_mul (u h : ℝ) :
    1 + u ^ 2 ≤ 2 * (1 + (u + h) ^ 2) * (1 + h ^ 2) := by
  nlinarith [sq_nonneg (u + 2 * h), sq_nonneg (u + h), sq_nonneg h]

/-- Weight shift inequality $w(u + h) \le 16(1 + h^2)^4 w(u)$. -/
theorem halfPlaneWeight_add_le (u h : ℝ) :
    halfPlaneWeight (u + h) ≤ 16 * (1 + h ^ 2) ^ 4 * halfPlaneWeight u := by
  rw [halfPlaneWeight_apply, halfPlaneWeight_apply]
  have hu : 0 < 1 + u ^ 2 := by positivity
  have huh : 0 < 1 + (u + h) ^ 2 := by positivity
  have hinv : (1 + (u + h) ^ 2)⁻¹ ≤ 2 * (1 + h ^ 2) * (1 + u ^ 2)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ huh]
    calc (1 : ℝ) = (1 + u ^ 2) * (1 + u ^ 2)⁻¹ := (mul_inv_cancel₀ hu.ne').symm
      _ ≤ (2 * (1 + (u + h) ^ 2) * (1 + h ^ 2)) * (1 + u ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (one_add_sq_le_two_mul u h) (by positivity)
      _ = 2 * (1 + h ^ 2) * (1 + u ^ 2)⁻¹ * (1 + (u + h) ^ 2) := by ring
  calc (1 + (u + h) ^ 2)⁻¹ ^ 4 ≤ (2 * (1 + h ^ 2) * (1 + u ^ 2)⁻¹) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hinv 4
    _ = 16 * (1 + h ^ 2) ^ 4 * (1 + u ^ 2)⁻¹ ^ 4 := by ring

private lemma measurePreserving_sub_left_vol (x : ℝ) :
    MeasurePreserving (fun h : ℝ ↦ x - h) volume volume := by
  convert (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume) using 2
  dsimp only [Function.comp_apply]; ring

private lemma weightedTranslateFun_memLp (h : ℝ) (v : WeightedLineL2) :
    MemLp (fun x : ℝ ↦ (v : ℝ → ℂ) (x - h)) 2 halfPlaneWeightMeasure := by
  have hv_vol :=
    (Lp.aestronglyMeasurable v).mono_ac volume_absolutelyContinuous_halfPlaneWeightMeasure
  have hv_shift : AEStronglyMeasurable (fun x : ℝ ↦ (v : ℝ → ℂ) (x - h)) volume :=
    hv_vol.comp_measurePreserving (measurePreserving_sub_right volume h)
  rw [memLp_weighted_iff_integrable hv_shift]
  refine (((measurePreserving_sub_right volume h).integrable_comp_of_integrable
    ((memLp_weighted_iff_integrable hv_vol).mp (Lp.memLp v))).const_mul
    (16 * (1 + h ^ 2) ^ 4)).mono'
    ((hv_shift.norm.pow 2).mul measurable_halfPlaneWeight.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos x).le)]
  have hw := halfPlaneWeight_add_le (x - h) h; rw [sub_add_cancel] at hw
  dsimp only [Function.comp_apply]; nlinarith [sq_nonneg ‖(v : ℝ → ℂ) (x - h)‖]

private lemma norm_weightedTranslateFun_le (h : ℝ) (v : WeightedLineL2) :
    ‖(weightedTranslateFun_memLp h v).toLp (fun x ↦ (v : ℝ → ℂ) (x - h))‖ ≤
      4 * (1 + h ^ 2) ^ 2 * ‖v‖ := by
  have hv_vol :=
    (Lp.aestronglyMeasurable v).mono_ac volume_absolutelyContinuous_halfPlaneWeightMeasure
  have hv_shift : AEStronglyMeasurable (fun x : ℝ ↦ (v : ℝ → ℂ) (x - h)) volume :=
    hv_vol.comp_measurePreserving (measurePreserving_sub_right volume h)
  have hcomp := (measurePreserving_sub_right volume h).integrable_comp_of_integrable
    ((memLp_weighted_iff_integrable hv_vol).mp (Lp.memLp v))
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),
    norm_toLp_weighted_sq (weightedTranslateFun_memLp h v)]
  have hv_norm : ‖v‖ ^ 2 = ∫ u, ‖(v : ℝ → ℂ) u‖ ^ 2 * halfPlaneWeight u := by
    simpa [Lp.toLp_coeFn] using norm_toLp_weighted_sq (Lp.memLp v)
  calc ∫ x, ‖(v : ℝ → ℂ) (x - h)‖ ^ 2 * halfPlaneWeight x
      ≤ ∫ x, 16 * (1 + h ^ 2) ^ 4 * (‖(v : ℝ → ℂ) (x - h)‖ ^ 2 * halfPlaneWeight (x - h)) :=
        integral_mono ((memLp_weighted_iff_integrable hv_shift).mp
          (weightedTranslateFun_memLp h v)) (hcomp.const_mul _) fun x ↦ by
            have hw := halfPlaneWeight_add_le (x - h) h; rw [sub_add_cancel] at hw
            nlinarith [sq_nonneg ‖(v : ℝ → ℂ) (x - h)‖]
    _ = 16 * (1 + h ^ 2) ^ 4 * ∫ u, ‖(v : ℝ → ℂ) u‖ ^ 2 * halfPlaneWeight u := by
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun u ↦ ‖(v : ℝ → ℂ) u‖ ^ 2 * halfPlaneWeight u) h]
    _ = (4 * (1 + h ^ 2) ^ 2 * ‖v‖) ^ 2 := by rw [← hv_norm]; ring

/-- Horizontal translation operator $(\tau_h v)(x) = v(x - h)$ as a bounded linear operator on
`WeightedLineL2`. -/
def weightedTranslate (h : ℝ) : WeightedLineL2 →L[ℂ] WeightedLineL2 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (weightedTranslateFun_memLp h v).toLp (fun x ↦ (v : ℝ → ℂ) (x - h))
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add (weightedTranslateFun_memLp h u) (weightedTranslateFun_memLp h v),
          MemLp.toLp_eq_toLp_iff]
        exact withDensity_absolutelyContinuous _ _ ((measurePreserving_sub_right volume
          h).quasiMeasurePreserving.ae (volume_absolutelyContinuous_halfPlaneWeightMeasure
          (Lp.coeFn_add u v)))
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul c (weightedTranslateFun_memLp h v), MemLp.toLp_eq_toLp_iff]
        exact withDensity_absolutelyContinuous _ _ ((measurePreserving_sub_right volume
          h).quasiMeasurePreserving.ae (volume_absolutelyContinuous_halfPlaneWeightMeasure
          (Lp.coeFn_smul c v))) }
    (4 * (1 + h ^ 2) ^ 2) (norm_weightedTranslateFun_le h)

/-- Almost-everywhere evaluation of `weightedTranslate h v`. -/
theorem weightedTranslate_coeFn_ae (h : ℝ) (v : WeightedLineL2) :
    (weightedTranslate h v : ℝ → ℂ) =ᵐ[halfPlaneWeightMeasure] fun x ↦ (v : ℝ → ℂ) (x - h) :=
  (weightedTranslateFun_memLp h v).coeFn_toLp

/-- Quantitative operator norm bound $\|\tau_h v\|_X \le 4(1 + h^2)^2 \|v\|_X$. -/
theorem norm_weightedTranslate_le (h : ℝ) (v : WeightedLineL2) :
    ‖weightedTranslate h v‖ ≤ 4 * (1 + h ^ 2) ^ 2 * ‖v‖ :=
  norm_weightedTranslateFun_le h v

private lemma integrable_schwartz_mul_weight_bound (K : 𝓢(ℝ, ℂ)) :
    Integrable (fun h : ℝ ↦ ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)) volume := by
  have hsum := (((K.integrable_pow_mul volume 0).const_mul 4).add
    ((K.integrable_pow_mul volume 2).const_mul 8)).add ((K.integrable_pow_mul volume 4).const_mul 4)
  refine hsum.mono' ((K.continuous.norm.mul (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg (K h)) (by positivity))]
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, pow_zero, one_mul,
    show |h| ^ 4 = (|h| ^ 2) ^ 2 by ring, sq_abs]
  exact le_of_eq (by ring)

private lemma norm_schwartz_mul_one_add_sq_pow_four_le (K : 𝓢(ℝ, ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, ‖K z‖ * (1 + z ^ 2) ^ 4 ≤ M := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := K.decay 0 0; obtain ⟨C₈, hC₈0, hC₈⟩ := K.decay 8 0
  refine ⟨16 * (C₀ + C₈), by positivity, fun z ↦ ?_⟩
  have hd₀ := hC₀ z; have hd₈ := hC₈ z
  rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map,
    pow_zero, one_mul] at hd₀
  rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map,
    Real.norm_eq_abs] at hd₈
  have hpoly : (1 + z ^ 2) ^ 4 ≤ 16 * (1 + |z| ^ 8) := by
    rw [show z ^ 2 = |z| ^ 2 by exact (sq_abs _).symm]
    nlinarith [sq_nonneg (|z| ^ 2 - 1), sq_nonneg (|z| ^ 4 - 1),
      sq_nonneg |z|, sq_nonneg (|z| ^ 2), sq_nonneg (|z| ^ 4)]
  calc ‖K z‖ * (1 + z ^ 2) ^ 4 ≤ ‖K z‖ * (16 * (1 + |z| ^ 8)) :=
        mul_le_mul_of_nonneg_left hpoly (norm_nonneg _)
    _ = 16 * (‖K z‖ + |z| ^ 8 * ‖K z‖) := by ring
    _ ≤ 16 * (C₀ + C₈) := by linarith

private lemma norm_schwartz_sub_le (K : 𝓢(ℝ, ℂ)) (x y : ℝ) :
    ‖K (x - y)‖ ≤ 16 * (Classical.choose (norm_schwartz_mul_one_add_sq_pow_four_le K)) *
      (1 + x ^ 2) ^ 4 * halfPlaneWeight y := by
  have hM := (Classical.choose_spec (norm_schwartz_mul_one_add_sq_pow_four_le K)).2
  set M := Classical.choose (norm_schwartz_mul_one_add_sq_pow_four_le K)
  have hshift : (1 + y ^ 2) ^ 4 ≤ 16 * (1 + x ^ 2) ^ 4 * (1 + (x - y) ^ 2) ^ 4 := by
    have h1 := one_add_sq_le_two_mul y (x - y); rw [add_sub_cancel] at h1
    calc (1 + y ^ 2) ^ 4 ≤ (2 * (1 + x ^ 2) * (1 + (x - y) ^ 2)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
      _ = 16 * (1 + x ^ 2) ^ 4 * (1 + (x - y) ^ 2) ^ 4 := by ring
  rw [halfPlaneWeight_apply, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖K (x - y)‖ * (1 + y ^ 2) ^ 4
      ≤ ‖K (x - y)‖ * (16 * (1 + x ^ 2) ^ 4 * (1 + (x - y) ^ 2) ^ 4) :=
        mul_le_mul_of_nonneg_left hshift (norm_nonneg _)
    _ = 16 * (1 + x ^ 2) ^ 4 * (‖K (x - y)‖ * (1 + (x - y) ^ 2) ^ 4) := by ring
    _ ≤ 16 * (1 + x ^ 2) ^ 4 * M := mul_le_mul_of_nonneg_left (hM (x - y)) (by positivity)
    _ = 16 * M * (1 + x ^ 2) ^ 4 := by ring

private lemma norm_schwartz_mul_le (K : 𝓢(ℝ, ℂ)) (v : WeightedLineL2) (x y : ℝ) :
    ‖K (x - y)‖ * ‖(v : ℝ → ℂ) y‖ ≤
      16 * (Classical.choose (norm_schwartz_mul_one_add_sq_pow_four_le K)) * (1 + x ^ 2) ^ 4 *
        (halfPlaneWeight y + ‖(v : ℝ → ℂ) y‖ ^ 2 * halfPlaneWeight y) := by
  have hM0 := (Classical.choose_spec (norm_schwartz_mul_one_add_sq_pow_four_le K)).1
  calc ‖K (x - y)‖ * ‖(v : ℝ → ℂ) y‖
      ≤ (16 * _ * (1 + x ^ 2) ^ 4 * halfPlaneWeight y) * (1 + ‖(v : ℝ → ℂ) y‖ ^ 2) :=
        mul_le_mul (norm_schwartz_sub_le K x y)
          (by nlinarith [sq_nonneg (‖(v : ℝ → ℂ) y‖ - 1)]) (norm_nonneg _)
          (mul_nonneg (by positivity) (halfPlaneWeight_pos y).le)
    _ = _ := by ring

private lemma integrable_schwartz_conv_pointwise (K : 𝓢(ℝ, ℂ)) (v : WeightedLineL2) (x : ℝ) :
    Integrable (fun y : ℝ ↦ K (x - y) * (v : ℝ → ℂ) y) volume := by
  have hv_vol :=
    (Lp.aestronglyMeasurable v).mono_ac volume_absolutelyContinuous_halfPlaneWeightMeasure
  refine ((integrable_halfPlaneWeight.add ((memLp_weighted_iff_integrable hv_vol).mp
    (Lp.memLp v))).const_mul _).mono'
    ((K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hv_vol)
    (Eventually.of_forall fun y ↦ by rw [norm_mul]; exact norm_schwartz_mul_le K v x y)

private lemma continuous_schwartz_conv (K : 𝓢(ℝ, ℂ)) (v : WeightedLineL2) :
    Continuous (fun x : ℝ ↦ ∫ y : ℝ, K (x - y) * (v : ℝ → ℂ) y) := by
  rw [continuous_iff_continuousAt]; intro x₀
  have hM0 := (Classical.choose_spec (norm_schwartz_mul_one_add_sq_pow_four_le K)).1
  set M := Classical.choose (norm_schwartz_mul_one_add_sq_pow_four_le K)
  have hv_vol :=
    (Lp.aestronglyMeasurable v).mono_ac volume_absolutelyContinuous_halfPlaneWeightMeasure
  let R : ℝ := 1 + (|x₀| + 1) ^ 2
  refine continuousAt_of_dominated (bound := fun y : ℝ ↦
      (16 * M * R ^ 4) * (halfPlaneWeight y + ‖(v : ℝ → ℂ) y‖ ^ 2 * halfPlaneWeight y))
    (Eventually.of_forall fun _ ↦
      (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hv_vol)
    ?_ ((integrable_halfPlaneWeight.add ((memLp_weighted_iff_integrable hv_vol).mp
      (Lp.memLp v))).const_mul _) (Eventually.of_forall fun _ ↦ by fun_prop)
  filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
  filter_upwards with y; rw [norm_mul]
  have hx_le : 1 + x ^ 2 ≤ R := by
    have hdist : |x - x₀| < 1 := Real.dist_eq x x₀ ▸ Metric.mem_ball.mp hx
    have habs : |x| ≤ |x₀| + 1 := by
      simpa [sub_add_cancel] using (abs_add_le (x - x₀) x₀).trans (by linarith)
    have hsq : x ^ 2 ≤ (|x₀| + 1) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    dsimp only [R]; linarith
  exact (norm_schwartz_mul_le K v x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx_le 4) (by positivity))
    (add_nonneg (halfPlaneWeight_pos y).le (mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos y).le)))

private lemma sq_integral_cauchy_schwarz_nonneg {f g : ℝ → ℝ}
    (hf : Integrable (fun h ↦ f h ^ 2) volume) (hg : Integrable (fun h ↦ g h ^ 2) volume)
    (hfg : Integrable (fun h ↦ f h * g h) volume) :
    (∫ h, f h * g h) ^ 2 ≤ (∫ h, f h ^ 2) * ∫ h, g h ^ 2 := by
  let A : ℝ := ∫ h, f h ^ 2; let B : ℝ := ∫ h, g h ^ 2
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * (∫ h, f h * g h) + B := fun t ↦ by
    have hnonneg : 0 ≤ ∫ h, (t ^ 2 * f h ^ 2 - 2 * t * (f h * g h) + g h ^ 2) := by
      refine integral_nonneg fun h ↦ ?_; dsimp only [Pi.zero_apply]
      nlinarith [sq_nonneg (t * f h - g h)]
    have h1 := integral_add ((hf.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg
    have h2 := integral_sub (hf.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
    rw [integral_const_mul, integral_const_mul] at h2
    dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2; linarith
  by_cases hA_eq : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * (∫ h, f h * g h) + B := fun t ↦ by
      have h1 := hquad t; rw [hA_eq] at h1; linarith
    have hI0 : ∫ h, f h * g h = 0 := by
      by_contra hne
      have h1 := hlin ((B + 1) / (2 * (∫ h, f h * g h)))
      have hc : -2 * ((B + 1) / (2 * (∫ h, f h * g h))) * (∫ h, f h * g h) = -(B + 1) := by
        field_simp [hne]
      linarith
    rw [hI0, show ∫ h, f h ^ 2 = 0 from hA_eq]; ring_nf; exact le_rfl
  · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_eq)
    have h1 := hquad ((∫ h, f h * g h) / A)
    have hs : ((∫ h, f h * g h) / A) ^ 2 * A -
        2 * ((∫ h, f h * g h) / A) * (∫ h, f h * g h) + B = B - (∫ h, f h * g h) ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hs, sub_nonneg, div_le_iff₀ hA_pos] at h1; linarith [mul_comm B A]

private lemma integrable_schwartz_conv_weighted_sq (K : 𝓢(ℝ, ℂ)) (v : WeightedLineL2) (x : ℝ) :
    Integrable (fun h : ℝ ↦
      ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹ *
        (‖(v : ℝ → ℂ) (x - h)‖ ^ 2 * halfPlaneWeight x)) volume := by
  have hM0 := (Classical.choose_spec (norm_schwartz_mul_one_add_sq_pow_four_le K)).1
  set M := Classical.choose (norm_schwartz_mul_one_add_sq_pow_four_le K)
  have hv_vol :=
    (Lp.aestronglyMeasurable v).mono_ac volume_absolutelyContinuous_halfPlaneWeightMeasure
  have hv_shift_int := (measurePreserving_sub_left_vol x).integrable_comp_of_integrable
    ((memLp_weighted_iff_integrable hv_vol).mp (Lp.memLp v))
  refine (hv_shift_int.const_mul (16 * M * (1 + x ^ 2) ^ 4 * halfPlaneWeight x)).mono'
    ((K.continuous.norm.aestronglyMeasurable.mul (by fun_prop)).mul
      (((hv_vol.comp_measurePreserving (measurePreserving_sub_left_vol x)).norm.pow 2).mul
        aestronglyMeasurable_const)) (Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos x).le))]
  have hinv_le_one : (4 * (1 + h ^ 2) ^ 2)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; nlinarith [sq_nonneg h, sq_nonneg (1 + h ^ 2)]
  have hK_le : ‖K h‖ ≤ 16 * M * (1 + x ^ 2) ^ 4 * halfPlaneWeight (x - h) := by
    simpa [sub_sub_cancel] using norm_schwartz_sub_le K x (x - h)
  have hK_bound : ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹ ≤
      16 * M * (1 + x ^ 2) ^ 4 * halfPlaneWeight (x - h) := by
    nlinarith [norm_nonneg (K h), hinv_le_one, hK_le]
  calc ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹ * (‖(v : ℝ → ℂ) (x - h)‖ ^ 2 * halfPlaneWeight x)
      ≤ (16 * M * (1 + x ^ 2) ^ 4 * halfPlaneWeight (x - h)) *
          (‖(v : ℝ → ℂ) (x - h)‖ ^ 2 * halfPlaneWeight x) :=
        mul_le_mul_of_nonneg_right hK_bound (mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos x).le)
    _ = 16 * M * (1 + x ^ 2) ^ 4 * halfPlaneWeight x *
          (‖(v : ℝ → ℂ) (x - h)‖ ^ 2 * halfPlaneWeight (x - h)) := by ring

private lemma schwartzConvFun_pointwise_sq_le (K : 𝓢(ℝ, ℂ)) (v : WeightedLineL2) (x : ℝ) :
    ‖∫ y : ℝ, K (x - y) * (v : ℝ → ℂ) y‖ ^ 2 ≤
      (∫ h : ℝ, ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)) *
        ∫ h : ℝ, ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹ * ‖(v : ℝ → ℂ) (x - h)‖ ^ 2 := by
  have heq_sub : (∫ y : ℝ, K (x - y) * (v : ℝ → ℂ) y) =
      ∫ h : ℝ, K h * (v : ℝ → ℂ) (x - h) := by
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun y ↦ K (x - y) * (v : ℝ → ℂ) y) volume x).symm
  rw [heq_sub]
  have hint_h : Integrable (fun h : ℝ ↦ K h * (v : ℝ → ℂ) (x - h)) volume := by
    simpa [Function.comp_def, sub_sub_cancel] using
      (measurePreserving_sub_left_vol x).integrable_comp_of_integrable
        (integrable_schwartz_conv_pointwise K v x)
  let wK : ℝ → ℝ := fun h ↦ ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)
  let f : ℝ → ℝ := fun h ↦ √(wK h)
  let g : ℝ → ℝ := fun h ↦ √(wK h) * (4 * (1 + h ^ 2) ^ 2)⁻¹ * ‖(v : ℝ → ℂ) (x - h)‖
  have hwK_nn : ∀ h, 0 ≤ wK h := fun h ↦ mul_nonneg (norm_nonneg _) (by positivity)
  have hf_sq : ∀ h, f h ^ 2 = wK h := fun h ↦ Real.sq_sqrt (hwK_nn h)
  have hg_sq : ∀ h, g h ^ 2 =
      ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹ * ‖(v : ℝ → ℂ) (x - h)‖ ^ 2 := fun h ↦ by
    dsimp only [g]; have hpos : 0 < 4 * (1 + h ^ 2) ^ 2 := by positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt (hwK_nn h)]; field_simp [hpos.ne']; dsimp [wK]; ring
  have hfg_eq : ∀ h, f h * g h = ‖K h * (v : ℝ → ℂ) (x - h)‖ := fun h ↦ by
    dsimp only [f, g]; have hpos : 0 < 4 * (1 + h ^ 2) ^ 2 := by positivity
    rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (hwK_nn h), norm_mul]
    field_simp [hpos.ne']; dsimp [wK]; ring
  have hf2_int : Integrable (fun h ↦ f h ^ 2) volume := by
    simp_rw [hf_sq]; exact integrable_schwartz_mul_weight_bound K
  have hg2_int : Integrable (fun h ↦ g h ^ 2) volume := by
    simp_rw [hg_sq]
    refine ((integrable_schwartz_conv_weighted_sq K v x).div_const (halfPlaneWeight x)).congr
      (Eventually.of_forall fun h ↦ ?_)
    have hw_ne : halfPlaneWeight x ≠ 0 := (halfPlaneWeight_pos x).ne'
    field_simp [hw_ne]
  have hfg_int : Integrable (fun h ↦ f h * g h) volume := by simp_rw [hfg_eq]; exact hint_h.norm
  have hcs := sq_integral_cauchy_schwarz_nonneg hf2_int hg2_int hfg_int
  simp_rw [hf_sq, hg_sq] at hcs
  have hnorm_int : ‖∫ h : ℝ, K h * (v : ℝ → ℂ) (x - h)‖ ≤ ∫ h : ℝ, f h * g h := by
    simp_rw [hfg_eq]; exact norm_integral_le_integral_norm _
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2).trans hcs

private lemma lintegral_schwartzConvFun_sq_le (K : 𝓢(ℝ, ℂ)) (v : WeightedLineL2) :
    (∫⁻ x : ℝ, ENNReal.ofReal
      (‖∫ y : ℝ, K (x - y) * (v : ℝ → ℂ) y‖ ^ 2 * halfPlaneWeight x)) ≤
      ENNReal.ofReal ((∫ h : ℝ, ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)) ^ 2 * ‖v‖ ^ 2) := by
  let C_K : ℝ := ∫ h : ℝ, ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)
  have hCK0 : 0 ≤ C_K := integral_nonneg fun h ↦ mul_nonneg (norm_nonneg _) (by positivity)
  have hv_vol :=
    (Lp.aestronglyMeasurable v).mono_ac volume_absolutelyContinuous_halfPlaneWeightMeasure
  calc ∫⁻ x : ℝ, ENNReal.ofReal
        (‖∫ y : ℝ, K (x - y) * (v : ℝ → ℂ) y‖ ^ 2 * halfPlaneWeight x)
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal (C_K *
          ∫ h : ℝ, ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹ *
            (‖(v : ℝ → ℂ) (x - h)‖ ^ 2 * halfPlaneWeight x)) := by
        refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
        have hmul : (∫ h : ℝ, ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹ * ‖(v : ℝ → ℂ) (x - h)‖ ^ 2) *
            halfPlaneWeight x =
            ∫ h : ℝ, ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹ *
              (‖(v : ℝ → ℂ) (x - h)‖ ^ 2 * halfPlaneWeight x) := by
          rw [← integral_mul_const]; exact integral_congr_ae (Eventually.of_forall fun h ↦ by ring)
        nlinarith [halfPlaneWeight_pos x, schwartzConvFun_pointwise_sq_le K v x, hmul]
    _ = ENNReal.ofReal C_K * ∫⁻ x : ℝ, ∫⁻ h : ℝ,
          ENNReal.ofReal (‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹) *
            ENNReal.ofReal (‖(v : ℝ → ℂ) (x - h)‖ ^ 2 * halfPlaneWeight x) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr fun x ↦ ?_
        rw [ENNReal.ofReal_mul hCK0, ofReal_integral_eq_lintegral_ofReal
          (integrable_schwartz_conv_weighted_sq K v x) (Eventually.of_forall fun h ↦
            mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
              (mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos x).le))]
        exact congrArg _ (lintegral_congr fun h ↦
          ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (by positivity)))
    _ = ENNReal.ofReal C_K * ∫⁻ h : ℝ,
          ENNReal.ofReal (‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹) *
            ∫⁻ x : ℝ, ENNReal.ofReal (‖(v : ℝ → ℂ) (x - h)‖ ^ 2 * halfPlaneWeight x) := by
        obtain ⟨g, hg_meas, hg_ae⟩ := hv_vol
        have h1 : (∫⁻ x, ∫⁻ h, ENNReal.ofReal (‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹) *
            ENNReal.ofReal (‖(v : ℝ → ℂ) (x - h)‖ ^ 2 * halfPlaneWeight x)) =
            ∫⁻ x, ∫⁻ h, ENNReal.ofReal (‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹) *
              ENNReal.ofReal (‖g (x - h)‖ ^ 2 * halfPlaneWeight x) :=
          lintegral_congr fun x ↦ lintegral_congr_ae (by
            filter_upwards [(measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae hg_ae]
              with h hx; rw [hx])
        have h3 : (∫⁻ h, ∫⁻ x, ENNReal.ofReal (‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹) *
            ENNReal.ofReal (‖g (x - h)‖ ^ 2 * halfPlaneWeight x)) =
            ∫⁻ h, ∫⁻ x, ENNReal.ofReal (‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹) *
              ENNReal.ofReal (‖(v : ℝ → ℂ) (x - h)‖ ^ 2 * halfPlaneWeight x) :=
          lintegral_congr fun h ↦ lintegral_congr_ae (by
            filter_upwards [(measurePreserving_sub_right volume h).quasiMeasurePreserving.ae hg_ae]
              with x hx; rw [hx])
        have hm2 : Measurable (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (‖g (p.1 - p.2)‖ ^ 2 * halfPlaneWeight p.1)) :=
          ENNReal.measurable_ofReal.comp (((hg_meas.measurable.comp
            (measurable_fst.sub measurable_snd)).norm.pow_const 2).mul
            (measurable_halfPlaneWeight.comp measurable_fst))
        rw [h1, lintegral_lintegral_swap ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
          ENNReal.ofReal (‖K p.2‖ * (4 * (1 + p.2 ^ 2) ^ 2)⁻¹)).mul hm2).aemeasurable, h3]
        exact congrArg (ENNReal.ofReal C_K * ·) (lintegral_congr fun _ ↦
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal C_K * ∫⁻ h : ℝ,
          ENNReal.ofReal (‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹) *
            (ENNReal.ofReal (16 * (1 + h ^ 2) ^ 4) * ENNReal.ofReal (‖v‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono fun h ↦
          mul_le_mul_of_nonneg_left ?_ bot_le) bot_le
        have hwt_sq : ‖(weightedTranslateFun_memLp h v).toLp
            (fun x ↦ (v : ℝ → ℂ) (x - h))‖ ^ 2 ≤ 16 * (1 + h ^ 2) ^ 4 * ‖v‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_weightedTranslateFun_le h v) 2).trans_eq (by ring)
        rw [norm_toLp_weighted_sq (weightedTranslateFun_memLp h v)] at hwt_sq
        have hv_sh : AEStronglyMeasurable (fun x : ℝ ↦ (v : ℝ → ℂ) (x - h)) volume :=
          hv_vol.comp_measurePreserving (measurePreserving_sub_right volume h)
        have hint_x := (memLp_weighted_iff_integrable hv_sh).mp (weightedTranslateFun_memLp h v)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_x
            (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos x).le),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hwt_sq
    _ = ENNReal.ofReal (C_K ^ 2 * ‖v‖ ^ 2) := by
        have hsimp : (fun h : ℝ ↦
            ENNReal.ofReal (‖K h‖ * (4 * (1 + h ^ 2) ^ 2)⁻¹) *
              (ENNReal.ofReal (16 * (1 + h ^ 2) ^ 4) * ENNReal.ofReal (‖v‖ ^ 2))) =
            fun h : ℝ ↦ ENNReal.ofReal (‖K h‖ * (4 * (1 + h ^ 2) ^ 2) * ‖v‖ ^ 2) := by
          ext h; have hpos : 0 < 4 * (1 + h ^ 2) ^ 2 := by positivity
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (by positivity))]
          congr 1; field_simp [hpos.ne']; ring
        rw [hsimp, ← ofReal_integral_eq_lintegral_ofReal
            ((integrable_schwartz_mul_weight_bound K).mul_const (‖v‖ ^ 2))
            (Eventually.of_forall fun h ↦ by positivity),
          ← ENNReal.ofReal_mul hCK0, integral_mul_const]
        congr 1; dsimp only [C_K]; ring

private lemma schwartzConvFun_memLp (K : 𝓢(ℝ, ℂ)) (v : WeightedLineL2) :
    MemLp (fun x : ℝ ↦ ∫ y : ℝ, K (x - y) * (v : ℝ → ℂ) y) 2 halfPlaneWeightMeasure := by
  have hcont := continuous_schwartz_conv K v
  rw [memLp_weighted_iff_integrable hcont.aestronglyMeasurable]
  refine ⟨((hcont.aestronglyMeasurable.norm.pow 2).mul
    measurable_halfPlaneWeight.aestronglyMeasurable), ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_)
    ((lintegral_schwartzConvFun_sq_le K v).trans_lt ENNReal.ofReal_lt_top)
  rw [Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos x).le)]

private lemma norm_schwartzConvFun_le (K : 𝓢(ℝ, ℂ)) (v : WeightedLineL2) :
    ‖(schwartzConvFun_memLp K v).toLp (fun x ↦ ∫ y : ℝ, K (x - y) * (v : ℝ → ℂ) y)‖ ≤
      (∫ h : ℝ, ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)) * ‖v‖ := by
  let C_K : ℝ := ∫ h : ℝ, ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)
  have hCK0 : 0 ≤ C_K := integral_nonneg fun h ↦ mul_nonneg (norm_nonneg _) (by positivity)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCK0 (norm_nonneg _)),
    norm_toLp_weighted_sq (schwartzConvFun_memLp K v)]
  have hint_x := (memLp_weighted_iff_integrable
    (continuous_schwartz_conv K v).aestronglyMeasurable).mp (schwartzConvFun_memLp K v)
  have hofReal : ENNReal.ofReal
      (∫ x : ℝ, ‖∫ y : ℝ, K (x - y) * (v : ℝ → ℂ) y‖ ^ 2 * halfPlaneWeight x) ≤
      ENNReal.ofReal ((C_K * ‖v‖) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_x
      (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (halfPlaneWeight_pos x).le), mul_pow]
    exact lintegral_schwartzConvFun_sq_le K v
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hofReal

/-- Bounded Schwartz convolution operator $v \mapsto K * v$ on `WeightedLineL2`. -/
def schwartzWeightedConvCLM (K : 𝓢(ℝ, ℂ)) : WeightedLineL2 →L[ℂ] WeightedLineL2 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        (schwartzConvFun_memLp K v).toLp (fun x ↦ ∫ y : ℝ, K (x - y) * (v : ℝ → ℂ) y)
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add (schwartzConvFun_memLp K u) (schwartzConvFun_memLp K v),
          MemLp.toLp_eq_toLp_iff]
        have hae := volume_absolutelyContinuous_halfPlaneWeightMeasure (Lp.coeFn_add u v)
        refine ae_of_all _ fun x ↦ ?_; dsimp only [Pi.add_apply]
        have h1 : (fun y : ℝ ↦ K (x - y) * ((u + v : WeightedLineL2) : ℝ → ℂ) y) =ᵐ[volume]
            fun y : ℝ ↦ K (x - y) * (u : ℝ → ℂ) y + K (x - y) * (v : ℝ → ℂ) y := by
          filter_upwards [hae] with y hy; simp only [Pi.add_apply] at hy; rw [hy, mul_add]
        rw [integral_congr_ae h1, integral_add (integrable_schwartz_conv_pointwise K u x)
          (integrable_schwartz_conv_pointwise K v x)]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul c (schwartzConvFun_memLp K v), MemLp.toLp_eq_toLp_iff]
        have hae := volume_absolutelyContinuous_halfPlaneWeightMeasure (Lp.coeFn_smul c v)
        refine ae_of_all _ fun x ↦ ?_; dsimp only [Pi.smul_apply, smul_eq_mul]
        have h1 : (fun y : ℝ ↦ K (x - y) * ((c • v : WeightedLineL2) : ℝ → ℂ) y) =ᵐ[volume]
            fun y : ℝ ↦ c • (K (x - y) * (v : ℝ → ℂ) y) := by
          filter_upwards [hae] with y hy
          simp only [Pi.smul_apply, smul_eq_mul] at hy ⊢; rw [hy]; ring
        rw [integral_congr_ae h1, integral_smul, smul_eq_mul] }
    (∫ h : ℝ, ‖K h‖ * (4 * (1 + h ^ 2) ^ 2)) (norm_schwartzConvFun_le K)

/-- Almost-everywhere evaluation of `schwartzWeightedConvCLM K v`. -/
theorem schwartzWeightedConvCLM_coeFn_ae (K : 𝓢(ℝ, ℂ)) (v : WeightedLineL2) :
    (schwartzWeightedConvCLM K v : ℝ → ℂ) =ᵐ[halfPlaneWeightMeasure]
      fun x : ℝ ↦ ∫ y : ℝ, K (x - y) * (v : ℝ → ℂ) y :=
  (schwartzConvFun_memLp K v).coeFn_toLp

end Operators

/-! ### 3. Disk-Average Family and $C^2$ Regularity in $X$ -/

section DiskAverageFamily

/-- Open unit disk $\{(a, b) \in \mathbb{R}^2 : a^2 + b^2 < 1\}$. -/
@[expose] def unitOpenDisk : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}

theorem unitOpenDisk_def : unitOpenDisk = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} := rfl

@[simp, grind =]
theorem mem_unitOpenDisk_iff {p : ℝ × ℝ} : p ∈ unitOpenDisk ↔ p.1 ^ 2 + p.2 ^ 2 < 1 := Iff.rfl

private lemma isOpen_unitOpenDisk : IsOpen unitOpenDisk := isOpen_lt (by fun_prop) continuous_const

/-- `unitOpenDisk` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_unitOpenDisk : MeasurableSet unitOpenDisk :=
  isOpen_unitOpenDisk.measurableSet

/-- The Lebesgue area of `unitOpenDisk` is $\pi$. -/
theorem volume_unitOpenDisk : volume unitOpenDisk = ENNReal.ofReal Real.pi := by
  have hreal := @upperHalfPlaneMeasure_real_disk 0 1 1 zero_lt_one zero_le_one le_rfl
  rw [Measure.real, upperHalfPlaneMeasure_def,
    Measure.restrict_apply (measurableSet_upperHalfPlaneDisk 0 1 1),
    inter_eq_left.mpr (upperHalfPlaneDisk_subset_upperHalfPlane zero_lt_one zero_le_one le_rfl)]
    at hreal
  simp only [one_pow, mul_one] at hreal
  have hne : volume (upperHalfPlaneDisk 0 1 1) ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.toReal_top] at hreal; exact Real.pi_ne_zero hreal.symm
  have hpre : (fun p : ℝ × ℝ ↦ p + ((0 : ℝ), (1 : ℝ))) ⁻¹' upperHalfPlaneDisk 0 1 1 =
      unitOpenDisk := by ext p; simp [unitOpenDisk_def, upperHalfPlaneDisk_def]
  rw [← hpre, (measurePreserving_add_right volume ((0 : ℝ), (1 : ℝ))).measure_preimage
    (measurableSet_upperHalfPlaneDisk 0 1 1).nullMeasurableSet, ← ENNReal.ofReal_toReal hne, hreal]

private instance instIsFiniteMeasureUnitOpenDisk :
    IsFiniteMeasure (volume.restrict unitOpenDisk) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitOpenDisk]; exact ENNReal.ofReal_lt_top⟩

private lemma volume_real_unitOpenDisk : volume.real unitOpenDisk = Real.pi := by
  rw [Measure.real, volume_unitOpenDisk, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Closed unit disk $\{(a, b) \in \mathbb{R}^2 : a^2 + b^2 \le 1\}$. -/
@[expose] def closedUnitDisk : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

@[simp, grind =]
theorem mem_closedUnitDisk_iff {p : ℝ × ℝ} : p ∈ closedUnitDisk ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 1 := Iff.rfl

/-- Every point of `closedUnitDisk` lies in $[-1, 1]^2$. -/
theorem closedUnitDisk_subset_Icc {p : ℝ × ℝ} (hp : p ∈ closedUnitDisk) :
    p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc (-1 : ℝ) 1 := by
  have h : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := mem_closedUnitDisk_iff.mp hp
  exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
    ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩

/-- `unitOpenDisk` is a subset of `closedUnitDisk`. -/
theorem unitOpenDisk_subset_closedUnitDisk : unitOpenDisk ⊆ closedUnitDisk :=
  fun _ hp ↦ mem_closedUnitDisk_iff.mpr (le_of_lt (mem_unitOpenDisk_iff.mp hp))

/-- Every point of `unitOpenDisk` lies in $[-1, 1]^2$. -/
theorem unitOpenDisk_subset_Icc {p : ℝ × ℝ} (hp : p ∈ unitOpenDisk) :
    p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc (-1 : ℝ) 1 :=
  closedUnitDisk_subset_Icc (unitOpenDisk_subset_closedUnitDisk hp)

/-- `closedUnitDisk` is compact in `ℝ × ℝ`. -/
theorem isCompact_closedUnitDisk : IsCompact closedUnitDisk :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun _ hp ↦ closedUnitDisk_subset_Icc hp

/-- Disk shifts $(x + r a, t + r b)$ lie in `upperHalfPlaneSet` when $|r| < t$ and
$(a, b) \in \overline{\mathbb{D}}$. -/
theorem shift_mem_upperHalfPlane_of_closedUnitDisk {x t r : ℝ}
    (hrt : |r| < t) {ab : ℝ × ℝ} (hab : ab ∈ closedUnitDisk) :
    (x + r * ab.1, t + r * ab.2) ∈ upperHalfPlaneSet := by
  rw [mem_upperHalfPlaneSet_iff]
  have hprod : |r * ab.2| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (abs_le.mpr (closedUnitDisk_subset_Icc hab).2)
  linarith [(abs_le.mp hprod).1]

/-- Pointwise weighted disk average $\frac{1}{\pi}\int_{\mathbb{D}} w(a, b) H(x + r a, t + r b)$. -/
@[expose] def weightedDiskAvgFun (w : ℝ × ℝ → ℂ) (H : ℝ × ℝ → ℂ) (x t r : ℝ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ ab in unitOpenDisk, w ab * H (x + r * ab.1, t + r * ab.2)

@[simp, grind =]
theorem weightedDiskAvgFun_apply (w : ℝ × ℝ → ℂ) (H : ℝ × ℝ → ℂ) (x t r : ℝ) :
    weightedDiskAvgFun w H x t r =
      (Real.pi : ℂ)⁻¹ * ∫ ab in unitOpenDisk, w ab * H (x + r * ab.1, t + r * ab.2) := rfl

/-- Integrability of the weighted disk-average integrand on `unitOpenDisk`. -/
theorem integrableOn_weightedDiskAvgFun {w : ℝ × ℝ → ℂ} (hw : Continuous w)
    {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H upperHalfPlaneSet) {t r : ℝ}
    (hrt : |r| < t) (x : ℝ) :
    IntegrableOn (fun ab : ℝ × ℝ ↦ w ab * H (x + r * ab.1, t + r * ab.2)) unitOpenDisk :=
  ((hw.continuousOn.mul (hH.comp (by fun_prop) fun _ hab ↦
    shift_mem_upperHalfPlane_of_closedUnitDisk hrt hab)).integrableOn_compact
      isCompact_closedUnitDisk).mono_set unitOpenDisk_subset_closedUnitDisk

/-- Pointwise polynomial bound for `weightedDiskAvgFun`. -/
theorem norm_weightedDiskAvgFun_le {w : ℝ × ℝ → ℂ} {W : ℝ}
    (hW0 : 0 ≤ W) (hW : ∀ ab ∈ unitOpenDisk, ‖w ab‖ ≤ W) {H : ℝ × ℝ → ℂ}
    {x t r M : ℝ}
    (hM : ∀ ab ∈ unitOpenDisk, ‖H (x + r * ab.1, t + r * ab.2)‖ ≤ M * (1 + x ^ 2)) :
    ‖weightedDiskAvgFun w H x t r‖ ≤ W * M * (1 + x ^ 2) := by
  rw [weightedDiskAvgFun_apply, norm_mul, norm_inv, Complex.norm_of_nonneg Real.pi_pos.le]
  have hint_le : ‖∫ ab in unitOpenDisk, w ab * H (x + r * ab.1, t + r * ab.2)‖ ≤
      (W * M * (1 + x ^ 2)) * volume.real unitOpenDisk :=
    MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (by rw [volume_unitOpenDisk]; exact ENNReal.ofReal_lt_top) fun ab hab ↦ by
        rw [norm_mul]; exact (mul_le_mul (hW ab hab) (hM ab hab) (norm_nonneg _) hW0).trans_eq
          (by ring)
  rw [volume_real_unitOpenDisk] at hint_le
  calc Real.pi⁻¹ * ‖∫ ab in unitOpenDisk, w ab * H (x + r * ab.1, t + r * ab.2)‖
      ≤ Real.pi⁻¹ * ((W * M * (1 + x ^ 2)) * Real.pi) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.pi_pos.le)
    _ = W * M * (1 + x ^ 2) := by field_simp [Real.pi_ne_zero]

/-- Continuity of $x \mapsto \mathrm{weightedDiskAvgFun}\ w\ H\ x\ t\ r$ on $\mathbb{R}$. -/
theorem continuous_weightedDiskAvgFun_x {w : ℝ × ℝ → ℂ} (hw : Continuous w)
    {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H upperHalfPlaneSet) {t r : ℝ} (hrt : |r| < t) :
    Continuous (fun x : ℝ ↦ weightedDiskAvgFun w H x t r) := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_closedUnitDisk).exists_bound_of_continuousOn
    ((hw.comp continuous_snd).continuousOn.mul (hH.comp (by fun_prop) fun _ hq ↦
      shift_mem_upperHalfPlane_of_closedUnitDisk hrt hq.2) :
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ w q.2 * H (q.1 + r * q.2.1, t + r * q.2.2))
        (Icc (x₀ - 1) (x₀ + 1) ×ˢ closedUnitDisk))
  rw [ContinuousAt]; refine Filter.tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (by
    filter_upwards [Metric.tendsto_nhds.mp hu 1 zero_lt_one] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    exact (⟨by linarith, by linarith⟩ : u n ∈ Icc (x₀ - 1) (x₀ + 1)))
  suffices hsub : Tendsto (fun k ↦ weightedDiskAvgFun w H (u (k + N)) t r) atTop
      (𝓝 (weightedDiskAvgFun w H x₀ t r)) from (tendsto_add_atTop_iff_nat N).mp hsub
  simp only [weightedDiskAvgFun_apply]; refine tendsto_const_nhds.mul ?_
  refine tendsto_integral_of_dominated_convergence (fun _ : ℝ × ℝ ↦ B)
    (fun k ↦ (integrableOn_weightedDiskAvgFun hw hH hrt (u (k + N))).aestronglyMeasurable)
    (integrableOn_const (by rw [volume_unitOpenDisk]; exact ENNReal.ofReal_ne_top))
    (fun k ↦ ?_) ?_
  · rw [ae_restrict_iff' measurableSet_unitOpenDisk]
    exact Eventually.of_forall fun ab hab ↦ hB (u (k + N), ab)
      ⟨hN (k + N) (Nat.le_add_left N k), unitOpenDisk_subset_closedUnitDisk hab⟩
  · rw [ae_restrict_iff' measurableSet_unitOpenDisk]
    refine Eventually.of_forall fun ab hab ↦ ?_
    have hH_at : ContinuousAt H (x₀ + r * ab.1, t + r * ab.2) :=
      hH.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds
        (shift_mem_upperHalfPlane_of_closedUnitDisk hrt (unitOpenDisk_subset_closedUnitDisk hab)))
    exact (continuousAt_const.mul (hH_at.comp (f := fun x : ℝ ↦ (x + r * ab.1, t + r * ab.2))
      (by fun_prop))).tendsto.comp (hu.comp (tendsto_add_atTop_nat N))

/-- Weighted disk average as an element of `WeightedLineL2`. -/
@[expose] def weightedDiskAvgWeighted (w : ℝ × ℝ → ℂ) (H : ℝ × ℝ → ℂ) (t r : ℝ) :
    WeightedLineL2 :=
  toWeightedLineL2 (fun x ↦ weightedDiskAvgFun w H x t r)

/-- Definitional unfolding of `weightedDiskAvgWeighted` into `toWeightedLineL2`. -/
theorem weightedDiskAvgWeighted_eq (w : ℝ × ℝ → ℂ) (H : ℝ × ℝ → ℂ) (t r : ℝ) :
    weightedDiskAvgWeighted w H t r =
      toWeightedLineL2 (fun x ↦ weightedDiskAvgFun w H x t r) := rfl

/-- `MemLp` criterion for `weightedDiskAvgFun` under polynomial growth bounds. -/
theorem weightedDiskAvgWeighted_memLp {w : ℝ × ℝ → ℂ} (hw : Continuous w)
    {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H upperHalfPlaneSet) {t r M : ℝ} (hrt : |r| < t)
    (hM : ∀ x : ℝ, ∀ ab ∈ unitOpenDisk, ‖H (x + r * ab.1, t + r * ab.2)‖ ≤ M * (1 + x ^ 2)) :
    MemLp (fun x : ℝ ↦ weightedDiskAvgFun w H x t r) 2 halfPlaneWeightMeasure := by
  obtain ⟨W, hW⟩ := isCompact_closedUnitDisk.exists_bound_of_continuousOn hw.continuousOn
  have hW0 : 0 ≤ W := le_trans (norm_nonneg _) (hW (0, 0) (by simp))
  exact memLp_weighted_of_poly_bound
    (continuous_weightedDiskAvgFun_x hw hH hrt).aestronglyMeasurable
    fun x ↦ norm_weightedDiskAvgFun_le hW0
      (fun ab hab ↦ hW ab (unitOpenDisk_subset_closedUnitDisk hab)) (hM x)

/-- Norm bound in `WeightedLineL2` for `weightedDiskAvgWeighted`. -/
theorem norm_weightedDiskAvgWeighted_le {w : ℝ × ℝ → ℂ} (hw : Continuous w) {W : ℝ}
    (hW0 : 0 ≤ W) (hW : ∀ ab ∈ unitOpenDisk, ‖w ab‖ ≤ W) {H : ℝ × ℝ → ℂ}
    (hH : ContinuousOn H upperHalfPlaneSet) {t r M : ℝ} (hrt : |r| < t) (hM0 : 0 ≤ M)
    (hM : ∀ x : ℝ, ∀ ab ∈ unitOpenDisk, ‖H (x + r * ab.1, t + r * ab.2)‖ ≤ M * (1 + x ^ 2)) :
    ‖weightedDiskAvgWeighted w H t r‖ ≤ W * M * √(∫ x : ℝ, (1 + x ^ 2)⁻¹) :=
  norm_toWeightedLineL2_le_of_poly_bound
    (continuous_weightedDiskAvgFun_x hw hH hrt).aestronglyMeasurable
    (mul_nonneg hW0 hM0) fun x ↦ norm_weightedDiskAvgFun_le hW0 hW (hM x)

/-- First horizontal partial derivative $\partial_x H(x, t)$. -/
@[expose] def partialX (H : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun u ↦ H (u, p.2)) p.1

@[simp, grind =]
theorem partialX_apply (H : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialX H p = deriv (fun u ↦ H (u, p.2)) p.1 := rfl

/-- First vertical partial derivative $\partial_t H(x, t)$. -/
@[expose] def partialT (H : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun v ↦ H (p.1, v)) p.2

@[simp, grind =]
theorem partialT_apply (H : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialT H p = deriv (fun v ↦ H (p.1, v)) p.2 := rfl

/-- Horizontal slice derivative in terms of `fderiv ℝ H p (1, 0)`. -/
theorem hasDerivAt_sliceX {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ 1 H upperHalfPlaneSet)
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    HasDerivAt (fun u ↦ H (u, p.2)) (fderiv ℝ H p (1, 0)) p.1 :=
  (((hH.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hp)).differentiableAt
    one_ne_zero).hasFDerivAt).comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

/-- Vertical slice derivative in terms of `fderiv ℝ H p (0, 1)`. -/
theorem hasDerivAt_sliceT {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ 1 H upperHalfPlaneSet)
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    HasDerivAt (fun v ↦ H (p.1, v)) (fderiv ℝ H p (0, 1)) p.2 :=
  (((hH.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hp)).differentiableAt
    one_ne_zero).hasFDerivAt).comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

/-- Total Fréchet derivative expansion via `partialX` and `partialT`. -/
theorem hasFDerivAt_of_contDiffOn {H : ℝ × ℝ → ℂ}
    (hH : ContDiffOn ℝ 1 H upperHalfPlaneSet) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    HasFDerivAt H
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (partialX H p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (partialT H p)) p := by
  have hfd : HasFDerivAt H (fderiv ℝ H p) p :=
    ((hH.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hp)).differentiableAt
      one_ne_zero).hasFDerivAt
  convert hfd using 1; refine ContinuousLinearMap.ext fun ⟨dx, dt⟩ ↦ ?_
  have hvec : (dx, dt) = dx • ((1 : ℝ), (0 : ℝ)) + dt • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_rhs => rw [hvec, map_add, map_smul, map_smul]
  simp [partialX_apply, partialT_apply, (hasDerivAt_sliceX hH hp).deriv,
    (hasDerivAt_sliceT hH hp).deriv]

private lemma contDiffOn_fderiv_apply {H : ℝ × ℝ → ℂ}
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H upperHalfPlaneSet) (v : ℝ × ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ fderiv ℝ H q v) upperHalfPlaneSet := fun p hp ↦
  ((ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt.comp p
    ((hH.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hp)).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp))).contDiffWithinAt

/-- Smoothness of `partialX H` on `upperHalfPlaneSet`. -/
theorem contDiffOn_partialX {H : ℝ × ℝ → ℂ}
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H upperHalfPlaneSet) :
    ContDiffOn ℝ (⊤ : ℕ∞) (partialX H) upperHalfPlaneSet := fun p hp ↦ by
  have hopen := isOpen_upperHalfPlaneSet.mem_nhds hp
  refine (((contDiffOn_fderiv_apply hH (1, 0)).contDiffAt hopen).congr_of_eventuallyEq ?_
    ).contDiffWithinAt
  filter_upwards [hopen] with q hq
  exact (hasDerivAt_sliceX (hH.of_le (by norm_num)) hq).deriv

/-- Smoothness of `partialT H` on `upperHalfPlaneSet`. -/
theorem contDiffOn_partialT {H : ℝ × ℝ → ℂ}
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H upperHalfPlaneSet) :
    ContDiffOn ℝ (⊤ : ℕ∞) (partialT H) upperHalfPlaneSet := fun p hp ↦ by
  have hopen := isOpen_upperHalfPlaneSet.mem_nhds hp
  refine (((contDiffOn_fderiv_apply hH (0, 1)).contDiffAt hopen).congr_of_eventuallyEq ?_
    ).contDiffWithinAt
  filter_upwards [hopen] with q hq
  exact (hasDerivAt_sliceT (hH.of_le (by norm_num)) hq).deriv

/-- Symmetry of mixed partial derivatives $\partial_t \partial_x H = \partial_x \partial_t H$. -/
theorem partialT_partialX_eq {H : ℝ × ℝ → ℂ}
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H upperHalfPlaneSet) {p : ℝ × ℝ}
    (hp : p ∈ upperHalfPlaneSet) :
    partialT (partialX H) p = partialX (partialT H) p := by
  have hopen := isOpen_upperHalfPlaneSet.mem_nhds hp
  have hsymm := (hH.contDiffAt hopen).isSymmSndFDerivAt (by norm_num)
  have hfd2 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) p) p :=
    (((hH.contDiffAt hopen).fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hcol : HasDerivAt (fun v : ℝ ↦ (p.1, v)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hrow : HasDerivAt (fun u : ℝ ↦ (u, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hTX : partialT (partialX H) p = fderiv ℝ (fderiv ℝ H) p (0, 1) (1, 0) := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt
      p.2 (hfd2.comp_hasDerivAt p.2 hcol)
    have hcongr : (fun v ↦ partialX H (p.1, v)) =ᶠ[𝓝 p.2]
        fun v ↦ fderiv ℝ H (p.1, v) (1, 0) := by
      filter_upwards [((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually
        hopen] with v hv
      exact (hasDerivAt_sliceX (p := (p.1, v)) (hH.of_le (by norm_num)) hv).deriv
    rw [partialT_apply, hcongr.deriv_eq]; exact hcomp.deriv
  have hXT : partialX (partialT H) p = fderiv ℝ (fderiv ℝ H) p (1, 0) (0, 1) := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt
      p.1 (hfd2.comp_hasDerivAt p.1 hrow)
    have hcongr : (fun u ↦ partialT H (u, p.2)) =ᶠ[𝓝 p.1]
        fun u ↦ fderiv ℝ H (u, p.2) (0, 1) := by
      filter_upwards [((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually
        hopen] with u hu
      exact (hasDerivAt_sliceT (p := (u, p.2)) (hH.of_le (by norm_num)) hu).deriv
    rw [partialX_apply, hcongr.deriv_eq]; exact hcomp.deriv
  rw [hTX, hXT, hsymm (1, 0) (0, 1)]

/-- Directional derivative of $(t, r) \mapsto \mathrm{weightedDiskAvgWeighted}\ w\ H\ t\ r$ in
`WeightedLineL2` via dominated convergence. -/
theorem hasDerivAt_weightedDiskAvgWeighted_dir {w : ℝ × ℝ → ℂ} (hw : Continuous w)
    {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ (⊤ : ℕ∞) H upperHalfPlaneSet)
    {t₀ r₀ vt vr δ M : ℝ} (hδ : 0 < δ) (hM0 : 0 ≤ M)
    (hbox : ∀ τ ∈ Icc (-δ) δ, |r₀ + τ * vr| < t₀ + τ * vt)
    (hM : ∀ τ ∈ Icc (-δ) δ, ∀ x : ℝ, ∀ ab ∈ unitOpenDisk,
      ‖H (x + (r₀ + τ * vr) * ab.1, t₀ + τ * vt + (r₀ + τ * vr) * ab.2)‖ ≤
        M * (1 + x ^ 2) ∧
      ‖partialX H (x + (r₀ + τ * vr) * ab.1, t₀ + τ * vt + (r₀ + τ * vr) * ab.2)‖ ≤
        M * (1 + x ^ 2) ∧
      ‖partialT H (x + (r₀ + τ * vr) * ab.1, t₀ + τ * vt + (r₀ + τ * vr) * ab.2)‖ ≤
        M * (1 + x ^ 2)) :
    HasDerivAt (fun τ ↦ weightedDiskAvgWeighted w H (t₀ + τ * vt) (r₀ + τ * vr))
      (weightedDiskAvgWeighted (fun ab ↦ w ab * (ab.1 : ℂ) * (vr : ℂ)) (partialX H) t₀ r₀ +
       weightedDiskAvgWeighted (fun ab ↦ w ab * ((vt + vr * ab.2 : ℝ) : ℂ))
         (partialT H) t₀ r₀) 0 := by
  obtain ⟨W, hW⟩ := isCompact_closedUnitDisk.exists_bound_of_continuousOn hw.continuousOn
  have hW0 : 0 ≤ W := le_trans (norm_nonneg _) (hW (0, 0) (by simp))
  let w₁ : ℝ × ℝ → ℂ := fun ab ↦ w ab * (ab.1 : ℂ) * (vr : ℂ)
  let w₂ : ℝ × ℝ → ℂ := fun ab ↦ w ab * ((vt + vr * ab.2 : ℝ) : ℂ)
  have hw₁ : Continuous w₁ := by fun_prop
  have hw₂ : Continuous w₂ := by fun_prop
  have hH_cont := hH.continuousOn
  have hHx_cont := (contDiffOn_partialX hH).continuousOn
  have hHt_cont := (contDiffOn_partialT hH).continuousOn
  have h0_mem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hbox0 : |r₀| < t₀ := by simpa using hbox 0 h0_mem
  have hM0_pt := hM 0 h0_mem; simp only [zero_mul, add_zero] at hM0_pt
  have hmemL1 := weightedDiskAvgWeighted_memLp hw₁ hHx_cont hbox0
    fun x ab hab ↦ (hM0_pt x ab hab).2.1
  have hmemL2 := weightedDiskAvgWeighted_memLp hw₂ hHt_cont hbox0
    fun x ab hab ↦ (hM0_pt x ab hab).2.2
  let f : ℝ → ℂ := fun x ↦
    weightedDiskAvgFun w₁ (partialX H) x t₀ r₀ + weightedDiskAvgFun w₂ (partialT H) x t₀ r₀
  have hL_eq :
      weightedDiskAvgWeighted w₁ (partialX H) t₀ r₀ +
        weightedDiskAvgWeighted w₂ (partialT H) t₀ r₀ = toWeightedLineL2 f := by
    rw [weightedDiskAvgWeighted_eq, weightedDiskAvgWeighted_eq,
      toWeightedLineL2_eq_toLp hmemL1, toWeightedLineL2_eq_toLp hmemL2,
      ← MemLp.toLp_add hmemL1 hmemL2]
    exact (toWeightedLineL2_eq_toLp (hmemL1.add hmemL2)).symm
  rw [hL_eq, hasDerivAt_iff_tendsto_slope]
  refine Filter.tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_
  have hu0 : Tendsto u atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp hu).1
  have hev : ∀ᶠ n in atTop, u n ∈ Icc (-δ) δ := by
    filter_upwards [Metric.tendsto_nhds.mp hu0 δ hδ] with n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at hn; exact ⟨hn.1.le, hn.2.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (tendsto_nhdsWithin_iff.mp hu).2)
  suffices hsub : Tendsto (fun k ↦ slope (fun τ ↦
      weightedDiskAvgWeighted w H (t₀ + τ * vt) (r₀ + τ * vr)) 0 (u (k + N))) atTop
      (𝓝 (toWeightedLineL2 f)) from (tendsto_add_atTop_iff_nat N).mp hsub
  let C_dom : ℝ := W * (|vr| + (|vt| + |vr|)) * M
  have hC_dom0 : 0 ≤ C_dom := by positivity
  let F : ℕ → ℝ → ℂ := fun k x ↦ (u (k + N) : ℂ)⁻¹ *
    (weightedDiskAvgFun w H x (t₀ + u (k + N) * vt) (r₀ + u (k + N) * vr) -
      weightedDiskAvgFun w H x t₀ r₀)
  have hpath_deriv : ∀ (x : ℝ) (ab : ℝ × ℝ) (hab : ab ∈ unitOpenDisk) (τ : ℝ),
      τ ∈ Icc (-δ) δ →
      HasDerivAt
        (fun s ↦ H (x + (r₀ + s * vr) * ab.1, t₀ + s * vt + (r₀ + s * vr) * ab.2))
        (((vr * ab.1 : ℝ) : ℂ) *
            partialX H (x + (r₀ + τ * vr) * ab.1, t₀ + τ * vt + (r₀ + τ * vr) * ab.2) +
          ((vt + vr * ab.2 : ℝ) : ℂ) *
            partialT H (x + (r₀ + τ * vr) * ab.1, t₀ + τ * vt + (r₀ + τ * vr) * ab.2)) τ := by
    intro x ab hab τ hτ
    have h1 : HasDerivAt (fun s ↦ x + (r₀ + s * vr) * ab.1) (vr * ab.1) τ := by
      simpa using (((hasDerivAt_const τ r₀).fun_add ((hasDerivAt_id τ).mul_const vr)).mul_const
        ab.1).const_add x
    have h2 : HasDerivAt (fun s ↦ t₀ + s * vt + (r₀ + s * vr) * ab.2) (vt + vr * ab.2) τ := by
      simpa using ((hasDerivAt_const τ t₀).fun_add ((hasDerivAt_id τ).mul_const vt)).fun_add
        (((hasDerivAt_const τ r₀).fun_add ((hasDerivAt_id τ).mul_const vr)).mul_const ab.2)
    have h12 :
        HasDerivAt (fun s ↦ (x + (r₀ + s * vr) * ab.1, t₀ + s * vt + (r₀ + s * vr) * ab.2))
          (vr * ab.1, vt + vr * ab.2) τ := h1.prodMk h2
    have hH_fd := hasFDerivAt_of_contDiffOn (hH.of_le (by norm_num))
      (shift_mem_upperHalfPlane_of_closedUnitDisk (x := x) (hbox τ hτ)
        (unitOpenDisk_subset_closedUnitDisk hab))
    convert hH_fd.comp_hasDerivAt τ h12 using 1
    · rfl
    · simp [Complex.real_smul]
  have hterm_le : ∀ k (x : ℝ) (ab : ℝ × ℝ), ab ∈ unitOpenDisk →
      ‖(u (k + N) : ℂ)⁻¹ * (w ab * (H (x + (r₀ + u (k + N) * vr) * ab.1,
        t₀ + u (k + N) * vt + (r₀ + u (k + N) * vr) * ab.2) -
        H (x + r₀ * ab.1, t₀ + r₀ * ab.2)))‖ ≤ C_dom * (1 + x ^ 2) := by
    intro k x ab hab
    obtain ⟨hk_mem, hkne⟩ := hN (k + N) (Nat.le_add_left N k)
    have hab_Icc := unitOpenDisk_subset_Icc hab
    have h1 : |vr * ab.1| ≤ |vr| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hab_Icc.1)
    have h2 : |vt + vr * ab.2| ≤ |vt| + |vr| := by
      have hb1 : |ab.2| ≤ 1 := abs_le.mpr hab_Icc.2
      calc |vt + vr * ab.2| ≤ |vt| + |vr| * |ab.2| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ |vt| + |vr| * 1 := by gcongr
        _ = |vt| + |vr| := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hpath_deriv x ab hab τ hτ).hasDerivWithinAt)
      (fun τ hτ ↦ by
        calc ‖((vr * ab.1 : ℝ) : ℂ) *
                partialX H (x + (r₀ + τ * vr) * ab.1, t₀ + τ * vt + (r₀ + τ * vr) * ab.2) +
              ((vt + vr * ab.2 : ℝ) : ℂ) *
                partialT H (x + (r₀ + τ * vr) * ab.1, t₀ + τ * vt + (r₀ + τ * vr) * ab.2)‖
            ≤ |vr * ab.1| *
                ‖partialX H (x + (r₀ + τ * vr) * ab.1, t₀ + τ * vt + (r₀ + τ * vr) * ab.2)‖ +
              |vt + vr * ab.2| *
                ‖partialT H (x + (r₀ + τ * vr) * ab.1, t₀ + τ * vt + (r₀ + τ * vr) * ab.2)‖ :=
              (norm_add_le _ _).trans_eq (by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs])
          _ ≤ |vr| * (M * (1 + x ^ 2)) + (|vt| + |vr|) * (M * (1 + x ^ 2)) :=
              add_le_add (mul_le_mul h1 (hM τ hτ x ab hab).2.1 (norm_nonneg _) (abs_nonneg _))
                (mul_le_mul h2 (hM τ hτ x ab hab).2.2 (norm_nonneg _) (by positivity))
          _ = (|vr| + (|vt| + |vr|)) * M * (1 + x ^ 2) := by ring)
      (convex_Icc (-δ) δ) h0_mem hk_mem
    simp only [zero_mul, add_zero, sub_zero, Real.norm_eq_abs] at hmvt
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have h_abs_pos : 0 < |u (k + N)| := abs_pos.mpr hkne
    calc |u (k + N)|⁻¹ * (‖w ab‖ * _)
        ≤ |u (k + N)|⁻¹ * (W * ((|vr| + (|vt| + |vr|)) * M * (1 + x ^ 2) * |u (k + N)|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hW ab (unitOpenDisk_subset_closedUnitDisk hab))
            hmvt (norm_nonneg _) hW0) (inv_nonneg.mpr h_abs_pos.le)
      _ = C_dom * (1 + x ^ 2) := by dsimp only [C_dom]; field_simp [h_abs_pos.ne']
  have hF_rew : ∀ k x, F k x = (Real.pi : ℂ)⁻¹ *
      ∫ ab in unitOpenDisk, (u (k + N) : ℂ)⁻¹ * (w ab * (H (x + (r₀ + u (k + N) * vr) * ab.1,
        t₀ + u (k + N) * vt + (r₀ + u (k + N) * vr) * ab.2) -
        H (x + r₀ * ab.1, t₀ + r₀ * ab.2))) := by
    intro k x; have hk_mem := (hN (k + N) (Nat.le_add_left N k)).1
    simp only [F, weightedDiskAvgFun_apply]
    rw [← mul_sub, ← integral_sub
      (integrableOn_weightedDiskAvgFun hw hH_cont (hbox (u (k + N)) hk_mem) x)
      (integrableOn_weightedDiskAvgFun hw hH_cont hbox0 x),
      ← mul_assoc, mul_comm (u (k + N) : ℂ)⁻¹ (Real.pi : ℂ)⁻¹, mul_assoc, ← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun ab ↦ by ring)
  have hF_bound : ∀ k (x : ℝ), ‖F k x‖ ≤ C_dom * (1 + x ^ 2) := fun k x ↦ by
    rw [hF_rew, norm_mul, norm_inv, Complex.norm_of_nonneg Real.pi_pos.le]
    have hint_le : ‖∫ ab in unitOpenDisk, _‖ ≤ (C_dom * (1 + x ^ 2)) * volume.real unitOpenDisk :=
      MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (by rw [volume_unitOpenDisk]; exact ENNReal.ofReal_lt_top) fun ab hab ↦ hterm_le k x ab hab
    rw [volume_real_unitOpenDisk] at hint_le
    calc Real.pi⁻¹ * ‖∫ ab in unitOpenDisk, _‖
        ≤ Real.pi⁻¹ * ((C_dom * (1 + x ^ 2)) * Real.pi) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.pi_pos.le)
      _ = C_dom * (1 + x ^ 2) := by field_simp [Real.pi_ne_zero]
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) volume := fun k ↦
    ((continuous_const.mul ((continuous_weightedDiskAvgFun_x hw hH_cont
      (hbox (u (k + N)) (hN (k + N) (Nat.le_add_left N k)).1)).sub
      (continuous_weightedDiskAvgFun_x hw hH_cont hbox0)))).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable f volume :=
    ((continuous_weightedDiskAvgFun_x hw₁ hHx_cont hbox0).add
      (continuous_weightedDiskAvgFun_x hw₂ hHt_cont hbox0)).aestronglyMeasurable
  have hF_tendsto : ∀ x : ℝ, Tendsto (fun k ↦ F k x) atTop (𝓝 (f x)) := by
    intro x
    have hf_rew : f x = (Real.pi : ℂ)⁻¹ * ∫ ab in unitOpenDisk,
        (w₁ ab * partialX H (x + r₀ * ab.1, t₀ + r₀ * ab.2) +
         w₂ ab * partialT H (x + r₀ * ab.1, t₀ + r₀ * ab.2)) := by
      simp only [f, weightedDiskAvgFun_apply]
      rw [← mul_add, ← integral_add (integrableOn_weightedDiskAvgFun hw₁ hHx_cont hbox0 x)
        (integrableOn_weightedDiskAvgFun hw₂ hHt_cont hbox0 x)]
    simp_rw [hF_rew, hf_rew]; refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ × ℝ ↦ C_dom * (1 + x ^ 2))
      (fun k ↦ ?_) (integrableOn_const (by rw [volume_unitOpenDisk]; exact ENNReal.ofReal_ne_top))
      (fun k ↦ ?_) ?_
    · have hk_mem := (hN (k + N) (Nat.le_add_left N k)).1
      exact (((integrableOn_weightedDiskAvgFun hw hH_cont (hbox (u (k + N)) hk_mem) x).sub
        (integrableOn_weightedDiskAvgFun hw hH_cont hbox0 x)).const_mul
        (u (k + N) : ℂ)⁻¹).aestronglyMeasurable.congr
        (Eventually.of_forall fun ab ↦ by simp [mul_sub])
    · rw [ae_restrict_iff' measurableSet_unitOpenDisk]
      exact Eventually.of_forall fun ab hab ↦ hterm_le k x ab hab
    · rw [ae_restrict_iff' measurableSet_unitOpenDisk]
      refine Eventually.of_forall fun ab hab ↦ ?_
      have hd := hasDerivAt_iff_tendsto_slope.mp (hpath_deriv x ab hab 0 h0_mem)
      simp only [zero_mul, add_zero] at hd
      have hu_nhds : Tendsto (fun k ↦ u (k + N)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hu0.comp (tendsto_add_atTop_nat N),
          Eventually.of_forall fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2⟩
      have hlim : Tendsto (fun k ↦ (u (k + N) : ℂ)⁻¹ *
            (w ab * (H (x + (r₀ + u (k + N) * vr) * ab.1, t₀ + u (k + N) * vt +
              (r₀ + u (k + N) * vr) * ab.2) - H (x + r₀ * ab.1, t₀ + r₀ * ab.2))))
          atTop (𝓝 (w ab * (((vr * ab.1 : ℝ) : ℂ) *
            partialX H (x + r₀ * ab.1, t₀ + r₀ * ab.2) +
            ((vt + vr * ab.2 : ℝ) : ℂ) * partialT H (x + r₀ * ab.1, t₀ + r₀ * ab.2)))) := by
        convert (tendsto_const_nhds (x := w ab)).mul (hd.comp hu_nhds) using 2 with k
        simp [slope_def_module, Complex.real_smul]; ring
      convert hlim using 1; dsimp only [w₁, w₂]; push_cast; ring_nf
  have hslope_eq : ∀ k,
      slope (fun τ ↦ weightedDiskAvgWeighted w H (t₀ + τ * vt) (r₀ + τ * vr)) 0 (u (k + N)) =
        toWeightedLineL2 (F k) := fun k ↦ by
    have hk_mem := (hN (k + N) (Nat.le_add_left N k)).1
    have hmem1 := weightedDiskAvgWeighted_memLp hw hH_cont (hbox (u (k + N)) hk_mem)
      fun x ab hab ↦ (hM (u (k + N)) hk_mem x ab hab).1
    have hmem0 := weightedDiskAvgWeighted_memLp hw hH_cont hbox0
      fun x ab hab ↦ (hM0_pt x ab hab).1
    rw [slope_def_module, sub_zero, weightedDiskAvgWeighted_eq, weightedDiskAvgWeighted_eq,
      zero_mul, add_zero, zero_mul, add_zero, toWeightedLineL2_eq_toLp hmem1,
      toWeightedLineL2_eq_toLp hmem0, ← MemLp.toLp_sub hmem1 hmem0,
      ← MemLp.toLp_const_smul (u (k + N))⁻¹ (hmem1.sub hmem0),
      ← toWeightedLineL2_eq_toLp ((hmem1.sub hmem0).const_smul _)]
    congr 1; ext x; simp [F, Pi.smul_apply, Complex.real_smul]
  simp_rw [hslope_eq]
  exact tendsto_toWeightedLineL2_of_dominated hF_meas hf_meas hF_bound hF_tendsto

/-- Commutation of `schwartzWeightedConvCLM` with disk averaging when $K * G = \partial_x^2 G$. -/
theorem schwartzWeightedConvCLM_weightedDiskAvg (K : 𝓢(ℝ, ℂ)) {G : ℝ × ℝ → ℂ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet)
    (hband : ∀ t > 0, ∀ x : ℝ, ∫ y : ℝ, K (x - y) * G (y, t) = partialX (partialX G) (x, t))
    {t r M : ℝ} (hrt : |r| < t) (hM0 : 0 ≤ M)
    (hM_G : ∀ x : ℝ, ∀ ab ∈ unitOpenDisk, ‖G (x + r * ab.1, t + r * ab.2)‖ ≤ M * (1 + x ^ 2))
    (hM_Gxx : ∀ x : ℝ, ∀ ab ∈ unitOpenDisk,
      ‖partialX (partialX G) (x + r * ab.1, t + r * ab.2)‖ ≤ M * (1 + x ^ 2)) :
    schwartzWeightedConvCLM K (weightedDiskAvgWeighted (fun _ ↦ 1) G t r) =
      weightedDiskAvgWeighted (fun _ ↦ 1) (partialX (partialX G)) t r := by
  have hG_cont := hG.continuousOn
  have hGxx_cont := (contDiffOn_partialX (contDiffOn_partialX hG)).continuousOn
  have hmemU := weightedDiskAvgWeighted_memLp (w := fun _ ↦ (1 : ℂ))
    continuous_const hG_cont hrt hM_G
  have hmemUxx := weightedDiskAvgWeighted_memLp (w := fun _ ↦ (1 : ℂ))
    continuous_const hGxx_cont hrt hM_Gxx
  rw [weightedDiskAvgWeighted_eq (fun _ ↦ 1) (partialX (partialX G)),
    toWeightedLineL2_eq_toLp hmemUxx]
  refine Lp.ext ?_
  filter_upwards [schwartzWeightedConvCLM_coeFn_ae K (weightedDiskAvgWeighted (fun _ ↦ 1) G t r),
    hmemUxx.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2]
  have haeU : (weightedDiskAvgWeighted (fun _ ↦ 1) G t r : ℝ → ℂ) =ᵐ[volume]
      fun y ↦ weightedDiskAvgFun (fun _ ↦ 1) G y t r :=
    volume_absolutelyContinuous_halfPlaneWeightMeasure (toWeightedLineL2_coeFn_ae hmemU)
  rw [integral_congr_ae (by filter_upwards [haeU] with y hy; rw [hy])]
  simp only [weightedDiskAvgFun_apply, one_mul]
  have hmul_int : (∫ y : ℝ, K (x - y) * ((Real.pi : ℂ)⁻¹ *
      ∫ ab in unitOpenDisk, G (y + r * ab.1, t + r * ab.2))) =
      (Real.pi : ℂ)⁻¹ * ∫ y : ℝ, ∫ ab in unitOpenDisk,
        K (x - y) * G (y + r * ab.1, t + r * ab.2) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← mul_assoc, mul_comm (K (x - y)) (Real.pi : ℂ)⁻¹, mul_assoc,
      ← integral_const_mul]
  rw [hmul_int]; congr 1
  have hprod_int : Integrable (fun q : ℝ × ℝ × ℝ ↦ K (x - q.1) * G (q.1 + r * q.2.1, t + r * q.2.2))
      (volume.prod (volume.restrict unitOpenDisk)) := by
    have hMK0 := (Classical.choose_spec (norm_schwartz_mul_one_add_sq_pow_four_le K)).1
    set MK := Classical.choose (norm_schwartz_mul_one_add_sq_pow_four_le K)
    have hG_sub : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G (q.1 + r * q.2.1, t + r * q.2.2))
        (univ ×ˢ closedUnitDisk) :=
      hG_cont.comp (by fun_prop) fun _ hq ↦ shift_mem_upperHalfPlane_of_closedUnitDisk hrt hq.2
    have hmeas : AEStronglyMeasurable
        (fun q : ℝ × ℝ × ℝ ↦ K (x - q.1) * G (q.1 + r * q.2.1, t + r * q.2.2))
        (volume.prod (volume.restrict unitOpenDisk)) :=
      (K.continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable.mul
        ((hG_sub.aestronglyMeasurable (MeasurableSet.univ.prod
          isCompact_closedUnitDisk.measurableSet)).mono_measure (by
            rw [← Measure.prod_restrict (μ := volume) (ν := volume)]
            exact Measure.prod_mono Measure.restrict_univ.symm.le
              (Measure.restrict_mono unitOpenDisk_subset_closedUnitDisk le_rfl)))
    have hdom_y : Integrable (fun y : ℝ ↦ ‖K (x - y)‖ * (M * (1 + y ^ 2))) volume := by
      refine ((integrable_inv_one_add_sq.const_mul (16 * MK * (1 + x ^ 2) ^ 4 * M))).mono'
        ((K.continuous.comp (continuous_const.sub continuous_id)).norm.mul
          (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
      have hw_le : (1 + y ^ 2) * halfPlaneWeight y ≤ (1 + y ^ 2)⁻¹ := by
        rw [halfPlaneWeight_apply]; have h1 : 1 ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg y]
        have hp : 0 < 1 + y ^ 2 := by linarith
        calc (1 + y ^ 2) * (1 + y ^ 2)⁻¹ ^ 4
            = ((1 + y ^ 2)⁻¹ * (1 + y ^ 2)⁻¹) * (1 + y ^ 2)⁻¹ := by field_simp [hp.ne']
          _ ≤ (1 * 1) * (1 + y ^ 2)⁻¹ := by gcongr <;> exact inv_le_one_of_one_le₀ h1
          _ = (1 + y ^ 2)⁻¹ := by ring
      calc ‖K (x - y)‖ * (M * (1 + y ^ 2))
          ≤ (16 * MK * (1 + x ^ 2) ^ 4 * halfPlaneWeight y) * (M * (1 + y ^ 2)) :=
            mul_le_mul_of_nonneg_right (norm_schwartz_sub_le K x y) (by positivity)
        _ = 16 * MK * (1 + x ^ 2) ^ 4 * M * ((1 + y ^ 2) * halfPlaneWeight y) := by ring
        _ ≤ 16 * MK * (1 + x ^ 2) ^ 4 * M * (1 + y ^ 2)⁻¹ := by gcongr
    rw [MeasureTheory.integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · simpa [one_mul] using
        (integrableOn_weightedDiskAvgFun (w := fun _ ↦ (1 : ℂ)) continuous_const hG_cont hrt y
          ).const_mul (K (x - y))
    refine (hdom_y.mul_const Real.pi).mono'
      (hmeas.norm.integral_prod_right') (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← volume_real_unitOpenDisk]
    refine (Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)).symm.trans_le
      (MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (by rw [volume_unitOpenDisk]; exact ENNReal.ofReal_lt_top) fun ab hab ↦ ?_)
    rw [norm_norm, norm_mul]; exact mul_le_mul_of_nonneg_left (hM_G y ab hab) (norm_nonneg _)
  rw [integral_integral_swap hprod_int]
  refine setIntegral_congr_fun measurableSet_unitOpenDisk fun ab hab ↦ ?_
  have hshift_eq : (∫ y : ℝ, K (x - y) * G (y + r * ab.1, t + r * ab.2)) =
      ∫ u : ℝ, K ((x + r * ab.1) - u) * G (u, t + r * ab.2) := by
    simpa [add_sub_add_right_eq_sub] using integral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ K ((x + r * ab.1) - u) * G (u, t + r * ab.2)) (r * ab.1)
  rw [hshift_eq]
  exact hband (t + r * ab.2) (mem_upperHalfPlaneSet_iff.mp
    (shift_mem_upperHalfPlane_of_closedUnitDisk (x := x + r * ab.1) hrt
      (unitOpenDisk_subset_closedUnitDisk hab))) (x + r * ab.1)

end DiskAverageFamily

end Papers.arxiv_2609_24614
