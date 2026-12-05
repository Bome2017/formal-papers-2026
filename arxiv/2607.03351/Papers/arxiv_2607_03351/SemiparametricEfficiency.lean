module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Nonparametric
public import Papers.arxiv_2607_03351.Basic
public import Papers.arxiv_2607_03351.EfficientInfluenceFunction
public import Papers.arxiv_2607_03351.SemiparametricPaths
public import Papers.arxiv_2607_03351.TiltedPaths

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Canonical Gradient Bridge on the Bounded Radon–Nikodym Neighborhood

This module bridges the Appendix B efficient influence function theorem of *Outcome-adapted
Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`) to
`PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic`, proving that on the bounded
Radon–Nikodym neighborhood `boundedTiltModel P` the tangent space is `zeroMeanL2 P` and
`autoDMLEstimatingFnLp` is the unique canonical gradient of `autoDMLFunctionalTotal M`.

## Main declarations

- `Papers.arxiv_2607_03351.boundedZeroMeanScores_subset_tangentSet_boundedTiltModel`,
  `Papers.arxiv_2607_03351.semiparametricTangentSpace_boundedTiltModel`: the semiparametric
  tangent space of `boundedTiltModel P` at `P` equals `zeroMeanL2 P`.
- `Papers.arxiv_2607_03351.isCanonicalGradientAt_boundedTiltModel_autoDMLFunctional`:
  `autoDMLEstimatingFnLp` is a canonical gradient (`MeasureTheory.IsCanonicalGradientAt`) of
  `fun Q ↦ toEuclideanOne (autoDMLFunctionalTotal M Q)` at `P` relative to `boundedTiltModel P`.

## Source correspondence

- `\label{thm-eif}` (canonical gradient bridge):
  `boundedZeroMeanScores_subset_tangentSet_boundedTiltModel`,
  `semiparametricTangentSpace_boundedTiltModel`,
  `isCanonicalGradientAt_boundedTiltModel_autoDMLFunctional`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_03351

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology InnerProductSpace

section CanonicalGradientBridge

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

theorem boundedZeroMeanScores_subset_tangentSet_boundedTiltModel {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    boundedZeroMeanScores P ⊆ tangentSet (boundedTiltModel P) P := by
  intro s hs
  have hdqm := tiltedPath_hasModelDQMScoreAt_boundedTiltModel (measurable_boundedScoreRep P s)
    ENNReal.toReal_nonneg (abs_boundedScoreRep_le P s)
    (integral_boundedScoreRep_eq_zero hs) (memLp_boundedScoreRep hs.2)
  rw [toLp_boundedScoreRep hs.2] at hdqm
  exact hdqm.mem_tangentSet

/-- The semiparametric tangent space of `boundedTiltModel P` at `P` is the full zero-mean Hilbert
space `zeroMeanL2 P`. -/
@[simp]
theorem semiparametricTangentSpace_boundedTiltModel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    semiparametricTangentSpace (boundedTiltModel P) P = zeroMeanL2 P := by
  refine le_antisymm (semiparametricTangentSpace_le_zeroMeanL2 (boundedTiltModel P) P) ?_
  calc zeroMeanL2 P
      = (Submodule.span ℝ (boundedZeroMeanScores P)).topologicalClosure :=
          (topologicalClosure_span_boundedZeroMeanScores_eq_zeroMeanL2 P).symm
    _ ≤ (Submodule.span ℝ (tangentSet (boundedTiltModel P) P)).topologicalClosure :=
          Submodule.topologicalClosure_mono
            (Submodule.span_mono (boundedZeroMeanScores_subset_tangentSet_boundedTiltModel P))
    _ = semiparametricTangentSpace (boundedTiltModel P) P :=
          (semiparametricTangentSpace_def _ _).symm

private lemma abs_sub_one_le_one {u : ℝ} (hu : 1 / 2 ≤ u ∧ u ≤ 2) : |u - 1| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [hu.1, hu.2]

private lemma abs_sqrt_sub_one_le_one {u : ℝ} (hu : 1 / 2 ≤ u ∧ u ≤ 2) : |√u - 1| ≤ 1 := by
  have hsq2 : √u ≤ 2 :=
    (Real.sqrt_le_sqrt (by linarith [hu.2])).trans_eq (Real.sqrt_sq (by norm_num))
  rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg u]

private lemma inv_le_two_of_half_le {u : ℝ} (hu : 1 / 2 ≤ u) : u⁻¹ ≤ 2 := by
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith

private lemma abs_inv_sub_one_le_one {u : ℝ} (hu : 1 / 2 ≤ u ∧ u ≤ 2) : |u⁻¹ - 1| ≤ 1 := by
  have h1 : 1 / 2 ≤ u⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ (by linarith [hu.1])]; linarith
  have h2 : u⁻¹ ≤ 2 := inv_le_two_of_half_le hu.1
  rw [abs_le]; constructor <;> linarith

private lemma abs_sq_le_one_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    |u ^ 2| ≤ 1 ∧ (u ^ 2) ^ 2 ≤ u ^ 2 := by
  have h : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  exact ⟨by rwa [abs_of_nonneg (sq_nonneg _)], by nlinarith [sq_nonneg u]⟩

private lemma memLp_sub_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f h : Ω → ℝ}
    (hf : MemLp f 2 P) (hh : MemLp h 2 P) : MemLp (fun x ↦ f x - h x) 2 P := hf.sub hh

private lemma memLp_abs_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 2 P) : MemLp (fun x ↦ |f x|) 2 P := hf.abs

private lemma integrable_mul_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f h : Ω → ℝ}
    (hf : MemLp f 2 P) (hh : MemLp h 2 P) : Integrable (fun x ↦ f x * h x) P :=
  hf.integrable_mul hh

private lemma integrable_add_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f h : Ω → ℝ}
    (hf : Integrable f P) (hh : Integrable h P) : Integrable (fun x ↦ f x + h x) P := hf.add hh

private lemma memLp_comp_fst {P : Measure (𝒳 × ℝ)} {f : 𝒳 → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (marginalX P)) :
    MemLp (fun p : 𝒳 × ℝ ↦ f p.1) 2 P :=
  (memLp_map_measure_iff hfm.aestronglyMeasurable measurable_fst.aemeasurable).mp
    (by rwa [← marginalX_def])

private lemma memLp_tiltedScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {q : Ω → ℝ} (hq_meas : Measurable q) (t : ℝ)
    (hbd : ∀ᵐ x ∂P, 1 / 2 ≤ q x ∧ q x ≤ 2) :
    MemLp (fun x ↦ t⁻¹ * (q x - 1)) 2 P :=
  memLp_two_of_ae_abs_le |t⁻¹| (measurable_const.mul (hq_meas.sub measurable_const))
    (hbd.mono fun _ hx ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sub_one_le_one hx))

private lemma integral_sq_le_four_mul_of_ae_eq_condExp_div {P : Measure (𝒳 × ℝ)}
    {g f D : 𝒳 × ℝ → ℝ} (hg_lp : MemLp g 2 P) (hf_lp : MemLp f 2 P)
    (hD_ge : (fun _ : 𝒳 × ℝ ↦ (1 / 2 : ℝ)) ≤ᵐ[P] D)
    (heq : g =ᵐ[P] fun p ↦ P[f | ‹MeasurableSpace 𝒳›.comap Prod.fst] p / D p) :
    ∫ p : 𝒳 × ℝ, g p ^ 2 ∂P ≤ 4 * ∫ p : 𝒳 × ℝ, f p ^ 2 ∂P := by
  let mX : MeasurableSpace (𝒳 × ℝ) := ‹MeasurableSpace 𝒳›.comap Prod.fst
  have h1 : ∫ p : 𝒳 × ℝ, g p ^ 2 ∂P ≤ 4 * ∫ p : 𝒳 × ℝ, P[f | mX] p ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae hg_lp.integrable_sq
      ((hf_lp.condExp (m := mX) one_le_two).integrable_sq.const_mul 4) ?_
    filter_upwards [heq, hD_ge] with p hp hge
    dsimp only [mX] at hp ⊢
    rw [hp, div_pow, div_le_iff₀ (by positivity)]
    have hD2 : (1 / 4 : ℝ) ≤ D p ^ 2 := by nlinarith
    nlinarith [sq_nonneg (P[f | ‹MeasurableSpace 𝒳›.comap Prod.fst] p), hD2]
  have h2 := integral_norm_condExp_rpow_le (m := mX) (μ := P) (f := f) (p := 2) one_le_two
    (by simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hf_lp.integrable_sq)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs] at h2; linarith

private lemma dqm_rnDeriv_tendsto_l2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {P_path : ℝ → Measure Ω} {g : Lp ℝ 2 P}
    (hg : HasModelDQMScoreAt (boundedTiltModel P) P_path P g) :
    let q : ℝ → Ω → ℝ := fun t x ↦ ((P_path t).rnDeriv P x).toReal
    let s : ℝ → Ω → ℝ := fun t x ↦ t⁻¹ * (q t x - 1)
    Tendsto (fun t : ℝ ↦ ∫ x, (q t x - 1) ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ ∫ x, (s t x - (g : Ω → ℝ) x) ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0) := by
  intro q s
  let r : ℝ → Ω → ℝ := fun t x ↦ t⁻¹ * (√(q t x) - 1) - (1 / 2 : ℝ) * (g : Ω → ℝ) x
  have hmem := (hasModelDQMScoreAt_iff.mp hg).1
  have hq_meas : ∀ t : ℝ, Measurable (q t) :=
    fun t ↦ ((P_path t).measurable_rnDeriv P).ennreal_toReal
  have hq1_meas : ∀ t : ℝ, Measurable fun x ↦ q t x - 1 :=
    fun t ↦ (hq_meas t).sub measurable_const
  have hsqrt_meas : ∀ t : ℝ, Measurable fun x ↦ √(q t x) - 1 := fun t ↦
    (Real.continuous_sqrt.measurable.comp (hq_meas t)).sub measurable_const
  have hq_bd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂P, 1 / 2 ≤ q t x ∧ q t x ≤ 2 :=
    (hmem.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦
      (rnDeriv_bounds_of_mem_boundedTiltModel ht).2
  have hr_l2 : Tendsto (fun t : ℝ ↦ ∫ x, r t x ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0) := by
    refine (hasModelDQMScoreAt_iff.mp hg).2.2.2.congr' ?_
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht_ne
    have : IsProbabilityMeasure (P_path t) := ht.1
    rw [dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
      (rnDeriv_bounds_of_mem_boundedTiltModel ht).1 t g, ← integral_const_mul]
    refine integral_congr_ae (Measure.rnDeriv_self P |>.mono fun x hxP ↦ ?_)
    change P.rnDeriv P x = 1 at hxP; dsimp only [r, q]
    rw [hxP, ENNReal.toReal_one, Real.sqrt_one, mul_one]
    have ht0 : t ≠ 0 := ht_ne; field_simp [ht0]
  have hsqrt_l2 : Tendsto (fun t : ℝ ↦ ∫ x, (√(q t x) - 1) ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have ht2 : Tendsto (fun t : ℝ ↦ 2 * t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t ^ 2).tendsto 0).mono_left
          nhdsWithin_le_nhds
      simpa using ht2.mul (hr_l2.add
        (tendsto_const_nhds (x := (1 / 4 : ℝ) * ∫ x, (g : Ω → ℝ) x ^ 2 ∂P))))
    filter_upwards [hq_bd, self_mem_nhdsWithin] with t hbd ht_ne
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hq_sqrt_int := (memLp_two_of_ae_abs_le 1 (hsqrt_meas t)
      (hbd.mono fun _ ↦ abs_sqrt_sub_one_le_one)).integrable_sq
    have hr_int : Integrable (fun x ↦ r t x ^ 2) P :=
      ((memLp_two_of_ae_abs_le |t⁻¹| ((hsqrt_meas t).const_mul t⁻¹) (hbd.mono fun _ hx ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
          (abs_sqrt_sub_one_le_one hx))).sub ((Lp.memLp g).const_mul (1 / 2 : ℝ))).integrable_sq
    have h_le : ∫ x, (√(q t x) - 1) ^ 2 ∂P ≤
        ∫ x, (2 * t ^ 2 * r t x ^ 2 + (t ^ 2 / 2) * (g : Ω → ℝ) x ^ 2) ∂P := by
      refine integral_mono hq_sqrt_int
        (integrable_add_fn (hr_int.const_mul _) ((Lp.memLp g).integrable_sq.const_mul _))
        fun x ↦ ?_
      have halg : √(q t x) - 1 = t * r t x + t * ((1 / 2 : ℝ) * (g : Ω → ℝ) x) := by
        have ht0 : t ≠ 0 := ht_ne; dsimp only [r]; field_simp [ht0]; ring
      dsimp only; rw [halg]
      nlinarith [sq_nonneg (t * r t x - t * ((1 / 2 : ℝ) * (g : Ω → ℝ) x))]
    rw [integral_add (hr_int.const_mul (2 * t ^ 2))
      ((Lp.memLp g).integrable_sq.const_mul (t ^ 2 / 2)),
      integral_const_mul, integral_const_mul] at h_le
    linarith
  have hq_diff_l2 : Tendsto (fun t : ℝ ↦ ∫ x, (q t x - 1) ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t ↦ 9 * ∫ x, (√(q t x) - 1) ^ 2 ∂P) ?_
      (by simpa using hsqrt_l2.const_mul 9)
    filter_upwards [hq_bd] with t hbd
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← integral_const_mul]
    refine integral_mono_ae
      ((memLp_two_of_ae_abs_le 1 (hq1_meas t) (hbd.mono fun _ ↦
        abs_sub_one_le_one)).integrable_sq)
      ((memLp_two_of_ae_abs_le 1 (hsqrt_meas t)
        (hbd.mono fun _ ↦ abs_sqrt_sub_one_le_one)).integrable_sq.const_mul 9)
      (hbd.mono fun x hx ↦ ?_)
    have hsq2 : √(q t x) ≤ 2 :=
      (Real.sqrt_le_sqrt (by linarith [hx.2])).trans_eq (Real.sqrt_sq (by norm_num))
    have hprod : q t x - 1 = (√(q t x) - 1) * (√(q t x) + 1) := by
      have : √(q t x) ^ 2 = q t x := Real.sq_sqrt (by linarith [hx.1]); linarith
    have hsum9 : (√(q t x) + 1) ^ 2 ≤ 9 := by nlinarith [Real.sqrt_nonneg (q t x)]
    dsimp only; rw [show (q t x - 1) ^ 2 = (√(q t x) - 1) ^ 2 * (√(q t x) + 1) ^ 2 from by
      rw [hprod]; ring]
    nlinarith [sq_nonneg (√(q t x) - 1)]
  refine ⟨hq_diff_l2, ?_⟩
  let B : ℝ → Ω → ℝ := fun t x ↦ (√(q t x) - 1) ^ 2
  have hB_bd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂P, |B t x| ≤ 1 :=
    hq_bd.mono fun _ hbd ↦ hbd.mono fun _ hx ↦
      (abs_sq_le_one_of_abs_le_one (abs_sqrt_sub_one_le_one hx)).1
  have hB_l2 : Tendsto (fun t ↦ ∫ x, B t x ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t ↦ ∫ x, (√(q t x) - 1) ^ 2 ∂P) ?_ hsqrt_l2
    filter_upwards [hq_bd, hB_bd] with t hqbd hbd
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact integral_mono_ae
      ((memLp_two_of_ae_abs_le 1 ((hsqrt_meas t).pow_const 2) hbd).integrable_sq)
      ((memLp_two_of_ae_abs_le 1 (hsqrt_meas t)
        (hqbd.mono fun _ ↦ abs_sqrt_sub_one_le_one)).integrable_sq)
      (hqbd.mono fun _ hx ↦ (abs_sq_le_one_of_abs_le_one (abs_sqrt_sub_one_le_one hx)).2)
  have hprod_lim : Tendsto (fun t ↦ ∫ x, |(g : Ω → ℝ) x ^ 2| * |B t x| ∂P) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_integral_mul_of_ae_bound_of_tendsto_l2 (Lp.memLp g).integrable_sq 1
      (Eventually.of_forall fun t ↦ ((hsqrt_meas t).pow_const 2).aestronglyMeasurable) hB_bd hB_l2
  refine squeeze_zero_norm' (a := fun t ↦
      18 * ∫ x, r t x ^ 2 ∂P + (1 / 2 : ℝ) * ∫ x, |(g : Ω → ℝ) x ^ 2| * |B t x| ∂P) ?_
    (by simpa only [mul_zero, add_zero] using
      (hr_l2.const_mul 18).add (hprod_lim.const_mul (1 / 2)))
  filter_upwards [hq_bd, hB_bd, self_mem_nhdsWithin] with t hbd hBbd ht_ne
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hs_lp : MemLp (s t) 2 P := memLp_tiltedScore (hq_meas t) t hbd
  have hr_lp : MemLp (r t) 2 P :=
    (memLp_two_of_ae_abs_le |t⁻¹| ((hsqrt_meas t).const_mul t⁻¹) (hbd.mono fun _ hx ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sqrt_sub_one_le_one hx))).sub
      ((Lp.memLp g).const_mul (1 / 2 : ℝ))
  have hFB_int : Integrable (fun x ↦ |(g : Ω → ℝ) x ^ 2| * |B t x|) P :=
    (Lp.memLp g).integrable_sq.abs.mul_bdd
      (continuous_abs.measurable.comp ((hsqrt_meas t).pow_const 2)).aestronglyMeasurable
      (hBbd.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have h_le : ∫ x, (s t x - (g : Ω → ℝ) x) ^ 2 ∂P ≤
      ∫ x, (18 * r t x ^ 2 + (1 / 2 : ℝ) * (|(g : Ω → ℝ) x ^ 2| * |B t x|)) ∂P := by
    refine integral_mono_ae (memLp_sub_fn hs_lp (Lp.memLp g)).integrable_sq
      (integrable_add_fn (hr_lp.integrable_sq.const_mul 18) (hFB_int.const_mul (1 / 2)))
      (hbd.mono fun x hx ↦ ?_)
    have hsq2 : √(q t x) ≤ 2 :=
      (Real.sqrt_le_sqrt (by linarith [hx.2])).trans_eq (Real.sqrt_sq (by norm_num))
    have hsum3 : (√(q t x) + 1) ^ 2 ≤ 9 := by nlinarith [Real.sqrt_nonneg (q t x)]
    have hsq : √(q t x) ^ 2 = q t x := Real.sq_sqrt (by linarith [hx.1])
    have hsplit : s t x - (g : Ω → ℝ) x =
        r t x * (√(q t x) + 1) + (1 / 2 : ℝ) * (√(q t x) - 1) * (g : Ω → ℝ) x := by
      have ht0 : t ≠ 0 := ht_ne; dsimp only [s, r]
      rw [show q t x - 1 = (√(q t x) - 1) * (√(q t x) + 1) by linarith]; field_simp [ht0]; ring
    have h2ab : (s t x - (g : Ω → ℝ) x) ^ 2 ≤ 2 * r t x ^ 2 * (√(q t x) + 1) ^ 2 +
        (1 / 2 : ℝ) * (g x ^ 2 * (√(q t x) - 1) ^ 2) := by
      have h0 := sq_nonneg (r t x * (√(q t x) + 1) - (1 / 2 : ℝ) * (√(q t x) - 1) * g x)
      rw [hsplit]; nlinarith
    dsimp only [B]; rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (r t x)]
  rwa [integral_add (hr_lp.integrable_sq.const_mul 18) (hFB_int.const_mul (1 / 2 : ℝ)),
    integral_const_mul, integral_const_mul] at h_le

private def regressionFnTotal (Q : Measure (𝒳 × ℝ)) (x : 𝒳) : ℝ := by
  classical exact if h : IsFiniteMeasure Q then @regressionFn _ _ Q h x else 0

private lemma regressionFnTotal_eq (Q : Measure (𝒳 × ℝ)) [hQ : IsFiniteMeasure Q] :
    regressionFnTotal Q = regressionFn Q := by
  classical ext x; exact dite_eq_left hQ

private lemma boundedTilt_M_props {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P Q : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P ∈ l2OutcomeModel 𝒳) (hcalP : boundedTiltModel P ⊆ calP)
    (hQ : Q ∈ boundedTiltModel P) :
    MemLp (regressionFn Q) 2 (marginalX P) ∧
      MemLp (fun p : 𝒳 × ℝ ↦ M (regressionFn Q) p.1) 2 P ∧
      M (regressionFn Q - regressionFn P) =ᵐ[marginalX P]
        fun x ↦ M (regressionFn Q) x - M (regressionFn P) x := by
  have hP_cal : P ∈ calP := hcalP (self_mem_boundedTiltModel P)
  have hγQ_lp : MemLp (regressionFn Q) 2 (marginalX P) := memLp_regressionFn_of_le_two_smul
    (le_two_smul_of_half_smul_le hQ.2.1) (boundedTiltModel_subset_l2OutcomeModel hP hQ).2
  have hMQ_lp := memLp_comp_fst (hM.measurable_map _ (measurable_regressionFn Q))
    (hM.memLp_apply hP_cal (measurable_regressionFn Q) hγQ_lp)
  have hlin := hM.linear_ae hP_cal (measurable_regressionFn Q) hγQ_lp
    (measurable_regressionFn P) (memLp_regressionFn hP.2) 1 (-1)
  rw [show (1 : ℝ) • regressionFn Q + (-1 : ℝ) • regressionFn P =
    regressionFn Q - regressionFn P from by ext x; simp [sub_eq_add_neg]] at hlin
  refine ⟨hγQ_lp, hMQ_lp, hlin.mono fun x hx ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_mul] at hx; linarith

private lemma boundedTilt_M_diff_sq_le {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P Q : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P ∈ l2OutcomeModel 𝒳) (hcalP : boundedTiltModel P ⊆ calP)
    (hQ : Q ∈ boundedTiltModel P) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ ν : 𝒳 → ℝ, Measurable ν → MemLp ν 2 (marginalX P) →
      MemLp (M ν) 2 (marginalX P) ∧
        ∫ x : 𝒳, M ν x ^ 2 ∂(marginalX P) ≤ κ * ∫ x : 𝒳, ν x ^ 2 ∂(marginalX P))
    (hbd : ∀ᵐ p : 𝒳 × ℝ ∂P, 1 / 2 ≤ (Q.rnDeriv P p).toReal ∧ (Q.rnDeriv P p).toReal ≤ 2) :
    ∫ p : 𝒳 × ℝ, (M (regressionFnTotal Q) p.1 - M (regressionFn P) p.1) ^ 2 ∂P ≤
      4 * κ * ∫ p : 𝒳 × ℝ, |(p.2 - regressionFn P p.1) ^ 2| *
        |((Q.rnDeriv P p).toReal - 1) ^ 2| ∂P := by
  obtain ⟨hγQ_lp, _, hlin⟩ := boundedTilt_M_props M hP hcalP hQ
  have hγP_lp := memLp_comp_fst (measurable_regressionFn P) (memLp_regressionFn hP.2)
  rw [regressionFnTotal_eq Q]
  have hlin_sq : ∫ p : 𝒳 × ℝ, (M (regressionFn Q) p.1 - M (regressionFn P) p.1) ^ 2 ∂P =
      ∫ p : 𝒳 × ℝ, M (regressionFn Q - regressionFn P) p.1 ^ 2 ∂P :=
    integral_congr_ae ((ae_of_ae_map measurable_fst.aemeasurable hlin).mono fun _ hp ↦ by
      dsimp only at hp ⊢; rw [← hp])
  have hmap : ∀ {f : 𝒳 → ℝ}, Measurable f →
      ∫ p : 𝒳 × ℝ, f p.1 ^ 2 ∂P = ∫ x : 𝒳, f x ^ 2 ∂(marginalX P) := fun hf ↦ by
    rw [marginalX_def]
    exact (integral_map measurable_fst.aemeasurable
      (hf.pow_const 2).aestronglyMeasurable).symm
  have hmsq := (hκ _ ((measurable_regressionFn Q).sub (measurable_regressionFn P))
    (hγQ_lp.sub (memLp_regressionFn hP.2))).2
  obtain ⟨hge_half, _, hdiff⟩ := condExp_snd_boundedTilt_ae_eq hP hQ
  have hq1_lp : MemLp (fun p : 𝒳 × ℝ ↦
      (p.2 - regressionFn P p.1) * ((Q.rnDeriv P p).toReal - 1)) 2 P :=
    memLp_ae_bdd_mul 1 (memLp_sub_fn hP.2 hγP_lp) ((Q.measurable_rnDeriv P).ennreal_toReal.sub
      measurable_const) (hbd.mono fun _ ↦ abs_sub_one_le_one)
  have hdiff_le := integral_sq_le_four_mul_of_ae_eq_condExp_div
    (memLp_sub_fn (memLp_comp_fst (measurable_regressionFn Q) hγQ_lp) hγP_lp) hq1_lp hge_half
    (hdiff.mono fun _ hp ↦ hp)
  rw [show ∫ p : 𝒳 × ℝ, ((p.2 - regressionFn P p.1) * ((Q.rnDeriv P p).toReal - 1)) ^ 2 ∂P =
      ∫ p : 𝒳 × ℝ, |(p.2 - regressionFn P p.1) ^ 2| * |((Q.rnDeriv P p).toReal - 1) ^ 2| ∂P from
    integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      ring)] at hdiff_le
  calc ∫ p : 𝒳 × ℝ, (M (regressionFn Q) p.1 - M (regressionFn P) p.1) ^ 2 ∂P
      = ∫ x : 𝒳, M (regressionFn Q - regressionFn P) x ^ 2 ∂(marginalX P) :=
          hlin_sq.trans (hmap (hM.measurable_map _
            ((measurable_regressionFn Q).sub (measurable_regressionFn P))))
    _ ≤ κ * ∫ p : 𝒳 × ℝ, (regressionFn Q p.1 - regressionFn P p.1) ^ 2 ∂P := by
          rw [← hmap ((measurable_regressionFn Q).sub (measurable_regressionFn P))] at hmsq
          exact hmsq
    _ ≤ 4 * κ * ∫ p : 𝒳 × ℝ, |(p.2 - regressionFn P p.1) ^ 2| *
          |((Q.rnDeriv P p).toReal - 1) ^ 2| ∂P := by
        nlinarith [mul_le_mul_of_nonneg_left hdiff_le hκ0]

private lemma boundedTilt_m_term_tendsto {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hP : P ∈ l2OutcomeModel 𝒳) (hcalP : boundedTiltModel P ⊆ calP)
    {P_path : ℝ → Measure (𝒳 × ℝ)} {g : Lp ℝ 2 P}
    (hg : HasModelDQMScoreAt (boundedTiltModel P) P_path P g) :
    let q : ℝ → 𝒳 × ℝ → ℝ := fun t x ↦ ((P_path t).rnDeriv P x).toReal
    let s : ℝ → 𝒳 × ℝ → ℝ := fun t x ↦ t⁻¹ * (q t x - 1)
    Tendsto (fun t : ℝ ↦ ∫ p : 𝒳 × ℝ, s t p * M (regressionFnTotal (P_path t)) p.1 ∂P)
      (𝓝[≠] 0) (𝓝 (∫ p : 𝒳 × ℝ, (g : 𝒳 × ℝ → ℝ) p * M (regressionFn P) p.1 ∂P)) := by
  intro q s
  have hP_cal : P ∈ calP := hcalP (self_mem_boundedTiltModel P)
  obtain ⟨κ, hκ0, hκ⟩ := hM.exists_msq_bound P hP_cal
  obtain ⟨hq_diff_l2, hs_diff_l2⟩ := dqm_rnDeriv_tendsto_l2 hg
  have hmem := (hasModelDQMScoreAt_iff.mp hg).1
  have hq_meas : ∀ t : ℝ, Measurable (q t) :=
    fun t ↦ ((P_path t).measurable_rnDeriv P).ennreal_toReal
  have hq1_meas : ∀ t : ℝ, Measurable fun x ↦ q t x - 1 :=
    fun t ↦ (hq_meas t).sub measurable_const
  have hq_bd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂P, 1 / 2 ≤ q t x ∧ q t x ≤ 2 :=
    (hmem.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦
      (rnDeriv_bounds_of_mem_boundedTiltModel ht).2
  have hγP_lp := memLp_comp_fst (measurable_regressionFn P) (memLp_regressionFn hP.2)
  have hMP_lp := memLp_comp_fst (hM.measurable_map _ (measurable_regressionFn P))
    (hM.memLp_apply hP_cal (measurable_regressionFn P) (memLp_regressionFn hP.2))
  have hres_q_lim : Tendsto (fun t ↦
      ∫ p : 𝒳 × ℝ, |(p.2 - regressionFn P p.1) ^ 2| * |(q t p - 1) ^ 2| ∂P)
      (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_integral_mul_of_ae_bound_of_tendsto_l2 (hP.2.sub hγP_lp).integrable_sq 1
      (Eventually.of_forall fun t ↦ ((hq1_meas t).pow_const 2).aestronglyMeasurable)
      (hq_bd.mono fun _ hbd ↦ hbd.mono fun _ hx ↦
        (abs_sq_le_one_of_abs_le_one (abs_sub_one_le_one hx)).1) ?_
    refine squeeze_zero_norm' (a := fun t ↦ ∫ p, (q t p - 1) ^ 2 ∂P) ?_ hq_diff_l2
    filter_upwards [hq_bd] with t hbd
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact integral_mono_ae
      ((memLp_two_of_ae_abs_le 1 ((hq1_meas t).pow_const 2) (hbd.mono fun _ hx ↦
        (abs_sq_le_one_of_abs_le_one (abs_sub_one_le_one hx)).1)).integrable_sq)
      ((memLp_two_of_ae_abs_le 1 (hq1_meas t)
        (hbd.mono fun _ ↦ abs_sub_one_le_one)).integrable_sq)
      (hbd.mono fun _ hx ↦ (abs_sq_le_one_of_abs_le_one (abs_sub_one_le_one hx)).2)
  have hMdiff_l2 : Tendsto (fun t : ℝ ↦
      ∫ p : 𝒳 × ℝ, (M (regressionFnTotal (P_path t)) p.1 - M (regressionFn P) p.1) ^ 2 ∂P)
      (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t ↦ 4 * κ *
        ∫ p : 𝒳 × ℝ, |(p.2 - regressionFn P p.1) ^ 2| * |(q t p - 1) ^ 2| ∂P) ?_
      (by simpa using hres_q_lim.const_mul (4 * κ))
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, hq_bd] with t ht hbd
    have : IsProbabilityMeasure (P_path t) := ht.1
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact boundedTilt_M_diff_sq_le M hP hcalP ht hκ0 hκ hbd
  rw [← tendsto_sub_nhds_zero_iff]
  let C1 : ℝ := √(∫ p, (g : 𝒳 × ℝ → ℝ) p ^ 2 ∂P) + 1
  let C2 : ℝ := √(∫ p : 𝒳 × ℝ, M (regressionFn P) p.1 ^ 2 ∂P)
  have hsqrt_s : Tendsto (fun t ↦ √(∫ p : 𝒳 × ℝ, (s t p - (g : 𝒳 × ℝ → ℝ) p) ^ 2 ∂P))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hs_diff_l2
  refine squeeze_zero_norm' (a := fun t ↦
      C1 * √(∫ p : 𝒳 × ℝ,
        (M (regressionFnTotal (P_path t)) p.1 - M (regressionFn P) p.1) ^ 2 ∂P) +
      √(∫ p : 𝒳 × ℝ, (s t p - (g : 𝒳 × ℝ → ℝ) p) ^ 2 ∂P) * C2) ?_ (by
        have hsqrt_M : Tendsto (fun t ↦ √(∫ p : 𝒳 × ℝ,
            (M (regressionFnTotal (P_path t)) p.1 - M (regressionFn P) p.1) ^ 2 ∂P))
            (𝓝[≠] 0) (𝓝 0) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hMdiff_l2
        simpa only [mul_zero, zero_mul, add_zero] using
          (hsqrt_M.const_mul C1).add (hsqrt_s.mul_const C2))
  filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, hq_bd,
    hsqrt_s.eventually (gt_mem_nhds zero_lt_one)] with t ht hbd hs1
  have hprob_t : IsProbabilityMeasure (P_path t) := ht.1
  obtain ⟨_, hMt_lp, _⟩ := boundedTilt_M_props M hP hcalP ht
  have hs_lp : MemLp (s t) 2 P := memLp_tiltedScore (hq_meas t) t hbd
  rw [regressionFnTotal_eq (P_path t), Real.norm_eq_abs]
  have hsplit : ∫ p : 𝒳 × ℝ, s t p * M (regressionFn (P_path t)) p.1 ∂P -
      ∫ p : 𝒳 × ℝ, (g : 𝒳 × ℝ → ℝ) p * M (regressionFn P) p.1 ∂P =
      ∫ p : 𝒳 × ℝ, s t p * (M (regressionFn (P_path t)) p.1 - M (regressionFn P) p.1) ∂P +
        ∫ p : 𝒳 × ℝ, (s t p - (g : 𝒳 × ℝ → ℝ) p) * M (regressionFn P) p.1 ∂P := by
    rw [← integral_sub (integrable_mul_fn hs_lp hMt_lp) (integrable_mul_fn (Lp.memLp g) hMP_lp),
      ← integral_add (integrable_mul_fn hs_lp (memLp_sub_fn hMt_lp hMP_lp))
        (integrable_mul_fn (memLp_sub_fn hs_lp (Lp.memLp g)) hMP_lp)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hcs1 := abs_integral_mul_le_sqrt_mul_sqrt hs_lp (memLp_sub_fn hMt_lp hMP_lp)
  have hcs2 := abs_integral_mul_le_sqrt_mul_sqrt (memLp_sub_fn hs_lp (Lp.memLp g)) hMP_lp
  have hst_norm : √(∫ p : 𝒳 × ℝ, s t p ^ 2 ∂P) ≤ C1 := by
    rw [← norm_eq_sqrt_integral_sq hs_lp]
    have hnd : ‖hs_lp.toLp (s t) - g‖ ≤ 1 := by
      have heq : (fun a ↦ ((hs_lp.toLp (s t) - g : Lp ℝ 2 P) : 𝒳 × ℝ → ℝ) a ^ 2) =ᵐ[P]
          fun p ↦ (s t p - (g : 𝒳 × ℝ → ℝ) p) ^ 2 := by
        filter_upwards [Lp.coeFn_sub (hs_lp.toLp (s t)) g, hs_lp.coeFn_toLp] with p h1 h2
        rw [h1]; dsimp only [Pi.sub_apply]; rw [h2]
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_integral_sq, integral_congr_ae heq]
      exact hs1.le
    have hng : ‖g‖ = √(∫ p : 𝒳 × ℝ, (g : 𝒳 × ℝ → ℝ) p ^ 2 ∂P) := by
      rw [← norm_sq_eq_integral_sq, Real.sqrt_sq (norm_nonneg _)]
    linarith [norm_add_le (hs_lp.toLp (s t) - g) g,
      show ‖hs_lp.toLp (s t) - g + g‖ = ‖hs_lp.toLp (s t)‖ from by rw [sub_add_cancel]]
  rw [hsplit]; refine (abs_add_le _ _).trans ((add_le_add hcs1 hcs2).trans ?_); gcongr

private lemma boundedTilt_riesz_term_tendsto {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hP : P ∈ l2OutcomeModel 𝒳) (hcalP : boundedTiltModel P ⊆ calP)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M (hcalP (self_mem_boundedTiltModel P)) inferInstance p.1 *
        (p.2 - regressionFn P p.1)) 2 P)
    {P_path : ℝ → Measure (𝒳 × ℝ)} {g : Lp ℝ 2 P}
    (hg : HasModelDQMScoreAt (boundedTiltModel P) P_path P g) :
    Tendsto (fun t : ℝ ↦
        t⁻¹ * (∫ p : 𝒳 × ℝ, M (regressionFnTotal (P_path t)) p.1 ∂P -
          ∫ p : 𝒳 × ℝ, M (regressionFn P) p.1 ∂P))
      (𝓝[≠] 0)
      (𝓝 (∫ p : 𝒳 × ℝ, rieszRep M (hcalP (self_mem_boundedTiltModel P)) inferInstance p.1 *
        (p.2 - regressionFn P p.1) * (g : 𝒳 × ℝ → ℝ) p ∂P)) := by
  let q : ℝ → 𝒳 × ℝ → ℝ := fun t x ↦ ((P_path t).rnDeriv P x).toReal
  let s : ℝ → 𝒳 × ℝ → ℝ := fun t x ↦ t⁻¹ * (q t x - 1)
  let D : ℝ → 𝒳 × ℝ → ℝ := fun t ↦ P[q t | ‹MeasurableSpace 𝒳›.comap Prod.fst]
  have hP_cal : P ∈ calP := hcalP (self_mem_boundedTiltModel P)
  let α := rieszRep M hP_cal inferInstance
  have hprod' : MemLp (fun p : 𝒳 × ℝ ↦ α p.1 * (p.2 - regressionFn P p.1)) 2 P := hprod
  obtain ⟨hq_diff_l2, hs_diff_l2⟩ := dqm_rnDeriv_tendsto_l2 hg
  have hmem := (hasModelDQMScoreAt_iff.mp hg).1
  have hq_meas : ∀ t : ℝ, Measurable (q t) :=
    fun t ↦ ((P_path t).measurable_rnDeriv P).ennreal_toReal
  have hs_meas : ∀ t : ℝ, Measurable (s t) :=
    fun t ↦ measurable_const.mul ((hq_meas t).sub measurable_const)
  have hD_meas : ∀ t : ℝ, Measurable (D t) := fun t ↦
    ((stronglyMeasurable_condExp (f := q t) (m := ‹MeasurableSpace 𝒳›.comap Prod.fst)
      (μ := P)).mono measurable_fst.comap_le).measurable
  have hq_bd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂P, 1 / 2 ≤ q t x ∧ q t x ≤ 2 :=
    (hmem.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦
      (rnDeriv_bounds_of_mem_boundedTiltModel ht).2
  have hD_bd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ p ∂P, 1 / 2 ≤ D t p ∧ D t p ≤ 2 :=
    (hmem.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦
      let ⟨h1, h2, _⟩ := condExp_snd_boundedTilt_ae_eq hP ht; h1.and h2
  have hI_lhs_of : ∀ {t}, (∀ᵐ x ∂P, 1 / 2 ≤ q t x ∧ q t x ≤ 2) →
      (∀ᵐ p ∂P, 1 / 2 ≤ D t p ∧ D t p ≤ 2) →
      Integrable (fun p : 𝒳 × ℝ ↦ α p.1 * (p.2 - regressionFn P p.1) * s t p * (D t p)⁻¹) P := by
    intro t hbd hDbd
    refine ((hprod'.integrable one_le_two).mul_bdd (c := |t⁻¹| * 2)
      ((hs_meas t).mul (hD_meas t).inv).aestronglyMeasurable ?_).congr
      (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply, Pi.inv_apply]; ring)
    filter_upwards [hbd, hDbd] with p hp hDp
    dsimp only [Pi.mul_apply, Pi.inv_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (show 0 < D t p by linarith [hDp.1])]
    refine mul_le_mul ?_ (inv_le_two_of_half_le hDp.1)
      (inv_nonneg.mpr (by linarith [hDp.1])) (abs_nonneg _)
    dsimp only [s]; rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sub_one_le_one hp)
  have h_rew : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t⁻¹ * (∫ p : 𝒳 × ℝ, M (regressionFnTotal (P_path t)) p.1 ∂P -
        ∫ p : 𝒳 × ℝ, M (regressionFn P) p.1 ∂P) =
      ∫ p : 𝒳 × ℝ, α p.1 * (p.2 - regressionFn P p.1) * s t p * (D t p)⁻¹ ∂P := by
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, hq_bd, hD_bd] with t ht hbd hDbd
    have hprob_t : IsProbabilityMeasure (P_path t) := ht.1
    obtain ⟨hγt_lp, hMt_lp, hlin⟩ := boundedTilt_M_props M hP hcalP ht
    have hMP_int := (memLp_comp_fst (hM.measurable_map _ (measurable_regressionFn P))
      (hM.memLp_apply hP_cal (measurable_regressionFn P) (memLp_regressionFn hP.2))).integrable
      one_le_two
    have hsub_int : ∫ p : 𝒳 × ℝ, M (regressionFn (P_path t)) p.1 ∂P -
        ∫ p : 𝒳 × ℝ, M (regressionFn P) p.1 ∂P =
        ∫ p : 𝒳 × ℝ, M (regressionFn (P_path t) - regressionFn P) p.1 ∂P := by
      rw [← integral_sub (hMt_lp.integrable one_le_two) hMP_int]
      exact integral_congr_ae
        ((ae_of_ae_map measurable_fst.aemeasurable hlin).mono fun _ hp ↦ hp.symm)
    rw [regressionFnTotal_eq (P_path t), hsub_int, rieszRep_spec M hP_cal inferInstance
      ((measurable_regressionFn (P_path t)).sub (measurable_regressionFn P))
      (hγt_lp.sub (memLp_regressionFn hP.2)), ← integral_const_mul]
    obtain ⟨_, _, hdiff⟩ := condExp_snd_boundedTilt_ae_eq hP ht
    have hs_res_int : Integrable (fun x : 𝒳 × ℝ ↦ (x.2 - regressionFn P x.1) * s t x) P :=
      ((hP.2.sub (memLp_comp_fst (measurable_regressionFn P)
        (memLp_regressionFn hP.2))).integrable one_le_two).mul_bdd
        (hs_meas t).aestronglyMeasurable (hbd.mono fun _ hx ↦ by
          rw [Real.norm_eq_abs]; dsimp only [s]; rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_sub_one_le_one hx))
    have hce_s : P[fun x : 𝒳 × ℝ ↦ (x.2 - regressionFn P x.1) * s t x |
        ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
        fun p ↦ t⁻¹ * P[fun x ↦ (x.2 - regressionFn P x.1) * (q t x - 1) |
          ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by
      rw [show (fun x : 𝒳 × ℝ ↦ (x.2 - regressionFn P x.1) * s t x) =
          t⁻¹ • fun x ↦ (x.2 - regressionFn P x.1) * (q t x - 1) from by
        ext x; simp [Pi.smul_apply, smul_eq_mul, s]; ring]
      exact (condExp_smul t⁻¹ _ _).mono fun p hp ↦ hp.trans (smul_eq_mul _ _)
    have hα_sm : StronglyMeasurable[‹MeasurableSpace 𝒳›.comap Prod.fst]
        (fun p : 𝒳 × ℝ ↦ α p.1 * (D t p)⁻¹) :=
      ((measurable_rieszRep M hP_cal inferInstance).stronglyMeasurable.comp_measurable
        (comap_measurable Prod.fst)).mul
        ((stronglyMeasurable_condExp (f := q t) (m := ‹MeasurableSpace 𝒳›.comap Prod.fst)
          (μ := P)).measurable.inv.stronglyMeasurable)
    have hpull := condExp_mul_of_stronglyMeasurable_left hα_sm
      ((hI_lhs_of hbd hDbd).congr (ae_of_all _ fun p ↦ by dsimp only [Pi.mul_apply]; ring))
      hs_res_int
    calc ∫ p : 𝒳 × ℝ, t⁻¹ * (α p.1 * (regressionFn (P_path t) - regressionFn P) p.1) ∂P
        = ∫ p : 𝒳 × ℝ, (α p.1 * (D t p)⁻¹) * P[fun x ↦ (x.2 - regressionFn P x.1) * s t x |
            ‹MeasurableSpace 𝒳›.comap Prod.fst] p ∂P := integral_congr_ae (by
              filter_upwards [hdiff, hce_s] with p hp1 hp2
              dsimp only [Pi.sub_apply] at hp1 ⊢; rw [hp1, hp2]; dsimp only [D]; ring)
      _ = ∫ p : 𝒳 × ℝ, α p.1 * (p.2 - regressionFn P p.1) * s t p * (D t p)⁻¹ ∂P := by
          rw [integral_congr_ae (hpull.mono fun _ hp ↦ by
            dsimp only [Pi.mul_apply] at hp; exact hp.symm),
            integral_condExp measurable_fst.comap_le]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  refine (tendsto_congr' h_rew).mpr ?_; rw [← tendsto_sub_nhds_zero_iff]
  let B : ℝ → 𝒳 × ℝ → ℝ := fun t p ↦ (D t p)⁻¹ - 1
  have hB_bd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ p ∂P, |B t p| ≤ 1 :=
    hD_bd.mono fun _ hDbd ↦ hDbd.mono fun _ ↦ abs_inv_sub_one_le_one
  have hB_l2 : Tendsto (fun t ↦ ∫ p, B t p ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t ↦ 4 * ∫ p, (q t p - 1) ^ 2 ∂P) ?_
      (by simpa using hq_diff_l2.const_mul 4)
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, hq_bd, hD_bd] with t _ hbd hDbd
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hce_1q : B t =ᵐ[P] fun p ↦
        P[fun x : 𝒳 × ℝ ↦ 1 - q t x | ‹MeasurableSpace 𝒳›.comap Prod.fst] p / D t p := by
      have hmX : ‹MeasurableSpace 𝒳›.comap (Prod.fst : 𝒳 × ℝ → 𝒳) ≤
          (inferInstance : MeasurableSpace (𝒳 × ℝ)) := measurable_fst.comap_le
      have hq_int := (memLp_two_of_ae_abs_le 2 (hq_meas t) (hbd.mono fun _ hx ↦ by
        rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2)).integrable one_le_two
      filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hq_int
        (‹MeasurableSpace 𝒳›.comap Prod.fst), hDbd] with p hp hDp
      have hDpos : P[q t | ‹MeasurableSpace 𝒳›.comap Prod.fst] p ≠ 0 := by
        change D t p ≠ 0; linarith [hDp.1]
      dsimp only [B, D] at hp ⊢
      rw [show (fun x : 𝒳 × ℝ ↦ 1 - q t x) = (fun _ ↦ (1 : ℝ)) - q t from rfl, hp]
      simp only [Pi.sub_apply, condExp_const hmX]; field_simp [hDpos]
    have hle := integral_sq_le_four_mul_of_ae_eq_condExp_div (g := B t) (f := fun x ↦ 1 - q t x)
      (memLp_two_of_ae_abs_le 1 ((hD_meas t).inv.sub measurable_const)
        (hDbd.mono fun _ ↦ abs_inv_sub_one_le_one))
      (memLp_two_of_ae_abs_le 1 (measurable_const.sub (hq_meas t))
        (hbd.mono fun _ hx ↦ by rw [← neg_sub, abs_neg]; exact abs_sub_one_le_one hx))
      (hDbd.mono fun _ hx ↦ hx.1) hce_1q
    rwa [show ∫ p, (1 - q t p) ^ 2 ∂P = ∫ p, (q t p - 1) ^ 2 ∂P from
      integral_congr_ae (ae_of_all _ fun _ ↦ by ring)] at hle
  have hFg_int := integrable_mul_fn hprod' (Lp.memLp g)
  have ht2_lim : Tendsto (fun t ↦
      ∫ p, |α p.1 * (p.2 - regressionFn P p.1) * (g : 𝒳 × ℝ → ℝ) p| * |B t p| ∂P)
      (𝓝[≠] 0) (𝓝 0) :=
    tendsto_integral_mul_of_ae_bound_of_tendsto_l2 hFg_int 1
      (Eventually.of_forall fun t ↦ ((hD_meas t).inv.sub measurable_const).aestronglyMeasurable)
      hB_bd hB_l2
  refine squeeze_zero_norm' (a := fun t ↦
      2 * √(∫ p : 𝒳 × ℝ, (α p.1 * (p.2 - regressionFn P p.1)) ^ 2 ∂P) *
        √(∫ p : 𝒳 × ℝ, (s t p - (g : 𝒳 × ℝ → ℝ) p) ^ 2 ∂P) +
      ∫ p, |α p.1 * (p.2 - regressionFn P p.1) * (g : 𝒳 × ℝ → ℝ) p| * |B t p| ∂P) ?_ (by
        have ht1_lim : Tendsto (fun t ↦
            2 * √(∫ p : 𝒳 × ℝ, (α p.1 * (p.2 - regressionFn P p.1)) ^ 2 ∂P) *
              √(∫ p : 𝒳 × ℝ, (s t p - (g : 𝒳 × ℝ → ℝ) p) ^ 2 ∂P)) (𝓝[≠] 0) (𝓝 0) := by
          simpa [Function.comp_def] using ((Real.continuous_sqrt.tendsto 0).comp
            hs_diff_l2).const_mul (2 * √(∫ p, (α p.1 * (p.2 - regressionFn P p.1)) ^ 2 ∂P))
        simpa only [add_zero] using ht1_lim.add ht2_lim)
  filter_upwards [hq_bd, hD_bd] with t hbd hDbd
  rw [Real.norm_eq_abs]
  have hs_lp : MemLp (s t) 2 P := memLp_tiltedScore (hq_meas t) t hbd
  have hDinv_bd : ∀ᵐ p ∂P, |(D t p)⁻¹| ≤ 2 := hDbd.mono fun _ hp ↦ by
    rw [abs_inv, abs_of_pos (by linarith [hp.1])]; exact inv_le_two_of_half_le hp.1
  have hI_t1 : Integrable (fun p : 𝒳 × ℝ ↦
      α p.1 * (p.2 - regressionFn P p.1) * (s t p - (g : 𝒳 × ℝ → ℝ) p) * (D t p)⁻¹) P :=
    (integrable_mul_fn hprod' (memLp_sub_fn hs_lp (Lp.memLp g))).mul_bdd
      (hD_meas t).inv.aestronglyMeasurable (hDinv_bd.mono fun _ hp ↦ by rwa [Real.norm_eq_abs])
  have hI_t2 : Integrable (fun p : 𝒳 × ℝ ↦
      α p.1 * (p.2 - regressionFn P p.1) * (g : 𝒳 × ℝ → ℝ) p * B t p) P :=
    hFg_int.mul_bdd ((hD_meas t).inv.sub measurable_const).aestronglyMeasurable
      (hDbd.mono fun _ hp ↦ by rw [Real.norm_eq_abs]; exact abs_inv_sub_one_le_one hp)
  have hsplit : ∫ p, α p.1 * (p.2 - regressionFn P p.1) * s t p * (D t p)⁻¹ ∂P -
      ∫ p, α p.1 * (p.2 - regressionFn P p.1) * (g : 𝒳 × ℝ → ℝ) p ∂P =
      ∫ p, α p.1 * (p.2 - regressionFn P p.1) * (s t p - (g : 𝒳 × ℝ → ℝ) p) * (D t p)⁻¹ ∂P +
        ∫ p, α p.1 * (p.2 - regressionFn P p.1) * (g : 𝒳 × ℝ → ℝ) p * B t p ∂P := by
    rw [← integral_sub (hI_lhs_of hbd hDbd) hFg_int, ← integral_add hI_t1 hI_t2]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [B]; ring)
  have hbd1 : |∫ p, α p.1 * (p.2 - regressionFn P p.1) *
      (s t p - (g : 𝒳 × ℝ → ℝ) p) * (D t p)⁻¹ ∂P| ≤
      2 * √(∫ p, (α p.1 * (p.2 - regressionFn P p.1)) ^ 2 ∂P) *
        √(∫ p, (s t p - (g : 𝒳 × ℝ → ℝ) p) ^ 2 ∂P) := by
    let ap := memLp_abs_fn hprod'
    let asg := memLp_abs_fn (memLp_sub_fn hs_lp (Lp.memLp g))
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt ap asg
    simp only [sq_abs] at hcs
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at hcs
    have h_mono := integral_mono_ae hI_t1.abs ((integrable_mul_fn ap asg).const_mul 2)
      (hDinv_bd.mono fun p hD1 ↦ by
        dsimp only; rw [abs_mul, abs_mul]
        nlinarith [mul_nonneg (abs_nonneg (α p.1 * (p.2 - regressionFn P p.1)))
          (abs_nonneg (s t p - (g : 𝒳 × ℝ → ℝ) p))])
    rw [integral_const_mul] at h_mono
    exact abs_integral_le_integral_abs.trans (h_mono.trans (by nlinarith))
  rw [hsplit]; refine (abs_add_le _ _).trans (add_le_add hbd1 ?_)
  exact abs_integral_le_integral_abs.trans_eq
    (integral_congr_ae (ae_of_all _ fun _ ↦ abs_mul _ _))

private lemma hasPathwiseDerivativeAt_boundedTiltModel_aux {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hP : P ∈ l2OutcomeModel 𝒳) (hcalP : boundedTiltModel P ⊆ calP)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M (hcalP (self_mem_boundedTiltModel P)) inferInstance p.1 *
        (p.2 - regressionFn P p.1)) 2 P) :
    HasPathwiseDerivativeAt (boundedTiltModel P) (autoDMLFunctionalTotal M) P
      ((innerSL ℝ (autoDMLEstimatingFnLp M (hcalP (self_mem_boundedTiltModel P)) hP hprod)).comp
        (semiparametricTangentSpace (boundedTiltModel P) P).subtypeL) := by
  have hP_cal : P ∈ calP := hcalP (self_mem_boundedTiltModel P)
  let φ := autoDMLEstimatingFnLp M hP_cal hP hprod
  rw [hasPathwiseDerivativeAt_iff]
  intro P_path g hg
  let q : ℝ → 𝒳 × ℝ → ℝ := fun t x ↦ ((P_path t).rnDeriv P x).toReal
  let s : ℝ → 𝒳 × ℝ → ℝ := fun t x ↦ t⁻¹ * (q t x - 1)
  have hmem := (hasModelDQMScoreAt_iff.mp hg).1
  have hq_bd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂P, 1 / 2 ≤ q t x ∧ q t x ≤ 2 :=
    (hmem.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦
      (rnDeriv_bounds_of_mem_boundedTiltModel ht).2
  have h_split : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t⁻¹ • (autoDMLFunctionalTotal M (P_path t) - autoDMLFunctionalTotal M P) =
        t⁻¹ * (∫ p : 𝒳 × ℝ, M (regressionFnTotal (P_path t)) p.1 ∂P -
          ∫ p : 𝒳 × ℝ, M (regressionFn P) p.1 ∂P) +
        ∫ p : 𝒳 × ℝ, s t p * M (regressionFnTotal (P_path t)) p.1 ∂P := by
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, hq_bd, self_mem_nhdsWithin] with
      t ht hbd ht_ne
    have hprob_t : IsProbabilityMeasure (P_path t) := ht.1
    obtain ⟨_, hMt_lp, _⟩ := boundedTilt_M_props M hP hcalP ht
    have hqMt_int : Integrable (fun p : 𝒳 × ℝ ↦ q t p * M (regressionFn (P_path t)) p.1) P :=
      (hMt_lp.integrable one_le_two).bdd_mul
        ((P_path t).measurable_rnDeriv P).ennreal_toReal.aestronglyMeasurable
        (hbd.mono fun _ hx ↦ by rw [Real.norm_of_nonneg (by linarith [hx.1])]; exact hx.2)
    have hsub : ∫ p : 𝒳 × ℝ, q t p * M (regressionFn (P_path t)) p.1 ∂P -
        ∫ p : 𝒳 × ℝ, M (regressionFn (P_path t)) p.1 ∂P =
        t * ∫ p : 𝒳 × ℝ, s t p * M (regressionFn (P_path t)) p.1 ∂P := by
      rw [← integral_sub hqMt_int (hMt_lp.integrable one_le_two), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        have ht0 : t ≠ 0 := ht_ne; dsimp only [s]; field_simp [ht0])
    rw [autoDMLFunctionalTotal_eq, autoDMLFunctionalTotal_eq, regressionFnTotal_eq (P_path t),
      autoDMLFunctional_def, autoDMLFunctional_def,
      ← integral_toReal_rnDeriv_mul (rnDeriv_bounds_of_mem_boundedTiltModel ht).1,
      eq_add_of_sub_eq' hsub, smul_eq_mul]
    have ht0 : t ≠ 0 := ht_ne; field_simp [ht0]; ring
  have hMP_lp := memLp_comp_fst (hM.measurable_map _ (measurable_regressionFn P))
    (hM.memLp_apply hP_cal (measurable_regressionFn P) (memLp_regressionFn hP.2))
  have h_target :
      ∫ p : 𝒳 × ℝ, rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1) *
        (g : 𝒳 × ℝ → ℝ) p ∂P +
        ∫ p : 𝒳 × ℝ, (g : 𝒳 × ℝ → ℝ) p * M (regressionFn P) p.1 ∂P =
      ((innerSL ℝ φ).comp (semiparametricTangentSpace (boundedTiltModel P) P).subtypeL)
        ⟨g, mem_semiparametricTangentSpace_of_mem_tangentSet hg.mem_tangentSet⟩ := by
    change _ = ⟪φ, g⟫_ℝ; rw [← integral_mul_eq_real_inner g φ]
    have h_ae : (fun p : 𝒳 × ℝ ↦ (g : 𝒳 × ℝ → ℝ) p * (φ : 𝒳 × ℝ → ℝ) p) =ᵐ[P]
        fun p ↦ (rieszRep M hP_cal inferInstance p.1 * (p.2 - regressionFn P p.1) *
          (g : 𝒳 × ℝ → ℝ) p + (g : 𝒳 × ℝ → ℝ) p * M (regressionFn P) p.1) -
          autoDMLFunctional M P * (g : 𝒳 × ℝ → ℝ) p := by
      filter_upwards [autoDMLEstimatingFnLp_ae_eq M hP_cal hP hprod] with p hp
      rw [hp, estimatingFn_apply]; ring
    rw [integral_congr_ae h_ae,
      integral_sub (integrable_add_fn (integrable_mul_fn hprod (Lp.memLp g))
        (integrable_mul_fn (Lp.memLp g) hMP_lp))
        (((Lp.memLp g).integrable one_le_two).const_mul _),
      integral_add (integrable_mul_fn hprod (Lp.memLp g)) (integrable_mul_fn (Lp.memLp g) hMP_lp),
      integral_const_mul, (hasModelDQMScoreAt_iff.mp hg).2.integral_eq_zero, mul_zero, sub_zero]
  rw [← h_target]
  exact (tendsto_congr' h_split).mpr
    ((boundedTilt_riesz_term_tendsto M hP hcalP hprod hg).add
      (boundedTilt_m_term_tendsto M hP hcalP hg))

/-- Canonical gradient characterization of the AutoDML functional relative to
`boundedTiltModel P`: `autoDMLEstimatingFnLp` is a `MeasureTheory.IsCanonicalGradientAt` of
`fun Q ↦ toEuclideanOne (autoDMLFunctionalTotal M Q)` at `P` relative to `boundedTiltModel P`. -/
theorem isCanonicalGradientAt_boundedTiltModel_autoDMLFunctional {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hP : P ∈ l2OutcomeModel 𝒳) (hcalP : boundedTiltModel P ⊆ calP)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M (hcalP (self_mem_boundedTiltModel P)) inferInstance p.1 *
        (p.2 - regressionFn P p.1)) 2 P) :
    IsCanonicalGradientAt (boundedTiltModel P)
      (fun Q ↦ toEuclideanOne (autoDMLFunctionalTotal M Q)) P
      (fun _ : Fin 1 ↦
        autoDMLEstimatingFnLp M (hcalP (self_mem_boundedTiltModel P)) hP hprod) := by
  let hP_cal : P ∈ calP := hcalP (self_mem_boundedTiltModel P)
  let φ := autoDMLEstimatingFnLp M hP_cal hP hprod
  rw [isCanonicalGradientAt_iff]
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [semiparametricTangentSpace_boundedTiltModel]
    exact autoDMLEstimatingFnLp_mem_zeroMeanL2 M hP_cal hP hprod
  · have hcomp := (hasPathwiseDerivativeAt_boundedTiltModel_aux M hP hcalP hprod).clm_comp
      toEuclideanOne
    rwa [show toEuclideanOne.comp ((innerSL ℝ φ).comp
        (semiparametricTangentSpace (boundedTiltModel P) P).subtypeL) =
        gradientOperator P (semiparametricTangentSpace (boundedTiltModel P) P)
          (fun _ : Fin 1 ↦ φ) from by ext v i; simp [gradientOperator_apply_apply]] at hcomp

end CanonicalGradientBridge

end Papers.arxiv_2607_03351
