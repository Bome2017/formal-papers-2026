module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Lorena Bociu, Birgit Jacob
   and Kirsten Morris, "On Solvability of Irregular Infinite-Dimensional Differential-Algebraic
   Equations", arXiv:2611.12721 (v1), https://arxiv.org/abs/2611.12721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2611_12721.Defs
public import Papers.arxiv_2611_12721.IrregularWellposedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 1D Dirichlet Laplacian on `L²(0, 1)` and Its Resolvent

This module formalizes the 1D Dirichlet Laplacian `A_d = d²/dξ²` on `L²(0, 1)` needed for
Example 2 of `arXiv:2611.12721v1`:
* `Papers.arxiv_2611_12721.L2UnitInterval`: `L²(0, 1)` over `ℂ`.
* `Papers.arxiv_2611_12721.dirichletLaplacian`: the 1D Dirichlet Laplacian `A_d = d²/dξ²` on
  `H²(0, 1) ∩ H¹₀(0, 1)`.
* `Papers.arxiv_2611_12721.dirichletLaplacian_dissipative`: `(⟪A_d u, u⟫).re ≤ 0`.
* `Papers.arxiv_2611_12721.dirichletResolvent`: explicit Green's function inverse for
  `s I - 2 A_d` (`s > 0`), showing `(s I - 2 A_d)` is bijective and `A_d` is closed.

## Source correspondence

* `Manuscript.tex` (`arXiv:2611.12721v1`), lines 674--696.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set

open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2611_12721

/-! ### `L²(0, 1)` carrier and Fubini / integral helpers -/

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
abbrev unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

/-- The complex Hilbert space `L²(0, 1)` of square-integrable functions on `(0, 1)`. -/
abbrev L2UnitInterval :=
  Lp ℂ 2 unitIntervalMeasure

private lemma unitIntervalMeasure_eq_Ioc :
    unitIntervalMeasure = volume.restrict (Ioc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc

private lemma unitIntervalMeasure_eq_Icc :
    unitIntervalMeasure = volume.restrict (Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

private instance instIsFiniteMeasureUnitInterval : IsFiniteMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

lemma memLp_two_of_continuousOn {f : ℝ → ℂ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 unitIntervalMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  rw [unitIntervalMeasure_eq_Icc]
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

private lemma intervalIntegrable_of_lp (g : L2UnitInterval) :
    IntervalIntegrable (g : ℝ → ℂ) volume 0 1 := by
  have hint : Integrable (g : ℝ → ℂ) unitIntervalMeasure :=
    (Lp.memLp g).integrable one_le_two
  have hintIoc : IntegrableOn (g : ℝ → ℂ) (Ioc (0 : ℝ) 1) volume := by
    rw [IntegrableOn, ← unitIntervalMeasure_eq_Ioc]
    exact hint
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hintIoc

private lemma l2_inner_eq_intervalIntegral (u v : L2UnitInterval) :
    ⟪u, v⟫_ℂ = ∫ ξ in (0 : ℝ)..1, starRingEnd ℂ (u ξ) * v ξ := by
  rw [L2.inner_def]
  change ∫ ξ in Ioo (0 : ℝ) 1, ⟪u ξ, v ξ⟫_ℂ = _
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ξ _ ↦ ?_)
  rw [RCLike.inner_apply, mul_comm]

private lemma intervalIntegral_mul_intervalIntegral_swap {a b : ℝ} (hab : a ≤ b)
    {φ ψ : ℝ → ℂ} (hφ : IntervalIntegrable φ volume a b)
    (hψ : IntervalIntegrable ψ volume a b) :
    ∫ x in a..b, φ x * ∫ y in a..x, ψ y =
      ∫ y in a..b, ψ y * ∫ x in y..b, φ x := by
  let μ₁ : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hφ1 : Integrable φ μ₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hφ
  have hψ1 : Integrable ψ μ₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hψ
  let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.2 ≤ p.1 }
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hprod : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * ψ p.2) (μ₁.prod μ₁) :=
    hφ1.mul_prod hψ1
  let F : ℝ → ℝ → ℂ := fun x y ↦ if y ≤ x then φ x * ψ y else 0
  have hFun : Function.uncurry F = S.indicator (fun p : ℝ × ℝ ↦ φ p.1 * ψ p.2) := by
    ext ⟨x, y⟩
    by_cases hyx : y ≤ x <;> simp [F, S, hyx]
  have hF : Integrable (Function.uncurry F) (μ₁.prod μ₁) := by
    rw [hFun]
    exact hprod.indicator hS
  have hswap := integral_integral_swap hF
  have hlhs : ∫ x, (∫ y, F x y ∂μ₁) ∂μ₁ =
      ∫ x in a..b, φ x * ∫ y in a..x, ψ y := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hIoc : Ioc a b ∩ Iic x = Ioc a x := by
      ext y
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun ⟨⟨hy1, _⟩, hy2⟩ ↦ ⟨hy1, hy2⟩,
        fun ⟨hy1, hy2⟩ ↦ ⟨⟨hy1, hy2.trans hx.2⟩, hy2⟩⟩
    have hind : (fun y ↦ F x y) = (Iic x).indicator (fun y ↦ φ x * ψ y) := by
      ext y
      by_cases hy : y ≤ x <;> simp [F, hy]
    rw [hind, setIntegral_indicator measurableSet_Iic, hIoc,
      ← intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_const_mul]
  have hrhs : ∫ y, (∫ x, F x y ∂μ₁) ∂μ₁ =
      ∫ y in a..b, ψ y * ∫ x in y..b, φ x := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hIcc : Ioc a b ∩ Ici y = Icc y b := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, hx2⟩, hx1⟩ ↦ ⟨hx1, hx2⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨⟨hy.1.trans_le hx1, hx2⟩, hx1⟩⟩
    have hind : (fun x ↦ F x y) = (Ici y).indicator (fun x ↦ φ x * ψ y) := by
      ext x
      by_cases hx : y ≤ x <;> simp [F, hx]
    rw [hind, setIntegral_indicator measurableSet_Ici, hIcc,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_mul_const, mul_comm]
  rw [← hlhs, ← hrhs, hswap]

/-! ### The 1D Dirichlet Laplacian `A_d = d²/dξ²` on `L²(0, 1)` -/

/-- Graph relation for the Dirichlet Laplacian `A_d u = g` on `L²(0, 1)`: `u` has a `C¹`
representative `f` on `[0, 1]` vanishing at `0` and `1`, with derivative `f'` satisfying
`f' b - f' a = ∫ ξ in a..b, g ξ` for all `a, b ∈ [0, 1]`. -/
def IsDirichletLaplacianPair (u g : L2UnitInterval) : Prop :=
  ∃ (f f' : ℝ → ℂ),
    (∀ᵐ ξ ∂unitIntervalMeasure, (u : ℝ → ℂ) ξ = f ξ) ∧
    f 0 = 0 ∧ f 1 = 0 ∧
    (∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' ξ) ξ) ∧
    (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, f' b - f' a = ∫ ξ in a..b, (g : ℝ → ℂ) ξ)

theorem isDirichletLaplacianPair_iff (u g : L2UnitInterval) :
    IsDirichletLaplacianPair u g ↔
      ∃ (f f' : ℝ → ℂ),
        (∀ᵐ ξ ∂unitIntervalMeasure, (u : ℝ → ℂ) ξ = f ξ) ∧
        f 0 = 0 ∧ f 1 = 0 ∧
        (∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' ξ) ξ) ∧
        (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, f' b - f' a = ∫ ξ in a..b, (g : ℝ → ℂ) ξ) :=
  Iff.rfl

lemma intervalIntegral_congr_of_ae_unitInterval {φ ψ : ℝ → ℂ}
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h : ∀ᵐ ξ ∂unitIntervalMeasure, φ ξ = ψ ξ) :
    ∫ ξ in a..b, φ ξ = ∫ ξ in a..b, ψ ξ := by
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ ξ ∂volume, ξ ≠ (1 : ℝ) := ae_iff.mpr (by simp)
  change ∀ᵐ ξ ∂(volume.restrict (Ioo (0 : ℝ) 1)), _ at h
  rw [ae_restrict_iff' measurableSet_Ioo] at h
  filter_upwards [h, h1] with ξ hξ hne1 hmem
  exact hξ ⟨lt_of_le_of_lt (le_min ha.1 hb.1) hmem.1,
    lt_of_le_of_ne (hmem.2.trans (max_le ha.2 hb.2)) hne1⟩

private lemma continuousOn_of_hasDerivAt_Icc {f f' : ℝ → ℂ}
    (hf : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' ξ) ξ) :
    ContinuousOn f (Icc (0 : ℝ) 1) :=
  fun ξ hξ ↦ (hf ξ hξ).continuousAt.continuousWithinAt

private lemma continuousOn_deriv_of_pair {f' : ℝ → ℂ} {g : L2UnitInterval}
    (hf' : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      f' b - f' a = ∫ ξ in a..b, (g : ℝ → ℂ) ξ) :
    ContinuousOn f' (Icc (0 : ℝ) 1) := by
  have hint : IntervalIntegrable (g : ℝ → ℂ) volume 0 1 := intervalIntegrable_of_lp g
  have hcont : ContinuousOn (fun ξ ↦ f' 0 + ∫ t in (0 : ℝ)..ξ, (g : ℝ → ℂ) t) (Icc (0 : ℝ) 1) := by
    refine continuousOn_const.add ?_
    have hprim := intervalIntegral.continuousOn_primitive_interval' (a := 0) hint
      (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
    simpa only [uIcc_of_le zero_le_one] using hprim
  refine hcont.congr fun ξ hξ ↦ ?_
  have hdiff := hf' 0 (by simp) ξ hξ
  exact eq_add_of_sub_eq' hdiff

private lemma eq_zero_on_Icc_of_ae_eq {f f' : ℝ → ℂ}
    (hae : ∀ᵐ ξ ∂unitIntervalMeasure, (0 : L2UnitInterval) ξ = f ξ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' ξ) ξ) :
    ∀ ξ ∈ Icc (0 : ℝ) 1, f ξ = 0 := by
  have hzero : ∀ᵐ ξ ∂unitIntervalMeasure, f ξ = 0 := by
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 unitIntervalMeasure] with ξ h1 h2
    rw [← h1, h2, Pi.zero_apply]
  intro ξ hξ
  rcases eq_or_lt_of_le hξ.1 with rfl | hξ0
  · exact hf0
  rcases eq_or_lt_of_le hξ.2 with rfl | hξ1
  · exact hf1
  by_contra hne
  have hcont : ContinuousAt f ξ := (hf ξ ⟨hξ0.le, hξ1.le⟩).continuousAt
  have hmem : {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ f x ≠ 0} ∈ 𝓝 ξ :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds ⟨hξ0, hξ1⟩) (hcont.eventually_ne hne)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  have hball_pos : (0 : ℝ≥0∞) < volume (Metric.ball ξ δ) := by
    rw [Real.volume_ball]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hnull : volume {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ f x ≠ 0} = 0 := by
    change ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), f x = 0 at hzero
    rw [ae_restrict_iff' measurableSet_Ioo] at hzero
    refine measure_mono_null (fun x hx ↦ ?_) hzero
    exact fun hmem' ↦ hx.2 (hmem' hx.1)
  have hle : volume (Metric.ball ξ δ) ≤ 0 := hnull ▸ measure_mono hsub
  exact hball_pos.not_ge hle

private lemma isDirichletLaplacianPair_unique {u g₁ g₂ : L2UnitInterval}
    (h₁ : IsDirichletLaplacianPair u g₁) (h₂ : IsDirichletLaplacianPair u g₂) :
    g₁ = g₂ := by
  suffices h0 : ∀ g : L2UnitInterval, IsDirichletLaplacianPair 0 g → g = 0 by
    apply sub_eq_zero.mp
    refine h0 (g₁ - g₂) ?_
    rcases h₁ with ⟨f₁, f₁', hae₁, h0₁, h1₁, hd₁, hi₁⟩
    rcases h₂ with ⟨f₂, f₂', hae₂, h0₂, h1₂, hd₂, hi₂⟩
    refine ⟨f₁ - f₂, f₁' - f₂', ?_, by simp [h0₁, h0₂], by simp [h1₁, h1₂], ?_, ?_⟩
    · filter_upwards [hae₁, hae₂, Lp.coeFn_zero ℂ 2 unitIntervalMeasure] with ξ h1 h2 hzero
      rw [hzero, Pi.zero_apply, Pi.sub_apply, ← h1, ← h2, sub_self]
    · intro ξ hξ
      exact (hd₁ ξ hξ).sub (hd₂ ξ hξ)
    · intro a ha b hb
      have hg1 : IntervalIntegrable (g₁ : ℝ → ℂ) volume a b :=
        (intervalIntegrable_of_lp g₁).mono_set
          (uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))
      have hg2 : IntervalIntegrable (g₂ : ℝ → ℂ) volume a b :=
        (intervalIntegrable_of_lp g₂).mono_set
          (uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))
      have hsub := intervalIntegral.integral_sub hg1 hg2
      have hint_congr : ∫ ξ in a..b, ((g₁ - g₂ : L2UnitInterval) : ℝ → ℂ) ξ =
          ∫ ξ in a..b, ((g₁ : ℝ → ℂ) ξ - (g₂ : ℝ → ℂ) ξ) :=
        intervalIntegral_congr_of_ae_unitInterval ha hb (Lp.coeFn_sub g₁ g₂)
      rw [hint_congr, hsub]
      simp only [Pi.sub_apply]
      rw [← hi₁ a ha b hb, ← hi₂ a ha b hb]
      ring
  intro g ⟨f, f', hae, hf0, hf1, hd, hi⟩
  have hf_zero : ∀ ξ ∈ Icc (0 : ℝ) 1, f ξ = 0 :=
    eq_zero_on_Icc_of_ae_eq hae hf0 hf1 hd
  have hf'_zero : ∀ ξ ∈ Ioo (0 : ℝ) 1, f' ξ = 0 := by
    intro ξ hξ
    have hev : f =ᶠ[𝓝 ξ] 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hξ) fun x hx ↦
        hf_zero x ⟨hx.1.le, hx.2.le⟩
    have hd0 : HasDerivAt f 0 ξ := (hasDerivAt_const ξ (0 : ℂ)).congr_of_eventuallyEq hev
    exact (hd ξ ⟨hξ.1.le, hξ.2.le⟩).unique hd0
  have hint : IntervalIntegrable (g : ℝ → ℂ) volume 0 1 := intervalIntegrable_of_lp g
  have hderiv := hint.ae_hasDerivAt_integral
  have hg_ae : ∀ᵐ ξ ∂unitIntervalMeasure, (g : ℝ → ℂ) ξ = 0 := by
    change ∀ᵐ ξ ∂(volume.restrict (Ioo (0 : ℝ) 1)), _
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hderiv] with ξ hξ hIoo
    have hIcc : ξ ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]
      exact ⟨hIoo.1.le, hIoo.2.le⟩
    have h12 : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]
      norm_num
    have hd_g := hξ hIcc (1 / 2) h12
    have heq_zero : (fun t ↦ ∫ s in (1 / 2 : ℝ)..t, (g : ℝ → ℂ) s) =ᶠ[𝓝 ξ] 0 := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hIoo) fun t ht ↦ ?_
      dsimp only
      rw [Pi.zero_apply, ← hi (1 / 2) (by norm_num) t ⟨ht.1.le, ht.2.le⟩,
        hf'_zero t ht, hf'_zero (1 / 2) (by norm_num), sub_zero]
    have hd_0 : HasDerivAt (fun t ↦ ∫ s in (1 / 2 : ℝ)..t, (g : ℝ → ℂ) s) 0 ξ :=
      (hasDerivAt_const ξ (0 : ℂ)).congr_of_eventuallyEq heq_zero
    exact hd_g.unique hd_0
  exact Lp.ext (Filter.EventuallyEq.trans hg_ae (Lp.coeFn_zero ℂ 2 unitIntervalMeasure).symm)

private lemma isDirichletLaplacianPair_zero : IsDirichletLaplacianPair 0 0 := by
  refine ⟨0, 0, ?_, rfl, rfl, fun ξ _ ↦ hasDerivAt_const ξ (0 : ℂ), fun a ha b hb ↦ ?_⟩
  · filter_upwards [Lp.coeFn_zero ℂ 2 unitIntervalMeasure] with ξ hξ
    exact hξ
  · simp only [Pi.zero_apply, sub_self]
    rw [intervalIntegral_congr_of_ae_unitInterval ha hb (Lp.coeFn_zero ℂ 2 unitIntervalMeasure)]
    simp

private lemma isDirichletLaplacianPair_add {u₁ u₂ g₁ g₂ : L2UnitInterval}
    (h₁ : IsDirichletLaplacianPair u₁ g₁) (h₂ : IsDirichletLaplacianPair u₂ g₂) :
    IsDirichletLaplacianPair (u₁ + u₂) (g₁ + g₂) := by
  rcases h₁ with ⟨f₁, f₁', hae₁, h0₁, h1₁, hd₁, hi₁⟩
  rcases h₂ with ⟨f₂, f₂', hae₂, h0₂, h1₂, hd₂, hi₂⟩
  refine ⟨f₁ + f₂, f₁' + f₂', ?_, by simp [h0₁, h0₂], by simp [h1₁, h1₂], ?_, ?_⟩
  · filter_upwards [hae₁, hae₂, Lp.coeFn_add u₁ u₂] with ξ h1 h2 hadd
    rw [hadd, Pi.add_apply, Pi.add_apply, h1, h2]
  · intro ξ hξ
    exact (hd₁ ξ hξ).add (hd₂ ξ hξ)
  · intro a ha b hb
    have hg1 : IntervalIntegrable (g₁ : ℝ → ℂ) volume a b :=
      (intervalIntegrable_of_lp g₁).mono_set
        (uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))
    have hg2 : IntervalIntegrable (g₂ : ℝ → ℂ) volume a b :=
      (intervalIntegrable_of_lp g₂).mono_set
        (uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))
    have hadd := intervalIntegral.integral_add hg1 hg2
    have hint_congr : ∫ ξ in a..b, ((g₁ + g₂ : L2UnitInterval) : ℝ → ℂ) ξ =
        ∫ ξ in a..b, ((g₁ : ℝ → ℂ) ξ + (g₂ : ℝ → ℂ) ξ) :=
      intervalIntegral_congr_of_ae_unitInterval ha hb (Lp.coeFn_add g₁ g₂)
    rw [hint_congr, hadd]
    simp only [Pi.add_apply]
    rw [← hi₁ a ha b hb, ← hi₂ a ha b hb]
    ring

private lemma isDirichletLaplacianPair_smul (c : ℂ) {u g : L2UnitInterval}
    (h : IsDirichletLaplacianPair u g) :
    IsDirichletLaplacianPair (c • u) (c • g) := by
  rcases h with ⟨f, f', hae, h0, h1, hd, hi⟩
  refine ⟨fun ξ ↦ c * f ξ, fun ξ ↦ c * f' ξ, ?_, by simp [h0], by simp [h1], ?_, ?_⟩
  · filter_upwards [hae, Lp.coeFn_smul c u] with ξ hξ hsmul
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hξ]
  · intro ξ hξ
    exact (hd ξ hξ).const_mul c
  · intro a ha b hb
    have hsmul := intervalIntegral.integral_const_mul (μ := volume) c
      (fun ξ ↦ (g : ℝ → ℂ) ξ) (a := a) (b := b)
    have hint_congr : ∫ ξ in a..b, ((c • g : L2UnitInterval) : ℝ → ℂ) ξ =
        ∫ ξ in a..b, c * (g : ℝ → ℂ) ξ :=
      intervalIntegral_congr_of_ae_unitInterval ha hb (Lp.coeFn_smul c g)
    rw [hint_congr, hsmul, ← hi a ha b hb]
    ring

private def dirichletDomain : Submodule ℂ L2UnitInterval where
  carrier := { u : L2UnitInterval | ∃ g : L2UnitInterval, IsDirichletLaplacianPair u g }
  zero_mem' := ⟨0, isDirichletLaplacianPair_zero⟩
  add_mem' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₁ + g₂, isDirichletLaplacianPair_add h₁ h₂⟩
  smul_mem' := fun c _ ⟨g, h⟩ ↦ ⟨c • g, isDirichletLaplacianPair_smul c h⟩

/-- The 1D Dirichlet Laplacian `A_d = d²/dξ²` with domain `H²(0, 1) ∩ H¹₀(0, 1)` inside
`L²(0, 1)`. -/
def dirichletLaplacian : L2UnitInterval →ₗ.[ℂ] L2UnitInterval where
  domain := dirichletDomain
  toFun :=
    { toFun := fun u ↦ Classical.choose u.2
      map_add' := fun u₁ u₂ ↦ by
        have h1 : IsDirichletLaplacianPair ((u₁ : L2UnitInterval) + (u₂ : L2UnitInterval))
            (Classical.choose (u₁ + u₂).2) := by
          simpa only [Submodule.coe_add] using Classical.choose_spec (u₁ + u₂).2
        have h2 : IsDirichletLaplacianPair ((u₁ : L2UnitInterval) + (u₂ : L2UnitInterval))
            (Classical.choose u₁.2 + Classical.choose u₂.2) :=
          isDirichletLaplacianPair_add (Classical.choose_spec u₁.2) (Classical.choose_spec u₂.2)
        exact isDirichletLaplacianPair_unique h1 h2
      map_smul' := fun c u ↦ by
        have h1 : IsDirichletLaplacianPair (c • (u : L2UnitInterval))
            (Classical.choose (c • u).2) := by
          simpa only [Submodule.coe_smul] using Classical.choose_spec (c • u).2
        have h2 : IsDirichletLaplacianPair (c • (u : L2UnitInterval))
            (c • Classical.choose u.2) :=
          isDirichletLaplacianPair_smul c (Classical.choose_spec u.2)
        exact isDirichletLaplacianPair_unique h1 h2 }

theorem mem_dirichletLaplacian_domain_iff (u : L2UnitInterval) :
    u ∈ dirichletLaplacian.domain ↔ ∃ g : L2UnitInterval, IsDirichletLaplacianPair u g :=
  Iff.rfl

theorem dirichletLaplacian_apply_eq {u : dirichletLaplacian.domain} {g : L2UnitInterval}
    (hg : IsDirichletLaplacianPair (u : L2UnitInterval) g) :
    dirichletLaplacian u = g :=
  isDirichletLaplacianPair_unique (Classical.choose_spec u.2) hg

theorem dirichletLaplacian_spec (u : dirichletLaplacian.domain) :
    IsDirichletLaplacianPair (u : L2UnitInterval) (dirichletLaplacian u) :=
  Classical.choose_spec u.2

/-- Exact sesquilinear integration-by-parts formula for `dirichletLaplacian`:
`⟪A_d u₁, u₂⟫ = - ∫ ξ in 0..1, conj (f₁' ξ) * f₂' ξ`. -/
theorem dirichletLaplacian_inner_eq (u₁ u₂ : dirichletLaplacian.domain)
    {f₁' f₂ f₂' : ℝ → ℂ}
    (hi₁ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      f₁' b - f₁' a = ∫ ξ in a..b, (dirichletLaplacian u₁ : ℝ → ℂ) ξ)
    (hae₂ : ∀ᵐ ξ ∂unitIntervalMeasure, ((u₂ : L2UnitInterval) : ℝ → ℂ) ξ = f₂ ξ)
    (hf₂0 : f₂ 0 = 0) (hf₂1 : f₂ 1 = 0)
    (hd₂ : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₂' ξ) ξ)
    (hcont₂' : ContinuousOn f₂' (Icc (0 : ℝ) 1)) :
    ⟪dirichletLaplacian u₁, (u₂ : L2UnitInterval)⟫_ℂ =
      - ∫ ξ in (0 : ℝ)..1, starRingEnd ℂ (f₁' ξ) * f₂' ξ := by
  let g₁ := dirichletLaplacian u₁
  have hf₂_eq : ∀ ξ ∈ Icc (0 : ℝ) 1, f₂ ξ = ∫ t in (0 : ℝ)..ξ, f₂' t := by
    intro ξ hξ
    have hint2 : IntervalIntegrable f₂' volume 0 ξ :=
      (hcont₂'.mono (Icc_subset_Icc_right hξ.2)).intervalIntegrable_of_Icc hξ.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.1
      (continuousOn_of_hasDerivAt_Icc hd₂ |>.mono (Icc_subset_Icc_right hξ.2))
      (fun t ht ↦ hd₂ t ⟨ht.1.le, ht.2.le.trans hξ.2⟩) hint2
    rw [hftc, hf₂0, sub_zero]
  rw [l2_inner_eq_intervalIntegral]
  have hint_eq :
      ∫ ξ in (0 : ℝ)..1, starRingEnd ℂ ((g₁ : ℝ → ℂ) ξ) * ((u₂ : L2UnitInterval) : ℝ → ℂ) ξ =
        ∫ ξ in (0 : ℝ)..1, starRingEnd ℂ ((g₁ : ℝ → ℂ) ξ) * f₂ ξ := by
    refine intervalIntegral_congr_of_ae_unitInterval (by simp) (by simp) ?_
    filter_upwards [hae₂] with ξ hξ
    rw [hξ]
  rw [hint_eq]
  have hint_eq2 :
      ∫ ξ in (0 : ℝ)..1, starRingEnd ℂ ((g₁ : ℝ → ℂ) ξ) * f₂ ξ =
        ∫ ξ in (0 : ℝ)..1, starRingEnd ℂ ((g₁ : ℝ → ℂ) ξ) * ∫ t in (0 : ℝ)..ξ, f₂' t := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hξ
    rw [hf₂_eq ξ hξ]
  rw [hint_eq2]
  have hg1 : IntervalIntegrable (g₁ : ℝ → ℂ) volume 0 1 := intervalIntegrable_of_lp g₁
  have hphi : IntervalIntegrable (fun ξ ↦ starRingEnd ℂ ((g₁ : ℝ → ℂ) ξ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (Complex.conjCLE.toContinuousLinearMap).integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg1)
  have hpsi : IntervalIntegrable f₂' volume 0 1 := hcont₂'.intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral_mul_intervalIntegral_swap zero_le_one hphi hpsi]
  have hint_eq3 :
      ∫ y in (0 : ℝ)..1, f₂' y * ∫ x in y..1, starRingEnd ℂ ((g₁ : ℝ → ℂ) x) =
        ∫ y in (0 : ℝ)..1,
          (f₂' y * starRingEnd ℂ (f₁' 1) - starRingEnd ℂ (f₁' y) * f₂' y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    have hconj :
        ∫ x in y..1, starRingEnd ℂ ((g₁ : ℝ → ℂ) x) =
          starRingEnd ℂ (∫ x in y..1, (g₁ : ℝ → ℂ) x) := by
      have hc := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (hg1.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
          (by rw [uIcc_of_le zero_le_one]; exact right_mem_Icc.mpr zero_le_one)))
      change ∫ x in y..1, starRingEnd ℂ ((g₁ : ℝ → ℂ) x) =
        starRingEnd ℂ (∫ x in y..1, (g₁ : ℝ → ℂ) x) at hc
      exact hc
    rw [hconj, ← hi₁ y hy 1 (by simp), map_sub]
    ring
  have hint_sub2 :
      IntervalIntegrable (fun y ↦ starRingEnd ℂ (f₁' y) * f₂' y) volume 0 1 :=
    (((continuousOn_deriv_of_pair hi₁).star.mul hcont₂').intervalIntegrable_of_Icc zero_le_one)
  rw [hint_eq3, intervalIntegral.integral_sub (hpsi.mul_const (starRingEnd ℂ (f₁' 1))) hint_sub2]
  have hzero_int : ∫ y in (0 : ℝ)..1, f₂' y * starRingEnd ℂ (f₁' 1) = 0 := by
    rw [intervalIntegral.integral_mul_const, ← hf₂_eq 1 (by simp), hf₂1, zero_mul]
  rw [hzero_int, zero_sub]

/-- `dirichletLaplacian` is symmetric on its domain: `⟪A_d u₁, u₂⟫ = ⟪u₁, A_d u₂⟫`. -/
theorem dirichletLaplacian_symmetric (u₁ u₂ : dirichletLaplacian.domain) :
    ⟪dirichletLaplacian u₁, (u₂ : L2UnitInterval)⟫_ℂ =
      ⟪(u₁ : L2UnitInterval), dirichletLaplacian u₂⟫_ℂ := by
  obtain ⟨f₁, f₁', hae₁, hf₁0, hf₁1, hd₁, hi₁⟩ := dirichletLaplacian_spec u₁
  obtain ⟨f₂, f₂', hae₂, hf₂0, hf₂1, hd₂, hi₂⟩ := dirichletLaplacian_spec u₂
  have h12 := dirichletLaplacian_inner_eq u₁ u₂ hi₁ hae₂ hf₂0 hf₂1 hd₂
    (continuousOn_deriv_of_pair hi₂)
  have h21 := dirichletLaplacian_inner_eq u₂ u₁ hi₂ hae₁ hf₁0 hf₁1 hd₁
    (continuousOn_deriv_of_pair hi₁)
  rw [h12, ← inner_conj_symm, h21, map_neg]
  have hconj :
      starRingEnd ℂ (∫ ξ in (0 : ℝ)..1, starRingEnd ℂ (f₂' ξ) * f₁' ξ) =
        ∫ ξ in (0 : ℝ)..1, starRingEnd ℂ (f₁' ξ) * f₂' ξ := by
    have hint : IntervalIntegrable (fun ξ ↦ starRingEnd ℂ (f₂' ξ) * f₁' ξ) volume 0 1 :=
      (((continuousOn_deriv_of_pair hi₂).star.mul
        (continuousOn_deriv_of_pair hi₁)).intervalIntegrable_of_Icc zero_le_one)
    have hc := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint
    change ∫ ξ in (0 : ℝ)..1, starRingEnd ℂ (starRingEnd ℂ (f₂' ξ) * f₁' ξ) =
      starRingEnd ℂ (∫ ξ in (0 : ℝ)..1, starRingEnd ℂ (f₂' ξ) * f₁' ξ) at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [hconj]

/-- Exact dissipativity identity for `dirichletLaplacian`:
`⟪A_d u, u⟫ = - ∫ ξ in 0..1, ‖f' ξ‖²`, hence `(⟪A_d u, u⟫).re ≤ 0`. -/
theorem dirichletLaplacian_dissipative_exact (u : dirichletLaplacian.domain)
    {f f' : ℝ → ℂ}
    (hae : ∀ᵐ ξ ∂unitIntervalMeasure, ((u : L2UnitInterval) : ℝ → ℂ) ξ = f ξ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hd : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' ξ) ξ)
    (hi : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      f' b - f' a = ∫ ξ in a..b, (dirichletLaplacian u : ℝ → ℂ) ξ) :
    ⟪dirichletLaplacian u, (u : L2UnitInterval)⟫_ℂ =
      -((∫ ξ in (0 : ℝ)..1, ‖f' ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [dirichletLaplacian_inner_eq u u hi hae hf0 hf1 hd (continuousOn_deriv_of_pair hi)]
  have hreal :
      ∫ ξ in (0 : ℝ)..1, starRingEnd ℂ (f' ξ) * f' ξ =
        ((∫ ξ in (0 : ℝ)..1, ‖f' ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hcont : ContinuousOn (fun ξ ↦ ‖f' ξ‖ ^ 2) (Icc (0 : ℝ) 1) :=
      ((continuousOn_deriv_of_pair hi).norm.pow 2)
    have hint : IntervalIntegrable (fun ξ ↦ ‖f' ξ‖ ^ 2) volume 0 1 :=
      hcont.intervalIntegrable_of_Icc zero_le_one
    have hofReal := Complex.ofRealCLM.intervalIntegral_comp_comm hint
    simp only [Complex.ofRealCLM_apply] at hofReal
    rw [← hofReal]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [hreal]

/-- `dirichletLaplacian` is dissipative: `(⟪A_d u, u⟫).re ≤ 0` for all `u ∈ D(A_d)`. -/
theorem dirichletLaplacian_dissipative (u : dirichletLaplacian.domain) :
    (⟪dirichletLaplacian u, (u : L2UnitInterval)⟫_ℂ).re ≤ 0 := by
  obtain ⟨f, f', hae, hf0, hf1, hd, hi⟩ := dirichletLaplacian_spec u
  rw [dirichletLaplacian_dissipative_exact u hae hf0 hf1 hd hi, Complex.neg_re,
    Complex.ofReal_re, neg_nonpos]
  exact intervalIntegral.integral_nonneg zero_le_one fun ξ _ ↦ sq_nonneg _

/-! ### Explicit Green's function inverse for `s I - 2 A_d` (`s > 0`) and closedness of `A_d` -/

private noncomputable def unitExt (v : L2UnitInterval) (t : ℝ) : ℂ :=
  (Ioo (0 : ℝ) 1).indicator (v : ℝ → ℂ) t

private lemma unitExt_integrable (v : L2UnitInterval) : Integrable (unitExt v) volume := by
  have hv : IntegrableOn (v : ℝ → ℂ) (Ioo (0 : ℝ) 1) volume := (Lp.memLp v).integrable one_le_two
  exact hv.integrable_indicator measurableSet_Ioo

private lemma unitExt_intervalIntegrable (v : L2UnitInterval) (a b : ℝ) :
    IntervalIntegrable (unitExt v) volume a b :=
  (unitExt_integrable v).intervalIntegrable

private lemma unitExt_ae_eq (v : L2UnitInterval) :
    ∀ᵐ ξ ∂unitIntervalMeasure, unitExt v ξ = (v : ℝ → ℂ) ξ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
  simp [unitExt, hξ]

private lemma unitExt_eq_zero_of_not_mem {v : L2UnitInterval} {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    unitExt v t = 0 := by
  simp [unitExt, ht]

private noncomputable def greenI₁ (κ : ℝ) (v : L2UnitInterval) (ξ : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..ξ, (Real.sinh (κ * t) : ℂ) * unitExt v t

private noncomputable def greenI₂ (κ : ℝ) (v : L2UnitInterval) (ξ : ℝ) : ℂ :=
  ∫ t in ξ..1, (Real.sinh (κ * (1 - t)) : ℂ) * unitExt v t

private noncomputable def greenFun (κ : ℝ) (v : L2UnitInterval) (ξ : ℝ) : ℂ :=
  ((2 * κ * Real.sinh κ : ℝ) : ℂ)⁻¹ *
    ((Real.sinh (κ * (1 - ξ)) : ℂ) * greenI₁ κ v ξ +
      (Real.sinh (κ * ξ) : ℂ) * greenI₂ κ v ξ)

private noncomputable def greenDeriv (κ : ℝ) (v : L2UnitInterval) (ξ : ℝ) : ℂ :=
  ((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ *
    (-(Real.cosh (κ * (1 - ξ)) : ℂ) * greenI₁ κ v ξ +
      (Real.cosh (κ * ξ) : ℂ) * greenI₂ κ v ξ)

private lemma greenI₁_continuous (κ : ℝ) (v : L2UnitInterval) :
    Continuous (greenI₁ κ v) := by
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun t ↦ (Real.sinh (κ * t) : ℂ) * unitExt v t) volume a b := by
    intro a b
    have hcont : Continuous (fun t : ℝ ↦ (Real.sinh (κ * t) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
    exact (unitExt_intervalIntegrable v a b).continuousOn_mul hcont.continuousOn
  exact intervalIntegral.continuous_primitive (a := 0) hint

private lemma greenI₂_continuous (κ : ℝ) (v : L2UnitInterval) :
    Continuous (greenI₂ κ v) := by
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun t ↦ (Real.sinh (κ * (1 - t)) : ℂ) * unitExt v t) volume a b := by
    intro a b
    have hcont : Continuous (fun t : ℝ ↦ (Real.sinh (κ * (1 - t)) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    exact (unitExt_intervalIntegrable v a b).continuousOn_mul hcont.continuousOn
  have heq : greenI₂ κ v = fun ξ ↦
      (∫ t in (0 : ℝ)..1, (Real.sinh (κ * (1 - t)) : ℂ) * unitExt v t) -
        (∫ t in (0 : ℝ)..ξ, (Real.sinh (κ * (1 - t)) : ℂ) * unitExt v t) := by
    ext ξ
    exact (intervalIntegral.integral_interval_sub_left (hint 0 1) (hint 0 ξ)).symm
  rw [heq]
  exact continuous_const.sub (intervalIntegral.continuous_primitive (a := 0) hint)

private lemma greenDeriv_continuous (κ : ℝ) (v : L2UnitInterval) :
    Continuous (greenDeriv κ v) := by
  unfold greenDeriv
  have hc1 : Continuous (fun ξ : ℝ ↦ -(Real.cosh (κ * (1 - ξ)) : ℂ)) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_id)))).neg
  have hc2 : Continuous (fun ξ : ℝ ↦ (Real.cosh (κ * ξ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
  exact continuous_const.mul ((hc1.mul (greenI₁_continuous κ v)).add
    (hc2.mul (greenI₂_continuous κ v)))

private lemma greenFun_continuous (κ : ℝ) (v : L2UnitInterval) :
    Continuous (greenFun κ v) := by
  unfold greenFun
  have hs1 : Continuous (fun ξ : ℝ ↦ (Real.sinh (κ * (1 - ξ)) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have hs2 : Continuous (fun ξ : ℝ ↦ (Real.sinh (κ * ξ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
  exact continuous_const.mul ((hs1.mul (greenI₁_continuous κ v)).add
    (hs2.mul (greenI₂_continuous κ v)))

private lemma greenFun_zero (κ : ℝ) (v : L2UnitInterval) : greenFun κ v 0 = 0 := by
  simp [greenFun, greenI₁]

private lemma greenFun_one (κ : ℝ) (v : L2UnitInterval) : greenFun κ v 1 = 0 := by
  simp [greenFun, greenI₂]

private lemma hasDerivAt_sinh_mul (κ : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sinh (κ * t) : ℂ)) (κ * (Real.cosh (κ * x) : ℂ)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh (κ * t)) (Real.cosh (κ * x) * κ) x := by
    have h1 := (Real.hasDerivAt_sinh (κ * x)).comp x ((hasDerivAt_id x).const_mul κ)
    simpa only [Function.comp_def, id_eq, mul_one] using h1
  have hcd := hd.ofReal_comp
  simpa only [Complex.ofReal_mul, mul_comm] using hcd

private lemma hasDerivAt_cosh_mul (κ : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cosh (κ * t) : ℂ)) (κ * (Real.sinh (κ * x) : ℂ)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.cosh (κ * t)) (Real.sinh (κ * x) * κ) x := by
    have h1 := (Real.hasDerivAt_cosh (κ * x)).comp x ((hasDerivAt_id x).const_mul κ)
    simpa only [Function.comp_def, id_eq, mul_one] using h1
  have hcd := hd.ofReal_comp
  simpa only [Complex.ofReal_mul, mul_comm] using hcd

private lemma hasDerivAt_sinh_mul_one_sub (κ : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sinh (κ * (1 - t)) : ℂ))
      (-(κ * (Real.cosh (κ * (1 - x)) : ℂ))) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh (κ * (1 - t)))
      (Real.cosh (κ * (1 - x)) * (κ * (-1))) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      (hasDerivAt_id x).const_sub (1 : ℝ)
    exact (Real.hasDerivAt_sinh (κ * (1 - x))).comp x (hsub.const_mul κ)
  have hcd := hd.ofReal_comp
  simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one,
    neg_mul, mul_comm] using hcd

private lemma hasDerivAt_cosh_mul_one_sub (κ : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cosh (κ * (1 - t)) : ℂ))
      (-(κ * (Real.sinh (κ * (1 - x)) : ℂ))) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.cosh (κ * (1 - t)))
      (Real.sinh (κ * (1 - x)) * (κ * (-1))) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      (hasDerivAt_id x).const_sub (1 : ℝ)
    exact (Real.hasDerivAt_cosh (κ * (1 - x))).comp x (hsub.const_mul κ)
  have hcd := hd.ofReal_comp
  simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one,
    neg_mul, mul_comm] using hcd

private lemma greenI₁_eq_zero_of_le_zero {κ : ℝ} (v : L2UnitInterval) {ξ : ℝ} (hξ : ξ ≤ 0) :
    greenI₁ κ v ξ = 0 := by
  unfold greenI₁
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  have h0 : ∫ t in ξ..0, (Real.sinh (κ * t) : ℂ) * unitExt v t = ∫ _ in ξ..0, (0 : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hξ] at ht
    have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ not_lt_of_ge ht.2 h.1
    rw [unitExt_eq_zero_of_not_mem hnot, mul_zero]
  rw [h0, intervalIntegral.integral_zero]

private lemma greenI₁_eq_one_of_one_le {κ : ℝ} (v : L2UnitInterval) {ξ : ℝ} (hξ : 1 ≤ ξ) :
    greenI₁ κ v ξ = greenI₁ κ v 1 := by
  unfold greenI₁
  have hhint : ∀ a b : ℝ,
      IntervalIntegrable (fun t ↦ (Real.sinh (κ * t) : ℂ) * unitExt v t) volume a b := by
    intro a b
    have hcont : Continuous (fun t : ℝ ↦ (Real.sinh (κ * t) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
    exact (unitExt_intervalIntegrable v a b).continuousOn_mul hcont.continuousOn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hhint 0 1) (hhint 1 ξ)
  have hzero : ∫ t in (1 : ℝ)..ξ, (Real.sinh (κ * t) : ℂ) * unitExt v t = 0 := by
    have h0 : ∫ t in (1 : ℝ)..ξ, (Real.sinh (κ * t) : ℂ) * unitExt v t =
        ∫ _ in (1 : ℝ)..ξ, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hξ] at ht
      have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ not_lt_of_ge ht.1 h.2
      rw [unitExt_eq_zero_of_not_mem hnot, mul_zero]
    rw [h0, intervalIntegral.integral_zero]
  rw [← hsplit, hzero, add_zero]

private lemma greenI₂_eq_zero_of_le_zero {κ : ℝ} (v : L2UnitInterval) {ξ : ℝ} (hξ : ξ ≤ 0) :
    greenI₂ κ v ξ = greenI₂ κ v 0 := by
  unfold greenI₂
  have hhint : ∀ a b : ℝ,
      IntervalIntegrable (fun t ↦ (Real.sinh (κ * (1 - t)) : ℂ) * unitExt v t) volume a b := by
    intro a b
    have hcont : Continuous (fun t : ℝ ↦ (Real.sinh (κ * (1 - t)) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    exact (unitExt_intervalIntegrable v a b).continuousOn_mul hcont.continuousOn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hhint ξ 0) (hhint 0 1)
  have hzero : ∫ t in ξ..0, (Real.sinh (κ * (1 - t)) : ℂ) * unitExt v t = 0 := by
    have h0 : ∫ t in ξ..0, (Real.sinh (κ * (1 - t)) : ℂ) * unitExt v t =
        ∫ _ in ξ..0, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hξ] at ht
      have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ not_lt_of_ge ht.2 h.1
      rw [unitExt_eq_zero_of_not_mem hnot, mul_zero]
    rw [h0, intervalIntegral.integral_zero]
  rw [← hsplit, hzero, zero_add]

private lemma greenI₂_eq_zero_of_one_le {κ : ℝ} (v : L2UnitInterval) {ξ : ℝ} (hξ : 1 ≤ ξ) :
    greenI₂ κ v ξ = 0 := by
  unfold greenI₂
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  have h0 : ∫ t in (1 : ℝ)..ξ, (Real.sinh (κ * (1 - t)) : ℂ) * unitExt v t =
      ∫ _ in (1 : ℝ)..ξ, (0 : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hξ] at ht
    have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ not_lt_of_ge ht.1 h.2
    rw [unitExt_eq_zero_of_not_mem hnot, mul_zero]
  rw [h0, intervalIntegral.integral_zero]

private lemma greenFun_hasDerivAt {κ : ℝ} (hκ : 0 < κ) (v : L2UnitInterval) (ξ : ℝ) :
    HasDerivAt (greenFun κ v) (greenDeriv κ v ξ) ξ := by
  have hκ0 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hsinh : (Real.sinh κ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hκ).ne'
  have hint_deriv : ∀ a b : ℝ, IntervalIntegrable (greenDeriv κ v) volume a b :=
    fun a b ↦ (greenDeriv_continuous κ v).intervalIntegrable a b
  suffices hprim : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, greenDeriv κ v t = greenFun κ v x by
    have hd := intervalIntegral.integral_hasDerivAt_right (hint_deriv 0 ξ)
      (greenDeriv_continuous κ v).stronglyMeasurable.stronglyMeasurableAtFilter
      (greenDeriv_continuous κ v).continuousAt
    have hfun : (fun x ↦ ∫ t in (0 : ℝ)..x, greenDeriv κ v t) = greenFun κ v := funext hprim
    rwa [hfun] at hd
  have hIcc : ∀ x ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..x, greenDeriv κ v t = greenFun κ v x := by
    intro x hx
    have hc_sinh : Continuous (fun t : ℝ ↦ (Real.sinh (κ * t) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
    have hc_sinh1 : Continuous (fun t : ℝ ↦ (Real.sinh (κ * (1 - t)) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    have hc_cosh : Continuous (fun t : ℝ ↦ (Real.cosh (κ * t) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
    have hc_cosh1 : Continuous (fun t : ℝ ↦ -(Real.cosh (κ * (1 - t)) : ℂ)) :=
      (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).neg
    have hhint1 : ∀ a b : ℝ,
        IntervalIntegrable (fun t ↦ (Real.sinh (κ * t) : ℂ) * unitExt v t) volume a b :=
      fun a b ↦ (unitExt_intervalIntegrable v a b).continuousOn_mul hc_sinh.continuousOn
    have hhint2 : ∀ a b : ℝ,
        IntervalIntegrable (fun t ↦ (Real.sinh (κ * (1 - t)) : ℂ) * unitExt v t) volume a b :=
      fun a b ↦ (unitExt_intervalIntegrable v a b).continuousOn_mul hc_sinh1.continuousOn
    have hhintJ : IntervalIntegrable
        (fun r ↦ (Real.sinh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r)
        volume 0 x := by
      have h1 : IntervalIntegrable
          (fun r ↦ ((Real.sinh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ)) * unitExt v r)
          volume 0 x :=
        (unitExt_intervalIntegrable v 0 x).continuousOn_mul (hc_sinh.mul hc_sinh1).continuousOn
      exact h1
    have hφ1 : IntervalIntegrable (fun t ↦ -(Real.cosh (κ * (1 - t)) : ℂ)) volume 0 x :=
      hc_cosh1.intervalIntegrable 0 x
    have hφ2 : IntervalIntegrable (fun t ↦ (Real.cosh (κ * t) : ℂ)) volume 0 x :=
      hc_cosh.intervalIntegrable 0 x
    have hswap1 := intervalIntegral_mul_intervalIntegral_swap hx.1 hφ1 (hhint1 0 x)
    have hinner1 : ∀ r ∈ uIcc (0 : ℝ) x,
        ∫ t in r..x, -(Real.cosh (κ * (1 - t)) : ℂ) =
          (κ : ℂ)⁻¹ * ((Real.sinh (κ * (1 - x)) : ℂ) - (Real.sinh (κ * (1 - r)) : ℂ)) := by
      intro r _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ (κ : ℂ)⁻¹ * (Real.sinh (κ * (1 - t)) : ℂ))
        (fun t _ ↦ by
          have hd := (hasDerivAt_sinh_mul_one_sub κ t).const_mul (κ : ℂ)⁻¹
          convert hd using 1
          field_simp [hκ0])
        (hc_cosh1.intervalIntegrable r x)
      exact hftc.trans (by ring)
    have hterm1 :
        ∫ t in (0 : ℝ)..x, -(Real.cosh (κ * (1 - t)) : ℂ) * greenI₁ κ v t =
          (κ : ℂ)⁻¹ * (Real.sinh (κ * (1 - x)) : ℂ) * greenI₁ κ v x -
            (κ : ℂ)⁻¹ * ∫ r in (0 : ℝ)..x,
              (Real.sinh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r := by
      change ∫ t in (0 : ℝ)..x, -(Real.cosh (κ * (1 - t)) : ℂ) *
          ∫ r in (0 : ℝ)..t, (Real.sinh (κ * r) : ℂ) * unitExt v r = _
      rw [hswap1]
      have hcongr :
          ∫ r in (0 : ℝ)..x, ((Real.sinh (κ * r) : ℂ) * unitExt v r) *
              ∫ t in r..x, -(Real.cosh (κ * (1 - t)) : ℂ) =
            ∫ r in (0 : ℝ)..x, ((κ : ℂ)⁻¹ * (Real.sinh (κ * (1 - x)) : ℂ) *
                ((Real.sinh (κ * r) : ℂ) * unitExt v r) -
              (κ : ℂ)⁻¹ * ((Real.sinh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) *
                unitExt v r)) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [hinner1 r hr]
        ring
      rw [hcongr, intervalIntegral.integral_sub ((hhint1 0 x).const_mul _) (hhintJ.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [greenI₁]
    have hsplit_I2 : ∀ t ∈ uIcc (0 : ℝ) x,
        greenI₂ κ v t = (∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) +
          greenI₂ κ v x := by
      intro t _
      exact (intervalIntegral.integral_add_adjacent_intervals (hhint2 t x) (hhint2 x 1)).symm
    have hswap2 := intervalIntegral_mul_intervalIntegral_swap hx.1 (hhint2 0 x) hφ2
    have hinner2 : ∀ r ∈ uIcc (0 : ℝ) x,
        ∫ t in (0 : ℝ)..r, (Real.cosh (κ * t) : ℂ) = (κ : ℂ)⁻¹ * (Real.sinh (κ * r) : ℂ) := by
      intro r _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ (κ : ℂ)⁻¹ * (Real.sinh (κ * t) : ℂ))
        (fun t _ ↦ by
          refine ((hasDerivAt_sinh_mul κ t).const_mul (κ : ℂ)⁻¹).congr_deriv ?_
          field_simp [hκ0])
        (hc_cosh.intervalIntegrable 0 r)
      simpa using hftc
    have hinner2x :
        ∫ t in (0 : ℝ)..x, (Real.cosh (κ * t) : ℂ) = (κ : ℂ)⁻¹ * (Real.sinh (κ * x) : ℂ) :=
      hinner2 x (by simp)
    have hterm2 :
        ∫ t in (0 : ℝ)..x, (Real.cosh (κ * t) : ℂ) * greenI₂ κ v t =
          ((κ : ℂ)⁻¹ * ∫ r in (0 : ℝ)..x,
              (Real.sinh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) +
            (κ : ℂ)⁻¹ * (Real.sinh (κ * x) : ℂ) * greenI₂ κ v x := by
      have hcongr1 :
          ∫ t in (0 : ℝ)..x, (Real.cosh (κ * t) : ℂ) * greenI₂ κ v t =
            ∫ t in (0 : ℝ)..x, (((Real.cosh (κ * t) : ℂ) *
                (∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r)) +
              (Real.cosh (κ * t) : ℂ) * greenI₂ κ v x) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [hsplit_I2 t ht, mul_add]
      have hint_part1 :
          IntervalIntegrable (fun t ↦ (Real.cosh (κ * t) : ℂ) *
              ∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) volume 0 x := by
        have hc_prim : Continuous (fun t ↦
            ∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) := by
          have heq : (fun t ↦ ∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) =
              fun t ↦ (∫ r in (0 : ℝ)..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) -
                (∫ r in (0 : ℝ)..t, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) := by
            ext t
            exact (intervalIntegral.integral_interval_sub_left (hhint2 0 x) (hhint2 0 t)).symm
          rw [heq]
          exact continuous_const.sub (intervalIntegral.continuous_primitive (a := 0) hhint2)
        exact (hc_cosh.mul hc_prim).intervalIntegrable 0 x
      rw [hcongr1, intervalIntegral.integral_add hint_part1 (hφ2.mul_const _)]
      have hpart1_eq :
          ∫ t in (0 : ℝ)..x, (Real.cosh (κ * t) : ℂ) *
              ∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r =
            (κ : ℂ)⁻¹ * ∫ r in (0 : ℝ)..x,
              (Real.sinh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r := by
        have hcongr_swap :
            ∫ t in (0 : ℝ)..x, (Real.cosh (κ * t) : ℂ) *
                ∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r =
              ∫ r in (0 : ℝ)..x, ((Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) *
                  ∫ t in (0 : ℝ)..r, (Real.cosh (κ * t) : ℂ) := by
          have hs := hswap2.symm
          refine hs.trans ?_
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [mul_comm]
        rw [hcongr_swap]
        have hcongr2 :
            ∫ r in (0 : ℝ)..x, ((Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) *
                ∫ t in (0 : ℝ)..r, (Real.cosh (κ * t) : ℂ) =
              ∫ r in (0 : ℝ)..x, (κ : ℂ)⁻¹ *
                ((Real.sinh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [hinner2 r hr]
          ring
        rw [hcongr2, intervalIntegral.integral_const_mul]
      have hpart2_eq :
          ∫ t in (0 : ℝ)..x, (Real.cosh (κ * t) : ℂ) * greenI₂ κ v x =
            (κ : ℂ)⁻¹ * (Real.sinh (κ * x) : ℂ) * greenI₂ κ v x := by
        rw [intervalIntegral.integral_mul_const, hinner2x]
      rw [hpart1_eq, hpart2_eq]
    have hint_t1 :
        IntervalIntegrable (fun t ↦ -(Real.cosh (κ * (1 - t)) : ℂ) * greenI₁ κ v t) volume 0 x :=
      (hc_cosh1.mul (greenI₁_continuous κ v)).intervalIntegrable 0 x
    have hint_t2 :
        IntervalIntegrable (fun t ↦ (Real.cosh (κ * t) : ℂ) * greenI₂ κ v t) volume 0 x :=
      (hc_cosh.mul (greenI₂_continuous κ v)).intervalIntegrable 0 x
    unfold greenDeriv greenFun
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_t1 hint_t2,
      hterm1, hterm2]
    have hmul_inv :
        ((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ * (κ : ℂ)⁻¹ = ((2 * κ * Real.sinh κ : ℝ) : ℂ)⁻¹ := by
      push_cast
      rw [← mul_inv]
      congr 1
      ring
    calc ((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ *
          (((κ : ℂ)⁻¹ * (Real.sinh (κ * (1 - x)) : ℂ) * greenI₁ κ v x -
              (κ : ℂ)⁻¹ * ∫ r in (0 : ℝ)..x,
                (Real.sinh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) +
            (((κ : ℂ)⁻¹ * ∫ r in (0 : ℝ)..x,
                (Real.sinh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) +
              (κ : ℂ)⁻¹ * (Real.sinh (κ * x) : ℂ) * greenI₂ κ v x))
        = (((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ * (κ : ℂ)⁻¹) *
            ((Real.sinh (κ * (1 - x)) : ℂ) * greenI₁ κ v x +
              (Real.sinh (κ * x) : ℂ) * greenI₂ κ v x) := by ring
      _ = ((2 * κ * Real.sinh κ : ℝ) : ℂ)⁻¹ *
            ((Real.sinh (κ * (1 - x)) : ℂ) * greenI₁ κ v x +
              (Real.sinh (κ * x) : ℂ) * greenI₂ κ v x) := by rw [hmul_inv]
  intro x
  rcases le_total x 0 with hx0 | hx0
  · rw [intervalIntegral.integral_symm]
    have hder : ∫ t in x..0, greenDeriv κ v t = -greenFun κ v x := by
      have heq : EqOn (greenDeriv κ v)
          (fun t ↦ (((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ * greenI₂ κ v 0) * (Real.cosh (κ * t) : ℂ))
          (uIcc x 0) := by
        intro t ht
        rw [uIcc_of_le hx0] at ht
        simp only [greenDeriv, greenI₁_eq_zero_of_le_zero v ht.2, greenI₂_eq_zero_of_le_zero v ht.2,
          mul_zero, zero_add]
        ring
      rw [intervalIntegral.integral_congr heq]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ (((2 * κ * Real.sinh κ : ℝ) : ℂ)⁻¹ * greenI₂ κ v 0) *
          (Real.sinh (κ * t) : ℂ))
        (f' := fun t ↦ (((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ * greenI₂ κ v 0) *
          (Real.cosh (κ * t) : ℂ))
        (fun t _ ↦ by
          refine ((hasDerivAt_sinh_mul κ t).const_mul
            (((2 * κ * Real.sinh κ : ℝ) : ℂ)⁻¹ * greenI₂ κ v 0)).congr_deriv ?_
          push_cast
          field_simp [hκ0, hsinh])
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))).intervalIntegrable x 0)
      rw [hftc]
      simp only [mul_zero, Real.sinh_zero, Complex.ofReal_zero, greenFun,
        greenI₁_eq_zero_of_le_zero v hx0, greenI₂_eq_zero_of_le_zero v hx0, zero_add]
      ring
    rw [hder, neg_neg]
  rcases le_total x 1 with hx1 | hx1
  · exact hIcc x ⟨hx0, hx1⟩
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_deriv 0 1) (hint_deriv 1 x)
    rw [← hsplit, hIcc 1 (by simp), greenFun_one]
    have hder : ∫ t in (1 : ℝ)..x, greenDeriv κ v t = greenFun κ v x := by
      have heq : EqOn (greenDeriv κ v)
          (fun t ↦ (((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ * greenI₁ κ v 1) *
            (-(Real.cosh (κ * (1 - t)) : ℂ)))
          (uIcc 1 x) := by
        intro t ht
        rw [uIcc_of_le hx1] at ht
        simp only [greenDeriv, greenI₁_eq_one_of_one_le v ht.1, greenI₂_eq_zero_of_one_le v ht.1,
          mul_zero, add_zero]
        ring
      rw [intervalIntegral.integral_congr heq]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ (((2 * κ * Real.sinh κ : ℝ) : ℂ)⁻¹ * greenI₁ κ v 1) *
          (Real.sinh (κ * (1 - t)) : ℂ))
        (f' := fun t ↦ (((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ * greenI₁ κ v 1) *
          (-(Real.cosh (κ * (1 - t)) : ℂ)))
        (fun t _ ↦ by
          refine ((hasDerivAt_sinh_mul_one_sub κ t).const_mul
            (((2 * κ * Real.sinh κ : ℝ) : ℂ)⁻¹ * greenI₁ κ v 1)).congr_deriv ?_
          push_cast
          field_simp [hκ0, hsinh])
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_cosh.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).neg).intervalIntegrable
          1 x)
      rw [hftc]
      simp only [sub_self, mul_zero, Real.sinh_zero, Complex.ofReal_zero, sub_zero, greenFun,
        greenI₁_eq_one_of_one_le v hx1, greenI₂_eq_zero_of_one_le v hx1, add_zero]
      ring
    rw [zero_add, hder]

private lemma greenDeriv_sub_eq {κ : ℝ} (hκ : 0 < κ) (v : L2UnitInterval)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    greenDeriv κ v b - greenDeriv κ v a =
      ∫ t in a..b, ((κ : ℂ) ^ 2 * greenFun κ v t - (1 / 2 : ℂ) * (v : ℝ → ℂ) t) := by
  have hκ0 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hsinh : (Real.sinh κ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hκ).ne'
  have hcongr_v :
      ∫ t in a..b, ((κ : ℂ) ^ 2 * greenFun κ v t - (1 / 2 : ℂ) * (v : ℝ → ℂ) t) =
        ∫ t in a..b, ((κ : ℂ) ^ 2 * greenFun κ v t - (1 / 2 : ℂ) * unitExt v t) := by
    refine intervalIntegral_congr_of_ae_unitInterval ha hb ?_
    filter_upwards [unitExt_ae_eq v] with ξ hξ
    rw [hξ]
  rw [hcongr_v]
  have hint_g : ∀ x y : ℝ,
      IntervalIntegrable (fun t ↦ (κ : ℂ) ^ 2 * greenFun κ v t - (1 / 2 : ℂ) * unitExt v t)
        volume x y := by
    intro x y
    exact ((continuous_const.mul (greenFun_continuous κ v)).intervalIntegrable x y).sub
      ((unitExt_intervalIntegrable v x y).const_mul _)
  suffices h0x : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..x, ((κ : ℂ) ^ 2 * greenFun κ v t - (1 / 2 : ℂ) * unitExt v t) =
        greenDeriv κ v x - greenDeriv κ v 0 by
    have hsplit := intervalIntegral.integral_interval_sub_left (hint_g 0 b) (hint_g 0 a)
    rw [← hsplit, h0x b hb, h0x a ha]
    ring
  intro x hx
  have hc_sinh : Continuous (fun t : ℝ ↦ (Real.sinh (κ * t) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
  have hc_sinh1 : Continuous (fun t : ℝ ↦ (Real.sinh (κ * (1 - t)) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have hhint1 : ∀ p q : ℝ,
      IntervalIntegrable (fun t ↦ (Real.sinh (κ * t) : ℂ) * unitExt v t) volume p q :=
    fun p q ↦ (unitExt_intervalIntegrable v p q).continuousOn_mul hc_sinh.continuousOn
  have hhint2 : ∀ p q : ℝ,
      IntervalIntegrable (fun t ↦ (Real.sinh (κ * (1 - t)) : ℂ) * unitExt v t) volume p q :=
    fun p q ↦ (unitExt_intervalIntegrable v p q).continuousOn_mul hc_sinh1.continuousOn
  have hφ1 : IntervalIntegrable (fun t ↦ (Real.sinh (κ * (1 - t)) : ℂ)) volume 0 x :=
    hc_sinh1.intervalIntegrable 0 x
  have hφ2 : IntervalIntegrable (fun t ↦ (Real.sinh (κ * t) : ℂ)) volume 0 x :=
    hc_sinh.intervalIntegrable 0 x
  have hswap1 := intervalIntegral_mul_intervalIntegral_swap hx.1 hφ1 (hhint1 0 x)
  have hinner1 : ∀ r ∈ uIcc (0 : ℝ) x,
      ∫ t in r..x, (Real.sinh (κ * (1 - t)) : ℂ) =
        (κ : ℂ)⁻¹ * ((Real.cosh (κ * (1 - r)) : ℂ) - (Real.cosh (κ * (1 - x)) : ℂ)) := by
    intro r _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ -((κ : ℂ)⁻¹ * (Real.cosh (κ * (1 - t)) : ℂ)))
      (fun t _ ↦ by
        refine (((hasDerivAt_cosh_mul_one_sub κ t).const_mul (κ : ℂ)⁻¹).neg).congr_deriv ?_
        field_simp [hκ0])
      (hc_sinh1.intervalIntegrable r x)
    exact hftc.trans (by ring)
  have hhintJ1 : IntervalIntegrable
      (fun r ↦ (Real.sinh (κ * r) : ℂ) * (Real.cosh (κ * (1 - r)) : ℂ) * unitExt v r)
      volume 0 x :=
    (unitExt_intervalIntegrable v 0 x).continuousOn_mul
      (hc_sinh.mul (Complex.continuous_ofReal.comp
        (Real.continuous_cosh.comp
          (continuous_const.mul (continuous_const.sub continuous_id))))).continuousOn
  have hterm1 :
      ∫ t in (0 : ℝ)..x, (Real.sinh (κ * (1 - t)) : ℂ) * greenI₁ κ v t =
        ((κ : ℂ)⁻¹ * ∫ r in (0 : ℝ)..x,
            (Real.sinh (κ * r) : ℂ) * (Real.cosh (κ * (1 - r)) : ℂ) * unitExt v r) -
          (κ : ℂ)⁻¹ * (Real.cosh (κ * (1 - x)) : ℂ) * greenI₁ κ v x := by
    change ∫ t in (0 : ℝ)..x, (Real.sinh (κ * (1 - t)) : ℂ) *
        ∫ r in (0 : ℝ)..t, (Real.sinh (κ * r) : ℂ) * unitExt v r = _
    rw [hswap1]
    have hcongr :
        ∫ r in (0 : ℝ)..x, ((Real.sinh (κ * r) : ℂ) * unitExt v r) *
            ∫ t in r..x, (Real.sinh (κ * (1 - t)) : ℂ) =
          ∫ r in (0 : ℝ)..x, ((κ : ℂ)⁻¹ *
              ((Real.sinh (κ * r) : ℂ) * (Real.cosh (κ * (1 - r)) : ℂ) * unitExt v r) -
            (κ : ℂ)⁻¹ * (Real.cosh (κ * (1 - x)) : ℂ) *
              ((Real.sinh (κ * r) : ℂ) * unitExt v r)) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [hinner1 r hr]
      ring
    rw [hcongr, intervalIntegral.integral_sub (hhintJ1.const_mul _) ((hhint1 0 x).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [greenI₁]
  have hsplit_I2 : ∀ t ∈ uIcc (0 : ℝ) x,
      greenI₂ κ v t = (∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) +
        greenI₂ κ v x :=
    fun t _ ↦ (intervalIntegral.integral_add_adjacent_intervals (hhint2 t x) (hhint2 x 1)).symm
  have hswap2 := intervalIntegral_mul_intervalIntegral_swap hx.1 (hhint2 0 x) hφ2
  have hinner2 : ∀ r ∈ uIcc (0 : ℝ) x,
      ∫ t in (0 : ℝ)..r, (Real.sinh (κ * t) : ℂ) =
        (κ : ℂ)⁻¹ * ((Real.cosh (κ * r) : ℂ) - 1) := by
    intro r _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ (κ : ℂ)⁻¹ * (Real.cosh (κ * t) : ℂ))
      (fun t _ ↦ by
        refine ((hasDerivAt_cosh_mul κ t).const_mul (κ : ℂ)⁻¹).congr_deriv ?_
        field_simp [hκ0])
      (hc_sinh.intervalIntegrable 0 r)
    simp only [mul_zero, Real.cosh_zero, Complex.ofReal_one, mul_one] at hftc
    exact hftc.trans (by ring)
  have hinner2x :
      ∫ t in (0 : ℝ)..x, (Real.sinh (κ * t) : ℂ) =
        (κ : ℂ)⁻¹ * ((Real.cosh (κ * x) : ℂ) - 1) :=
    hinner2 x (by simp)
  have hhintJ2 : IntervalIntegrable
      (fun r ↦ (Real.cosh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r)
      volume 0 x :=
    (unitExt_intervalIntegrable v 0 x).continuousOn_mul
      ((Complex.continuous_ofReal.comp
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).mul hc_sinh1).continuousOn
  have hterm2 :
      ∫ t in (0 : ℝ)..x, (Real.sinh (κ * t) : ℂ) * greenI₂ κ v t =
        ((κ : ℂ)⁻¹ * ((∫ r in (0 : ℝ)..x,
            (Real.cosh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) -
          (∫ r in (0 : ℝ)..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r))) +
        (κ : ℂ)⁻¹ * ((Real.cosh (κ * x) : ℂ) - 1) * greenI₂ κ v x := by
    have hcongr1 :
        ∫ t in (0 : ℝ)..x, (Real.sinh (κ * t) : ℂ) * greenI₂ κ v t =
          ∫ t in (0 : ℝ)..x, (((Real.sinh (κ * t) : ℂ) *
              (∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r)) +
            (Real.sinh (κ * t) : ℂ) * greenI₂ κ v x) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [hsplit_I2 t ht, mul_add]
    have hint_part1 :
        IntervalIntegrable (fun t ↦ (Real.sinh (κ * t) : ℂ) *
            ∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) volume 0 x := by
      have hc_prim : Continuous (fun t ↦
          ∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) := by
        have heq : (fun t ↦ ∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) =
            fun t ↦ (∫ r in (0 : ℝ)..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) -
              (∫ r in (0 : ℝ)..t, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) := by
          ext t
          exact (intervalIntegral.integral_interval_sub_left (hhint2 0 x) (hhint2 0 t)).symm
        rw [heq]
        exact continuous_const.sub (intervalIntegral.continuous_primitive (a := 0) hhint2)
      exact (hc_sinh.mul hc_prim).intervalIntegrable 0 x
    rw [hcongr1, intervalIntegral.integral_add hint_part1 (hφ2.mul_const _)]
    have hpart1_eq :
        ∫ t in (0 : ℝ)..x, (Real.sinh (κ * t) : ℂ) *
            ∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r =
          (κ : ℂ)⁻¹ * ((∫ r in (0 : ℝ)..x,
              (Real.cosh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) -
            (∫ r in (0 : ℝ)..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r)) := by
      have hcongr_swap :
          ∫ t in (0 : ℝ)..x, (Real.sinh (κ * t) : ℂ) *
              ∫ r in t..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r =
            ∫ r in (0 : ℝ)..x, ((Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) *
                ∫ t in (0 : ℝ)..r, (Real.sinh (κ * t) : ℂ) := by
        have hs := hswap2.symm
        refine hs.trans ?_
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [mul_comm]
      rw [hcongr_swap]
      have hcongr2 :
          ∫ r in (0 : ℝ)..x, ((Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) *
              ∫ t in (0 : ℝ)..r, (Real.sinh (κ * t) : ℂ) =
            ∫ r in (0 : ℝ)..x, ((κ : ℂ)⁻¹ *
                ((Real.cosh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) -
              (κ : ℂ)⁻¹ * ((Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r)) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [hinner2 r hr]
        ring
      rw [hcongr2, intervalIntegral.integral_sub (hhintJ2.const_mul _) ((hhint2 0 x).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    have hpart2_eq :
        ∫ t in (0 : ℝ)..x, (Real.sinh (κ * t) : ℂ) * greenI₂ κ v x =
          (κ : ℂ)⁻¹ * ((Real.cosh (κ * x) : ℂ) - 1) * greenI₂ κ v x := by
      rw [intervalIntegral.integral_mul_const, hinner2x]
    rw [hpart1_eq, hpart2_eq]
  have hsinh_add :
      (∫ r in (0 : ℝ)..x,
          (Real.sinh (κ * r) : ℂ) * (Real.cosh (κ * (1 - r)) : ℂ) * unitExt v r) +
        (∫ r in (0 : ℝ)..x,
          (Real.cosh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) =
        (Real.sinh κ : ℂ) * ∫ r in (0 : ℝ)..x, unitExt v r := by
    rw [← intervalIntegral.integral_add hhintJ1 hhintJ2]
    have hcongr :
        ∫ r in (0 : ℝ)..x,
            ((Real.sinh (κ * r) : ℂ) * (Real.cosh (κ * (1 - r)) : ℂ) * unitExt v r +
              (Real.cosh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) =
          ∫ r in (0 : ℝ)..x, (Real.sinh κ : ℂ) * unitExt v r := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hid : Real.sinh (κ * r) * Real.cosh (κ * (1 - r)) +
          Real.cosh (κ * r) * Real.sinh (κ * (1 - r)) = Real.sinh κ := by
        rw [← Real.sinh_add]
        congr 1
        ring
      have hidC : (Real.sinh (κ * r) : ℂ) * (Real.cosh (κ * (1 - r)) : ℂ) +
          (Real.cosh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) = (Real.sinh κ : ℂ) := by
        exact_mod_cast hid
      calc (Real.sinh (κ * r) : ℂ) * (Real.cosh (κ * (1 - r)) : ℂ) * unitExt v r +
            (Real.cosh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r
          = ((Real.sinh (κ * r) : ℂ) * (Real.cosh (κ * (1 - r)) : ℂ) +
              (Real.cosh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ)) * unitExt v r := by ring
        _ = (Real.sinh κ : ℂ) * unitExt v r := by rw [hidC]
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hI2_diff :
      ∫ r in (0 : ℝ)..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r =
        greenI₂ κ v 0 - greenI₂ κ v x := by
    have hs := intervalIntegral.integral_add_adjacent_intervals (hhint2 0 x) (hhint2 x 1)
    exact eq_sub_of_add_eq hs
  have hint_t1 :
      IntervalIntegrable (fun t ↦ (Real.sinh (κ * (1 - t)) : ℂ) * greenI₁ κ v t) volume 0 x :=
    (hc_sinh1.mul (greenI₁_continuous κ v)).intervalIntegrable 0 x
  have hint_t2 :
      IntervalIntegrable (fun t ↦ (Real.sinh (κ * t) : ℂ) * greenI₂ κ v t) volume 0 x :=
    (hc_sinh.mul (greenI₂_continuous κ v)).intervalIntegrable 0 x
  have hint_gf : IntervalIntegrable (fun t ↦ (κ : ℂ) ^ 2 * greenFun κ v t) volume 0 x :=
    (continuous_const.mul (greenFun_continuous κ v)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_sub hint_gf ((unitExt_intervalIntegrable v 0 x).const_mul _)]
  have hgf_eq : ∫ t in (0 : ℝ)..x, (κ : ℂ) ^ 2 * greenFun κ v t =
      ((κ : ℂ) ^ 2 * ((2 * κ * Real.sinh κ : ℝ) : ℂ)⁻¹) *
        ((∫ t in (0 : ℝ)..x, (Real.sinh (κ * (1 - t)) : ℂ) * greenI₁ κ v t) +
          (∫ t in (0 : ℝ)..x, (Real.sinh (κ * t) : ℂ) * greenI₂ κ v t)) := by
    rw [← intervalIntegral.integral_add hint_t1 hint_t2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [greenFun]
    ring
  rw [hgf_eq, hterm1, hterm2, intervalIntegral.integral_const_mul]
  have hcoeff :
      (κ : ℂ) ^ 2 * ((2 * κ * Real.sinh κ : ℝ) : ℂ)⁻¹ * (κ : ℂ)⁻¹ =
        ((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ := by
    push_cast
    field_simp [hκ0, hsinh]
  have hhalf : ((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ * (Real.sinh κ : ℂ) = (1 / 2 : ℂ) := by
    have hcsinh : Complex.sinh (κ : ℂ) ≠ 0 := by
      simpa [Complex.ofReal_sinh] using hsinh
    push_cast
    field_simp [hcsinh]
  calc ((κ : ℂ) ^ 2 * ((2 * κ * Real.sinh κ : ℝ) : ℂ)⁻¹) *
        ((((κ : ℂ)⁻¹ * ∫ r in (0 : ℝ)..x,
              (Real.sinh (κ * r) : ℂ) * (Real.cosh (κ * (1 - r)) : ℂ) * unitExt v r) -
            (κ : ℂ)⁻¹ * (Real.cosh (κ * (1 - x)) : ℂ) * greenI₁ κ v x) +
          (((κ : ℂ)⁻¹ * ((∫ r in (0 : ℝ)..x,
              (Real.cosh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) -
            (∫ r in (0 : ℝ)..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r))) +
          (κ : ℂ)⁻¹ * ((Real.cosh (κ * x) : ℂ) - 1) * greenI₂ κ v x)) -
        (1 / 2 : ℂ) * (∫ t in (0 : ℝ)..x, unitExt v t)
      = ((κ : ℂ) ^ 2 * ((2 * κ * Real.sinh κ : ℝ) : ℂ)⁻¹ * (κ : ℂ)⁻¹) *
          (((∫ r in (0 : ℝ)..x,
              (Real.sinh (κ * r) : ℂ) * (Real.cosh (κ * (1 - r)) : ℂ) * unitExt v r) +
            (∫ r in (0 : ℝ)..x,
              (Real.cosh (κ * r) : ℂ) * (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r)) +
            (-(Real.cosh (κ * (1 - x)) : ℂ) * greenI₁ κ v x -
              (∫ r in (0 : ℝ)..x, (Real.sinh (κ * (1 - r)) : ℂ) * unitExt v r) +
              ((Real.cosh (κ * x) : ℂ) - 1) * greenI₂ κ v x)) -
          (1 / 2 : ℂ) * (∫ t in (0 : ℝ)..x, unitExt v t) := by ring
    _ = ((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ *
          ((Real.sinh κ : ℂ) * (∫ r in (0 : ℝ)..x, unitExt v r) +
            (-(Real.cosh (κ * (1 - x)) : ℂ) * greenI₁ κ v x - (greenI₂ κ v 0 - greenI₂ κ v x) +
              ((Real.cosh (κ * x) : ℂ) - 1) * greenI₂ κ v x)) -
          (1 / 2 : ℂ) * (∫ t in (0 : ℝ)..x, unitExt v t) := by
        rw [hcoeff, hsinh_add, hI2_diff]
    _ = (((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ * (Real.sinh κ : ℂ) - (1 / 2 : ℂ)) *
            (∫ r in (0 : ℝ)..x, unitExt v r) +
          ((2 * Real.sinh κ : ℝ) : ℂ)⁻¹ *
            (-(Real.cosh (κ * (1 - x)) : ℂ) * greenI₁ κ v x +
              (Real.cosh (κ * x) : ℂ) * greenI₂ κ v x - greenI₂ κ v 0) := by ring
    _ = greenDeriv κ v x - greenDeriv κ v 0 := by
        rw [hhalf, sub_self, zero_mul, zero_add]
        simp only [greenDeriv, greenI₁, intervalIntegral.integral_same, mul_zero,
          Real.cosh_zero, Complex.ofReal_one, one_mul, zero_add]
        ring

private noncomputable def dirichletGreenFun (s : ℝ) (v : L2UnitInterval) : L2UnitInterval :=
  (memLp_two_of_continuousOn
    (greenFun_continuous (Real.sqrt (s / 2)) v).continuousOn).toLp
    (greenFun (Real.sqrt (s / 2)) v)

private lemma dirichletGreenFun_isPair {s : ℝ} (hs : 0 < s) (v : L2UnitInterval) :
    IsDirichletLaplacianPair (dirichletGreenFun s v)
      (((s / 2 : ℂ) • dirichletGreenFun s v) - (1 / 2 : ℂ) • v) := by
  have hκ : 0 < Real.sqrt (s / 2) := Real.sqrt_pos.mpr (by positivity)
  have hκ2 : (Real.sqrt (s / 2) : ℂ) ^ 2 = (s / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hmemLp := memLp_two_of_continuousOn (greenFun_continuous (Real.sqrt (s / 2)) v).continuousOn
  refine ⟨greenFun (Real.sqrt (s / 2)) v, greenDeriv (Real.sqrt (s / 2)) v, ?_,
    greenFun_zero (Real.sqrt (s / 2)) v, greenFun_one (Real.sqrt (s / 2)) v, ?_, ?_⟩
  · exact MemLp.coeFn_toLp hmemLp
  · intro ξ _
    exact greenFun_hasDerivAt hκ v ξ
  · intro a ha b hb
    rw [greenDeriv_sub_eq hκ v ha hb]
    refine intervalIntegral_congr_of_ae_unitInterval ha hb ?_
    have hae_u : (dirichletGreenFun s v : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
        greenFun (Real.sqrt (s / 2)) v := MemLp.coeFn_toLp hmemLp
    have hae_sub := Lp.coeFn_sub
      ((s / 2 : ℂ) • dirichletGreenFun s v) ((1 / 2 : ℂ) • v)
    have hae_smul1 := Lp.coeFn_smul (s / 2 : ℂ) (dirichletGreenFun s v)
    have hae_smul2 := Lp.coeFn_smul (1 / 2 : ℂ) v
    filter_upwards [hae_u, hae_sub, hae_smul1, hae_smul2] with ξ h1 h2 h3 h4
    rw [h2, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hκ2]
    change _ = (s / 2 : ℂ) * (dirichletGreenFun s v : ℝ → ℂ) ξ - (1 / 2 : ℂ) * (v : ℝ → ℂ) ξ
    rw [h1]

private lemma dirichletGreenFun_mem_domain {s : ℝ} (hs : 0 < s) (v : L2UnitInterval) :
    dirichletGreenFun s v ∈ dirichletLaplacian.domain :=
  ⟨_, dirichletGreenFun_isPair hs v⟩

private lemma dirichletGreenFun_eq {s : ℝ} (hs : 0 < s) (v : L2UnitInterval) :
    (s : ℂ) • dirichletGreenFun s v -
      (2 : ℂ) • dirichletLaplacian ⟨dirichletGreenFun s v, dirichletGreenFun_mem_domain hs v⟩ =
        v := by
  have hAd : dirichletLaplacian ⟨dirichletGreenFun s v, dirichletGreenFun_mem_domain hs v⟩ =
      ((s / 2 : ℂ) • dirichletGreenFun s v) - (1 / 2 : ℂ) • v :=
    dirichletLaplacian_apply_eq (dirichletGreenFun_isPair hs v)
  rw [hAd, smul_sub, smul_smul, smul_smul]
  have h2s : (2 : ℂ) * ((s : ℂ) / 2) = (s : ℂ) := by ring
  have h2h : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
  rw [h2s, h2h, one_smul]
  abel

private lemma dirichlet_two_sub_norm_le {s : ℝ} (hs : 0 < s) (u : dirichletLaplacian.domain) :
    ‖(u : L2UnitInterval)‖ ≤
      (1 / s) * ‖(s : ℂ) • (u : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u‖ := by
  let v := (s : ℂ) • (u : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u
  have hre : s * ‖(u : L2UnitInterval)‖ ^ 2 ≤ (⟪v, (u : L2UnitInterval)⟫_ℂ).re := by
    have hinner : ⟪v, (u : L2UnitInterval)⟫_ℂ =
        (s : ℂ) * ⟪(u : L2UnitInterval), (u : L2UnitInterval)⟫_ℂ -
          2 * ⟪dirichletLaplacian u, (u : L2UnitInterval)⟫_ℂ := by
      dsimp only [v]
      rw [inner_sub_left, inner_smul_left, inner_smul_left]
      simp only [Complex.conj_ofReal, map_ofNat]
    have hself : ⟪(u : L2UnitInterval), (u : L2UnitInterval)⟫_ℂ =
        (‖(u : L2UnitInterval)‖ ^ 2 : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hinner, hself, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hdiss := dirichletLaplacian_dissipative u
    have h2re : (2 * ⟪dirichletLaplacian u, (u : L2UnitInterval)⟫_ℂ).re =
        2 * (⟪dirichletLaplacian u, (u : L2UnitInterval)⟫_ℂ).re := by
      simp [Complex.mul_re]
    linarith
  have hcs : (⟪v, (u : L2UnitInterval)⟫_ℂ).re ≤ ‖v‖ * ‖(u : L2UnitInterval)‖ :=
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
      (norm_inner_le_norm v (u : L2UnitInterval))
  by_cases hu : ‖(u : L2UnitInterval)‖ = 0
  · rw [hu]
    positivity
  · have hpos : 0 < ‖(u : L2UnitInterval)‖ :=
      lt_of_le_of_ne (norm_nonneg (u : L2UnitInterval)) (Ne.symm hu)
    have hmul : s * ‖(u : L2UnitInterval)‖ ≤ ‖v‖ := by
      nlinarith [hre, hcs]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hs]
    linarith

/-- Explicit bounded inverse `(s I - 2 A_d)⁻¹ : L²(0, 1) →L[ℂ] L²(0, 1)` for `s > 0`,
constructed via the Dirichlet Green's function. -/
noncomputable def dirichletResolvent (s : ℝ) (hs : 0 < s) : L2UnitInterval →L[ℂ] L2UnitInterval :=
  LinearMap.mkContinuous
    { toFun := dirichletGreenFun s
      map_add' := fun v₁ v₂ ↦ by
        let u₁ : dirichletLaplacian.domain :=
          ⟨dirichletGreenFun s v₁, dirichletGreenFun_mem_domain hs v₁⟩
        let u₂ : dirichletLaplacian.domain :=
          ⟨dirichletGreenFun s v₂, dirichletGreenFun_mem_domain hs v₂⟩
        let u₁₂ : dirichletLaplacian.domain :=
          ⟨dirichletGreenFun s (v₁ + v₂), dirichletGreenFun_mem_domain hs (v₁ + v₂)⟩
        have hdiff : ‖((u₁₂ - (u₁ + u₂) : dirichletLaplacian.domain) : L2UnitInterval)‖ ≤
            (1 / s) * ‖(s : ℂ) • ((u₁₂ - (u₁ + u₂) : dirichletLaplacian.domain) : L2UnitInterval) -
              (2 : ℂ) • dirichletLaplacian (u₁₂ - (u₁ + u₂))‖ :=
          dirichlet_two_sub_norm_le hs (u₁₂ - (u₁ + u₂))
        have hzero : (s : ℂ) • ((u₁₂ - (u₁ + u₂) : dirichletLaplacian.domain) : L2UnitInterval) -
            (2 : ℂ) • dirichletLaplacian (u₁₂ - (u₁ + u₂)) = 0 := by
          rw [dirichletLaplacian.map_sub, dirichletLaplacian.map_add,
            Submodule.coe_sub, Submodule.coe_add]
          have e12 : (s : ℂ) • (u₁₂ : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u₁₂ =
              v₁ + v₂ := dirichletGreenFun_eq hs (v₁ + v₂)
          have e1 : (s : ℂ) • (u₁ : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u₁ = v₁ :=
            dirichletGreenFun_eq hs v₁
          have e2 : (s : ℂ) • (u₂ : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u₂ = v₂ :=
            dirichletGreenFun_eq hs v₂
          calc (s : ℂ) • ((u₁₂ : L2UnitInterval) -
                  ((u₁ : L2UnitInterval) + (u₂ : L2UnitInterval))) -
                (2 : ℂ) • (dirichletLaplacian u₁₂ - (dirichletLaplacian u₁ + dirichletLaplacian u₂))
              = ((s : ℂ) • (u₁₂ : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u₁₂) -
                  (((s : ℂ) • (u₁ : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u₁) +
                    ((s : ℂ) • (u₂ : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u₂)) := by
                simp only [smul_sub, smul_add]
                abel
            _ = (v₁ + v₂) - (v₁ + v₂) := by rw [e12, e1, e2]
            _ = 0 := sub_self _
        rw [hzero, norm_zero, mul_zero] at hdiff
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hdiff)
      map_smul' := fun c v ↦ by
        let u : dirichletLaplacian.domain :=
          ⟨dirichletGreenFun s v, dirichletGreenFun_mem_domain hs v⟩
        let ucv : dirichletLaplacian.domain :=
          ⟨dirichletGreenFun s (c • v), dirichletGreenFun_mem_domain hs (c • v)⟩
        have hdiff : ‖((ucv - c • u : dirichletLaplacian.domain) : L2UnitInterval)‖ ≤
            (1 / s) * ‖(s : ℂ) • ((ucv - c • u : dirichletLaplacian.domain) : L2UnitInterval) -
              (2 : ℂ) • dirichletLaplacian (ucv - c • u)‖ :=
          dirichlet_two_sub_norm_le hs (ucv - c • u)
        have hzero : (s : ℂ) • ((ucv - c • u : dirichletLaplacian.domain) : L2UnitInterval) -
            (2 : ℂ) • dirichletLaplacian (ucv - c • u) = 0 := by
          rw [dirichletLaplacian.map_sub, dirichletLaplacian.map_smul,
            Submodule.coe_sub, Submodule.coe_smul]
          have ecv : (s : ℂ) • (ucv : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian ucv =
              c • v := dirichletGreenFun_eq hs (c • v)
          have ev : (s : ℂ) • (u : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u = v :=
            dirichletGreenFun_eq hs v
          calc (s : ℂ) • ((ucv : L2UnitInterval) - c • (u : L2UnitInterval)) -
                (2 : ℂ) • (dirichletLaplacian ucv - c • dirichletLaplacian u)
              = ((s : ℂ) • (ucv : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian ucv) -
                  c • ((s : ℂ) • (u : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u) := by
                simp only [smul_sub, smul_comm c]
                abel
            _ = c • v - c • v := by rw [ecv, ev]
            _ = 0 := sub_self _
        rw [hzero, norm_zero, mul_zero] at hdiff
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hdiff) }
    (1 / s)
    (fun v ↦ by
      let u : dirichletLaplacian.domain :=
        ⟨dirichletGreenFun s v, dirichletGreenFun_mem_domain hs v⟩
      have hle := dirichlet_two_sub_norm_le hs u
      change ‖dirichletGreenFun s v‖ ≤
        (1 / s) * ‖(s : ℂ) • (u : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u‖ at hle
      rw [dirichletGreenFun_eq hs v] at hle
      exact hle)

theorem dirichletResolvent_mem_domain {s : ℝ} (hs : 0 < s) (v : L2UnitInterval) :
    dirichletResolvent s hs v ∈ dirichletLaplacian.domain :=
  dirichletGreenFun_mem_domain hs v

theorem dirichletResolvent_spec {s : ℝ} (hs : 0 < s) (v : L2UnitInterval) :
    (s : ℂ) • dirichletResolvent s hs v -
        (2 : ℂ) • dirichletLaplacian ⟨dirichletResolvent s hs v,
          dirichletResolvent_mem_domain hs v⟩ = v :=
  dirichletGreenFun_eq hs v

theorem dirichletResolvent_left_inv {s : ℝ} (hs : 0 < s) (u : dirichletLaplacian.domain) :
    dirichletResolvent s hs ((s : ℂ) • (u : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u) =
      (u : L2UnitInterval) := by
  let v := (s : ℂ) • (u : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian u
  let w : dirichletLaplacian.domain :=
    ⟨dirichletResolvent s hs v, dirichletResolvent_mem_domain hs v⟩
  have hdiff := dirichlet_two_sub_norm_le hs (w - u)
  have hzero : (s : ℂ) • ((w - u : dirichletLaplacian.domain) : L2UnitInterval) -
      (2 : ℂ) • dirichletLaplacian (w - u) = 0 := by
    rw [dirichletLaplacian.map_sub, Submodule.coe_sub]
    have ew := dirichletResolvent_spec hs v
    calc (s : ℂ) • ((w : L2UnitInterval) - (u : L2UnitInterval)) -
          (2 : ℂ) • (dirichletLaplacian w - dirichletLaplacian u)
        = ((s : ℂ) • (w : L2UnitInterval) - (2 : ℂ) • dirichletLaplacian w) - v := by
          dsimp only [v]
          simp only [smul_sub]
          abel
      _ = v - v := by rw [ew]
      _ = 0 := sub_self _
  rw [hzero, norm_zero, mul_zero] at hdiff
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hdiff)

/-- `dirichletLaplacian` is a closed operator on `L²(0, 1)`. -/
theorem dirichletLaplacian_isClosed : dirichletLaplacian.IsClosed := by
  let R := dirichletResolvent 2 (by norm_num)
  let F : L2UnitInterval × L2UnitInterval → L2UnitInterval :=
    fun p ↦ R ((2 : ℂ) • (p.1 - p.2)) - p.1
  have hF_cont : Continuous F :=
    (R.continuous.comp ((continuous_const_smul (2 : ℂ)).comp
      (continuous_fst.sub continuous_snd))).sub continuous_fst
  have hgraph : (dirichletLaplacian.graph : Set (L2UnitInterval × L2UnitInterval)) =
      F ⁻¹' ({0} : Set L2UnitInterval) := by
    ext ⟨u, w⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage,
      Set.mem_singleton_iff, F, sub_eq_zero]
    constructor
    · rintro ⟨⟨x, hx⟩, h1, h2⟩
      dsimp only at h1 h2
      subst h1
      subst h2
      have hleft := dirichletResolvent_left_inv (s := 2) (by norm_num) ⟨x, hx⟩
      have hsmul : (2 : ℂ) • (x - dirichletLaplacian ⟨x, hx⟩) =
          ((2 : ℝ) : ℂ) • (⟨x, hx⟩ : dirichletLaplacian.domain).1 -
            (2 : ℂ) • dirichletLaplacian ⟨x, hx⟩ := by
        rw [smul_sub]
        rfl
      rw [hsmul]
      exact hleft
    · intro hEq
      have hu_mem : u ∈ dirichletLaplacian.domain := by
        have hmem := dirichletResolvent_mem_domain (s := 2) (by norm_num) ((2 : ℂ) • (u - w))
        rwa [hEq] at hmem
      refine ⟨⟨u, hu_mem⟩, rfl, ?_⟩
      have hspec := dirichletResolvent_spec (s := 2) (by norm_num) ((2 : ℂ) • (u - w))
      have hR : R ((2 : ℂ) • (u - w)) = u := hEq
      have hsub_eq :
          (⟨R ((2 : ℂ) • (u - w)),
              dirichletResolvent_mem_domain (s := 2) (by norm_num) ((2 : ℂ) • (u - w))⟩ :
            dirichletLaplacian.domain) = ⟨u, hu_mem⟩ :=
        Subtype.ext hR
      change ((2 : ℂ) • R ((2 : ℂ) • (u - w))) - (2 : ℂ) • dirichletLaplacian
          ⟨R ((2 : ℂ) • (u - w)),
            dirichletResolvent_mem_domain (s := 2) (by norm_num) ((2 : ℂ) • (u - w))⟩ =
          (2 : ℂ) • (u - w) at hspec
      rw [hsub_eq, hR] at hspec
      have h2w : (2 : ℂ) • dirichletLaplacian ⟨u, hu_mem⟩ = (2 : ℂ) • w := by
        rw [smul_sub] at hspec
        exact sub_right_inj.mp hspec
      have hsub : (2 : ℂ) • (dirichletLaplacian ⟨u, hu_mem⟩ - w) = 0 := by
        rw [smul_sub, h2w, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  change IsClosed (dirichletLaplacian.graph : Set (L2UnitInterval × L2UnitInterval))
  rw [hgraph]
  exact isClosed_singleton.preimage hF_cont

end Papers.arxiv_2611_12721

end

