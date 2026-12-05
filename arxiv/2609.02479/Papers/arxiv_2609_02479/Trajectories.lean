module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Jun Dong, "Accelerated
   Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms
   for Comonotone Inclusions", arXiv:2609.02479, https://arxiv.org/abs/2609.02479. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Hilbert-Space Absolutely Continuous Trajectories and Local Absolute Continuity Calculus

Continuous-time trajectory calculus under standard Lean axioms for general real Banach and
Hilbert spaces (without finite-dimensionality or separability assumptions):

1. **Hilbert-space absolute continuity and Komura's theorem**: equivalence of Bochner-integral
   representation, $L^1$ distributional differentiability, and $\varepsilon$-$\eta$ absolute
   continuity on $[0, b]$ together with almost-everywhere differentiability on arbitrary complete
   real Hilbert spaces.
2. **Local absolute continuity calculus (`IsLocallyACOnIci`) on $[t_0, +\infty)$**: subinterval
   restriction, continuity, Lipschitz and $C^1$ compositions, vector-space and scalar-product
   operations, nonvanishing reciprocals and quotients, $C^1$-to-local-AC embedding, Banach
   integral reconstruction, and Hilbert-space almost-everywhere product rules.

## Main declarations

* `HasBochnerIntegralRep`, `HasL1DistributionalDeriv`: Bochner-integral and $L^1$ distributional
  characterizations of absolute continuity on $[0, b]$.
* `exists_bochner_deriv_of_absolutelyContinuousOnInterval`,
  `ae_differentiableAt_of_absolutelyContinuousOnInterval`, `tfae_absolutelyContinuous_hilbert`:
  Komura's Radon–Nikodym theorem and three-way equivalence on arbitrary complete real Hilbert
  spaces.
* `IsLocallyACOnIci` and its calculus API (`absolutelyContinuousOnInterval`,
  `absolutelyContinuousOnInterval_subinterval`, `mono`, `continuousOn`, `comp_lipschitzWith`,
  `comp_lipschitzOnWith`, `comp_lipschitzOnWith_Icc`, `add`, `sub`, `neg`, `const_smul`, `smul`,
  `comp_of_contDiffAt`, `inv`, `div`, `isLocallyACOnIci_of_contDiffOn`,
  `isLocallyACOnIci_of_eq_add_intervalIntegral`, `inner`, `ae_hasDerivAt`,
  `locallyIntegrableOn_deriv`, `eq_add_intervalIntegral`, `ae_hasDerivAt_smul`,
  `ae_hasDerivAt_inner`).

## Source correspondence

* `main.tex` (`arXiv:2609.02479`):
  * Definition 2.3 (`\label{def:absolute_continuity}`, lines 254–266):
    `HasBochnerIntegralRep`, `HasL1DistributionalDeriv`, `tfae_absolutelyContinuous_hilbert`,
    `ae_differentiableAt_of_absolutelyContinuousOnInterval`,
    `exists_bochner_deriv_of_absolutelyContinuousOnInterval`, `IsLocallyACOnIci`.

## Formalization notes

None in this module (see `Papers/arxiv-2609.02479/CaratheodoryOpial.lean` and
`README.md#formalization-notes` for global Carathéodory uniqueness).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_02479

/-! ### 1. Hilbert-space absolute continuity and Komura's Radon–Nikodym theorem -/

section AbsoluteContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bochner-integral representation on `[0, b]`: there exists `y ∈ L¹([0, b]; H)` such that
`x t = x 0 + ∫ s in 0..t, y s` for every `t ∈ [0, b]`. -/
def HasBochnerIntegralRep (x : ℝ → H) (b : ℝ) : Prop :=
  ∃ y : ℝ → H, IntegrableOn y (Icc 0 b) volume ∧
    ∀ t ∈ Icc 0 b, x t = x 0 + ∫ s in (0 : ℝ)..t, y s

/-- Definitional unfolding of `HasBochnerIntegralRep`. -/
theorem hasBochnerIntegralRep_def (x : ℝ → H) (b : ℝ) :
    HasBochnerIntegralRep x b =
      (∃ y : ℝ → H, IntegrableOn y (Icc 0 b) volume ∧
        ∀ t ∈ Icc 0 b, x t = x 0 + ∫ s in (0 : ℝ)..t, y s) := rfl

/-- Characterization of `HasBochnerIntegralRep` by an integrable Bochner density on `[0, b]`. -/
@[simp, grind =]
theorem hasBochnerIntegralRep_iff (x : ℝ → H) (b : ℝ) :
    HasBochnerIntegralRep x b ↔
      ∃ y : ℝ → H, IntegrableOn y (Icc 0 b) volume ∧
        ∀ t ∈ Icc 0 b, x t = x 0 + ∫ s in (0 : ℝ)..t, y s := Iff.rfl

/-- $L^1$ distributional-derivative characterization on `[0, b]`: `x` is continuous on `[0, b]` and
admits `y ∈ L¹([0, b]; H)` satisfying `∫_0^b φ'(t) • x(t) dt = -∫_0^b φ(t) • y(t) dt` for every
smooth test function `φ` supported in `(0, b)`. -/
def HasL1DistributionalDeriv (x : ℝ → H) (b : ℝ) : Prop :=
  ContinuousOn x (Icc 0 b) ∧ ∃ y : ℝ → H, IntegrableOn y (Icc 0 b) volume ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ t ∉ Ioo 0 b, φ t = 0) →
      ∫ t in (0 : ℝ)..b, deriv φ t • x t = -∫ t in (0 : ℝ)..b, φ t • y t

/-- Definitional unfolding of `HasL1DistributionalDeriv`. -/
theorem hasL1DistributionalDeriv_def (x : ℝ → H) (b : ℝ) :
    HasL1DistributionalDeriv x b =
      (ContinuousOn x (Icc 0 b) ∧ ∃ y : ℝ → H, IntegrableOn y (Icc 0 b) volume ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ t ∉ Ioo 0 b, φ t = 0) →
          ∫ t in (0 : ℝ)..b, deriv φ t • x t = -∫ t in (0 : ℝ)..b, φ t • y t) := rfl

/-- Equivalence characterization of `HasL1DistributionalDeriv`. -/
@[simp, grind =]
theorem hasL1DistributionalDeriv_iff (x : ℝ → H) (b : ℝ) :
    HasL1DistributionalDeriv x b ↔
      ContinuousOn x (Icc 0 b) ∧ ∃ y : ℝ → H, IntegrableOn y (Icc 0 b) volume ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ t ∉ Ioo 0 b, φ t = 0) →
          ∫ t in (0 : ℝ)..b, deriv φ t • x t = -∫ t in (0 : ℝ)..b, φ t • y t := Iff.rfl

/-- An orthonormal family in a separable real inner product space has a countable index type. -/
private lemma countable_of_orthonormal_of_separableSpace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [TopologicalSpace.SeparableSpace V] {ι : Type*} {v : ι → V}
    (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have hsq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]
    norm_num
  nlinarith [dist_nonneg (x := v i) (y := v j)]

/-- Existence of a smooth nonnegative bump function supported in `(a, b)` and identically equal to
`1` on a subinterval `[t₁ - r, t₁ + r]` around `t₁ ∈ (a, b)`. -/
private lemma exists_bump_Ioo {a b t₁ δ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (hδ : 0 < δ) :
    ∃ (χ : ℝ → ℝ) (r : ℝ), 0 < r ∧ 2 * r < δ ∧
      t₁ - r ∈ Icc a b ∧ t₁ + r ∈ Icc a b ∧
      ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t) ∧ (∀ t ∉ Ioo a b, χ t = 0) ∧
      (∀ t, 2 * r ≤ |t - t₁| → χ t = 0) ∧ (∀ t ∈ Icc (t₁ - r) (t₁ + r), χ t = 1) := by
  let r : ℝ := min (δ / 4) (min ((t₁ - a) / 4) ((b - t₁) / 4))
  have hr_pos : 0 < r := lt_min (by positivity)
    (lt_min (div_pos (sub_pos.mpr ht₁.1) (by norm_num))
      (div_pos (sub_pos.mpr ht₁.2) (by norm_num)))
  have hr_δ : 2 * r < δ := by
    have : r ≤ δ / 4 := min_le_left _ _
    linarith
  have hr_left : r ≤ (t₁ - a) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_right : r ≤ (b - t₁) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let B : ContDiffBump t₁ := ⟨r, 2 * r, hr_pos, by linarith⟩
  refine ⟨fun t ↦ B t, r, hr_pos, hr_δ, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, B.contDiff, fun _ ↦ B.nonneg, ?_, ?_, ?_⟩
  · intro t ht
    apply B.zero_of_le_dist
    change 2 * r ≤ dist t t₁
    rw [Real.dist_eq]
    by_contra hlt
    push Not at hlt
    rw [abs_lt] at hlt
    exact ht ⟨by linarith, by linarith⟩
  · intro t ht
    apply B.zero_of_le_dist
    simpa only [Real.dist_eq] using ht
  · intro t ht
    apply B.one_of_mem_closedBall
    change dist t t₁ ≤ r
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Scalar du Bois-Reymond lemma on `(0, b)`: a continuous scalar function on `[0, b]` vanishing at
`0` whose pairing against `deriv φ` vanishes for every smooth compactly supported test function in
`(0, b)` vanishes identically on `[0, b]`. -/
private lemma eq_zero_on_Icc_of_forall_integral_deriv_mul_eq_zero {b : ℝ} (hb : 0 < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 b)) (hg0 : g 0 = 0)
    (hdist : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ t ∉ Ioo 0 b, φ t = 0) →
      ∫ t in (0 : ℝ)..b, deriv φ t * g t = 0) :
    ∀ t ∈ Icc 0 b, g t = 0 := by
  obtain ⟨ψ_raw, r₀, hr₀_pos, -, hr₀_l, hr₀_r, hψ_raw_smooth, hψ_raw_nn, hψ_raw_supp, -,
    hψ_raw_one⟩ := exists_bump_Ioo (a := 0) (b := b) (t₁ := b / 2) (δ := b)
      ⟨by linarith, by linarith⟩ hb
  have hψ_raw_int_pos : 0 < ∫ t in (0 : ℝ)..b, ψ_raw t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hψ_raw_smooth.continuous.intervalIntegrable (μ := volume) 0 (b / 2 - r₀))
      (hψ_raw_smooth.continuous.intervalIntegrable (μ := volume) (b / 2 - r₀) b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hψ_raw_smooth.continuous.intervalIntegrable (μ := volume) (b / 2 - r₀) (b / 2 + r₀))
      (hψ_raw_smooth.continuous.intervalIntegrable (μ := volume) (b / 2 + r₀) b)
    have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..(b / 2 - r₀), ψ_raw t :=
      intervalIntegral.integral_nonneg hr₀_l.1 fun t _ ↦ hψ_raw_nn t
    have hnn2 : 0 ≤ ∫ t in (b / 2 + r₀)..b, ψ_raw t :=
      intervalIntegral.integral_nonneg hr₀_r.2 fun t _ ↦ hψ_raw_nn t
    have hmid : 2 * r₀ ≤ ∫ t in (b / 2 - r₀)..(b / 2 + r₀), ψ_raw t := by
      have hconst : ∫ t in (b / 2 - r₀)..(b / 2 + r₀), (1 : ℝ) = 2 * r₀ := by
        simp [intervalIntegral.integral_const]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (μ := volume) (by linarith) intervalIntegrable_const
        (hψ_raw_smooth.continuous.intervalIntegrable (μ := volume) _ _) fun t ht ↦ ?_
      exact (hψ_raw_one t ht).ge
    linarith
  let I₀ : ℝ := ∫ t in (0 : ℝ)..b, ψ_raw t
  let ψ₀ : ℝ → ℝ := fun t ↦ I₀⁻¹ * ψ_raw t
  have hψ₀_smooth : ContDiff ℝ ∞ ψ₀ := contDiff_const.mul hψ_raw_smooth
  have hψ₀_supp : ∀ t ∉ Ioo 0 b, ψ₀ t = 0 := fun t ht ↦ by simp [ψ₀, hψ_raw_supp t ht]
  have hψ₀_int : ∫ t in (0 : ℝ)..b, ψ₀ t = 1 := by
    simp only [ψ₀, intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hψ_raw_int_pos.ne'
  let c : ℝ := ∫ t in (0 : ℝ)..b, ψ₀ t * g t
  have htest : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ t ∉ Ioo 0 b, χ t = 0) →
      ∫ t in (0 : ℝ)..b, χ t * (g t - c) = 0 := by
    intro χ hχ hχ_supp
    let Iχ : ℝ := ∫ t in (0 : ℝ)..b, χ t
    let ψ : ℝ → ℝ := fun t ↦ χ t - Iχ * ψ₀ t
    have hψ_smooth : ContDiff ℝ ∞ ψ := hχ.sub (contDiff_const.mul hψ₀_smooth)
    have hψ_supp : ∀ t ∉ Ioo 0 b, ψ t = 0 := fun t ht ↦ by
      simp [ψ, hχ_supp t ht, hψ₀_supp t ht]
    have hψ_int : ∫ t in (0 : ℝ)..b, ψ t = 0 := by
      have h1 : IntervalIntegrable χ volume 0 b := hχ.continuous.intervalIntegrable 0 b
      have h2 : IntervalIntegrable (fun t ↦ Iχ * ψ₀ t) volume 0 b :=
        (continuous_const.mul hψ₀_smooth.continuous).intervalIntegrable 0 b
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul, hψ₀_int,
        mul_one, sub_self]
    let φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ψ s
    have hφ_hasDeriv : ∀ t, HasDerivAt φ (ψ t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right
        (hψ_smooth.continuous.intervalIntegrable (μ := volume) 0 t)
        (hψ_smooth.continuous.stronglyMeasurableAtFilter _ _) hψ_smooth.continuous.continuousAt
    have hφ_deriv : deriv φ = ψ := funext fun t ↦ (hφ_hasDeriv t).deriv
    have hφ_smooth : ContDiff ℝ ∞ φ := by
      rw [contDiff_infty_iff_deriv]
      exact ⟨fun t ↦ (hφ_hasDeriv t).differentiableAt, hφ_deriv.symm ▸ hψ_smooth⟩
    have hφ_supp : ∀ t ∉ Ioo 0 b, φ t = 0 := by
      intro t ht
      have hnot : t ≤ 0 ∨ b ≤ t := by
        by_contra h; push Not at h; exact ht ⟨h.1, h.2⟩
      rcases hnot with hle | hge
      · dsimp only [φ]
        rw [intervalIntegral.integral_symm]
        have hzero : ∫ s in t..(0 : ℝ), ψ s = ∫ s in t..(0 : ℝ), 0 :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hle] at hs
            exact hψ_supp s fun hmem ↦ by linarith [hs.2, hmem.1]
        simp [hzero]
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hψ_smooth.continuous.intervalIntegrable (μ := volume) 0 b)
          (hψ_smooth.continuous.intervalIntegrable (μ := volume) b t)
        have hzero : ∫ s in b..t, ψ s = ∫ s in b..t, 0 :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hge] at hs
            exact hψ_supp s fun hmem ↦ by linarith [hs.1, hmem.2]
        simp only [intervalIntegral.integral_zero] at hzero
        dsimp only [φ]
        linarith
    have h0 := hdist φ hφ_smooth hφ_supp
    rw [hφ_deriv] at h0
    have hχg : IntervalIntegrable (fun t ↦ χ t * g t) volume 0 b :=
      (hχ.continuous.continuousOn.mul hg).intervalIntegrable_of_Icc hb.le
    have hψ₀g : IntervalIntegrable (fun t ↦ ψ₀ t * g t) volume 0 b :=
      (hψ₀_smooth.continuous.continuousOn.mul hg).intervalIntegrable_of_Icc hb.le
    have hχc : IntervalIntegrable (fun t ↦ χ t * c) volume 0 b :=
      (hχ.continuous.mul continuous_const).intervalIntegrable 0 b
    have heq1 : (∫ t in (0 : ℝ)..b, ψ t * g t) =
        (∫ t in (0 : ℝ)..b, χ t * g t) - Iχ * c := by
      have hfun : (fun t ↦ ψ t * g t) = fun t ↦ χ t * g t - Iχ * (ψ₀ t * g t) := by
        ext t; dsimp only [ψ]; ring
      rw [hfun, intervalIntegral.integral_sub hχg (hψ₀g.const_mul Iχ),
        intervalIntegral.integral_const_mul]
    have heq2 : (∫ t in (0 : ℝ)..b, χ t * (g t - c)) =
        (∫ t in (0 : ℝ)..b, χ t * g t) - Iχ * c := by
      have hfun : (fun t ↦ χ t * (g t - c)) = fun t ↦ χ t * g t - χ t * c := by
        ext t; ring
      rw [hfun, intervalIntegral.integral_sub hχg hχc, intervalIntegral.integral_mul_const]
    linarith
  have hgc_Ioo : ∀ t ∈ Ioo 0 b, g t = c := by
    intro t₁ ht₁
    by_contra hne
    let h' : ℝ → ℝ := fun t ↦ g t - c
    have hh'_cont : ContinuousAt h' t₁ :=
      ((hg t₁ ⟨ht₁.1.le, ht₁.2.le⟩).continuousAt (Icc_mem_nhds ht₁.1 ht₁.2)).sub
        continuousAt_const
    have hpos_abs : 0 < |h' t₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hh'_cont (|h' t₁| / 2)
      (half_pos hpos_abs)
    obtain ⟨χ, r, hr_pos, hr_δ, hr_l, hr_r, hχ_smooth, hχ_nn, hχ_supp, hχ_zero_far, hχ_one⟩ :=
      exists_bump_Ioo ht₁ hδ₀_pos
    have h0 := htest χ hχ_smooth hχ_supp
    have hsign_int : ∀ s : ℝ → ℝ, ContinuousOn s (Icc 0 b) →
        (∀ t, |t - t₁| < 2 * r → |h' t₁| / 2 ≤ s t) →
        (∀ t ∈ Icc 0 b, 0 ≤ χ t * s t) →
        0 < ∫ t in (0 : ℝ)..b, χ t * s t := by
      intro s hs hball hnn
      have hcs : ContinuousOn (fun t ↦ χ t * s t) (Icc 0 b) :=
        hχ_smooth.continuous.continuousOn.mul hs
      have hmid_le : t₁ - r ≤ t₁ + r := by linarith
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((hcs.mono (Icc_subset_Icc le_rfl hr_l.2)).intervalIntegrable_of_Icc (μ := volume) hr_l.1)
        ((hcs.mono (Icc_subset_Icc hr_l.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hr_l.2)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        ((hcs.mono (Icc_subset_Icc hr_l.1 hr_r.2)).intervalIntegrable_of_Icc (μ := volume) hmid_le)
        ((hcs.mono (Icc_subset_Icc hr_r.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hr_r.2)
      have hnn_left : 0 ≤ ∫ t in (0 : ℝ)..(t₁ - r), χ t * s t :=
        intervalIntegral.integral_nonneg hr_l.1 fun t ht ↦ hnn t ⟨ht.1, ht.2.trans hr_l.2⟩
      have hnn_right : 0 ≤ ∫ t in (t₁ + r)..b, χ t * s t :=
        intervalIntegral.integral_nonneg hr_r.2 fun t ht ↦ hnn t ⟨hr_r.1.trans ht.1, ht.2⟩
      have hmid_lo : 2 * r * (|h' t₁| / 2) ≤ ∫ t in (t₁ - r)..(t₁ + r), χ t * s t := by
        have hconst : ∫ t in (t₁ - r)..(t₁ + r), (|h' t₁| / 2) = 2 * r * (|h' t₁| / 2) := by
          simp [intervalIntegral.integral_const]; ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on (μ := volume) hmid_le intervalIntegrable_const
          ((hcs.mono (Icc_subset_Icc hr_l.1 hr_r.2)).intervalIntegrable_of_Icc hmid_le)
          fun t ht ↦ ?_
        rw [hχ_one t ht, one_mul]
        exact hball t (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hpos_prod : 0 < 2 * r * (|h' t₁| / 2) := mul_pos (by positivity) (half_pos hpos_abs)
      linarith
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hneg | hpos
    · have hp := hsign_int (fun t ↦ -h' t) (hg.sub continuousOn_const).neg
        (fun t ht ↦ by
          have hd : dist t t₁ < δ₀ := by rw [Real.dist_eq]; linarith
          have habs := hδ₀ hd
          rw [Real.dist_eq, abs_of_neg hneg] at habs
          rw [abs_of_neg hneg]
          rw [abs_lt] at habs
          linarith)
        (fun t _ ↦ by
          rcases lt_or_ge |t - t₁| (2 * r) with hm | hm
          · have hd : dist t t₁ < δ₀ := by rw [Real.dist_eq]; linarith
            have habs := hδ₀ hd
            rw [Real.dist_eq, abs_of_neg hneg, abs_lt] at habs
            exact mul_nonneg (hχ_nn t) (by linarith)
          · simp [hχ_zero_far t hm])
      have hneg_eq : (∫ t in (0 : ℝ)..b, χ t * -h' t) = -∫ t in (0 : ℝ)..b, χ t * h' t := by
        simpa only [mul_neg] using intervalIntegral.integral_neg (f := fun t ↦ χ t * h' t)
      linarith
    · have hp := hsign_int h' (hg.sub continuousOn_const)
        (fun t ht ↦ by
          have hd : dist t t₁ < δ₀ := by rw [Real.dist_eq]; linarith
          have habs := hδ₀ hd
          rw [Real.dist_eq, abs_of_pos hpos] at habs
          rw [abs_of_pos hpos]
          rw [abs_lt] at habs
          linarith)
        (fun t _ ↦ by
          rcases lt_or_ge |t - t₁| (2 * r) with hm | hm
          · have hd : dist t t₁ < δ₀ := by rw [Real.dist_eq]; linarith
            have habs := hδ₀ hd
            rw [Real.dist_eq, abs_of_pos hpos, abs_lt] at habs
            exact mul_nonneg (hχ_nn t) (by linarith)
          · simp [hχ_zero_far t hm])
      linarith
  have hgc_Icc : ∀ t ∈ Icc 0 b, g t = c := by
    have hcl : Icc 0 b ⊆ closure (Ioo 0 b) := by rw [closure_Ioo hb.ne]
    intro t ht
    have hclosed : IsClosed (Icc 0 b ∩ {u | g u = c}) :=
      hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hsub : closure (Ioo 0 b) ⊆ Icc 0 b ∩ {u | g u = c} :=
      closure_minimal (fun u hu ↦ ⟨Ioo_subset_Icc_self hu, hgc_Ioo u hu⟩) hclosed
    exact (hsub (hcl ht)).2
  have hc0 : c = 0 := by rw [← hgc_Icc 0 ⟨le_rfl, hb.le⟩, hg0]
  intro t ht
  rw [hgc_Icc t ht, hc0]

section CompleteHilbert

variable [CompleteSpace H]

/-- **Komura's theorem for Hilbert-space absolutely continuous curves.**
On an arbitrary complete real Hilbert space `H` (without separability or finite-dimensionality
assumptions), any `x : ℝ → H` that is absolutely continuous on `[a, b]` (`a ≤ b`) is
differentiable almost everywhere on `[a, b]`, has Bochner-integrable derivative `deriv x` on
`[a, b]`, and satisfies `x t = x a + ∫ s in a..t, deriv x s` for every `t ∈ [a, b]`. -/
theorem exists_bochner_deriv_of_absolutelyContinuousOnInterval {a b : ℝ} (hab : a ≤ b)
    {x : ℝ → H} (hx : AbsolutelyContinuousOnInterval x a b) :
    IntegrableOn (deriv x) (Icc a b) volume ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (deriv x t) t) ∧
      ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, deriv x s := by
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨by simp [IntegrableOn, Icc_self], ?_, fun t ht ↦ ?_⟩
    · rw [Icc_self, Measure.restrict_singleton, measure_singleton, zero_smul]
      simp
    · rw [mem_Icc] at ht
      have hta : t = a := le_antisymm ht.2 ht.1
      subst hta
      simp
  have hx_cont : ContinuousOn x (Icc a b) := by
    simpa only [uIcc_of_le hab] using hx.continuousOn
  let V : Submodule ℝ H := (Submodule.span ℝ (x '' Icc a b)).topologicalClosure
  have hV_closed : IsClosed (V : Set H) := Submodule.isClosed_topologicalClosure _
  have _ : CompleteSpace V := hV_closed.completeSpace_coe
  have hV_sep_set : TopologicalSpace.IsSeparable (V : Set H) :=
    ((isCompact_Icc.image_of_continuousOn hx_cont).isSeparable).span.closure
  have _ : TopologicalSpace.SeparableSpace V := hV_sep_set.separableSpace
  have hx_mem_V : ∀ t ∈ Icc a b, x t ∈ V := fun t ht ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_image_of_mem x ht))
  obtain ⟨w, bV, _⟩ := exists_hilbertBasis ℝ V
  have _ : Countable w := countable_of_orthonormal_of_separableSpace bV.orthonormal
  let e : w → H := fun i ↦ (bV i : H)
  let c : w → ℝ → ℝ := fun i t ↦ ⟪e i, x t⟫_ℝ
  have hc_ac : ∀ i : w, AbsolutelyContinuousOnInterval (c i) a b := fun i ↦
    (innerSL ℝ (e i)).lipschitzWith.comp_absolutelyContinuousOnInterval hx
  have hc_diff : ∀ᵐ t, ∀ i : w, t ∈ Icc a b → DifferentiableAt ℝ (c i) t := by
    rw [ae_all_iff]
    intro i
    filter_upwards [(hc_ac i).ae_differentiableAt] with t ht hmem
    exact ht (uIcc_of_le hab ▸ hmem)
  have hm_lt : ∫⁻ r in Ioc a b, TauCeti.metricDerivative x r < (∞ : ℝ≥0∞) := by
    simpa only [uIoc_of_le hab] using hx.lintegral_metricDerivative_lt_top
  have hm_meas : AEMeasurable (TauCeti.metricDerivative x) (volume.restrict (Ioc a b)) := by
    simpa only [uIoc_of_le hab] using hx.aemeasurable_metricDerivative
  have hm_fin_ae :
      ∀ᵐ t ∂volume.restrict (Ioc a b), TauCeti.metricDerivative x t < (∞ : ℝ≥0∞) :=
    ae_lt_top' hm_meas hm_lt.ne
  let m : ℝ → ℝ := fun t ↦ (TauCeti.metricDerivative x t).toReal
  have hm_int_Ioc : IntegrableOn m (Ioc a b) volume := by
    refine ⟨hm_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hm_lt
    filter_upwards [hm_fin_ae] with t ht
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht.ne]
  have hm_int : IntegrableOn m (Icc a b) volume := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hbessel_ae : ∀ᵐ t ∂volume.restrict (Ioc a b),
      (∀ i : w, DifferentiableAt ℝ (c i) t) ∧
        ∀ s : Finset w, ∑ i ∈ s, ‖deriv (c i) t‖ ^ 2 ≤ m t ^ 2 := by
    filter_upwards [ae_restrict_of_ae hc_diff, hm_fin_ae,
      ae_restrict_mem measurableSet_Ioc] with t htd htf ht_mem
    have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self ht_mem
    refine ⟨fun i ↦ htd i ht_Icc, fun s ↦ ?_⟩
    let S : ℝ := ∑ i ∈ s, deriv (c i) t ^ 2
    have hS_eq : ∑ i ∈ s, ‖deriv (c i) t‖ ^ 2 = S := by
      simp [S, Real.norm_eq_abs, sq_abs]
    rw [hS_eq]
    by_cases hS0 : S ≤ 0
    · exact hS0.trans (sq_nonneg _)
    push Not at hS0
    let vV : V := ∑ i ∈ s, deriv (c i) t • bV i
    have hvV_norm_sq : ‖vV‖ ^ 2 = S := by
      have h1 : ⟪vV, vV⟫_ℝ = ‖vV‖ ^ 2 := inner_self_eq_norm_sq_to_K vV
      have h2 := bV.orthonormal.inner_sum (fun i ↦ deriv (c i) t) (fun i ↦ deriv (c i) t) s
      rw [← h1]
      dsimp only [vV, S]
      rw [h2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sq]
    let v : H := ∑ i ∈ s, deriv (c i) t • e i
    have hv_eq_coe : v = (vV : H) := by simp [v, vV, e]
    have hv_norm : ‖v‖ = Real.sqrt S := by
      rw [hv_eq_coe, Submodule.norm_coe, ← Real.sqrt_sq (norm_nonneg vV), hvV_norm_sq]
    have hg_deriv : HasDerivAt (fun r ↦ ⟪v, x r⟫_ℝ) S t := by
      have hfun : (fun r ↦ ⟪v, x r⟫_ℝ) = fun r ↦ ∑ i ∈ s, deriv (c i) t * c i r := by
        ext r
        dsimp only [v, c]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left]
      rw [hfun]
      have hd := HasDerivAt.sum fun i (_ : i ∈ s) ↦
        (htd i ht_Icc).hasDerivAt.const_mul (deriv (c i) t)
      have hS_mul : (∑ i ∈ s, deriv (c i) t * deriv (c i) t) = S := by
        dsimp only [S]
        exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
      have hfn : (∑ i ∈ s, fun y ↦ deriv (c i) t * c i y) =
          fun r ↦ ∑ i ∈ s, deriv (c i) t * c i r :=
        funext fun r ↦ Finset.sum_apply r s _
      exact hfn ▸ hd.congr_deriv hS_mul
    have hmd_g : TauCeti.metricDerivative (fun r ↦ ⟪v, x r⟫_ℝ) t = ENNReal.ofReal S := by
      rw [hg_deriv.metricDerivative_eq, Real.eNorm_eq_ofReal hS0.le]
    let L : H →L[ℝ] ℝ := innerSL ℝ v
    have hL_lip : LipschitzWith (Real.toNNReal ‖v‖) L := by
      refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
      rw [Real.coe_toNNReal _ (norm_nonneg v), dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (innerSL_apply_norm ℝ v).le
        (norm_nonneg _))
    have hmd_le := hL_lip.metricDerivative_comp_le x t
    change TauCeti.metricDerivative (fun r ↦ ⟪v, x r⟫_ℝ) t ≤
      ((Real.toNNReal ‖v‖ : ℝ≥0) : ℝ≥0∞) * TauCeti.metricDerivative x t at hmd_le
    rw [hmd_g, ← ENNReal.ofReal_toReal htf.ne] at hmd_le
    have hcoe : ((Real.toNNReal ‖v‖ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt S) := by
      rw [hv_norm]; rfl
    rw [hcoe, ← ENNReal.ofReal_mul (Real.sqrt_nonneg S)] at hmd_le
    have hreal_le : S ≤ Real.sqrt S * m t :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg S) ENNReal.toReal_nonneg)).mp
        hmd_le
    have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS0
    have hm_ge : Real.sqrt S ≤ m t := by
      have : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * m t := by
        rwa [Real.mul_self_sqrt hS0.le]
      exact le_of_mul_le_mul_left this hsqrt_pos
    nlinarith [Real.sq_sqrt hS0.le, Real.sqrt_nonneg S]
  classical
  let f_approx : Finset w → ℝ → V := fun s t ↦
    if ∀ j : Finset w, ∑ i ∈ j, ‖deriv (c i) t‖ ^ 2 ≤ m t ^ 2 then
      ∑ i ∈ s, deriv (c i) t • bV i
    else 0
  let coordSeq : ℝ → PreLp (fun _ : w ↦ ℝ) := fun t i ↦ deriv (c i) t
  have hcoord_mem : ∀ t, (∀ s : Finset w, ∑ i ∈ s, ‖deriv (c i) t‖ ^ 2 ≤ m t ^ 2) →
      coordSeq t ∈ lp (fun _ : w ↦ ℝ) 2 := fun t h ↦ by
    have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    exact memℓp_gen' (C := m t ^ 2) fun s ↦ by simpa only [hp, Real.rpow_two] using h s
  let yV : ℝ → V := fun t ↦
    if h : ∀ s : Finset w, ∑ i ∈ s, ‖deriv (c i) t‖ ^ 2 ≤ m t ^ 2 then
      bV.repr.symm ⟨coordSeq t, hcoord_mem t h⟩
    else 0
  have hyV_norm : ∀ t, ‖yV t‖ ≤ m t := by
    intro t
    dsimp only [yV]
    split_ifs with h
    · rw [LinearIsometryEquiv.norm_map]
      set seq : lp (fun _ : w ↦ ℝ) 2 := ⟨coordSeq t, hcoord_mem t h⟩
      have hsum := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) seq
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
      have hsq : ‖seq‖ ^ 2 ≤ m t ^ 2 := hasSum_le_of_sum_le hsum h
      have hm_nn : 0 ≤ m t := ENNReal.toReal_nonneg
      nlinarith [norm_nonneg seq]
    · simp [m]
  have hyV_hasSum_ae : ∀ᵐ t ∂volume.restrict (Icc a b),
      Tendsto (fun s : Finset w ↦ f_approx s t) atTop (𝓝 (yV t)) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne_a : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hbessel_ae, hne_a]
      with t ht hta ht_Icc
    have ht_Ioc : t ∈ Ioc a b := ⟨ht_Icc.1.lt_of_ne' hta, ht_Icc.2⟩
    have hcond := (ht ht_Ioc).2
    have hf_eq : ∀ s : Finset w, f_approx s t = ∑ i ∈ s, deriv (c i) t • bV i := fun s ↦ by
      dsimp only [f_approx]
      exact ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim
    simp_rw [hf_eq]
    have hyV_eq : yV t = bV.repr.symm ⟨coordSeq t, hcoord_mem t hcond⟩ := by
      dsimp only [yV]
      split_ifs
      rfl
    rw [hyV_eq]
    exact bV.hasSum_repr_symm _
  have hyV_meas : AEStronglyMeasurable yV (volume.restrict (Icc a b)) := by
    have hcond_meas : AEMeasurable (fun t ↦ m t ^ 2) (volume.restrict (Icc a b)) :=
      hm_int.aestronglyMeasurable.aemeasurable.pow_const 2
    let E_set : Set ℝ := {t | ∀ j : Finset w, ∑ i ∈ j, ‖deriv (c i) t‖ ^ 2 ≤ m t ^ 2}
    have hE_null : NullMeasurableSet E_set (volume.restrict (Icc a b)) := by
      have h_eq : E_set = ⋂ j : Finset w, {t | ∑ i ∈ j, ‖deriv (c i) t‖ ^ 2 ≤ m t ^ 2} := by
        ext t; simp [E_set]
      rw [h_eq]
      refine NullMeasurableSet.iInter fun j ↦ ?_
      have hsum_m : Measurable (fun t ↦ ∑ i ∈ j, ‖deriv (c i) t‖ ^ 2) :=
        Finset.measurable_sum j fun i _ ↦ (measurable_deriv (c i)).norm.pow_const 2
      exact nullMeasurableSet_le hsum_m.aemeasurable hcond_meas
    have hf_meas : ∀ s : Finset w,
        AEStronglyMeasurable (f_approx s) (volume.restrict (Icc a b)) := by
      intro s
      have hraw0 : AEStronglyMeasurable (∑ i ∈ s, fun t ↦ deriv (c i) t • bV i)
          (volume.restrict (Icc a b)) :=
        Finset.aestronglyMeasurable_sum s fun i _ ↦
          (measurable_deriv (c i)).aestronglyMeasurable.smul_const (bV i)
      have hfn : (∑ i ∈ s, fun t ↦ deriv (c i) t • bV i) =
          fun t ↦ ∑ i ∈ s, deriv (c i) t • bV i :=
        funext fun t ↦ Finset.sum_apply t s _
      have hraw : AEStronglyMeasurable (fun t ↦ ∑ i ∈ s, deriv (c i) t • bV i)
          (volume.restrict (Icc a b)) := hfn ▸ hraw0
      have hind : f_approx s = E_set.indicator (fun t ↦ ∑ i ∈ s, deriv (c i) t • bV i) := by
        ext t; simp [f_approx, E_set, Set.indicator_apply]
      rw [hind]
      exact hraw.indicator₀ hE_null
    exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset w)) hf_meas hyV_hasSum_ae
  have hyV_int : IntegrableOn yV (Icc a b) volume := by
    refine hm_int.mono' hyV_meas ?_
    filter_upwards with t using hyV_norm t
  let y : ℝ → H := fun t ↦ (yV t : H)
  have hy_int : IntegrableOn y (Icc a b) volume := V.subtypeL.integrable_comp hyV_int
  have hyV_coord_ae : ∀ i : w, ∀ᵐ t ∂volume.restrict (Ioc a b),
      ⟪bV i, yV t⟫_ℝ = deriv (c i) t := by
    intro i
    filter_upwards [hbessel_ae] with t ht
    have hyV_eq : yV t = bV.repr.symm ⟨coordSeq t, hcoord_mem t ht.2⟩ := by
      dsimp only [yV]
      split_ifs with h
      · rfl
      · exact (h ht.2).elim
    rw [hyV_eq, ← bV.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hint_eq : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, y s := by
    intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hyV_ii : IntervalIntegrable yV volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hyV_int.mono_set hsub)
    let diffV : V := ⟨x t, hx_mem_V t ht⟩ - ⟨x a, hx_mem_V a ⟨le_rfl, hab⟩⟩
    have hrepr_eq : ∫ s in a..t, yV s = diffV := by
      apply bV.repr.injective
      ext i
      rw [bV.repr_apply_apply, bV.repr_apply_apply]
      have hcomm := (innerSL ℝ (bV i)).intervalIntegral_comp_comm hyV_ii
      change ∫ s in a..t, ⟪bV i, yV s⟫_ℝ = ⟪bV i, ∫ s in a..t, yV s⟫_ℝ at hcomm
      rw [← hcomm]
      have hcongr : ∫ s in a..t, ⟪bV i, yV s⟫_ℝ = ∫ s in a..t, deriv (c i) s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (hyV_coord_ae i)] with s hs hst
        rw [uIoc_of_le ht.1] at hst
        exact hs ⟨hst.1, hst.2.trans ht.2⟩
      have hc_sub : AbsolutelyContinuousOnInterval (c i) a t :=
        (hc_ac i).mono (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact hsub)
      rw [hcongr, hc_sub.integral_deriv_eq_sub]
      change c i t - c i a = ⟪(bV i : H), x t - x a⟫_ℝ
      rw [inner_sub_right]
    have hval := congrArg (V.subtypeL : V →L[ℝ] H) hrepr_eq
    rw [← V.subtypeL.intervalIntegral_comp_comm hyV_ii] at hval
    change ∫ s in a..t, y s = x t - x a at hval
    rw [hval, add_sub_cancel]
  have hy_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (y t) t :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hy_int).mpr hint_eq).2
  have hderiv_ae_eq : deriv x =ᵐ[volume.restrict (Icc a b)] y := by
    filter_upwards [hy_deriv] with t ht using ht.deriv
  refine ⟨hy_int.congr_fun_ae hderiv_ae_eq.symm, ?_, fun t ht ↦ ?_⟩
  · filter_upwards [hy_deriv] with t ht
    rwa [ht.deriv]
  · rw [hint_eq t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv_ae_eq] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    exact (hs ⟨hst.1.le, hst.2.trans ht.2⟩).symm

/-- Almost-everywhere differentiability of Hilbert-space absolutely continuous functions on
`[0, b]` (`0 ≤ b`). -/
theorem ae_differentiableAt_of_absolutelyContinuousOnInterval {b : ℝ} (hb : 0 ≤ b) {x : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x 0 b) :
    ∀ᵐ t ∂volume.restrict (Icc 0 b), DifferentiableAt ℝ x t := by
  filter_upwards [(exists_bochner_deriv_of_absolutelyContinuousOnInterval hb hx).2.1] with t ht
  exact ht.differentiableAt

/-- Integration by parts on `[0, b]` against a smooth test function supported in `(0, b)` for a
Bochner primitive `x(t) = x(0) + ∫_0^t y(s) ds`. -/
private lemma integral_deriv_smul_eq_neg_integral_smul {b : ℝ} (hb : 0 ≤ b) {x y : ℝ → H}
    (hy : IntegrableOn y (Icc 0 b) volume)
    (hrep : ∀ t ∈ Icc 0 b, x t = x 0 + ∫ s in (0 : ℝ)..t, y s)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : ∀ t ∉ Ioo 0 b, φ t = 0) :
    ∫ t in (0 : ℝ)..b, deriv φ t • x t = -∫ t in (0 : ℝ)..b, φ t • y t := by
  obtain ⟨hx_ac, hx_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hb hy).mpr
      hrep
  have hx_cont : ContinuousOn x (Icc 0 b) := by
    simpa only [uIcc_of_le hb] using hx_ac.continuousOn
  have hφ0 : φ 0 = 0 := hφ_supp 0 (by simp)
  have hφb : φ b = 0 := hφ_supp b (by simp)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hφ'_cont : Continuous (deriv φ) := hφ_c1.continuous_deriv_one
  have hint_lhs : IntervalIntegrable (fun t ↦ deriv φ t • x t) volume 0 b :=
    (hφ'_cont.continuousOn.smul hx_cont).intervalIntegrable_of_Icc hb
  have hint_rhs : IntervalIntegrable (fun t ↦ φ t • y t) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine (hy.norm.const_mul (max C 0)).mono'
      (hφ.continuous.aestronglyMeasurable.smul hy.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hC t ht).trans (le_max_left C 0)) (norm_nonneg _)
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [inner_neg_right]
  have hlhs := (innerSL ℝ v).intervalIntegral_comp_comm hint_lhs
  have hrhs := (innerSL ℝ v).intervalIntegral_comp_comm hint_rhs
  change ∫ t in (0 : ℝ)..b, ⟪v, deriv φ t • x t⟫_ℝ =
    ⟪v, ∫ t in (0 : ℝ)..b, deriv φ t • x t⟫_ℝ at hlhs
  change ∫ t in (0 : ℝ)..b, ⟪v, φ t • y t⟫_ℝ =
    ⟪v, ∫ t in (0 : ℝ)..b, φ t • y t⟫_ℝ at hrhs
  rw [← hlhs, ← hrhs]
  simp_rw [real_inner_smul_right]
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 b :=
    hφ.continuous.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun t _ ↦ (hφ_c1.differentiable one_ne_zero t).hasDerivAt)
      (hφ'_cont.intervalIntegrable 0 b)
  have hvx_ac : AbsolutelyContinuousOnInterval (fun t ↦ ⟪v, x t⟫_ℝ) 0 b :=
    (innerSL ℝ v).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac
  have hφ_ae : ∀ᵐ t, t ∈ uIoc 0 b → HasDerivAt φ (deriv φ t) t :=
    Eventually.of_forall fun t _ ↦ (hφ_c1.differentiable one_ne_zero t).hasDerivAt
  have hvx_ae : ∀ᵐ t, t ∈ uIoc 0 b → HasDerivAt (fun s ↦ ⟪v, x s⟫_ℝ) ⟪v, y t⟫_ℝ t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx_deriv] with t ht hmem
    rw [uIoc_of_le hb] at hmem
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t (ht ⟨hmem.1.le, hmem.2⟩)
  have hibp := hφ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hvx_ac hφ_ae hvx_ae
  rw [hφ0, hφb, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  linarith

/-- **Three-way equivalence of Hilbert-space absolute continuity on `[0, b]`.**
On an arbitrary complete real Hilbert space `H` and for `0 ≤ b`, the following are equivalent:
1. `HasBochnerIntegralRep x b`: `x(t) = x(0) + ∫_0^t y(s) ds` on `[0, b]` for some
   `y ∈ L¹([0, b]; H)`;
2. `HasL1DistributionalDeriv x b`: `x` is continuous on `[0, b]` with distributional derivative in
   `L¹([0, b]; H)`;
3. `AbsolutelyContinuousOnInterval x 0 b`: $\varepsilon$-$\eta$ disjoint-interval absolute
   continuity on `[0, b]`. -/
theorem tfae_absolutelyContinuous_hilbert {b : ℝ} (hb : 0 ≤ b) (x : ℝ → H) :
    List.TFAE [HasBochnerIntegralRep x b, HasL1DistributionalDeriv x b,
      AbsolutelyContinuousOnInterval x 0 b] := by
  tfae_have 1 → 3 := by
    rintro ⟨y, hy, hrep⟩
    exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hb hy).mpr hrep).1
  tfae_have 3 → 1 := by
    intro hx
    obtain ⟨h_int, _, hrep⟩ := exists_bochner_deriv_of_absolutelyContinuousOnInterval hb hx
    exact ⟨deriv x, h_int, hrep⟩
  tfae_have 1 → 2 := by
    rintro ⟨y, hy, hrep⟩
    have hx_ac :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hb hy).mpr hrep).1
    have hx_cont : ContinuousOn x (Icc 0 b) := by
      simpa only [uIcc_of_le hb] using hx_ac.continuousOn
    exact ⟨hx_cont, y, hy, fun _ hφ hφ_supp ↦
      integral_deriv_smul_eq_neg_integral_smul hb hy hrep hφ hφ_supp⟩
  tfae_have 2 → 1 := by
    rintro ⟨hx_cont, y, hy, hdist⟩
    refine ⟨y, hy, ?_⟩
    rcases hb.eq_or_lt with rfl | hb_pos
    · intro t ht
      rw [Icc_self, mem_singleton_iff] at ht
      subst ht; simp
    let w : ℝ → H := fun t ↦ x 0 + ∫ s in (0 : ℝ)..t, y s
    have hw_rep : ∀ t ∈ Icc 0 b, w t = w 0 + ∫ s in (0 : ℝ)..t, y s := fun t _ ↦ by
      dsimp only [w]; simp
    have hw_ac :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hb hy).mpr hw_rep).1
    have hw_cont : ContinuousOn w (Icc 0 b) := by
      simpa only [uIcc_of_le hb] using hw_ac.continuousOn
    let z : ℝ → H := fun t ↦ x t - w t
    have hz_cont : ContinuousOn z (Icc 0 b) := hx_cont.sub hw_cont
    have hz0 : z 0 = 0 := by dsimp only [z, w]; simp
    have hz_dist : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ t ∉ Ioo 0 b, φ t = 0) →
        ∫ t in (0 : ℝ)..b, deriv φ t • z t = 0 := by
      intro φ hφ hφ_supp
      have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
      have hφ'_cont : Continuous (deriv φ) := hφ_c1.continuous_deriv_one
      have hix : IntervalIntegrable (fun t ↦ deriv φ t • x t) volume 0 b :=
        (hφ'_cont.continuousOn.smul hx_cont).intervalIntegrable_of_Icc hb
      have hiw : IntervalIntegrable (fun t ↦ deriv φ t • w t) volume 0 b :=
        (hφ'_cont.continuousOn.smul hw_cont).intervalIntegrable_of_Icc hb
      have hw_dist : ∫ t in (0 : ℝ)..b, deriv φ t • w t = -∫ t in (0 : ℝ)..b, φ t • y t :=
        integral_deriv_smul_eq_neg_integral_smul hb hy hw_rep hφ hφ_supp
      have hsub_eq : (fun t ↦ deriv φ t • z t) =
          fun t ↦ deriv φ t • x t - deriv φ t • w t := funext fun _ ↦ smul_sub _ _ _
      rw [hsub_eq, intervalIntegral.integral_sub hix hiw, hdist φ hφ hφ_supp, hw_dist, sub_self]
    intro t ht
    suffices hz_eq : z t = 0 from sub_eq_zero.mp hz_eq
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [inner_zero_right]
    have hg_zero := eq_zero_on_Icc_of_forall_integral_deriv_mul_eq_zero hb_pos
      (g := fun s ↦ ⟪v, z s⟫_ℝ)
      ((innerSL ℝ v).continuous.comp_continuousOn hz_cont)
      (by simp [hz0])
      (fun φ hφ hφ_supp ↦ by
        have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
        have hiz : IntervalIntegrable (fun s ↦ deriv φ s • z s) volume 0 b :=
          (hφ_c1.continuous_deriv_one.continuousOn.smul hz_cont).intervalIntegrable_of_Icc hb
        have hcomm := (innerSL ℝ v).intervalIntegral_comp_comm hiz
        change ∫ s in (0 : ℝ)..b, ⟪v, deriv φ s • z s⟫_ℝ =
          ⟪v, ∫ s in (0 : ℝ)..b, deriv φ s • z s⟫_ℝ at hcomm
        simp_rw [real_inner_smul_right] at hcomm
        rw [hcomm, hz_dist φ hφ hφ_supp, inner_zero_right])
    exact hg_zero t ht
  tfae_finish

end CompleteHilbert

end AbsoluteContinuity

/-! ### 2. Local absolute continuity calculus on `[t₀, +∞)` -/

section LocallyAC

/-- A curve `f : ℝ → E` into a pseudometric space is **locally absolutely continuous on `[t₀, +∞)`**
if it is absolutely continuous on `[t₀, T]` for every `T > t₀`. -/
def IsLocallyACOnIci {E : Type*} [PseudoMetricSpace E] (t₀ : ℝ) (f : ℝ → E) : Prop :=
  ∀ T : ℝ, t₀ < T → AbsolutelyContinuousOnInterval f t₀ T

/-- Definitional unfolding of `IsLocallyACOnIci`. -/
theorem isLocallyACOnIci_def {E : Type*} [PseudoMetricSpace E] (t₀ : ℝ) (f : ℝ → E) :
    IsLocallyACOnIci t₀ f = (∀ T : ℝ, t₀ < T → AbsolutelyContinuousOnInterval f t₀ T) := rfl

/-- Characterization of `IsLocallyACOnIci` via compact intervals `[t₀, T]` (`T > t₀`). -/
@[simp, grind =]
theorem isLocallyACOnIci_iff {E : Type*} [PseudoMetricSpace E] (t₀ : ℝ) (f : ℝ → E) :
    IsLocallyACOnIci t₀ f ↔ ∀ T : ℝ, t₀ < T → AbsolutelyContinuousOnInterval f t₀ T := Iff.rfl

section PseudoMetric

variable {E : Type*} [PseudoMetricSpace E] {t₀ : ℝ} {f : ℝ → E}

/-- Absolute continuity on `[t₀, T]` for all `T ≥ t₀` (including the degenerate `T = t₀` case). -/
theorem IsLocallyACOnIci.absolutelyContinuousOnInterval (hf : IsLocallyACOnIci t₀ f) {T : ℝ}
    (hT : t₀ ≤ T) : AbsolutelyContinuousOnInterval f t₀ T := by
  rcases hT.eq_or_lt with rfl | hlt
  · exact .refl f t₀
  · exact hf T hlt

/-- Absolute continuity on any compact subinterval `[a, b] ⊆ [t₀, +∞)`. -/
theorem IsLocallyACOnIci.absolutelyContinuousOnInterval_subinterval (hf : IsLocallyACOnIci t₀ f)
    {a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) : AbsolutelyContinuousOnInterval f a b :=
  (hf.absolutelyContinuousOnInterval (ha.trans hab)).mono
    (by rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc_left ha)

/-- Restriction of local absolute continuity from `[t₀, +∞)` to `[t₁, +∞)` for `t₀ ≤ t₁`. -/
theorem IsLocallyACOnIci.mono (hf : IsLocallyACOnIci t₀ f) {t₁ : ℝ} (ht : t₀ ≤ t₁) :
    IsLocallyACOnIci t₁ f :=
  fun _ hT ↦ hf.absolutelyContinuousOnInterval_subinterval ht hT.le

/-- Continuity on `[t₀, +∞)` of a locally absolutely continuous curve. -/
theorem IsLocallyACOnIci.continuousOn (hf : IsLocallyACOnIci t₀ f) :
    ContinuousOn f (Ici t₀) := by
  intro t ht
  have ht0 : t₀ ≤ t := mem_Ici.mp ht
  have ht1 : t₀ < t + 1 := lt_of_le_of_lt ht0 (lt_add_one t)
  have hmem : t ∈ Icc t₀ (t + 1) := ⟨ht0, (lt_add_one t).le⟩
  have hcont : ContinuousOn f (Icc t₀ (t + 1)) := by
    rw [← uIcc_of_le ht1.le]
    exact (hf (t + 1) ht1).continuousOn'
  exact (hcont t hmem).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one t),
      fun _ ⟨hu1, hu2⟩ ↦ ⟨hu2, le_of_lt hu1⟩⟩)

/-- Post-composition with a globally Lipschitz map preserves `IsLocallyACOnIci`. -/
theorem IsLocallyACOnIci.comp_lipschitzWith {F : Type*} [PseudoMetricSpace F]
    (hf : IsLocallyACOnIci t₀ f) {g : E → F} {K : ℝ≥0} (hg : LipschitzWith K g) :
    IsLocallyACOnIci t₀ (fun t ↦ g (f t)) :=
  fun T hT ↦ hg.comp_absolutelyContinuousOnInterval (hf T hT)

/-- Post-composition with a map that is Lipschitz on a set containing `f '' Ici t₀` preserves
`IsLocallyACOnIci`. -/
theorem IsLocallyACOnIci.comp_lipschitzOnWith {F : Type*} [PseudoMetricSpace F]
    (hf : IsLocallyACOnIci t₀ f) {s : Set E} {g : E → F} {K : ℝ≥0}
    (hmaps : MapsTo f (Ici t₀) s) (hg : LipschitzOnWith K g s) :
    IsLocallyACOnIci t₀ (fun t ↦ g (f t)) :=
  fun T hT ↦ hg.comp_absolutelyContinuousOnInterval
    (fun _ ht ↦ hmaps ((uIcc_of_le hT.le ▸ ht).1)) (hf T hT)

/-- Post-composition with a map that is Lipschitz on `f '' Icc t₀ T` for every `T > t₀` preserves
`IsLocallyACOnIci`. -/
theorem IsLocallyACOnIci.comp_lipschitzOnWith_Icc {F : Type*} [PseudoMetricSpace F]
    (hf : IsLocallyACOnIci t₀ f) {g : E → F}
    (hg : ∀ T > t₀, ∃ K : ℝ≥0, LipschitzOnWith K g (f '' Icc t₀ T)) :
    IsLocallyACOnIci t₀ (fun t ↦ g (f t)) := by
  intro T hT
  obtain ⟨K, hK⟩ := hg T hT
  exact hK.comp_absolutelyContinuousOnInterval
    (fun t ht ↦ mem_image_of_mem f (uIcc_of_le hT.le ▸ ht)) (hf T hT)

end PseudoMetric

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E] {t₀ : ℝ} {f g : ℝ → E}

/-- Pointwise sum of two locally absolutely continuous curves on `[t₀, +∞)`. -/
theorem IsLocallyACOnIci.add (hf : IsLocallyACOnIci t₀ f) (hg : IsLocallyACOnIci t₀ g) :
    IsLocallyACOnIci t₀ (fun t ↦ f t + g t) :=
  fun T hT ↦ (hf T hT).add (hg T hT)

/-- Pointwise difference of two locally absolutely continuous curves on `[t₀, +∞)`. -/
theorem IsLocallyACOnIci.sub (hf : IsLocallyACOnIci t₀ f) (hg : IsLocallyACOnIci t₀ g) :
    IsLocallyACOnIci t₀ (fun t ↦ f t - g t) :=
  fun T hT ↦ (hf T hT).sub (hg T hT)

/-- Pointwise negation of a locally absolutely continuous curve on `[t₀, +∞)`. -/
theorem IsLocallyACOnIci.neg (hf : IsLocallyACOnIci t₀ f) :
    IsLocallyACOnIci t₀ (fun t ↦ -f t) :=
  fun T hT ↦ (hf T hT).neg

end NormedGroup

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ : ℝ} {f : ℝ → E}

/-- Constant scalar multiple of a locally absolutely continuous curve on `[t₀, +∞)`. -/
theorem IsLocallyACOnIci.const_smul (hf : IsLocallyACOnIci t₀ f) (c : ℝ) :
    IsLocallyACOnIci t₀ (fun t ↦ c • f t) :=
  fun T hT ↦ (hf T hT).const_smul c

/-- Scalar-vector product of locally absolutely continuous curves on `[t₀, +∞)`. -/
theorem IsLocallyACOnIci.smul {φ : ℝ → ℝ} (hφ : IsLocallyACOnIci t₀ φ)
    (hf : IsLocallyACOnIci t₀ f) : IsLocallyACOnIci t₀ (fun t ↦ φ t • f t) :=
  fun T hT ↦ (hφ T hT).smul (hf T hT)

/-- Post-composition of a locally absolutely continuous curve with a map that is `C¹` at every
point of `f '' Ici t₀`. -/
theorem IsLocallyACOnIci.comp_of_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : IsLocallyACOnIci t₀ f) {g : E → F}
    (hg : ∀ x ∈ f '' Ici t₀, ContDiffAt ℝ 1 g x) :
    IsLocallyACOnIci t₀ (fun t ↦ g (f t)) :=
  fun T hT ↦ (hf T hT).comp_of_contDiffAt fun x ⟨t, ht, hxt⟩ ↦
    hg x ⟨t, (uIcc_of_le hT.le ▸ ht).1, hxt⟩

/-- Any `C¹` curve on `[t₀, +∞)` is locally absolutely continuous on `[t₀, +∞)`. -/
theorem isLocallyACOnIci_of_contDiffOn (hf : ContDiffOn ℝ 1 f (Ici t₀)) :
    IsLocallyACOnIci t₀ f := by
  intro T hT
  have hsub : Icc t₀ T ⊆ Ici t₀ := Icc_subset_Ici_self
  have hcont : ContinuousOn f (uIcc t₀ T) := by
    rw [uIcc_of_le hT.le]; exact hf.continuousOn.mono hsub
  have hd : ContinuousOn (derivWithin f (Ici t₀)) (Ici t₀) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl
  have hi : IntervalIntegrable (derivWithin f (Ici t₀)) volume t₀ T :=
    (hd.mono hsub).intervalIntegrable_of_Icc hT.le
  refine hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅) countable_empty
    (fun t ⟨ht, _⟩ ↦ ?_) hi
  rw [min_eq_left hT.le, max_eq_right hT.le] at ht
  exact (hf.differentiableOn one_ne_zero t (le_of_lt ht.1)).hasDerivWithinAt.hasDerivAt
    (Ici_mem_nhds ht.1)

/-- Reconstruction of local absolute continuity and a.e. derivative on `[t₀, +∞)` from a locally
Bochner-integrable density in a Banach space. -/
theorem isLocallyACOnIci_of_eq_add_intervalIntegral [CompleteSpace E] {f g : ℝ → E} {t₀ : ℝ}
    (hg : ∀ T ≥ t₀, IntegrableOn g (Icc t₀ T) volume)
    (heq : ∀ t ∈ Ici t₀, f t = f t₀ + ∫ s in t₀..t, g s) :
    IsLocallyACOnIci t₀ f ∧ ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt f (g t) t := by
  have hac_deriv : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval f t₀ T ∧
      ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt f (g t) t := fun T hT ↦
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
      (hg T hT)).mpr fun t ht ↦ heq t ht.1
  refine ⟨fun T hT ↦ (hac_deriv T hT.le).1, ?_⟩
  have hcover : Ici t₀ = ⋃ n : ℕ, Icc t₀ (t₀ + (n : ℝ) + 1) := by
    ext t
    simp only [mem_Ici, mem_iUnion, mem_Icc]
    refine ⟨fun ht ↦ ⟨⌊t - t₀⌋₊, ht, ?_⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    linarith [Nat.lt_floor_add_one (t - t₀)]
  rw [hcover, ae_iff, Measure.restrict_apply' (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc),
    inter_iUnion, measure_iUnion_null_iff]
  intro n
  have hn_ge : t₀ ≤ t₀ + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn := (hac_deriv (t₀ + (n : ℝ) + 1) hn_ge).2
  rwa [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hn

end NormedSpace

section NormedField

variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K] {t₀ : ℝ} {f g : ℝ → K}

/-- Reciprocal of a nonvanishing locally absolutely continuous curve on `[t₀, +∞)`. -/
theorem IsLocallyACOnIci.inv (hg : IsLocallyACOnIci t₀ g) (h0 : ∀ t ∈ Ici t₀, g t ≠ 0) :
    IsLocallyACOnIci t₀ (fun t ↦ (g t)⁻¹) :=
  fun T hT ↦ (hg T hT).inv fun t ht ↦ h0 t (uIcc_of_le hT.le ▸ ht).1

/-- Quotient of two locally absolutely continuous curves with nonvanishing denominator on
`[t₀, +∞)`. -/
theorem IsLocallyACOnIci.div (hf : IsLocallyACOnIci t₀ f) (hg : IsLocallyACOnIci t₀ g)
    (h0 : ∀ t ∈ Ici t₀, g t ≠ 0) : IsLocallyACOnIci t₀ (fun t ↦ f t / g t) :=
  fun T hT ↦ (hf T hT).div (hg T hT) fun t ht ↦ h0 t (uIcc_of_le hT.le ▸ ht).1

end NormedField

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {t₀ : ℝ} {f u v : ℝ → H}

/-- Inner product of two locally absolutely continuous curves is locally absolutely continuous on
`[t₀, +∞)`. -/
theorem IsLocallyACOnIci.inner (hu : IsLocallyACOnIci t₀ u) (hv : IsLocallyACOnIci t₀ v) :
    IsLocallyACOnIci t₀ (fun t ↦ ⟪u t, v t⟫_ℝ) :=
  fun T hT ↦ ((hu T hT).prodMk (hv T hT)).comp_of_contDiffAt
    (φ := fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) fun _ _ ↦ contDiff_inner.contDiffAt

section CompleteHilbertCalculus

variable [CompleteSpace H]

/-- A locally absolutely continuous curve in a complete real Hilbert space has `HasDerivAt`
almost everywhere on `[t₀, +∞)`. -/
theorem IsLocallyACOnIci.ae_hasDerivAt (hf : IsLocallyACOnIci t₀ f) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt f (deriv f t) t := by
  have hcover : Ici t₀ = ⋃ n : ℕ, Icc t₀ (t₀ + (n : ℝ) + 1) := by
    ext t
    simp only [mem_Ici, mem_iUnion, mem_Icc]
    refine ⟨fun ht ↦ ⟨⌊t - t₀⌋₊, ht, ?_⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    linarith [Nat.lt_floor_add_one (t - t₀)]
  rw [hcover, ae_iff, Measure.restrict_apply' (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc),
    inter_iUnion, measure_iUnion_null_iff]
  intro n
  have hn_lt : t₀ < t₀ + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn := (exists_bochner_deriv_of_absolutelyContinuousOnInterval hn_lt.le
    (hf (t₀ + (n : ℝ) + 1) hn_lt)).2.1
  rwa [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hn

/-- Local Bochner integrability of `deriv f` on every `[t₀, T]` (`T ≥ t₀`). -/
theorem IsLocallyACOnIci.locallyIntegrableOn_deriv (hf : IsLocallyACOnIci t₀ f) {T : ℝ}
    (hT : t₀ ≤ T) : IntegrableOn (deriv f) (Icc t₀ T) volume :=
  (exists_bochner_deriv_of_absolutelyContinuousOnInterval hT
    (hf.absolutelyContinuousOnInterval hT)).1

/-- Fundamental theorem of calculus on `[t₀, +∞)` for locally absolutely continuous Hilbert-space
curves: `f t = f t₀ + ∫ s in t₀..t, deriv f s` for all `t ≥ t₀`. -/
theorem IsLocallyACOnIci.eq_add_intervalIntegral (hf : IsLocallyACOnIci t₀ f) {t : ℝ}
    (ht : t ∈ Ici t₀) : f t = f t₀ + ∫ s in t₀..t, deriv f s :=
  (exists_bochner_deriv_of_absolutelyContinuousOnInterval ht
    (hf.absolutelyContinuousOnInterval ht)).2.2 t ⟨ht, le_rfl⟩

/-- Almost-everywhere product rule for `φ • f` on `[t₀, +∞)` in a complete real Hilbert space. -/
theorem IsLocallyACOnIci.ae_hasDerivAt_smul {φ : ℝ → ℝ} (hφ : IsLocallyACOnIci t₀ φ)
    (hf : IsLocallyACOnIci t₀ f) :
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      HasDerivAt (fun s ↦ φ s • f s) (deriv φ t • f t + φ t • deriv f t) t := by
  filter_upwards [hφ.ae_hasDerivAt, hf.ae_hasDerivAt] with t htφ htf
  exact (htφ.smul htf).congr_deriv (add_comm _ _)

/-- Almost-everywhere product rule for `⟪u t, v t⟫_ℝ` on `[t₀, +∞)` in a complete real Hilbert
space. -/
theorem IsLocallyACOnIci.ae_hasDerivAt_inner (hu : IsLocallyACOnIci t₀ u)
    (hv : IsLocallyACOnIci t₀ v) :
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      HasDerivAt (fun s ↦ ⟪u s, v s⟫_ℝ) (⟪deriv u t, v t⟫_ℝ + ⟪u t, deriv v t⟫_ℝ) t := by
  filter_upwards [hu.ae_hasDerivAt, hv.ae_hasDerivAt] with t htu htv
  exact (htu.inner ℝ htv).congr_deriv (add_comm _ _)

end CompleteHilbertCalculus

end InnerProduct

end LocallyAC

end Papers.arxiv_2609_02479
