/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Abdilaziz Zoir Ugli
   Komilov, "Homogenization in fractional phase transitions at the critical scale",
   arXiv:2606.08134, https://arxiv.org/abs/2606.08134v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08134.AsymptoticIntegrals

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Local Single-Jump Recovery Sequences at the Critical Scale

Local linear transition profiles across an isolated jump point, optimal period-cell alignment for
sub-critical oscillation scales `0 ≤ λ₀ < 1`, unshifted transitions for super-critical and resonant
scales `1 ≤ λ₀`, and exact asymptotic transition energy limits for the limsup construction of
Braides–Komilov (`arXiv:2606.08134v1`, `arXiv:2606.08134`, Section 4.2).

## Main declarations

* `Papers.arxiv_2606_08134.singleJumpProfile`: piecewise-affine transition profile of half-width
  `ε` centered at `t_center` interpolating between `s_left` and `-s_left`.
* `Papers.arxiv_2606_08134.kernelDiagMinPoint`,
  `Papers.arxiv_2606_08134.case1JumpCenter`,
  `Papers.arxiv_2606_08134.recoveryJumpCenter`: period-cell diagonal minimizer `t̄ ∈ [0, 1]`,
  sub-critical shifted center `t₁(ε) = δ t̄ + δ ⌊t₁ / δ⌋`, and unified regime-dependent center.
* `Papers.arxiv_2606_08134.tendsto_singleJumpProfile_potential`,
  `Papers.arxiv_2606_08134.singleJumpProfile_energy_sandwich`: vanishing local potential energy
  and quantitative `O(1 / |log ε|)` reduction to the rescaled cross-well double integral `E₁(ε)`.
* `Papers.arxiv_2606_08134.tendsto_case1_singleJumpProfile_energy`,
  `Papers.arxiv_2606_08134.tendsto_case2_singleJumpProfile_energy`,
  `Papers.arxiv_2606_08134.tendsto_singleJumpProfile_energy`,
  `Papers.arxiv_2606_08134.tendsto_singleJumpProfile_energy_seq`: local recovery energy
  convergence `F_ε(u¹_ε, (t₁ - ρ, t₁ + ρ)) → 8 ((1 - λ) a_min + λ ā)` in Case 1 (`λ₀ < 1`),
  Case 2 (`1 ≤ λ₀`), and unified filter/sequential forms.

## Source correspondence

* `2026BK.tex`, Section 4.2:
  * Local profile and error estimates `E₂, E₃, E₄ → 0` (lines 870–934):
    `singleJumpProfile`, `tendsto_singleJumpProfile_potential`,
    `singleJumpProfile_energy_sandwich`.
  * Case 1 (`λ₀ ∈ [0, 1)`, lines 870–1056): `kernelDiagMinPoint`, `case1JumpCenter`,
    `tendsto_case1_singleJumpProfile_energy`.
  * Case 2 (`λ₀ ≥ 1`, lines 1059–1112): `tendsto_case2_singleJumpProfile_energy`.
  * Unified single-jump limit: `recoveryJumpCenter`, `tendsto_singleJumpProfile_energy`,
    `tendsto_singleJumpProfile_energy_seq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08134

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

/-! ### Single-jump recovery profile and optimal shift center -/

section SingleJumpProfile

/-- Local linear recovery profile across a single jump centered at `t_center` of transition
half-width `ε`, taking `s_left` on `(-∞, t_center - ε)` and `-s_left` on `(t_center + ε, ∞)`. -/
def singleJumpProfile (t_center ε s_left : ℝ) (t : ℝ) : ℝ :=
  if t < t_center - ε then s_left
  else if t ≤ t_center + ε then s_left * (t_center - t) / ε
  else -s_left

theorem singleJumpProfile_def (t_center ε s_left : ℝ) :
    singleJumpProfile t_center ε s_left = fun t ↦
      if t < t_center - ε then s_left
      else if t ≤ t_center + ε then s_left * (t_center - t) / ε
      else -s_left := by
  rfl

@[simp]
theorem singleJumpProfile_apply (t_center ε s_left t : ℝ) :
    singleJumpProfile t_center ε s_left t =
      if t < t_center - ε then s_left
      else if t ≤ t_center + ε then s_left * (t_center - t) / ε
      else -s_left := by
  rfl

theorem singleJumpProfile_of_lt {t_center ε s_left t : ℝ} (ht : t < t_center - ε) :
    singleJumpProfile t_center ε s_left t = s_left := by
  rw [singleJumpProfile_apply, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

theorem singleJumpProfile_of_mem_Icc {t_center ε s_left t : ℝ}
    (h₁ : t_center - ε ≤ t) (h₂ : t ≤ t_center + ε) :
    singleJumpProfile t_center ε s_left t = s_left * (t_center - t) / ε := by
  rw [singleJumpProfile_apply, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr h₁ h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h h₂).elim]

theorem singleJumpProfile_of_gt {t_center ε s_left t : ℝ}
    (hε : 0 ≤ ε) (ht : t_center + ε < t) :
    singleJumpProfile t_center ε s_left t = -s_left := by
  rw [singleJumpProfile_apply,
    ite_eq_right_iff.mpr fun h ↦ (by linarith : False).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim]

theorem measurable_singleJumpProfile (t_center ε s_left : ℝ) :
    Measurable (singleJumpProfile t_center ε s_left) := by
  rw [singleJumpProfile_def]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iic
      ((measurable_const.mul (measurable_const.sub measurable_id)).div_const ε)
      measurable_const)

theorem singleJumpProfile_eq_clamp {t_center ε s_left : ℝ} (hε : 0 < ε) (t : ℝ) :
    singleJumpProfile t_center ε s_left t =
      (-s_left) * max (-1) (min 1 ((t - t_center) / ε)) := by
  rw [singleJumpProfile_apply]
  split_ifs with h1 h2
  · have hq : (t - t_center) / ε < -1 := (div_lt_iff₀ hε).mpr (by linarith)
    rw [min_eq_right (by linarith), max_eq_left hq.le]; ring
  · push Not at h1
    have hq1 : -1 ≤ (t - t_center) / ε := (le_div_iff₀ hε).mpr (by linarith)
    have hq2 : (t - t_center) / ε ≤ 1 := (div_le_iff₀ hε).mpr (by linarith)
    rw [min_eq_right hq2, max_eq_right hq1]; ring
  · push Not at h1 h2
    have hq : 1 < (t - t_center) / ε := (lt_div_iff₀ hε).mpr (by linarith)
    rw [min_eq_left hq.le, max_eq_right (by norm_num)]; ring

theorem continuous_singleJumpProfile {t_center ε : ℝ} (hε : 0 < ε) (s_left : ℝ) :
    Continuous (singleJumpProfile t_center ε s_left) := by
  have heq : singleJumpProfile t_center ε s_left =
      fun t ↦ (-s_left) * max (-1) (min 1 ((t - t_center) / ε)) :=
    funext (singleJumpProfile_eq_clamp hε)
  rw [heq]
  exact continuous_const.mul
    (continuous_const.max
      (continuous_const.min ((continuous_id.sub continuous_const).div_const ε)))

theorem abs_singleJumpProfile_le_one {s_left : ℝ} (hs : s_left = -1 ∨ s_left = 1)
    (t_center ε t : ℝ) :
    |singleJumpProfile t_center ε s_left t| ≤ 1 := by
  have hsl : |s_left| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [singleJumpProfile_apply]
  split_ifs with h1 h2
  · rw [hsl]
  · push Not at h1
    have hε_nn : 0 ≤ ε := by linarith
    rcases eq_or_lt_of_le hε_nn with rfl | hε_pos
    · simp
    · rw [abs_div, abs_mul, hsl, one_mul, abs_of_pos hε_pos, div_le_one hε_pos]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_neg, hsl]

theorem abs_singleJumpProfile_sub_le {t_center ε s_left : ℝ} (hε : 0 < ε)
    (hs : s_left = -1 ∨ s_left = 1) (s t : ℝ) :
    |singleJumpProfile t_center ε s_left s - singleJumpProfile t_center ε s_left t| ≤
      |s - t| / ε := by
  have hsl : |s_left| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [singleJumpProfile_eq_clamp hε s, singleJumpProfile_eq_clamp hε t, ← mul_sub,
    abs_mul, abs_neg, hsl, one_mul]
  let xs : ℝ := (s - t_center) / ε
  let xt : ℝ := (t - t_center) / ε
  have hclamp : |max (-1) (min 1 xs) - max (-1) (min 1 xt)| ≤ |xs - xt| := by
    have hmin : |min 1 xs - min 1 xt| ≤ |xs - xt| := by
      rcases le_total 1 xs with h1 | h1 <;> rcases le_total 1 xt with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, *]
      · simp
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · exact le_rfl
    refine le_trans ?_ hmin
    let m1 : ℝ := min 1 xs
    let m2 : ℝ := min 1 xt
    change |max (-1) m1 - max (-1) m2| ≤ |m1 - m2|
    rcases le_total (-1) m1 with h1 | h1 <;> rcases le_total (-1) m2 with h2 | h2 <;>
      simp only [max_eq_left, max_eq_right, *]
    · exact le_rfl
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · simp
  refine hclamp.trans_eq ?_
  dsimp only [xs, xt]
  rw [← sub_div, show s - t_center - (t - t_center) = s - t by ring, abs_div, abs_of_pos hε]

/-- Point in `[0, 1]` attaining `a(t_bar, t_bar) = kernelDiagMin a` when one exists, and `0`
otherwise. -/
def kernelDiagMinPoint (a : ℝ → ℝ → ℝ) : ℝ := by
  classical
  exact if h : ∃ t_bar ∈ Icc (0 : ℝ) 1, a t_bar t_bar = kernelDiagMin a then h.choose else 0

theorem kernelDiagMinPoint_def (a : ℝ → ℝ → ℝ) :
    kernelDiagMinPoint a = by
      classical
      exact if h : ∃ t_bar ∈ Icc (0 : ℝ) 1, a t_bar t_bar = kernelDiagMin a then h.choose
        else 0 := by
  rfl

theorem kernelDiagMinPoint_mem_Icc (a : ℝ → ℝ → ℝ) :
    kernelDiagMinPoint a ∈ Icc (0 : ℝ) 1 := by
  classical
  rw [kernelDiagMinPoint_def]
  split_ifs with h
  · exact h.choose_spec.1
  · exact ⟨le_rfl, zero_le_one⟩

theorem IsPeriodicKernel.apply_kernelDiagMinPoint {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) :
    a (kernelDiagMinPoint a) (kernelDiagMinPoint a) = kernelDiagMin a := by
  classical
  rw [kernelDiagMinPoint_def]
  split_ifs with h
  · exact h.choose_spec.2
  · exact (h ha.kernelDiagMin_attained).elim

/-- Sub-critical jump center `t₁(ε) := δ * t_bar + δ * ⌊t₁ / δ⌋` aligned with a period-cell
minimizer `t_bar` of `t ↦ a(t, t)`. -/
def case1JumpCenter (a : ℝ → ℝ → ℝ) (δ t₁ : ℝ) : ℝ :=
  δ * kernelDiagMinPoint a + δ * (⌊t₁ / δ⌋ : ℝ)

theorem case1JumpCenter_def (a : ℝ → ℝ → ℝ) (δ : ℝ) :
    case1JumpCenter a δ = fun t₁ ↦ δ * kernelDiagMinPoint a + δ * (⌊t₁ / δ⌋ : ℝ) := by
  rfl

@[simp]
theorem case1JumpCenter_apply (a : ℝ → ℝ → ℝ) (δ t₁ : ℝ) :
    case1JumpCenter a δ t₁ = δ * kernelDiagMinPoint a + δ * (⌊t₁ / δ⌋ : ℝ) := by
  rfl

theorem abs_case1JumpCenter_sub_le (a : ℝ → ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (t₁ : ℝ) :
    |case1JumpCenter a δ t₁ - t₁| ≤ δ := by
  rw [case1JumpCenter_apply]
  have ht_bar := kernelDiagMinPoint_mem_Icc a
  have hfl_le : δ * (⌊t₁ / δ⌋ : ℝ) ≤ t₁ := by
    have := mul_le_mul_of_nonneg_left (Int.floor_le (t₁ / δ)) hδ.le
    rwa [mul_div_cancel₀ t₁ hδ.ne'] at this
  have hfl_gt : t₁ - δ < δ * (⌊t₁ / δ⌋ : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (t₁ / δ)) hδ
    rw [mul_add, mul_one, mul_div_cancel₀ t₁ hδ.ne'] at h1
    linarith
  have hbar_nn : 0 ≤ δ * kernelDiagMinPoint a := mul_nonneg hδ.le ht_bar.1
  have hbar_le : δ * kernelDiagMinPoint a ≤ δ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht_bar.2 hδ.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Unified jump center `t₁(ε)` across regimes: `case1JumpCenter a δ t₁` when `lam₀ < 1`, and
`t₁` when `1 ≤ lam₀`. -/
def recoveryJumpCenter (a : ℝ → ℝ → ℝ) (lam₀ δ t₁ : ℝ) : ℝ :=
  if lam₀ < 1 then case1JumpCenter a δ t₁ else t₁

theorem recoveryJumpCenter_def (a : ℝ → ℝ → ℝ) (lam₀ δ : ℝ) :
    recoveryJumpCenter a lam₀ δ = fun t₁ ↦ if lam₀ < 1 then case1JumpCenter a δ t₁ else t₁ := by
  rfl

@[simp]
theorem recoveryJumpCenter_apply (a : ℝ → ℝ → ℝ) (lam₀ δ t₁ : ℝ) :
    recoveryJumpCenter a lam₀ δ t₁ = if lam₀ < 1 then case1JumpCenter a δ t₁ else t₁ := by
  rfl

theorem recoveryJumpCenter_of_lt {a : ℝ → ℝ → ℝ} {lam₀ : ℝ} (h : lam₀ < 1) (δ t₁ : ℝ) :
    recoveryJumpCenter a lam₀ δ t₁ = case1JumpCenter a δ t₁ :=
  ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

theorem recoveryJumpCenter_of_ge {a : ℝ → ℝ → ℝ} {lam₀ : ℝ} (h : 1 ≤ lam₀) (δ t₁ : ℝ) :
    recoveryJumpCenter a lam₀ δ t₁ = t₁ :=
  ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr h hlt).elim

theorem abs_recoveryJumpCenter_sub_le (a : ℝ → ℝ → ℝ) (lam₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (t₁ : ℝ) :
    |recoveryJumpCenter a lam₀ δ t₁ - t₁| ≤ δ := by
  rw [recoveryJumpCenter_apply]
  split_ifs
  · exact abs_case1JumpCenter_sub_le a hδ t₁
  · simp only [sub_self, abs_zero, hδ.le]

end SingleJumpProfile

/-! ### Open-interval Lebesgue integral decompositions and local error bounds -/

section LocalErrorBounds

/-- Additive decomposition of `∫⁻ t in Ioo x z, f t` at an intermediate point `y ∈ [x, z]`. -/
theorem setLIntegral_Ioo_split {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo x z, f t = (∫⁻ t in Ioo x y, f t) + (∫⁻ t in Ioo y z, f t) := by
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · simp
  rcases eq_or_lt_of_le hyz with rfl | hyz_lt
  · simp
  have hunion : Ioc x y ∪ Ioo y z = Ioo x z := by
    ext t; simp only [mem_union, mem_Ioc, mem_Ioo]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2.trans_lt hyz_lt⟩
      · exact ⟨hxy_lt.trans h1, h2⟩
    · rcases le_or_gt t y with hty | hty
      · exact Or.inl ⟨h.1, hty⟩
      · exact Or.inr ⟨hty, h.2⟩
  have hdisj : Disjoint (Ioc x y) (Ioo y z) :=
    disjoint_left.mpr fun t ht1 ht2 ↦ ht2.1.not_ge ht1.2
  rw [← hunion, lintegral_union measurableSet_Ioo hdisj,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := x) (b := y) (μ := volume))]

/-- Symmetric double-integral decomposition of `∫⁻ t in Ioo x z, ∫⁻ s in Ioo x z, Φ t s` at
`y ∈ [x, z]`. -/
theorem setLIntegral_double_Ioo_split {Φ : ℝ → ℝ → ℝ≥0∞}
    (hΦ_meas : Measurable fun p : ℝ × ℝ ↦ Φ p.1 p.2)
    (hΦ_symm : ∀ t s, Φ t s = Φ s t)
    {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    (∫⁻ t in Ioo x z, ∫⁻ s in Ioo x z, Φ t s) =
      (∫⁻ t in Ioo x y, ∫⁻ s in Ioo x y, Φ t s) +
        (∫⁻ t in Ioo y z, ∫⁻ s in Ioo y z, Φ t s) +
        2 * (∫⁻ t in Ioo y z, ∫⁻ s in Ioo x y, Φ t s) := by
  have hm_xy : Measurable fun t ↦ ∫⁻ s in Ioo x y, Φ t s := hΦ_meas.lintegral_prod_right'
  have hswap : (∫⁻ t in Ioo x y, ∫⁻ s in Ioo y z, Φ t s) =
      ∫⁻ t in Ioo y z, ∫⁻ s in Ioo x y, Φ t s := by
    rw [lintegral_lintegral_swap hΦ_meas.aemeasurable]
    exact lintegral_congr fun s ↦ lintegral_congr fun t ↦ hΦ_symm t s
  have hrow : ∀ A : Set ℝ,
      (∫⁻ t in A, ∫⁻ s in Ioo x z, Φ t s) =
        (∫⁻ t in A, ∫⁻ s in Ioo x y, Φ t s) + (∫⁻ t in A, ∫⁻ s in Ioo y z, Φ t s) := fun A ↦ by
    rw [← lintegral_add_left hm_xy]
    exact lintegral_congr fun t ↦ setLIntegral_Ioo_split hxy hyz (Φ t)
  rw [setLIntegral_Ioo_split hxy hyz, hrow (Ioo x y), hrow (Ioo y z), hswap, two_mul]
  ac_rfl

private lemma setLIntegral_Ioo_inv_sq_left_le {x y t : ℝ} (hxy : x ≤ y) (hyt : y < t) :
    (∫⁻ s in Ioo x y, (ENNReal.ofReal ((t - s) ^ 2))⁻¹) ≤ ENNReal.ofReal ((t - y)⁻¹) := by
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · simp
  have hcont : ContinuousOn (fun s : ℝ ↦ ((t - s) ^ 2)⁻¹) (Icc x y) :=
    ContinuousOn.inv₀ ((continuous_const.sub continuous_id).pow 2).continuousOn
      fun s hs ↦ pow_ne_zero 2 (by dsimp; linarith [hs.2])
  have hint : IntervalIntegrable (fun s : ℝ ↦ ((t - s) ^ 2)⁻¹) volume x y :=
    hcont.intervalIntegrable_of_Icc hxy_lt.le
  have hderiv : ∀ s ∈ uIcc x y, HasDerivAt (fun s : ℝ ↦ (t - s)⁻¹) (((t - s) ^ 2)⁻¹) s := by
    intro s hs
    rw [Set.uIcc_of_le hxy_lt.le] at hs
    have hts : t - s ≠ 0 := by linarith [hs.2]
    convert ((hasDerivAt_id' s).const_sub t).inv hts using 1
    field_simp [hts]
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc x y)] fun s : ℝ ↦ ((t - s) ^ 2)⁻¹ :=
    Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have heq : (∫⁻ s in Ioc x y, (ENNReal.ofReal ((t - s) ^ 2))⁻¹) =
      ∫⁻ s in Ioc x y, ENNReal.ofReal (((t - s) ^ 2)⁻¹) :=
    setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      (ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (by linarith [hs.2]))).symm
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)), heq,
    ← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
    ← intervalIntegral.integral_of_le hxy_lt.le, hval]
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ (inv_nonneg.mpr (by linarith)))

private lemma setLIntegral_Ioo_inv_sq_right_le {s y z : ℝ} (hsy : s < y) (hyz : y ≤ z) :
    (∫⁻ t in Ioo y z, (ENNReal.ofReal ((t - s) ^ 2))⁻¹) ≤ ENNReal.ofReal ((y - s)⁻¹) := by
  rcases eq_or_lt_of_le hyz with rfl | hyz_lt
  · simp
  have hcont : ContinuousOn (fun t : ℝ ↦ ((t - s) ^ 2)⁻¹) (Icc y z) :=
    ContinuousOn.inv₀ ((continuous_id.sub continuous_const).pow 2).continuousOn
      fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith [ht.1])
  have hint : IntervalIntegrable (fun t : ℝ ↦ ((t - s) ^ 2)⁻¹) volume y z :=
    hcont.intervalIntegrable_of_Icc hyz_lt.le
  have hderiv : ∀ t ∈ uIcc y z, HasDerivAt (fun t : ℝ ↦ -(t - s)⁻¹) (((t - s) ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hyz_lt.le] at ht
    have hts : t - s ≠ 0 := by linarith [ht.1]
    convert (((hasDerivAt_id' t).sub_const s).inv hts).neg using 1
    field_simp [hts]
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc y z)] fun t : ℝ ↦ ((t - s) ^ 2)⁻¹ :=
    Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have heq : (∫⁻ t in Ioc y z, (ENNReal.ofReal ((t - s) ^ 2))⁻¹) =
      ∫⁻ t in Ioc y z, ENNReal.ofReal (((t - s) ^ 2)⁻¹) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      (ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (by linarith [ht.1]))).symm
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)), heq,
    ← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
    ← intervalIntegral.integral_of_le hyz_lt.le, hval]
  exact ENNReal.ofReal_le_ofReal (by
    have : 0 ≤ (z - s)⁻¹ := inv_nonneg.mpr (by linarith)
    linarith)

private lemma setLIntegral_Ioo_sub_left_eq {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ t in Ioo a b, ENNReal.ofReal (t - a)) = ENNReal.ofReal ((b - a) ^ 2 / 2) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t - a) volume a b :=
    (continuous_id.sub continuous_const).intervalIntegrable a b
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2 / 2) (t - a) t := fun t _ ↦ by
    convert (((hasDerivAt_id' t).sub_const a).pow 2).div_const 2 using 1
    ring
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun t : ℝ ↦ t - a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [Pi.zero_apply]; linarith [ht.1]
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
    ← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
    ← intervalIntegral.integral_of_le hab, hval]
  congr 1; ring

private lemma setLIntegral_Ioo_sub_right_eq {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ s in Ioo a b, ENNReal.ofReal (b - s)) = ENNReal.ofReal ((b - a) ^ 2 / 2) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ b - s) volume a b :=
    (continuous_const.sub continuous_id).intervalIntegrable a b
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ -((b - s) ^ 2 / 2)) (b - s) s :=
    fun s _ ↦ by
      convert ((((hasDerivAt_id' s).const_sub b).pow 2).div_const 2).neg using 1
      ring
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun s : ℝ ↦ b - s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [Pi.zero_apply]; linarith [hs.2]
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
    ← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
    ← intervalIntegral.integral_of_le hab, hval]
  congr 1; ring

private lemma singleJumpProfile_potential_le {W : ℝ → ℝ} {t_c ε l r s_left M_W : ℝ}
    (hW : IsDoubleWellPotential W) (hM_nn : 0 ≤ M_W)
    (hM_W : ∀ x ∈ Icc (-1 : ℝ) 1, W x ≤ M_W)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hs : s_left = -1 ∨ s_left = 1) :
    (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
        (∫⁻ t in Ioo l r, ENNReal.ofReal (W (singleJumpProfile t_c ε s_left t))) ≤
      ENNReal.ofReal (2 * M_W / |Real.log ε|) := by
  have habs_pos : 0 < |Real.log ε| :=
    abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε₀ hε₁.ne)
  let J : Set ℝ := Icc (t_c - ε) (t_c + ε)
  have hpt : ∀ t : ℝ,
      ENNReal.ofReal (W (singleJumpProfile t_c ε s_left t)) ≤
        J.indicator (fun _ ↦ ENNReal.ofReal M_W) t := fun t ↦ by
    by_cases htJ : t ∈ J
    · rw [Set.indicator_of_mem htJ]
      exact ENNReal.ofReal_le_ofReal
        (hM_W _ (abs_le.mp (abs_singleJumpProfile_le_one hs t_c ε t)))
    · rw [Set.indicator_of_notMem htJ]
      have hval : singleJumpProfile t_c ε s_left t = -1 ∨
          singleJumpProfile t_c ε s_left t = 1 := by
        rw [singleJumpProfile_apply]
        split_ifs with h1 h2
        · exact hs
        · exfalso; exact htJ ⟨not_lt.mp h1, h2⟩
        · rcases hs with rfl | rfl <;> simp
      rcases hval with h0 | h0
      · rw [h0, hW.apply_neg_one]; simp
      · rw [h0, hW.apply_one]; simp
  have hint_le :
      (∫⁻ t in Ioo l r, ENNReal.ofReal (W (singleJumpProfile t_c ε s_left t))) ≤
        ENNReal.ofReal (2 * ε * M_W) := by
    calc (∫⁻ t in Ioo l r, ENNReal.ofReal (W (singleJumpProfile t_c ε s_left t)))
        ≤ ∫⁻ t, J.indicator (fun _ ↦ ENNReal.ofReal M_W) t :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono hpt)
      _ = ENNReal.ofReal M_W * volume J := lintegral_indicator_const measurableSet_Icc _
      _ = ENNReal.ofReal (2 * ε * M_W) := by
          rw [Real.volume_Icc, show t_c + ε - (t_c - ε) = 2 * ε by ring,
            ← ENNReal.ofReal_mul hM_nn, mul_comm]
  have hpos : 0 < ε * |Real.log ε| := mul_pos hε₀ habs_pos
  refine (mul_le_mul' le_rfl hint_le).trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  congr 1; field_simp [hε₀.ne', habs_pos.ne']

/-- Vanishing potential energy `(ε |log ε|)⁻¹ ∫_{l}^{r} W(u_ε(t)) dt → 0` for any single-jump
profile family as `ε → 0⁺`. -/
theorem tendsto_singleJumpProfile_potential {W : ℝ → ℝ} (hW : IsDoubleWellPotential W)
    (t_c : ℝ → ℝ) (l r : ℝ) {s_left : ℝ} (hs : s_left = -1 ∨ s_left = 1) :
    Tendsto
      (fun ε ↦ (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
        ∫⁻ t in Ioo l r, ENNReal.ofReal (W (singleJumpProfile (t_c ε) ε s_left t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hW.continuous.continuousOn
  let M_W : ℝ := max M 0
  have hM_nn : 0 ≤ M_W := le_max_right _ _
  have hM_le : ∀ x ∈ Icc (-1 : ℝ) 1, W x ≤ M_W := fun x hx ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _))
  have hlim_real : Tendsto (fun ε ↦ 2 * M_W / |Real.log ε|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_abs_log_atTop tendsto_id)
  have hlim_enn : Tendsto (fun ε ↦ ENNReal.ofReal (2 * M_W / |Real.log ε|))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact singleJumpProfile_potential_le hW hM_nn hM_le hε.1 hε.2 hs

private lemma enorm_sq_eq_ofReal_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- Deterministic sandwich for `slobodeckijTransitionEnergyWeighted` of `singleJumpProfile`
on `(l, r)` when `l < t_c - ε` and `t_c + ε < r`, reducing the full energy up to
`(2 M_W + 12 β) / |log ε|` to the rescaled separated double integral `E₁`. -/
theorem singleJumpProfile_energy_sandwich {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β δ ε l r t_c s_left M_W : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hM_nn : 0 ≤ M_W) (hM_W : ∀ x ∈ Icc (-1 : ℝ) 1, W x ≤ M_W)
    (hδ : 0 < δ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hs : s_left = -1 ∨ s_left = 1)
    (hl : l < t_c - ε) (hr : t_c + ε < r) :
    let E₁ : ℝ := (8 / |Real.log ε|) *
      ∫ u in (ε / δ)..((r - t_c) / δ), ∫ v in (ε / δ)..((t_c - l) / δ),
        a (t_c / δ + u) (t_c / δ - v) / (u + v) ^ 2
    ENNReal.ofReal E₁ ≤
        slobodeckijTransitionEnergyWeighted W (fun s t ↦ a (s / δ) (t / δ)) ε l r
          (singleJumpProfile t_c ε s_left) ∧
      slobodeckijTransitionEnergyWeighted W (fun s t ↦ a (s / δ) (t / δ)) ε l r
          (singleJumpProfile t_c ε s_left) ≤
        ENNReal.ofReal (E₁ + (2 * M_W + 12 * β) / |Real.log ε|) := by
  intro E₁
  have habs_pos : 0 < |Real.log ε| :=
    abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε₀ hε₁.ne)
  have hβ_nn : 0 ≤ β := ha.beta_pos.le
  let u₀ : ℝ → ℝ := singleJumpProfile t_c ε s_left
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    ENNReal.ofReal (a (s / δ) (t / δ)) * (‖u₀ t - u₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))
  have hΦ_meas : Measurable fun p : ℝ × ℝ ↦ Φ p.1 p.2 := by
    have hu_m := measurable_singleJumpProfile t_c ε s_left
    exact ((ENNReal.continuous_ofReal.comp
      (ha.continuous.comp ((continuous_snd.div_const δ).prodMk
        (continuous_fst.div_const δ)))).measurable).mul
      ((((hu_m.comp measurable_fst).sub (hu_m.comp measurable_snd)).eNorm.pow_const 2).div
        (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal))
  have hΦ_symm : ∀ t s, Φ t s = Φ s t := fun t s ↦ by
    dsimp only [Φ]
    rw [ha.symm (s / δ) (t / δ),
      show ‖u₀ t - u₀ s‖ₑ = ‖u₀ s - u₀ t‖ₑ by rw [← eNorm_neg, neg_sub],
      show (t - s) ^ 2 = (s - t) ^ 2 by ring]
  have hswap_rect : ∀ A B : Set ℝ,
      (∫⁻ t in A, ∫⁻ s in B, Φ t s) = ∫⁻ s in B, ∫⁻ t in A, Φ s t := fun A B ↦ by
    rw [lintegral_lintegral_swap hΦ_meas.aemeasurable]
    exact lintegral_congr fun s ↦ lintegral_congr fun t ↦ hΦ_symm t s
  have hpot_ub :
      (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ * (∫⁻ t in Ioo l r, ENNReal.ofReal (W (u₀ t))) ≤
        ENNReal.ofReal (2 * M_W / |Real.log ε|) :=
    singleJumpProfile_potential_le hW hM_nn hM_W hε₀ hε₁ hs
  -- Three-block decomposition of Ioo l r into I_L, I_M, I_R
  let I_L : Set ℝ := Ioo l (t_c - ε)
  let I_M : Set ℝ := Ioo (t_c - ε) (t_c + ε)
  let I_R : Set ℝ := Ioo (t_c + ε) r
  have hm_lt : t_c - ε < t_c + ε := by linarith
  have hLL : (∫⁻ t in I_L, ∫⁻ s in I_L, Φ t s) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans lintegral_zero
    refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs_in ↦ ?_).trans lintegral_zero
    dsimp only [Φ, u₀]
    rw [singleJumpProfile_of_lt ht.2, singleJumpProfile_of_lt hs_in.2, sub_self, eNorm_zero]
    simp
  have hRR : (∫⁻ t in I_R, ∫⁻ s in I_R, Φ t s) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans lintegral_zero
    refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs_in ↦ ?_).trans lintegral_zero
    dsimp only [Φ, u₀]
    rw [singleJumpProfile_of_gt hε₀.le ht.1, singleJumpProfile_of_gt hε₀.le hs_in.1, sub_self,
      eNorm_zero]
    simp
  have hdecomp :
      (∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, Φ t s) =
        2 * (∫⁻ t in I_R, ∫⁻ s in I_L, Φ t s) +
          ((∫⁻ t in I_M, ∫⁻ s in I_M, Φ t s) +
            2 * (∫⁻ t in I_M, ∫⁻ s in I_L, Φ t s) +
            2 * (∫⁻ s in I_M, ∫⁻ t in I_R, Φ s t)) := by
    have h1 := setLIntegral_double_Ioo_split hΦ_meas hΦ_symm hl.le (hm_lt.trans hr).le
    have h2 := setLIntegral_double_Ioo_split hΦ_meas hΦ_symm hm_lt.le hr.le
    have h3 := setLIntegral_Ioo_split hm_lt.le hr.le (fun t ↦ ∫⁻ s in I_L, Φ t s)
    have h4 := hswap_rect I_R I_M
    change (∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, Φ t s) = _ at h1
    rw [h1, hLL, zero_add, h2, hRR, add_zero, h3, h4, mul_add]
    dsimp only [I_L, I_M, I_R]
    ac_rfl
  -- Bound E₂ (I_M × I_M) ≤ 4 β
  have hE₂ : (∫⁻ t in I_M, ∫⁻ s in I_M, Φ t s) ≤ ENNReal.ofReal (4 * β) := by
    have hpt : ∀ t s : ℝ, Φ t s ≤ ENNReal.ofReal (β / ε ^ 2) := fun t s ↦ by
      dsimp only [Φ]
      by_cases hts : t = s
      · subst hts; simp
      · have hpos : 0 < (t - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hts)
        have hlip := abs_singleJumpProfile_sub_le (t_center := t_c) hε₀ hs t s
        have hsq : (u₀ t - u₀ s) ^ 2 ≤ (t - s) ^ 2 / ε ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
          rwa [sq_abs, div_pow, sq_abs] at h1
        rw [enorm_sq_eq_ofReal_sq, ← ENNReal.ofReal_div_of_pos hpos,
          ← ENNReal.ofReal_mul (ha.nonneg _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc a (s / δ) (t / δ) * ((u₀ t - u₀ s) ^ 2 / (t - s) ^ 2)
            ≤ β * (((t - s) ^ 2 / ε ^ 2) / (t - s) ^ 2) :=
              mul_le_mul (ha.le_beta _ _)
                (div_le_div_of_nonneg_right hsq hpos.le) (by positivity) hβ_nn
          _ = β / ε ^ 2 := by field_simp [hpos.ne', hε₀.ne']
    have hvol_M : volume I_M = ENNReal.ofReal (2 * ε) := by
      dsimp only [I_M]
      rw [Real.volume_Ioo, show t_c + ε - (t_c - ε) = 2 * ε by ring]
    calc (∫⁻ t in I_M, ∫⁻ s in I_M, Φ t s)
        ≤ ∫⁻ _t in I_M, ∫⁻ _s in I_M, ENNReal.ofReal (β / ε ^ 2) :=
          lintegral_mono fun t ↦ lintegral_mono fun s ↦ hpt t s
      _ = ENNReal.ofReal (β / ε ^ 2) * volume I_M * volume I_M := by
          simp only [setLIntegral_const]
      _ = ENNReal.ofReal (4 * β) := by
          rw [hvol_M, ← ENNReal.ofReal_mul (div_nonneg hβ_nn (sq_nonneg _)),
            ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hβ_nn (sq_nonneg _)) (by positivity))]
          congr 1; field_simp [hε₀.ne']; ring
  -- Bound E₃ (2 * I_M × I_L) ≤ 4 β
  have hE₃ : 2 * (∫⁻ t in I_M, ∫⁻ s in I_L, Φ t s) ≤ ENNReal.ofReal (4 * β) := by
    have hu_left : u₀ (t_c - ε) = s_left := by
      dsimp only [u₀]
      rw [singleJumpProfile_of_mem_Icc le_rfl hm_lt.le]
      field_simp [hε₀.ne']; ring
    have hinner : ∀ t ∈ I_M,
        (∫⁻ s in I_L, Φ t s) ≤ ENNReal.ofReal ((β / ε ^ 2) * (t - (t_c - ε))) := fun t ht ↦ by
      have ht_pos : 0 < t - (t_c - ε) := sub_pos.mpr ht.1
      have hpt : ∀ s ∈ I_L, Φ t s ≤
          ENNReal.ofReal (β * ((t - (t_c - ε)) / ε) ^ 2) *
            (ENNReal.ofReal ((t - s) ^ 2))⁻¹ := fun s hs_in ↦ by
        dsimp only [Φ]
        have hts_pos : 0 < (t - s) ^ 2 := sq_pos_of_pos (by linarith [ht.1, hs_in.2])
        have hu_s : u₀ s = u₀ (t_c - ε) := (singleJumpProfile_of_lt hs_in.2).trans hu_left.symm
        have hlip : |u₀ t - u₀ s| ≤ (t - (t_c - ε)) / ε := by
          rw [hu_s, ← abs_of_pos ht_pos]
          exact abs_singleJumpProfile_sub_le hε₀ hs t (t_c - ε)
        have hsq : (u₀ t - u₀ s) ^ 2 ≤ ((t - (t_c - ε)) / ε) ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
          rwa [sq_abs] at h1
        rw [enorm_sq_eq_ofReal_sq, ← ENNReal.ofReal_div_of_pos hts_pos,
          ← ENNReal.ofReal_mul (ha.nonneg _ _), ← ENNReal.ofReal_inv_of_pos hts_pos,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_div_assoc, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (ha.le_beta _ _) hsq (sq_nonneg _) hβ_nn) hts_pos.le
      calc (∫⁻ s in I_L, Φ t s)
          ≤ ∫⁻ s in I_L, ENNReal.ofReal (β * ((t - (t_c - ε)) / ε) ^ 2) *
              (ENNReal.ofReal ((t - s) ^ 2))⁻¹ := setLIntegral_mono' measurableSet_Ioo hpt
        _ = ENNReal.ofReal (β * ((t - (t_c - ε)) / ε) ^ 2) *
              ∫⁻ s in I_L, (ENNReal.ofReal ((t - s) ^ 2))⁻¹ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (β * ((t - (t_c - ε)) / ε) ^ 2) *
              ENNReal.ofReal ((t - (t_c - ε))⁻¹) :=
            mul_le_mul' le_rfl (setLIntegral_Ioo_inv_sq_left_le hl.le ht.1)
        _ = ENNReal.ofReal ((β / ε ^ 2) * (t - (t_c - ε))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hε₀.ne', ht_pos.ne']
    calc 2 * (∫⁻ t in I_M, ∫⁻ s in I_L, Φ t s)
        ≤ 2 * ∫⁻ t in I_M, ENNReal.ofReal ((β / ε ^ 2) * (t - (t_c - ε))) :=
          mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo hinner)
      _ = 2 * (ENNReal.ofReal (β / ε ^ 2) * ∫⁻ t in I_M, ENNReal.ofReal (t - (t_c - ε))) := by
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦
            ENNReal.ofReal_mul (div_nonneg hβ_nn (sq_nonneg _))
      _ = ENNReal.ofReal (4 * β) := by
          rw [setLIntegral_Ioo_sub_left_eq hm_lt.le,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
            ← ENNReal.ofReal_mul (div_nonneg hβ_nn (sq_nonneg _)),
            ← ENNReal.ofReal_mul zero_le_two]
          congr 1; field_simp [hε₀.ne']; ring
  -- Bound E₄ (2 * I_M × I_R) ≤ 4 β
  have hE₄ : 2 * (∫⁻ s in I_M, ∫⁻ t in I_R, Φ s t) ≤ ENNReal.ofReal (4 * β) := by
    have hu_right : u₀ (t_c + ε) = -s_left := by
      dsimp only [u₀]
      rw [singleJumpProfile_of_mem_Icc hm_lt.le le_rfl]
      field_simp [hε₀.ne']; ring
    have hinner : ∀ s ∈ I_M,
        (∫⁻ t in I_R, Φ s t) ≤ ENNReal.ofReal ((β / ε ^ 2) * ((t_c + ε) - s)) := fun s hs_in ↦ by
      have hs_pos : 0 < (t_c + ε) - s := sub_pos.mpr hs_in.2
      have hpt : ∀ t ∈ I_R, Φ s t ≤
          ENNReal.ofReal (β * (((t_c + ε) - s) / ε) ^ 2) *
            (ENNReal.ofReal ((t - s) ^ 2))⁻¹ := fun t ht ↦ by
        rw [hΦ_symm s t]
        dsimp only [Φ]
        have hts_pos : 0 < (t - s) ^ 2 := sq_pos_of_pos (by linarith [hs_in.2, ht.1])
        have hu_t : u₀ t = u₀ (t_c + ε) :=
          (singleJumpProfile_of_gt hε₀.le ht.1).trans hu_right.symm
        have hlip : |u₀ t - u₀ s| ≤ ((t_c + ε) - s) / ε := by
          rw [hu_t, ← abs_of_pos hs_pos]
          exact abs_singleJumpProfile_sub_le hε₀ hs (t_c + ε) s
        have hsq : (u₀ t - u₀ s) ^ 2 ≤ (((t_c + ε) - s) / ε) ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
          rwa [sq_abs] at h1
        rw [enorm_sq_eq_ofReal_sq, ← ENNReal.ofReal_div_of_pos hts_pos,
          ← ENNReal.ofReal_mul (ha.nonneg _ _), ← ENNReal.ofReal_inv_of_pos hts_pos,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_div_assoc, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (ha.le_beta _ _) hsq (sq_nonneg _) hβ_nn) hts_pos.le
      calc (∫⁻ t in I_R, Φ s t)
          ≤ ∫⁻ t in I_R, ENNReal.ofReal (β * (((t_c + ε) - s) / ε) ^ 2) *
              (ENNReal.ofReal ((t - s) ^ 2))⁻¹ := setLIntegral_mono' measurableSet_Ioo hpt
        _ = ENNReal.ofReal (β * (((t_c + ε) - s) / ε) ^ 2) *
              ∫⁻ t in I_R, (ENNReal.ofReal ((t - s) ^ 2))⁻¹ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (β * (((t_c + ε) - s) / ε) ^ 2) *
              ENNReal.ofReal (((t_c + ε) - s)⁻¹) :=
            mul_le_mul' le_rfl (setLIntegral_Ioo_inv_sq_right_le hs_in.2 hr.le)
        _ = ENNReal.ofReal ((β / ε ^ 2) * ((t_c + ε) - s)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hε₀.ne', hs_pos.ne']
    calc 2 * (∫⁻ s in I_M, ∫⁻ t in I_R, Φ s t)
        ≤ 2 * ∫⁻ s in I_M, ENNReal.ofReal ((β / ε ^ 2) * ((t_c + ε) - s)) :=
          mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo hinner)
      _ = 2 * (ENNReal.ofReal (β / ε ^ 2) * ∫⁻ s in I_M, ENNReal.ofReal ((t_c + ε) - s)) := by
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦
            ENNReal.ofReal_mul (div_nonneg hβ_nn (sq_nonneg _))
      _ = ENNReal.ofReal (4 * β) := by
          rw [setLIntegral_Ioo_sub_right_eq hm_lt.le,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
            ← ENNReal.ofReal_mul (div_nonneg hβ_nn (sq_nonneg _)),
            ← ENNReal.ofReal_mul zero_le_two]
          congr 1; field_simp [hε₀.ne']; ring
  -- Identify (|log ε|)⁻¹ * 2 * ∫_{I_R} ∫_{I_L} Φ with ENNReal.ofReal E₁
  have hE₁_eq :
      (ENNReal.ofReal |Real.log ε|)⁻¹ * (2 * ∫⁻ t in I_R, ∫⁻ s in I_L, Φ t s) =
        ENNReal.ofReal E₁ := by
    have hsl_sq : s_left ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    let ψ : ℝ → ℝ → ℝ := fun t s ↦ a (t / δ) (s / δ) / (t - s) ^ 2
    have hψ_cont_on : ContinuousOn (fun p : ℝ × ℝ ↦ ψ p.1 p.2)
        (Icc (t_c + ε) r ×ˢ Icc l (t_c - ε)) := by
      refine (ha.continuous.comp ((continuous_fst.div_const δ).prodMk
        (continuous_snd.div_const δ))).continuousOn.div
        (((continuous_fst.sub continuous_snd).pow 2).continuousOn) ?_
      intro p hp
      exact pow_ne_zero 2 (by dsimp; linarith [hp.1.1, hp.2.2, hε₀])
    have hinner_lintegral : ∀ t ∈ I_R,
        (∫⁻ s in I_L, Φ t s) = ENNReal.ofReal (4 * ∫ s in l..(t_c - ε), ψ t s) := fun t ht ↦ by
      have hpt : ∀ s ∈ I_L, Φ t s = ENNReal.ofReal (4 * ψ t s) := fun s hs_in ↦ by
        dsimp only [Φ, ψ, u₀]
        have hts_pos : 0 < (t - s) ^ 2 := sq_pos_of_pos (by linarith [ht.1, hs_in.2])
        rw [singleJumpProfile_of_gt hε₀.le ht.1, singleJumpProfile_of_lt hs_in.2,
          ha.symm (s / δ) (t / δ), enorm_sq_eq_ofReal_sq,
          show (-s_left - s_left) ^ 2 = 4 * s_left ^ 2 by ring, hsl_sq, mul_one,
          ← ENNReal.ofReal_div_of_pos hts_pos, ← ENNReal.ofReal_mul (ha.nonneg _ _)]
        congr 1; ring
      have hcont_s : ContinuousOn (fun s ↦ 4 * ψ t s) (Icc l (t_c - ε)) :=
        continuousOn_const.mul (hψ_cont_on.comp
          (continuousOn_const.prodMk continuousOn_id) fun s hs_c ↦ ⟨⟨ht.1.le, ht.2.le⟩, hs_c⟩)
      have hint_s : IntervalIntegrable (fun s ↦ 4 * ψ t s) volume l (t_c - ε) :=
        hcont_s.intervalIntegrable_of_Icc hl.le
      have hnn_s : 0 ≤ᵐ[volume.restrict (Ioc l (t_c - ε))] fun s ↦ 4 * ψ t s :=
        Filter.Eventually.of_forall fun s ↦
          mul_nonneg (by norm_num) (div_nonneg (ha.nonneg _ _) (sq_nonneg _))
      rw [setLIntegral_congr_fun measurableSet_Ioo hpt,
        Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
        ← ofReal_integral_eq_lintegral_ofReal hint_s.1 hnn_s,
        ← intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_const_mul]
    have houter_cont : ContinuousOn (fun t ↦ 4 * ∫ s in l..(t_c - ε), ψ t s)
        (Icc (t_c + ε) r) := by
      let ψ_ext : ℝ → ℝ → ℝ := fun t s ↦
        a (t / δ) (s / δ) / ((t_c + ε + |t - (t_c + ε)|) - (t_c - ε - |(t_c - ε) - s|)) ^ 2
      have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := ψ_ext) (by
          refine (ha.continuous.comp ((continuous_fst.div_const δ).prodMk
            (continuous_snd.div_const δ))).div
            ((((continuous_const.add (continuous_fst.sub continuous_const).abs).sub
              (continuous_const.sub (continuous_const.sub continuous_snd).abs))).pow 2) ?_
          intro p
          have hp1 := abs_nonneg (p.1 - (t_c + ε))
          have hp2 := abs_nonneg ((t_c - ε) - p.2)
          exact pow_ne_zero 2 (by linarith)) l (t_c - ε)
      refine ((continuous_const : Continuous fun _ : ℝ ↦ (4 : ℝ)).mul h1).continuousOn.congr
        fun t ht ↦ ?_
      congr 1
      refine intervalIntegral.integral_congr fun s hs_c ↦ ?_
      rw [Set.uIcc_of_le hl.le] at hs_c
      dsimp only [ψ_ext, ψ]
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hs_c.2)]
      ring_nf
    have hint_t : IntervalIntegrable (fun t ↦ 4 * ∫ s in l..(t_c - ε), ψ t s)
        volume (t_c + ε) r :=
      houter_cont.intervalIntegrable_of_Icc hr.le
    have hnn_t : 0 ≤ᵐ[volume.restrict (Ioc (t_c + ε) r)]
        fun t ↦ 4 * ∫ s in l..(t_c - ε), ψ t s :=
      Filter.Eventually.of_forall fun t ↦ mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg hl.le fun s _ ↦
          div_nonneg (ha.nonneg _ _) (sq_nonneg _))
    have hdouble_eq : (∫⁻ t in I_R, ∫⁻ s in I_L, Φ t s) =
        ENNReal.ofReal (4 * ∫ t in (t_c + ε)..r, ∫ s in l..(t_c - ε), ψ t s) := by
      rw [setLIntegral_congr_fun measurableSet_Ioo hinner_lintegral,
        Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
        ← ofReal_integral_eq_lintegral_ofReal hint_t.1 hnn_t,
        ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_const_mul]
    have hchange :
        (∫ t in (t_c + ε)..r, ∫ s in l..(t_c - ε), ψ t s) =
          ∫ u in (ε / δ)..((r - t_c) / δ), ∫ v in (ε / δ)..((t_c - l) / δ),
            a (t_c / δ + u) (t_c / δ - v) / (u + v) ^ 2 := by
      have hsub_in : ∀ u : ℝ,
          (∫ v in (ε / δ)..((t_c - l) / δ),
              a (t_c / δ + u) (t_c / δ - v) / (u + v) ^ 2) =
            δ * ∫ s in l..(t_c - ε), ψ (δ * u + t_c) s := fun u ↦ by
        have hcongr : ∀ v : ℝ,
            a (t_c / δ + u) (t_c / δ - v) / (u + v) ^ 2 =
              δ * (δ * ψ (δ * u + t_c) (t_c - δ * v)) := fun v ↦ by
          dsimp only [ψ]
          have h1 : (δ * u + t_c) / δ = t_c / δ + u := by field_simp [hδ.ne']; ring
          have h2 : (t_c - δ * v) / δ = t_c / δ - v := by field_simp [hδ.ne']
          have h3 : (δ * u + t_c - (t_c - δ * v)) ^ 2 = δ ^ 2 * (u + v) ^ 2 := by ring
          rw [h1, h2, h3, ← mul_assoc, ← sq, ← mul_div_assoc,
            mul_div_mul_left _ _ (pow_ne_zero 2 hδ.ne')]
        simp_rw [hcongr]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        congr 1
        rw [← smul_eq_mul (a := δ),
          intervalIntegral.smul_integral_comp_sub_mul (f := fun s ↦ ψ (δ * u + t_c) s) δ t_c]
        have hb1 : t_c - δ * ((t_c - l) / δ) = l := by field_simp [hδ.ne']; ring
        have hb2 : t_c - δ * (ε / δ) = t_c - ε := by field_simp [hδ.ne']
        rw [hb1, hb2]
      simp_rw [hsub_in]
      rw [intervalIntegral.integral_const_mul, ← smul_eq_mul (a := δ),
        intervalIntegral.smul_integral_comp_mul_add
          (f := fun t ↦ ∫ s in l..(t_c - ε), ψ t s) δ t_c]
      have ha1 : δ * (ε / δ) + t_c = t_c + ε := by field_simp [hδ.ne']; ring
      have ha2 : δ * ((r - t_c) / δ) + t_c = r := by field_simp [hδ.ne']; ring
      rw [ha1, ha2]
    have hint_nn : 0 ≤ ∫ t in (t_c + ε)..r, ∫ s in l..(t_c - ε), ψ t s :=
      intervalIntegral.integral_nonneg hr.le fun t _ ↦
        intervalIntegral.integral_nonneg hl.le fun s _ ↦
          div_nonneg (ha.nonneg _ _) (sq_nonneg _)
    rw [hdouble_eq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_inv_of_pos habs_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr habs_pos.le), hchange]
    congr 1; dsimp only [E₁]; ring
  -- Combine lower and upper bounds
  rw [slobodeckijTransitionEnergyWeighted_def]
  change _ ≤ (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
        (∫⁻ t in Ioo l r, ENNReal.ofReal (W (u₀ t))) +
      (ENNReal.ofReal |Real.log ε|)⁻¹ * (∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, Φ t s) ∧
    (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
        (∫⁻ t in Ioo l r, ENNReal.ofReal (W (u₀ t))) +
      (ENNReal.ofReal |Real.log ε|)⁻¹ * (∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, Φ t s) ≤ _
  rw [hdecomp, mul_add]
  have hE₁_nn : 0 ≤ E₁ := by
    dsimp only [E₁]
    refine mul_nonneg (div_nonneg (by norm_num) habs_pos.le) ?_
    exact intervalIntegral.integral_nonneg ((div_le_div_iff_of_pos_right hδ).mpr (by linarith))
      fun u _ ↦ intervalIntegral.integral_nonneg
        ((div_le_div_iff_of_pos_right hδ).mpr (by linarith))
        fun v _ ↦ div_nonneg (ha.nonneg _ _) (sq_nonneg _)
  constructor
  · rw [← hE₁_eq]
    exact le_trans le_add_self (add_le_add_right (le_add_of_nonneg_right zero_le) _)
  · rw [hE₁_eq]
    have herr_le :
        (ENNReal.ofReal |Real.log ε|)⁻¹ *
            ((∫⁻ t in I_M, ∫⁻ s in I_M, Φ t s) +
              2 * (∫⁻ t in I_M, ∫⁻ s in I_L, Φ t s) +
              2 * (∫⁻ s in I_M, ∫⁻ t in I_R, Φ s t)) ≤
          ENNReal.ofReal (12 * β / |Real.log ε|) := by
      calc (ENNReal.ofReal |Real.log ε|)⁻¹ *
            ((∫⁻ t in I_M, ∫⁻ s in I_M, Φ t s) +
              2 * (∫⁻ t in I_M, ∫⁻ s in I_L, Φ t s) +
              2 * (∫⁻ s in I_M, ∫⁻ t in I_R, Φ s t))
          ≤ (ENNReal.ofReal |Real.log ε|)⁻¹ *
              (ENNReal.ofReal (4 * β) + ENNReal.ofReal (4 * β) + ENNReal.ofReal (4 * β)) :=
            mul_le_mul' le_rfl (add_le_add (add_le_add hE₂ hE₃) hE₄)
        _ = ENNReal.ofReal (12 * β / |Real.log ε|) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_inv_of_pos habs_pos,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr habs_pos.le)]
            congr 1; field_simp [habs_pos.ne']; ring
    calc (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
            (∫⁻ t in Ioo l r, ENNReal.ofReal (W (u₀ t))) +
          (ENNReal.ofReal E₁ +
            (ENNReal.ofReal |Real.log ε|)⁻¹ *
              ((∫⁻ t in I_M, ∫⁻ s in I_M, Φ t s) +
                2 * (∫⁻ t in I_M, ∫⁻ s in I_L, Φ t s) +
                2 * (∫⁻ s in I_M, ∫⁻ t in I_R, Φ s t)))
        ≤ ENNReal.ofReal (2 * M_W / |Real.log ε|) +
            (ENNReal.ofReal E₁ + ENNReal.ofReal (12 * β / |Real.log ε|)) :=
          add_le_add hpot_ub (add_le_add le_rfl herr_le)
      _ = ENNReal.ofReal (E₁ + (2 * M_W + 12 * β) / |Real.log ε|) := by
          rw [← ENNReal.ofReal_add hE₁_nn (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp [habs_pos.ne']; ring

end LocalErrorBounds

/-! ### Cross-strip inverse-square bounds and asymptotic single-jump limits -/

section AsymptoticLimits

private lemma integral_div_add_sq_le_mul_log {g : ℝ → ℝ → ℝ} {β u₀ u₁ v₀ v₁ : ℝ}
    (hg : Continuous (Function.uncurry g))
    (hnn : ∀ u v, 0 ≤ g u v) (hβ : ∀ u v, g u v ≤ β)
    (hu : u₀ ≤ u₁) (hv : v₀ ≤ v₁) (huv : 0 < u₀ + v₀) :
    0 ≤ (∫ u in u₀..u₁, ∫ v in v₀..v₁, g u v / (u + v) ^ 2) ∧
      (∫ u in u₀..u₁, ∫ v in v₀..v₁, g u v / (u + v) ^ 2) ≤
        β * Real.log (((u₀ + v₁) * (u₁ + v₀)) / ((u₀ + v₀) * (u₁ + v₁))) := by
  have hβ_nn : 0 ≤ β := (hnn 0 0).trans (hβ 0 0)
  constructor
  · exact intervalIntegral.integral_nonneg hu fun u _ ↦
      intervalIntegral.integral_nonneg hv fun v _ ↦ div_nonneg (hnn u v) (sq_nonneg _)
  · rw [← integral_add_inv_sq hu huv hv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hu
      ((continuousOn_inner_div_add_sq hg hu huv hv).intervalIntegrable_of_Icc hu)
      (((continuousOn_inner_div_add_sq (α := fun _ _ ↦ 1) continuous_const hu huv
        hv).intervalIntegrable_of_Icc hu).const_mul β)
      fun u hu_in ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hv
      (intervalIntegrable_inner_div_add_sq hg u (by rw [min_eq_left hv]; linarith [hu_in.1]))
      ((intervalIntegrable_inner_div_add_sq (α := fun _ _ ↦ 1) continuous_const u
        (by rw [min_eq_left hv]; linarith [hu_in.1])).const_mul β)
      fun v _ ↦ ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hβ u v) (sq_nonneg _)

private lemma integral_cross_strip_small_large_le {g : ℝ → ℝ → ℝ} {β r R : ℝ}
    (hg : Continuous (Function.uncurry g))
    (hnn : ∀ u v, 0 ≤ g u v) (hβ : ∀ u v, g u v ≤ β)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hR : 1 ≤ R) :
    0 ≤ (∫ u in r..1, ∫ v in 1..R, g u v / (u + v) ^ 2) ∧
      (∫ u in r..1, ∫ v in 1..R, g u v / (u + v) ^ 2) ≤ β * Real.log 2 := by
  have hbd := integral_div_add_sq_le_mul_log hg hnn hβ hr₁ hR (by linarith)
  refine ⟨hbd.1, hbd.2.trans (mul_le_mul_of_nonneg_left ?_ ((hnn 0 0).trans (hβ 0 0)))⟩
  have hR_pos : 0 < R := by linarith
  have hden_pos : 0 < (r + 1) * (1 + R) := by positivity
  refine Real.log_le_log (div_pos (by positivity) hden_pos) ?_
  rw [div_le_iff₀ hden_pos]; nlinarith

private lemma integral_cross_strip_large_small_le {g : ℝ → ℝ → ℝ} {β r R : ℝ}
    (hg : Continuous (Function.uncurry g))
    (hnn : ∀ u v, 0 ≤ g u v) (hβ : ∀ u v, g u v ≤ β)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hR : 1 ≤ R) :
    0 ≤ (∫ u in 1..R, ∫ v in r..1, g u v / (u + v) ^ 2) ∧
      (∫ u in 1..R, ∫ v in r..1, g u v / (u + v) ^ 2) ≤ β * Real.log 2 := by
  have hbd := integral_div_add_sq_le_mul_log hg hnn hβ hR hr₁ (by linarith)
  refine ⟨hbd.1, hbd.2.trans (mul_le_mul_of_nonneg_left ?_ ((hnn 0 0).trans (hβ 0 0)))⟩
  have hR_pos : 0 < R := by linarith
  have hden_pos : 0 < (1 + r) * (R + 1) := by positivity
  refine Real.log_le_log (div_pos (by positivity) hden_pos) ?_
  rw [div_le_iff₀ hden_pos]; nlinarith

private lemma integral_cross_strip_mid_large_le {g : ℝ → ℝ → ℝ} {β M R : ℝ}
    (hg : Continuous (Function.uncurry g))
    (hnn : ∀ u v, 0 ≤ g u v) (hβ : ∀ u v, g u v ≤ β)
    (hM : 1 ≤ M) (hMR : M ≤ R) :
    (0 ≤ (∫ u in 1..M, ∫ v in M..R, g u v / (u + v) ^ 2) ∧
        (∫ u in 1..M, ∫ v in M..R, g u v / (u + v) ^ 2) ≤ β * Real.log 2) ∧
      (0 ≤ (∫ u in M..R, ∫ v in 1..M, g u v / (u + v) ^ 2) ∧
        (∫ u in M..R, ∫ v in 1..M, g u v / (u + v) ^ 2) ≤ β * Real.log 2) := by
  have hβ_nn : 0 ≤ β := (hnn 0 0).trans (hβ 0 0)
  have hM_pos : 0 < M := by linarith
  have hR_pos : 0 < R := by linarith
  have h1 := integral_div_add_sq_le_mul_log hg hnn hβ hM hMR (by linarith)
  have h2 := integral_div_add_sq_le_mul_log hg hnn hβ hMR hM (by linarith)
  refine ⟨⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left ?_ hβ_nn)⟩,
    ⟨h2.1, h2.2.trans (mul_le_mul_of_nonneg_left ?_ hβ_nn)⟩⟩
  · have hden_pos : 0 < (1 + M) * (M + R) := by positivity
    refine Real.log_le_log (div_pos (by positivity) hden_pos) ?_
    rw [div_le_iff₀ hden_pos]; nlinarith
  · have hden_pos : 0 < (M + 1) * (R + M) := by positivity
    refine Real.log_le_log (div_pos (by positivity) hden_pos) ?_
    rw [div_le_iff₀ hden_pos]; nlinarith

private lemma tendsto_log_const_div_delta {δ : ℝ → ℝ} {lam₀ c : ℝ}
    (hδ : IsCriticalOscillationScale δ lam₀) (hc : 0 < c) :
    Tendsto (fun ε ↦ Real.log (c / δ ε) / |Real.log ε|) (𝓝[>] (0 : ℝ)) (𝓝 lam₀) := by
  have hatTop := tendsto_abs_log_atTop (ε := fun ε ↦ ε) tendsto_id
  have hc_lim : Tendsto (fun ε ↦ Real.log c / |Real.log ε|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hatTop
  have hδ_lim := tendsto_log_div_abs_log (ε := fun ε ↦ ε) tendsto_id hδ.tendsto_log_div
  have hsub := hc_lim.sub hδ_lim
  rw [zero_sub, neg_neg] at hsub
  refine hsub.congr' ?_
  filter_upwards [hδ.tendsto_pos self_mem_nhdsWithin] with ε hδε
  rw [Real.log_div hc.ne' hδε.ne', sub_div]

private lemma tendsto_ereal_of_sandwich {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β lam₀ : ℝ} {δ t_c : ℝ → ℝ} {l r s_left L : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hs : s_left = -1 ∨ s_left = 1)
    (hl_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), l < t_c ε - ε)
    (hr_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), t_c ε + ε < r)
    (hL_nn : 0 ≤ L)
    (hE₁_lim : Tendsto
      (fun ε ↦ (8 / |Real.log ε|) *
        ∫ u in (ε / δ ε)..((r - t_c ε) / δ ε), ∫ v in (ε / δ ε)..((t_c ε - l) / δ ε),
          a (t_c ε / δ ε + u) (t_c ε / δ ε - v) / (u + v) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto
      (fun ε ↦ criticalEnergyOn W a (δ ε) ε l r (singleJumpProfile (t_c ε) ε s_left))
      (𝓝[>] (0 : ℝ)) (𝓝 ((L : ℝ) : EReal)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hW.continuous.continuousOn
  let M_W : ℝ := max M 0
  have hM_nn : 0 ≤ M_W := le_max_right _ _
  have hM_le : ∀ x ∈ Icc (-1 : ℝ) 1, W x ≤ M_W := fun x hx ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _))
  have herr_lim : Tendsto (fun ε ↦ (2 * M_W + 12 * β) / |Real.log ε|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_abs_log_atTop tendsto_id)
  have hub_real := hE₁_lim.add herr_lim
  rw [add_zero] at hub_real
  have h_enn : Tendsto
      (fun ε ↦ slobodeckijTransitionEnergyWeighted W (fun s t ↦ a (s / δ ε) (t / δ ε)) ε l r
        (singleJumpProfile (t_c ε) ε s_left))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal L)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (ENNReal.tendsto_ofReal hE₁_lim) (ENNReal.tendsto_ofReal hub_real) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hδ.tendsto_pos self_mem_nhdsWithin,
        hl_ev, hr_ev] with ε hε hδε hl' hr'
      exact (singleJumpProfile_energy_sandwich hW ha hM_nn hM_le hδε hε.1 hε.2 hs hl' hr').1
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hδ.tendsto_pos self_mem_nhdsWithin,
        hl_ev, hr_ev] with ε hε hδε hl' hr'
      exact (singleJumpProfile_energy_sandwich hW ha hM_nn hM_le hδε hε.1 hε.2 hs hl' hr').2
  have hcoe : ((ENNReal.ofReal L : ℝ≥0∞) : EReal) = (L : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hL_nn]
  rw [← hcoe]
  simp_rw [criticalEnergyOn_def]
  exact EReal.tendsto_coe_ennreal.mpr h_enn

/-- **Case 1 (`0 ≤ λ₀ < 1`) single-jump recovery limit**: for the period-aligned center
`case1JumpCenter a (δ ε) t₁`, the localized energy on `(t₁ - ρ, t₁ + ρ)` converges to
`8 ((1 - λ₀) a_min + λ₀ ā) = effectiveSurfaceDensity a (effScaleExponent lam₀)`. -/
theorem tendsto_case1_singleJumpProfile_energy {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β lam₀ : ℝ} {δ : ℝ → ℝ} {t₁ ρ s_left : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀) (hlam₀ : lam₀ < 1)
    (hρ : 0 < ρ) (hs : s_left = -1 ∨ s_left = 1) :
    Tendsto
      (fun ε ↦ criticalEnergyOn W a (δ ε) ε (t₁ - ρ) (t₁ + ρ)
        (singleJumpProfile (case1JumpCenter a (δ ε) t₁) ε s_left))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal)) := by
  let t_c : ℝ → ℝ := fun ε ↦ case1JumpCenter a (δ ε) t₁
  let t_bar : ℝ := kernelDiagMinPoint a
  let g : ℝ → ℝ → ℝ := fun u v ↦ a (t_bar + u) (t_bar - v)
  have hg_cont : Continuous (Function.uncurry g) :=
    ha.continuous.comp ((continuous_const.add continuous_fst).prodMk
      (continuous_const.sub continuous_snd))
  have hl_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), t₁ - ρ < t_c ε - ε := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < ρ / 3),
      hδ.tendsto_pos (Ioo_mem_nhdsGT (by positivity : 0 < ρ / 3))] with ε hε hδε
    have hbd := (abs_le.mp (abs_case1JumpCenter_sub_le a hδε.1 t₁)).1
    dsimp only [t_c]; linarith [hε.2, hδε.2]
  have hr_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), t_c ε + ε < t₁ + ρ := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < ρ / 3),
      hδ.tendsto_pos (Ioo_mem_nhdsGT (by positivity : 0 < ρ / 3))] with ε hε hδε
    have hbd := (abs_le.mp (abs_case1JumpCenter_sub_le a hδε.1 t₁)).2
    dsimp only [t_c]; linarith [hε.2, hδε.2]
  let R₁ : ℝ → ℝ := fun ε ↦ (t₁ + ρ - t_c ε) / δ ε
  let R₂ : ℝ → ℝ := fun ε ↦ (t_c ε - (t₁ - ρ)) / δ ε
  have hR_bounds : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 ≤ R₁ ε ∧ R₁ ε ≤ (2 * ρ) / δ ε ∧ (ρ / 2) / δ ε ≤ R₁ ε ∧
      1 ≤ R₂ ε ∧ R₂ ε ≤ (2 * ρ) / δ ε ∧ (ρ / 2) / δ ε ≤ R₂ ε := by
    filter_upwards [hδ.tendsto_pos (Ioo_mem_nhdsGT (half_pos hρ))] with ε hδε
    have hbd := abs_le.mp (abs_case1JumpCenter_sub_le a hδε.1 t₁)
    have h1_ge : ρ / 2 ≤ t₁ + ρ - t_c ε := by dsimp only [t_c]; linarith [hδε.2]
    have h1_le : t₁ + ρ - t_c ε ≤ 2 * ρ := by dsimp only [t_c]; linarith [hδε.2]
    have h2_ge : ρ / 2 ≤ t_c ε - (t₁ - ρ) := by dsimp only [t_c]; linarith [hδε.2]
    have h2_le : t_c ε - (t₁ - ρ) ≤ 2 * ρ := by dsimp only [t_c]; linarith [hδε.2]
    have h_one : 1 ≤ (ρ / 2) / δ ε := (one_le_div hδε.1).mpr hδε.2.le
    exact ⟨h_one.trans ((div_le_div_iff_of_pos_right hδε.1).mpr h1_ge),
      (div_le_div_iff_of_pos_right hδε.1).mpr h1_le,
      (div_le_div_iff_of_pos_right hδε.1).mpr h1_ge,
      h_one.trans ((div_le_div_iff_of_pos_right hδε.1).mpr h2_ge),
      (div_le_div_iff_of_pos_right hδε.1).mpr h2_le,
      (div_le_div_iff_of_pos_right hδε.1).mpr h2_ge⟩
  have hR₁_log : Tendsto (fun ε ↦ Real.log (R₁ ε) / |Real.log ε|) (𝓝[>] (0 : ℝ)) (𝓝 lam₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_log_const_div_delta hδ (half_pos hρ))
      (tendsto_log_const_div_delta hδ (by positivity : 0 < 2 * ρ)) ?_ ?_
    · filter_upwards [hR_bounds, hδ.tendsto_pos self_mem_nhdsWithin] with ε hRb hδε
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (div_pos (half_pos hρ) hδε) hRb.2.2.1) (abs_nonneg _)
    · filter_upwards [hR_bounds] with ε hRb
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith [hRb.1]) hRb.2.1)
        (abs_nonneg _)
  have hR₂_log : Tendsto (fun ε ↦ Real.log (R₂ ε) / |Real.log ε|) (𝓝[>] (0 : ℝ)) (𝓝 lam₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_log_const_div_delta hδ (half_pos hρ))
      (tendsto_log_const_div_delta hδ (by positivity : 0 < 2 * ρ)) ?_ ?_
    · filter_upwards [hR_bounds, hδ.tendsto_pos self_mem_nhdsWithin] with ε hRb hδε
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (div_pos (half_pos hρ) hδε) hRb.2.2.2.2.2) (abs_nonneg _)
    · filter_upwards [hR_bounds] with ε hRb
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith [hRb.2.2.2.1]) hRb.2.2.2.2.1) (abs_nonneg _)
  have hE11 : Tendsto
      (fun ε ↦ (1 / |Real.log ε|) *
        ∫ u in (ε / δ ε)..1, ∫ v in (ε / δ ε)..1, g u v / (u + v) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - lam₀) * kernelDiagMin a)) := by
    have h := tendsto_integral_inv_sq_continuous hg_cont hδ hlam₀
    have hg00 : g 0 0 = kernelDiagMin a := by
      dsimp only [g, t_bar]; rw [add_zero, sub_zero, ha.apply_kernelDiagMinPoint]
    rwa [hg00] at h
  have hE12 : Tendsto
      (fun ε ↦ (1 / |Real.log ε|) *
        ∫ u in (1 : ℝ)..(R₁ ε), ∫ v in (1 : ℝ)..(R₂ ε), g u v / (u + v) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (lam₀ * kernelMean a)) :=
    tendsto_integral_periodicKernel_inv_sq_real_sub_snd (s₀ := fun _ ↦ t_bar)
      (t₀ := fun _ ↦ t_bar) ha tendsto_id
      (hR_bounds.mono fun _ h ↦ h.1) (hR_bounds.mono fun _ h ↦ h.2.2.2.1)
      hR₁_log hR₂_log
  have hr_pos : Tendsto (fun ε ↦ ε / δ ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_div_pos_nhdsGT_zero_of_log_ratio tendsto_id
      (hδ.tendsto_pos self_mem_nhdsWithin) hδ.tendsto_log_div hlam₀
  have hatTop := tendsto_abs_log_atTop (ε := fun ε ↦ ε) tendsto_id
  have hE13 : Tendsto
      (fun ε ↦ (1 / |Real.log ε|) *
        ∫ u in (ε / δ ε)..1, ∫ v in (1 : ℝ)..(R₂ ε), g u v / (u + v) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds (x := β * Real.log 2).div_atTop hatTop) ?_ ?_
    · filter_upwards [hr_pos (Ioo_mem_nhdsGT zero_lt_one), hR_bounds] with ε hr' hRb
      exact mul_nonneg (by positivity)
        (integral_cross_strip_small_large_le hg_cont (fun _ _ ↦ ha.nonneg _ _)
          (fun _ _ ↦ ha.le_beta _ _) hr'.1 hr'.2.le hRb.2.2.2.1).1
    · filter_upwards [hr_pos (Ioo_mem_nhdsGT zero_lt_one), hR_bounds] with ε hr' hRb
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (integral_cross_strip_small_large_le hg_cont (fun _ _ ↦ ha.nonneg _ _)
          (fun _ _ ↦ ha.le_beta _ _) hr'.1 hr'.2.le hRb.2.2.2.1).2 (abs_nonneg _)
  have hE14 : Tendsto
      (fun ε ↦ (1 / |Real.log ε|) *
        ∫ u in (1 : ℝ)..(R₁ ε), ∫ v in (ε / δ ε)..1, g u v / (u + v) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds (x := β * Real.log 2).div_atTop hatTop) ?_ ?_
    · filter_upwards [hr_pos (Ioo_mem_nhdsGT zero_lt_one), hR_bounds] with ε hr' hRb
      exact mul_nonneg (by positivity)
        (integral_cross_strip_large_small_le hg_cont (fun _ _ ↦ ha.nonneg _ _)
          (fun _ _ ↦ ha.le_beta _ _) hr'.1 hr'.2.le hRb.1).1
    · filter_upwards [hr_pos (Ioo_mem_nhdsGT zero_lt_one), hR_bounds] with ε hr' hRb
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (integral_cross_strip_large_small_le hg_cont (fun _ _ ↦ ha.nonneg _ _)
          (fun _ _ ↦ ha.le_beta _ _) hr'.1 hr'.2.le hRb.1).2 (abs_nonneg _)
  have hL_eq : effectiveSurfaceDensity a (effScaleExponent lam₀) =
      8 * ((1 - lam₀) * kernelDiagMin a + lam₀ * kernelMean a) := by
    rw [effectiveSurfaceDensity_def, effScaleExponent_def, min_eq_left hlam₀.le]
  refine tendsto_ereal_of_sandwich hW ha hδ hs hl_ev hr_ev
    (ha.effectiveSurfaceDensity_pos (effScaleExponent_mem_Icc hδ.nonneg)).le ?_
  have hsum := (((hE11.add hE13).add hE14).add hE12).const_mul 8
  rw [add_zero, add_zero, ← hL_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [hr_pos (Ioo_mem_nhdsGT zero_lt_one), hR_bounds,
    hδ.tendsto_pos self_mem_nhdsWithin] with ε hr' hRb hδε
  have hper_eq : ∀ u v : ℝ, a (t_c ε / δ ε + u) (t_c ε / δ ε - v) = g u v := fun u v ↦ by
    dsimp only [t_c, g, t_bar]
    rw [case1JumpCenter_apply]
    let m : ℤ := ⌊t₁ / δ ε⌋
    have h1 : (δ ε * kernelDiagMinPoint a + δ ε * (m : ℝ)) / δ ε + u =
        (kernelDiagMinPoint a + u) + (m : ℝ) * 1 := by field_simp [hδε.ne']; ring
    have h2 : (δ ε * kernelDiagMinPoint a + δ ε * (m : ℝ)) / δ ε - v =
        (kernelDiagMinPoint a - v) + (m : ℝ) * 1 := by field_simp [hδε.ne']; ring
    have hp1 := (ha.periodic_fst (kernelDiagMinPoint a - v + (m : ℝ) * 1)).int_mul m
      (kernelDiagMinPoint a + u)
    have hp2 := (ha.periodic_snd (kernelDiagMinPoint a + u)).int_mul m
      (kernelDiagMinPoint a - v)
    rw [h1, h2]
    exact hp1.trans hp2
  dsimp only [t_c] at hper_eq
  simp_rw [hper_eq]
  change 8 * _ = (8 / |Real.log ε|) *
    ∫ u in (ε / δ ε)..(R₁ ε), ∫ v in (ε / δ ε)..(R₂ ε), g u v / (u + v) ^ 2
  rw [integral_div_add_sq_split_box hg_cont hr'.2.le hRb.1 hr'.2.le hRb.2.2.2.1
    (by linarith [hr'.1])]
  ring

/-- **Case 2 (`1 ≤ λ₀`) single-jump recovery limit**: for the unshifted center `t₁`, the
localized energy on `(t₁ - ρ, t₁ + ρ)` converges to
`8 ā = effectiveSurfaceDensity a (effScaleExponent lam₀)`. -/
theorem tendsto_case2_singleJumpProfile_energy {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β lam₀ : ℝ} {δ : ℝ → ℝ} {t₁ ρ s_left : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀) (hlam₀ : 1 ≤ lam₀)
    (hρ : 0 < ρ) (hs : s_left = -1 ∨ s_left = 1) :
    Tendsto
      (fun ε ↦ criticalEnergyOn W a (δ ε) ε (t₁ - ρ) (t₁ + ρ)
        (singleJumpProfile t₁ ε s_left))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal)) := by
  have hl_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), t₁ - ρ < t₁ - ε := by
    filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε; linarith [hε.2]
  have hr_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), t₁ + ε < t₁ + ρ := by
    filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε; linarith [hε.2]
  let r : ℝ → ℝ := fun ε ↦ ε / δ ε
  let M : ℝ → ℝ := fun ε ↦ max 1 (r ε)
  let R : ℝ → ℝ := fun ε ↦ ρ / δ ε
  have hatTop := tendsto_abs_log_atTop (ε := fun ε ↦ ε) tendsto_id
  have hr_log : Tendsto (fun ε ↦ Real.log (r ε) / |Real.log ε|)
      (𝓝[>] (0 : ℝ)) (𝓝 (lam₀ - 1)) := by
    have hrat : Tendsto (fun ε ↦ Real.log (r ε) / Real.log ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 - lam₀)) := by
      refine (tendsto_const_nhds.sub hδ.tendsto_log_div).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hδ.tendsto_pos self_mem_nhdsWithin] with
        ε hε hδε
      dsimp only [r]
      rw [Real.log_div hε.1.ne' hδε.ne', sub_div,
        div_self (Real.log_ne_zero_of_pos_of_ne_one hε.1 hε.2.ne)]
    simpa only [neg_sub] using tendsto_log_div_abs_log (ε := fun ε ↦ ε) tendsto_id hrat
  have hM_ge : ∀ ε, 1 ≤ M ε := fun ε ↦ le_max_left 1 (r ε)
  have hMR_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), M ε ≤ R ε := by
    filter_upwards [Ioo_mem_nhdsGT hρ, hδ.tendsto_pos (Ioo_mem_nhdsGT hρ)] with ε hε hδε
    exact max_le ((one_le_div hδε.1).mpr hδε.2.le)
      ((div_le_div_iff_of_pos_right hδε.1).mpr hε.2.le)
  have hR_ge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ R ε :=
    hMR_ev.mono fun ε h ↦ (hM_ge ε).trans h
  have hM_log : Tendsto (fun ε ↦ Real.log (M ε) / |Real.log ε|)
      (𝓝[>] (0 : ℝ)) (𝓝 (lam₀ - 1)) := by
    have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max hr_log
    rw [max_eq_right (sub_nonneg.mpr hlam₀)] at hmax
    refine hmax.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hδ.tendsto_pos self_mem_nhdsWithin] with
      ε hε hδε
    have habs : 0 < |Real.log ε| :=
      abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε.1 hε.2.ne)
    have hr_pos' : 0 < r ε := div_pos hε.1 hδε
    dsimp only [M]
    rcases le_total 1 (r ε) with hle | hle
    · rw [max_eq_right hle, max_eq_right (div_nonneg (Real.log_nonneg hle) habs.le)]
    · rw [max_eq_left hle, Real.log_one, zero_div,
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hr_pos'.le hle) habs.le)]
  have hmin_log : Tendsto (fun ε ↦ Real.log (min 1 (r ε)) / |Real.log ε|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmin := (tendsto_const_nhds (x := (0 : ℝ))).min hr_log
    rw [min_eq_left (sub_nonneg.mpr hlam₀)] at hmin
    refine hmin.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hδ.tendsto_pos self_mem_nhdsWithin] with
      ε hε hδε
    have habs : 0 < |Real.log ε| :=
      abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε.1 hε.2.ne)
    have hr_pos' : 0 < r ε := div_pos hε.1 hδε
    rcases le_total 1 (r ε) with hle | hle
    · rw [min_eq_left hle, Real.log_one, zero_div,
        min_eq_left (div_nonneg (Real.log_nonneg hle) habs.le)]
    · rw [min_eq_right hle,
        min_eq_right (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hr_pos'.le hle) habs.le)]
  have hR_log : Tendsto (fun ε ↦ Real.log (R ε) / |Real.log ε|)
      (𝓝[>] (0 : ℝ)) (𝓝 lam₀) :=
    tendsto_log_const_div_delta hδ hρ
  let g_ε : ℝ → ℝ → ℝ → ℝ := fun ε u v ↦ a (t₁ / δ ε + u) (t₁ / δ ε - v)
  have hg_cont : ∀ ε, Continuous (Function.uncurry (g_ε ε)) := fun ε ↦
    ha.continuous.comp ((continuous_const.add continuous_fst).prodMk
      (continuous_const.sub continuous_snd))
  -- Limit of full [1, R]² integral
  have h_full : Tendsto
      (fun ε ↦ (1 / |Real.log ε|) *
        ∫ u in (1 : ℝ)..(R ε), ∫ v in (1 : ℝ)..(R ε), g_ε ε u v / (u + v) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (lam₀ * kernelMean a)) :=
    tendsto_integral_periodicKernel_inv_sq_real_sub_snd
      (s₀ := fun ε ↦ t₁ / δ ε) (t₀ := fun ε ↦ t₁ / δ ε) ha tendsto_id
      hR_ge hR_ge hR_log hR_log
  -- Limit of inner [1, M]² integral
  have h_inner : Tendsto
      (fun ε ↦ (1 / |Real.log ε|) *
        ∫ u in (1 : ℝ)..(M ε), ∫ v in (1 : ℝ)..(M ε), g_ε ε u v / (u + v) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((lam₀ - 1) * kernelMean a)) :=
    tendsto_integral_periodicKernel_inv_sq_real_sub_snd
      (s₀ := fun ε ↦ t₁ / δ ε) (t₀ := fun ε ↦ t₁ / δ ε) ha tendsto_id
      (Filter.Eventually.of_forall hM_ge) (Filter.Eventually.of_forall hM_ge) hM_log hM_log
  -- Cross-strips [1, M] × [M, R] and [M, R] × [1, M] tend to 0
  have h_strip1 : Tendsto
      (fun ε ↦ (1 / |Real.log ε|) *
        ∫ u in (1 : ℝ)..(M ε), ∫ v in (M ε)..(R ε), g_ε ε u v / (u + v) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds (x := β * Real.log 2).div_atTop hatTop) ?_ ?_
    · filter_upwards [hMR_ev] with ε hMR
      exact mul_nonneg (by positivity)
        (integral_cross_strip_mid_large_le (hg_cont ε) (fun _ _ ↦ ha.nonneg _ _)
          (fun _ _ ↦ ha.le_beta _ _) (hM_ge ε) hMR).1.1
    · filter_upwards [hMR_ev] with ε hMR
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (integral_cross_strip_mid_large_le (hg_cont ε) (fun _ _ ↦ ha.nonneg _ _)
          (fun _ _ ↦ ha.le_beta _ _) (hM_ge ε) hMR).1.2 (abs_nonneg _)
  have h_strip2 : Tendsto
      (fun ε ↦ (1 / |Real.log ε|) *
        ∫ u in (M ε)..(R ε), ∫ v in (1 : ℝ)..(M ε), g_ε ε u v / (u + v) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds (x := β * Real.log 2).div_atTop hatTop) ?_ ?_
    · filter_upwards [hMR_ev] with ε hMR
      exact mul_nonneg (by positivity)
        (integral_cross_strip_mid_large_le (hg_cont ε) (fun _ _ ↦ ha.nonneg _ _)
          (fun _ _ ↦ ha.le_beta _ _) (hM_ge ε) hMR).2.1
    · filter_upwards [hMR_ev] with ε hMR
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (integral_cross_strip_mid_large_le (hg_cont ε) (fun _ _ ↦ ha.nonneg _ _)
          (fun _ _ ↦ ha.le_beta _ _) (hM_ge ε) hMR).2.2 (abs_nonneg _)
  -- Limit of [M, R]² integral is kernelMean a
  have h_MR : Tendsto
      (fun ε ↦ (1 / |Real.log ε|) *
        ∫ u in (M ε)..(R ε), ∫ v in (M ε)..(R ε), g_ε ε u v / (u + v) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (kernelMean a)) := by
    have hcomb := ((h_full.sub h_inner).sub h_strip1).sub h_strip2
    rw [sub_zero, sub_zero, show lam₀ * kernelMean a - (lam₀ - 1) * kernelMean a = kernelMean a
      by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hMR_ev] with ε hMR
    rw [integral_div_add_sq_split_box (hg_cont ε) (hM_ge ε) hMR (hM_ge ε) hMR
      (by have := hM_ge ε; linarith)]
    ring
  -- Difference between [r, R]² and [M, R]² tends to 0 (handles r < 1 when lam₀ = 1!)
  have h_diff : Tendsto
      (fun ε ↦ (1 / |Real.log ε|) *
        ((∫ u in (r ε)..(R ε), ∫ v in (r ε)..(R ε), g_ε ε u v / (u + v) ^ 2) -
          (∫ u in (M ε)..(R ε), ∫ v in (M ε)..(R ε), g_ε ε u v / (u + v) ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hub_lim : Tendsto
        (fun ε ↦ β * (2 * Real.log 2 / |Real.log ε| - Real.log (min 1 (r ε)) / |Real.log ε|))
        (𝓝[>] (0 : ℝ)) (𝓝 (β * (0 - 0))) :=
      ((tendsto_const_nhds.div_atTop hatTop).sub hmin_log).const_mul β
    rw [sub_zero, mul_zero] at hub_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hδ.tendsto_pos self_mem_nhdsWithin,
        hR_ge] with ε hε hδε hR1
      refine mul_nonneg (by positivity) ?_
      rcases le_total 1 (r ε) with hle | hle
      · dsimp only [M]; rw [max_eq_right hle, sub_self]
      · dsimp only [M]; rw [max_eq_left hle]
        rw [integral_div_add_sq_split_box (hg_cont ε) hle hR1 hle hR1
          (by have := div_pos hε.1 hδε; linarith)]
        have h1 : 0 ≤ ∫ u in (r ε)..1, ∫ v in (r ε)..1, g_ε ε u v / (u + v) ^ 2 :=
          intervalIntegral.integral_nonneg hle fun _ _ ↦
            intervalIntegral.integral_nonneg hle fun _ _ ↦ div_nonneg (ha.nonneg _ _) (sq_nonneg _)
        have h2 := (integral_cross_strip_small_large_le (hg_cont ε) (fun _ _ ↦ ha.nonneg _ _)
          (fun _ _ ↦ ha.le_beta _ _) (div_pos hε.1 hδε) hle hR1).1
        have h3 := (integral_cross_strip_large_small_le (hg_cont ε) (fun _ _ ↦ ha.nonneg _ _)
          (fun _ _ ↦ ha.le_beta _ _) (div_pos hε.1 hδε) hle hR1).1
        linarith
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hδ.tendsto_pos self_mem_nhdsWithin,
        hR_ge] with ε hε hδε hR1
      have habs : 0 < |Real.log ε| :=
        abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε.1 hε.2.ne)
      have hr_pos' : 0 < r ε := div_pos hε.1 hδε
      rcases le_total 1 (r ε) with hle | hle
      · dsimp only [M]
        rw [max_eq_right hle, min_eq_left hle, sub_self, mul_zero, Real.log_one, zero_div,
          sub_zero]
        exact mul_nonneg ha.beta_pos.le
          (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))) habs.le)
      · dsimp only [M]
        rw [max_eq_left hle, min_eq_right hle]
        rw [integral_div_add_sq_split_box (hg_cont ε) hle hR1 hle hR1 (by linarith)]
        have h_rr : (∫ u in (r ε)..1, ∫ v in (r ε)..1, g_ε ε u v / (u + v) ^ 2) ≤
            β * (-Real.log (r ε)) := by
          have hbd := integral_div_add_sq_le_mul_log (hg_cont ε) (fun _ _ ↦ ha.nonneg _ _)
            (fun _ _ ↦ ha.le_beta _ _) hle hle (by linarith)
          refine hbd.2.trans (mul_le_mul_of_nonneg_left ?_ ha.beta_pos.le)
          rw [← Real.log_inv]
          have hden_pos : 0 < (r ε + r ε) * (1 + 1) := by positivity
          refine Real.log_le_log (div_pos (by positivity) hden_pos) ?_
          rw [div_le_iff₀ hden_pos, inv_mul_eq_div, le_div_iff₀ hr_pos']
          have h4 : (r ε + 1) * (1 + r ε) ≤ 4 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_right h4 hr_pos'.le
          linarith
        have h2 := (integral_cross_strip_small_large_le (hg_cont ε) (fun _ _ ↦ ha.nonneg _ _)
          (fun _ _ ↦ ha.le_beta _ _) hr_pos' hle hR1).2
        have h3 := (integral_cross_strip_large_small_le (hg_cont ε) (fun _ _ ↦ ha.nonneg _ _)
          (fun _ _ ↦ ha.le_beta _ _) hr_pos' hle hR1).2
        have hsum_le :
            ((∫ u in (r ε)..1, ∫ v in (r ε)..1, g_ε ε u v / (u + v) ^ 2) +
              (∫ u in (r ε)..1, ∫ v in 1..(R ε), g_ε ε u v / (u + v) ^ 2) +
              (∫ u in 1..(R ε), ∫ v in (r ε)..1, g_ε ε u v / (u + v) ^ 2) +
              (∫ u in 1..(R ε), ∫ v in 1..(R ε), g_ε ε u v / (u + v) ^ 2)) -
              (∫ u in 1..(R ε), ∫ v in 1..(R ε), g_ε ε u v / (u + v) ^ 2) ≤
              β * (2 * Real.log 2 - Real.log (r ε)) := by linarith
        refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
        field_simp [habs.ne']
  have hL_eq : effectiveSurfaceDensity a (effScaleExponent lam₀) = 8 * kernelMean a := by
    rw [effectiveSurfaceDensity_def, effScaleExponent_def, min_eq_right hlam₀]
    ring
  refine tendsto_ereal_of_sandwich (t_c := fun _ ↦ t₁) hW ha hδ hs hl_ev hr_ev
    (ha.effectiveSurfaceDensity_pos (effScaleExponent_mem_Icc hδ.nonneg)).le ?_
  have hsum := (h_MR.add h_diff).const_mul 8
  rw [add_zero, ← hL_eq] at hsum
  refine hsum.congr' <| Filter.Eventually.of_forall fun ε ↦ ?_
  have h1 : t₁ + ρ - t₁ = ρ := by ring
  have h2 : t₁ - (t₁ - ρ) = ρ := by ring
  dsimp only [r, R, g_ε]
  rw [h1, h2]
  ring

/-- **Unified single-jump recovery limit (`2026BK.tex`, Section 4.2, Cases 1–2)**: across all
regimes `0 ≤ λ₀ < ∞`, the localized transition energy of `singleJumpProfile` centered at
`recoveryJumpCenter a lam₀ (δ ε) t₁` on `(t₁ - ρ, t₁ + ρ)` converges as `ε → 0⁺` to
`effectiveSurfaceDensity a (effScaleExponent lam₀)`. -/
theorem tendsto_singleJumpProfile_energy {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β lam₀ : ℝ} {δ : ℝ → ℝ} {t₁ ρ s_left : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hρ : 0 < ρ) (hs : s_left = -1 ∨ s_left = 1) :
    Tendsto
      (fun ε ↦ criticalEnergyOn W a (δ ε) ε (t₁ - ρ) (t₁ + ρ)
        (singleJumpProfile (recoveryJumpCenter a lam₀ (δ ε) t₁) ε s_left))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal)) := by
  rcases lt_or_ge lam₀ 1 with hlt | hge
  · simp_rw [recoveryJumpCenter_of_lt hlt]
    exact tendsto_case1_singleJumpProfile_energy hW ha hδ hlt hρ hs
  · simp_rw [recoveryJumpCenter_of_ge hge]
    exact tendsto_case2_singleJumpProfile_energy hW ha hδ hge hρ hs

/-- Sequential form of `tendsto_singleJumpProfile_energy` along any sequence `ε_n → 0⁺`. -/
theorem tendsto_singleJumpProfile_energy_seq {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {α β lam₀ : ℝ} {δ : ℝ → ℝ} {ε : ℕ → ℝ} {t₁ ρ s_left : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hρ : 0 < ρ) (hs : s_left = -1 ∨ s_left = 1) :
    Tendsto
      (fun n ↦ criticalEnergyOn W a (δ (ε n)) (ε n) (t₁ - ρ) (t₁ + ρ)
        (singleJumpProfile (recoveryJumpCenter a lam₀ (δ (ε n)) t₁) (ε n) s_left))
      atTop
      (𝓝 ((effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal)) :=
  (tendsto_singleJumpProfile_energy hW ha hδ hρ hs).comp hε

end AsymptoticLimits

end Papers.arxiv_2606_08134

end
