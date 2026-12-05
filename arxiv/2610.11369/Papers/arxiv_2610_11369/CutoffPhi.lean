module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer and Martin Fuchs,
   "Giaquinta's example revisited: the Liouville property for a class of nonuniformly elliptic
   equations in low dimensions", arXiv:2610.11369v1, https://arxiv.org/abs/2610.11369v1.
   Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Auxiliary Cutoff Functions and Asymptotic Growth Equivalence

This module provides the `C¹` modifier `Φ` and smooth radial/annular cutoffs on
`EuclideanSpace ℝ (Fin n)`, together with the `ENNReal` `limsup` growth characterization along
`Filter.cocompact`.

## Main declarations

* `Papers.«arxiv-2610.11369».IsCutoffPowPhi`: predicate for the `C¹` profile `Φ : ℝ → ℝ` equal to
  `t^(2m)` on `[-1, 1]`, constant `2` for `|t| ≥ 2`, and satisfying `t * Φ'(t) ≥ 0`.
* `Papers.«arxiv-2610.11369».cutoffPowPhi`, `Papers.«arxiv-2610.11369».isCutoffPowPhi_cutoffPowPhi`,
  `Papers.«arxiv-2610.11369».exists_isCutoffPowPhi`: explicit `C¹` construction satisfying
  `IsCutoffPowPhi m`.
* `Papers.«arxiv-2610.11369».exists_ball_cutoff`, `Papers.«arxiv-2610.11369».exists_annulus_cutoff`:
  smooth compactly supported radial ball and annulus cutoffs with `‖∇η‖ ≤ c / R`.
* `Papers.«arxiv-2610.11369».hasGrowthBound_cocompact_iff`: equivalence between finite `limsup` of
  `|u x| / ‖x‖^β` at infinity and an explicit power bound outside a compact ball.

## Source correspondence

* `arXiv:2610.11369` (`Giaquinta.tex:112-119`): Section 2 equation `(2.1)` (`IsCutoffPowPhi`,
  `cutoffPowPhi`, `exists_isCutoffPowPhi`).
* `arXiv:2610.11369` (`Giaquinta.tex:162-163, 210-211, 229-232`): radial ball and annular cutoff
  functions (`exists_ball_cutoff`, `exists_annulus_cutoff`) and asymptotic growth condition `(1.7)`
  (`hasGrowthBound_cocompact_iff`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_11369

open Filter _root_.MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

section PhiConstruction

/-- Predicate characterizing the `C¹` modifier function `Φ : ℝ → ℝ`: `Φ ∈ C¹(ℝ)`,
`Φ(t) = t^(2m)` on `[-1, 1]`, `Φ(t) = 2` for `|t| ≥ 2`, and `t * Φ'(t) ≥ 0` for all `t ∈ ℝ`. -/
def IsCutoffPowPhi (m : ℕ) (Φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 Φ ∧
  (∀ t ∈ Set.Icc (-1 : ℝ) 1, Φ t = t ^ (2 * m)) ∧
  (∀ t : ℝ, 2 ≤ |t| → Φ t = 2) ∧
  (∀ t : ℝ, 0 ≤ t * deriv Φ t)

theorem isCutoffPowPhi_iff (m : ℕ) (Φ : ℝ → ℝ) :
    IsCutoffPowPhi m Φ ↔
      ContDiff ℝ 1 Φ ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 1, Φ t = t ^ (2 * m)) ∧
        (∀ t : ℝ, 2 ≤ |t| → Φ t = 2) ∧ (∀ t : ℝ, 0 ≤ t * deriv Φ t) := Iff.rfl

private lemma IsCutoffPowPhi.monotoneOn_nonneg {m : ℕ} {Φ : ℝ → ℝ} (h : IsCutoffPowPhi m Φ) :
    MonotoneOn Φ (Set.Ici 0) := by
  have hdiff : ∀ s, DifferentiableAt ℝ Φ s := fun s ↦ (h.1.differentiable one_ne_zero) s
  refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) h.1.continuous.continuousOn
    (fun s _ ↦ (hdiff s).differentiableWithinAt) fun s hs ↦ ?_
  rw [interior_Ici] at hs
  exact nonneg_of_mul_nonneg_right (h.2.2.2 s) hs

private lemma IsCutoffPowPhi.antitoneOn_nonpos {m : ℕ} {Φ : ℝ → ℝ} (h : IsCutoffPowPhi m Φ) :
    AntitoneOn Φ (Set.Iic 0) := by
  have hdiff : ∀ s, DifferentiableAt ℝ Φ s := fun s ↦ (h.1.differentiable one_ne_zero) s
  refine antitoneOn_of_deriv_nonpos (convex_Iic (0 : ℝ)) h.1.continuous.continuousOn
    (fun s _ ↦ (hdiff s).differentiableWithinAt) fun s hs ↦ ?_
  rw [interior_Iic] at hs
  have hprod := h.2.2.2 s
  nlinarith [mem_Iio.mp hs]

/-- Nonnegativity `0 ≤ Φ t` for any profile satisfying `IsCutoffPowPhi`. -/
theorem IsCutoffPowPhi.nonneg {m : ℕ} {Φ : ℝ → ℝ} (h : IsCutoffPowPhi m Φ) (t : ℝ) :
    0 ≤ Φ t := by
  have h0 : 0 ≤ Φ 0 := by
    rw [h.2.1 0 ⟨by norm_num, by norm_num⟩]
    positivity
  rcases le_total 0 t with ht | ht
  · exact h0.trans (h.monotoneOn_nonneg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht)
  · exact h0.trans (h.antitoneOn_nonpos (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht)

/-- Global upper bound `Φ t ≤ 2` for any profile satisfying `IsCutoffPowPhi`. -/
theorem IsCutoffPowPhi.le_two {m : ℕ} {Φ : ℝ → ℝ} (h : IsCutoffPowPhi m Φ) (t : ℝ) :
    Φ t ≤ 2 := by
  rcases le_total 0 t with ht | ht
  · by_cases ht2 : t ≤ 2
    · calc Φ t ≤ Φ 2 := h.monotoneOn_nonneg ht (by norm_num) ht2
        _ = 2 := h.2.2.1 2 (by norm_num)
    · rw [h.2.2.1 t (by rw [abs_of_nonneg ht]; linarith)]
  · by_cases ht2 : -2 ≤ t
    · calc Φ t ≤ Φ (-2) := h.antitoneOn_nonpos (by norm_num) ht ht2
        _ = 2 := h.2.2.1 (-2) (by norm_num)
    · rw [h.2.2.1 t (by rw [abs_of_nonpos ht]; linarith)]

/-- Strict positivity `0 < Φ t` away from `t = 0` for any profile satisfying `IsCutoffPowPhi`. -/
theorem IsCutoffPowPhi.pos_of_ne_zero {m : ℕ} {Φ : ℝ → ℝ} (h : IsCutoffPowPhi m Φ)
    {t : ℝ} (ht : t ≠ 0) : 0 < Φ t := by
  by_cases hle : |t| ≤ 1
  · rw [h.2.1 t (abs_le.mp hle), show t ^ (2 * m) = (t ^ 2) ^ m from by ring]
    exact pow_pos (sq_pos_of_ne_zero ht) m
  · push Not at hle
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have ht1 : t ≤ -1 := by rw [abs_of_neg hneg] at hle; linarith
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = Φ (-1) := by rw [h.2.1 (-1) ⟨le_rfl, by norm_num⟩]; norm_num
        _ ≤ Φ t := h.antitoneOn_nonpos hneg.le (by norm_num) ht1
    · have ht1 : 1 ≤ t := by rw [abs_of_pos hpos] at hle; linarith
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = Φ 1 := by rw [h.2.1 1 ⟨by norm_num, le_rfl⟩]; norm_num
        _ ≤ Φ t := h.monotoneOn_nonneg (by norm_num) hpos.le ht1

private def phiDerivZeroHalf (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 2 then 6 * (t - 1) * (2 - t) else 0

private def phiDerivPosHalf (m : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 1 then 2 * (m : ℝ) * t ^ (2 * m - 1)
  else if t ≤ 2 then 2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (t - 1)) +
    (9 / 2) * (t - 1) * (2 - t)
  else 0

private def phiDeriv (m : ℕ) (t : ℝ) : ℝ :=
  if m = 0 then
    if 0 ≤ t then phiDerivZeroHalf t else -phiDerivZeroHalf (-t)
  else
    if 0 ≤ t then phiDerivPosHalf m t else -phiDerivPosHalf m (-t)

private lemma continuous_phiDerivZeroHalf : Continuous phiDerivZeroHalf := by
  refine continuous_if_le (continuous_id : Continuous (fun x : ℝ ↦ x)) continuous_const
      continuousOn_const ?_ ?_
  · exact (continuous_if_le (continuous_id : Continuous (fun x : ℝ ↦ x)) continuous_const
      ((continuous_const.mul (continuous_id.sub continuous_const)).mul
        (continuous_const.sub continuous_id)).continuousOn
      continuousOn_const fun x hx ↦ by dsimp at hx; simp [hx]).continuousOn
  · intro x hx
    rw [hx]
    norm_num

private lemma continuous_phiDerivPosHalf (m : ℕ) (hm : 1 ≤ m) :
    Continuous (phiDerivPosHalf m) := by
  refine continuous_if_le (continuous_id : Continuous (fun x : ℝ ↦ x)) continuous_const
      (continuous_const.mul (continuous_id.pow (2 * m - 1))).continuousOn ?_ ?_
  · refine (continuous_if_le (continuous_id : Continuous (fun x : ℝ ↦ x)) continuous_const
      ?_ continuousOn_const ?_).continuousOn
    · have hc : Continuous fun x : ℝ ↦
          2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (x - 1)) + (9 / 2) * (x - 1) * (2 - x) :=
        (continuous_const.mul (continuous_const.max
          (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))))).add
          ((continuous_const.mul (continuous_id.sub continuous_const)).mul
            (continuous_const.sub continuous_id))
      exact hc.continuousOn
    · intro x hx
      dsimp at hx
      rw [hx]
      have hle : 1 - 4 * (m : ℝ) * (2 - 1) ≤ 0 := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      simp [max_eq_left hle]
  · intro x hx
    rw [hx]
    have hpow : (1 : ℝ) ^ (2 * m - 1) = 1 := one_pow _
    norm_num [hpow]

private lemma continuous_phiDeriv (m : ℕ) : Continuous (phiDeriv m) := by
  by_cases hm : m = 0
  · subst hm
    have h0 : (phiDeriv 0) =
        fun t ↦ if 0 ≤ t then phiDerivZeroHalf t else -phiDerivZeroHalf (-t) := rfl
    rw [h0]
    refine continuous_if_le continuous_const continuous_id continuous_phiDerivZeroHalf.continuousOn
      ((continuous_phiDerivZeroHalf.comp continuous_neg).neg).continuousOn ?_
    intro x hx
    rw [← hx]
    simp [phiDerivZeroHalf]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have heq : (phiDeriv m) =
        fun t ↦ if 0 ≤ t then phiDerivPosHalf m t else -phiDerivPosHalf m (-t) := by
      ext t; simp [phiDeriv, hm]
    rw [heq]
    refine continuous_if_le continuous_const continuous_id
      (continuous_phiDerivPosHalf m hm1).continuousOn
      (((continuous_phiDerivPosHalf m hm1).comp continuous_neg).neg).continuousOn ?_
    intro x hx
    rw [← hx]
    have hpow : 2 * m - 1 ≠ 0 := by omega
    simp [phiDerivPosHalf, zero_pow hpow]

private lemma phiDeriv_odd (m : ℕ) (t : ℝ) : phiDeriv m (-t) = -phiDeriv m t := by
  by_cases hm : m = 0
  · subst hm
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [phiDeriv, show ¬(0 ≤ t) from not_le.mpr ht, (neg_pos.mpr ht).le]
    · simp [phiDeriv, phiDerivZeroHalf]
    · simp [phiDeriv, ht.le, show ¬(0 ≤ -t) from not_le.mpr (neg_lt_zero.mpr ht)]
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [phiDeriv, hm, show ¬(0 ≤ t) from not_le.mpr ht, (neg_pos.mpr ht).le]
    · have hpow : 2 * m - 1 ≠ 0 := by omega
      simp [phiDeriv, hm, phiDerivPosHalf, zero_pow hpow]
    · simp [phiDeriv, hm, ht.le, show ¬(0 ≤ -t) from not_le.mpr (neg_lt_zero.mpr ht)]

private lemma phiDeriv_nonneg_of_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ phiDeriv m t := by
  by_cases hm : m = 0
  · subst hm
    simp only [phiDeriv, ↓reduceIte, ht, phiDerivZeroHalf]
    split_ifs with h1 h2
    · exact le_rfl
    · have : 1 ≤ t := by linarith
      nlinarith
    · exact le_rfl
  · simp only [phiDeriv, hm, ↓reduceIte, ht, phiDerivPosHalf]
    split_ifs with h1 h2
    · positivity
    · have : 1 ≤ t := by linarith
      have hm0 : (0 : ℝ) ≤ m := by positivity
      have hmax : 0 ≤ 2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (t - 1)) :=
        mul_nonneg (by positivity) (le_max_left _ _)
      nlinarith
    · exact le_rfl

/-- Explicit `C¹` modifier `Φ : ℝ → ℝ` satisfying `IsCutoffPowPhi m` for every `m : ℕ`. -/
def cutoffPowPhi (m : ℕ) (t : ℝ) : ℝ :=
  (if m = 0 then 1 else 0) + ∫ s in (0 : ℝ)..t, phiDeriv m s

private lemma cutoffPowPhi_def (m : ℕ) (t : ℝ) :
    cutoffPowPhi m t = (if m = 0 then 1 else 0) + ∫ s in (0 : ℝ)..t, phiDeriv m s := rfl

private lemma hasDerivAt_cutoffPowPhi (m : ℕ) (t : ℝ) :
    HasDerivAt (cutoffPowPhi m) (phiDeriv m t) t := by
  have hcont : Continuous (phiDeriv m) := continuous_phiDeriv m
  have hftc := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
  have heq : cutoffPowPhi m = fun x ↦ (if m = 0 then (1 : ℝ) else 0) +
      ∫ s in (0 : ℝ)..x, phiDeriv m s := funext (cutoffPowPhi_def m)
  rw [heq]
  exact hftc.const_add (if m = 0 then (1 : ℝ) else 0)

private lemma integral_phiDeriv_one_to_two_zero :
    ∫ s in (1 : ℝ)..2, phiDeriv 0 s = 1 := by
  have hcongr : Set.EqOn (phiDeriv 0) (fun s ↦ 6 * (s - 1) * (2 - s)) (Set.uIcc 1 2) := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num)] at hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    simp only [phiDeriv, ↓reduceIte, hs0, phiDerivZeroHalf]
    by_cases h1 : s ≤ 1
    · have : s = 1 := le_antisymm h1 hs.1
      subst this; norm_num
    · simp [h1, hs.2]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ s ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun x : ℝ ↦ -2 * x ^ 3 + 9 * x ^ 2 - 12 * x) (6 * (s - 1) * (2 - s)) s := by
    intro s _
    have h1 := (((hasDerivAt_pow 3 s).const_mul (-2 : ℝ)).add
      ((hasDerivAt_pow 2 s).const_mul (9 : ℝ))).sub ((hasDerivAt_id s).const_mul (12 : ℝ))
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ 6 * (x - 1) * (2 - x)).intervalIntegrable 1 2)]
  norm_num

private lemma integral_phiDeriv_pos_zero_one (m : ℕ) (hm : 1 ≤ m) :
    ∫ s in (0 : ℝ)..1, phiDeriv m s = 1 := by
  have hm0 : m ≠ 0 := by omega
  have hcongr : Set.EqOn (phiDeriv m) (fun s ↦ 2 * (m : ℝ) * s ^ (2 * m - 1)) (Set.uIcc 0 1) := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num)] at hs
    simp [phiDeriv, hm0, hs.1, hs.2, phiDerivPosHalf]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ (2 * m)) (2 * (m : ℝ) * s ^ (2 * m - 1)) s := by
    intro s _
    convert hasDerivAt_pow (2 * m) s using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ 2 * (m : ℝ) * x ^ (2 * m - 1)).intervalIntegrable
      0 1)]
  have hpow0 : (0 : ℝ) ^ (2 * m) = 0 := zero_pow (by omega)
  simp [hpow0]

private lemma integral_phiDeriv_pos_one_two (m : ℕ) (hm : 1 ≤ m) :
    ∫ s in (1 : ℝ)..2, phiDeriv m s = 1 := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  set c : ℝ := 1 + 1 / (4 * (m : ℝ))
  have hc1 : 1 < c := by
    change 1 < 1 + 1 / (4 * (m : ℝ))
    linarith [show (0 : ℝ) < 1 / (4 * (m : ℝ)) from by positivity]
  have hc2 : c ≤ 2 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : 1 / (4 * (m : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith [show c = 1 + 1 / (4 * (m : ℝ)) from rfl]
  have hcongr1 : Set.EqOn (phiDeriv m)
      (fun s ↦ 2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (s - 1)) + (9 / 2) * (s - 1) * (2 - s))
      (Set.uIcc 1 2) := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num)] at hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    simp only [phiDeriv, hm0, ↓reduceIte, hs0, phiDerivPosHalf]
    by_cases h1 : s ≤ 1
    · have : s = 1 := le_antisymm h1 hs.1
      subst this
      simp
    · simp [h1, hs.2]
  rw [intervalIntegral.integral_congr hcongr1]
  have hintA : IntervalIntegrable (fun s ↦ 2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (s - 1)))
      volume 1 2 :=
    (by fun_prop : Continuous fun s : ℝ ↦
      2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (s - 1))).intervalIntegrable 1 2
  have hintB : IntervalIntegrable (fun s ↦ (9 / 2 : ℝ) * (s - 1) * (2 - s)) volume 1 2 :=
    (by fun_prop : Continuous fun s : ℝ ↦ (9 / 2 : ℝ) * (s - 1) * (2 - s)).intervalIntegrable 1 2
  rw [intervalIntegral.integral_add hintA hintB]
  have hA_split : ∫ s in (1 : ℝ)..2, 2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (s - 1)) =
      (∫ s in (1 : ℝ)..c, 2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (s - 1))) +
        (∫ s in c..2, 2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (s - 1))) :=
    (intervalIntegral.integral_add_adjacent_intervals (hintA.mono_set (by
      rw [Set.uIcc_of_le hc1.le, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right hc2)) (hintA.mono_set (by
      rw [Set.uIcc_of_le hc2, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_left hc1.le))).symm
  have hA1 : ∫ s in (1 : ℝ)..c, 2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (s - 1)) = 1 / 4 := by
    have hle1 : Set.EqOn (fun s ↦ 2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (s - 1)))
        (fun s ↦ 2 * (m : ℝ) * (1 - 4 * (m : ℝ) * (s - 1))) (Set.uIcc 1 c) := by
      intro s hs
      rw [Set.uIcc_of_le hc1.le] at hs
      have hge : 0 ≤ 1 - 4 * (m : ℝ) * (s - 1) := by
        have h4 : s - 1 ≤ 1 / (4 * (m : ℝ)) := by
          linarith [hs.2, show c = 1 + 1 / (4 * (m : ℝ)) from rfl]
        have hmul : 4 * (m : ℝ) * (s - 1) ≤ 1 := by
          calc 4 * (m : ℝ) * (s - 1) ≤ 4 * (m : ℝ) * (1 / (4 * (m : ℝ))) := by gcongr
            _ = 1 := by field_simp
        linarith
      simp [max_eq_right hge]
    rw [intervalIntegral.integral_congr hle1]
    have hd : ∀ s ∈ Set.uIcc 1 c,
        HasDerivAt (fun x : ℝ ↦ 2 * (m : ℝ) * (x - 1) - 4 * (m : ℝ) ^ 2 * (x - 1) ^ 2)
          (2 * (m : ℝ) * (1 - 4 * (m : ℝ) * (s - 1))) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 s := (hasDerivAt_id s).sub_const 1
      have h2 := (h1.const_mul (2 * (m : ℝ))).sub ((h1.pow 2).const_mul (4 * (m : ℝ) ^ 2))
      refine h2.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦
        2 * (m : ℝ) * (1 - 4 * (m : ℝ) * (s - 1))).intervalIntegrable 1 c)]
    simp only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero]
    have hc_sub : c - 1 = 1 / (4 * (m : ℝ)) := by dsimp [c]; ring
    rw [hc_sub]
    field_simp
    ring
  have hA2 : ∫ s in c..2, 2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (s - 1)) = 0 := by
    have hle2 : Set.EqOn (fun s ↦ 2 * (m : ℝ) * max 0 (1 - 4 * (m : ℝ) * (s - 1)))
        (fun _ ↦ (0 : ℝ)) (Set.uIcc c 2) := by
      intro s hs
      rw [Set.uIcc_of_le hc2] at hs
      have hle : 1 - 4 * (m : ℝ) * (s - 1) ≤ 0 := by
        have h4 : 1 / (4 * (m : ℝ)) ≤ s - 1 := by
          linarith [hs.1, show c = 1 + 1 / (4 * (m : ℝ)) from rfl]
        have hmul : 1 ≤ 4 * (m : ℝ) * (s - 1) := by
          calc (1 : ℝ) = 4 * (m : ℝ) * (1 / (4 * (m : ℝ))) := by field_simp
            _ ≤ 4 * (m : ℝ) * (s - 1) := by gcongr
        linarith
      simp [max_eq_left hle]
    rw [intervalIntegral.integral_congr hle2, intervalIntegral.integral_zero]
  have hB : ∫ s in (1 : ℝ)..2, (9 / 2 : ℝ) * (s - 1) * (2 - s) = 3 / 4 := by
    have hd : ∀ s ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt (fun x : ℝ ↦ -(3 / 2 : ℝ) * x ^ 3 + (27 / 4 : ℝ) * x ^ 2 - 9 * x)
          ((9 / 2 : ℝ) * (s - 1) * (2 - s)) s := by
      intro s _
      have h1 := (((hasDerivAt_pow 3 s).const_mul (-(3 / 2 : ℝ))).add
        ((hasDerivAt_pow 2 s).const_mul (27 / 4 : ℝ))).sub ((hasDerivAt_id s).const_mul (9 : ℝ))
      refine h1.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hintB]
    norm_num
  rw [hA_split, hA1, hA2, hB]
  norm_num

/-- `cutoffPowPhi m` satisfies all conditions of `IsCutoffPowPhi m`. -/
theorem isCutoffPowPhi_cutoffPowPhi (m : ℕ) : IsCutoffPowPhi m (cutoffPowPhi m) := by
  have hcd : ContDiff ℝ 1 (cutoffPowPhi m) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_cutoffPowPhi m t).differentiableAt, ?_⟩
    have heq : deriv (cutoffPowPhi m) = phiDeriv m :=
      funext fun t ↦ (hasDerivAt_cutoffPowPhi m t).deriv
    rw [heq]
    exact continuous_phiDeriv m
  have heven : ∀ t : ℝ, cutoffPowPhi m (-t) = cutoffPowPhi m t := by
    intro t
    rw [cutoffPowPhi_def, cutoffPowPhi_def]
    congr 1
    have hcomp : ∫ s in (0 : ℝ)..t, phiDeriv m (-s) = ∫ s in (-t)..(0 : ℝ), phiDeriv m s := by
      rw [intervalIntegral.integral_comp_neg (phiDeriv m)]
      simp
    have hodd : ∫ s in (0 : ℝ)..t, phiDeriv m (-s) = -∫ s in (0 : ℝ)..t, phiDeriv m s := by
      simp_rw [phiDeriv_odd m]
      exact intervalIntegral.integral_neg
    have hsym : ∫ s in (0 : ℝ)..(-t), phiDeriv m s = -∫ s in (-t)..(0 : ℝ), phiDeriv m s :=
      intervalIntegral.integral_symm (-t) 0
    linarith
  refine ⟨hcd, ?_, ?_, ?_⟩
  · intro t ht
    suffices hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, cutoffPowPhi m s = s ^ (2 * m) by
      rcases le_total 0 t with ht0 | ht0
      · exact hpos t ⟨ht0, ht.2⟩
      · rw [← heven t, hpos (-t) ⟨neg_nonneg.mpr ht0, by linarith [ht.1]⟩,
          (even_two_mul m).neg_pow t]
    intro s hs
    by_cases hm : m = 0
    · subst hm
      have h0 : Set.EqOn (phiDeriv 0) (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 s) := by
        intro u hu
        rw [Set.uIcc_of_le hs.1] at hu
        have hu1 : u ≤ 1 := hu.2.trans hs.2
        simp [phiDeriv, hu.1, hu1, phiDerivZeroHalf]
      rw [cutoffPowPhi_def]
      simp only [↓reduceIte, intervalIntegral.integral_congr h0, intervalIntegral.integral_zero,
        add_zero]
      norm_num
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have h0 : Set.EqOn (phiDeriv m) (fun u ↦ 2 * (m : ℝ) * u ^ (2 * m - 1)) (Set.uIcc 0 s) := by
        intro u hu
        rw [Set.uIcc_of_le hs.1] at hu
        have hu1 : u ≤ 1 := hu.2.trans hs.2
        simp [phiDeriv, hm, hu.1, hu1, phiDerivPosHalf]
      rw [cutoffPowPhi_def]
      simp only [hm, ↓reduceIte, zero_add, intervalIntegral.integral_congr h0]
      have hd : ∀ u ∈ Set.uIcc 0 s,
          HasDerivAt (fun x : ℝ ↦ x ^ (2 * m)) (2 * (m : ℝ) * u ^ (2 * m - 1)) u := by
        intro u _; convert hasDerivAt_pow (2 * m) u using 1; push_cast; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ ↦ 2 * (m : ℝ) * x ^ (2 * m - 1)).intervalIntegrable
          0 s)]
      simp [zero_pow (by omega : 2 * m ≠ 0)]
  · intro t ht
    suffices hpos : ∀ s : ℝ, 2 ≤ s → cutoffPowPhi m s = 2 by
      rcases le_total 0 t with ht0 | ht0
      · exact hpos t (by rwa [abs_of_nonneg ht0] at ht)
      · rw [← heven t]
        exact hpos (-t) (by rwa [abs_of_nonpos ht0] at ht)
    intro s hs
    have hcont : Continuous (phiDeriv m) := continuous_phiDeriv m
    have h2s : ∫ u in (2 : ℝ)..s, phiDeriv m u = 0 := by
      have h0 : Set.EqOn (phiDeriv m) (fun _ ↦ (0 : ℝ)) (Set.uIcc 2 s) := by
        intro u hu
        rw [Set.uIcc_of_le hs] at hu
        have hu0 : 0 ≤ u := by linarith [hu.1]
        by_cases hu2 : u = 2
        · subst hu2
          by_cases hm : m = 0
          · subst hm; simp [phiDeriv, phiDerivZeroHalf]
          · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
            have hle : 1 - 4 * (m : ℝ) * (2 - 1) ≤ 0 := by linarith
            simp [phiDeriv, hm, phiDerivPosHalf, max_eq_left hle]
        · have hgt2 : ¬(u ≤ 2) := fun h ↦ hu2 (le_antisymm h hu.1)
          have hgt1 : ¬(u ≤ 1) := by linarith [hu.1]
          by_cases hm : m = 0
          · subst hm; simp [phiDeriv, hu0, hgt1, hgt2, phiDerivZeroHalf]
          · simp [phiDeriv, hm, hu0, hgt1, hgt2, phiDerivPosHalf]
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    rw [cutoffPowPhi_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 2)
        (hcont.intervalIntegrable 2 s),
      h2s, add_zero,
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 1)
        (hcont.intervalIntegrable 1 2)]
    by_cases hm : m = 0
    · subst hm
      have h01 : ∫ u in (0 : ℝ)..1, phiDeriv 0 u = 0 := by
        have h0 : Set.EqOn (phiDeriv 0) (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 1) := by
          intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu
          simp [phiDeriv, hu.1, hu.2, phiDerivZeroHalf]
        rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
      simp only [↓reduceIte, h01, integral_phiDeriv_one_to_two_zero]
      norm_num
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      simp only [hm, ↓reduceIte, integral_phiDeriv_pos_zero_one m hm1,
        integral_phiDeriv_pos_one_two m hm1]
      norm_num
  · intro t
    rw [(hasDerivAt_cutoffPowPhi m t).deriv]
    rcases le_total 0 t with ht | ht
    · exact mul_nonneg ht (phiDeriv_nonneg_of_nonneg m ht)
    · have ht' : 0 ≤ -t := neg_nonneg.mpr ht
      have hnn := mul_nonneg ht' (phiDeriv_nonneg_of_nonneg m ht')
      rw [phiDeriv_odd m] at hnn
      linarith

/-- Existence of a `C¹` modifier `Φ` for every `m : ℕ`. -/
theorem exists_isCutoffPowPhi (m : ℕ) : ∃ Φ : ℝ → ℝ, IsCutoffPowPhi m Φ :=
  ⟨cutoffPowPhi m, isCutoffPowPhi_cutoffPowPhi m⟩

end PhiConstruction

section Cutoffs

variable {n : ℕ}

/-- Smooth compactly supported radial ball cutoff equal to `1` on `B_R` and supported inside
`B_{2R}` with `‖∇η‖ ≤ c / R`. -/
theorem exists_ball_cutoff (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R : ℝ}, 0 < R →
      ∃ η : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ x, η x ∈ Set.Icc 0 1) ∧
          Set.EqOn η 1 (Metric.ball 0 R) ∧
          tsupport η ⊆ Metric.ball 0 (2 * R) ∧
          tsupport (∇ η) ⊆ Metric.ball 0 (2 * R) \ Metric.ball 0 R ∧
          ∀ x, ‖∇ η x‖ ≤ c / R := by
  obtain ⟨c₀, hc₀, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  refine ⟨2 * (c₀ + 1), by positivity, fun {R} hR ↦ ?_⟩
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_supp, hη_grad, _⟩ :=
    hcut (0 : EuclideanSpace ℝ (Fin n)) (r := R) (R := 3 / 2 * R) hR.le (by linarith)
  have hη_cpt : HasCompactSupport η :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 2 * R)).of_isClosed_subset
      (isClosed_tsupport η) hη_supp
  have hsupp_ball : tsupport η ⊆ Metric.ball 0 (2 * R) :=
    hη_supp.trans (Metric.closedBall_subset_ball (by linarith))
  refine ⟨η, hη_cd, hη_cpt, fun x ↦ hη_rng ⟨x, rfl⟩,
    fun x hx ↦ hη_one (Metric.ball_subset_closedBall hx), hsupp_ball, ?_, fun x ↦ ?_⟩
  · refine Set.subset_sdiff.mpr ⟨?_, ?_⟩
    · exact (closure_mono fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, TauCeti.gradient_eq_zero_iff] at hx
        exact hx).trans ((tsupport_fderiv_subset ℝ).trans hsupp_ball)
    · rw [Set.disjoint_left]
      intro x hx hxB
      have hnear : ∀ᶠ y in 𝓝 x, ∇ η y = 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxB] with y hy
        have hloc : η =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦
            hη_one (Metric.ball_subset_closedBall hz)
        rw [TauCeti.gradient_eq_zero_iff, hloc.fderiv_eq, (hasFDerivAt_const (1 : ℝ) y).fderiv]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hnear) hx
  · refine (hη_grad x).trans ?_
    have hdenom : 3 / 2 * R - R = R / 2 := by ring
    rw [hdenom, div_div_eq_mul_div, mul_comm c₀ 2]
    gcongr
    linarith

/-- Smooth compactly supported annular cutoff equal to `1` on `B_{2R} \ B_R` and supported inside
`B_{5R/2} \ closedBall 0 (R / 2)` with `‖∇η‖ ≤ c / R`. -/
theorem exists_annulus_cutoff (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R : ℝ}, 0 < R →
      ∃ η : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ x, η x ∈ Set.Icc 0 1) ∧
          Set.EqOn η 1 (Metric.ball 0 (2 * R) \ Metric.ball 0 R) ∧
          tsupport η ⊆ Metric.ball 0 (5 / 2 * R) \ Metric.closedBall 0 (R / 2) ∧
          tsupport (∇ η) ⊆ Metric.ball 0 (5 / 2 * R) \ Metric.closedBall 0 (R / 2) ∧
          ∀ x, ‖∇ η x‖ ≤ c / R := by
  obtain ⟨c₀, hc₀, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  refine ⟨8 * (c₀ + 1), by positivity, fun {R} hR ↦ ?_⟩
  obtain ⟨ψ₁, hψ₁_cd, hψ₁_rng, hψ₁_one, hψ₁_supp, hψ₁_grad, _⟩ :=
    hcut (0 : EuclideanSpace ℝ (Fin n)) (r := 17 / 8 * R) (R := 19 / 8 * R)
      (by positivity) (by linarith)
  obtain ⟨ψ₂, hψ₂_cd, hψ₂_rng, hψ₂_one, hψ₂_supp, hψ₂_grad, _⟩ :=
    hcut (0 : EuclideanSpace ℝ (Fin n)) (r := 5 / 8 * R) (R := 7 / 8 * R)
      (by positivity) (by linarith)
  let η : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ψ₁ x * (1 - ψ₂ x)
  have hη_cd : ContDiff ℝ ∞ η := hψ₁_cd.mul (contDiff_const.sub hψ₂_cd)
  have hψ₁_cpt : HasCompactSupport ψ₁ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (19 / 8 * R)).of_isClosed_subset
      (isClosed_tsupport ψ₁) hψ₁_supp
  have hη_cpt : HasCompactSupport η := hψ₁_cpt.mul_right
  have hη_rng : ∀ x, η x ∈ Set.Icc 0 1 := by
    intro x
    have h1 := hψ₁_rng ⟨x, rfl⟩
    have h2 := hψ₂_rng ⟨x, rfl⟩
    refine ⟨mul_nonneg h1.1 (sub_nonneg.mpr h2.2), ?_⟩
    calc ψ₁ x * (1 - ψ₂ x) ≤ 1 * (1 - ψ₂ x) :=
          mul_le_mul_of_nonneg_right h1.2 (sub_nonneg.mpr h2.2)
      _ ≤ 1 * 1 := by linarith [h2.1]
      _ = 1 := one_mul 1
  have hsupp : tsupport η ⊆ Metric.ball 0 (5 / 2 * R) \ Metric.closedBall 0 (R / 2) := by
    refine Set.subset_sdiff.mpr ⟨(tsupport_mul_subset_left).trans
      (hψ₁_supp.trans (Metric.closedBall_subset_ball (by linarith))), ?_⟩
    rw [Set.disjoint_left]
    intro x hx hxB
    have hnear : η =ᶠ[𝓝 x] 0 := by
      have hx_in : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 8 * R) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hxB
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_in] with y hy
      simp [η, hψ₂_one (Metric.ball_subset_closedBall hy)]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hnear) hx
  have hgrad_supp : tsupport (∇ η) ⊆ Metric.ball 0 (5 / 2 * R) \ Metric.closedBall 0 (R / 2) :=
    ((closure_mono fun x hx ↦ by
      simp only [Function.mem_support, ne_eq, TauCeti.gradient_eq_zero_iff] at hx
      exact hx).trans (tsupport_fderiv_subset ℝ)).trans hsupp
  have hη_one : Set.EqOn η 1 (Metric.ball 0 (2 * R) \ Metric.ball 0 R) := by
    intro x hx
    have h1 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (17 / 8 * R) := by
      have hxb := hx.1
      rw [Metric.mem_ball, dist_zero_right] at hxb
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have h2 : x ∉ tsupport ψ₂ := fun hmem ↦ by
      have hx2 := hψ₂_supp hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hx2
      have hgt := hx.2
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hgt
      linarith
    simp [η, hψ₁_one h1, image_eq_zero_of_notMem_tsupport h2]
  have hη_grad : ∀ x, ‖∇ η x‖ ≤ 8 * (c₀ + 1) / R := by
    intro x
    have hd1 : HasFDerivAt ψ₁ (fderiv ℝ ψ₁ x) x := ((hψ₁_cd.differentiable (by simp)) x).hasFDerivAt
    have hd2 : HasFDerivAt (fun y ↦ 1 - ψ₂ y) (-(fderiv ℝ ψ₂ x)) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub
        (((hψ₂_cd.differentiable (by simp)) x).hasFDerivAt)).congr_fderiv (by simp)
    have hdη : HasFDerivAt η ((1 - ψ₂ x) • fderiv ℝ ψ₁ x + ψ₁ x • (-(fderiv ℝ ψ₂ x))) x := by
      have hm := hd1.mul hd2
      convert hm using 1
      rw [add_comm]
    have hgrad_eq : ∇ η x = (1 - ψ₂ x) • ∇ ψ₁ x + ψ₁ x • (-∇ ψ₂ x) := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      rw [toDual_gradient, hdη.fderiv]
      simp only [map_add, map_smul, map_neg, toDual_gradient]
    rw [hgrad_eq]
    have h1 := hψ₁_rng ⟨x, rfl⟩
    have h2 := hψ₂_rng ⟨x, rfl⟩
    have habs1 : |1 - ψ₂ x| ≤ 1 := abs_le.mpr ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have habs2 : |ψ₁ x| ≤ 1 := abs_le.mpr ⟨by linarith [h1.1], h1.2⟩
    have hg1 : ‖∇ ψ₁ x‖ ≤ 4 * c₀ / R := by
      refine (hψ₁_grad x).trans ?_
      have hden : 19 / 8 * R - 17 / 8 * R = R / 4 := by ring
      rw [hden, div_div_eq_mul_div, mul_comm c₀ 4]
    have hg2 : ‖∇ ψ₂ x‖ ≤ 4 * c₀ / R := by
      refine (hψ₂_grad x).trans ?_
      have hden : 7 / 8 * R - 5 / 8 * R = R / 4 := by ring
      rw [hden, div_div_eq_mul_div, mul_comm c₀ 4]
    calc ‖(1 - ψ₂ x) • ∇ ψ₁ x + ψ₁ x • (-∇ ψ₂ x)‖
        ≤ ‖(1 - ψ₂ x) • ∇ ψ₁ x‖ + ‖ψ₁ x • (-∇ ψ₂ x)‖ := norm_add_le _ _
      _ = |1 - ψ₂ x| * ‖∇ ψ₁ x‖ + |ψ₁ x| * ‖∇ ψ₂ x‖ := by
          simp only [norm_smul, Real.norm_eq_abs, norm_neg]
      _ ≤ 1 * (4 * c₀ / R) + 1 * (4 * c₀ / R) := by gcongr
      _ = 8 * c₀ / R := by ring
      _ ≤ 8 * (c₀ + 1) / R := by gcongr; linarith
  exact ⟨η, hη_cd, hη_cpt, hη_rng, hη_one, hsupp, hgrad_supp, hη_grad⟩

end Cutoffs

section GrowthCharacterization

/-- Exact equivalence between the `ENNReal` `limsup` condition at infinity and a uniform power
bound outside a compact ball. -/
theorem hasGrowthBound_cocompact_iff {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) :
    Filter.limsup (fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (|u x| / ‖x‖ ^ β))
        (Filter.cocompact (EuclideanSpace ℝ (Fin n))) < ⊤ ↔
      ∃ R > 0, ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → |u x| ≤ C * ‖x‖ ^ β := by
  rw [← Metric.cobounded_eq_cocompact]
  constructor
  · intro hlt
    set L : ENNReal := Filter.limsup
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (|u x| / ‖x‖ ^ β))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin n)))
    have hL_lt : L < ENNReal.ofReal (L.toReal + 1) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hlt.ne,
        ENNReal.ofReal_one]
      exact ENNReal.lt_add_right hlt.ne one_ne_zero
    have hev := Filter.eventually_lt_of_limsup_lt hL_lt
    rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hev
    obtain ⟨R₀, -, hR₀⟩ := hev
    refine ⟨max R₀ 1, by positivity, L.toReal + 1, by positivity, fun x hx ↦ ?_⟩
    have hxR₀ : R₀ ≤ ‖x‖ := (le_max_left R₀ 1).trans hx
    have hx1 : (1 : ℝ) ≤ ‖x‖ := (le_max_right R₀ 1).trans hx
    have hpow_pos : 0 < ‖x‖ ^ β := Real.rpow_pos_of_pos (by linarith) β
    have hle := (hR₀ hxR₀).le
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    exact (div_le_iff₀ hpow_pos).mp hle
  · rintro ⟨R, hR, C, hC, hbd⟩
    have hev : ∀ᶠ x in Bornology.cobounded (EuclideanSpace ℝ (Fin n)),
        ENNReal.ofReal (|u x| / ‖x‖ ^ β) ≤ ENNReal.ofReal C := by
      filter_upwards [eventually_cobounded_le_norm R] with x hx
      have hpow_pos : 0 < ‖x‖ ^ β := Real.rpow_pos_of_pos (lt_of_lt_of_le hR hx) β
      rw [ENNReal.ofReal_le_ofReal_iff hC]
      exact (div_le_iff₀ hpow_pos).mpr (hbd x hx)
    exact (Filter.limsup_le_of_le (hf := by isBoundedDefault) hev).trans_lt ENNReal.ofReal_lt_top

end GrowthCharacterization

end Papers.arxiv_2610_11369

end
