module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ataleshvara Bhargava, "Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem",
arXiv:2608.18356 (staged 2026-08-18), https://arxiv.org/abs/2608.18356. Original paper
copyright (c) 2026 Ataleshvara Bhargava, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.SincKernel
public import Papers.arxiv_2608_18356.Defs

import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Singular Integrals, Oscillatory Decay, and Major-Arc Approximation

Major-arc Euler--Maclaurin approximation, oscillatory integral decay, $s$-fold Dirichlet Beta
convolution identities, and Fourier-inversion singular integral limits for real-exponent Waring
asymptotics in Ataleshvara Bhargava, *Mean Value Estimates for a Real-Exponent Analogue of Waring's
Problem* (`arXiv:2608.18356`, `MeanValEstimates.tex`).

## Main declarations

- **Oscillatory integral & Euler--Maclaurin comparison**:
  `Papers.«arxiv-2608.18356».realOscIntegral`,
  `Papers.«arxiv-2608.18356».continuous_realOscIntegral`,
  `Papers.«arxiv-2608.18356».norm_realOscIntegral_le`,
  `Papers.«arxiv-2608.18356».norm_sum_stdExp_rpow_sub_realOscIntegral_le`.
- **Oscillatory decay & integrability**:
  `Papers.«arxiv-2608.18356».norm_realOscIntegral_le_of_ne_zero`,
  `Papers.«arxiv-2608.18356».integrable_realOscIntegral_pow`,
  `Papers.«arxiv-2608.18356».setIntegral_compl_Icc_norm_realOscIntegral_pow_le`.
- **Real power density & Dirichlet Beta convolution**: `Papers.«arxiv-2608.18356».rpowTruncDens`,
  `Papers.«arxiv-2608.18356».rpowFullDens`, `Papers.«arxiv-2608.18356».rpowTruncConv`,
  `Papers.«arxiv-2608.18356».integrable_rpowTruncDens`,
  `Papers.«arxiv-2608.18356».integrable_rpowTruncConv`,
  `Papers.«arxiv-2608.18356».rpowTruncConv_eq_expectedFloorWaringConst_mul`.
- **Fourier inversion & singular integral limits**:
  `Papers.«arxiv-2608.18356».fourierInv_rpowTruncDens`,
  `Papers.«arxiv-2608.18356».fourierInv_rpowTruncConv`,
  `Papers.«arxiv-2608.18356».integral_realOscIntegral_pow_mul_stdExp_neg`,
  `Papers.«arxiv-2608.18356».integral_realOscIntegral_pow_mul_stdExp_neg_trapFourier`,
  `Papers.«arxiv-2608.18356».tendsto_integral_realOscIntegral_pow_trapFourier`,
  `Papers.«arxiv-2608.18356».eventually_norm_integral_realOscIntegral_pow_trapFourier_sub_le`,
  `Papers.«arxiv-2608.18356».tendsto_integral_realOscIntegral_pow_floor`.

## Source correspondence

Corresponds to the singular-integral and major-arc analysis underlying Corollaries 1.1 and 1.2
(`\label{cor:Gbound}` and `\label{cor:Gbound2}`, lines 123--145) in
`MeanValEstimates.tex` (`arXiv:2608.18356`).

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Convolution FourierTransform Topology

namespace Papers.arxiv_2608_18356

open CircleMethod

/-! ### 1. Real-exponent oscillatory integral and Euler–Maclaurin comparison -/

/-- The real-exponent oscillatory integral
$I(\alpha; \theta, P) = \int_0^P e(\alpha t^\theta)\,\mathrm{d}t$. -/
noncomputable def realOscIntegral (θ P α : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..P, stdExp (α * t ^ θ)

theorem realOscIntegral_def (θ P α : ℝ) :
    realOscIntegral θ P α = ∫ t in (0 : ℝ)..P, stdExp (α * t ^ θ) := rfl

@[simp, grind =]
theorem realOscIntegral_zero_mid (θ α : ℝ) : realOscIntegral θ 0 α = 0 := by
  simp [realOscIntegral_def]

@[simp, grind =]
theorem realOscIntegral_zero_right (θ P : ℝ) : realOscIntegral θ P 0 = (P : ℂ) := by
  simp [realOscIntegral_def, Complex.real_smul]

/-- Conjugation symmetry `realOscIntegral θ P (-α) = star (realOscIntegral θ P α)`. -/
theorem realOscIntegral_neg (θ P α : ℝ) :
    realOscIntegral θ P (-α) = star (realOscIntegral θ P α) := by
  rw [realOscIntegral_def, realOscIntegral_def]
  change (∫ t in (0 : ℝ)..P, stdExp ((-α) * t ^ θ)) =
    starRingEnd ℂ (∫ t in (0 : ℝ)..P, stdExp (α * t ^ θ))
  rcases le_or_gt 0 P with hP | hP
  · rw [intervalIntegral.integral_of_le hP, intervalIntegral.integral_of_le hP, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [neg_mul, ← star_stdExp, Complex.star_def]
  · rw [intervalIntegral.integral_of_ge hP.le, intervalIntegral.integral_of_ge hP.le,
      map_neg, ← integral_conj]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [neg_mul, ← star_stdExp, Complex.star_def]

private lemma measurable_stdExp_rpow (θ α : ℝ) :
    Measurable (fun t : ℝ ↦ stdExp (α * t ^ θ)) :=
  continuous_stdExp.measurable.comp (measurable_const.mul (measurable_id.pow_const θ))

private lemma intervalIntegrable_stdExp_rpow (θ α a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ stdExp (α * t ^ θ)) volume a b := by
  rw [intervalIntegrable_iff]
  refine ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self).mono' (measurable_stdExp_rpow θ α).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_stdExp]

/-- Upper bound `‖realOscIntegral θ P α‖ ≤ |P|` for all `θ P α : ℝ`. -/
theorem norm_realOscIntegral_le_abs (θ P α : ℝ) : ‖realOscIntegral θ P α‖ ≤ |P| := by
  rw [realOscIntegral_def]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := P)
    (f := fun t : ℝ ↦ stdExp (α * t ^ θ)) (C := (1 : ℝ)) fun t _ ↦ (norm_stdExp _).le
  simpa using h

/-- Upper bound `‖realOscIntegral θ P α‖ ≤ P` for `0 ≤ P`. -/
theorem norm_realOscIntegral_le {θ P : ℝ} (hP : 0 ≤ P) (α : ℝ) :
    ‖realOscIntegral θ P α‖ ≤ P :=
  (norm_realOscIntegral_le_abs θ P α).trans_eq (abs_of_nonneg hP)

/-- Continuity of `Papers.«arxiv-2608.18356».realOscIntegral θ P` in `α`. -/
@[fun_prop]
theorem continuous_realOscIntegral (θ P : ℝ) : Continuous (realOscIntegral θ P) := by
  rcases le_or_gt 0 P with hP | hP
  · have heq : realOscIntegral θ P = fun α ↦ ∫ t in Set.Ioc 0 P, stdExp (α * t ^ θ) := by
      ext α; rw [realOscIntegral_def, intervalIntegral.integral_of_le hP]
    rw [heq]
    refine continuous_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · exact fun α ↦ (measurable_stdExp_rpow θ α).aestronglyMeasurable
    · exact fun α ↦ .of_forall fun t ↦ (norm_stdExp _).le
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · exact .of_forall fun t ↦ by fun_prop
  · have heq : realOscIntegral θ P = fun α ↦ -∫ t in Set.Ioc P 0, stdExp (α * t ^ θ) := by
      ext α; rw [realOscIntegral_def, intervalIntegral.integral_of_ge hP.le]
    rw [heq]
    refine Continuous.neg (continuous_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_)
    · exact fun α ↦ (measurable_stdExp_rpow θ α).aestronglyMeasurable
    · exact fun α ↦ .of_forall fun t ↦ (norm_stdExp _).le
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · exact .of_forall fun t ↦ by fun_prop

/-- Compatibility between `realExpSumOn θ (intFinsetIoc 0 P) α` and the positive-integer sum
over `Finset.Icc 1 ⌊P⌋₊`. -/
theorem realExpSumOn_Ioc_zero_eq_sum_Icc (θ P α : ℝ) :
    realExpSumOn θ (intFinsetIoc 0 P) α =
      ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (x : ℝ) ^ θ) := by
  rw [realExpSumOn_def, intFinsetIoc_eq_map_nat le_rfl, Finset.sum_map, Nat.floor_zero]
  have hIoc : Finset.Ioc 0 ⌊P⌋₊ = Finset.Icc 1 ⌊P⌋₊ := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

private lemma intervalIntegral_natCast_eq_sum_Icc (f : ℝ → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) (N : ℕ) :
    ∫ t in (0 : ℝ)..(N : ℝ), f t =
      ∑ n ∈ Finset.Icc 1 N, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), ← ih, Nat.add_sub_cancel]
    simpa [Nat.cast_add, Nat.cast_one] using
      (intervalIntegral.integral_add_adjacent_intervals (hf 0 N) (hf N (N + 1))).symm

private lemma sum_Icc_rpow_diff {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ θ - ((n - 1 : ℕ) : ℝ) ^ θ) = (N : ℝ) ^ θ := by
  induction N with
  | zero => simp [Real.zero_rpow hθ.ne']
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), ih, Nat.add_sub_cancel]
    push_cast; ring

/-- **Major-arc Euler--Maclaurin comparison**: for `θ > 1`, `P ≥ 1`, and `α : ℝ`, the exponential
sum $\sum_{1 \le x \le P} e(\alpha x^\theta)$ differs from `realOscIntegral θ P α` by at most
$2 + 2\pi |\alpha| P^\theta$. -/
theorem norm_sum_stdExp_rpow_sub_realOscIntegral_le {θ P : ℝ} (hθ : 1 < θ) (hP : 1 ≤ P) (α : ℝ) :
    ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (x : ℝ) ^ θ) - realOscIntegral θ P α‖ ≤
      2 + 2 * Real.pi * |α| * P ^ θ := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  set N : ℕ := ⌊P⌋₊
  set f : ℝ → ℂ := fun t ↦ stdExp (α * t ^ θ)
  have hsplit : realOscIntegral θ P α =
      (∫ t in (0 : ℝ)..(N : ℝ), f t) + ∫ t in (N : ℝ)..P, f t := by
    rw [realOscIntegral_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_stdExp_rpow θ α 0 N)
      (intervalIntegrable_stdExp_rpow θ α N P)).symm
  rw [hsplit, intervalIntegral_natCast_eq_sum_Icc f (intervalIntegrable_stdExp_rpow θ α) N]
  have hrearrange :
      (∑ x ∈ Finset.Icc 1 N, f x) -
        ((∑ n ∈ Finset.Icc 1 N, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t) +
          ∫ t in (N : ℝ)..P, f t) =
      (∑ n ∈ Finset.Icc 1 N, (f n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t)) -
        ∫ t in (N : ℝ)..P, f t := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrearrange]
  have hmain_term : ∀ n ∈ Finset.Icc 1 N,
      ‖f n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t‖ ≤
        2 * Real.pi * |α| * ((n : ℝ) ^ θ - ((n - 1 : ℕ) : ℝ) ^ θ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn1
      exact_mod_cast (by omega : (n : ℤ) - ((n - 1 : ℕ) : ℤ) = 1)
    have hconst : f n = ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f n := by
      rw [intervalIntegral.integral_const, hlen, one_smul]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_stdExp_rpow θ α _ _)]
    have hle_const := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := ((n - 1 : ℕ) : ℝ)) (b := (n : ℝ))
      (f := fun t ↦ f n - f t)
      (C := 2 * Real.pi * |α| * ((n : ℝ) ^ θ - ((n - 1 : ℕ) : ℝ) ^ θ)) fun t ht ↦ ?_
    · rw [hlen, abs_one, mul_one] at hle_const
      exact hle_const
    · have ht' : ((n - 1 : ℕ) : ℝ) ≤ t ∧ t ≤ (n : ℝ) := by
        rw [Set.uIoc_of_le (by linarith)] at ht
        exact ⟨ht.1.le, ht.2⟩
      have ht_nn : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht'.1
      have hpow_lo : ((n - 1 : ℕ) : ℝ) ^ θ ≤ t ^ θ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) ht'.1 hθ0.le
      have hpow_hi : t ^ θ ≤ (n : ℝ) ^ θ :=
        Real.rpow_le_rpow ht_nn ht'.2 hθ0.le
      calc ‖f n - f t‖
          ≤ 2 * Real.pi * |α * (n : ℝ) ^ θ - α * t ^ θ| :=
            norm_stdExp_sub_stdExp_le _ _
        _ = 2 * Real.pi * (|α| * ((n : ℝ) ^ θ - t ^ θ)) := by
            rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hpow_hi)]
        _ ≤ 2 * Real.pi * |α| * ((n : ℝ) ^ θ - ((n - 1 : ℕ) : ℝ) ^ θ) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left (sub_le_sub_left hpow_lo _) (by positivity)
  have hsum_le :
      ‖∑ n ∈ Finset.Icc 1 N, (f n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t)‖ ≤
        2 * Real.pi * |α| * P ^ θ := by
    calc ‖∑ n ∈ Finset.Icc 1 N, (f n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖f n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, 2 * Real.pi * |α| * ((n : ℝ) ^ θ - ((n - 1 : ℕ) : ℝ) ^ θ) :=
          Finset.sum_le_sum hmain_term
      _ = 2 * Real.pi * |α| * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ θ - ((n - 1 : ℕ) : ℝ) ^ θ) := by
          rw [← Finset.mul_sum]
      _ = 2 * Real.pi * |α| * (N : ℝ) ^ θ := by rw [sum_Icc_rpow_diff hθ0 N]
      _ ≤ 2 * Real.pi * |α| * P ^ θ := by
          gcongr; exact Nat.floor_le hP0
  have htail_le : ‖∫ t in (N : ℝ)..P, f t‖ ≤ 2 := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (N : ℝ)) (b := P)
      (f := f) (C := (1 : ℝ)) fun t _ ↦ (norm_stdExp _).le
    have hNP : (N : ℝ) ≤ P := Nat.floor_le hP0
    have hPN : P - (N : ℝ) < 1 := by linarith [Nat.lt_floor_add_one P]
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hNP)] at hbd
    linarith
  exact (norm_sub_le _ _).trans (by linarith)

/-! ### 2. Oscillatory integral decay and L^s integrability -/

private lemma norm_realOscIntegral_tail_le {θ T P α : ℝ} (hθ : 1 < θ) (hT : 0 < T) (hTP : T < P)
    (hα : α ≠ 0) :
    ‖∫ t in T..P, stdExp (α * t ^ θ)‖ ≤
      3 * (2 * Real.pi * |α| * θ)⁻¹ * T ^ (1 - θ) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (θ : ℂ)
  have hc : c ≠ 0 := by
    simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hα, hθ0.ne']
  have hcnorm : ‖c‖ = 2 * Real.pi * |α| * θ := by
    simp only [c, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one]
    rw [abs_of_pos Real.pi_pos, abs_of_pos hθ0]
  let u : ℝ → ℂ := fun t ↦ c⁻¹ * ((t ^ (1 - θ) : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun t ↦ c⁻¹ * (((1 - θ) * t ^ (-θ) : ℝ) : ℂ)
  let v : ℝ → ℂ := fun t ↦ stdExp (α * t ^ θ)
  let v' : ℝ → ℂ := fun t ↦ (c * ((t ^ (θ - 1) : ℝ) : ℂ)) * stdExp (α * t ^ θ)
  have hu : ∀ t ∈ Set.uIcc T P, HasDerivAt u (u' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hTP.le] at ht
    have ht0 : 0 < t := hT.trans_le ht.1
    have h1 :=
      ((Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl ht0.ne')).ofReal_comp).const_mul c⁻¹
    refine h1.congr_deriv ?_
    simp only [u', show (1 - θ) - 1 = -θ by ring, Complex.ofReal_mul]
  have hv : ∀ t ∈ Set.uIcc T P, HasDerivAt v (v' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hTP.le] at ht
    have ht0 : 0 < t := hT.trans_le ht.1
    have hpow := ((Real.hasDerivAt_rpow_const (p := θ) (Or.inl ht0.ne')).const_mul α).ofReal_comp
    have hcexp := (hpow.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
    refine hcexp.congr_of_eventuallyEq (.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp only [v, stdExp_def]
    · dsimp only [v', c]
      simp only [stdExp_def]
      push_cast; ring
  have hu'_cont : ContinuousOn u' (Set.Icc T P) := by
    refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ?_)
    exact (hT.trans_le ht.1).ne'
  have hv'_cont : ContinuousOn v' (Set.Icc T P) := by
    refine ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ?_))).mul ?_)
    · exact (hT.trans_le ht.1).ne'
    · exact continuous_stdExp.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
          Or.inl (hT.trans_le ht.1).ne'))
  have huv : ∫ t in T..P, stdExp (α * t ^ θ) =
      u P * v P - u T * v T - ∫ t in T..P, u' t * v t := by
    have hcongr : ∫ t in T..P, stdExp (α * t ^ θ) = ∫ t in T..P, u t * v' t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hTP.le] at ht
      have ht0 : 0 < t := hT.trans_le ht.1
      dsimp only [u, v']
      have hmul_pow : t ^ (1 - θ) * t ^ (θ - 1) = 1 := by
        rw [← Real.rpow_add ht0, show (1 - θ) + (θ - 1) = 0 by ring, Real.rpow_zero]
      calc stdExp (α * t ^ θ)
          = (c⁻¹ * c) * ((t ^ (1 - θ) * t ^ (θ - 1) : ℝ) : ℂ) * stdExp (α * t ^ θ) := by
            rw [inv_mul_cancel₀ hc, hmul_pow, Complex.ofReal_one, one_mul, one_mul]
        _ = (c⁻¹ * ((t ^ (1 - θ) : ℝ) : ℂ)) *
              ((c * ((t ^ (θ - 1) : ℝ) : ℂ)) * stdExp (α * t ^ θ)) := by
            push_cast; ring
    rw [hcongr]
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (hu'_cont.intervalIntegrable_of_Icc hTP.le) (hv'_cont.intervalIntegrable_of_Icc hTP.le)
  have hP0 : 0 < P := hT.trans hTP
  have hb1 : ‖u P * v P‖ ≤ ‖c‖⁻¹ * T ^ (1 - θ) := by
    dsimp only [u, v]
    rw [norm_mul, norm_stdExp, mul_one, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hP0.le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hT hTP.le (by linarith)) (inv_nonneg.mpr (norm_nonneg _))
  have hb2 : ‖u T * v T‖ ≤ ‖c‖⁻¹ * T ^ (1 - θ) := by
    dsimp only [u, v]
    rw [norm_mul, norm_stdExp, mul_one, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hT.le _)]
  have hb3 : ‖∫ t in T..P, u' t * v t‖ ≤ ‖c‖⁻¹ * T ^ (1 - θ) := by
    have hnorm_le : ‖∫ t in T..P, u' t * v t‖ ≤ ∫ t in T..P, ‖u' t * v t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hTP.le
    have hcongr_norm : ∫ t in T..P, ‖u' t * v t‖ =
        ‖c‖⁻¹ * ∫ t in T..P, (θ - 1) * t ^ (-θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hTP.le] at ht
      have ht0 : 0 < t := hT.trans_le ht.1
      dsimp only [u', v]
      rw [norm_mul, norm_stdExp, mul_one, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _),
        abs_of_nonpos (by linarith : 1 - θ ≤ 0), neg_sub]
    have hftc : ∫ t in T..P, (θ - 1) * t ^ (-θ) = T ^ (1 - θ) - P ^ (1 - θ) := by
      have hder : ∀ t ∈ Set.uIcc T P,
          HasDerivAt (fun x : ℝ ↦ -x ^ (1 - θ)) ((θ - 1) * t ^ (-θ)) t := by
        intro t ht
        rw [Set.uIcc_of_le hTP.le] at ht
        have ht0 : 0 < t := hT.trans_le ht.1
        refine (Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl ht0.ne')).neg.congr_deriv ?_
        rw [show (1 - θ) - 1 = -θ by ring]; ring
      have hint_rpow : ContinuousOn (fun t : ℝ ↦ (θ - 1) * t ^ (-θ)) (Set.Icc T P) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
          Or.inl (hT.trans_le ht.1).ne')
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hint_rpow.intervalIntegrable_of_Icc hTP.le)]
      ring
    rw [hcongr_norm, hftc] at hnorm_le
    refine hnorm_le.trans ?_
    have hPpow : 0 ≤ P ^ (1 - θ) := Real.rpow_nonneg hP0.le _
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (norm_nonneg _))
  rw [huv, ← hcnorm]
  calc ‖u P * v P - u T * v T - ∫ t in T..P, u' t * v t‖
      ≤ ‖u P * v P - u T * v T‖ + ‖∫ t in T..P, u' t * v t‖ := norm_sub_le _ _
    _ ≤ ‖u P * v P‖ + ‖u T * v T‖ + ‖∫ t in T..P, u' t * v t‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ 3 * ‖c‖⁻¹ * T ^ (1 - θ) := by linarith

/-- **Oscillatory integral decay**: for `θ > 1`, there exists `C > 0` such that for all `P ≥ 0`
and all `α ≠ 0`, `‖realOscIntegral θ P α‖ ≤ C * |α| ^ (-θ⁻¹)`. -/
theorem norm_realOscIntegral_le_of_ne_zero {θ : ℝ} (hθ : 1 < θ) :
    ∃ C > 0, ∀ P : ℝ, 0 ≤ P → ∀ α : ℝ, α ≠ 0 →
      ‖realOscIntegral θ P α‖ ≤ C * |α| ^ (-θ⁻¹) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  refine ⟨1 + 3 / (2 * Real.pi * θ), by positivity, fun P hP α hα ↦ ?_⟩
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  set T : ℝ := |α| ^ (-θ⁻¹)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hα_pos _
  rcases le_or_gt P T with hPT | hTP
  · calc ‖realOscIntegral θ P α‖
        ≤ P := norm_realOscIntegral_le hP α
      _ ≤ T := hPT
      _ ≤ (1 + 3 / (2 * Real.pi * θ)) * T := by
          have h1 : (1 : ℝ) ≤ 1 + 3 / (2 * Real.pi * θ) := le_add_of_nonneg_right (by positivity)
          exact le_mul_of_one_le_left hT_pos.le h1
  · have hsplit : realOscIntegral θ P α =
        (∫ t in (0 : ℝ)..T, stdExp (α * t ^ θ)) + ∫ t in T..P, stdExp (α * t ^ θ) := by
      rw [realOscIntegral_def]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_stdExp_rpow θ α 0 T)
        (intervalIntegrable_stdExp_rpow θ α T P)).symm
    have hhead : ‖∫ t in (0 : ℝ)..T, stdExp (α * t ^ θ)‖ ≤ T := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
        (f := fun t ↦ stdExp (α * t ^ θ)) (C := (1 : ℝ)) fun t _ ↦ (norm_stdExp _).le
      simpa [abs_of_pos hT_pos] using h
    have htail := norm_realOscIntegral_tail_le hθ hT_pos hTP hα
    have hpow_simp : |α|⁻¹ * T ^ (1 - θ) = |α| ^ (-θ⁻¹) := by
      dsimp only [T]
      rw [← Real.rpow_mul hα_pos.le, ← Real.rpow_neg_one |α|, ← Real.rpow_add hα_pos]
      congr 1
      field_simp [hθ0.ne']
      ring
    have htail' : 3 * (2 * Real.pi * |α| * θ)⁻¹ * T ^ (1 - θ) =
        (3 / (2 * Real.pi * θ)) * |α| ^ (-θ⁻¹) := by
      calc 3 * (2 * Real.pi * |α| * θ)⁻¹ * T ^ (1 - θ)
          = (3 / (2 * Real.pi * θ)) * (|α|⁻¹ * T ^ (1 - θ)) := by
            field_simp [Real.pi_ne_zero, hα_pos.ne', hθ0.ne']
        _ = (3 / (2 * Real.pi * θ)) * |α| ^ (-θ⁻¹) := by rw [hpow_simp]
    rw [hsplit]
    calc ‖(∫ t in (0 : ℝ)..T, stdExp (α * t ^ θ)) + ∫ t in T..P, stdExp (α * t ^ θ)‖
        ≤ ‖∫ t in (0 : ℝ)..T, stdExp (α * t ^ θ)‖ + ‖∫ t in T..P, stdExp (α * t ^ θ)‖ :=
          norm_add_le _ _
      _ ≤ T + 3 * (2 * Real.pi * |α| * θ)⁻¹ * T ^ (1 - θ) := add_le_add hhead htail
      _ = (1 + 3 / (2 * Real.pi * θ)) * |α| ^ (-θ⁻¹) := by
          rw [htail']; dsimp only [T]; ring

/-- For `θ > 1`, `s > θ`, and `P ≥ 0`, `α ↦ realOscIntegral θ P α ^ s` is integrable on `ℝ`. -/
theorem integrable_realOscIntegral_pow {θ : ℝ} (hθ : 1 < θ) {s : ℕ} (hs : θ < (s : ℝ))
    {P : ℝ} (hP : 0 ≤ P) : Integrable (fun α : ℝ ↦ realOscIntegral θ P α ^ s) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  obtain ⟨C, hC, hdecay⟩ := norm_realOscIntegral_le_of_ne_zero hθ
  let q : ℝ := (s : ℝ) / (2 * θ)
  have hq : 1 / 2 < q := by
    dsimp only [q]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  let M : ℝ := (max P C) ^ s * (2 : ℝ) ^ q
  have hdom : Integrable (fun α : ℝ ↦ M * (1 + α ^ 2) ^ (-q)) :=
    (TauCeti.integrable_one_add_sq_rpow hq).const_mul M
  refine hdom.mono' ((continuous_realOscIntegral θ P).pow s).aestronglyMeasurable
    (.of_forall fun α ↦ ?_)
  rw [norm_pow]
  have hpos_base : 0 < 1 + α ^ 2 := by positivity
  by_cases hα : |α| ≤ 1
  · have h12 : 1 + α ^ 2 ≤ 2 := by nlinarith [sq_abs α, abs_nonneg α]
    have hpow2 : (2 : ℝ) ^ (-q) ≤ (1 + α ^ 2) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hpos_base h12 (by linarith)
    have h1 : 1 ≤ (2 : ℝ) ^ q * (1 + α ^ 2) ^ (-q) := by
      have hinv : (2 : ℝ) ^ q * (2 : ℝ) ^ (-q) = 1 := by
        rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
      calc (1 : ℝ) = (2 : ℝ) ^ q * (2 : ℝ) ^ (-q) := hinv.symm
        _ ≤ (2 : ℝ) ^ q * (1 + α ^ 2) ^ (-q) :=
            mul_le_mul_of_nonneg_left hpow2 (by positivity)
    calc ‖realOscIntegral θ P α‖ ^ s
        ≤ P ^ s := pow_le_pow_left₀ (norm_nonneg _) (norm_realOscIntegral_le hP α) s
      _ ≤ (max P C) ^ s := pow_le_pow_left₀ hP (le_max_left P C) s
      _ ≤ (max P C) ^ s * ((2 : ℝ) ^ q * (1 + α ^ 2) ^ (-q)) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = M * (1 + α ^ 2) ^ (-q) := by dsimp only [M]; ring
  · push Not at hα
    have hα_pos : 0 < |α| := zero_lt_one.trans hα
    have hα_ne : α ≠ 0 := abs_pos.mp hα_pos
    have h12 : 1 + α ^ 2 ≤ 2 * α ^ 2 := by nlinarith [sq_abs α]
    have hpow2 : (2 * α ^ 2) ^ (-q) ≤ (1 + α ^ 2) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hpos_base h12 (by linarith)
    have h2q : (2 : ℝ) ^ q * (2 * α ^ 2) ^ (-q) = |α| ^ (-(s : ℝ) / θ) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg α), ← sq_abs α,
        ← Real.rpow_natCast |α| 2, ← Real.rpow_mul hα_pos.le, ← mul_assoc,
        ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      congr 1; dsimp only [q]; push_cast; ring
    have hrpow_s : (|α| ^ (-θ⁻¹)) ^ s = |α| ^ (-(s : ℝ) / θ) := by
      rw [← Real.rpow_natCast (|α| ^ (-θ⁻¹)) s, ← Real.rpow_mul hα_pos.le]
      congr 1; ring
    have hbd_α : (|α| ^ (-θ⁻¹)) ^ s ≤ (2 : ℝ) ^ q * (1 + α ^ 2) ^ (-q) := by
      rw [hrpow_s, ← h2q]
      exact mul_le_mul_of_nonneg_left hpow2 (by positivity)
    calc ‖realOscIntegral θ P α‖ ^ s
        ≤ (C * |α| ^ (-θ⁻¹)) ^ s :=
          pow_le_pow_left₀ (norm_nonneg _) (hdecay P hP α hα_ne) s
      _ = C ^ s * (|α| ^ (-θ⁻¹)) ^ s := mul_pow _ _ _
      _ ≤ (max P C) ^ s * ((2 : ℝ) ^ q * (1 + α ^ 2) ^ (-q)) :=
          mul_le_mul (pow_le_pow_left₀ hC.le (le_max_right P C) s) hbd_α
            (by positivity) (by positivity)
      _ = M * (1 + α ^ 2) ^ (-q) := by dsimp only [M]; ring

/-- Quantitative tail estimate for `‖realOscIntegral θ P α‖ ^ s` outside `[-δ, δ]` when `θ > 1`,
`s > θ`, `P ≥ 0`, and `δ > 0`. -/
theorem setIntegral_compl_Icc_norm_realOscIntegral_pow_le {θ : ℝ} (hθ : 1 < θ)
    {s : ℕ} (hs : θ < (s : ℝ)) :
    ∃ K > 0, ∀ P : ℝ, 0 ≤ P → ∀ δ : ℝ, 0 < δ →
      ∫ α in (Set.Icc (-δ) δ)ᶜ, ‖realOscIntegral θ P α‖ ^ s ≤ K * δ ^ (1 - (s : ℝ) / θ) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hlt_neg1 : -(s : ℝ) / θ < -1 := by
    rw [div_lt_iff₀ hθ0]; linarith
  have hexp_pos : 0 < (s : ℝ) / θ - 1 := by
    rw [sub_pos, lt_div_iff₀ hθ0]; linarith
  obtain ⟨C, hC, hdecay⟩ := norm_realOscIntegral_le_of_ne_zero hθ
  refine ⟨2 * C ^ s / ((s : ℝ) / θ - 1), by positivity, fun P hP δ hδ ↦ ?_⟩
  have hcompl : (Set.Icc (-δ) δ)ᶜ = Set.Iio (-δ) ∪ Set.Ioi δ := by
    ext α
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      rcases lt_or_ge α (-δ) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (lt_of_not_ge fun h2 ↦ h ⟨h1, h2⟩)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hint_pos : IntegrableOn (fun α : ℝ ↦ ‖realOscIntegral θ P α‖ ^ s) (Set.Ioi δ) := by
    have hi := (integrable_realOscIntegral_pow hθ hs hP).norm.integrableOn (s := Set.Ioi δ)
    refine hi.congr_fun (fun α _ ↦ by simp) measurableSet_Ioi
  have hint_neg : IntegrableOn (fun α : ℝ ↦ ‖realOscIntegral θ P α‖ ^ s) (Set.Iio (-δ)) := by
    have hi := (integrable_realOscIntegral_pow hθ hs hP).norm.integrableOn (s := Set.Iio (-δ))
    refine hi.congr_fun (fun α _ ↦ by simp) measurableSet_Iio
  have hIoi : ∫ α in Set.Ioi δ, ‖realOscIntegral θ P α‖ ^ s ≤
      C ^ s * (δ ^ (1 - (s : ℝ) / θ) / ((s : ℝ) / θ - 1)) := by
    have hdom : IntegrableOn (fun α : ℝ ↦ C ^ s * α ^ (-(s : ℝ) / θ)) (Set.Ioi δ) :=
      (integrableOn_Ioi_rpow_of_lt hlt_neg1 hδ).const_mul _
    have hmono := setIntegral_mono_on hint_pos hdom measurableSet_Ioi fun α hα ↦ ?_
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt_neg1 hδ] at hmono
      refine hmono.trans_eq ?_
      congr 1
      rw [neg_div, ← div_neg]
      congr 2 <;> ring
    · have hα_pos : 0 < α := hδ.trans hα
      calc ‖realOscIntegral θ P α‖ ^ s
          ≤ (C * |α| ^ (-θ⁻¹)) ^ s :=
            pow_le_pow_left₀ (norm_nonneg _) (hdecay P hP α hα_pos.ne') s
        _ = C ^ s * α ^ (-(s : ℝ) / θ) := by
            rw [mul_pow, abs_of_pos hα_pos, ← Real.rpow_natCast (α ^ (-θ⁻¹)) s,
              ← Real.rpow_mul hα_pos.le]
            congr 2; ring
  have hIio : ∫ α in Set.Iio (-δ), ‖realOscIntegral θ P α‖ ^ s ≤
      C ^ s * (δ ^ (1 - (s : ℝ) / θ) / ((s : ℝ) / θ - 1)) := by
    have hcomp_neg : ∫ α in Set.Iio (-δ), ‖realOscIntegral θ P α‖ ^ s =
        ∫ α in Set.Ioi δ, ‖realOscIntegral θ P α‖ ^ s := by
      have hsym : ∀ α : ℝ, ‖realOscIntegral θ P (-α)‖ ^ s = ‖realOscIntegral θ P α‖ ^ s :=
        fun α ↦ by rw [realOscIntegral_neg, norm_star]
      rw [setIntegral_congr_set Iio_ae_eq_Iic,
        ← integral_comp_neg_Ioi (f := fun α : ℝ ↦ ‖realOscIntegral θ P α‖ ^ s)]
      refine setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ hsym α
    rw [hcomp_neg]
    exact hIoi
  rw [hcompl, setIntegral_union (Set.disjoint_left.mpr fun α h1 h2 ↦ by
    have : α < -δ := h1; have : δ < α := h2; linarith) measurableSet_Ioi hint_neg hint_pos]
  calc (∫ α in Set.Iio (-δ), ‖realOscIntegral θ P α‖ ^ s) +
        ∫ α in Set.Ioi δ, ‖realOscIntegral θ P α‖ ^ s
      ≤ C ^ s * (δ ^ (1 - (s : ℝ) / θ) / ((s : ℝ) / θ - 1)) +
          C ^ s * (δ ^ (1 - (s : ℝ) / θ) / ((s : ℝ) / θ - 1)) := add_le_add hIio hIoi
    _ = 2 * C ^ s / ((s : ℝ) / θ - 1) * δ ^ (1 - (s : ℝ) / θ) := by ring

/-! ### 3. Real power density and s-fold convolution -/

/-- Truncated real-power pushforward density
`u ↦ θ⁻¹ * u ^ (θ⁻¹ - 1)` supported on `(0, P ^ θ)`. -/
noncomputable def rpowTruncDens (θ P u : ℝ) : ℝ :=
  if 0 < u ∧ u < P ^ θ then θ⁻¹ * u ^ (θ⁻¹ - 1) else 0

theorem rpowTruncDens_def (θ P u : ℝ) :
    rpowTruncDens θ P u = if 0 < u ∧ u < P ^ θ then θ⁻¹ * u ^ (θ⁻¹ - 1) else 0 := rfl

@[simp, grind =]
theorem rpowTruncDens_of_nonpos (θ P : ℝ) {u : ℝ} (hu : u ≤ 0) :
    rpowTruncDens θ P u = 0 := by
  rw [rpowTruncDens_def]; split_ifs with h
  · exact absurd h.1 hu.not_gt
  · rfl

@[simp, grind =]
theorem rpowTruncDens_zero_mid (θ : ℝ) (hθ : θ ≠ 0) (u : ℝ) :
    rpowTruncDens θ 0 u = 0 := by
  rw [rpowTruncDens_def, Real.zero_rpow hθ]; split_ifs with h
  · exact absurd h.1 (not_lt.mpr h.2.le)
  · rfl

/-- Nonnegativity of `Papers.«arxiv-2608.18356».rpowTruncDens` for `0 ≤ θ`. -/
theorem rpowTruncDens_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (P u : ℝ) :
    0 ≤ rpowTruncDens θ P u := by
  rw [rpowTruncDens_def]
  split_ifs with h
  · exact mul_nonneg (inv_nonneg.mpr hθ) (Real.rpow_nonneg h.1.le _)
  · exact le_rfl

/-- Full half-line real-power pushforward density
`u ↦ θ⁻¹ * u ^ (θ⁻¹ - 1)` supported on `(0, ∞)`. -/
noncomputable def rpowFullDens (θ u : ℝ) : ℝ :=
  if 0 < u then θ⁻¹ * u ^ (θ⁻¹ - 1) else 0

theorem rpowFullDens_def (θ u : ℝ) :
    rpowFullDens θ u = if 0 < u then θ⁻¹ * u ^ (θ⁻¹ - 1) else 0 := rfl

@[simp, grind =]
theorem rpowFullDens_of_nonpos (θ : ℝ) {u : ℝ} (hu : u ≤ 0) :
    rpowFullDens θ u = 0 := by
  rw [rpowFullDens_def]; split_ifs with h
  · exact absurd h hu.not_gt
  · rfl

/-- Nonnegativity of `Papers.«arxiv-2608.18356».rpowFullDens` for `0 ≤ θ`. -/
theorem rpowFullDens_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (u : ℝ) :
    0 ≤ rpowFullDens θ u := by
  rw [rpowFullDens_def]
  split_ifs with h
  · exact mul_nonneg (inv_nonneg.mpr hθ) (Real.rpow_nonneg h.le _)
  · exact le_rfl

/-- Agreement of the truncated and full real-power densities when `u < P ^ θ`. -/
theorem rpowTruncDens_eq_rpowFullDens_of_lt {θ P u : ℝ} (hu : u < P ^ θ) :
    rpowTruncDens θ P u = rpowFullDens θ u := by
  rw [rpowTruncDens_def, rpowFullDens_def]
  by_cases hu0 : 0 < u <;> simp [hu0, hu]

private lemma rpowTruncDens_eq_indicator (θ P : ℝ) :
    rpowTruncDens θ P = (Set.Ioo 0 (P ^ θ)).indicator (fun u ↦ θ⁻¹ * u ^ (θ⁻¹ - 1)) := by
  ext u
  rw [rpowTruncDens_def, Set.indicator_apply]
  rfl

/-- Integrability of `Papers.«arxiv-2608.18356».rpowTruncDens θ P` on `ℝ` for `0 < θ` and `0 ≤ P`.
-/
theorem integrable_rpowTruncDens {θ P : ℝ} (hθ : 0 < θ) (hP : 0 ≤ P) :
    Integrable (rpowTruncDens θ P) := by
  rw [rpowTruncDens_eq_indicator, integrable_indicator_iff measurableSet_Ioo]
  rcases hP.eq_or_lt with rfl | hP_pos
  · rw [Real.zero_rpow hθ.ne', Set.Ioo_self]
    exact integrableOn_empty
  · have hPθ : 0 < P ^ θ := Real.rpow_pos_of_pos hP_pos θ
    have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (θ⁻¹ - 1)) (Set.Ioo 0 (P ^ θ)) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hPθ).2 (by linarith [inv_pos.mpr hθ])
    exact hrpow.const_mul θ⁻¹

/-- `s`-fold convolution of the truncated real-power density `rpowTruncDens θ P`. -/
noncomputable def rpowTruncConv (θ P : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => rpowTruncDens θ P
  | s + 2 => rpowTruncConv θ P (s + 1) ⋆[ContinuousLinearMap.mul ℝ ℝ] rpowTruncDens θ P

@[simp, grind =]
theorem rpowTruncConv_zero (θ P u : ℝ) : rpowTruncConv θ P 0 u = 0 := rfl

@[simp, grind =]
theorem rpowTruncConv_one (θ P u : ℝ) : rpowTruncConv θ P 1 u = rpowTruncDens θ P u := rfl

/-- Inductive convolution step for `Papers.«arxiv-2608.18356».rpowTruncConv` when `1 ≤ s`. -/
theorem rpowTruncConv_succ (θ P : ℝ) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    rpowTruncConv θ P (s + 1) u =
      (rpowTruncConv θ P s ⋆[ContinuousLinearMap.mul ℝ ℝ] rpowTruncDens θ P) u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rfl

/-- Nonnegativity of `Papers.«arxiv-2608.18356».rpowTruncConv` for `0 ≤ θ`. -/
theorem rpowTruncConv_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (P : ℝ) (s : ℕ) (u : ℝ) :
    0 ≤ rpowTruncConv θ P s u := by
  induction s generalizing u with
  | zero => exact le_rfl
  | succ s ih =>
    rcases s with _ | k
    · exact rpowTruncDens_nonneg hθ P u
    · rw [rpowTruncConv_succ θ P (Nat.succ_pos k), convolution_mul]
      exact integral_nonneg fun v ↦ mul_nonneg (ih v) (rpowTruncDens_nonneg hθ P (u - v))

/-- Vanishing of `Papers.«arxiv-2608.18356».rpowTruncConv` on `(-∞, 0]`. -/
theorem rpowTruncConv_eq_zero_of_nonpos (θ P : ℝ) (s : ℕ) {u : ℝ} (hu : u ≤ 0) :
    rpowTruncConv θ P s u = 0 := by
  induction s generalizing u with
  | zero => rfl
  | succ s ih =>
    rcases s with _ | k
    · exact rpowTruncDens_of_nonpos θ P hu
    · rw [rpowTruncConv_succ θ P (Nat.succ_pos k), convolution_mul]
      refine integral_eq_zero_of_ae (.of_forall fun v ↦ ?_)
      change rpowTruncConv θ P (k + 1) v * rpowTruncDens θ P (u - v) = 0
      rcases le_or_gt v 0 with hv | hv
      · rw [ih hv, zero_mul]
      · rw [rpowTruncDens_of_nonpos θ P (by linarith), mul_zero]

/-- Integrability of `Papers.«arxiv-2608.18356».rpowTruncConv θ P s` on `ℝ` for `0 < θ` and
`0 ≤ P`. -/
theorem integrable_rpowTruncConv {θ P : ℝ} (hθ : 0 < θ) (hP : 0 ≤ P) (s : ℕ) :
    Integrable (rpowTruncConv θ P s) := by
  induction s with
  | zero => exact integrable_zero ℝ ℝ volume
  | succ s ih =>
    rcases s with _ | k
    · exact integrable_rpowTruncDens hθ hP
    · rw [show rpowTruncConv θ P (k + 1 + 1) =
          rpowTruncConv θ P (k + 1) ⋆[ContinuousLinearMap.mul ℝ ℝ] rpowTruncDens θ P from
        funext (rpowTruncConv_succ θ P (Nat.succ_pos k))]
      exact ih.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (integrable_rpowTruncDens hθ hP)

private lemma expectedFloorWaringConst_one {θ : ℝ} (hθ : 0 < θ) :
    expectedFloorWaringConst 1 θ = θ⁻¹ := by
  rw [expectedFloorWaringConst_def, Nat.cast_one, pow_one, one_div]
  have hθinv : θ⁻¹ ≠ 0 := (inv_pos.mpr hθ).ne'
  rw [add_comm 1 θ⁻¹, Real.Gamma_add_one hθinv]
  have hg : Real.Gamma θ⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hθ)).ne'
  field_simp [hg]

private lemma expectedFloorWaringConst_succ_eq {θ : ℝ} (hθ : 0 < θ) {s : ℕ} (hs : 1 ≤ s) :
    expectedFloorWaringConst s θ * θ⁻¹ * ProbabilityTheory.beta ((s : ℝ) / θ) θ⁻¹ =
      expectedFloorWaringConst (s + 1) θ := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hsθ : 0 < (s : ℝ) / θ := div_pos hs0 hθ
  have hg_sθ : Real.Gamma ((s : ℝ) / θ) ≠ 0 := (Real.Gamma_pos_of_pos hsθ).ne'
  have hg_θinv : Real.Gamma θ⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos hθinv).ne'
  have hGamma1 : θ⁻¹ * Real.Gamma θ⁻¹ = Real.Gamma (1 + θ⁻¹) := by
    rw [add_comm 1 θ⁻¹, Real.Gamma_add_one hθinv.ne']
  have hadd : (s : ℝ) / θ + θ⁻¹ = ((s + 1 : ℕ) : ℝ) / θ := by
    push_cast; ring
  rw [expectedFloorWaringConst_def, expectedFloorWaringConst_def, ProbabilityTheory.beta, hadd]
  calc (Real.Gamma (1 + θ⁻¹) ^ s / Real.Gamma ((s : ℝ) / θ)) * θ⁻¹ *
        (Real.Gamma ((s : ℝ) / θ) * Real.Gamma θ⁻¹ / Real.Gamma (((s + 1 : ℕ) : ℝ) / θ))
      = Real.Gamma (1 + θ⁻¹) ^ s * (θ⁻¹ * Real.Gamma θ⁻¹) / Real.Gamma (((s + 1 : ℕ) : ℝ) / θ) := by
        field_simp [hg_sθ]
    _ = Real.Gamma (1 + θ⁻¹) ^ (s + 1) / Real.Gamma (((s + 1 : ℕ) : ℝ) / θ) := by
        rw [hGamma1, pow_succ]

/-- **Dirichlet Beta convolution evaluation**: for `0 < θ`, `1 ≤ s`, and `0 < u < P ^ θ`, the
`s`-fold convolution `rpowTruncConv θ P s u` equals
`expectedFloorWaringConst s θ * u ^ ((s : ℝ) / θ - 1)`. -/
theorem rpowTruncConv_eq_expectedFloorWaringConst_mul {θ P : ℝ} (hθ : 0 < θ)
    {s : ℕ} (hs : 1 ≤ s) {u : ℝ} (hu₀ : 0 < u) (huP : u < P ^ θ) :
    rpowTruncConv θ P s u = expectedFloorWaringConst s θ * u ^ ((s : ℝ) / θ - 1) := by
  induction s, hs using Nat.le_induction generalizing u with
  | base =>
    rw [rpowTruncConv_one, rpowTruncDens_def]
    split_ifs with h
    · rw [expectedFloorWaringConst_one hθ, Nat.cast_one, one_div]
    · exact absurd ⟨hu₀, huP⟩ h
  | succ s hs ih =>
    rw [rpowTruncConv_succ θ P hs, convolution_mul]
    have hcongr : (fun v : ℝ ↦ rpowTruncConv θ P s v * rpowTruncDens θ P (u - v)) =
        (Set.Ioo 0 u).indicator (fun v : ℝ ↦
          expectedFloorWaringConst s θ * θ⁻¹ * (v ^ ((s : ℝ) / θ - 1) * (u - v) ^ (θ⁻¹ - 1))) := by
      ext v
      rw [Set.indicator_apply]
      split_ifs with hv
      · have hvP : v < P ^ θ := hv.2.trans huP
        have huv0 : 0 < u - v := sub_pos.mpr hv.2
        have huvP : u - v < P ^ θ := by linarith [hv.1]
        rw [ih hv.1 hvP, rpowTruncDens_def]
        split_ifs with h'
        · ring
        · exact absurd ⟨huv0, huvP⟩ h'
      · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hv
        rcases hv with hv0 | huv
        · rw [rpowTruncConv_eq_zero_of_nonpos θ P s hv0, zero_mul]
        · rw [rpowTruncDens_of_nonpos θ P (sub_nonpos.mpr huv), mul_zero]
    rw [hcongr]
    have hcomp : (fun t : ℝ ↦ (Set.Ioo 0 u).indicator (fun v : ℝ ↦
          expectedFloorWaringConst s θ * θ⁻¹ * (v ^ ((s : ℝ) / θ - 1) * (u - v) ^ (θ⁻¹ - 1)))
          (u * t)) =
        fun t : ℝ ↦ expectedFloorWaringConst s θ * θ⁻¹ * u ^ (((s : ℝ) / θ - 1) + (θ⁻¹ - 1)) *
          (Set.Ioo (0 : ℝ) 1).indicator
            (fun t : ℝ ↦ t ^ ((s : ℝ) / θ - 1) * (1 - t) ^ (θ⁻¹ - 1)) t := by
      ext t
      have hmem : u * t ∈ Set.Ioo 0 u ↔ t ∈ Set.Ioo (0 : ℝ) 1 := by
        simp only [Set.mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(mul_pos_iff_of_pos_left hu₀).mp h1, by by_contra! h; nlinarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨mul_pos hu₀ h1, by nlinarith⟩⟩
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]
        have hmul1 : (u * t) ^ ((s : ℝ) / θ - 1) = u ^ ((s : ℝ) / θ - 1) * t ^ ((s : ℝ) / θ - 1) :=
          Real.mul_rpow hu₀.le ht.1.le
        have hmul2 : (u - u * t) ^ (θ⁻¹ - 1) = u ^ (θ⁻¹ - 1) * (1 - t) ^ (θ⁻¹ - 1) := by
          rw [show u - u * t = u * (1 - t) by ring, Real.mul_rpow hu₀.le (sub_nonneg.mpr ht.2.le)]
        rw [hmul1, hmul2, Real.rpow_add hu₀]
        ring
      · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht, mul_zero]
    have hsub := Measure.integral_comp_mul_left (fun v : ℝ ↦ (Set.Ioo 0 u).indicator
      (fun v : ℝ ↦ expectedFloorWaringConst s θ * θ⁻¹ *
        (v ^ ((s : ℝ) / θ - 1) * (u - v) ^ (θ⁻¹ - 1))) v) u
    rw [abs_inv, abs_of_pos hu₀, smul_eq_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ hu₀.ne'] at hsub
    change (∫ v : ℝ, (Set.Ioo 0 u).indicator (fun v : ℝ ↦ expectedFloorWaringConst s θ * θ⁻¹ *
      (v ^ ((s : ℝ) / θ - 1) * (u - v) ^ (θ⁻¹ - 1))) v) = _
    rw [hsub, hcomp, integral_const_mul,
      integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (div_pos (by exact_mod_cast hs) hθ) (inv_pos.mpr hθ)]
    have hpow_u : u * u ^ (((s : ℝ) / θ - 1) + (θ⁻¹ - 1)) = u ^ (((s + 1 : ℕ) : ℝ) / θ - 1) := by
      nth_rw 1 [← Real.rpow_one u]
      rw [← Real.rpow_add hu₀]
      congr 1; push_cast; ring
    calc u * (expectedFloorWaringConst s θ * θ⁻¹ * u ^ (((s : ℝ) / θ - 1) + (θ⁻¹ - 1)) *
          ProbabilityTheory.beta ((s : ℝ) / θ) θ⁻¹)
        = (expectedFloorWaringConst s θ * θ⁻¹ * ProbabilityTheory.beta ((s : ℝ) / θ) θ⁻¹) *
            (u * u ^ (((s : ℝ) / θ - 1) + (θ⁻¹ - 1))) := by ring
      _ = expectedFloorWaringConst (s + 1) θ * u ^ (((s + 1 : ℕ) : ℝ) / θ - 1) := by
          rw [expectedFloorWaringConst_succ_eq hθ hs, hpow_u]

/-! ### 4. Fourier transforms, Fourier inversion, and singular integral limits -/

private lemma fourierInv_eq_integral_stdExp (g : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ g x = ∫ ξ : ℝ, stdExp (x * ξ) * g ξ := by
  rw [Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Circle.smul_def, RCLike.inner_apply, conj_trivial, stdExp_def, Real.fourierChar_apply,
    smul_eq_mul]
  congr 2; push_cast; ring

private lemma fourier_eq_integral_stdExp (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x : ℝ, stdExp (-x * ξ) * f x := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Circle.smul_def, RCLike.inner_apply, conj_trivial, stdExp_def, Real.fourierChar_apply,
    smul_eq_mul]
  congr 2; push_cast; ring

private lemma image_rpow_Ioo_zero {θ P : ℝ} (hθ : 0 < θ) (hP : 0 < P) :
    (fun t : ℝ ↦ t ^ θ) '' Set.Ioo 0 P = Set.Ioo 0 (P ^ θ) := by
  ext u
  refine ⟨?_, fun hu ↦ ⟨u ^ θ⁻¹, ⟨Real.rpow_pos_of_pos hu.1 _, ?_⟩,
    Real.rpow_inv_rpow hu.1.le hθ.ne'⟩⟩
  · rintro ⟨t, ⟨ht0, htP⟩, rfl⟩
    exact ⟨Real.rpow_pos_of_pos ht0 θ, Real.rpow_lt_rpow ht0.le htP hθ⟩
  · calc u ^ θ⁻¹ < (P ^ θ) ^ θ⁻¹ := Real.rpow_lt_rpow hu.1.le hu.2 (inv_pos.mpr hθ)
      _ = P := Real.rpow_rpow_inv hP.le hθ.ne'

/-- The inverse Fourier transform of `rpowTruncDens θ P` equals `realOscIntegral θ P` for
`0 < θ` and `0 ≤ P`. -/
theorem fourierInv_rpowTruncDens {θ P : ℝ} (hθ : 0 < θ) (hP : 0 ≤ P) (α : ℝ) :
    𝓕⁻ (fun u ↦ (rpowTruncDens θ P u : ℂ)) α = realOscIntegral θ P α := by
  rcases hP.eq_or_lt with rfl | hP_pos
  · simp [fourierInv_eq_integral_stdExp, rpowTruncDens_zero_mid θ hθ.ne']
  · have hsub :
        (fun u : ℝ ↦ stdExp (u * α) * (rpowTruncDens θ P u : ℂ)) =
        (Set.Ioo 0 (P ^ θ)).indicator
          (fun u : ℝ ↦ stdExp (u * α) * ((θ⁻¹ * u ^ (θ⁻¹ - 1) : ℝ) : ℂ)) := by
      ext u
      by_cases hu : u ∈ Set.Ioo 0 (P ^ θ)
      · rw [Set.indicator_of_mem hu, rpowTruncDens_def]
        split_ifs with h
        · rfl
        · exact absurd (Set.mem_Ioo.mp hu) h
      · rw [Set.indicator_of_notMem hu, rpowTruncDens_def]
        split_ifs with h
        · exact absurd (Set.mem_Ioo.mpr h) hu
        · simp
    rw [fourierInv_eq_integral_stdExp]
    have hmul_comm : (fun u : ℝ ↦ stdExp (α * u) * (rpowTruncDens θ P u : ℂ)) =
        fun u : ℝ ↦ stdExp (u * α) * (rpowTruncDens θ P u : ℂ) := by
      ext u; rw [mul_comm α u]
    rw [hmul_comm, hsub, integral_indicator measurableSet_Ioo,
      ← image_rpow_Ioo_zero hθ hP_pos]
    have hch := integral_image_eq_integral_abs_deriv_smul
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) P))
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt)
      ((Real.rpow_left_injOn hθ.ne').mono fun _ ht ↦ ht.1.le)
      (fun u : ℝ ↦ stdExp (u * α) * ((θ⁻¹ * u ^ (θ⁻¹ - 1) : ℝ) : ℂ))
    rw [hch]
    have hcongr : ∫ t in Set.Ioo 0 P, |θ * t ^ (θ - 1)| •
          (stdExp (t ^ θ * α) * ((θ⁻¹ * (t ^ θ) ^ (θ⁻¹ - 1) : ℝ) : ℂ)) =
        ∫ t in Set.Ioo 0 P, stdExp (α * t ^ θ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1
      rw [Complex.real_smul, abs_of_pos (mul_pos hθ (Real.rpow_pos_of_pos ht0 _)),
        mul_comm (t ^ θ) α, ← Real.rpow_mul ht0.le,
        show θ * (θ⁻¹ - 1) = 1 - θ by field_simp [hθ.ne']]
      have hfac : θ * t ^ (θ - 1) * (θ⁻¹ * t ^ (1 - θ)) = 1 := by
        calc θ * t ^ (θ - 1) * (θ⁻¹ * t ^ (1 - θ))
            = (θ * θ⁻¹) * (t ^ (θ - 1) * t ^ (1 - θ)) := by ring
          _ = 1 * t ^ ((θ - 1) + (1 - θ)) := by
              rw [mul_inv_cancel₀ hθ.ne', ← Real.rpow_add ht0]
          _ = 1 := by simp
      calc ((θ * t ^ (θ - 1) : ℝ) : ℂ) *
            (stdExp (α * t ^ θ) * ((θ⁻¹ * t ^ (1 - θ) : ℝ) : ℂ))
          = ((θ * t ^ (θ - 1) * (θ⁻¹ * t ^ (1 - θ)) : ℝ) : ℂ) * stdExp (α * t ^ θ) := by
            push_cast; ring
        _ = stdExp (α * t ^ θ) := by rw [hfac, Complex.ofReal_one, one_mul]
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hP,
      realOscIntegral_def]

/-- For `1 ≤ s`, `0 < θ`, and `0 ≤ P`, the inverse Fourier transform of `rpowTruncConv θ P s`
equals `realOscIntegral θ P ^ s`. -/
theorem fourierInv_rpowTruncConv {θ P : ℝ} (hθ : 0 < θ) (hP : 0 ≤ P) {s : ℕ} (hs : 1 ≤ s)
    (α : ℝ) :
    𝓕⁻ (fun u ↦ (rpowTruncConv θ P s u : ℂ)) α = realOscIntegral θ P α ^ s := by
  induction s, hs using Nat.le_induction with
  | base =>
    simp only [pow_one]
    exact fourierInv_rpowTruncDens hθ hP α
  | succ s hs ih =>
    let F₁ : ℝ → ℂ := fun u ↦ (rpowTruncConv θ P s u : ℂ)
    let F₂ : ℝ → ℂ := fun u ↦ (rpowTruncDens θ P u : ℂ)
    have hF₁ : Integrable F₁ := (integrable_rpowTruncConv hθ hP s).ofReal
    have hF₂ : Integrable F₂ := (integrable_rpowTruncDens hθ hP).ofReal
    have hconv : (fun u ↦ (rpowTruncConv θ P (s + 1) u : ℂ)) =
        F₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] F₂ := by
      ext u
      rw [rpowTruncConv_succ θ P hs, convolution_mul, convolution_mul, ← integral_complex_ofReal]
      simp [F₁, F₂]
    rw [hconv, Real.fourierInv_eq_fourier_neg, Real.fourier_mul_convolution_eq hF₁ hF₂ (-α),
      ← Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg, ih,
      fourierInv_rpowTruncDens hθ hP α, pow_succ]

/-- **Fourier inversion for the singular integral**: for `θ > 1`, `s > θ`, `P > 0`, and
`0 < u < P ^ θ`,
$$\int_{\mathbb{R}} I(\alpha; \theta, P)^s e(-\alpha u)\,\mathrm{d}\alpha
  = \frac{\Gamma(1 + \theta^{-1})^s}{\Gamma(s / \theta)}\, u^{s/\theta - 1}.$$ -/
theorem integral_realOscIntegral_pow_mul_stdExp_neg {θ : ℝ} (hθ : 1 < θ)
    {s : ℕ} (hs : θ < (s : ℝ)) {P u : ℝ} (hP : 0 < P) (hu₀ : 0 < u) (huP : u < P ^ θ) :
    ∫ α : ℝ, realOscIntegral θ P α ^ s * stdExp (-α * u) =
      ((expectedFloorWaringConst s θ * u ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) < (s : ℝ) := hθ.trans hs
    exact_mod_cast this.le
  let f : ℝ → ℂ := fun v ↦ (rpowTruncConv θ P s v : ℂ)
  have hf_int : Integrable f := (integrable_rpowTruncConv hθ0 hP.le s).ofReal
  have hFf_eq : 𝓕⁻ f = fun α ↦ realOscIntegral θ P α ^ s :=
    funext (fourierInv_rpowTruncConv hθ0 hP.le hs1)
  have h𝓕f_eq : 𝓕 f = fun α ↦ realOscIntegral θ P (-α) ^ s := by
    ext α; rw [← congrFun hFf_eq (-α), Real.fourierInv_eq_fourier_neg, neg_neg]
  have h𝓕f_int : Integrable (𝓕 f) := by
    rw [h𝓕f_eq]
    exact (integrable_realOscIntegral_pow hθ hs hP.le).comp_neg
  have hf_cont : ContinuousAt f u := by
    have hev : f =ᶠ[𝓝 u] fun v : ℝ ↦
        ((expectedFloorWaringConst s θ * v ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hu₀, huP⟩] with v hv
      exact congrArg Complex.ofReal
        (rpowTruncConv_eq_expectedFloorWaringConst_mul hθ0 hs1 hv.1 hv.2)
    refine ContinuousAt.congr ?_ hev.symm
    exact Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const u ((s : ℝ) / θ - 1) (Or.inl hu₀.ne')))
  have hinv := hf_int.fourier_fourierInv_eq h𝓕f_int hf_cont
  rw [hFf_eq, fourier_eq_integral_stdExp] at hinv
  have heq_lhs : (∫ α : ℝ, stdExp (-α * u) * realOscIntegral θ P α ^ s) =
      ∫ α : ℝ, realOscIntegral θ P α ^ s * stdExp (-α * u) :=
    integral_congr_ae (.of_forall fun α ↦ mul_comm _ _)
  rw [heq_lhs] at hinv
  rw [hinv]
  exact congrArg Complex.ofReal
    (rpowTruncConv_eq_expectedFloorWaringConst_mul hθ0 hs1 hu₀ huP)

/-- **Smoothed Davenport--Heilbronn identity**: for `θ > 1`, `s > θ`, `P ≥ 0`, `a ≥ 0`, `η > 0`,
and `Λ : ℝ`,
$$\int_{\mathbb{R}} I(\alpha; \theta, P)^s e(-\alpha \Lambda)\,
  \widehat{W}_{a,\eta}(\alpha)\,\mathrm{d}\alpha
  = \int_{\mathbb{R}} \rho^{*s}_{\theta, P}(u)\, W_{a,\eta}(u - \Lambda)\,\mathrm{d}u.$$ -/
theorem integral_realOscIntegral_pow_mul_stdExp_neg_trapFourier {θ : ℝ} (hθ : 1 < θ)
    {s : ℕ} (hs : θ < (s : ℝ)) {P : ℝ} (hP : 0 ≤ P) {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η)
    (Λ : ℝ) :
    ∫ α : ℝ, realOscIntegral θ P α ^ s * stdExp (-α * Λ) * (Fourier.trapFourier a η α : ℂ) =
      ∫ u : ℝ, (rpowTruncConv θ P s u : ℂ) * (Fourier.trapWindow a η (u - Λ) : ℂ) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) < (s : ℝ) := hθ.trans hs
    exact_mod_cast this.le
  let f : ℝ → ℂ := fun u ↦ (rpowTruncConv θ P s u : ℂ)
  let g : ℝ → ℂ := fun α ↦ stdExp (α * Λ) * (Fourier.trapFourier a η (-α) : ℂ)
  have hf_int : Integrable f := (integrable_rpowTruncConv hθ0 hP s).ofReal
  have hg_int : Integrable g := by
    have htrap : Integrable (fun α : ℝ ↦ ‖(Fourier.trapFourier a η (-α) : ℂ)‖) :=
      ((Fourier.integrable_trapFourier a hη.ne').comp_neg).ofReal.norm
    have hmeas : AEStronglyMeasurable g volume :=
      ((continuous_stdExp.comp (continuous_id.mul continuous_const)).mul
        (Complex.continuous_ofReal.comp
          ((Fourier.continuous_trapFourier a η).comp continuous_neg))).aestronglyMeasurable
    refine htrap.mono' hmeas (.of_forall fun α ↦ ?_)
    dsimp only [g]
    rw [norm_mul, norm_stdExp, one_mul]
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner
    hf_int hg_int
  have hL : VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) f = 𝓕 f := rfl
  have hR : VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ).flip g = 𝓕 g := by
    ext u; simp [VectorFourier.fourierIntegral, Real.fourier_eq]
  rw [hL, hR] at hflip
  have hFf : ∀ ξ : ℝ, 𝓕 f ξ = realOscIntegral θ P (-ξ) ^ s := fun ξ ↦ by
    rw [← fourierInv_rpowTruncConv hθ0 hP hs1 (-ξ), Real.fourierInv_eq_fourier_neg, neg_neg]
  have hlhs : ∫ α : ℝ, realOscIntegral θ P α ^ s * stdExp (-α * Λ) *
      (Fourier.trapFourier a η α : ℂ) = ∫ α : ℝ, 𝓕 f α • g α := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun α ↦ ?_)
    dsimp only [g]
    rw [hFf, smul_eq_mul, neg_neg, Fourier.trapFourier_neg_right, mul_assoc]
  have hrhs : ∫ u : ℝ, f u • 𝓕 g u =
      ∫ u : ℝ, (rpowTruncConv θ P s u : ℂ) * (Fourier.trapWindow a η (u - Λ) : ℂ) := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have hFg : 𝓕 g u = (Fourier.trapWindow a η (u - Λ) : ℂ) := by
      rw [fourier_eq_integral_stdExp, ← integral_neg_eq_self]
      calc ∫ α : ℝ, stdExp (-(-α) * u) * g (-α)
          = ∫ α : ℝ, stdExp ((u - Λ) * α) * (Fourier.trapFourier a η α : ℂ) := by
            refine integral_congr_ae (.of_forall fun α ↦ ?_)
            dsimp only [g]
            rw [neg_neg, ← mul_assoc, ← stdExp_add]
            congr 2; ring
        _ = (Fourier.trapWindow a η (u - Λ) : ℂ) :=
            Fourier.integral_stdExp_mul_trapFourier ha hη (u - Λ)
    dsimp only
    rw [smul_eq_mul, hFg]
  rw [hlhs, hflip, hrhs]

private lemma integral_trapWindow_eq {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) :
    ∫ y : ℝ, Fourier.trapWindow a η y = 2 * a := by
  have h := Fourier.fourier_trapWindow ha hη 0
  rw [fourier_eq_integral_stdExp, Fourier.trapFourier_zero_right] at h
  have h' : ∫ y : ℝ, (Fourier.trapWindow a η y : ℂ) = ((2 * a : ℝ) : ℂ) := by
    simpa using h
  rw [integral_complex_ofReal] at h'
  exact Complex.ofReal_injective h'

/-- **Asymptotic singular integral evaluation for the Waring inequality**: for `θ > 1`, `s > θ`,
`a > 0`, and `η > 0`, with $P = (2\Lambda)^{1/\theta}$,
$$\Lambda^{-(s/\theta - 1)} \int_{\mathbb{R}} I(\alpha; \theta, P)^s e(-\alpha \Lambda)
  \widehat{W}_{a,\eta}(\alpha)\,\mathrm{d}\alpha \longrightarrow
  \frac{2a\,\Gamma(1 + \theta^{-1})^s}{\Gamma(s/\theta)}$$
as $\Lambda \to \infty$. -/
theorem tendsto_integral_realOscIntegral_pow_trapFourier {θ : ℝ} (hθ : 1 < θ)
    {s : ℕ} (hs : θ < (s : ℝ)) {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    Filter.Tendsto
      (fun Λ : ℝ ↦
        (∫ α : ℝ, realOscIntegral θ ((2 * Λ) ^ θ⁻¹) α ^ s * stdExp (-α * Λ) *
            (Fourier.trapFourier a η α : ℂ)) /
          ((Λ ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ))
      Filter.atTop (nhds (expectedIneqWaringConst s θ a : ℂ)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) < (s : ℝ) := hθ.trans hs
    exact_mod_cast this.le
  let q : ℝ := (s : ℝ) / θ - 1
  have hq : 0 < q := by dsimp only [q]; rw [sub_pos, lt_div_iff₀ hθ0]; simpa using hs
  let R : ℝ := a + η
  have hR : 0 < R := add_pos ha hη
  let F : ℝ → ℝ → ℝ := fun Λ y ↦
    ((Λ + y) ^ q / Λ ^ q) * Fourier.trapWindow a η y
  have hlim_real : Filter.Tendsto (fun Λ : ℝ ↦ ∫ y : ℝ, F Λ y) Filter.atTop
      (nhds (∫ y : ℝ, Fourier.trapWindow a η y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y : ℝ ↦ (3 / 2 : ℝ) ^ q * Fourier.trapWindow a η y) ?_ ?_ ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (2 * R)] with Λ _
      refine (Continuous.mul ?_ (Fourier.continuous_trapWindow a η)).aestronglyMeasurable
      exact (((continuous_const.add continuous_id).rpow_const (fun _ ↦ Or.inr hq.le)).div_const _)
    · filter_upwards [Filter.eventually_ge_atTop (2 * R)] with Λ hΛ
      refine .of_forall fun y ↦ ?_
      have hΛ_pos : 0 < Λ := (by linarith : 0 < 2 * R).trans_le hΛ
      by_cases hy : |y| < R
      · have hy_lo : -R < y := (abs_lt.mp hy).1
        have hy_hi : y < R := (abs_lt.mp hy).2
        have hΛy_pos : 0 < Λ + y := by linarith
        have hratio_lo : (1 / 2 : ℝ) ≤ (Λ + y) / Λ := by
          rw [le_div_iff₀ hΛ_pos]; linarith
        have hratio_hi : (Λ + y) / Λ ≤ (3 / 2 : ℝ) := by
          rw [div_le_iff₀ hΛ_pos]; linarith
        have hdiv : (Λ + y) ^ q / Λ ^ q = ((Λ + y) / Λ) ^ q :=
          (Real.div_rpow hΛy_pos.le hΛ_pos.le q).symm
        have hpow_nn : 0 ≤ ((Λ + y) / Λ) ^ q := Real.rpow_nonneg (by linarith) q
        have hpow_le : ((Λ + y) / Λ) ^ q ≤ (3 / 2 : ℝ) ^ q :=
          Real.rpow_le_rpow (by linarith) hratio_hi hq.le
        have htrap_nn : 0 ≤ Fourier.trapWindow a η y :=
          Fourier.trapWindow_nonneg a hη.le y
        dsimp only [F]
        rw [hdiv, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpow_nn htrap_nn)]
        exact mul_le_mul_of_nonneg_right hpow_le htrap_nn
      · push Not at hy
        rw [show F Λ y = 0 by simp [F, Fourier.trapWindow_eq_zero_of_add_le_abs hη hy],
          norm_zero]
        exact mul_nonneg (by positivity) (Fourier.trapWindow_nonneg a hη.le y)
    · exact (Fourier.integrable_trapWindow hη).const_mul _
    · refine .of_forall fun y ↦ ?_
      by_cases hy : |y| < R
      · have hratio : Filter.Tendsto (fun Λ : ℝ ↦ (Λ + y) / Λ) Filter.atTop (nhds 1) := by
          have h1 : Filter.Tendsto (fun Λ : ℝ ↦ 1 + y * Λ⁻¹) Filter.atTop (nhds (1 + y * 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
          rw [mul_zero, add_zero] at h1
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Λ hΛ
          field_simp [hΛ.ne']
        have hpow : Filter.Tendsto (fun Λ : ℝ ↦ ((Λ + y) / Λ) ^ q) Filter.atTop (nhds 1) := by
          simpa [Function.comp_def] using
            (Real.continuousAt_rpow_const 1 q (Or.inl one_ne_zero)).tendsto.comp hratio
        have hpow' : Filter.Tendsto (fun Λ : ℝ ↦ (Λ + y) ^ q / Λ ^ q) Filter.atTop (nhds 1) := by
          refine hpow.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (max 0 (-y))] with Λ hΛ
          have hΛ_pos : 0 < Λ := (le_max_left _ _).trans_lt hΛ
          have hΛy_pos : 0 < Λ + y := by linarith [(le_max_right (0 : ℝ) (-y)).trans_lt hΛ]
          exact Real.div_rpow hΛy_pos.le hΛ_pos.le q
        simpa [F] using hpow'.mul_const (Fourier.trapWindow a η y)
      · push Not at hy
        have hzero : Fourier.trapWindow a η y = 0 := Fourier.trapWindow_eq_zero_of_add_le_abs hη hy
        simp [F, hzero]
  rw [integral_trapWindow_eq ha.le hη] at hlim_real
  have hlim_complex : Filter.Tendsto
      (fun Λ : ℝ ↦ (expectedFloorWaringConst s θ : ℂ) * ((∫ y : ℝ, F Λ y : ℝ) : ℂ))
      Filter.atTop (nhds ((expectedFloorWaringConst s θ : ℂ) * ((2 * a : ℝ) : ℂ))) :=
    tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_real)
  have htarget : (expectedFloorWaringConst s θ : ℂ) * ((2 * a : ℝ) : ℂ) =
      (expectedIneqWaringConst s θ a : ℂ) := by
    rw [expectedIneqWaringConst_eq_two_mul]; push_cast; ring
  rw [htarget] at hlim_complex
  refine hlim_complex.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * R)] with Λ hΛ
  have hΛ_pos : 0 < Λ := (by linarith : 0 < 2 * R).trans_le hΛ
  set P : ℝ := (2 * Λ) ^ θ⁻¹
  have hP_pos : 0 < P := Real.rpow_pos_of_pos (by linarith) _
  have hPθ : P ^ θ = 2 * Λ := Real.rpow_inv_rpow (by linarith) hθ0.ne'
  have hid := integral_realOscIntegral_pow_mul_stdExp_neg_trapFourier hθ hs hP_pos.le ha.le hη Λ
  have hu_congr :
      (fun u : ℝ ↦ (rpowTruncConv θ P s u : ℂ) * (Fourier.trapWindow a η (u - Λ) : ℂ)) =
      fun u : ℝ ↦ ((expectedFloorWaringConst s θ * u ^ q *
        Fourier.trapWindow a η (u - Λ) : ℝ) : ℂ) := by
    ext u
    by_cases hu : |u - Λ| < R
    · have hu_lo : 0 < u := by linarith [(abs_lt.mp hu).1]
      have hu_hi : u < P ^ θ := by rw [hPθ]; linarith [(abs_lt.mp hu).2]
      rw [rpowTruncConv_eq_expectedFloorWaringConst_mul hθ0 hs1 hu_lo hu_hi]
      push_cast; rfl
    · push Not at hu
      rw [Fourier.trapWindow_eq_zero_of_add_le_abs hη hu]
      simp
  rw [hid, hu_congr]
  have hshift :
      (∫ u : ℝ, ((expectedFloorWaringConst s θ * u ^ q *
          Fourier.trapWindow a η (u - Λ) : ℝ) : ℂ)) / ((Λ ^ q : ℝ) : ℂ) =
      (expectedFloorWaringConst s θ : ℂ) * ((∫ y : ℝ, F Λ y : ℝ) : ℂ) := by
    rw [← integral_add_right_eq_self _ Λ, integral_complex_ofReal, ← Complex.ofReal_div,
      ← Complex.ofReal_mul]
    congr 1
    rw [← integral_div, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [F]
    rw [add_sub_cancel_right, add_comm y Λ]
    ring
  exact hshift.symm

/-- **Asymptotic `O(η)` comparison for the Davenport--Heilbronn windows `τ ± η`**: for `θ > 1`,
`s > θ`, and `0 < η < τ`, the normalized smoothed singular integrals with half-widths `τ - η` and
`τ + η` eventually remain within `3 * expectedFloorWaringConst s θ * η` of
`expectedIneqWaringConst s θ τ`. -/
theorem eventually_norm_integral_realOscIntegral_pow_trapFourier_sub_le {θ : ℝ} (hθ : 1 < θ)
    {s : ℕ} (hs : θ < (s : ℝ)) {τ η : ℝ} (hη : 0 < η) (hητ : η < τ) :
    ∀ᶠ Λ in Filter.atTop,
      ‖(∫ α : ℝ, realOscIntegral θ ((2 * Λ) ^ θ⁻¹) α ^ s * stdExp (-α * Λ) *
          (Fourier.trapFourier (τ - η) η α : ℂ)) / ((Λ ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ) -
        (expectedIneqWaringConst s θ τ : ℂ)‖ ≤
          3 * expectedFloorWaringConst s θ * η ∧
      ‖(∫ α : ℝ, realOscIntegral θ ((2 * Λ) ^ θ⁻¹) α ^ s * stdExp (-α * Λ) *
          (Fourier.trapFourier (τ + η) η α : ℂ)) / ((Λ ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ) -
        (expectedIneqWaringConst s θ τ : ℂ)‖ ≤
          3 * expectedFloorWaringConst s θ * η := by
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) < (s : ℝ) := hθ.trans hs
    exact_mod_cast this.le
  have hc_pos : 0 < expectedFloorWaringConst s θ :=
    expectedFloorWaringConst_pos hs1 (zero_lt_one.trans hθ)
  have hε : 0 < expectedFloorWaringConst s θ * η := mul_pos hc_pos hη
  have ht_sub := (tendsto_integral_realOscIntegral_pow_trapFourier hθ hs (sub_pos.mpr hητ) hη)
    |>.eventually (Metric.ball_mem_nhds _ hε)
  have ht_add := (tendsto_integral_realOscIntegral_pow_trapFourier hθ hs
    (add_pos (hη.trans hητ) hη) hη).eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [ht_sub, ht_add] with Λ hsub hadd
  rw [dist_eq_norm] at hsub hadd
  have hdiff_sub : ‖(expectedIneqWaringConst s θ (τ - η) : ℂ) -
      (expectedIneqWaringConst s θ τ : ℂ)‖ = 2 * expectedFloorWaringConst s θ * η := by
    rw [expectedIneqWaringConst_eq_two_mul, expectedIneqWaringConst_eq_two_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 2 * (τ - η) * expectedFloorWaringConst s θ - 2 * τ * expectedFloorWaringConst s θ =
        -(2 * expectedFloorWaringConst s θ * η) by ring,
      abs_neg, abs_of_pos (by positivity)]
  have hdiff_add : ‖(expectedIneqWaringConst s θ (τ + η) : ℂ) -
      (expectedIneqWaringConst s θ τ : ℂ)‖ = 2 * expectedFloorWaringConst s θ * η := by
    rw [expectedIneqWaringConst_eq_two_mul, expectedIneqWaringConst_eq_two_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 2 * (τ + η) * expectedFloorWaringConst s θ - 2 * τ * expectedFloorWaringConst s θ =
        2 * expectedFloorWaringConst s θ * η by ring,
      abs_of_pos (by positivity)]
  refine ⟨?_, ?_⟩
  · calc ‖_ - (expectedIneqWaringConst s θ τ : ℂ)‖
        ≤ ‖_ - (expectedIneqWaringConst s θ (τ - η) : ℂ)‖ +
            ‖(expectedIneqWaringConst s θ (τ - η) : ℂ) - (expectedIneqWaringConst s θ τ : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ expectedFloorWaringConst s θ * η + 2 * expectedFloorWaringConst s θ * η := by
          linarith [hsub.le, hdiff_sub]
      _ = 3 * expectedFloorWaringConst s θ * η := by ring
  · calc ‖_ - (expectedIneqWaringConst s θ τ : ℂ)‖
        ≤ ‖_ - (expectedIneqWaringConst s θ (τ + η) : ℂ)‖ +
            ‖(expectedIneqWaringConst s θ (τ + η) : ℂ) - (expectedIneqWaringConst s θ τ : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ expectedFloorWaringConst s θ * η + 2 * expectedFloorWaringConst s θ * η := by
          linarith [hadd.le, hdiff_add]
      _ = 3 * expectedFloorWaringConst s θ * η := by ring

/-- **Asymptotic singular integral evaluation for the floored Waring equation**: for `θ > 1`
and `s > θ`, with $P = (2N)^{1/\theta}$,
$$N^{-(s/\theta - 1)} \int_{-1/2}^{1/2} I(\alpha; \theta, P)^s e(-\alpha N)\,\mathrm{d}\alpha
  \longrightarrow \frac{\Gamma(1 + \theta^{-1})^s}{\Gamma(s/\theta)}$$
as $N \to \infty$. -/
theorem tendsto_integral_realOscIntegral_pow_floor {θ : ℝ} (hθ : 1 < θ)
    {s : ℕ} (hs : θ < (s : ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2),
            realOscIntegral θ ((2 * (N : ℝ)) ^ θ⁻¹) α ^ s * stdExp (-α * (N : ℝ))) /
          (((N : ℝ) ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ))
      Filter.atTop (nhds (expectedFloorWaringConst s θ : ℂ)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  let q : ℝ := (s : ℝ) / θ - 1
  have hq : 0 < q := by dsimp only [q]; rw [sub_pos, lt_div_iff₀ hθ0]; simpa using hs
  obtain ⟨K, hK, htail⟩ := setIntegral_compl_Icc_norm_realOscIntegral_pow_le hθ hs
  let M : ℝ := K * (1 / 2 : ℝ) ^ (1 - (s : ℝ) / θ)
  have hM_lim : Filter.Tendsto (fun N : ℕ ↦ M / (N : ℝ) ^ q) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((hM_lim.eventually (gt_mem_nhds hε)).and (Filter.eventually_ge_atTop (1 : ℕ)))
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hMN, hN1⟩ := hN₀ N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  set P : ℝ := (2 * (N : ℝ)) ^ θ⁻¹
  have hP_pos : 0 < P := Real.rpow_pos_of_pos (by linarith) _
  have hPθ : P ^ θ = 2 * (N : ℝ) := Real.rpow_inv_rpow (by linarith) hθ0.ne'
  have huP : (N : ℝ) < P ^ θ := by rw [hPθ]; linarith
  have hfull := integral_realOscIntegral_pow_mul_stdExp_neg hθ hs hP_pos hN_pos huP
  have hNq_pos : 0 < (N : ℝ) ^ q := Real.rpow_pos_of_pos hN_pos q
  have hNq_ne : (((N : ℝ) ^ q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNq_pos.ne'
  have hfull_div : (∫ α : ℝ, realOscIntegral θ P α ^ s * stdExp (-α * (N : ℝ))) /
      (((N : ℝ) ^ q : ℝ) : ℂ) = (expectedFloorWaringConst s θ : ℂ) := by
    rw [hfull, Complex.ofReal_mul, mul_div_cancel_right₀ _ hNq_ne]
  have hint_full : Integrable (fun α : ℝ ↦ realOscIntegral θ P α ^ s * stdExp (-α * (N : ℝ))) := by
    have hmeas : AEStronglyMeasurable
        (fun α : ℝ ↦ realOscIntegral θ P α ^ s * stdExp (-α * (N : ℝ))) volume :=
      (((continuous_realOscIntegral θ P).pow s).mul (by fun_prop)).aestronglyMeasurable
    refine (integrable_realOscIntegral_pow hθ hs hP_pos.le).norm.mono' hmeas
      (.of_forall fun α ↦ ?_)
    rw [norm_mul, norm_stdExp, mul_one]
  have hdiff : (∫ α in Set.Icc (-1 / 2 : ℝ) (1 / 2),
        realOscIntegral θ P α ^ s * stdExp (-α * (N : ℝ))) -
      (∫ α : ℝ, realOscIntegral θ P α ^ s * stdExp (-α * (N : ℝ))) =
      -(∫ α in (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ,
        realOscIntegral θ P α ^ s * stdExp (-α * (N : ℝ))) := by
    rw [← integral_add_compl measurableSet_Icc hint_full]; ring
  rw [dist_eq_norm, ← hfull_div, ← sub_div, hdiff, norm_div, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hNq_pos]
  have hnorm_compl :
      ‖∫ α in (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ,
          realOscIntegral θ P α ^ s * stdExp (-α * (N : ℝ))‖ ≤ M := by
    calc ‖∫ α in (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ,
            realOscIntegral θ P α ^ s * stdExp (-α * (N : ℝ))‖
        ≤ ∫ α in (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ,
            ‖realOscIntegral θ P α ^ s * stdExp (-α * (N : ℝ))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ α in (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ, ‖realOscIntegral θ P α‖ ^ s := by
          refine setIntegral_congr_fun measurableSet_Icc.compl fun α _ ↦ ?_
          rw [norm_mul, norm_stdExp, mul_one, norm_pow]
      _ ≤ M := by
          dsimp only [M]
          simpa [neg_div] using htail P hP_pos.le (1 / 2) (by norm_num)
  have hdiv_le : ‖∫ α in (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ,
        realOscIntegral θ P α ^ s * stdExp (-α * (N : ℝ))‖ / (N : ℝ) ^ q ≤ M / (N : ℝ) ^ q :=
    div_le_div_of_nonneg_right hnorm_compl hNq_pos.le
  exact hdiv_le.trans_lt hMN

end Papers.arxiv_2608_18356
