/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.SignRegion
public import Papers.arxiv_2601_13291.SignRegionSmallTTaylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Resonance Helpers and Negative-`m` Kernel Formulas for Small `T`

Provides elementary non-resonance bounds, sign necessity lemmas for `m + M`, and explicit
non-resonant negative-`m` Green's function formulas (`greensGm_neg_corners`,
`greensHmm_neg_diag_one`) supporting `SignRegionSmallT` and `SignRegionSmallTPos` for
Cabada–Cambeses-Franco (`arXiv:2601.13291v1`, Section 5).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

/-! ### Non-resonance, sign-necessity, and negative-`m` kernel evaluation helpers -/

/-- Non-resonance of `(simp1)` when `-(π / T)² < m < 0`. -/
lemma isNonResonantSimp_of_neg_gt_neg_pi_sq {T : ℝ} (m : ℝ) (hT : 0 < T)
    (hm_lo : -(Real.pi / T) ^ 2 < m) (hm_hi : m < 0) : IsNonResonantSimp T m := by
  rw [isNonResonantSimp_iff]; intro k; rw [abs_of_neg hm_hi]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hm_hi.ne]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hle : Real.pi / T ≤ (k : ℝ) * Real.pi / T := by
      rw [div_le_div_iff_of_pos_right hT]; nlinarith [Real.pi_pos]
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi / T) hle 2]

/-- Upper bound `√(-m) * T < π` when `T > 0` and `-(π / T)² < m`. -/
lemma sqrt_neg_mul_lt_pi {T m : ℝ} (hT : 0 < T) (hm_lo : -(Real.pi / T) ^ 2 < m) :
    Real.sqrt (-m) * T < Real.pi := by
  have h1 : Real.sqrt (-m) < Real.pi / T := (Real.sqrt_lt' (by positivity)).mpr (by linarith)
  exact (mul_lt_mul_of_pos_right h1 hT).trans_eq (div_mul_cancel₀ Real.pi hT.ne')

/-- Upper bound `√m * T < π / 2` when `T > 0` and `m < (π / (2 T))²`. -/
lemma sqrt_mul_lt_pi_div_two' {T m : ℝ} (hT : 0 < T)
    (hm : m < (Real.pi / (2 * T)) ^ 2) : Real.sqrt m * T < Real.pi / 2 :=
  (mul_lt_mul_of_pos_right ((Real.sqrt_lt' (by positivity)).mpr hm) hT).trans_eq
    (by field_simp [hT.ne'])

private lemma integral_greensHmm_zero_eq_inv {T m M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hm : IsNonResonantSimp T m) (hmM : m + M ≠ 0) :
    (∫ s in (-T)..T, greensHmm T m M 0 s) = 1 / (m + M) := by
  have h0 : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩
  rw [intervalIntegral.integral_congr (g := fun s ↦ (1 - M / (m + M)) * greensGm T m 0 s)
      (fun s _ ↦ by dsimp only; rw [greensHmm_eq_of_le_one hT0 hT1 hm hmM h0 s]; ring),
    intervalIntegral.integral_const_mul, integral_greensGm_eq_inv hT0 hm 0 h0]
  field_simp [hm.ne_zero, hmM]; ring

private lemma continuousOn_greensHmm_zero {T m M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hm : IsNonResonantSimp T m) (hmM : m + M ≠ 0) :
    ContinuousOn (fun s ↦ greensHmm T m M 0 s) (Icc (-T) T) := by
  have h0 : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩
  have hcont : Continuous (fun s ↦ (1 - M / (m + M)) * greensGm T m 0 s) :=
    continuous_const.mul ((greensGm_continuous T m).comp (continuous_const.prodMk continuous_id))
  exact hcont.continuousOn.congr fun s _ ↦ by
    dsimp only; rw [greensHmm_eq_of_le_one hT0 hT1 hm hmM h0 s]; ring

/-- Positivity of `m + M` deduced from strict positivity of `H_{m, M}` on `[-T, T]²`. -/
lemma add_pos_of_greensHmm_pos {T m M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hm : IsNonResonantSimp T m) (hmM : m + M ≠ 0)
    (hpos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s) : 0 < m + M := by
  have h0 : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩
  have hint : 0 < ∫ s in (-T)..T, greensHmm T m M 0 s := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith : -T < T) continuousOn_const (continuousOn_greensHmm_zero hT0 hT1 hm hmM)
      (fun s hs ↦ (hpos 0 h0 s (mem_symInterval_iff.mpr ⟨hs.1.le, hs.2⟩)).le)
      ⟨0, ⟨by linarith, hT0.le⟩, hpos 0 h0 0 h0⟩
  rw [integral_greensHmm_zero_eq_inv hT0 hT1 hm hmM] at hint; exact one_div_pos.mp hint

/-- Negativity of `m + M` deduced from strict negativity of `H_{m, M}` on `[-T, T]²`. -/
lemma add_neg_of_greensHmm_neg {T m M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hm : IsNonResonantSimp T m) (hmM : m + M ≠ 0)
    (hneg : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensHmm T m M t s < 0) : m + M < 0 := by
  have h0 : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩
  have hint : 0 < ∫ s in (-T)..T, -greensHmm T m M 0 s := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith : -T < T) continuousOn_const (continuousOn_greensHmm_zero hT0 hT1 hm hmM).neg
      (fun s hs ↦ neg_nonneg.mpr (hneg 0 h0 s (mem_symInterval_iff.mpr ⟨hs.1.le, hs.2⟩)).le)
      ⟨0, ⟨by linarith, hT0.le⟩, neg_pos.mpr (hneg 0 h0 0 h0)⟩
  rw [intervalIntegral.integral_neg, integral_greensHmm_zero_eq_inv hT0 hT1 hm hmM] at hint
  exact one_div_neg.mp (by linarith)

/-- Folded triangle coordinates of `(0, s)` equal `(|s|, 0)`. -/
lemma foldTriangle_zero_left (s : ℝ) : foldTriangle 0 s = (|s|, 0) := by
  rw [foldTriangle_def]; rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr (by linarith)),
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hs),
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hs), abs_of_neg hs]; simp
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hs),
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, hs.le⟩ h, abs_of_pos hs]

/-- Evaluation of `greensGm` for `m < 0` from its folded triangle coordinates `(u, v)`. -/
lemma greensGm_neg_of_tri {T m t s u v : ℝ} (hm : m < 0)
    (hf : foldTriangle t s = (u, v)) : greensGm T m t s = greensGmTriNeg T m u v := by
  rw [greensGm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hm.le),
    ite_eq_left_iff.mpr fun h ↦ absurd hm h, hf]

/-- Evaluation of `greensGm` for `m < 0` on `-t ≤ s ≤ t`. -/
lemma greensGm_neg_of_neg_le {T m t s : ℝ} (hm : m < 0) (h1 : -t ≤ s) (h2 : s ≤ t) :
    greensGm T m t s = greensGmTriNeg T m t s :=
  greensGm_neg_of_tri hm (by rw [foldTriangle_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h])

/-- Explicit formula for `greensGm T m 0 s` when `m < 0` and non-resonant. -/
lemma greensGm_neg_zero_left {T m s : ℝ} (hT : 0 < T) (hm : m < 0)
    (hnr : IsNonResonantSimp T m) :
    greensGm T m 0 s =
      -Real.cosh (Real.sqrt (-m) * (T - |s|)) /
        (2 * Real.sqrt (-m) * Real.sinh (Real.sqrt (-m) * T)) := by
  have hsin : Real.sin (Real.sqrt (-m) * T) ≠ 0 := sin_sqrt_neg_mul_ne_zero_of_neg hT hnr hm
  have hsinh : Real.sinh (Real.sqrt (-m) * T) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hm)) hT).ne'
  have hzero_sin : (0 : ℝ) / Real.sin (Real.sqrt (-m) * T) = 0 :=
    (div_eq_iff hsin).mpr (zero_mul _).symm
  rw [greensGm_neg_of_tri hm (foldTriangle_zero_left s), greensGmTriNeg_def]
  simp only [mul_zero, Real.sin_zero, zero_mul, hzero_sin, zero_sub, Real.cosh_zero, one_mul]
  rw [show Real.sqrt (-m) * (|s| - T) = -(Real.sqrt (-m) * (T - |s|)) by ring, Real.cosh_neg]
  ring

/-- Corner values of `greensGm` at `(T, 0)`, `(0, T)`, `(0, 0)`, and `(T, T)` when `m < 0`
and `IsNonResonantSimp T m`. -/
lemma greensGm_neg_corners {T m : ℝ} (hT : 0 < T) (hm : m < 0) (hnr : IsNonResonantSimp T m) :
    let α := Real.sqrt (-m)
    greensGm T m T 0 = -1 / (2 * α * Real.sinh (α * T)) ∧
      greensGm T m 0 T = -1 / (2 * α * Real.sinh (α * T)) ∧
      greensGm T m 0 0 = -Real.cosh (α * T) / (2 * α * Real.sinh (α * T)) ∧
      greensGm T m T T = -Real.cosh (α * T) / (2 * α * Real.sinh (α * T)) := by
  dsimp only
  have hsin : Real.sin (Real.sqrt (-m) * T) ≠ 0 := sin_sqrt_neg_mul_ne_zero_of_neg hT hnr hm
  have _hsinh : Real.sinh (Real.sqrt (-m) * T) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hm)) hT).ne'
  have hzero_sin : (0 : ℝ) / Real.sin (Real.sqrt (-m) * T) = 0 :=
    (div_eq_iff hsin).mpr (zero_mul _).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [greensGm_neg_of_neg_le hm (by linarith) hT.le, greensGmTriNeg_def]
    simp only [mul_zero, Real.sin_zero, sub_self, hzero_sin, Real.cosh_zero, mul_one, zero_sub]
    ring
  · rw [greensGm_neg_zero_left hT hm hnr, abs_of_pos hT, sub_self, mul_zero, Real.cosh_zero]
  · rw [greensGm_neg_zero_left hT hm hnr, abs_zero, sub_zero]
  · rw [greensGm_neg_of_neg_le hm (by linarith) le_rfl, greensGmTriNeg_def]
    simp only [sub_self, mul_zero, Real.sin_zero, mul_one, hzero_sin, Real.cosh_zero, zero_sub]
    ring

/-- Diagonal formula for `greensHmm 1 m M t t` when `-π² < m < 0` and `0 < t ≤ 1`. -/
lemma greensHmm_neg_diag_one {m M t : ℝ} (hm_lo : -(Real.pi / 1) ^ 2 < m) (hm : m < 0)
    (hmM : m + M ≠ 0) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    greensHmm 1 m M t t =
      (((M / (m + M)) - Real.cosh (Real.sqrt (-m) * t)) * Real.cosh (Real.sqrt (-m) * (1 - t)) /
          Real.sinh (Real.sqrt (-m)) -
        Real.sin (Real.sqrt (-m) * t) * Real.sin (Real.sqrt (-m) * (1 - t)) /
          Real.sin (Real.sqrt (-m))) / (2 * Real.sqrt (-m)) := by
  set α := Real.sqrt (-m)
  have hnr := isNonResonantSimp_of_neg_gt_neg_pi_sq m zero_lt_one hm_lo hm
  rw [greensHmm_eq_of_le_one zero_lt_one le_rfl hnr hmM
    (mem_symInterval_iff.mpr ⟨by linarith, ht1⟩) t,
    greensGm_neg_of_neg_le hm (by linarith) le_rfl, greensGm_neg_zero_left zero_lt_one hm hnr,
    abs_of_pos ht0, greensGmTriNeg_def]
  change (Real.sin (α * t) * Real.sin (α * (t - 1)) / Real.sin (α * 1) -
      Real.cosh (α * t) * Real.cosh (α * (t - 1)) / Real.sinh (α * 1)) / (2 * α) -
    M / (m + M) * (-Real.cosh (α * (1 - t)) / (2 * α * Real.sinh (α * 1))) = _
  rw [mul_one, show α * (t - 1) = -(α * (1 - t)) by ring, Real.sin_neg, Real.cosh_neg]; ring

end Papers.arxiv_2601_13291
