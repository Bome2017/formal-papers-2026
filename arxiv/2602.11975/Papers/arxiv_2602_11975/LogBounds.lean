module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Precision Rational Logarithm Bounds via `atanh`

This module proves elementary rational upper and lower bounds on `Real.log x` for `x ≥ 1` using
degree-3 and degree-7 `atanh` Taylor expansions, together with dyadic-shift helpers
`log_ge_of_shift` and `log_le_of_shift` (and degree-7 versions `log_ge_of_shift7`,
`log_le_of_shift7`) backed by `Real.log_two_gt_d9` and `Real.log_two_lt_d9`.
-/

namespace Papers.arxiv_2602_11975

public section

private lemma hasDerivAt_log_atanh {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 - t := by linarith
  have hd1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have hd2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
  have hdiv : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
    hd1.div hd2 h2.ne'
  have hlog := hdiv.log (div_pos h1 h2).ne'
  have hsimp : ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t)) =
      2 / (1 - t ^ 2) := by
    have h12 : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [h12]
    field_simp [h1.ne', h2.ne']
    ring
  rwa [hsimp] at hlog

private lemma log_atanh_ge_deg7 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun s =>
    Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * s ^ 8 / (1 - s ^ 2)) s := fun s hs => by
    have hs0 : -1 < s := by linarith [hs.1]
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
    have hlog := hasDerivAt_log_atanh hs0 hs1
    have hpoly : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7))
        (2 * (1 + s ^ 2 + s ^ 4 + s ^ 6)) s := by
      have hp1 : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id s
      have hp3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (s ^ 2) s := by
        simpa [mul_comm] using ((hasDerivAt_pow 3 s).div_const 3)
      have hp5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (s ^ 4) s := by
        simpa [mul_comm] using ((hasDerivAt_pow 5 s).div_const 5)
      have hp7 : HasDerivAt (fun s : ℝ => s ^ 7 / 7) (s ^ 6) s := by
        simpa [mul_comm] using ((hasDerivAt_pow 7 s).div_const 7)
      exact (((hp1.add hp3).add hp5).add hp7).const_mul 2
    have hsub := hlog.sub hpoly
    have hne : 1 - s ^ 2 ≠ 0 := by nlinarith
    have hEq : 2 / (1 - s ^ 2) - 2 * (1 + s ^ 2 + s ^ 4 + s ^ 6) = 2 * s ^ 8 / (1 - s ^ 2) := by
      field_simp [hne]; ring
    rwa [hEq] at hsub
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    rw [interior_Icc] at hs
    rw [(hderiv s (Set.Ioo_subset_Icc_self hs)).deriv]
    have hs1 : s < 1 := lt_of_lt_of_le hs.2 (le_of_lt ht1)
    have hden : 0 < 1 - s ^ 2 := by nlinarith [hs.1]
    positivity
  have h0t : g 0 ≤ g t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0t
  dsimp only [g] at h0t
  linarith

private lemma log_atanh_le_deg7 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2))) := by
  let g : ℝ → ℝ := fun s =>
    2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7 + s ^ 9 / (9 * (1 - s ^ 2))) -
      Real.log ((1 + s) / (1 - s))
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (4 * s ^ 10 / (9 * (1 - s ^ 2) ^ 2)) s := fun s hs => by
    have hs0 : -1 < s := by linarith [hs.1]
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
    have hden : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1]
    have hlog := hasDerivAt_log_atanh hs0 hs1
    have hp1 : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id s
    have hp3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (s ^ 2) s := by
      simpa [mul_comm] using ((hasDerivAt_pow 3 s).div_const 3)
    have hp5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (s ^ 4) s := by
      simpa [mul_comm] using ((hasDerivAt_pow 5 s).div_const 5)
    have hp7 : HasDerivAt (fun s : ℝ => s ^ 7 / 7) (s ^ 6) s := by
      simpa [mul_comm] using ((hasDerivAt_pow 7 s).div_const 7)
    have hrem : HasDerivAt (fun s : ℝ => s ^ 9 / (9 * (1 - s ^ 2)))
        ((9 * s ^ 8 * (9 * (1 - s ^ 2)) - s ^ 9 * (9 * (-2 * s))) / (9 * (1 - s ^ 2)) ^ 2) s := by
      have hn : HasDerivAt (fun s : ℝ => s ^ 9) (9 * s ^ 8) s := by
        simpa using hasDerivAt_pow 9 s
      have hd : HasDerivAt (fun s : ℝ => 9 * (1 - s ^ 2)) (9 * (-2 * s)) s := by
        have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * s)) s := by
          simpa using (hasDerivAt_pow 2 s).const_sub 1
        simpa [neg_mul] using hsq.const_mul 9
      exact hn.div hd (mul_ne_zero (by norm_num) hden)
    have hsum := (((((hp1.add hp3).add hp5).add hp7).add hrem).const_mul 2).sub hlog
    have hEq : 2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 +
          (9 * s ^ 8 * (9 * (1 - s ^ 2)) - s ^ 9 * (9 * (-2 * s))) / (9 * (1 - s ^ 2)) ^ 2) -
          2 / (1 - s ^ 2) = 4 * s ^ 10 / (9 * (1 - s ^ 2) ^ 2) := by
      field_simp [hden]; ring
    rwa [hEq] at hsum
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    rw [(hderiv s (interior_subset hs)).deriv]
    positivity
  have h0t : g 0 ≤ g t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0t
  dsimp only [g] at h0t
  linarith

/-- Lower bound on `Real.log x` for `x ≥ 1` via degree-7 `atanh` expansion. -/
theorem log_ge_atanh7 {x : ℝ} (hx : 1 ≤ x) :
    let t := (x - 1) / (x + 1)
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log x := by
  intro t
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one (by linarith)]
    linarith
  have hEq : (1 + t) / (1 - t) = x := by
    dsimp only [t]
    have h1 : x + 1 ≠ 0 := by linarith
    field_simp [h1]; ring
  rw [← hEq]
  exact log_atanh_ge_deg7 ht0 ht1

/-- Upper bound on `Real.log x` for `x ≥ 1` via degree-7 `atanh` expansion with remainder. -/
theorem log_le_atanh7 {x : ℝ} (hx : 1 ≤ x) :
    let t := (x - 1) / (x + 1)
    Real.log x ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2))) := by
  intro t
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one (by linarith)]
    linarith
  have hEq : (1 + t) / (1 - t) = x := by
    dsimp only [t]
    have h1 : x + 1 ≠ 0 := by linarith
    field_simp [h1]; ring
  rw [← hEq]
  exact log_atanh_le_deg7 ht0 ht1

/-- Fast degree-3 lower bound on `Real.log x` for `x ≥ 1`. -/
theorem log_ge_atanh3 {x : ℝ} (hx : 1 ≤ x) :
    let t := (x - 1) / (x + 1)
    2 * (t + t ^ 3 / 3) ≤ Real.log x := by
  intro t
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have h7 := log_ge_atanh7 hx
  have h57 : 0 ≤ t ^ 5 / 5 + t ^ 7 / 7 := by positivity
  linarith

/-- Fast degree-3 upper bound on `Real.log x` for `x ≥ 1` (`t = (x - 1)/(x + 1)`). -/
theorem log_le_atanh3 {x : ℝ} (hx : 1 ≤ x) :
    let t := (x - 1) / (x + 1)
    Real.log x ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) := by
  intro t
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one (by linarith)]
    linarith
  have h7 := log_le_atanh7 hx
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith
  have hrem : t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2)) ≤ t ^ 5 / (5 * (1 - t ^ 2)) := by
    have hdiff : t ^ 5 / (5 * (1 - t ^ 2)) - (t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2))) =
        t ^ 7 * (2 / 35 + (4 / 45) * t ^ 2 / (1 - t ^ 2)) := by
      field_simp [h1mt.ne']; ring
    have hnn : 0 ≤ t ^ 7 * (2 / 35 + (4 / 45) * t ^ 2 / (1 - t ^ 2)) := by positivity
    linarith
  linarith

private lemma log_shift_decomp {r : ℝ} (k : ℤ) (hr : 0 < r) :
    Real.log r = (k : ℝ) * Real.log 2 + Real.log (r * (2 : ℝ) ^ (-k)) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hdecomp : r = (2 : ℝ) ^ k * (r * (2 : ℝ) ^ (-k)) := by
    rw [mul_left_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]
  conv_lhs => rw [hdecomp]
  rw [Real.log_mul h2k_pos.ne' (by positivity), Real.log_zpow]

private lemma mul_log_two_ge_bound (k : ℤ) :
    (k : ℝ) * (if 0 ≤ k then (0.6931471803 : ℝ) else (0.6931471808 : ℝ)) ≤
      (k : ℝ) * Real.log 2 := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  split_ifs with hk0
  · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    nlinarith
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk0)
    nlinarith

private lemma mul_log_two_le_bound (k : ℤ) :
    (k : ℝ) * Real.log 2 ≤
      (k : ℝ) * (if 0 ≤ k then (0.6931471808 : ℝ) else (0.6931471803 : ℝ)) := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  split_ifs with hk0
  · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    nlinarith
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk0)
    nlinarith

/-- Helper: lower bound `b ≤ Real.log r` via dyadic shift `r = 2^k * x` with `x ≥ 1` (degree 3). -/
theorem log_ge_of_shift {r : ℝ} (k : ℤ) {b : ℝ} (hr : 0 < r)
    (hx : 1 ≤ r * (2 : ℝ) ^ (-k))
    (hb : b ≤ (k : ℝ) * (if 0 ≤ k then (0.6931471803 : ℝ) else (0.6931471808 : ℝ)) +
      2 * (((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) +
        ((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) ^ 3 / 3)) :
    b ≤ Real.log r := by
  have hlog := log_shift_decomp k hr
  have hk_bd := mul_log_two_ge_bound k
  have h3 := log_ge_atanh3 hx
  linarith

/-- Helper: upper bound `Real.log r ≤ b` via dyadic shift `r = 2^k * x` with `x ≥ 1` (degree 3). -/
theorem log_le_of_shift {r : ℝ} (k : ℤ) {b : ℝ} (hr : 0 < r)
    (hx : 1 ≤ r * (2 : ℝ) ^ (-k))
    (hb : (k : ℝ) * (if 0 ≤ k then (0.6931471808 : ℝ) else (0.6931471803 : ℝ)) +
      2 * (((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) +
        ((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) ^ 3 / 3 +
        ((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) ^ 5 /
          (5 * (1 - ((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) ^ 2))) ≤ b) :
    Real.log r ≤ b := by
  have hlog := log_shift_decomp k hr
  have hk_bd := mul_log_two_le_bound k
  have h3 := log_le_atanh3 hx
  linarith

/-- High-precision lower bound `b ≤ Real.log r` via dyadic shift `r = 2^k * x` (degree 7). -/
theorem log_ge_of_shift7 {r : ℝ} (k : ℤ) {b : ℝ} (hr : 0 < r)
    (hx : 1 ≤ r * (2 : ℝ) ^ (-k))
    (hb : b ≤ (k : ℝ) * (if 0 ≤ k then (0.6931471803 : ℝ) else (0.6931471808 : ℝ)) +
      2 * (((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) +
        ((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) ^ 3 / 3 +
        ((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) ^ 5 / 5 +
        ((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) ^ 7 / 7)) :
    b ≤ Real.log r := by
  have hlog := log_shift_decomp k hr
  have hk_bd := mul_log_two_ge_bound k
  have h7 := log_ge_atanh7 hx
  linarith

/-- High-precision upper bound `Real.log r ≤ b` via dyadic shift `r = 2^k * x` (degree 7). -/
theorem log_le_of_shift7 {r : ℝ} (k : ℤ) {b : ℝ} (hr : 0 < r)
    (hx : 1 ≤ r * (2 : ℝ) ^ (-k))
    (hb : (k : ℝ) * (if 0 ≤ k then (0.6931471808 : ℝ) else (0.6931471803 : ℝ)) +
      2 * (((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) +
        ((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) ^ 3 / 3 +
        ((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) ^ 5 / 5 +
        ((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) ^ 7 / 7 +
        ((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) ^ 9 /
          (9 * (1 - ((r * (2 : ℝ) ^ (-k) - 1) / (r * (2 : ℝ) ^ (-k) + 1)) ^ 2))) ≤ b) :
    Real.log r ≤ b := by
  have hlog := log_shift_decomp k hr
  have hk_bd := mul_log_two_le_bound k
  have h7 := log_le_atanh7 hx
  linarith

end

end Papers.arxiv_2602_11975
