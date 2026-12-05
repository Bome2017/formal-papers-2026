module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "The Quantum
   Hamming Bound in Arbitrary Local Dimension", arXiv:2606.22538,
   https://arxiv.org/abs/2606.22538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22538.NodeEdge

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
# Separation-Ratio Upper Bounds for Two-Center Ball Intersections

This module instantiates the node–edge and parity-model framework of `NodeEdge` in three regimes
for `arXiv:2606.22538`:

1. `twoBallInter_ratio_optA`: global AM–GM bound (used for high alphabets `Q ≥ 16` and the qutrit
   long range `84 (n - 1) ≥ 373 t`).
2. `twoBallInter_ratio_split`: split-at-`a₀` bound balancing forward sphere ratios below `a₀` and
   backward alphabet ratios above `a₀` (used in the qutrit bridge bulk).
3. `twoBallInter_ratio_tail`: pure-tail specialization `a₀ = s - t` (used to prove negativity of
   the filtered qutrit operator in the bridge tail).

## Main results

* `Papers.arxiv_2606_22538.twoBallInter_ratio_optA`
* `Papers.arxiv_2606_22538.twoBallInter_ratio_split`
* `Papers.arxiv_2606_22538.twoBallInter_ratio_tail`
-/

public section

namespace Papers.arxiv_2606_22538

open Finset

section NodeEdgeBounds

private lemma twoBallInter_pos_of_lt {Q m t s : ℕ}
    (hQ : 3 ≤ Q) (ht : 1 ≤ t) (hst : s < 2 * t) (hsm : s + t ≤ m) :
    0 < (twoBallInter Q (m + 1) t s : ℝ) := by
  rw [(twoBallInter_node_edge_decomp (by omega) ht (by omega)).1]
  have h11_pos : 0 < nodeN11 Q m t s := by
    rw [nodeN11_eq_sum]
    have hterm : 0 < diagT Q m t s 0 (s / 2) := by
      simp only [diagT_eq_ite]
      have hcond1 : 2 * (s / 2) ≤ s := by omega
      have hcond2 : s ≤ t + s / 2 := by omega
      simp only [add_zero, hcond1, hcond2, and_self, ↓reduceIte]
      have hW : 0 < shellW Q s (s / 2) (s / 2) := by
        simp only [shellW_eq_choose_mul]
        have h1 : 0 < s.choose (s / 2) := Nat.choose_pos (by omega)
        have h2 : 0 < (s - s / 2).choose (s / 2) := Nat.choose_pos (by omega)
        have h3 : 0 < (Q - 2) ^ (s - s / 2 - s / 2) := pow_pos (by omega) _
        positivity
      have hM : 0 < TauCeti.hammingSphereVolume Q (m - s) (t + s / 2 - s) := by
        rw [TauCeti.hammingSphereVolume_def]
        have h1 : 0 < (m - s).choose (t + s / 2 - s) := Nat.choose_pos (by omega)
        have h2 : 0 < (Q - 1) ^ (t + s / 2 - s) := pow_pos (by omega) _
        positivity
      exact mul_pos (Nat.cast_pos.mpr hW) (Nat.cast_pos.mpr hM)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun a ↦ diagT Q m t s 0 a)
      (fun _ _ ↦ diagT_nonneg _ _ _ _ _ _)
      (Finset.mem_range.mpr (show s / 2 < s + 1 by omega)))
  have h10_nn := edgeN10_nonneg Q m t s
  have h00_nn : (0 : ℝ) ≤ (Q : ℝ) * (twoBallInter Q m (t - 1) s : ℝ) := by positivity
  linarith only [h11_pos, h10_nn, h00_nn]

private lemma optA_T1_even {Q m t s : ℕ} {lam θmax : ℝ}
    (hQ : 3 ≤ Q) (hsm : s + t ≤ m) (heven : s % 2 = 0)
    (hlam_pos : 0 < lam) (hlam_sq : (4 : ℝ) / 3 ≤ lam ^ 2)
    (hθ_eq : θmax = ((t - (s + 1) / 2 : ℕ) : ℝ) /
      (((m - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))) :
    ∑ a ∈ Finset.range (s + 1), diagT Q m t s 1 a ≤
      (lam * Real.sqrt θmax) * nodeN11 Q m t s := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have hθ_nn : 0 ≤ θmax := by rw [hθ_eq]; positivity
  set r := s / 2
  have hs_eq : s = 2 * r := by omega
  have hsum_r : ∑ a ∈ Finset.range (s + 1), diagT Q m t s 1 a =
      ∑ a ∈ Finset.range r, diagT Q m t s 1 a := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : r ≤ s + 1))]
    intro a _ hnot; rw [Finset.mem_range] at hnot
    simp only [diagT_eq_ite, show ¬(2 * a + 1 ≤ s ∧ s ≤ t + a) by omega, ↓reduceIte]
  rw [hsum_r]
  have hedge : ∀ a ∈ Finset.range r,
      diagT Q m t s 1 a ≤
        (if a + 1 = r then (1 / (2 * lam)) * Real.sqrt θmax
         else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 a +
        (if a + 1 = r then lam * Real.sqrt θmax
         else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 (a + 1) := by
    intro a ha
    rw [Finset.mem_range] at ha
    by_cases hta : s ≤ t + a
    · have hsq := diagT1_sq_le (Q := Q) (m := m) (t := t) (s := s) (a := a)
        (by omega) (by omega) (by omega) hta
      have hθ_a : ((t + (a + 1) - s : ℕ) : ℝ) /
          (((m - s - (t + (a + 1) - s) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤ θmax := by
        rw [hθ_eq]
        exact sphereRatio_mono (by omega) (by omega) (by omega)
      have hsq' : (diagT Q m t s 1 a) ^ 2 ≤
          (((s - 2 * a : ℕ) : ℝ) / ((s - 2 * a - 1 : ℕ) : ℝ)) * θmax *
            (diagT Q m t s 0 a * diagT Q m t s 0 (a + 1)) := by
        refine hsq.trans ?_
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (diagT_nonneg _ _ _ _ _ _) (diagT_nonneg _ _ _ _ _ _))
        exact mul_le_mul_of_nonneg_left hθ_a (by positivity)
      split_ifs with hlast
      · refine amgm_weighted (diagT_nonneg _ _ _ _ _ _) (diagT_nonneg _ _ _ _ _ _)
          (by positivity) (by positivity) ?_
        have hd2 : (((s - 2 * a : ℕ) : ℝ) / ((s - 2 * a - 1 : ℕ) : ℝ)) = 2 := by
          have h1 : s - 2 * a = 2 := by omega
          have h2 : s - 2 * a - 1 = 1 := by omega
          rw [h2, h1]; norm_num
        rw [hd2] at hsq'
        have h4 : 4 * ((1 / (2 * lam)) * Real.sqrt θmax) * (lam * Real.sqrt θmax) =
            2 * θmax := by
          have hmul : Real.sqrt θmax * Real.sqrt θmax = θmax := Real.mul_self_sqrt hθ_nn
          field_simp [hlam_pos.ne']
          nlinarith only [hmul]
        rw [h4]; exact hsq'
      · refine amgm_weighted (diagT_nonneg _ _ _ _ _ _) (diagT_nonneg _ _ _ _ _ _)
          (by positivity) (by positivity) ?_
        have hd4 : (((s - 2 * a : ℕ) : ℝ) / ((s - 2 * a - 1 : ℕ) : ℝ)) ≤ 4 / 3 := by
          have hge4 : 4 ≤ s - 2 * a := by omega
          have hpos1 : (0 : ℝ) < ((s - 2 * a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ hpos1 (by norm_num)]
          have hsub : ((s - 2 * a - 1 : ℕ) : ℝ) = ((s - 2 * a : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub (show 1 ≤ s - 2 * a by omega), Nat.cast_one]
          rw [hsub]
          have h4c : (4 : ℝ) ≤ ((s - 2 * a : ℕ) : ℝ) := Nat.cast_le.mpr hge4
          linarith only [h4c]
        have h4 : 4 * ((lam / 2) * Real.sqrt θmax) * ((lam / 2) * Real.sqrt θmax) =
            lam ^ 2 * θmax := by
          have hmul : Real.sqrt θmax * Real.sqrt θmax = θmax := Real.mul_self_sqrt hθ_nn
          nlinarith only [hmul]
        rw [h4]
        refine hsq'.trans ?_
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (diagT_nonneg _ _ _ _ _ _) (diagT_nonneg _ _ _ _ _ _))
        exact mul_le_mul_of_nonneg_right (hd4.trans hlam_sq) hθ_nn
    · simp only [diagT_eq_ite, show ¬(2 * a + 1 ≤ s ∧ s ≤ t + a) by omega, ↓reduceIte]
      have hnn1 : 0 ≤ (if a + 1 = r then (1 / (2 * lam)) * Real.sqrt θmax
          else (lam / 2) * Real.sqrt θmax) := by split_ifs <;> positivity
      have hnn2 : 0 ≤ (if a + 1 = r then lam * Real.sqrt θmax
          else (lam / 2) * Real.sqrt θmax) := by split_ifs <;> positivity
      exact add_nonneg (mul_nonneg hnn1 (diagT_nonneg _ _ _ _ _ _))
        (mul_nonneg hnn2 (diagT_nonneg _ _ _ _ _ _))
  have hsum1 := Finset.sum_le_sum hedge
  rw [Finset.sum_add_distrib] at hsum1
  have hL : ∑ a ∈ Finset.range r,
      (if a + 1 = r then (1 / (2 * lam)) * Real.sqrt θmax
       else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 a =
      ∑ a ∈ Finset.range (r + 1),
        (if a = r then 0
         else if a + 1 = r then (1 / (2 * lam)) * Real.sqrt θmax
         else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 a := by
    rw [Finset.sum_range_succ]; simp only [↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha; simp only [show a ≠ r by omega, ↓reduceIte]
  have hR : ∑ a ∈ Finset.range r,
      (if a + 1 = r then lam * Real.sqrt θmax
       else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 (a + 1) =
      ∑ a ∈ Finset.range (r + 1),
        (if a = 0 then 0
         else if a = r then lam * Real.sqrt θmax
         else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 a := by
    rw [Finset.sum_range_succ']; simp only [↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp
  have hshift :
      (∑ a ∈ Finset.range r, (if a + 1 = r then (1 / (2 * lam)) * Real.sqrt θmax
         else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 a) +
      (∑ a ∈ Finset.range r, (if a + 1 = r then lam * Real.sqrt θmax
         else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 (a + 1)) ≤
      ∑ a ∈ Finset.range (r + 1), (lam * Real.sqrt θmax) * diagT Q m t s 0 a := by
    rw [hL, hR, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (diagT_nonneg _ _ _ _ _ _)
    have h12 : (1 / (2 * lam)) + lam / 2 ≤ lam := by
      have h2l : 0 < 2 * lam := by positivity
      rw [div_add', div_le_iff₀ h2l] <;> nlinarith only [hlam_sq, hlam_pos]
    split_ifs <;> nlinarith only [h12, hlam_pos, Real.sqrt_nonneg θmax]
  have hsub_node : ∑ a ∈ Finset.range (r + 1), (lam * Real.sqrt θmax) * diagT Q m t s 0 a ≤
      (lam * Real.sqrt θmax) * nodeN11 Q m t s := by
    rw [← Finset.mul_sum, nodeN11_eq_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ ↦ diagT_nonneg _ _ _ _ _ _
  exact (hsum1.trans hshift).trans hsub_node

private lemma optA_T1_odd {Q m t s : ℕ} {lam θmax β : ℝ}
    (hQ : 3 ≤ Q) (hsm : s + t ≤ m) (hodd : s % 2 ≠ 0)
    (hlam_pos : 0 < lam) (hlam_sq : (4 : ℝ) / 3 ≤ lam ^ 2)
    (hθ_eq : θmax = ((t - (s + 1) / 2 : ℕ) : ℝ) /
      (((m - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)))
    (hβ_eq : β = max (lam * Real.sqrt θmax)
      ((3 / (4 * lam)) * Real.sqrt θmax + 2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)))) :
    ∑ a ∈ Finset.range (s + 1), diagT Q m t s 1 a ≤ β * nodeN11 Q m t s := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have hQ2 : (0 : ℝ) < (Q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have hθ_nn : 0 ≤ θmax := by rw [hθ_eq]; positivity
  have hβ_nn : 0 ≤ β := by rw [hβ_eq]; exact le_trans (by positivity) (le_max_left _ _)
  set r := s / 2
  have hs_eq : s = 2 * r + 1 := by omega
  have hsum_r : ∑ a ∈ Finset.range (s + 1), diagT Q m t s 1 a =
      (∑ a ∈ Finset.range r, diagT Q m t s 1 a) + diagT Q m t s 1 r := by
    rw [← Finset.sum_range_succ,
      ← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ s + 1))]
    intro a _ hnot; rw [Finset.mem_range] at hnot
    simp only [diagT_eq_ite, show ¬(2 * a + 1 ≤ s ∧ s ≤ t + a) by omega, ↓reduceIte]
  rw [hsum_r]
  have hedge : ∀ a ∈ Finset.range r,
      diagT Q m t s 1 a ≤
        ((lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 a +
        (if a + 1 = r then (3 / (4 * lam)) * Real.sqrt θmax
         else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 (a + 1) := by
    intro a ha
    rw [Finset.mem_range] at ha
    by_cases hta : s ≤ t + a
    · have hsq := diagT1_sq_le (Q := Q) (m := m) (t := t) (s := s) (a := a)
        (by omega) (by omega) (by omega) hta
      have hθ_a : ((t + (a + 1) - s : ℕ) : ℝ) /
          (((m - s - (t + (a + 1) - s) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤ θmax := by
        rw [hθ_eq]
        exact sphereRatio_mono (by omega) (by omega) (by omega)
      have hsq' : (diagT Q m t s 1 a) ^ 2 ≤
          (((s - 2 * a : ℕ) : ℝ) / ((s - 2 * a - 1 : ℕ) : ℝ)) * θmax *
            (diagT Q m t s 0 a * diagT Q m t s 0 (a + 1)) := by
        refine hsq.trans ?_
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (diagT_nonneg _ _ _ _ _ _) (diagT_nonneg _ _ _ _ _ _))
        exact mul_le_mul_of_nonneg_left hθ_a (by positivity)
      split_ifs with hlast
      · refine amgm_weighted (diagT_nonneg _ _ _ _ _ _) (diagT_nonneg _ _ _ _ _ _)
          (by positivity) (by positivity) ?_
        have hd3 : (((s - 2 * a : ℕ) : ℝ) / ((s - 2 * a - 1 : ℕ) : ℝ)) = 3 / 2 := by
          have h1 : s - 2 * a = 3 := by omega
          have h2 : s - 2 * a - 1 = 2 := by omega
          rw [h2, h1]; norm_num
        rw [hd3] at hsq'
        have h4 : 4 * ((lam / 2) * Real.sqrt θmax) * ((3 / (4 * lam)) * Real.sqrt θmax) =
            (3 / 2) * θmax := by
          have hmul : Real.sqrt θmax * Real.sqrt θmax = θmax := Real.mul_self_sqrt hθ_nn
          field_simp [hlam_pos.ne']
          nlinarith only [hmul]
        rw [h4]; exact hsq'
      · refine amgm_weighted (diagT_nonneg _ _ _ _ _ _) (diagT_nonneg _ _ _ _ _ _)
          (by positivity) (by positivity) ?_
        have hd5 : (((s - 2 * a : ℕ) : ℝ) / ((s - 2 * a - 1 : ℕ) : ℝ)) ≤ 4 / 3 := by
          have hge5 : 5 ≤ s - 2 * a := by omega
          have hpos1 : (0 : ℝ) < ((s - 2 * a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ hpos1 (by norm_num)]
          have hsub : ((s - 2 * a - 1 : ℕ) : ℝ) = ((s - 2 * a : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub (show 1 ≤ s - 2 * a by omega), Nat.cast_one]
          rw [hsub]
          have h5c : (5 : ℝ) ≤ ((s - 2 * a : ℕ) : ℝ) := Nat.cast_le.mpr hge5
          linarith only [h5c]
        have h4 : 4 * ((lam / 2) * Real.sqrt θmax) * ((lam / 2) * Real.sqrt θmax) =
            lam ^ 2 * θmax := by
          have hmul : Real.sqrt θmax * Real.sqrt θmax = θmax := Real.mul_self_sqrt hθ_nn
          nlinarith only [hmul]
        rw [h4]
        refine hsq'.trans ?_
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (diagT_nonneg _ _ _ _ _ _) (diagT_nonneg _ _ _ _ _ _))
        exact mul_le_mul_of_nonneg_right (hd5.trans hlam_sq) hθ_nn
    · simp only [diagT_eq_ite, show ¬(2 * a + 1 ≤ s ∧ s ≤ t + a) by omega, ↓reduceIte]
      have hnn1 : 0 ≤ (lam / 2) * Real.sqrt θmax := by positivity
      have hnn2 : 0 ≤ (if a + 1 = r then (3 / (4 * lam)) * Real.sqrt θmax
          else (lam / 2) * Real.sqrt θmax) := by split_ifs <;> positivity
      exact add_nonneg (mul_nonneg hnn1 (diagT_nonneg _ _ _ _ _ _))
        (mul_nonneg hnn2 (diagT_nonneg _ _ _ _ _ _))
  have hleaf : diagT Q m t s 1 r ≤
      (2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2))) * diagT Q m t s 0 r := by
    have hl := diagT1_le_linear (Q := Q) (m := m) (t := t) (s := s) (a := r) hQ (by omega)
    have h1 : s - 2 * r = 1 := by omega
    have h2 : (((r + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)) =
        (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)) / 2 := by
      have : (s + 1 : ℕ) = 2 * (r + 1) := by omega
      rw [this]; push_cast; ring
    rw [h1, h2] at hl
    have hsimp : ((1 : ℕ) : ℝ) / ((((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)) / 2) =
        2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)) := by
      push_cast; field_simp
    rwa [hsimp] at hl
  have hsum1 := add_le_add (Finset.sum_le_sum hedge) hleaf
  rw [Finset.sum_add_distrib] at hsum1
  have hL : ∑ a ∈ Finset.range r, ((lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 a =
      ∑ a ∈ Finset.range (r + 1),
        (if a = r then 0 else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 a := by
    rw [Finset.sum_range_succ]; simp only [↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha; simp only [show a ≠ r by omega, ↓reduceIte]
  have hR : ∑ a ∈ Finset.range r,
      (if a + 1 = r then (3 / (4 * lam)) * Real.sqrt θmax
       else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 (a + 1) =
      ∑ a ∈ Finset.range (r + 1),
        (if a = 0 then 0
         else if a = r then (3 / (4 * lam)) * Real.sqrt θmax
         else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 a := by
    rw [Finset.sum_range_succ']; simp only [↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp
  have hF : (2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2))) * diagT Q m t s 0 r =
      ∑ a ∈ Finset.range (r + 1),
        (if a = r then 2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)) else 0) *
          diagT Q m t s 0 a := by
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    have hz : ∑ a ∈ Finset.range r,
        (if a = r then 2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)) else 0) *
          diagT Q m t s 0 a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        rw [Finset.mem_range] at ha; simp only [show a ≠ r by omega, ↓reduceIte, zero_mul]
    rw [hz, zero_add]
  have hshift :
      (∑ a ∈ Finset.range r, ((lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 a) +
      (∑ a ∈ Finset.range r,
        (if a + 1 = r then (3 / (4 * lam)) * Real.sqrt θmax
         else (lam / 2) * Real.sqrt θmax) * diagT Q m t s 0 (a + 1)) +
      (2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2))) * diagT Q m t s 0 r ≤
      ∑ a ∈ Finset.range (r + 1), β * diagT Q m t s 0 a := by
    rw [hL, hR, hF, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (diagT_nonneg _ _ _ _ _ _)
    have hle1 : lam * Real.sqrt θmax ≤ β := by rw [hβ_eq]; exact le_max_left _ _
    have hle2 : (3 / (4 * lam)) * Real.sqrt θmax +
        2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)) ≤ β := by rw [hβ_eq]; exact le_max_right _ _
    have hsq_nn : 0 ≤ Real.sqrt θmax := Real.sqrt_nonneg θmax
    have hl2_nn : 0 ≤ lam * Real.sqrt θmax := mul_nonneg hlam_pos.le hsq_nn
    have h34_nn : 0 ≤ (3 / (4 * lam)) * Real.sqrt θmax := by positivity
    have hlf_nn : 0 ≤ 2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)) := by positivity
    split_ifs <;> linarith only [hle1, hle2, hl2_nn, h34_nn, hlf_nn]
  have hsub_node : ∑ a ∈ Finset.range (r + 1), β * diagT Q m t s 0 a ≤
      β * nodeN11 Q m t s := by
    rw [← Finset.mul_sum, nodeN11_eq_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ ↦ diagT_nonneg _ _ _ _ _ _) hβ_nn
  exact (hsum1.trans hshift).trans hsub_node

private lemma optA_N00_le {Q m t s : ℕ} {θmax : ℝ}
    (hQ : 3 ≤ Q) (ht : 1 ≤ t) (hst : s < 2 * t) (hsm : s + t ≤ m)
    (hθ_eq : θmax = ((t - (s + 1) / 2 : ℕ) : ℝ) /
      (((m - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)))
    (hθ_lt : θmax < 1) :
    (Q : ℝ) * (twoBallInter Q m (t - 1) s : ℝ) ≤
      ((Q : ℝ) * θmax / (1 - θmax)) * (nodeN11 Q m t s + 2 * edgeN10 Q m t s) := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have hθ_nn : 0 ≤ θmax := by rw [hθ_eq]; positivity
  have h1mθ : 0 < 1 - θmax := by linarith only [hθ_lt]
  have h00_geom := N00_le_geom_sum (Q := Q) (m := m) (t := t) (s := s) (by omega) ht hst
    (by omega) hθ_eq
  have hshift_one : ∀ d a,
      (if 2 * a + d ≤ s ∧ s ≤ t - 1 + a then
        (shellW Q s a (a + d) : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
      else 0) ≤ θmax * diagT Q m t s d a := by
    intro d a
    by_cases h : 2 * a + d ≤ s ∧ s ≤ t - 1 + a
    · have h' : 2 * a + d ≤ s ∧ s ≤ t + a := ⟨h.1, by omega⟩
      simp only [diagT_eq_ite, h, h', and_self, ↓reduceIte]
      set k := t + a - s
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      have hkkmax : k ≤ t - (s + 1) / 2 := by dsimp [k]; omega
      have hkm : k ≤ m - s := by dsimp [k]; omega
      have hM := hammingSphereVolume_prev_eq (Q := Q) (m := m - s) (k := k) (by omega) hk1 hkm
      have hk_sub : k - 1 = t - 1 + a - s := by dsimp [k]; omega
      rw [hk_sub] at hM
      have hden : (0 : ℝ) < ((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) := by positivity
      have hM_le : (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ) ≤
          θmax * (TauCeti.hammingSphereVolume Q (m - s) k : ℝ) := by
        have h1 : (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ) =
            ((k : ℝ) / (((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))) *
              (TauCeti.hammingSphereVolume Q (m - s) k : ℝ) := by
          rw [div_mul_eq_mul_div, eq_div_iff hden.ne']; linarith only [hM]
        rw [h1, hθ_eq]
        exact mul_le_mul_of_nonneg_right
          (sphereRatio_mono (by omega) hkkmax (by omega)) (Nat.cast_nonneg _)
      have hW_nn : (0 : ℝ) ≤ (shellW Q s a (a + d) : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hM_le hW_nn
      linarith only [hmul]
    · simp only [h, ↓reduceIte]; exact mul_nonneg hθ_nn (diagT_nonneg _ _ _ _ _ _)
  have hdiag_le : (∑ a ∈ Finset.range (s + 1),
      if 2 * a ≤ s ∧ s ≤ t - 1 + a then
        (shellW Q s a a : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
      else 0) ≤ θmax * nodeN11 Q m t s := by
    rw [nodeN11_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ by simpa using hshift_one 0 a
  have hoff_le : (∑ d ∈ Finset.Ico 1 (s + 1), ∑ a ∈ Finset.range (s + 1),
      if 2 * a + d ≤ s ∧ s ≤ t - 1 + a then
        (shellW Q s a (a + d) : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
      else 0) ≤ θmax * edgeN10 Q m t s := by
    rw [edgeN10_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ ↦ hshift_one d a
  have h00_step : (1 - θmax) * (twoBallInter Q m (t - 1) s : ℝ) ≤
      θmax * (nodeN11 Q m t s + 2 * edgeN10 Q m t s) := by
    linarith only [h00_geom, hdiag_le, hoff_le]
  have hQnn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ h1mθ]
  nlinarith only [h00_step, hQnn]

/-- **Global node–edge separation bound (Option A)**: for `3 ≤ Q`, `1 ≤ t`, `1 ≤ s < 2 * t`,
`s + t ≤ n - 1`, `θ_max < 1`, and any `lam > 0` with `4 / 3 ≤ lam ^ 2` (e.g. `lam = 6 / 5`),
bounds `c_t^{(Q)}(n, s + 1) / c_t^{(Q)}(n, s) ≤ 1 - 1 / ((1 + γ)(1 + δ))`. -/
theorem twoBallInter_ratio_optA {Q n t s : ℕ} {lam : ℝ}
    (hQ : 3 ≤ Q) (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hst : s < 2 * t) (hsn : s + t + 1 ≤ n)
    (hlam_pos : 0 < lam) (hlam_sq : (4 : ℝ) / 3 ≤ lam ^ 2)
    (hθ_lt : ((t - (s + 1) / 2 : ℕ) : ℝ) /
      ((((n - 1) - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) < 1) :
    let m := n - 1
    let kmax := t - (s + 1) / 2
    let θmax := (kmax : ℝ) / (((m - s - kmax + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))
    let β := if s % 2 = 0 then lam * Real.sqrt θmax
      else max (lam * Real.sqrt θmax)
        ((3 / (4 * lam)) * Real.sqrt θmax + 2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)))
    let γ := 2 * (θmax + β) / (1 - θmax)
    let δ := (Q : ℝ) * θmax / (1 - θmax)
    0 < (twoBallInter Q n t s : ℝ) ∧
      (twoBallInter Q n t (s + 1) : ℝ) / (twoBallInter Q n t s : ℝ) ≤
        1 - 1 / ((1 + γ) * (1 + δ)) := by
  intro m kmax θmax β γ δ
  have hm_eq : n = m + 1 := by dsimp [m]; omega
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have hθ_nn : 0 ≤ θmax := by dsimp [θmax]; positivity
  have h1mθ : 0 < 1 - θmax := by linarith only [hθ_lt]
  have hβ_nn : 0 ≤ β := by
    dsimp [β]; split_ifs
    · positivity
    · exact le_trans (by positivity) (le_max_left _ _)
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hpos : 0 < (twoBallInter Q n t s : ℝ) := by
    rw [hm_eq]; exact twoBallInter_pos_of_lt hQ ht hst (by dsimp [m]; omega)
  refine ⟨hpos, ?_⟩
  rw [hm_eq] at hpos ⊢
  refine twoBallInter_ratio_of_gamma_delta (by omega) ht (by dsimp [m]; omega) hγ_nn hδ_nn
    hpos ?_ ?_
  · have hT1_sum : ∑ a ∈ Finset.range (s + 1), diagT Q m t s 1 a ≤ β * nodeN11 Q m t s := by
      by_cases heven : s % 2 = 0
      · have hβ_eq : β = lam * Real.sqrt θmax := by dsimp [β]; simp only [heven, ↓reduceIte]
        rw [hβ_eq]
        exact optA_T1_even hQ (by dsimp [m]; omega) heven hlam_pos hlam_sq rfl
      · have hβ_eq : β = max (lam * Real.sqrt θmax)
            ((3 / (4 * lam)) * Real.sqrt θmax + 2 / (((s + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2))) := by
          dsimp [β]; simp only [heven, ↓reduceIte]
        exact optA_T1_odd hQ (by dsimp [m]; omega) heven hlam_pos hlam_sq rfl hβ_eq
    have h10_step := edgeN10_le_of_T1 (Q := Q) (m := m) (t := t) (s := s) (by omega) hst
      (by dsimp [m]; omega) rfl
    have h10' : (1 - θmax) * edgeN10 Q m t s ≤ (θmax + β) * nodeN11 Q m t s := by
      linarith only [h10_step, hT1_sum]
    dsimp only [γ]
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mθ]
    linarith only [h10']
  · exact optA_N00_le hQ ht hst (by dsimp [m]; omega) rfl hθ_lt

private lemma split_T1_le {Q m t s a₀ : ℕ} {θ₀ edgeW η₀ β : ℝ}
    (hQ : 3 ≤ Q) (hsm : s + t ≤ m) (ha0_hi : 2 * a₀ ≤ s)
    (hθ0_eq : θ₀ = if s < t + a₀ then
      ((t + a₀ - s : ℕ) : ℝ) / (((m - s - (t + a₀ - s) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) else 0)
    (hedgeW_eq : edgeW = if s < t + a₀ then
      Real.sqrt (((s - 2 * a₀ + 2 : ℕ) : ℝ) / ((s - 2 * a₀ + 1 : ℕ) : ℝ)) * Real.sqrt θ₀ else 0)
    (hη0_eq : η₀ = ((s - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)))
    (hβ_eq : β = max edgeW (edgeW / 2 + η₀)) :
    ∑ a ∈ Finset.range (s + 1), diagT Q m t s 1 a ≤ β * nodeN11 Q m t s := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have hQ2 : (0 : ℝ) < (Q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have hθ0_nn : 0 ≤ θ₀ := by rw [hθ0_eq]; split_ifs <;> positivity
  have hedgeW_nn : 0 ≤ edgeW := by rw [hedgeW_eq]; split_ifs <;> positivity
  have hη0_nn : 0 ≤ η₀ := by rw [hη0_eq]; positivity
  have hterm : ∀ a ∈ Finset.range (s + 1),
      diagT Q m t s 1 a ≤
        (if a < a₀ then (edgeW / 2) * diagT Q m t s 0 a + (edgeW / 2) * diagT Q m t s 0 (a + 1)
         else η₀ * diagT Q m t s 0 a) := by
    intro a _
    split_ifs with hlt
    · by_cases hta : s ≤ t + a
      · have ha0_gt : s < t + a₀ := by omega
        have h2a2 : 2 * a + 2 ≤ s := by omega
        have hsq := diagT1_sq_le (Q := Q) (m := m) (t := t) (s := s) (a := a)
          (by omega) (by omega) h2a2 hta
        have hθ_le : ((t + (a + 1) - s : ℕ) : ℝ) /
            (((m - s - (t + (a + 1) - s) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤ θ₀ := by
          rw [hθ0_eq]; simp only [ha0_gt, ↓reduceIte]
          exact sphereRatio_mono (by omega) (by omega) (by omega)
        have hfac_le : (((s - 2 * a : ℕ) : ℝ) / ((s - 2 * a - 1 : ℕ) : ℝ)) ≤
            (((s - 2 * a₀ + 2 : ℕ) : ℝ) / ((s - 2 * a₀ + 1 : ℕ) : ℝ)) := by
          have h1 : (0 : ℝ) < ((s - 2 * a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have h2 : (0 : ℝ) < ((s - 2 * a₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ h1 h2]
          have hnat : (s - 2 * a) * (s - 2 * a₀ + 1) ≤ (s - 2 * a₀ + 2) * (s - 2 * a - 1) := by
            set X := s - 2 * a₀ + 1
            set Y := s - 2 * a - 1
            have hX : s - 2 * a₀ + 2 = X + 1 := rfl
            have hY : s - 2 * a = Y + 1 := by dsimp [Y]; omega
            have hXY : X ≤ Y := by dsimp [X, Y]; omega
            rw [hX, hY]; nlinarith only [hXY]
          exact_mod_cast hnat
        refine amgm_weighted (diagT_nonneg _ _ _ _ _ _) (diagT_nonneg _ _ _ _ _ _)
          (by positivity) (by positivity) ?_
        have hedge_sq : 4 * (edgeW / 2) * (edgeW / 2) =
            (((s - 2 * a₀ + 2 : ℕ) : ℝ) / ((s - 2 * a₀ + 1 : ℕ) : ℝ)) * θ₀ := by
          rw [hedgeW_eq]; simp only [ha0_gt, ↓reduceIte]
          have h1 : Real.sqrt (((s - 2 * a₀ + 2 : ℕ) : ℝ) / ((s - 2 * a₀ + 1 : ℕ) : ℝ)) ^ 2 =
              ((s - 2 * a₀ + 2 : ℕ) : ℝ) / ((s - 2 * a₀ + 1 : ℕ) : ℝ) :=
            Real.sq_sqrt (by positivity)
          have h2 : Real.sqrt θ₀ ^ 2 = θ₀ := Real.sq_sqrt hθ0_nn
          nlinarith only [h1, h2]
        rw [hedge_sq]
        refine hsq.trans ?_
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (diagT_nonneg _ _ _ _ _ _) (diagT_nonneg _ _ _ _ _ _))
        exact mul_le_mul hfac_le hθ_le (by positivity) (by positivity)
      · simp only [diagT_eq_ite]
        simp only [show ¬(2 * a + 1 ≤ s ∧ s ≤ t + a) by omega, ↓reduceIte]
        exact add_nonneg (mul_nonneg (by positivity) (diagT_nonneg _ _ _ _ _ _))
          (mul_nonneg (by positivity) (diagT_nonneg _ _ _ _ _ _))
    · by_cases h2a1 : 2 * a + 1 ≤ s
      · refine (diagT1_le_linear (Q := Q) hQ h2a1).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (diagT_nonneg _ _ _ _ _ _)
        rw [hη0_eq]
        have h1 : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2) := by positivity
        have h2 : (0 : ℝ) < ((a₀ + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2) := by positivity
        rw [div_le_div_iff₀ h1 h2]
        have hle1 : ((s - 2 * a : ℕ) : ℝ) ≤ ((s - 2 * a₀ : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have hle2 : ((a₀ + 1 : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have h12 := mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right h12 hQ2.le
        linarith only [hmul]
      · simp only [diagT_eq_ite]
        simp only [show ¬(2 * a + 1 ≤ s ∧ s ≤ t + a) by omega, ↓reduceIte]
        exact mul_nonneg hη0_nn (diagT_nonneg _ _ _ _ _ _)
  have hsum1 := Finset.sum_le_sum hterm
  have hrew : ∀ a ∈ Finset.range (s + 1),
      (if a < a₀ then (edgeW / 2) * diagT Q m t s 0 a + (edgeW / 2) * diagT Q m t s 0 (a + 1)
       else η₀ * diagT Q m t s 0 a) =
      (if a < a₀ then (edgeW / 2) * diagT Q m t s 0 a else η₀ * diagT Q m t s 0 a) +
      (if a < a₀ then (edgeW / 2) * diagT Q m t s 0 (a + 1) else 0) := fun a _ ↦ by
    split_ifs <;> ring
  have hshift : ∑ a ∈ Finset.range (s + 1),
      (if a < a₀ then (edgeW / 2) * diagT Q m t s 0 (a + 1) else 0) =
      ∑ a ∈ Finset.range (s + 1),
        (if 1 ≤ a ∧ a ≤ a₀ then (edgeW / 2) * diagT Q m t s 0 a else 0) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [show ¬ s < a₀ by omega, show ¬ (1 ≤ 0 ∧ 0 ≤ a₀) by omega, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : a < a₀ <;>
      simp [h, show 1 ≤ a + 1 by omega, show a + 1 ≤ a₀ ↔ a < a₀ by omega]
  have hsplit : ∑ a ∈ Finset.range (s + 1),
      (if a < a₀ then (edgeW / 2) * diagT Q m t s 0 a + (edgeW / 2) * diagT Q m t s 0 (a + 1)
       else η₀ * diagT Q m t s 0 a) ≤
      ∑ a ∈ Finset.range (s + 1), β * diagT Q m t s 0 a := by
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hle1 : edgeW ≤ β := by rw [hβ_eq]; exact le_max_left _ _
    have hle2 : edgeW / 2 + η₀ ≤ β := by rw [hβ_eq]; exact le_max_right _ _
    have hTnn := diagT_nonneg Q m t s 0 a
    split_ifs <;> nlinarith only [hle1, hle2, hedgeW_nn, hη0_nn, hTnn]
  rw [← Finset.mul_sum] at hsplit
  exact hsum1.trans hsplit

private lemma split_T2_le {Q m t s a₀ : ℕ} {θ₀ φ₀ ψ : ℝ}
    (hQ : 3 ≤ Q) (hsm : s + t ≤ m) (ha0_hi : 2 * a₀ ≤ s)
    (hθ0_eq : θ₀ = if s < t + a₀ then
      ((t + a₀ - s : ℕ) : ℝ) / (((m - s - (t + a₀ - s) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) else 0)
    (hφ0_eq : φ₀ = ((s - 2 * a₀ : ℕ) : ℝ) * ((s - 2 * a₀ - 1 : ℕ) : ℝ) /
      ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * ((Q : ℝ) - 2) ^ 2))
    (hψ_eq : ψ = θ₀ + φ₀) :
    ∑ a ∈ Finset.range (s + 1), diagT Q m t s 2 a ≤ ψ * nodeN11 Q m t s := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have hQ2 : (0 : ℝ) < (Q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have hθ0_nn : 0 ≤ θ₀ := by rw [hθ0_eq]; split_ifs <;> positivity
  have hφ0_nn : 0 ≤ φ₀ := by rw [hφ0_eq]; positivity
  have hterm : ∀ a ∈ Finset.range (s + 1),
      diagT Q m t s 2 a ≤
        (if a < a₀ then θ₀ * diagT Q m t s 0 (a + 1) else φ₀ * diagT Q m t s 0 a) := by
    intro a _
    split_ifs with hlt
    · by_cases h : 2 * a + 2 ≤ s ∧ s ≤ t + a
      · have ha0_gt : s < t + a₀ := by omega
        have h'1 : 2 * (a + 1) ≤ s := by omega
        have h'2 : s ≤ t + (a + 1) := by omega
        simp only [diagT_eq_ite, add_zero, h, h'1, h'2, and_self, ↓reduceIte]
        have hW : (shellW Q s a (a + 2) : ℝ) ≤ (shellW Q s (a + 1) (a + 1) : ℝ) := by
          exact_mod_cast (by
            have := shellW_step_two (Q := Q) (s := s) (a := a) (d := 2) le_rfl h.1
            simpa [show a + 2 - 1 = a + 1 by omega] using this)
        set k := t + (a + 1) - s
        have hM := hammingSphereVolume_prev_eq (Q := Q) (m := m - s) (k := k) (by omega)
          (by dsimp [k]; omega) (by dsimp [k]; omega)
        rw [show k - 1 = t + a - s by dsimp [k]; omega] at hM
        have hden : (0 : ℝ) < ((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) := by
          have : (0 : ℝ) < ((m - s - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by dsimp [k]; omega)
          positivity
        have hθ_le : (k : ℝ) / (((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤ θ₀ := by
          rw [hθ0_eq]; simp only [ha0_gt, ↓reduceIte]
          exact sphereRatio_mono (by omega) (by dsimp [k]; omega) (by omega)
        have hM_le : (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ) ≤
            θ₀ * (TauCeti.hammingSphereVolume Q (m - s) k : ℝ) := by
          have h1 : (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ) =
              ((k : ℝ) / (((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))) *
                (TauCeti.hammingSphereVolume Q (m - s) k : ℝ) := by
            rw [div_mul_eq_mul_div, eq_div_iff hden.ne']; linarith only [hM]
          rw [h1]
          exact mul_le_mul_of_nonneg_right hθ_le (Nat.cast_nonneg _)
        calc (shellW Q s a (a + 2) : ℝ) *
                (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ)
            ≤ (shellW Q s (a + 1) (a + 1) : ℝ) *
                (θ₀ * (TauCeti.hammingSphereVolume Q (m - s) k : ℝ)) :=
              mul_le_mul hW hM_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ = θ₀ * ((shellW Q s (a + 1) (a + 1) : ℝ) *
                (TauCeti.hammingSphereVolume Q (m - s) k : ℝ)) := by ring
      · simp only [diagT_eq_ite, h, ↓reduceIte]
        exact mul_nonneg hθ0_nn (diagT_nonneg _ _ _ _ _ _)
    · by_cases h : 2 * a + 2 ≤ s ∧ s ≤ t + a
      · have h'1 : 2 * a ≤ s := by omega
        simp only [diagT_eq_ite, add_zero, h, h'1, and_self, ↓reduceIte]
        have hW_eq : (a + 1) * (a + 2) * (Q - 2) ^ 2 * shellW Q s a (a + 2) =
            (s - 2 * a) * (s - 2 * a - 1) * shellW Q s a a := by
          simp only [shellW_eq_choose_mul]
          have h1 := Nat.choose_succ_right_eq (s - a) (a + 1)
          have h2 := Nat.choose_succ_right_eq (s - a) a
          rw [show s - a - (a + 1) = s - 2 * a - 1 by omega] at h1
          rw [show s - a - a = s - 2 * a by omega] at h2
          have hpow : (Q - 2) ^ 2 * (Q - 2) ^ (s - a - (a + 2)) = (Q - 2) ^ (s - a - a) := by
            rw [← pow_add]; congr 1; omega
          calc (a + 1) * (a + 2) * (Q - 2) ^ 2 *
                  (s.choose a * (s - a).choose (a + 2) * (Q - 2) ^ (s - a - (a + 2)))
              = s.choose a * ((s - a).choose (a + 2) * (a + 2) * (a + 1)) *
                  ((Q - 2) ^ 2 * (Q - 2) ^ (s - a - (a + 2))) := by ring
            _ = s.choose a * (((s - a).choose (a + 1) * (a + 1)) * (s - 2 * a - 1)) *
                  (Q - 2) ^ (s - a - a) := by rw [h1, hpow]; ring
            _ = (s - 2 * a) * (s - 2 * a - 1) *
                  (s.choose a * (s - a).choose a * (Q - 2) ^ (s - a - a)) := by rw [h2]; ring
        have hW_real : (((a + 1 : ℕ) : ℝ) * ((a + 2 : ℕ) : ℝ) * ((Q : ℝ) - 2) ^ 2) *
            (shellW Q s a (a + 2) : ℝ) =
            ((s - 2 * a : ℕ) : ℝ) * ((s - 2 * a - 1 : ℕ) : ℝ) * (shellW Q s a a : ℝ) := by
          have hc : (((a + 1) * (a + 2) * (Q - 2) ^ 2 * shellW Q s a (a + 2) : ℕ) : ℝ) =
              (((s - 2 * a) * (s - 2 * a - 1) * shellW Q s a a : ℕ) : ℝ) := by
            exact_mod_cast hW_eq
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_sub (show 2 ≤ Q by omega), Nat.cast_ofNat,
            Nat.cast_mul, Nat.cast_mul] at hc
          linarith only [hc]
        have hW_le : (shellW Q s a (a + 2) : ℝ) ≤ φ₀ * (shellW Q s a a : ℝ) := by
          have hden : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) * ((a + 2 : ℕ) : ℝ) * ((Q : ℝ) - 2) ^ 2 := by
            positivity
          have hdiv : (shellW Q s a (a + 2) : ℝ) =
              (((s - 2 * a : ℕ) : ℝ) * ((s - 2 * a - 1 : ℕ) : ℝ) /
                (((a + 1 : ℕ) : ℝ) * ((a + 2 : ℕ) : ℝ) * ((Q : ℝ) - 2) ^ 2)) *
                (shellW Q s a a : ℝ) := by
            rw [div_mul_eq_mul_div, eq_div_iff hden.ne']; linarith only [hW_real]
          rw [hdiv]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          rw [hφ0_eq, div_le_div_iff₀ hden (by positivity)]
          have hle1 : ((s - 2 * a : ℕ) : ℝ) ≤ ((s - 2 * a₀ : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hle2 : ((s - 2 * a - 1 : ℕ) : ℝ) ≤ ((s - 2 * a₀ - 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (by omega)
          have hle3 : ((a₀ + 1 : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hle4 : ((a₀ + 1 : ℕ) : ℝ) ≤ ((a + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hprod1 := mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hprod2 : ((a₀ + 1 : ℕ) : ℝ) ^ 2 ≤ ((a + 1 : ℕ) : ℝ) * ((a + 2 : ℕ) : ℝ) := by
            rw [sq]; exact mul_le_mul hle3 hle4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hprod := mul_le_mul hprod1 hprod2 (sq_nonneg _) (by positivity)
          have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg ((Q : ℝ) - 2))
          linarith only [hmul]
        have hM_nn : (0 : ℝ) ≤ (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ) :=
          Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_right hW_le hM_nn
        linarith only [hmul]
      · simp only [diagT_eq_ite, h, ↓reduceIte]
        exact mul_nonneg hφ0_nn (diagT_nonneg _ _ _ _ _ _)
  have hsum1 := Finset.sum_le_sum hterm
  have hrew : ∀ a ∈ Finset.range (s + 1),
      (if a < a₀ then θ₀ * diagT Q m t s 0 (a + 1) else φ₀ * diagT Q m t s 0 a) =
      (if a < a₀ then θ₀ * diagT Q m t s 0 (a + 1) else 0) +
      (if a < a₀ then 0 else φ₀ * diagT Q m t s 0 a) := fun a _ ↦ by split_ifs <;> ring
  have hshift : ∑ a ∈ Finset.range (s + 1),
      (if a < a₀ then θ₀ * diagT Q m t s 0 (a + 1) else 0) =
      ∑ a ∈ Finset.range (s + 1),
        (if 1 ≤ a ∧ a ≤ a₀ then θ₀ * diagT Q m t s 0 a else 0) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [show ¬ s < a₀ by omega, show ¬ (1 ≤ 0 ∧ 0 ≤ a₀) by omega, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : a < a₀ <;>
      simp [h, show 1 ≤ a + 1 by omega, show a + 1 ≤ a₀ ↔ a < a₀ by omega]
  have hsplit : ∑ a ∈ Finset.range (s + 1),
      (if a < a₀ then θ₀ * diagT Q m t s 0 (a + 1) else φ₀ * diagT Q m t s 0 a) ≤
      ∑ a ∈ Finset.range (s + 1), ψ * diagT Q m t s 0 a := by
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hTnn := diagT_nonneg Q m t s 0 a
    rw [hψ_eq]
    split_ifs <;> nlinarith only [hθ0_nn, hφ0_nn, hTnn]
  rw [← Finset.mul_sum] at hsplit
  exact hsum1.trans hsplit

private lemma split_N00_le {Q m t s a₀ : ℕ} {θmax θ₀ φ₀ ψ : ℝ}
    (hQ : 3 ≤ Q) (ht : 1 ≤ t) (hst : s < 2 * t) (hsm : s + t ≤ m)
    (ha0_hi : 2 * a₀ ≤ s)
    (hθ_eq : θmax = ((t - (s + 1) / 2 : ℕ) : ℝ) /
      (((m - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)))
    (hθ_lt : θmax < 1)
    (hθ0_eq : θ₀ = if s < t + a₀ then
      ((t + a₀ - s : ℕ) : ℝ) / (((m - s - (t + a₀ - s) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) else 0)
    (hφ0_eq : φ₀ = ((s - 2 * a₀ : ℕ) : ℝ) * ((s - 2 * a₀ - 1 : ℕ) : ℝ) /
      ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * ((Q : ℝ) - 2) ^ 2))
    (hψ_eq : ψ = θ₀ + φ₀) :
    (Q : ℝ) * (twoBallInter Q m (t - 1) s : ℝ) ≤
      ((Q : ℝ) * ψ / (1 - θmax)) * (nodeN11 Q m t s + 2 * edgeN10 Q m t s) := by
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have hQ2 : (0 : ℝ) < (Q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have h1mθ : 0 < 1 - θmax := by linarith only [hθ_lt]
  have hθ0_nn : 0 ≤ θ₀ := by rw [hθ0_eq]; split_ifs <;> positivity
  have hφ0_nn : 0 ≤ φ₀ := by rw [hφ0_eq]; positivity
  have h00_geom := N00_le_geom_sum (Q := Q) (m := m) (t := t) (s := s) (by omega) ht hst
    (by omega) hθ_eq
  have hline : ∀ d : ℕ,
      (∑ a ∈ Finset.range (s + 1),
        if 2 * a + d ≤ s ∧ s ≤ t - 1 + a then
          (shellW Q s a (a + d) : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
        else 0) ≤
      ψ * ∑ a ∈ Finset.range (s + 1), diagT Q m t s d a := by
    intro d
    have hterm : ∀ a ∈ Finset.range (s + 1),
        (if 2 * a + d ≤ s ∧ s ≤ t - 1 + a then
          (shellW Q s a (a + d) : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
        else 0) ≤
        (if a ≤ a₀ then θ₀ * diagT Q m t s d a else φ₀ * diagT Q m t s d (a - 1)) := by
      intro a _
      split_ifs with hcond hle hle
      · have ha0_gt : s < t + a₀ := by omega
        have hcond' : 2 * a + d ≤ s ∧ s ≤ t + a := ⟨hcond.1, by omega⟩
        simp only [diagT_eq_ite, hcond', and_self, ↓reduceIte]
        set k := t + a - s
        have hM := hammingSphereVolume_prev_eq (Q := Q) (m := m - s) (k := k) (by omega)
          (by dsimp [k]; omega) (by dsimp [k]; omega)
        rw [show k - 1 = t - 1 + a - s by dsimp [k]; omega] at hM
        have hden : (0 : ℝ) < ((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) := by
          have : (0 : ℝ) < ((m - s - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by dsimp [k]; omega)
          positivity
        have hθ_le : (k : ℝ) / (((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤ θ₀ := by
          rw [hθ0_eq]; simp only [ha0_gt, ↓reduceIte]
          exact sphereRatio_mono (by omega) (by dsimp [k]; omega) (by omega)
        have hM_le : (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ) ≤
            θ₀ * (TauCeti.hammingSphereVolume Q (m - s) k : ℝ) := by
          have h1 : (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ) =
              ((k : ℝ) / (((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))) *
                (TauCeti.hammingSphereVolume Q (m - s) k : ℝ) := by
            rw [div_mul_eq_mul_div, eq_div_iff hden.ne']; linarith only [hM]
          rw [h1]
          exact mul_le_mul_of_nonneg_right hθ_le (Nat.cast_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg (shellW Q s a (a + d)))
        linarith only [hmul]
      · have ha1 : 1 ≤ a := by omega
        have hb1 : 1 ≤ a + d := by omega
        have hcond' : 2 * (a - 1) + d ≤ s ∧ s ≤ t + (a - 1) := ⟨by omega, by omega⟩
        simp only [diagT_eq_ite]
        simp only [hcond', and_self, ↓reduceIte, show a - 1 + d = a + d - 1 by omega,
          show t + (a - 1) - s = t - 1 + a - s by omega]
        have hW_eq := shellW_back_shift (Q := Q) (s := s) (a := a) (b := a + d) ha1 hb1 (by omega)
        have hW_real : ((a : ℝ) * ((a + d : ℕ) : ℝ) * ((Q : ℝ) - 2) ^ 2) *
            (shellW Q s a (a + d) : ℝ) =
            ((s - a - (a + d) + 2 : ℕ) : ℝ) * ((s - a - (a + d) + 1 : ℕ) : ℝ) *
              (shellW Q s (a - 1) (a + d - 1) : ℝ) := by
          have hc : ((a * (a + d) * (Q - 2) ^ 2 * shellW Q s a (a + d) : ℕ) : ℝ) =
              (((s - a - (a + d) + 2) * (s - a - (a + d) + 1) *
                shellW Q s (a - 1) (a + d - 1) : ℕ) : ℝ) := by exact_mod_cast hW_eq
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_sub (show 2 ≤ Q by omega), Nat.cast_ofNat,
            Nat.cast_mul, Nat.cast_mul] at hc
          linarith only [hc]
        have hW_le : (shellW Q s a (a + d) : ℝ) ≤ φ₀ * (shellW Q s (a - 1) (a + d - 1) : ℝ) := by
          have hden : (0 : ℝ) < (a : ℝ) * ((a + d : ℕ) : ℝ) * ((Q : ℝ) - 2) ^ 2 := by positivity
          have hdiv : (shellW Q s a (a + d) : ℝ) =
              (((s - a - (a + d) + 2 : ℕ) : ℝ) * ((s - a - (a + d) + 1 : ℕ) : ℝ) /
                ((a : ℝ) * ((a + d : ℕ) : ℝ) * ((Q : ℝ) - 2) ^ 2)) *
                (shellW Q s (a - 1) (a + d - 1) : ℝ) := by
            rw [div_mul_eq_mul_div, eq_div_iff hden.ne']; linarith only [hW_real]
          rw [hdiv]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          rw [hφ0_eq, div_le_div_iff₀ hden (by positivity)]
          have hle1 : ((s - a - (a + d) + 2 : ℕ) : ℝ) ≤ ((s - 2 * a₀ : ℕ) : ℝ) :=
            Nat.cast_le.mpr (by omega)
          have hle2 : ((s - a - (a + d) + 1 : ℕ) : ℝ) ≤ ((s - 2 * a₀ - 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (by omega)
          have hle3 : ((a₀ + 1 : ℕ) : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (by omega)
          have hle4 : ((a₀ + 1 : ℕ) : ℝ) ≤ ((a + d : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hprod1 := mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hprod2 : ((a₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (a : ℝ) * ((a + d : ℕ) : ℝ) := by
            rw [sq]; exact mul_le_mul hle3 hle4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hprod := mul_le_mul hprod1 hprod2 (sq_nonneg _) (by positivity)
          have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg ((Q : ℝ) - 2))
          linarith only [hmul]
        have hM_nn : (0 : ℝ) ≤ (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ) :=
          Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_right hW_le hM_nn
        linarith only [hmul]
      · exact mul_nonneg hθ0_nn (diagT_nonneg _ _ _ _ _ _)
      · exact mul_nonneg hφ0_nn (diagT_nonneg _ _ _ _ _ _)
    have hsum1 := Finset.sum_le_sum hterm
    have hrew : ∀ a ∈ Finset.range (s + 1),
        (if a ≤ a₀ then θ₀ * diagT Q m t s d a else φ₀ * diagT Q m t s d (a - 1)) =
        (if a ≤ a₀ then θ₀ * diagT Q m t s d a else 0) +
        (if a₀ < a then φ₀ * diagT Q m t s d (a - 1) else 0) := fun a _ ↦ by
      by_cases h : a ≤ a₀
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    have hshift : ∑ a ∈ Finset.range (s + 1),
        (if a₀ < a then φ₀ * diagT Q m t s d (a - 1) else 0) ≤
        ∑ a ∈ Finset.range (s + 1),
          (if a₀ ≤ a then φ₀ * diagT Q m t s d a else 0) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [show ¬ a₀ < 0 by omega, ↓reduceIte, add_zero]
      have hlast_nn : 0 ≤ (if a₀ ≤ s then φ₀ * diagT Q m t s d s else 0) := by
        split_ifs <;> [exact mul_nonneg hφ0_nn (diagT_nonneg _ _ _ _ _ _); exact le_rfl]
      have hsub_eq : ∑ k ∈ Finset.range s,
          (if a₀ < k + 1 then φ₀ * diagT Q m t s d (k + 1 - 1) else 0) =
          ∑ k ∈ Finset.range s, (if a₀ ≤ k then φ₀ * diagT Q m t s d k else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      rw [hsub_eq]; linarith only [hlast_nn]
    have hcomb : (∑ a ∈ Finset.range (s + 1), (if a ≤ a₀ then θ₀ * diagT Q m t s d a else 0)) +
        (∑ a ∈ Finset.range (s + 1), (if a₀ ≤ a then φ₀ * diagT Q m t s d a else 0)) ≤
        ∑ a ∈ Finset.range (s + 1), ψ * diagT Q m t s d a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hTnn := diagT_nonneg Q m t s d a
      rw [hψ_eq]
      split_ifs <;> nlinarith only [hθ0_nn, hφ0_nn, hTnn]
    have hsplit : ∑ a ∈ Finset.range (s + 1),
        (if a ≤ a₀ then θ₀ * diagT Q m t s d a else φ₀ * diagT Q m t s d (a - 1)) ≤
        ∑ a ∈ Finset.range (s + 1), ψ * diagT Q m t s d a := by
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
      linarith only [hshift, hcomb]
    rw [← Finset.mul_sum] at hsplit
    exact hsum1.trans hsplit
  have hdiag_le : (∑ a ∈ Finset.range (s + 1),
      if 2 * a ≤ s ∧ s ≤ t - 1 + a then
        (shellW Q s a a : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
      else 0) ≤ ψ * nodeN11 Q m t s := by
    simpa [nodeN11_eq_sum] using hline 0
  have hoff_le : (∑ d ∈ Finset.Ico 1 (s + 1), ∑ a ∈ Finset.range (s + 1),
      if 2 * a + d ≤ s ∧ s ≤ t - 1 + a then
        (shellW Q s a (a + d) : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
      else 0) ≤ ψ * edgeN10 Q m t s := by
    rw [edgeN10_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ ↦ hline d
  have h00_step : (1 - θmax) * (twoBallInter Q m (t - 1) s : ℝ) ≤
      ψ * (nodeN11 Q m t s + 2 * edgeN10 Q m t s) := by
    linarith only [h00_geom, hdiag_le, hoff_le]
  have hQnn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ h1mθ]
  nlinarith only [h00_step, hQnn]

/-- **Split-at-`a₀` node–edge separation bound**: for `3 ≤ Q`, `1 ≤ t`, `s < 2 * t`,
`s + t + 1 ≤ n`, `θ_max < 1`, and ANY split index `a₀` with `2 * a₀ ≤ s`,
bounds `c_t^{(Q)}(n, s + 1) / c_t^{(Q)}(n, s) ≤ 1 - 1 / ((1 + γ)(1 + δ))`. -/
theorem twoBallInter_ratio_split {Q n t s a₀ : ℕ}
    (hQ : 3 ≤ Q) (ht : 1 ≤ t) (hst : s < 2 * t) (hsn : s + t + 1 ≤ n)
    (ha0_hi : 2 * a₀ ≤ s)
    (hθ_lt : ((t - (s + 1) / 2 : ℕ) : ℝ) /
      ((((n - 1) - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) < 1) :
    let m := n - 1
    let kmax := t - (s + 1) / 2
    let θmax := (kmax : ℝ) / (((m - s - kmax + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))
    let k₀ := t + a₀ - s
    let θ₀ := if s < t + a₀ then
      (k₀ : ℝ) / (((m - s - k₀ + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) else 0
    let edgeW := if s < t + a₀ then
      Real.sqrt (((s - 2 * a₀ + 2 : ℕ) : ℝ) / ((s - 2 * a₀ + 1 : ℕ) : ℝ)) * Real.sqrt θ₀ else 0
    let η₀ := ((s - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2))
    let φ₀ := ((s - 2 * a₀ : ℕ) : ℝ) * ((s - 2 * a₀ - 1 : ℕ) : ℝ) /
      ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * ((Q : ℝ) - 2) ^ 2)
    let β := max edgeW (edgeW / 2 + η₀)
    let ψ := θ₀ + φ₀
    let γ := 2 * (ψ + β) / (1 - θmax)
    let δ := (Q : ℝ) * ψ / (1 - θmax)
    0 < (twoBallInter Q n t s : ℝ) ∧
      (twoBallInter Q n t (s + 1) : ℝ) / (twoBallInter Q n t s : ℝ) ≤
        1 - 1 / ((1 + γ) * (1 + δ)) := by
  intro m kmax θmax k₀ θ₀ edgeW η₀ φ₀ β ψ γ δ
  have hm_eq : n = m + 1 := by dsimp [m]; omega
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have hQ2 : (0 : ℝ) < (Q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have h1mθ : 0 < 1 - θmax := by linarith only [hθ_lt]
  have hθ0_nn : 0 ≤ θ₀ := by dsimp [θ₀]; split_ifs <;> positivity
  have hedgeW_nn : 0 ≤ edgeW := by dsimp [edgeW]; split_ifs <;> positivity
  have hφ0_nn : 0 ≤ φ₀ := by dsimp [φ₀]; positivity
  have hβ_nn : 0 ≤ β := le_trans hedgeW_nn (le_max_left _ _)
  have hψ_nn : 0 ≤ ψ := add_nonneg hθ0_nn hφ0_nn
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hpos : 0 < (twoBallInter Q n t s : ℝ) := by
    rw [hm_eq]; exact twoBallInter_pos_of_lt hQ ht hst (by dsimp [m]; omega)
  refine ⟨hpos, ?_⟩
  rw [hm_eq] at hpos ⊢
  refine twoBallInter_ratio_of_gamma_delta (by omega) ht (by dsimp [m]; omega) hγ_nn hδ_nn
    hpos ?_ ?_
  · have hT1_sum := split_T1_le (Q := Q) (m := m) (t := t) (s := s) (a₀ := a₀)
      (θ₀ := θ₀) (edgeW := edgeW) (η₀ := η₀) (β := β) hQ (by dsimp [m]; omega) ha0_hi
      rfl rfl rfl rfl
    have hT2_sum := split_T2_le (Q := Q) (m := m) (t := t) (s := s) (a₀ := a₀)
      (θ₀ := θ₀) (φ₀ := φ₀) (ψ := ψ) hQ (by dsimp [m]; omega) ha0_hi rfl rfl rfl
    have h10_step := edgeN10_le_of_T1_T2 (Q := Q) (m := m) (t := t) (s := s) (by omega) hst
      (by dsimp [m]; omega) rfl
    have h10' : (1 - θmax) * edgeN10 Q m t s ≤ (ψ + β) * nodeN11 Q m t s := by
      linarith only [h10_step, hT1_sum, hT2_sum]
    dsimp only [γ]
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mθ]
    linarith only [h10']
  · exact split_N00_le (Q := Q) (m := m) (t := t) (s := s) (a₀ := a₀)
      (θmax := θmax) (θ₀ := θ₀) (φ₀ := φ₀) (ψ := ψ) hQ ht hst (by dsimp [m]; omega) ha0_hi
      rfl hθ_lt rfl rfl rfl

/-- **Pure-tail node–edge separation bound** (`a₀ = s - t`, for `t ≤ s < 2 * t`):
specializes `twoBallInter_ratio_split` to `a₀ = s - t`, yielding a purely rational bound with
`θ₀ = 0` and `edgeW = 0`. -/
theorem twoBallInter_ratio_tail {Q n t s : ℕ}
    (hQ : 3 ≤ Q) (ht : 1 ≤ t) (hts : t ≤ s) (hst : s < 2 * t) (hsn : s + t + 1 ≤ n)
    (hθ_lt : ((t - (s + 1) / 2 : ℕ) : ℝ) /
      ((((n - 1) - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) < 1) :
    let m := n - 1
    let kmax := t - (s + 1) / 2
    let θmax := (kmax : ℝ) / (((m - s - kmax + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))
    let d := 2 * t - s
    let a₁ := s - t + 1
    let η := (d : ℝ) / ((a₁ : ℝ) * ((Q : ℝ) - 2))
    let φ := (d : ℝ) * ((d - 1 : ℕ) : ℝ) / (((a₁ : ℝ) ^ 2) * ((Q : ℝ) - 2) ^ 2)
    let γ := 2 * (φ + η) / (1 - θmax)
    let δ := (Q : ℝ) * φ / (1 - θmax)
    0 < (twoBallInter Q n t s : ℝ) ∧
      (twoBallInter Q n t (s + 1) : ℝ) / (twoBallInter Q n t s : ℝ) ≤
        1 - 1 / ((1 + γ) * (1 + δ)) := by
  have h := twoBallInter_ratio_split (Q := Q) (n := n) (t := t) (s := s) (a₀ := s - t)
    hQ ht hst hsn (by omega) hθ_lt
  have hnot : ¬ s < t + (s - t) := by omega
  have hsub1 : s - 2 * (s - t) = 2 * t - s := by omega
  have hsub2 : s - 2 * (s - t) - 1 = 2 * t - s - 1 := by omega
  have hQ2 : (0 : ℝ) < (Q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith only [this]
  have hη_nn : (0 : ℝ) ≤ ((2 * t - s : ℕ) : ℝ) / ((((s - t : ℕ) : ℝ) + 1) * ((Q : ℝ) - 2)) := by
    positivity
  simpa [hnot, hsub1, hsub2, max_eq_right hη_nn] using h

end NodeEdgeBounds

end Papers.arxiv_2606_22538
