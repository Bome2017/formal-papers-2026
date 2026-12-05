module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.Defs
public import Papers.arxiv_2609_26134.MomentsAndDelta
public import Papers.arxiv_2609_26134.ExactSeamCore
public import Papers.arxiv_2609_26134.ExactSeamBridges
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Orbit-Ratio and Seam-Boundary Extraction Bridges for `runSeamCheck`

This module extracts `StrictAdjOrbitIneq`, `StrictDisOrbitIneq`, adjacent-step ratio monotonicity
(`adjStepOk_extract`), the $n = 81$ seam bridge (`leaf_bridge_81`), and the twelve-decimal
disjoint-ratio enclosure at $n = 1200$ (`leaf_disp_1200`) from `LeafBoundsOk`, `leafCheck`, and
`adjStepOk`, strictly under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_26134

private theorem div_le_div_of_scaled {T2 a b c d : ℝ} (hT2 : 0 < T2)
    (hb : 0 < b) (hd : 0 < d) (hc : 0 ≤ c)
    (hnum : a ≤ c * T2) (hden : d * T2 ≤ b) : a / b ≤ c / d := by
  rw [div_le_div_iff₀ hb hd, ← mul_le_mul_iff_left₀ hT2]
  calc (a * d) * T2 = a * (d * T2) := mul_assoc _ _ _
    _ ≤ (c * T2) * b := mul_le_mul hnum hden (mul_nonneg hd.le hT2.le) (mul_nonneg hc hT2.le)
    _ = (c * b) * T2 := by ring

private theorem div_le_div_of_scaled' {T2 a b c d : ℝ} (hT2 : 0 < T2)
    (hb : 0 < b) (hd : 0 < d) (ha : 0 ≤ a)
    (hnum : a * T2 ≤ c) (hden : d ≤ b * T2) : a / b ≤ c / d := by
  rw [div_le_div_iff₀ hb hd, ← mul_le_mul_iff_left₀ hT2]
  calc (a * d) * T2 = (a * T2) * d := by ring
    _ ≤ c * (b * T2) := mul_le_mul hnum hden hd.le ((mul_nonneg ha hT2.le).trans hnum)
    _ = (c * b) * T2 := by ring

private theorem leaf_ratio_setup {n : ℕ} {r : LeafRec} (hn7 : 7 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r) :
    ((r.vl : ℝ) * seamScaleFactor n ≤ (forestCount n : ℝ) ∧
      (forestCount n : ℝ) ≤ (r.vh : ℝ) * seamScaleFactor n) ∧
    ((r.sl : ℝ) * seamScaleFactor n ≤ (sumComp n : ℝ) ∧
      (sumComp n : ℝ) ≤ (r.sh : ℝ) * seamScaleFactor n) ∧
    ((r.fl : ℝ) * seamScaleFactor n ≤ (sumCompFalling n : ℝ) ∧
      (sumCompFalling n : ℝ) ≤ (r.fh : ℝ) * seamScaleFactor n) ∧
    0 < seamScaleFactor n ∧ 0 < seamScaleFactor n ^ 2 ∧
    0 ≤ (n : ℝ) - 1 ∧ 0 < (n : ℝ) - 2 ∧ 0 < (n : ℝ) - 3 := by
  have hs := leafBoundsOk_scaled (by omega) hn12 hb
  have hT := seamScaleFactor_pos n
  have hT2 : 0 < seamScaleFactor n ^ 2 := sq_pos_of_pos hT
  have hn_r : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2, hT, hT2,
    by linarith only [hn_r], by linarith only [hn_r], by linarith only [hn_r]⟩

private theorem adj_hi_real_le {n : ℕ} {r : LeafRec} (hn7 : 7 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r) (hsh : r.sh < n * r.vl) (hsl : (n + 2) * r.sl ≤ 3 * n * r.vh) :
    (adjForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 ≤
      ((n : ℝ) * ((n : ℝ) - 1) * (3 * (n : ℝ) * (r.vh : ℝ) - ((n : ℝ) + 2) * (r.sl : ℝ)) *
        (r.vh : ℝ)) /
      (2 * ((n : ℝ) - 2) * ((n : ℝ) * (r.vl : ℝ) - (r.sh : ℝ)) ^ 2) := by
  obtain ⟨hv, hsc, _, hT, hT2, hn1, hn2p, _⟩ := leaf_ratio_setup hn7 hn12 hb
  have hsh_ltR : (r.sh : ℝ) < (n : ℝ) * (r.vl : ℝ) := by exact_mod_cast hsh
  have hslR : ((n : ℝ) + 2) * (r.sl : ℝ) ≤ 3 * (n : ℝ) * (r.vh : ℝ) := by exact_mod_cast hsl
  have hden_pos_r : 0 < 2 * ((n : ℝ) - 2) * ((n : ℝ) * (r.vl : ℝ) - (r.sh : ℝ)) ^ 2 :=
    mul_pos (mul_pos two_pos hn2p) (sq_pos_of_pos (sub_pos.mpr hsh_ltR))
  have hden_pos_ex :
      0 < 2 * ((n : ℝ) - 2) * ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2 :=
    mul_pos (mul_pos two_pos hn2p) (sq_pos_of_pos (nat_mul_forestCount_sub_sumComp_pos (by omega)))
  have h_num_le : 3 * (n : ℝ) * (forestCount n : ℝ) - ((n : ℝ) + 2) * (sumComp n : ℝ) ≤
      (3 * (n : ℝ) * (r.vh : ℝ) - ((n : ℝ) + 2) * (r.sl : ℝ)) * seamScaleFactor n := by
    have h1 : 3 * (n : ℝ) * (forestCount n : ℝ) ≤
        3 * (n : ℝ) * ((r.vh : ℝ) * seamScaleFactor n) :=
      mul_le_mul_of_nonneg_left hv.2 (by positivity)
    have h2 : ((n : ℝ) + 2) * ((r.sl : ℝ) * seamScaleFactor n) ≤
        ((n : ℝ) + 2) * (sumComp n : ℝ) :=
      mul_le_mul_of_nonneg_left hsc.1 (by positivity)
    linarith only [h1, h2]
  have h_num_nn : 0 ≤ 3 * (n : ℝ) * (forestCount n : ℝ) - ((n : ℝ) + 2) * (sumComp n : ℝ) := by
    have ha := mul_adjForestCount_real_eq (by omega : 3 ≤ n)
    have hp : 0 < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
      mul_pos (mul_pos (by positivity) (by linarith only [hn2p])) hn2p
    have hmul : 0 ≤ 2 * (3 * (n : ℝ) * (forestCount n : ℝ) - ((n : ℝ) + 2) * (sumComp n : ℝ)) := by
      rw [← ha]; exact mul_nonneg hp.le (Nat.cast_nonneg _)
    linarith only [hmul]
  have h_num_real : (n : ℝ) * ((n : ℝ) - 1) *
      (3 * (n : ℝ) * (forestCount n : ℝ) - ((n : ℝ) + 2) * (sumComp n : ℝ)) *
      (forestCount n : ℝ) ≤
      ((n : ℝ) * ((n : ℝ) - 1) * (3 * (n : ℝ) * (r.vh : ℝ) - ((n : ℝ) + 2) * (r.sl : ℝ)) *
        (r.vh : ℝ)) * seamScaleFactor n ^ 2 := by
    have hnn_l : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg (by positivity) hn1
    have h1 := mul_le_mul_of_nonneg_left h_num_le hnn_l
    have h2 := mul_le_mul h1 hv.2 (Nat.cast_nonneg _)
      (mul_nonneg hnn_l (h_num_nn.trans h_num_le))
    exact h2.trans_eq (by ring)
  have hed_le : ((n : ℝ) * (r.vl : ℝ) - (r.sh : ℝ)) * seamScaleFactor n ≤
      (n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ) := by
    have h1 : (n : ℝ) * ((r.vl : ℝ) * seamScaleFactor n) ≤ (n : ℝ) * (forestCount n : ℝ) :=
      mul_le_mul_of_nonneg_left hv.1 (by positivity)
    linarith only [h1, hsc.2]
  have h_den_real : (2 * ((n : ℝ) - 2) * ((n : ℝ) * (r.vl : ℝ) - (r.sh : ℝ)) ^ 2) *
      seamScaleFactor n ^ 2 ≤
      2 * ((n : ℝ) - 2) * ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hsh_ltR.le) hT.le) hed_le 2
    exact (mul_le_mul_of_nonneg_left hsq (mul_nonneg zero_le_two hn2p.le)).trans_eq' (by ring)
  have hc_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) *
      (3 * (n : ℝ) * (r.vh : ℝ) - ((n : ℝ) + 2) * (r.sl : ℝ)) * (r.vh : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hn1) (sub_nonneg.mpr hslR))
      (Nat.cast_nonneg _)
  rw [adjRatio_exact_formula (by omega)]
  exact div_le_div_of_scaled hT2 hden_pos_ex hden_pos_r hc_nn h_num_real h_den_real

private theorem adj_lo_le_real {n : ℕ} {r : LeafRec} (hn7 : 7 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r) (hord : r.vl ≤ r.vh ∧ r.sl ≤ r.sh)
    (hsh : r.sh < n * r.vl) (hsl : (n + 2) * r.sh ≤ 3 * n * r.vl) :
    ((n : ℝ) * ((n : ℝ) - 1) * (3 * (n : ℝ) * (r.vl : ℝ) - ((n : ℝ) + 2) * (r.sh : ℝ)) *
      (r.vl : ℝ)) /
      (2 * ((n : ℝ) - 2) * ((n : ℝ) * (r.vh : ℝ) - (r.sl : ℝ)) ^ 2) ≤
      (adjForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 := by
  obtain ⟨hv, hsc, _, hT, hT2, hn1, hn2p, _⟩ := leaf_ratio_setup hn7 hn12 hb
  have hslR : ((n : ℝ) + 2) * (r.sh : ℝ) ≤ 3 * (n : ℝ) * (r.vl : ℝ) := by exact_mod_cast hsl
  have hsh_ltR : (r.sh : ℝ) < (n : ℝ) * (r.vl : ℝ) := by exact_mod_cast hsh
  have hvlhR : (r.vl : ℝ) ≤ (r.vh : ℝ) := by exact_mod_cast hord.1
  have hslhR : (r.sl : ℝ) ≤ (r.sh : ℝ) := by exact_mod_cast hord.2
  have hn_vh_sl : 0 < (n : ℝ) * (r.vh : ℝ) - (r.sl : ℝ) := by
    have hmul : (n : ℝ) * (r.vl : ℝ) ≤ (n : ℝ) * (r.vh : ℝ) :=
      mul_le_mul_of_nonneg_left hvlhR (by positivity)
    linarith only [hsh_ltR, hmul, hslhR]
  have hden_pos_r : 0 < 2 * ((n : ℝ) - 2) * ((n : ℝ) * (r.vh : ℝ) - (r.sl : ℝ)) ^ 2 :=
    mul_pos (mul_pos two_pos hn2p) (sq_pos_of_pos hn_vh_sl)
  have hden_pos_ex :
      0 < 2 * ((n : ℝ) - 2) * ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2 :=
    mul_pos (mul_pos two_pos hn2p) (sq_pos_of_pos (nat_mul_forestCount_sub_sumComp_pos (by omega)))
  have h_num_ge :
      (3 * (n : ℝ) * (r.vl : ℝ) - ((n : ℝ) + 2) * (r.sh : ℝ)) * seamScaleFactor n ≤
        3 * (n : ℝ) * (forestCount n : ℝ) - ((n : ℝ) + 2) * (sumComp n : ℝ) := by
    have h1 : 3 * (n : ℝ) * ((r.vl : ℝ) * seamScaleFactor n) ≤
        3 * (n : ℝ) * (forestCount n : ℝ) :=
      mul_le_mul_of_nonneg_left hv.1 (by positivity)
    have h2 : ((n : ℝ) + 2) * (sumComp n : ℝ) ≤
        ((n : ℝ) + 2) * ((r.sh : ℝ) * seamScaleFactor n) :=
      mul_le_mul_of_nonneg_left hsc.2 (by positivity)
    linarith only [h1, h2]
  have h_num_real :
      ((n : ℝ) * ((n : ℝ) - 1) * (3 * (n : ℝ) * (r.vl : ℝ) - ((n : ℝ) + 2) * (r.sh : ℝ)) *
        (r.vl : ℝ)) * seamScaleFactor n ^ 2 ≤
      (n : ℝ) * ((n : ℝ) - 1) *
        (3 * (n : ℝ) * (forestCount n : ℝ) - ((n : ℝ) + 2) * (sumComp n : ℝ)) *
        (forestCount n : ℝ) := by
    have hnn_l : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg (by positivity) hn1
    have h1 := mul_le_mul_of_nonneg_left h_num_ge hnn_l
    have h2 := mul_le_mul h1 hv.1 (mul_nonneg (Nat.cast_nonneg _) hT.le)
      ((mul_nonneg hnn_l (mul_nonneg (sub_nonneg.mpr hslR) hT.le)).trans h1)
    exact h2.trans_eq' (by ring)
  have hed_ge : (n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ) ≤
      ((n : ℝ) * (r.vh : ℝ) - (r.sl : ℝ)) * seamScaleFactor n := by
    have h1 : (n : ℝ) * (forestCount n : ℝ) ≤ (n : ℝ) * ((r.vh : ℝ) * seamScaleFactor n) :=
      mul_le_mul_of_nonneg_left hv.2 (by positivity)
    linarith only [h1, hsc.1]
  have h_den_real : 2 * ((n : ℝ) - 2) * ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2 ≤
      (2 * ((n : ℝ) - 2) * ((n : ℝ) * (r.vh : ℝ) - (r.sl : ℝ)) ^ 2) * seamScaleFactor n ^ 2 := by
    have hsq := pow_le_pow_left₀ (nat_mul_forestCount_sub_sumComp_pos (by omega)).le hed_ge 2
    exact (mul_le_mul_of_nonneg_left hsq (mul_nonneg zero_le_two hn2p.le)).trans_eq (by ring)
  have ha_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) *
      (3 * (n : ℝ) * (r.vl : ℝ) - ((n : ℝ) + 2) * (r.sh : ℝ)) * (r.vl : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hn1) (sub_nonneg.mpr hslR))
      (Nat.cast_nonneg _)
  rw [adjRatio_exact_formula (by omega)]
  exact div_le_div_of_scaled' hT2 hden_pos_r hden_pos_ex ha_nn h_num_real h_den_real

private theorem dis_lo_le_real {n : ℕ} {r : LeafRec} (hn7 : 7 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r) (hord : r.vl ≤ r.vh ∧ r.sl ≤ r.sh) (hsh : r.sh < n * r.vl) :
    ((n : ℝ) * ((n : ℝ) - 1) *
        (((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * (r.vl : ℝ) ^ 2 +
          6 * (r.sl : ℝ) * (r.vl : ℝ) + (r.fl : ℝ) * (r.vl : ℝ))) /
      (((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) * (r.vh : ℝ) - (r.sl : ℝ)) ^ 2) ≤
      (disForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 := by
  obtain ⟨hv, hsc, hsf, hT, hT2, hn1, hn2p, hn3p⟩ := leaf_ratio_setup hn7 hn12 hb
  have hn23 : 0 < ((n : ℝ) - 2) * ((n : ℝ) - 3) := mul_pos hn2p hn3p
  have hn_r : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
  have hsh_ltR : (r.sh : ℝ) < (n : ℝ) * (r.vl : ℝ) := by exact_mod_cast hsh
  have hvlhR : (r.vl : ℝ) ≤ (r.vh : ℝ) := by exact_mod_cast hord.1
  have hslhR : (r.sl : ℝ) ≤ (r.sh : ℝ) := by exact_mod_cast hord.2
  have hn_vh_sl : 0 < (n : ℝ) * (r.vh : ℝ) - (r.sl : ℝ) := by
    have hmul : (n : ℝ) * (r.vl : ℝ) ≤ (n : ℝ) * (r.vh : ℝ) :=
      mul_le_mul_of_nonneg_left hvlhR (by positivity)
    linarith only [hsh_ltR, hmul, hslhR]
  have hden_pos_r : 0 < ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) * (r.vh : ℝ) - (r.sl : ℝ)) ^ 2 :=
    mul_pos hn23 (sq_pos_of_pos hn_vh_sl)
  have hden_pos_ex : 0 < ((n : ℝ) - 2) * ((n : ℝ) - 3) *
      ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2 :=
    mul_pos hn23 (sq_pos_of_pos (nat_mul_forestCount_sub_sumComp_pos (by omega)))
  have hq_nn : 0 ≤ (n : ℝ) * (n : ℝ) - 7 * (n : ℝ) := by
    have : (n : ℝ) * (n : ℝ) - 7 * (n : ℝ) = (n : ℝ) * ((n : ℝ) - 7) := by ring
    rw [this]; exact mul_nonneg (by positivity) (by linarith only [hn_r])
  have hvsq : ((r.vl : ℝ) * seamScaleFactor n) ^ 2 ≤ (forestCount n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hT.le) hv.1 2
  have hsv : ((r.sl : ℝ) * seamScaleFactor n) * ((r.vl : ℝ) * seamScaleFactor n) ≤
      (sumComp n : ℝ) * (forestCount n : ℝ) :=
    mul_le_mul hsc.1 hv.1 (mul_nonneg (Nat.cast_nonneg _) hT.le) (Nat.cast_nonneg _)
  have hfv : ((r.fl : ℝ) * seamScaleFactor n) * ((r.vl : ℝ) * seamScaleFactor n) ≤
      (sumCompFalling n : ℝ) * (forestCount n : ℝ) :=
    mul_le_mul hsf.1 hv.1 (mul_nonneg (Nat.cast_nonneg _) hT.le) (Nat.cast_nonneg _)
  have h_num_real :
      ((n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * (r.vl : ℝ) ^ 2 +
          6 * (r.sl : ℝ) * (r.vl : ℝ) + (r.fl : ℝ) * (r.vl : ℝ))) * seamScaleFactor n ^ 2 ≤
        (n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) ^ 2 - 7 * (n : ℝ)) * (forestCount n : ℝ) ^ 2 +
          6 * (sumComp n : ℝ) * (forestCount n : ℝ) +
          (sumCompFalling n : ℝ) * (forestCount n : ℝ)) := by
    have hm1 := mul_le_mul_of_nonneg_left hvsq hq_nn
    have hinner : (((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * (r.vl : ℝ) ^ 2 +
          6 * (r.sl : ℝ) * (r.vl : ℝ) + (r.fl : ℝ) * (r.vl : ℝ)) * seamScaleFactor n ^ 2 ≤
        ((n : ℝ) ^ 2 - 7 * (n : ℝ)) * (forestCount n : ℝ) ^ 2 +
          6 * (sumComp n : ℝ) * (forestCount n : ℝ) +
          (sumCompFalling n : ℝ) * (forestCount n : ℝ) := by
      have hm1' : ((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * ((r.vl : ℝ) ^ 2 * seamScaleFactor n ^ 2) ≤
          ((n : ℝ) ^ 2 - 7 * (n : ℝ)) * (forestCount n : ℝ) ^ 2 := by
        linarith only [hm1, show ((r.vl : ℝ) * seamScaleFactor n) ^ 2 =
            (r.vl : ℝ) ^ 2 * seamScaleFactor n ^ 2 by ring,
          show (n : ℝ) * (n : ℝ) - 7 * (n : ℝ) = (n : ℝ) ^ 2 - 7 * (n : ℝ) by ring]
      linarith only [hm1', hsv, hfv,
        show (((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * (r.vl : ℝ) ^ 2 +
            6 * (r.sl : ℝ) * (r.vl : ℝ) + (r.fl : ℝ) * (r.vl : ℝ)) * seamScaleFactor n ^ 2 =
          ((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * ((r.vl : ℝ) ^ 2 * seamScaleFactor n ^ 2) +
            6 * (((r.sl : ℝ) * seamScaleFactor n) * ((r.vl : ℝ) * seamScaleFactor n)) +
            (((r.fl : ℝ) * seamScaleFactor n) * ((r.vl : ℝ) * seamScaleFactor n)) by ring]
    exact (mul_le_mul_of_nonneg_left hinner (mul_nonneg (by positivity) hn1)).trans_eq' (by ring)
  have hed_ge : (n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ) ≤
      ((n : ℝ) * (r.vh : ℝ) - (r.sl : ℝ)) * seamScaleFactor n := by
    have h1 : (n : ℝ) * (forestCount n : ℝ) ≤ (n : ℝ) * ((r.vh : ℝ) * seamScaleFactor n) :=
      mul_le_mul_of_nonneg_left hv.2 (by positivity)
    linarith only [h1, hsc.1]
  have h_den_real : ((n : ℝ) - 2) * ((n : ℝ) - 3) *
        ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2 ≤
      (((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) * (r.vh : ℝ) - (r.sl : ℝ)) ^ 2) *
        seamScaleFactor n ^ 2 := by
    have hsq := pow_le_pow_left₀ (nat_mul_forestCount_sub_sumComp_pos (by omega)).le hed_ge 2
    exact (mul_le_mul_of_nonneg_left hsq hn23.le).trans_eq (by ring)
  have ha_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) *
      (((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * (r.vl : ℝ) ^ 2 +
        6 * (r.sl : ℝ) * (r.vl : ℝ) + (r.fl : ℝ) * (r.vl : ℝ)) :=
    mul_nonneg (mul_nonneg (by positivity) hn1)
      (add_nonneg (add_nonneg (mul_nonneg hq_nn (sq_nonneg _)) (by positivity)) (by positivity))
  rw [disRatio_exact_formula (by omega)]
  exact div_le_div_of_scaled' hT2 hden_pos_r hden_pos_ex ha_nn h_num_real h_den_real

private theorem dis_hi_real_le {n : ℕ} {r : LeafRec} (hn7 : 7 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r) (hsh : r.sh < n * r.vl) :
    (disForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 ≤
      ((n : ℝ) * ((n : ℝ) - 1) *
        (((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * (r.vh : ℝ) ^ 2 +
          6 * (r.sh : ℝ) * (r.vh : ℝ) + (r.fh : ℝ) * (r.vh : ℝ))) /
      (((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) * (r.vl : ℝ) - (r.sh : ℝ)) ^ 2) := by
  obtain ⟨hv, hsc, hsf, hT, hT2, hn1, hn2p, hn3p⟩ := leaf_ratio_setup hn7 hn12 hb
  have hn23 : 0 < ((n : ℝ) - 2) * ((n : ℝ) - 3) := mul_pos hn2p hn3p
  have hn_r : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
  have hsh_ltR : (r.sh : ℝ) < (n : ℝ) * (r.vl : ℝ) := by exact_mod_cast hsh
  have hden_pos_r : 0 < ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) * (r.vl : ℝ) - (r.sh : ℝ)) ^ 2 :=
    mul_pos hn23 (sq_pos_of_pos (sub_pos.mpr hsh_ltR))
  have hden_pos_ex : 0 < ((n : ℝ) - 2) * ((n : ℝ) - 3) *
      ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2 :=
    mul_pos hn23 (sq_pos_of_pos (nat_mul_forestCount_sub_sumComp_pos (by omega)))
  have hq_nn : 0 ≤ (n : ℝ) * (n : ℝ) - 7 * (n : ℝ) := by
    have : (n : ℝ) * (n : ℝ) - 7 * (n : ℝ) = (n : ℝ) * ((n : ℝ) - 7) := by ring
    rw [this]; exact mul_nonneg (by positivity) (by linarith only [hn_r])
  have hvsq : (forestCount n : ℝ) ^ 2 ≤ ((r.vh : ℝ) * seamScaleFactor n) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hv.2 2
  have hsv : (sumComp n : ℝ) * (forestCount n : ℝ) ≤
      ((r.sh : ℝ) * seamScaleFactor n) * ((r.vh : ℝ) * seamScaleFactor n) :=
    mul_le_mul hsc.2 hv.2 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hT.le)
  have hfv : (sumCompFalling n : ℝ) * (forestCount n : ℝ) ≤
      ((r.fh : ℝ) * seamScaleFactor n) * ((r.vh : ℝ) * seamScaleFactor n) :=
    mul_le_mul hsf.2 hv.2 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hT.le)
  have h_num_real :
      (n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) ^ 2 - 7 * (n : ℝ)) * (forestCount n : ℝ) ^ 2 +
          6 * (sumComp n : ℝ) * (forestCount n : ℝ) +
          (sumCompFalling n : ℝ) * (forestCount n : ℝ)) ≤
      ((n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * (r.vh : ℝ) ^ 2 +
          6 * (r.sh : ℝ) * (r.vh : ℝ) + (r.fh : ℝ) * (r.vh : ℝ))) * seamScaleFactor n ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left hvsq hq_nn
    have hinner : ((n : ℝ) ^ 2 - 7 * (n : ℝ)) * (forestCount n : ℝ) ^ 2 +
          6 * (sumComp n : ℝ) * (forestCount n : ℝ) +
          (sumCompFalling n : ℝ) * (forestCount n : ℝ) ≤
        (((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * (r.vh : ℝ) ^ 2 +
          6 * (r.sh : ℝ) * (r.vh : ℝ) + (r.fh : ℝ) * (r.vh : ℝ)) * seamScaleFactor n ^ 2 := by
      have hm1' : ((n : ℝ) ^ 2 - 7 * (n : ℝ)) * (forestCount n : ℝ) ^ 2 ≤
          ((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * ((r.vh : ℝ) ^ 2 * seamScaleFactor n ^ 2) := by
        linarith only [hm1, show ((r.vh : ℝ) * seamScaleFactor n) ^ 2 =
            (r.vh : ℝ) ^ 2 * seamScaleFactor n ^ 2 by ring,
          show (n : ℝ) * (n : ℝ) - 7 * (n : ℝ) = (n : ℝ) ^ 2 - 7 * (n : ℝ) by ring]
      linarith only [hm1', hsv, hfv,
        show (((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * (r.vh : ℝ) ^ 2 +
            6 * (r.sh : ℝ) * (r.vh : ℝ) + (r.fh : ℝ) * (r.vh : ℝ)) * seamScaleFactor n ^ 2 =
          ((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * ((r.vh : ℝ) ^ 2 * seamScaleFactor n ^ 2) +
            6 * (((r.sh : ℝ) * seamScaleFactor n) * ((r.vh : ℝ) * seamScaleFactor n)) +
            (((r.fh : ℝ) * seamScaleFactor n) * ((r.vh : ℝ) * seamScaleFactor n)) by ring]
    exact (mul_le_mul_of_nonneg_left hinner (mul_nonneg (by positivity) hn1)).trans_eq (by ring)
  have hed_le : ((n : ℝ) * (r.vl : ℝ) - (r.sh : ℝ)) * seamScaleFactor n ≤
      (n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ) := by
    have h1 : (n : ℝ) * ((r.vl : ℝ) * seamScaleFactor n) ≤ (n : ℝ) * (forestCount n : ℝ) :=
      mul_le_mul_of_nonneg_left hv.1 (by positivity)
    linarith only [h1, hsc.2]
  have h_den_real :
      (((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) * (r.vl : ℝ) - (r.sh : ℝ)) ^ 2) *
        seamScaleFactor n ^ 2 ≤
      ((n : ℝ) - 2) * ((n : ℝ) - 3) *
        ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hsh_ltR.le) hT.le) hed_le 2
    exact (mul_le_mul_of_nonneg_left hsq hn23.le).trans_eq' (by ring)
  have hc_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) *
      (((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * (r.vh : ℝ) ^ 2 +
        6 * (r.sh : ℝ) * (r.vh : ℝ) + (r.fh : ℝ) * (r.vh : ℝ)) :=
    mul_nonneg (mul_nonneg (by positivity) hn1)
      (add_nonneg (add_nonneg (mul_nonneg hq_nn (sq_nonneg _)) (by positivity)) (by positivity))
  rw [disRatio_exact_formula (by omega)]
  exact div_le_div_of_scaled hT2 hden_pos_ex hden_pos_r hc_nn h_num_real h_den_real

/-- Strict adjacent-orbit inequality `StrictAdjOrbitIneq n` from a leaf check on `81 ≤ n ≤ 1200`. -/
theorem leaf_strictAdjOrbitIneq {n : ℕ} {r : LeafRec} (hn81 : 81 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r)
    (hc : leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    StrictAdjOrbitIneq n := by
  obtain ⟨hAdj, hnsl, hsh⟩ := leafCheck_adj hc hn81 hn12
  have hadj := adj_hi_real_le (by omega) hn12 hb hsh hnsl.le
  have hn_r : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 7 ≤ n)
  have hshR : (r.sh : ℝ) < (n : ℝ) * (r.vl : ℝ) := by exact_mod_cast hsh
  have hden_pos : 0 < 2 * ((n : ℝ) - 2) * ((n : ℝ) * (r.vl : ℝ) - (r.sh : ℝ)) ^ 2 :=
    mul_pos (mul_pos two_pos (by linarith only [hn_r])) (sq_pos_of_pos (sub_pos.mpr hshR))
  have hlt_one : ((n : ℝ) * ((n : ℝ) - 1) *
        (3 * (n : ℝ) * (r.vh : ℝ) - ((n : ℝ) + 2) * (r.sl : ℝ)) * (r.vh : ℝ)) /
      (2 * ((n : ℝ) - 2) * ((n : ℝ) * (r.vl : ℝ) - (r.sh : ℝ)) ^ 2) < 1 := by
    rw [div_lt_one hden_pos]
    have hcast : ((n * (n - 1) * (3 * n * r.vh - (n + 2) * r.sl) * r.vh : ℕ) : ℝ) <
        ((2 * (n - 2) * (n * r.vl - r.sh) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hAdj
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub hnsl.le, Nat.cast_sub hsh.le] at hcast
    exact hcast
  have hrat : (adjForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 < 1 :=
    lt_of_le_of_lt hadj hlt_one
  rw [div_lt_one (sq_pos_of_pos (Nat.cast_pos.mpr (edgeForestCount_pos (by omega))))] at hrat
  rw [strictAdjOrbitIneq_iff]
  exact_mod_cast hrat

/-- Strict disjoint-orbit inequality `StrictDisOrbitIneq n` from a leaf check on `81 ≤ n ≤ 1200`. -/
theorem leaf_strictDisOrbitIneq {n : ℕ} {r : LeafRec} (hn81 : 81 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r)
    (hc : leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    StrictDisOrbitIneq n := by
  have hs := leafBoundsOk_scaled (by omega) hn12 hb
  have hDis := leafCheck_dis hc hn81 hn12
  have hT := seamScaleFactor_pos n
  have hT2 : 0 < seamScaleFactor n ^ 2 := sq_pos_of_pos hT
  have hDisR : (2 * (n : ℝ) ^ 3 + 6 * (n : ℝ)) * (r.sh : ℝ) * (r.vh : ℝ) +
      (n : ℝ) * ((n : ℝ) - 1) * (r.fh : ℝ) * (r.vh : ℝ) <
      (n : ℝ) * (n : ℝ) * (3 * (n : ℝ) - 1) * (r.vl : ℝ) ^ 2 +
        4 * (n : ℝ) * (n : ℝ) * (r.sl : ℝ) * (r.vl : ℝ) +
        ((n : ℝ) - 2) * ((n : ℝ) - 3) * (r.sl : ℝ) ^ 2 := by
    have hcast : (((2 * n ^ 3 + 6 * n) * r.sh * r.vh + n * (n - 1) * r.fh * r.vh : ℕ) : ℝ) <
        ((n * n * (3 * n - 1) * r.vl ^ 2 + 4 * n * n * r.sl * r.vl +
          (n - 2) * (n - 3) * r.sl ^ 2 : ℕ) : ℝ) := by exact_mod_cast hDis
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 1 ≤ 3 * n)] at hcast
    exact hcast
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
  have h_nn1 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg (by positivity) (by linarith only [hn_r])
  have h_nn23 : 0 ≤ ((n : ℝ) - 2) * ((n : ℝ) - 3) :=
    mul_nonneg (by linarith only [hn_r]) (by linarith only [hn_r])
  have h_nn31 : 0 ≤ (n : ℝ) * (n : ℝ) * (3 * (n : ℝ) - 1) :=
    mul_nonneg (by positivity) (by linarith only [hn_r])
  have hrhs_le : (2 * (n : ℝ) ^ 3 + 6 * (n : ℝ)) * (sumComp n : ℝ) * (forestCount n : ℝ) +
      (n : ℝ) * ((n : ℝ) - 1) * (sumCompFalling n : ℝ) * (forestCount n : ℝ) ≤
      ((2 * (n : ℝ) ^ 3 + 6 * (n : ℝ)) * (r.sh : ℝ) * (r.vh : ℝ) +
        (n : ℝ) * ((n : ℝ) - 1) * (r.fh : ℝ) * (r.vh : ℝ)) * seamScaleFactor n ^ 2 := by
    have h1 : (sumComp n : ℝ) * (forestCount n : ℝ) ≤
        ((r.sh : ℝ) * (r.vh : ℝ)) * seamScaleFactor n ^ 2 :=
      (mul_le_mul hs.2.2.1.2 hs.2.1.2 (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hT.le)).trans_eq (by ring)
    have h2 : (sumCompFalling n : ℝ) * (forestCount n : ℝ) ≤
        ((r.fh : ℝ) * (r.vh : ℝ)) * seamScaleFactor n ^ 2 :=
      (mul_le_mul hs.2.2.2.2 hs.2.1.2 (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hT.le)).trans_eq (by ring)
    have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (n : ℝ) ^ 3 + 6 * (n : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left h2 h_nn1
    linarith only [hm1, hm2]
  have hlhs_ge : ((n : ℝ) * (n : ℝ) * (3 * (n : ℝ) - 1) * (r.vl : ℝ) ^ 2 +
      4 * (n : ℝ) * (n : ℝ) * (r.sl : ℝ) * (r.vl : ℝ) +
      ((n : ℝ) - 2) * ((n : ℝ) - 3) * (r.sl : ℝ) ^ 2) * seamScaleFactor n ^ 2 ≤
      (n : ℝ) * (n : ℝ) * (3 * (n : ℝ) - 1) * (forestCount n : ℝ) ^ 2 +
      4 * (n : ℝ) * (n : ℝ) * (sumComp n : ℝ) * (forestCount n : ℝ) +
      ((n : ℝ) - 2) * ((n : ℝ) - 3) * (sumComp n : ℝ) ^ 2 := by
    have hvsq : ((r.vl : ℝ) * seamScaleFactor n) ^ 2 ≤ (forestCount n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hT.le) hs.2.1.1 2
    have hssq : ((r.sl : ℝ) * seamScaleFactor n) ^ 2 ≤ (sumComp n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hT.le) hs.2.2.1.1 2
    have hsv : ((r.sl : ℝ) * seamScaleFactor n) * ((r.vl : ℝ) * seamScaleFactor n) ≤
        (sumComp n : ℝ) * (forestCount n : ℝ) :=
      mul_le_mul hs.2.2.1.1 hs.2.1.1 (mul_nonneg (Nat.cast_nonneg _) hT.le) (Nat.cast_nonneg _)
    have hm1 := mul_le_mul_of_nonneg_left hvsq h_nn31
    have hm2 := mul_le_mul_of_nonneg_left hsv (by positivity : 0 ≤ 4 * (n : ℝ) * (n : ℝ))
    have hm3 := mul_le_mul_of_nonneg_left hssq h_nn23
    linarith only [hm1, hm2, hm3]
  have hdiff_pos : 0 <
      ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2 -
        (n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) ^ 2 - 7 * (n : ℝ)) * (forestCount n : ℝ) ^ 2 +
          6 * (sumComp n : ℝ) * (forestCount n : ℝ) +
          (sumCompFalling n : ℝ) * (forestCount n : ℝ)) := by
    rw [disOrbit_poly_diff_eq]
    have hlt := lt_of_le_of_lt hrhs_le (lt_of_lt_of_le (mul_lt_mul_of_pos_right hDisR hT2) hlhs_ge)
    linarith only [hlt]
  have hrat : (disForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 < 1 := by
    rw [disRatio_exact_formula (by omega)]
    have hden_pos : 0 < ((n : ℝ) - 2) * ((n : ℝ) - 3) *
        ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2 :=
      mul_pos (mul_pos (by linarith only [hn_r]) (by linarith only [hn_r]))
        (sq_pos_of_pos (nat_mul_forestCount_sub_sumComp_pos (by omega)))
    rw [div_lt_one hden_pos]
    linarith only [hdiff_pos]
  rw [div_lt_one (sq_pos_of_pos (Nat.cast_pos.mpr (edgeForestCount_pos (by omega))))] at hrat
  rw [strictDisOrbitIneq_iff]
  exact_mod_cast hrat

/-- Strict adjacent anti-monotonicity and disjoint monotonicity across an adjacent leaf pair. -/
theorem adjStepOk_extract {m n : ℕ} {a b : LeafRec} (hm12 : m ≤ 1200) (hn12 : n ≤ 1200)
    (han : a.n = m) (hbn : b.n = n) (hba : LeafBoundsOk m a) (hbb : LeafBoundsOk n b)
    (hca : leafCheck m a.tl a.th a.wl a.wh a.vl a.vh a.sl a.sh a.fl a.fh = true)
    (hcb : leafCheck n b.tl b.th b.wl b.wh b.vl b.vh b.sl b.sh b.fl b.fh = true)
    (hstep : adjStepOk a b = true) :
    adjForestCount n * forestCount n * (edgeForestCount m) ^ 2 <
        adjForestCount m * forestCount m * (edgeForestCount n) ^ 2 ∧
      disForestCount m * forestCount m * (edgeForestCount n) ^ 2 <
        disForestCount n * forestCount n * (edgeForestCount m) ^ 2 := by
  rw [adjStepOk_def] at hstep
  simp only [han, hbn, Bool.and_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with ⟨⟨⟨⟨⟨⟨hm7, hn7⟩, hash_lt⟩, hbsh_lt⟩, hnsl⟩, ⟨hadj_step, hmsl⟩⟩, hdis_step⟩
  have hordA := leafCheck_ord hca
  have hordB := leafCheck_ord hcb
  have hadjM := adj_lo_le_real hm7 hm12 hba ⟨hordA.2.1, hordA.2.2.1⟩ hash_lt hmsl
  have hadjN := adj_hi_real_le hn7 hn12 hbb hbsh_lt hnsl
  have hdisM := dis_hi_real_le hm7 hm12 hba hash_lt
  have hdisN := dis_lo_le_real hn7 hn12 hbb ⟨hordB.2.1, hordB.2.2.1⟩ hbsh_lt
  have hm_r : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm7
  have hn_r : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
  have hma_lt : (a.sh : ℝ) < (m : ℝ) * (a.vl : ℝ) := by exact_mod_cast hash_lt
  have hnb_lt : (b.sh : ℝ) < (n : ℝ) * (b.vl : ℝ) := by exact_mod_cast hbsh_lt
  have hav_le : (a.vl : ℝ) ≤ (a.vh : ℝ) := by exact_mod_cast hordA.2.1
  have has_le : (a.sl : ℝ) ≤ (a.sh : ℝ) := by exact_mod_cast hordA.2.2.1
  have hbv_le : (b.vl : ℝ) ≤ (b.vh : ℝ) := by exact_mod_cast hordB.2.1
  have hbs_le : (b.sl : ℝ) ≤ (b.sh : ℝ) := by exact_mod_cast hordB.2.2.1
  have hma_vh : 0 < (m : ℝ) * (a.vh : ℝ) - (a.sl : ℝ) := by
    have hmul : (m : ℝ) * (a.vl : ℝ) ≤ (m : ℝ) * (a.vh : ℝ) :=
      mul_le_mul_of_nonneg_left hav_le (by positivity)
    linarith only [hma_lt, hmul, has_le]
  have hnb_vh : 0 < (n : ℝ) * (b.vh : ℝ) - (b.sl : ℝ) := by
    have hmul : (n : ℝ) * (b.vl : ℝ) ≤ (n : ℝ) * (b.vh : ℝ) :=
      mul_le_mul_of_nonneg_left hbv_le (by positivity)
    linarith only [hnb_lt, hmul, hbs_le]
  have hdenHiM_pos : 0 < 2 * ((m : ℝ) - 2) * ((m : ℝ) * (a.vh : ℝ) - (a.sl : ℝ)) ^ 2 :=
    mul_pos (mul_pos two_pos (by linarith only [hm_r])) (sq_pos_of_pos hma_vh)
  have hdenLoN_pos : 0 < 2 * ((n : ℝ) - 2) * ((n : ℝ) * (b.vl : ℝ) - (b.sh : ℝ)) ^ 2 :=
    mul_pos (mul_pos two_pos (by linarith only [hn_r])) (sq_pos_of_pos (sub_pos.mpr hnb_lt))
  have ddenHiM_pos :
      0 < ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) * (a.vl : ℝ) - (a.sh : ℝ)) ^ 2 :=
    mul_pos (mul_pos (by linarith only [hm_r]) (by linarith only [hm_r]))
      (sq_pos_of_pos (sub_pos.mpr hma_lt))
  have ddenLoN_pos :
      0 < ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) * (b.vh : ℝ) - (b.sl : ℝ)) ^ 2 :=
    mul_pos (mul_pos (by linarith only [hn_r]) (by linarith only [hn_r])) (sq_pos_of_pos hnb_vh)
  have hadj_div : ((n : ℝ) * ((n : ℝ) - 1) *
        (3 * (n : ℝ) * (b.vh : ℝ) - ((n : ℝ) + 2) * (b.sl : ℝ)) * (b.vh : ℝ)) /
      (2 * ((n : ℝ) - 2) * ((n : ℝ) * (b.vl : ℝ) - (b.sh : ℝ)) ^ 2) <
      ((m : ℝ) * ((m : ℝ) - 1) *
        (3 * (m : ℝ) * (a.vl : ℝ) - ((m : ℝ) + 2) * (a.sh : ℝ)) * (a.vl : ℝ)) /
      (2 * ((m : ℝ) - 2) * ((m : ℝ) * (a.vh : ℝ) - (a.sl : ℝ)) ^ 2) := by
    rw [div_lt_div_iff₀ hdenLoN_pos hdenHiM_pos]
    have hcast :
        ((n * (n - 1) * (3 * n * b.vh - (n + 2) * b.sl) * b.vh *
            (2 * (m - 2) * (m * a.vh - a.sl) ^ 2) : ℕ) : ℝ) <
          ((m * (m - 1) * (3 * m * a.vl - (m + 2) * a.sh) * a.vl *
            (2 * (n - 2) * (n * b.vl - b.sh) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hadj_step
    have hsub1 : a.sl ≤ m * a.vh :=
      (hordA.2.2.1.trans hash_lt.le).trans (Nat.mul_le_mul_left m hordA.2.1)
    push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub hnsl, Nat.cast_sub hmsl, Nat.cast_sub hsub1, Nat.cast_sub hbsh_lt.le] at hcast
    exact hcast
  have hdis_div :
      ((m : ℝ) * ((m : ℝ) - 1) * (((m : ℝ) * (m : ℝ) - 7 * (m : ℝ)) * (a.vh : ℝ) ^ 2 +
          6 * (a.sh : ℝ) * (a.vh : ℝ) + (a.fh : ℝ) * (a.vh : ℝ))) /
        (((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) * (a.vl : ℝ) - (a.sh : ℝ)) ^ 2) <
      ((n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) * (n : ℝ) - 7 * (n : ℝ)) * (b.vl : ℝ) ^ 2 +
          6 * (b.sl : ℝ) * (b.vl : ℝ) + (b.fl : ℝ) * (b.vl : ℝ))) /
        (((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) * (b.vh : ℝ) - (b.sl : ℝ)) ^ 2) := by
    rw [div_lt_div_iff₀ ddenHiM_pos ddenLoN_pos]
    have hcast :
        ((m * (m - 1) * ((m * m - 7 * m) * a.vh ^ 2 + 6 * a.sh * a.vh + a.fh * a.vh) *
            ((n - 2) * (n - 3) * (n * b.vh - b.sl) ^ 2) : ℕ) : ℝ) <
          ((n * (n - 1) * ((n * n - 7 * n) * b.vl ^ 2 + 6 * b.sl * b.vl + b.fl * b.vl) *
            ((m - 2) * (m - 3) * (m * a.vl - a.sh) ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast hdis_step
    have hsub1 : b.sl ≤ n * b.vh :=
      (hordB.2.2.1.trans hbsh_lt.le).trans (Nat.mul_le_mul_left n hordB.2.1)
    have hm7_sq : 7 * m ≤ m * m := Nat.mul_le_mul_right m hm7
    have hn7_sq : 7 * n ≤ n * n := Nat.mul_le_mul_right n hn7
    push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m),
      Nat.cast_sub (by omega : 3 ≤ m), Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n),
      Nat.cast_sub hm7_sq, Nat.cast_sub hn7_sq,
      Nat.cast_sub hsub1, Nat.cast_sub hash_lt.le] at hcast
    exact hcast
  have hadj_r : (adjForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 <
      (adjForestCount m : ℝ) * (forestCount m : ℝ) / (edgeForestCount m : ℝ) ^ 2 :=
    lt_of_le_of_lt hadjN (lt_of_lt_of_le hadj_div hadjM)
  have hdis_r : (disForestCount m : ℝ) * (forestCount m : ℝ) / (edgeForestCount m : ℝ) ^ 2 <
      (disForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 :=
    lt_of_le_of_lt hdisM (lt_of_lt_of_le hdis_div hdisN)
  have hm_e : (0 : ℝ) < (edgeForestCount m : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (edgeForestCount_pos (by omega)))
  have hn_e : (0 : ℝ) < (edgeForestCount n : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (edgeForestCount_pos (by omega)))
  rw [div_lt_div_iff₀ hn_e hm_e] at hadj_r
  rw [div_lt_div_iff₀ hm_e hn_e] at hdis_r
  exact ⟨by exact_mod_cast hadj_r, by exact_mod_cast hdis_r⟩

/-- Bridge bounds at `n = 81` connecting the exact DP seam (`n ≤ 80`) to `81..1200`. -/
theorem leaf_bridge_81 {r : LeafRec} (hb : LeafBoundsOk 81 r)
    (hc : leafCheck 81 r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    10 ^ 4 * (adjForestCount 81 * forestCount 81) < 7530 * (edgeForestCount 81) ^ 2 ∧
      999846 * (edgeForestCount 81) ^ 2 < 10 ^ 6 * (disForestCount 81 * forestCount 81) := by
  have hord := leafCheck_ord hc
  obtain ⟨_, hnsl, hsh⟩ := leafCheck_adj hc (by omega) (by omega)
  obtain ⟨hbAdj, hbDis⟩ := leafCheck_bridge81 hc
  have hadj := adj_hi_real_le (n := 81) (by omega) (by omega) hb hsh hnsl.le
  have hdis := dis_lo_le_real (n := 81) (by omega) (by omega) hb ⟨hord.2.1, hord.2.2.1⟩ hsh
  have hshR : (r.sh : ℝ) < 81 * (r.vl : ℝ) := by exact_mod_cast hsh
  have hv_le : (r.vl : ℝ) ≤ (r.vh : ℝ) := by exact_mod_cast hord.2.1
  have hs_le : (r.sl : ℝ) ≤ (r.sh : ℝ) := by exact_mod_cast hord.2.2.1
  have hdenLo_pos : 0 < 2 * ((81 : ℝ) - 2) * ((81 : ℝ) * (r.vl : ℝ) - (r.sh : ℝ)) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [hshR]))
  have ddenHi_pos :
      0 < ((81 : ℝ) - 2) * ((81 : ℝ) - 3) * ((81 : ℝ) * (r.vh : ℝ) - (r.sl : ℝ)) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (by nlinarith only [hshR, hv_le, hs_le]))
  have hadj_rat : ((81 : ℝ) * (81 - 1) * (3 * 81 * (r.vh : ℝ) - (81 + 2) * (r.sl : ℝ)) *
        (r.vh : ℝ)) / (2 * (81 - 2) * (81 * (r.vl : ℝ) - (r.sh : ℝ)) ^ 2) <
      7530 / 10 ^ 4 := by
    rw [div_lt_div_iff₀ hdenLo_pos (by positivity)]
    have hcast : ((10 ^ 4 * (81 * (81 - 1) * (3 * 81 * r.vh - (81 + 2) * r.sl) * r.vh) : ℕ) : ℝ) <
        ((7530 * (2 * (81 - 2) * (81 * r.vl - r.sh) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hbAdj
    push_cast [Nat.cast_sub hnsl.le, Nat.cast_sub hsh.le] at hcast
    linarith only [hcast]
  have hdis_rat : (999846 / 10 ^ 6 : ℝ) <
      ((81 : ℝ) * (81 - 1) * ((81 * 81 - 7 * 81) * (r.vl : ℝ) ^ 2 + 6 * (r.sl : ℝ) * (r.vl : ℝ) +
          (r.fl : ℝ) * (r.vl : ℝ))) /
        ((81 - 2) * (81 - 3) * (81 * (r.vh : ℝ) - (r.sl : ℝ)) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) ddenHi_pos]
    have hcast : ((999846 * ((81 - 2) * (81 - 3) * (81 * r.vh - r.sl) ^ 2) : ℕ) : ℝ) <
        ((10 ^ 6 * (81 * (81 - 1) * ((81 * 81 - 7 * 81) * r.vl ^ 2 + 6 * r.sl * r.vl +
          r.fl * r.vl)) : ℕ) : ℝ) := by exact_mod_cast hbDis
    have hsub : r.sl ≤ 81 * r.vh := by nlinarith only [hord.2.1, hord.2.2.1, hsh]
    push_cast [Nat.cast_sub hsub] at hcast
    linarith only [hcast]
  have he81 : (0 : ℝ) < (edgeForestCount 81 : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (edgeForestCount_pos (by omega)))
  have hadj_r : 10 ^ 4 * ((adjForestCount 81 : ℝ) * (forestCount 81 : ℝ)) <
      7530 * (edgeForestCount 81 : ℝ) ^ 2 := by
    have h := lt_of_le_of_lt hadj hadj_rat
    rw [div_lt_div_iff₀ he81 (by positivity)] at h; linarith only [h]
  have hdis_r : 999846 * (edgeForestCount 81 : ℝ) ^ 2 <
      10 ^ 6 * ((disForestCount 81 : ℝ) * (forestCount 81 : ℝ)) := by
    have h := lt_of_lt_of_le hdis_rat hdis
    rw [div_lt_div_iff₀ (by positivity) he81] at h; linarith only [h]
  exact ⟨by exact_mod_cast hadj_r, by exact_mod_cast hdis_r⟩

/-- Twelve-decimal enclosure of the disjoint correlation ratio at `n = 1200` (`\label{comp:seam}`):
`0.999999305561 < disRatio 1200 < 0.999999305562`. -/
theorem leaf_disp_1200 {r : LeafRec} (hb : LeafBoundsOk 1200 r)
    (hc : leafCheck 1200 r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    999999305561 * (edgeForestCount 1200) ^ 2 <
        10 ^ 12 * (disForestCount 1200 * forestCount 1200) ∧
      10 ^ 12 * (disForestCount 1200 * forestCount 1200) <
        999999305562 * (edgeForestCount 1200) ^ 2 := by
  have hord := leafCheck_ord hc
  obtain ⟨_, _, hsh⟩ := leafCheck_adj hc (by omega) le_rfl
  obtain ⟨hdLo, hdHi⟩ := leafCheck_disp1200 hc
  have hlo := dis_lo_le_real (n := 1200) (by omega) le_rfl hb ⟨hord.2.1, hord.2.2.1⟩ hsh
  have hhi := dis_hi_real_le (n := 1200) (by omega) le_rfl hb hsh
  have hshR : (r.sh : ℝ) < 1200 * (r.vl : ℝ) := by exact_mod_cast hsh
  have hv_le : (r.vl : ℝ) ≤ (r.vh : ℝ) := by exact_mod_cast hord.2.1
  have hs_le : (r.sl : ℝ) ≤ (r.sh : ℝ) := by exact_mod_cast hord.2.2.1
  have ddenHi_pos :
      0 < ((1200 : ℝ) - 2) * ((1200 : ℝ) - 3) * ((1200 : ℝ) * (r.vh : ℝ) - (r.sl : ℝ)) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (by nlinarith only [hshR, hv_le, hs_le]))
  have ddenLo_pos :
      0 < ((1200 : ℝ) - 2) * ((1200 : ℝ) - 3) * ((1200 : ℝ) * (r.vl : ℝ) - (r.sh : ℝ)) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [hshR]))
  have hsub : r.sl ≤ 1200 * r.vh := by nlinarith only [hord.2.1, hord.2.2.1, hsh]
  have hlo_rat : (999999305561 / 10 ^ 12 : ℝ) <
      ((1200 : ℝ) * (1200 - 1) * ((1200 * 1200 - 7 * 1200) * (r.vl : ℝ) ^ 2 +
          6 * (r.sl : ℝ) * (r.vl : ℝ) + (r.fl : ℝ) * (r.vl : ℝ))) /
        ((1200 - 2) * (1200 - 3) * (1200 * (r.vh : ℝ) - (r.sl : ℝ)) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) ddenHi_pos]
    have hcast :
        ((999999305561 * ((1200 - 2) * (1200 - 3) * (1200 * r.vh - r.sl) ^ 2) : ℕ) : ℝ) <
          ((10 ^ 12 * (1200 * (1200 - 1) * ((1200 * 1200 - 7 * 1200) * r.vl ^ 2 +
            6 * r.sl * r.vl + r.fl * r.vl)) : ℕ) : ℝ) := by exact_mod_cast hdLo
    push_cast [Nat.cast_sub hsub] at hcast
    linarith only [hcast]
  have hhi_rat :
      ((1200 : ℝ) * (1200 - 1) * ((1200 * 1200 - 7 * 1200) * (r.vh : ℝ) ^ 2 +
          6 * (r.sh : ℝ) * (r.vh : ℝ) + (r.fh : ℝ) * (r.vh : ℝ))) /
        ((1200 - 2) * (1200 - 3) * (1200 * (r.vl : ℝ) - (r.sh : ℝ)) ^ 2) <
      (999999305562 / 10 ^ 12 : ℝ) := by
    rw [div_lt_div_iff₀ ddenLo_pos (by positivity)]
    have hcast :
        ((10 ^ 12 * (1200 * (1200 - 1) * ((1200 * 1200 - 7 * 1200) * r.vh ^ 2 +
            6 * r.sh * r.vh + r.fh * r.vh)) : ℕ) : ℝ) <
          ((999999305562 * ((1200 - 2) * (1200 - 3) * (1200 * r.vl - r.sh) ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast hdHi
    push_cast [Nat.cast_sub hsh.le] at hcast
    linarith only [hcast]
  have he1200 : (0 : ℝ) < (edgeForestCount 1200 : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (edgeForestCount_pos (by omega)))
  have h1 := lt_of_lt_of_le hlo_rat hlo
  have h2 := lt_of_le_of_lt hhi hhi_rat
  rw [div_lt_div_iff₀ (by positivity) he1200] at h1
  rw [div_lt_div_iff₀ he1200 (by positivity)] at h2
  exact ⟨by exact_mod_cast (by linarith only [h1] :
      999999305561 * (edgeForestCount 1200 : ℝ) ^ 2 <
        10 ^ 12 * ((disForestCount 1200 : ℝ) * (forestCount 1200 : ℝ))),
    by exact_mod_cast (by linarith only [h2] :
      10 ^ 12 * ((disForestCount 1200 : ℝ) * (forestCount 1200 : ℝ)) <
        999999305562 * (edgeForestCount 1200 : ℝ) ^ 2)⟩

end Papers.arxiv_2609_26134
