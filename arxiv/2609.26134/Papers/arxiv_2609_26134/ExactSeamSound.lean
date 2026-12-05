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

public import Papers.arxiv_2609_26134.ExactSeamCore
public import Papers.arxiv_2609_26134.ExactSeamPack
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Soundness of the Kronecker-Packed CDQ Solver and Bottom-Up Tree Checker ($1 \le n \le 1200$)

This module proves end-to-end correctness of the divide-and-conquer interval evaluator and the
bottom-up certificate checker from `ExactSeamCore`, strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Leaf and CDQ convolution soundness (`addSelfConv_sound`, `addCrossConv_sound`,
  `solveTailAux_sound`, `solvePrefixAux_sound`)**.
* **Zero-padding structural invariant (`solvePrefixAux_inRangeZero`) and bottom-up tree checker
  soundness (`runSeamCheck_sound`)**.
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators

private def AccInvAt (l cut d : ℕ) (acc : AccTree) : Prop :=
  AccTreeDepth d acc ∧
  ∀ i < 2 ^ d,
    let n := l + i
    if 1 ≤ n ∧ n ≤ 1200 then
      let a := getAcc d acc i
      let S := (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < cut ∧ n - k < cut)
      ((a.tl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * tExact (n - k) ∧
        (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * tExact (n - k) ≤ (a.th : ℝ)) ∧
      ((a.vl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * vExact (n - k) ∧
        (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * vExact (n - k) ≤ (a.vh : ℝ)) ∧
      ((a.sl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * vExact (n - k) ∧
        (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * vExact (n - k) ≤ (a.sh : ℝ)) ∧
      ((a.fl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * sExact (n - k) ∧
        (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * sExact (n - k) ≤ (a.fh : ℝ))
    else True

private theorem accInvAt_def (l cut d : ℕ) (acc : AccTree) :
    AccInvAt l cut d acc =
      (AccTreeDepth d acc ∧
      ∀ i < 2 ^ d,
        let n := l + i
        if 1 ≤ n ∧ n ≤ 1200 then
          let a := getAcc d acc i
          let S := (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < cut ∧ n - k < cut)
          ((a.tl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * tExact (n - k) ∧
            (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * tExact (n - k) ≤ (a.th : ℝ)) ∧
          ((a.vl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * vExact (n - k) ∧
            (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, tExact k * vExact (n - k) ≤ (a.vh : ℝ)) ∧
          ((a.sl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * vExact (n - k) ∧
            (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * vExact (n - k) ≤ (a.sh : ℝ)) ∧
          ((a.fl : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * sExact (n - k) ∧
            (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, wExact k * sExact (n - k) ≤ (a.fh : ℝ))
        else True) := by
  simp [AccInvAt]

private theorem valBoundsOk_zeroVal (l d : ℕ) (hl : 1200 < l) :
    ValBoundsOk l d (zeroVal d) := by
  rw [valBoundsOk_def]
  refine ⟨valTreeDepth_zeroVal d, fun i _ ↦ ?_⟩
  have hz := getVal_zeroVal l d i
  rw [leafBoundsOk_def]
  refine ⟨by simp [hz.2.1], by simp [hz.2.2.2.1], by simp [hz.2.2.2.2.2.1],
    by simp [hz.2.2.2.2.2.2.2.1], by simp [hz.2.2.2.2.2.2.2.2.2], ?_⟩
  have hgt : l + i = 0 ∨ 1200 < l + i := Or.inr (by omega)
  simp only [hgt, ↓reduceIte]
  exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1,
    hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2⟩

private theorem accInvAt_zero (d : ℕ) : AccInvAt 0 0 d (zeroAcc d) := by
  rw [accInvAt_def]
  refine ⟨accTreeDepth_zeroAcc d, fun i _ ↦ ?_⟩
  dsimp only
  by_cases h_in : 1 ≤ 0 + i ∧ 0 + i ≤ 1200
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h_in))]
    rw [Finset.filter_eq_empty_iff.mpr fun k _ h ↦ absurd h.1 (Nat.not_lt_zero k)]
    simp [getAcc_zeroAcc]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h_in h))]
    trivial

private theorem nat_floor_div_le {x : ℝ} {a d : ℕ} (hd : 0 < d) (h : (a : ℝ) ≤ (d : ℝ) * x) :
    ((a / d : ℕ) : ℝ) ≤ x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : ((a / d : ℕ) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.div_mul_le_self a d
  exact le_of_mul_le_mul_right (h1.trans (h.trans_eq (mul_comm _ _))) hd_pos

private theorem nat_ceil_div_ge {x : ℝ} {b d : ℕ} (hd : 0 < d) (h : (d : ℝ) * x ≤ (b : ℝ)) :
    x ≤ (((b + d - 1) / d : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdm := Nat.div_add_mod (b + d - 1) d
  have hmod := Nat.mod_lt (b + d - 1) hd
  have hnat : b ≤ d * ((b + d - 1) / d) := by omega
  have hreal : (b : ℝ) ≤ (d : ℝ) * (((b + d - 1) / d : ℕ) : ℝ) := by exact_mod_cast hnat
  exact le_of_mul_le_mul_left (h.trans hreal) hd_pos

private theorem evalLeaf_sound {n : ℕ} {acc : AccTree} (hacc : AccInvAt n n 0 acc)
    (hhi : AllHiLe (evalLeaf n acc) = true) :
    ValBoundsOk n 0 (evalLeaf n acc) := by
  rw [accInvAt_def] at hacc
  rw [valBoundsOk_def]
  have hM_pos : (0 : ℝ) < (seamScaleM : ℝ) := Nat.cast_pos.mpr seamScaleM_pos
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨by simp [evalLeaf_def], fun i hi ↦ ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa only [pow_zero] using hi)
    subst hi0
    rw [leafBoundsOk_def, add_zero, evalLeaf_def]
    simp [getVal_zero_leaf]
  by_cases hn1200 : 1200 < n
  · have hne0 : (n == 0) = false := beq_false_of_ne hn0
    refine ⟨by simp [evalLeaf_def, hne0, hn1200], fun i hi ↦ ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa only [pow_zero] using hi)
    subst hi0
    rw [leafBoundsOk_def, add_zero, evalLeaf_def]
    simp [hne0, hn1200, getVal_zero_leaf]
  have hne0 : (n == 0) = false := beq_false_of_ne hn0
  have hnot_out : ¬ (n = 0 ∨ 1200 < n) := by omega
  by_cases hn1 : n = 1
  · subst hn1
    have htd : ValTreeDepth 0 (evalLeaf 1 acc) := by simp [evalLeaf_def]
    have hget_hi := allHiLe_getVal (idx := 1) htd hhi 0
    refine ⟨htd, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa only [pow_zero] using hi)
    subst hi0
    rw [leafBoundsOk_def, add_zero]
    refine ⟨hget_hi.1, hget_hi.2.1, hget_hi.2.2.1, hget_hi.2.2.2.1, hget_hi.2.2.2.2, ?_⟩
    simp only [hnot_out, ↓reduceIte]
    have hget : getVal 1 0 (evalLeaf 1 acc) 0 =
        { n := 1, tl := (135 * seamScaleM) / 367, th := (135 * seamScaleM + 366) / 367,
          wl := (135 * seamScaleM) / 367, wh := (135 * seamScaleM + 366) / 367,
          vl := (135 * seamScaleM) / 367, vh := (135 * seamScaleM + 366) / 367,
          sl := (135 * seamScaleM) / 367, sh := (135 * seamScaleM + 366) / 367,
          fl := 0, fh := 0 } := by simp [evalLeaf_def, getVal_zero_leaf]
    rw [hget]
    have hw1 : wExact 1 = seamRadius := by
      have h := tExact_eq_nat_mul_wExact (n := 1) le_rfl
      rw [tExact_one] at h; simpa using h.symm
    have hv1 : vExact 1 = seamRadius := by
      have h := nat_mul_vExact (n := 1) le_rfl
      rw [tExact_one] at h; simpa using h
    have hs1 : sExact 1 = seamRadius := by
      have h := sExact_eq (n := 1) le_rfl
      simpa [hw1] using h
    have hf1 : fExact 1 = 0 := by rw [fExact_eq]; simp
    have hlo : (((135 * seamScaleM) / 367 : ℕ) : ℝ) ≤ (seamScaleM : ℝ) * seamRadius :=
      nat_floor_div_le (by norm_num) (by rw [seamRadius_def]; push_cast; linarith)
    have hhi_t : (seamScaleM : ℝ) * seamRadius ≤ (((135 * seamScaleM + 366) / 367 : ℕ) : ℝ) :=
      nat_ceil_div_ge (d := 367) (by norm_num) (by rw [seamRadius_def]; push_cast; linarith)
    simp only [tExact_one, hw1, hv1, hs1, hf1, mul_zero, Nat.cast_zero, le_rfl, and_self, and_true]
    exact ⟨hlo, hhi_t⟩
  · have hn2 : 2 ≤ n := by omega
    have hne1 : (n == 1) = false := beq_false_of_ne hn1
    cases acc with
    | node _ _ => exact False.elim (by simpa using hacc.1)
    | leaf atl ath avl avh asl ash afl afh =>
      have htd : ValTreeDepth 0 (evalLeaf n (.leaf atl ath avl avh asl ash afl afh)) := by
        simp [evalLeaf_def, hne0, hn1200, hne1]
      have hget_hi := allHiLe_getVal (idx := n) htd hhi 0
      refine ⟨htd, fun i hi ↦ ?_⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa only [pow_zero] using hi)
      subst hi0
      rw [leafBoundsOk_def, add_zero]
      refine ⟨hget_hi.1, hget_hi.2.1, hget_hi.2.2.1, hget_hi.2.2.2.1, hget_hi.2.2.2.2, ?_⟩
      simp only [hnot_out, ↓reduceIte]
      have hinv := hacc.2 0 (by simp)
      dsimp only at hinv
      have hin : 1 ≤ n ∧ n ≤ 1200 := ⟨by omega, by omega⟩
      simp only [add_zero, hin] at hinv
      have hS_eq : (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < n ∧ n - k < n) =
          Finset.Icc 1 (n - 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]; omega
      rw [hS_eq, getAcc_zero_leaf] at hinv
      obtain ⟨⟨hatl, hath⟩, ⟨havl, havh⟩, ⟨hasl, hash⟩, ⟨hafl, hafh⟩⟩ := hinv
      let denT := 2 * (n - 1) * seamScaleM
      let tlo := (n * atl) / denT
      let thi := (n * ath + denT - 1) / denT
      let wlo := tlo / n
      let whi := (thi + n - 1) / n
      let vlo := (avl + tlo * seamScaleM) / (n * seamScaleM)
      let vhi := (avh + thi * seamScaleM + n * seamScaleM - 1) / (n * seamScaleM)
      let slo := (asl + wlo * seamScaleM) / seamScaleM
      let shi := (ash + whi * seamScaleM + seamScaleM - 1) / seamScaleM
      let flo := afl / seamScaleM
      let fhi := (afh + seamScaleM - 1) / seamScaleM
      have hget_eq : getVal n 0 (evalLeaf n (.leaf atl ath avl avh asl ash afl afh)) 0 =
          { n := n, tl := tlo, th := thi, wl := wlo, wh := whi, vl := vlo, vh := vhi,
            sl := slo, sh := shi, fl := flo, fh := fhi } := by
        simp [evalLeaf_def, hne0, hn1200, hne1, getVal_zero_leaf, denT, tlo, thi, wlo, whi, vlo,
          vhi, slo, shi, flo, fhi]
      rw [hget_eq]
      dsimp only
      have ht_eq := two_mul_sub_one_mul_tExact hn2
      have hdenT_pos : 0 < denT := by
        simp only [denT]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) seamScaleM_pos
      have hdenT_real : (denT : ℝ) * ((seamScaleM : ℝ) * tExact n) =
          (n : ℝ) *
            ((seamScaleM : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 (n - 1), tExact k * tExact (n - k)) := by
        simp only [denT]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_one]
        linear_combination (seamScaleM : ℝ) ^ 2 * ht_eq
      have htlo : (tlo : ℝ) ≤ (seamScaleM : ℝ) * tExact n :=
        nat_floor_div_le hdenT_pos (by
          rw [hdenT_real, Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left hatl (Nat.cast_nonneg n))
      have hthi : (seamScaleM : ℝ) * tExact n ≤ (thi : ℝ) :=
        nat_ceil_div_ge hdenT_pos (by
          rw [hdenT_real, Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left hath (Nat.cast_nonneg n))
      have hw_eq := tExact_eq_nat_mul_wExact (by omega : 1 ≤ n)
      have hwlo : (wlo : ℝ) ≤ (seamScaleM : ℝ) * wExact n :=
        nat_floor_div_le (by omega) (by
          calc (tlo : ℝ) ≤ (seamScaleM : ℝ) * tExact n := htlo
            _ = (n : ℝ) * ((seamScaleM : ℝ) * wExact n) := by rw [hw_eq]; ring)
      have hwhi : (seamScaleM : ℝ) * wExact n ≤ (whi : ℝ) :=
        nat_ceil_div_ge (by omega) (by
          calc (n : ℝ) * ((seamScaleM : ℝ) * wExact n) = (seamScaleM : ℝ) * tExact n := by
                rw [hw_eq]; ring
            _ ≤ (thi : ℝ) := hthi)
      have hv_eq := nat_mul_vExact (by omega : 1 ≤ n)
      have hnM_pos : 0 < n * seamScaleM := Nat.mul_pos (by omega) seamScaleM_pos
      have hv_real : ((n * seamScaleM : ℕ) : ℝ) * ((seamScaleM : ℝ) * vExact n) =
          (seamScaleM : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 (n - 1), tExact k * vExact (n - k) +
            ((seamScaleM : ℝ) * tExact n) * (seamScaleM : ℝ) := by
        push_cast; linear_combination (seamScaleM : ℝ) ^ 2 * hv_eq
      have hvlo : (vlo : ℝ) ≤ (seamScaleM : ℝ) * vExact n :=
        nat_floor_div_le hnM_pos (by
          rw [hv_real]; push_cast
          exact add_le_add havl (mul_le_mul_of_nonneg_right htlo hM_pos.le))
      have hvhi : (seamScaleM : ℝ) * vExact n ≤ (vhi : ℝ) :=
        nat_ceil_div_ge hnM_pos (by
          rw [hv_real]; push_cast
          exact add_le_add havh (mul_le_mul_of_nonneg_right hthi hM_pos.le))
      have hs_eq := sExact_eq (by omega : 1 ≤ n)
      have hs_real : (seamScaleM : ℝ) * ((seamScaleM : ℝ) * sExact n) =
          (seamScaleM : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 (n - 1), wExact k * vExact (n - k) +
            ((seamScaleM : ℝ) * wExact n) * (seamScaleM : ℝ) := by
        linear_combination (seamScaleM : ℝ) ^ 2 * hs_eq
      have hslo : (slo : ℝ) ≤ (seamScaleM : ℝ) * sExact n :=
        nat_floor_div_le seamScaleM_pos (by
          rw [hs_real]; push_cast
          exact add_le_add hasl (mul_le_mul_of_nonneg_right hwlo hM_pos.le))
      have hshi : (seamScaleM : ℝ) * sExact n ≤ (shi : ℝ) :=
        nat_ceil_div_ge seamScaleM_pos (by
          rw [hs_real]; push_cast
          exact add_le_add hash (mul_le_mul_of_nonneg_right hwhi hM_pos.le))
      have hf_eq := fExact_eq n
      have hf_real : (seamScaleM : ℝ) * ((seamScaleM : ℝ) * fExact n) =
          (seamScaleM : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 (n - 1), wExact k * sExact (n - k) := by
        linear_combination (seamScaleM : ℝ) ^ 2 * hf_eq
      have hflo : (flo : ℝ) ≤ (seamScaleM : ℝ) * fExact n :=
        nat_floor_div_le seamScaleM_pos (by rw [hf_real]; exact hafl)
      have hfhi : (seamScaleM : ℝ) * fExact n ≤ (fhi : ℝ) :=
        nat_ceil_div_ge seamScaleM_pos (by rw [hf_real]; exact hafh)
      exact ⟨⟨htlo, hthi⟩, ⟨hwlo, hwhi⟩, ⟨hvlo, hvhi⟩, ⟨hslo, hshi⟩, ⟨hflo, hfhi⟩⟩

private theorem interval_mul_sum_bounds {ι : Type*} (S : Finset ι)
    (al ah bl bh : ι → ℕ) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, (al i : ℝ) ≤ (seamScaleM : ℝ) * a i ∧ (seamScaleM : ℝ) * a i ≤ (ah i : ℝ))
    (hb : ∀ i ∈ S, (bl i : ℝ) ≤ (seamScaleM : ℝ) * b i ∧ (seamScaleM : ℝ) * b i ≤ (bh i : ℝ))
    (ha_nn : ∀ i ∈ S, 0 ≤ a i) (hb_nn : ∀ i ∈ S, 0 ≤ b i) :
    ((∑ i ∈ S, al i * bl i : ℕ) : ℝ) ≤ (seamScaleM : ℝ) ^ 2 * ∑ i ∈ S, a i * b i ∧
      (seamScaleM : ℝ) ^ 2 * ∑ i ∈ S, a i * b i ≤ ((∑ i ∈ S, ah i * bh i : ℕ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i hi ↦ ?_, Finset.sum_le_sum fun i hi ↦ ?_⟩
  · have ha' := ha i hi; have hb' := hb i hi
    calc (al i : ℝ) * (bl i : ℝ)
        ≤ ((seamScaleM : ℝ) * a i) * ((seamScaleM : ℝ) * b i) :=
          mul_le_mul ha'.1 hb'.1 (Nat.cast_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (ha_nn i hi))
      _ = (seamScaleM : ℝ) ^ 2 * (a i * b i) := by ring
  · have ha' := ha i hi; have hb' := hb i hi
    calc (seamScaleM : ℝ) ^ 2 * (a i * b i)
        = ((seamScaleM : ℝ) * a i) * ((seamScaleM : ℝ) * b i) := by ring
      _ ≤ (ah i : ℝ) * (bh i : ℝ) :=
          mul_le_mul ha'.2 hb'.2 (mul_nonneg (Nat.cast_nonneg _) (hb_nn i hi)) (Nat.cast_nonneg _)

private theorem valBounds_leaf_bounds {l d : ℕ} {tr : ValTree} (hV : ValBoundsOk l d tr) :
    (∀ i < 2 ^ d,
      (getVal l d tr i).th ≤ seamScaleM ∧ (getVal l d tr i).wh ≤ seamScaleM ∧
      (getVal l d tr i).vh ≤ seamScaleM ∧ (getVal l d tr i).sh ≤ seamScaleM) ∧
    (∀ i < 2 ^ d,
      (getVal l d tr i).tl ≤ seamScaleM ∧ (getVal l d tr i).wl ≤ seamScaleM ∧
      (getVal l d tr i).vl ≤ seamScaleM ∧ (getVal l d tr i).sl ≤ seamScaleM) := by
  rw [valBoundsOk_def] at hV
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h := hV.2 i hi; rw [leafBoundsOk_def] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · have h := hV.2 i hi; rw [leafBoundsOk_def] at h
    by_cases h0 : l + i = 0 ∨ 1200 < l + i
    · have hc := h.2.2.2.2.2; simp only [h0, ↓reduceIte] at hc; omega
    · have hc := h.2.2.2.2.2; simp only [h0, ↓reduceIte] at hc
      have hthR : ((getVal l d tr i).th : ℝ) ≤ (seamScaleM : ℝ) := by exact_mod_cast h.1
      have hwhR : ((getVal l d tr i).wh : ℝ) ≤ (seamScaleM : ℝ) := by exact_mod_cast h.2.1
      have hvhR : ((getVal l d tr i).vh : ℝ) ≤ (seamScaleM : ℝ) := by exact_mod_cast h.2.2.1
      have hshR : ((getVal l d tr i).sh : ℝ) ≤ (seamScaleM : ℝ) := by exact_mod_cast h.2.2.2.1
      exact ⟨by exact_mod_cast (hc.1.1.trans (hc.1.2.trans hthR)),
        by exact_mod_cast (hc.2.1.1.trans (hc.2.1.2.trans hwhR)),
        by exact_mod_cast (hc.2.2.1.1.trans (hc.2.2.1.2.trans hvhR)),
        by exact_mod_cast (hc.2.2.2.1.1.trans (hc.2.2.2.1.2.trans hshR))⟩

private theorem valBounds_real_at {l d : ℕ} {tr : ValTree} (hV : ValBoundsOk l d tr)
    {i : ℕ} (hi : i < 2 ^ d) (hn1 : 1 ≤ l + i) (hn12 : l + i ≤ 1200) :
    (((getVal l d tr i).tl : ℝ) ≤ (seamScaleM : ℝ) * tExact (l + i) ∧
      (seamScaleM : ℝ) * tExact (l + i) ≤ ((getVal l d tr i).th : ℝ)) ∧
    (((getVal l d tr i).wl : ℝ) ≤ (seamScaleM : ℝ) * wExact (l + i) ∧
      (seamScaleM : ℝ) * wExact (l + i) ≤ ((getVal l d tr i).wh : ℝ)) ∧
    (((getVal l d tr i).vl : ℝ) ≤ (seamScaleM : ℝ) * vExact (l + i) ∧
      (seamScaleM : ℝ) * vExact (l + i) ≤ ((getVal l d tr i).vh : ℝ)) ∧
    (((getVal l d tr i).sl : ℝ) ≤ (seamScaleM : ℝ) * sExact (l + i) ∧
      (seamScaleM : ℝ) * sExact (l + i) ≤ ((getVal l d tr i).sh : ℝ)) := by
  rw [valBoundsOk_def] at hV
  have h := hV.2 i hi
  rw [leafBoundsOk_def] at h
  have hc := h.2.2.2.2.2
  have hnot : ¬ (l + i = 0 ∨ 1200 < l + i) := by omega
  simp only [hnot, ↓reduceIte] at hc
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

private theorem addSelfConv_sound {d : ℕ} (hd : d ≤ 10) {L : ValTree} {accR : AccTree}
    (hL : ValBoundsOk 0 d L) (haccR : AccInvAt (2 ^ d) 0 d accR) :
    AccInvAt (2 ^ d) (2 ^ d) d (addSelfConv (seamBaseB ^ (2 ^ d)) (mkBaseDesc d) L accR) := by
  have hL' : ValBoundsOk 0 d L := hL
  rw [valBoundsOk_def] at hL
  rw [accInvAt_def] at haccR ⊢
  have hpk := packTVWS_eq (idx := 0) hL.1
  let getL : ℕ → LeafRec := getVal 0 d L
  obtain ⟨hbound, hle_lo⟩ := valBounds_leaf_bounds hL'
  let ct := fun k ↦ ∑ i ∈ Finset.range (2 ^ d),
    if i ≤ k ∧ k - i < 2 ^ d then (getL i).tl * (getL (k - i)).tl else 0
  let ctH := fun k ↦ ∑ i ∈ Finset.range (2 ^ d),
    if i ≤ k ∧ k - i < 2 ^ d then (getL i).th * (getL (k - i)).th else 0
  let cv := fun k ↦ ∑ i ∈ Finset.range (2 ^ d),
    if i ≤ k ∧ k - i < 2 ^ d then (getL i).tl * (getL (k - i)).vl else 0
  let cvH := fun k ↦ ∑ i ∈ Finset.range (2 ^ d),
    if i ≤ k ∧ k - i < 2 ^ d then (getL i).th * (getL (k - i)).vh else 0
  let cs := fun k ↦ ∑ i ∈ Finset.range (2 ^ d),
    if i ≤ k ∧ k - i < 2 ^ d then (getL i).wl * (getL (k - i)).vl else 0
  let csH := fun k ↦ ∑ i ∈ Finset.range (2 ^ d),
    if i ≤ k ∧ k - i < 2 ^ d then (getL i).wh * (getL (k - i)).vh else 0
  let cf := fun k ↦ ∑ i ∈ Finset.range (2 ^ d),
    if i ≤ k ∧ k - i < 2 ^ d then (getL i).wl * (getL (k - i)).sl else 0
  let cfH := fun k ↦ ∑ i ∈ Finset.range (2 ^ d),
    if i ≤ k ∧ k - i < 2 ^ d then (getL i).wh * (getL (k - i)).sh else 0
  have d_tl := selfConv_div_eq hd (fun i ↦ (getL i).tl) (fun j ↦ (getL j).tl)
    (fun i hi ↦ (hle_lo i hi).1) (fun i hi ↦ (hle_lo i hi).1)
  have d_th := selfConv_div_eq hd (fun i ↦ (getL i).th) (fun j ↦ (getL j).th)
    (fun i hi ↦ (hbound i hi).1) (fun i hi ↦ (hbound i hi).1)
  have d_vl := selfConv_div_eq hd (fun i ↦ (getL i).tl) (fun j ↦ (getL j).vl)
    (fun i hi ↦ (hle_lo i hi).1) (fun i hi ↦ (hle_lo i hi).2.2.1)
  have d_vh := selfConv_div_eq hd (fun i ↦ (getL i).th) (fun j ↦ (getL j).vh)
    (fun i hi ↦ (hbound i hi).1) (fun i hi ↦ (hbound i hi).2.2.1)
  have d_sl := selfConv_div_eq hd (fun i ↦ (getL i).wl) (fun j ↦ (getL j).vl)
    (fun i hi ↦ (hle_lo i hi).2.1) (fun i hi ↦ (hle_lo i hi).2.2.1)
  have d_sh := selfConv_div_eq hd (fun i ↦ (getL i).wh) (fun j ↦ (getL j).vh)
    (fun i hi ↦ (hbound i hi).2.1) (fun i hi ↦ (hbound i hi).2.2.1)
  have d_fl := selfConv_div_eq hd (fun i ↦ (getL i).wl) (fun j ↦ (getL j).sl)
    (fun i hi ↦ (hle_lo i hi).2.1) (fun i hi ↦ (hle_lo i hi).2.2.2)
  have d_fh := selfConv_div_eq hd (fun i ↦ (getL i).wh) (fun j ↦ (getL j).sh)
    (fun i hi ↦ (hbound i hi).2.1) (fun i hi ↦ (hbound i hi).2.2.2)
  have hunp := unpackAcc_eq haccR.1
    (fun m ↦ ct (2 ^ d + m)) (fun m ↦ ctH (2 ^ d + m))
    (fun m ↦ cv (2 ^ d + m)) (fun m ↦ cvH (2 ^ d + m))
    (fun m ↦ cs (2 ^ d + m)) (fun m ↦ csH (2 ^ d + m))
    (fun m ↦ cf (2 ^ d + m)) (fun m ↦ cfH (2 ^ d + m))
    (fun m hm ↦ d_tl.1 _ (by rw [pow_succ', two_mul]; omega))
    (fun m hm ↦ d_th.1 _ (by rw [pow_succ', two_mul]; omega))
    (fun m hm ↦ d_vl.1 _ (by rw [pow_succ', two_mul]; omega))
    (fun m hm ↦ d_vh.1 _ (by rw [pow_succ', two_mul]; omega))
    (fun m hm ↦ d_sl.1 _ (by rw [pow_succ', two_mul]; omega))
    (fun m hm ↦ d_sh.1 _ (by rw [pow_succ', two_mul]; omega))
    (fun m hm ↦ d_fl.1 _ (by rw [pow_succ', two_mul]; omega))
    (fun m hm ↦ d_fh.1 _ (by rw [pow_succ', two_mul]; omega))
  have hadd_eq : addSelfConv (seamBaseB ^ (2 ^ d)) (mkBaseDesc d) L accR =
      unpackAcc (mkBaseDesc d) accR
        (∑ m ∈ Finset.range (2 ^ d), ct (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), ctH (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), cv (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), cvH (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), cs (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), csH (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), cf (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), cfH (2 ^ d + m) * seamBaseB ^ m) := by
    rw [addSelfConv_def]; dsimp only
    rw [hpk.1, hpk.2.1, hpk.2.2.1, hpk.2.2.2.1, hpk.2.2.2.2.1, hpk.2.2.2.2.2.1,
      hpk.2.2.2.2.2.2.1, hpk.2.2.2.2.2.2.2, d_tl.2, d_th.2, d_vl.2, d_vh.2,
      d_sl.2, d_sh.2, d_fl.2, d_fh.2]
  rw [hadd_eq]
  refine ⟨hunp.1, fun m hm ↦ ?_⟩
  dsimp only
  by_cases hn_range : 1 ≤ 2 ^ d + m ∧ 2 ^ d + m ≤ 1200
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn_range))]
    rw [hunp.2 m hm]
    have hacc_m := haccR.2 m hm
    dsimp only at hacc_m
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn_range))] at hacc_m
    set n := 2 ^ d + m
    have hS0 : (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < 0 ∧ n - k < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ h ↦ absurd h.1 (Nat.not_lt_zero k)
    simp only [hS0, Finset.sum_empty, mul_zero] at hacc_m
    have hacc_zero : (getAcc d accR m).tl = 0 ∧ (getAcc d accR m).vl = 0 ∧
        (getAcc d accR m).sl = 0 ∧ (getAcc d accR m).fl = 0 :=
      ⟨Nat.le_zero.mp (by exact_mod_cast hacc_m.1.1),
        Nat.le_zero.mp (by exact_mod_cast hacc_m.2.1.1),
        Nat.le_zero.mp (by exact_mod_cast hacc_m.2.2.1.1),
        Nat.le_zero.mp (by exact_mod_cast hacc_m.2.2.2.1)⟩
    have hacc_nn : (0 : ℝ) ≤ (getAcc d accR m).th ∧ (0 : ℝ) ≤ (getAcc d accR m).vh ∧
        (0 : ℝ) ≤ (getAcc d accR m).sh ∧ (0 : ℝ) ≤ (getAcc d accR m).fh :=
      ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _⟩
    have hS_eq : ∀ (f : ℕ → ℕ),
        (∑ i ∈ Finset.range (2 ^ d), if i ≤ n ∧ n - i < 2 ^ d then f i else 0) =
          ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < 2 ^ d ∧ n - k < 2 ^ d), f k := by
      intro f
      have hfilt : (Finset.range (2 ^ d)).filter (fun i ↦ i ≤ n ∧ n - i < 2 ^ d) =
          (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < 2 ^ d ∧ n - k < 2 ^ d) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨hk, hkn, hnk⟩
          have hk1 : 1 ≤ k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            have hnk0 : n - 0 < 2 ^ d := hk0 ▸ hnk
            dsimp only [n] at hnk0
            omega
          have hkn1 : k ≤ n - 1 := by
            by_contra hge
            have hkn' : k = n := by omega
            have hk_eq : n < 2 ^ d := hkn' ▸ hk
            dsimp only [n] at hk_eq
            omega
          exact ⟨⟨hk1, hkn1⟩, hk, hnk⟩
        · rintro ⟨⟨_, _⟩, hk, hnk⟩
          exact ⟨hk, by omega, hnk⟩
      rw [← Finset.sum_filter, hfilt]
    have ht_b : ∀ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < 2 ^ d ∧ n - k < 2 ^ d),
        ((getL k).tl : ℝ) ≤ (seamScaleM : ℝ) * tExact k ∧
          (seamScaleM : ℝ) * tExact k ≤ ((getL k).th : ℝ) := fun k hk ↦ by
      have hk' := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hk'.1
      simpa [zero_add] using (valBounds_real_at hL' hk'.2.1 (by omega) (by omega)).1
    have hw_b : ∀ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < 2 ^ d ∧ n - k < 2 ^ d),
        ((getL k).wl : ℝ) ≤ (seamScaleM : ℝ) * wExact k ∧
          (seamScaleM : ℝ) * wExact k ≤ ((getL k).wh : ℝ) := fun k hk ↦ by
      have hk' := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hk'.1
      simpa [zero_add] using (valBounds_real_at hL' hk'.2.1 (by omega) (by omega)).2.1
    have hv_b : ∀ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < 2 ^ d ∧ n - k < 2 ^ d),
        ((getL (n - k)).vl : ℝ) ≤ (seamScaleM : ℝ) * vExact (n - k) ∧
          (seamScaleM : ℝ) * vExact (n - k) ≤ ((getL (n - k)).vh : ℝ) := fun k hk ↦ by
      have hk' := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hk'.1
      simpa [zero_add] using (valBounds_real_at hL' hk'.2.2 (by omega) (by omega)).2.2.1
    have ht_b2 : ∀ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < 2 ^ d ∧ n - k < 2 ^ d),
        ((getL (n - k)).tl : ℝ) ≤ (seamScaleM : ℝ) * tExact (n - k) ∧
          (seamScaleM : ℝ) * tExact (n - k) ≤ ((getL (n - k)).th : ℝ) := fun k hk ↦ by
      have hk' := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hk'.1
      simpa [zero_add] using (valBounds_real_at hL' hk'.2.2 (by omega) (by omega)).1
    have hs_b : ∀ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < 2 ^ d ∧ n - k < 2 ^ d),
        ((getL (n - k)).sl : ℝ) ≤ (seamScaleM : ℝ) * sExact (n - k) ∧
          (seamScaleM : ℝ) * sExact (n - k) ≤ ((getL (n - k)).sh : ℝ) := fun k hk ↦ by
      have hk' := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hk'.1
      simpa [zero_add] using (valBounds_real_at hL' hk'.2.2 (by omega) (by omega)).2.2.2
    have ht_mul := interval_mul_sum_bounds _ (fun k ↦ (getL k).tl) (fun k ↦ (getL k).th)
      (fun k ↦ (getL (n - k)).tl) (fun k ↦ (getL (n - k)).th) tExact (fun k ↦ tExact (n - k))
      ht_b ht_b2 (fun k _ ↦ tExact_nonneg k) (fun k _ ↦ tExact_nonneg (n - k))
    have hv_mul := interval_mul_sum_bounds _ (fun k ↦ (getL k).tl) (fun k ↦ (getL k).th)
      (fun k ↦ (getL (n - k)).vl) (fun k ↦ (getL (n - k)).vh) tExact (fun k ↦ vExact (n - k))
      ht_b hv_b (fun k _ ↦ tExact_nonneg k) (fun k _ ↦ vExact_nonneg (n - k))
    have hs_mul := interval_mul_sum_bounds _ (fun k ↦ (getL k).wl) (fun k ↦ (getL k).wh)
      (fun k ↦ (getL (n - k)).vl) (fun k ↦ (getL (n - k)).vh) wExact (fun k ↦ vExact (n - k))
      hw_b hv_b (fun k _ ↦ wExact_nonneg k) (fun k _ ↦ vExact_nonneg (n - k))
    have hf_mul := interval_mul_sum_bounds _ (fun k ↦ (getL k).wl) (fun k ↦ (getL k).wh)
      (fun k ↦ (getL (n - k)).sl) (fun k ↦ (getL (n - k)).sh) wExact (fun k ↦ sExact (n - k))
      hw_b hs_b (fun k _ ↦ wExact_nonneg k) (fun k _ ↦ sExact_nonneg (n - k))
    simp only [Nat.cast_add, hacc_zero.1, hacc_zero.2.1, hacc_zero.2.2.1, hacc_zero.2.2.2,
      zero_add]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp only [ct]; rw [hS_eq]; exact ht_mul.1
    · dsimp only [ctH]; rw [hS_eq]; exact ht_mul.2.trans (by linarith [hacc_nn.1])
    · dsimp only [cv]; rw [hS_eq]; exact hv_mul.1
    · dsimp only [cvH]; rw [hS_eq]; exact hv_mul.2.trans (by linarith [hacc_nn.2.1])
    · dsimp only [cs]; rw [hS_eq]; exact hs_mul.1
    · dsimp only [csH]; rw [hS_eq]; exact hs_mul.2.trans (by linarith [hacc_nn.2.2.1])
    · dsimp only [cf]; rw [hS_eq]; exact hf_mul.1
    · dsimp only [cfH]; rw [hS_eq]; exact hf_mul.2.trans (by linarith [hacc_nn.2.2.2])
  · simp only [hn_range, ↓reduceIte]

private theorem addCrossConv_sound {d l : ℕ} (hd : d ≤ 10) (hl : 2 ^ (d + 1) ≤ l)
    {L pref : ValTree} {accR : AccTree}
    (hL : ValBoundsOk l d L) (hpref : ValBoundsOk 0 (d + 1) pref)
    (haccR : AccInvAt (l + 2 ^ d) l d accR) :
    AccInvAt (l + 2 ^ d) (l + 2 ^ d) d
      (addCrossConv (seamBaseB ^ (2 ^ d)) (mkBaseDesc d) L pref accR) := by
  have hL' : ValBoundsOk l d L := hL
  have hP' : ValBoundsOk 0 (d + 1) pref := hpref
  rw [valBoundsOk_def] at hL hpref
  rw [accInvAt_def] at haccR ⊢
  have hpL := packTVWS_eq (idx := l) hL.1
  have hpp := packTVWS_eq (idx := 0) hpref.1
  rw [mkBaseDesc_succ] at hpp
  let getL : ℕ → LeafRec := getVal l d L
  let getP : ℕ → LeafRec := getVal 0 (d + 1) pref
  obtain ⟨hL_hi, hL_lo⟩ := valBounds_leaf_bounds hL'
  obtain ⟨hP_hi, hP_lo⟩ := valBounds_leaf_bounds hP'
  have c_tl := crossConv_divMod_eq hd 2
    (fun i ↦ (getL i).tl) (fun j ↦ (getP j).tl) (fun j ↦ (getP j).tl) (fun i ↦ (getL i).tl)
    (fun i hi ↦ (hL_lo i hi).1) (fun j hj ↦ (hP_lo j hj).1)
    (fun j hj ↦ (hP_lo j hj).1) (fun i hi ↦ (hL_lo i hi).1)
  have c_th := crossConv_divMod_eq hd 2
    (fun i ↦ (getL i).th) (fun j ↦ (getP j).th) (fun j ↦ (getP j).th) (fun i ↦ (getL i).th)
    (fun i hi ↦ (hL_hi i hi).1) (fun j hj ↦ (hP_hi j hj).1)
    (fun j hj ↦ (hP_hi j hj).1) (fun i hi ↦ (hL_hi i hi).1)
  have c_vl := crossConv_divMod_eq hd 1
    (fun i ↦ (getL i).tl) (fun j ↦ (getP j).vl) (fun j ↦ (getP j).tl) (fun i ↦ (getL i).vl)
    (fun i hi ↦ (hL_lo i hi).1) (fun j hj ↦ (hP_lo j hj).2.2.1)
    (fun j hj ↦ (hP_lo j hj).1) (fun i hi ↦ (hL_lo i hi).2.2.1)
  have c_vh := crossConv_divMod_eq hd 1
    (fun i ↦ (getL i).th) (fun j ↦ (getP j).vh) (fun j ↦ (getP j).th) (fun i ↦ (getL i).vh)
    (fun i hi ↦ (hL_hi i hi).1) (fun j hj ↦ (hP_hi j hj).2.2.1)
    (fun j hj ↦ (hP_hi j hj).1) (fun i hi ↦ (hL_hi i hi).2.2.1)
  have c_sl := crossConv_divMod_eq hd 1
    (fun i ↦ (getL i).wl) (fun j ↦ (getP j).vl) (fun j ↦ (getP j).wl) (fun i ↦ (getL i).vl)
    (fun i hi ↦ (hL_lo i hi).2.1) (fun j hj ↦ (hP_lo j hj).2.2.1)
    (fun j hj ↦ (hP_lo j hj).2.1) (fun i hi ↦ (hL_lo i hi).2.2.1)
  have c_sh := crossConv_divMod_eq hd 1
    (fun i ↦ (getL i).wh) (fun j ↦ (getP j).vh) (fun j ↦ (getP j).wh) (fun i ↦ (getL i).vh)
    (fun i hi ↦ (hL_hi i hi).2.1) (fun j hj ↦ (hP_hi j hj).2.2.1)
    (fun j hj ↦ (hP_hi j hj).2.1) (fun i hi ↦ (hL_hi i hi).2.2.1)
  have c_fl := crossConv_divMod_eq hd 1
    (fun i ↦ (getL i).wl) (fun j ↦ (getP j).sl) (fun j ↦ (getP j).wl) (fun i ↦ (getL i).sl)
    (fun i hi ↦ (hL_lo i hi).2.1) (fun j hj ↦ (hP_lo j hj).2.2.2)
    (fun j hj ↦ (hP_lo j hj).2.1) (fun i hi ↦ (hL_lo i hi).2.2.2)
  have c_fh := crossConv_divMod_eq hd 1
    (fun i ↦ (getL i).wh) (fun j ↦ (getP j).sh) (fun j ↦ (getP j).wh) (fun i ↦ (getL i).sh)
    (fun i hi ↦ (hL_hi i hi).2.1) (fun j hj ↦ (hP_hi j hj).2.2.2)
    (fun j hj ↦ (hP_hi j hj).2.1) (fun i hi ↦ (hL_hi i hi).2.2.2)
  let b_tl := fun k ↦ 2 * ∑ i ∈ Finset.range (2 ^ d),
    if i ≤ k ∧ k - i < 2 ^ (d + 1) then (getL i).tl * (getP (k - i)).tl else 0
  let b_th := fun k ↦ 2 * ∑ i ∈ Finset.range (2 ^ d),
    if i ≤ k ∧ k - i < 2 ^ (d + 1) then (getL i).th * (getP (k - i)).th else 0
  let b_vl := fun k ↦
    (∑ i ∈ Finset.range (2 ^ d),
      if i ≤ k ∧ k - i < 2 ^ (d + 1) then (getL i).tl * (getP (k - i)).vl else 0) +
    ∑ j ∈ Finset.range (2 ^ (d + 1)),
      if j ≤ k ∧ k - j < 2 ^ d then (getP j).tl * (getL (k - j)).vl else 0
  let b_vh := fun k ↦
    (∑ i ∈ Finset.range (2 ^ d),
      if i ≤ k ∧ k - i < 2 ^ (d + 1) then (getL i).th * (getP (k - i)).vh else 0) +
    ∑ j ∈ Finset.range (2 ^ (d + 1)),
      if j ≤ k ∧ k - j < 2 ^ d then (getP j).th * (getL (k - j)).vh else 0
  let b_sl := fun k ↦
    (∑ i ∈ Finset.range (2 ^ d),
      if i ≤ k ∧ k - i < 2 ^ (d + 1) then (getL i).wl * (getP (k - i)).vl else 0) +
    ∑ j ∈ Finset.range (2 ^ (d + 1)),
      if j ≤ k ∧ k - j < 2 ^ d then (getP j).wl * (getL (k - j)).vl else 0
  let b_sh := fun k ↦
    (∑ i ∈ Finset.range (2 ^ d),
      if i ≤ k ∧ k - i < 2 ^ (d + 1) then (getL i).wh * (getP (k - i)).vh else 0) +
    ∑ j ∈ Finset.range (2 ^ (d + 1)),
      if j ≤ k ∧ k - j < 2 ^ d then (getP j).wh * (getL (k - j)).vh else 0
  let b_fl := fun k ↦
    (∑ i ∈ Finset.range (2 ^ d),
      if i ≤ k ∧ k - i < 2 ^ (d + 1) then (getL i).wl * (getP (k - i)).sl else 0) +
    ∑ j ∈ Finset.range (2 ^ (d + 1)),
      if j ≤ k ∧ k - j < 2 ^ d then (getP j).wl * (getL (k - j)).sl else 0
  let b_fh := fun k ↦
    (∑ i ∈ Finset.range (2 ^ d),
      if i ≤ k ∧ k - i < 2 ^ (d + 1) then (getL i).wh * (getP (k - i)).sh else 0) +
    ∑ j ∈ Finset.range (2 ^ (d + 1)),
      if j ≤ k ∧ k - j < 2 ^ d then (getP j).wh * (getL (k - j)).sh else 0
  have hunp := unpackAcc_eq haccR.1
    (fun m ↦ b_tl (2 ^ d + m)) (fun m ↦ b_th (2 ^ d + m))
    (fun m ↦ b_vl (2 ^ d + m)) (fun m ↦ b_vh (2 ^ d + m))
    (fun m ↦ b_sl (2 ^ d + m)) (fun m ↦ b_sh (2 ^ d + m))
    (fun m ↦ b_fl (2 ^ d + m)) (fun m ↦ b_fh (2 ^ d + m))
    (fun m hm ↦ by simpa [b_tl] using c_tl.1 m hm)
    (fun m hm ↦ by simpa [b_th] using c_th.1 m hm)
    (fun m hm ↦ by simpa [b_vl] using c_vl.1 m hm)
    (fun m hm ↦ by simpa [b_vh] using c_vh.1 m hm)
    (fun m hm ↦ by simpa [b_sl] using c_sl.1 m hm)
    (fun m hm ↦ by simpa [b_sh] using c_sh.1 m hm)
    (fun m hm ↦ by simpa [b_fl] using c_fl.1 m hm)
    (fun m hm ↦ by simpa [b_fh] using c_fh.1 m hm)
  have hadd_eq : addCrossConv (seamBaseB ^ (2 ^ d)) (mkBaseDesc d) L pref accR =
      unpackAcc (mkBaseDesc d) accR
        (∑ m ∈ Finset.range (2 ^ d), b_tl (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), b_th (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), b_vl (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), b_vh (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), b_sl (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), b_sh (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), b_fl (2 ^ d + m) * seamBaseB ^ m)
        (∑ m ∈ Finset.range (2 ^ d), b_fh (2 ^ d + m) * seamBaseB ^ m) := by
    have hmk_tl := c_tl.2; have hmk_th := c_th.2
    have hmk_vl := c_vl.2; have hmk_vh := c_vh.2
    have hmk_sl := c_sl.2; have hmk_sh := c_sh.2
    have hmk_fl := c_fl.2; have hmk_fh := c_fh.2
    dsimp only [getL, getP] at hmk_tl hmk_th hmk_vl hmk_vh hmk_sl hmk_sh hmk_fl hmk_fh
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at hmk_tl hmk_th
    rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hmk_vl hmk_vh hmk_sl hmk_sh hmk_fl hmk_fh
    rw [addCrossConv_def]; dsimp only
    rw [hpL.1, hpL.2.1, hpL.2.2.1, hpL.2.2.2.1, hpL.2.2.2.2.1, hpL.2.2.2.2.2.1,
      hpL.2.2.2.2.2.2.1, hpL.2.2.2.2.2.2.2, hpp.1, hpp.2.1, hpp.2.2.1,
      hpp.2.2.2.1, hpp.2.2.2.2.1, hpp.2.2.2.2.2.1, hpp.2.2.2.2.2.2.1, hpp.2.2.2.2.2.2.2]
    rw [hmk_tl, hmk_th, hmk_vl, hmk_vh, hmk_sl, hmk_sh, hmk_fl, hmk_fh]
    rfl
  rw [hadd_eq]
  refine ⟨hunp.1, fun m hm ↦ ?_⟩
  dsimp only
  by_cases hn_range : 1 ≤ l + 2 ^ d + m ∧ l + 2 ^ d + m ≤ 1200
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn_range))]
    rw [hunp.2 m hm]
    have hacc_m := haccR.2 m hm
    dsimp only at hacc_m
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn_range))] at hacc_m
    set l' := l + 2 ^ d
    set n := l' + m
    let S := (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < l' ∧ n - k < l')
    let Sold := (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < l ∧ n - k < l)
    let SL := (Finset.Icc 1 (n - 1)).filter (fun k ↦ l ≤ k ∧ k < l' ∧ n - k < l)
    let SR := (Finset.Icc 1 (n - 1)).filter (fun k ↦ k < l ∧ l ≤ n - k ∧ n - k < l')
    have hdisj_LR : Disjoint SL SR :=
      Finset.disjoint_filter.mpr fun k _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ by omega
    have hdisj_old : Disjoint Sold (SL ∪ SR) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_union, SL, SR, Sold] at hk1 hk2
      rcases hk2 with ⟨_, hk, _⟩ | ⟨_, _, hnk, _⟩ <;> omega
    have hS_union : S = Sold ∪ (SL ∪ SR) := by
      ext k
      simp only [S, Sold, SL, SR, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hkI, hk_lt, hnk_lt⟩
        by_cases hkl : k < l <;> by_cases hnkl : n - k < l
        · exact Or.inl ⟨hkI, hkl, hnkl⟩
        · exact Or.inr (Or.inr ⟨hkI, hkl, by omega, hnk_lt⟩)
        · exact Or.inr (Or.inl ⟨hkI, by omega, hk_lt, by
            have hk_ge : l ≤ k := by omega
            omega⟩)
        · exfalso; omega
      · rintro (⟨hkI, hkl, hnkl⟩ | (⟨hkI, _, hk_lt, hnk_lt⟩ | ⟨hkI, hkl, _, hnk_lt⟩))
        · exact ⟨hkI, by omega, by omega⟩
        · exact ⟨hkI, hk_lt, by omega⟩
        · exact ⟨hkI, by omega, hnk_lt⟩
    have hSL_sum : ∀ (a b : ℕ → ℕ),
        (∑ i ∈ Finset.range (2 ^ d),
          if i ≤ 2 ^ d + m ∧ 2 ^ d + m - i < 2 ^ (d + 1) then a i * b (2 ^ d + m - i) else 0) =
        ∑ k ∈ SL, a (k - l) * b (n - k) := by
      intro a b
      rw [← Finset.sum_filter (p := fun i ↦ i ≤ 2 ^ d + m ∧ 2 ^ d + m - i < 2 ^ (d + 1))]
      refine Finset.sum_nbij (fun i ↦ l + i)
        (fun i hi ↦ ?_) (fun i₁ _ i₂ _ hEq ↦ by dsimp only at hEq; omega)
        (fun k hk ↦ ?_) (fun i _ ↦ ?_)
      · obtain ⟨hi1, hi2, hi3⟩ := Finset.mem_filter.mp hi
        have hi_lt := Finset.mem_range.mp hi1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega,
          by omega, by omega⟩
      · obtain ⟨hkI, hkl, hkl', hnkl⟩ := Finset.mem_filter.mp hk
        exact ⟨k - l, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩), by dsimp only; omega⟩
      · have : 2 ^ d + m - i = n - (l + i) := by dsimp only [n, l']; omega
        simp only [Nat.add_sub_cancel_left, this]
    have hSR_sum : ∀ (a b : ℕ → ℕ),
        (∑ j ∈ Finset.range (2 ^ (d + 1)),
          if j ≤ 2 ^ d + m ∧ 2 ^ d + m - j < 2 ^ d then b j * a (2 ^ d + m - j) else 0) =
        ∑ k ∈ SR, b k * a (n - k - l) := by
      intro a b
      rw [← Finset.sum_filter (p := fun j ↦ j ≤ 2 ^ d + m ∧ 2 ^ d + m - j < 2 ^ d)]
      refine Finset.sum_nbij (fun j ↦ j)
        (fun j hj ↦ ?_) (fun _ _ _ _ hEq ↦ hEq) (fun k hk ↦ ?_) (fun j _ ↦ ?_)
      · obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.mp hj
        have hj_lt := Finset.mem_range.mp hj1
        have hnj_lt : n - j < l' := by
          have : n - j = l + (2 ^ d + m - j) := by omega
          omega
        have hj1_pos : 1 ≤ j := by
          by_contra h0; have : j = 0 := by omega
          subst this; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1_pos, by omega⟩, by omega,
          by omega, hnj_lt⟩
      · obtain ⟨hkI, hkl, hnkl, hnkl'⟩ := Finset.mem_filter.mp hk
        exact ⟨k, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩), rfl⟩
      · simp only [n, l']; congr 2; omega
    have hSL_eq_SR_t :
        ∑ k ∈ SL, (getL (k - l)).tl * (getP (n - k)).tl =
          ∑ k ∈ SR, (getP k).tl * (getL (n - k - l)).tl := by
      rw [← hSL_sum (fun i ↦ (getL i).tl) (fun j ↦ (getP j).tl),
        ← hSR_sum (fun i ↦ (getL i).tl) (fun j ↦ (getP j).tl)]
      exact (conv2_eq_conv1_symm d (fun i ↦ (getL i).tl) (fun j ↦ (getP j).tl)
        (2 ^ d + m)).symm
    have hSL_eq_SR_th :
        ∑ k ∈ SL, (getL (k - l)).th * (getP (n - k)).th =
          ∑ k ∈ SR, (getP k).th * (getL (n - k - l)).th := by
      rw [← hSL_sum (fun i ↦ (getL i).th) (fun j ↦ (getP j).th),
        ← hSR_sum (fun i ↦ (getL i).th) (fun j ↦ (getP j).th)]
      exact (conv2_eq_conv1_symm d (fun i ↦ (getL i).th) (fun j ↦ (getP j).th)
        (2 ^ d + m)).symm
    have hbtl_eq : b_tl (2 ^ d + m) =
        ∑ k ∈ SL, (getL (k - l)).tl * (getP (n - k)).tl +
          ∑ k ∈ SR, (getP k).tl * (getL (n - k - l)).tl := by
      dsimp only [b_tl]
      rw [hSL_sum (fun i ↦ (getL i).tl) (fun j ↦ (getP j).tl), hSL_eq_SR_t]; ring
    have hbth_eq : b_th (2 ^ d + m) =
        ∑ k ∈ SL, (getL (k - l)).th * (getP (n - k)).th +
          ∑ k ∈ SR, (getP k).th * (getL (n - k - l)).th := by
      dsimp only [b_th]
      rw [hSL_sum (fun i ↦ (getL i).th) (fun j ↦ (getP j).th), hSL_eq_SR_th]; ring
    have hbvl_eq : b_vl (2 ^ d + m) =
        ∑ k ∈ SL, (getL (k - l)).tl * (getP (n - k)).vl +
          ∑ k ∈ SR, (getP k).tl * (getL (n - k - l)).vl := by
      dsimp only [b_vl]
      rw [hSL_sum (fun i ↦ (getL i).tl) (fun j ↦ (getP j).vl),
        hSR_sum (fun i ↦ (getL i).vl) (fun j ↦ (getP j).tl)]
    have hbvh_eq : b_vh (2 ^ d + m) =
        ∑ k ∈ SL, (getL (k - l)).th * (getP (n - k)).vh +
          ∑ k ∈ SR, (getP k).th * (getL (n - k - l)).vh := by
      dsimp only [b_vh]
      rw [hSL_sum (fun i ↦ (getL i).th) (fun j ↦ (getP j).vh),
        hSR_sum (fun i ↦ (getL i).vh) (fun j ↦ (getP j).th)]
    have hbsl_eq : b_sl (2 ^ d + m) =
        ∑ k ∈ SL, (getL (k - l)).wl * (getP (n - k)).vl +
          ∑ k ∈ SR, (getP k).wl * (getL (n - k - l)).vl := by
      dsimp only [b_sl]
      rw [hSL_sum (fun i ↦ (getL i).wl) (fun j ↦ (getP j).vl),
        hSR_sum (fun i ↦ (getL i).vl) (fun j ↦ (getP j).wl)]
    have hbsh_eq : b_sh (2 ^ d + m) =
        ∑ k ∈ SL, (getL (k - l)).wh * (getP (n - k)).vh +
          ∑ k ∈ SR, (getP k).wh * (getL (n - k - l)).vh := by
      dsimp only [b_sh]
      rw [hSL_sum (fun i ↦ (getL i).wh) (fun j ↦ (getP j).vh),
        hSR_sum (fun i ↦ (getL i).vh) (fun j ↦ (getP j).wh)]
    have hbfl_eq : b_fl (2 ^ d + m) =
        ∑ k ∈ SL, (getL (k - l)).wl * (getP (n - k)).sl +
          ∑ k ∈ SR, (getP k).wl * (getL (n - k - l)).sl := by
      dsimp only [b_fl]
      rw [hSL_sum (fun i ↦ (getL i).wl) (fun j ↦ (getP j).sl),
        hSR_sum (fun i ↦ (getL i).sl) (fun j ↦ (getP j).wl)]
    have hbfh_eq : b_fh (2 ^ d + m) =
        ∑ k ∈ SL, (getL (k - l)).wh * (getP (n - k)).sh +
          ∑ k ∈ SR, (getP k).wh * (getL (n - k - l)).sh := by
      dsimp only [b_fh]
      rw [hSL_sum (fun i ↦ (getL i).wh) (fun j ↦ (getP j).sh),
        hSR_sum (fun i ↦ (getL i).sh) (fun j ↦ (getP j).wh)]
    have hL_t : ∀ k ∈ SL, ((getL (k - l)).tl : ℝ) ≤ (seamScaleM : ℝ) * tExact k ∧
        (seamScaleM : ℝ) * tExact k ≤ ((getL (k - l)).th : ℝ) := fun k hk ↦ by
      obtain ⟨hkI, hkl, hkl', _⟩ := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hkI
      simpa [Nat.add_sub_of_le hkl] using
        (valBounds_real_at hL' (by omega : k - l < 2 ^ d) (by omega) (by omega)).1
    have hL_w : ∀ k ∈ SL, ((getL (k - l)).wl : ℝ) ≤ (seamScaleM : ℝ) * wExact k ∧
        (seamScaleM : ℝ) * wExact k ≤ ((getL (k - l)).wh : ℝ) := fun k hk ↦ by
      obtain ⟨hkI, hkl, hkl', _⟩ := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hkI
      simpa [Nat.add_sub_of_le hkl] using
        (valBounds_real_at hL' (by omega : k - l < 2 ^ d) (by omega) (by omega)).2.1
    have hP_t2 : ∀ k ∈ SL, ((getP (n - k)).tl : ℝ) ≤ (seamScaleM : ℝ) * tExact (n - k) ∧
        (seamScaleM : ℝ) * tExact (n - k) ≤ ((getP (n - k)).th : ℝ) := fun k hk ↦ by
      obtain ⟨hkI, hkl, _, hnkl⟩ := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hkI
      simpa [zero_add] using
        (valBounds_real_at hP' (by omega : n - k < 2 ^ (d + 1)) (by omega) (by omega)).1
    have hP_v2 : ∀ k ∈ SL, ((getP (n - k)).vl : ℝ) ≤ (seamScaleM : ℝ) * vExact (n - k) ∧
        (seamScaleM : ℝ) * vExact (n - k) ≤ ((getP (n - k)).vh : ℝ) := fun k hk ↦ by
      obtain ⟨hkI, hkl, _, hnkl⟩ := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hkI
      simpa [zero_add] using
        (valBounds_real_at hP' (by omega : n - k < 2 ^ (d + 1)) (by omega) (by omega)).2.2.1
    have hP_s2 : ∀ k ∈ SL, ((getP (n - k)).sl : ℝ) ≤ (seamScaleM : ℝ) * sExact (n - k) ∧
        (seamScaleM : ℝ) * sExact (n - k) ≤ ((getP (n - k)).sh : ℝ) := fun k hk ↦ by
      obtain ⟨hkI, hkl, _, hnkl⟩ := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hkI
      simpa [zero_add] using
        (valBounds_real_at hP' (by omega : n - k < 2 ^ (d + 1)) (by omega) (by omega)).2.2.2
    have hP_t1 : ∀ k ∈ SR, ((getP k).tl : ℝ) ≤ (seamScaleM : ℝ) * tExact k ∧
        (seamScaleM : ℝ) * tExact k ≤ ((getP k).th : ℝ) := fun k hk ↦ by
      obtain ⟨hkI, hkl, _, _⟩ := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hkI
      simpa [zero_add] using
        (valBounds_real_at hP' (by omega : k < 2 ^ (d + 1)) (by omega) (by omega)).1
    have hP_w1 : ∀ k ∈ SR, ((getP k).wl : ℝ) ≤ (seamScaleM : ℝ) * wExact k ∧
        (seamScaleM : ℝ) * wExact k ≤ ((getP k).wh : ℝ) := fun k hk ↦ by
      obtain ⟨hkI, hkl, _, _⟩ := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hkI
      simpa [zero_add] using
        (valBounds_real_at hP' (by omega : k < 2 ^ (d + 1)) (by omega) (by omega)).2.1
    have hL_t2 : ∀ k ∈ SR, ((getL (n - k - l)).tl : ℝ) ≤ (seamScaleM : ℝ) * tExact (n - k) ∧
        (seamScaleM : ℝ) * tExact (n - k) ≤ ((getL (n - k - l)).th : ℝ) := fun k hk ↦ by
      obtain ⟨hkI, _, hnkl, hnkl'⟩ := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hkI
      simpa [show l + (n - k - l) = n - k by omega] using
        (valBounds_real_at hL' (by omega : n - k - l < 2 ^ d) (by omega) (by omega)).1
    have hL_v2 : ∀ k ∈ SR, ((getL (n - k - l)).vl : ℝ) ≤ (seamScaleM : ℝ) * vExact (n - k) ∧
        (seamScaleM : ℝ) * vExact (n - k) ≤ ((getL (n - k - l)).vh : ℝ) := fun k hk ↦ by
      obtain ⟨hkI, _, hnkl, hnkl'⟩ := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hkI
      simpa [show l + (n - k - l) = n - k by omega] using
        (valBounds_real_at hL' (by omega : n - k - l < 2 ^ d) (by omega) (by omega)).2.2.1
    have hL_s2 : ∀ k ∈ SR, ((getL (n - k - l)).sl : ℝ) ≤ (seamScaleM : ℝ) * sExact (n - k) ∧
        (seamScaleM : ℝ) * sExact (n - k) ≤ ((getL (n - k - l)).sh : ℝ) := fun k hk ↦ by
      obtain ⟨hkI, _, hnkl, hnkl'⟩ := Finset.mem_filter.mp hk
      have hk_mem := Finset.mem_Icc.mp hkI
      simpa [show l + (n - k - l) = n - k by omega] using
        (valBounds_real_at hL' (by omega : n - k - l < 2 ^ d) (by omega) (by omega)).2.2.2
    have split_real : ∀ (g : ℕ → ℝ),
        (seamScaleM : ℝ) ^ 2 * ∑ k ∈ S, g k =
          (seamScaleM : ℝ) ^ 2 * ∑ k ∈ Sold, g k +
            ((seamScaleM : ℝ) ^ 2 * ∑ k ∈ SL, g k + (seamScaleM : ℝ) ^ 2 * ∑ k ∈ SR, g k) := by
      intro g
      rw [hS_union, Finset.sum_union hdisj_old, Finset.sum_union hdisj_LR]
      ring
    have hLt := interval_mul_sum_bounds SL (fun k ↦ (getL (k - l)).tl) (fun k ↦ (getL (k - l)).th)
      (fun k ↦ (getP (n - k)).tl) (fun k ↦ (getP (n - k)).th) tExact (fun k ↦ tExact (n - k))
      hL_t hP_t2 (fun k _ ↦ tExact_nonneg k) (fun k _ ↦ tExact_nonneg (n - k))
    have hRt := interval_mul_sum_bounds SR (fun k ↦ (getP k).tl) (fun k ↦ (getP k).th)
      (fun k ↦ (getL (n - k - l)).tl) (fun k ↦ (getL (n - k - l)).th) tExact
      (fun k ↦ tExact (n - k)) hP_t1 hL_t2 (fun k _ ↦ tExact_nonneg k)
      (fun k _ ↦ tExact_nonneg (n - k))
    have hLv := interval_mul_sum_bounds SL (fun k ↦ (getL (k - l)).tl) (fun k ↦ (getL (k - l)).th)
      (fun k ↦ (getP (n - k)).vl) (fun k ↦ (getP (n - k)).vh) tExact (fun k ↦ vExact (n - k))
      hL_t hP_v2 (fun k _ ↦ tExact_nonneg k) (fun k _ ↦ vExact_nonneg (n - k))
    have hRv := interval_mul_sum_bounds SR (fun k ↦ (getP k).tl) (fun k ↦ (getP k).th)
      (fun k ↦ (getL (n - k - l)).vl) (fun k ↦ (getL (n - k - l)).vh) tExact
      (fun k ↦ vExact (n - k)) hP_t1 hL_v2 (fun k _ ↦ tExact_nonneg k)
      (fun k _ ↦ vExact_nonneg (n - k))
    have hLs := interval_mul_sum_bounds SL (fun k ↦ (getL (k - l)).wl) (fun k ↦ (getL (k - l)).wh)
      (fun k ↦ (getP (n - k)).vl) (fun k ↦ (getP (n - k)).vh) wExact (fun k ↦ vExact (n - k))
      hL_w hP_v2 (fun k _ ↦ wExact_nonneg k) (fun k _ ↦ vExact_nonneg (n - k))
    have hRs := interval_mul_sum_bounds SR (fun k ↦ (getP k).wl) (fun k ↦ (getP k).wh)
      (fun k ↦ (getL (n - k - l)).vl) (fun k ↦ (getL (n - k - l)).vh) wExact
      (fun k ↦ vExact (n - k)) hP_w1 hL_v2 (fun k _ ↦ wExact_nonneg k)
      (fun k _ ↦ vExact_nonneg (n - k))
    have hLf := interval_mul_sum_bounds SL (fun k ↦ (getL (k - l)).wl) (fun k ↦ (getL (k - l)).wh)
      (fun k ↦ (getP (n - k)).sl) (fun k ↦ (getP (n - k)).sh) wExact (fun k ↦ sExact (n - k))
      hL_w hP_s2 (fun k _ ↦ wExact_nonneg k) (fun k _ ↦ sExact_nonneg (n - k))
    have hRf := interval_mul_sum_bounds SR (fun k ↦ (getP k).wl) (fun k ↦ (getP k).wh)
      (fun k ↦ (getL (n - k - l)).sl) (fun k ↦ (getL (n - k - l)).sh) wExact
      (fun k ↦ sExact (n - k)) hP_w1 hL_s2 (fun k _ ↦ wExact_nonneg k)
      (fun k _ ↦ sExact_nonneg (n - k))
    simp only [Nat.cast_add, hbtl_eq, hbth_eq, hbvl_eq, hbvh_eq, hbsl_eq, hbsh_eq,
      hbfl_eq, hbfh_eq]
    rw [split_real (fun k ↦ tExact k * tExact (n - k)),
      split_real (fun k ↦ tExact k * vExact (n - k)),
      split_real (fun k ↦ wExact k * vExact (n - k)),
      split_real (fun k ↦ wExact k * sExact (n - k))]
    refine ⟨⟨by linarith [hacc_m.1.1, hLt.1, hRt.1], by linarith [hacc_m.1.2, hLt.2, hRt.2]⟩,
      ⟨by linarith [hacc_m.2.1.1, hLv.1, hRv.1], by linarith [hacc_m.2.1.2, hLv.2, hRv.2]⟩,
      ⟨by linarith [hacc_m.2.2.1.1, hLs.1, hRs.1], by linarith [hacc_m.2.2.1.2, hLs.2, hRs.2]⟩,
      ⟨by linarith [hacc_m.2.2.2.1, hLf.1, hRf.1], by linarith [hacc_m.2.2.2.2, hLf.2, hRf.2]⟩⟩
  · simp only [hn_range, ↓reduceIte]

private theorem valBoundsOk_merge {l d : ℕ} {L R : ValTree}
    (hL : ValBoundsOk l d L) (hR : ValBoundsOk (l + 2 ^ d) d R) :
    ValBoundsOk l (d + 1) (.node L R) := by
  rw [valBoundsOk_def] at hL hR ⊢
  refine ⟨by rw [valTreeDepth_succ_node]; exact ⟨hL.1, hR.1⟩, fun i hi ↦ ?_⟩
  rw [getVal_succ_node]
  split_ifs with hlt
  · exact hL.2 i hlt
  · have hi_sub : i - 2 ^ d < 2 ^ d := by rw [pow_succ', two_mul] at hi; omega
    have h := hR.2 (i - 2 ^ d) hi_sub
    rwa [show l + 2 ^ d + (i - 2 ^ d) = l + i by omega] at h

private theorem solveTailAux_sound (d l : ℕ) (hd : d ≤ 10) (hl : 2 ^ d ≤ l)
    {pref : ValTree} {acc : AccTree}
    (hpref : ValBoundsOk 0 d pref) (hacc : AccInvAt l l d acc)
    (hhi : AllHiLe (solveTailAux (mkBaseDesc d) (mkTwoDesc d) l pref acc) = true) :
    ValBoundsOk l d (solveTailAux (mkBaseDesc d) (mkTwoDesc d) l pref acc) := by
  induction d generalizing l pref acc with
  | zero =>
    rw [mkBaseDesc_def, mkTwoDesc_def, solveTailAux_nil]
    exact evalLeaf_sound hacc
      (by simpa [mkBaseDesc_def, mkTwoDesc_def, solveTailAux_nil] using hhi)
  | succ d ih =>
    rw [mkBaseDesc_succ, mkTwoDesc_succ] at hhi ⊢
    by_cases hl1200 : 1200 < l
    · have htr : solveTailAux (seamBaseB ^ (2 ^ d) :: mkBaseDesc d) ((2 ^ d) :: mkTwoDesc d) l
          pref acc = zeroVal ((mkBaseDesc d).length + 1) := by
        rw [solveTailAux_def]; cases pref <;> cases acc <;> simp [hl1200]
      rw [htr, mkBaseDesc_length]
      exact valBoundsOk_zeroVal l (d + 1) hl1200
    · cases pref with
      | leaf => exact False.elim (by simp [valBoundsOk_def] at hpref)
      | node prefL prefR =>
        cases acc with
        | leaf => exact False.elim (by simp [accInvAt_def] at hacc)
        | node accL accR =>
          rw [solveTailAux_cons] at hhi ⊢
          simp only [hl1200, ↓reduceIte] at hhi ⊢
          have hpref_sub := (valBoundsOk_def _ _ _).mp hpref
          rw [valTreeDepth_succ_node] at hpref_sub
          have hprefL : ValBoundsOk 0 d prefL := by
            rw [valBoundsOk_def]
            refine ⟨hpref_sub.1.1, fun i hi ↦ ?_⟩
            have h := hpref_sub.2 i (by rw [pow_succ', two_mul]; omega)
            simpa [getVal_succ_node, hi] using h
          have hacc_sub := (accInvAt_def _ _ _ _).mp hacc
          rw [accTreeDepth_succ_node] at hacc_sub
          have haccL : AccInvAt l l d accL := by
            rw [accInvAt_def]
            refine ⟨hacc_sub.1.1, fun i hi ↦ ?_⟩
            have h := hacc_sub.2 i (by rw [pow_succ', two_mul]; omega)
            simpa [getAcc_succ_node, hi] using h
          have haccR : AccInvAt (l + 2 ^ d) l d accR := by
            rw [accInvAt_def]
            refine ⟨hacc_sub.1.2, fun i hi ↦ ?_⟩
            have hi' : 2 ^ d + i < 2 ^ (d + 1) := by rw [pow_succ', two_mul]; omega
            have h := hacc_sub.2 (2 ^ d + i) hi'
            dsimp only at h ⊢
            have hn_not : ¬ 2 ^ d + i < 2 ^ d := by omega
            simp only [getAcc_succ_node, hn_not, ↓reduceIte, Nat.add_sub_cancel_left] at h
            rwa [show l + (2 ^ d + i) = l + 2 ^ d + i by omega] at h
          by_cases hlp : 1200 < l + 2 ^ d
          · simp only [hlp, ↓reduceIte] at hhi ⊢
            rw [allHiLe_node, Bool.and_eq_true] at hhi
            have hL := ih l (by omega)
              (Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hl) hprefL haccL hhi.1
            rw [mkBaseDesc_length]
            exact valBoundsOk_merge hL (valBoundsOk_zeroVal (l + 2 ^ d) d hlp)
          · simp only [hlp, ↓reduceIte] at hhi ⊢
            rw [allHiLe_node, Bool.and_eq_true] at hhi
            have hL := ih l (by omega)
              (Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hl) hprefL haccL hhi.1
            have haccR' := addCrossConv_sound (by omega) hl hL hpref haccR
            have hR := ih (l + 2 ^ d) (by omega) (by omega) hprefL haccR' hhi.2
            exact valBoundsOk_merge hL hR

private theorem solvePrefixAux_sound (d : ℕ) (hd : d ≤ 11) {acc : AccTree}
    (hacc : AccInvAt 0 0 d acc)
    (hhi : AllHiLe (solvePrefixAux (mkBaseDesc d) (mkTwoDesc d) acc) = true) :
    ValBoundsOk 0 d (solvePrefixAux (mkBaseDesc d) (mkTwoDesc d) acc) := by
  induction d generalizing acc with
  | zero =>
    rw [mkBaseDesc_def, mkTwoDesc_def, solvePrefixAux_nil]
    exact evalLeaf_sound hacc
      (by simpa [mkBaseDesc_def, mkTwoDesc_def, solvePrefixAux_nil] using hhi)
  | succ d ih =>
    cases acc with
    | leaf => exact False.elim (by simp [accInvAt_def] at hacc)
    | node accL accR =>
      rw [mkBaseDesc_succ, mkTwoDesc_succ, solvePrefixAux_cons] at hhi ⊢
      rw [allHiLe_node, Bool.and_eq_true] at hhi
      have hacc_sub := (accInvAt_def _ _ _ _).mp hacc
      rw [accTreeDepth_succ_node] at hacc_sub
      have haccL : AccInvAt 0 0 d accL := by
        rw [accInvAt_def]
        refine ⟨hacc_sub.1.1, fun i hi ↦ ?_⟩
        have h := hacc_sub.2 i (by rw [pow_succ', two_mul]; omega)
        simpa [getAcc_succ_node, hi] using h
      have haccR : AccInvAt (2 ^ d) 0 d accR := by
        rw [accInvAt_def]
        refine ⟨hacc_sub.1.2, fun i hi ↦ ?_⟩
        have hi' : 2 ^ d + i < 2 ^ (d + 1) := by rw [pow_succ', two_mul]; omega
        have h := hacc_sub.2 (2 ^ d + i) hi'
        dsimp only at h ⊢
        have hn_not : ¬ 2 ^ d + i < 2 ^ d := by omega
        simp only [getAcc_succ_node, hn_not, ↓reduceIte, Nat.add_sub_cancel_left] at h
        rwa [zero_add] at h
      have hL := ih (by omega) haccL hhi.1
      have haccR' := addSelfConv_sound (by omega) hL haccR
      have hR := solveTailAux_sound d (2 ^ d) (by omega) le_rfl hL haccR' hhi.2
      have hR0 : ValBoundsOk (0 + 2 ^ d) d
          (solveTailAux (mkBaseDesc d) (mkTwoDesc d) (2 ^ d)
            (solvePrefixAux (mkBaseDesc d) (mkTwoDesc d) accL)
            (addSelfConv (seamBaseB ^ (2 ^ d)) (mkBaseDesc d)
              (solvePrefixAux (mkBaseDesc d) (mkTwoDesc d) accL) accR)) := by
        rw [valBoundsOk_def] at hR ⊢
        refine ⟨hR.1, fun i hi ↦ ?_⟩
        simpa [zero_add] using hR.2 i hi
      exact valBoundsOk_merge hL hR0

private def InRangeZero (idx : ℕ) : ℕ → ValTree → Prop
  | 0, tr => ValTreeDepth 0 tr ∧ (1200 < idx → AllHiLe tr = true)
  | d + 1, .node l r => InRangeZero idx d l ∧ InRangeZero (idx + 2 ^ d) d r
  | _ + 1, .leaf _ _ _ _ _ _ _ _ _ _ => False

private theorem inRangeZero_valTreeDepth {idx d : ℕ} {tr : ValTree}
    (h : InRangeZero idx d tr) : ValTreeDepth d tr := by
  induction d generalizing idx tr with
  | zero => exact h.1
  | succ d ih =>
    cases tr with
    | leaf => exact False.elim h
    | node l r => rw [valTreeDepth_succ_node]; exact ⟨ih h.1, ih h.2⟩

private theorem inRangeZero_zeroVal (idx d : ℕ) : InRangeZero idx d (zeroVal d) := by
  induction d generalizing idx with
  | zero => exact ⟨by simp [zeroVal_def], fun _ ↦ by simp [zeroVal_def]⟩
  | succ d ih => rw [zeroVal_def]; exact ⟨ih idx, ih (idx + 2 ^ d)⟩

private theorem inRangeZero_evalLeaf (n : ℕ) (acc : AccTree) :
    InRangeZero n 0 (evalLeaf n acc) := by
  refine ⟨?_, ?_⟩
  · cases acc <;> simp [evalLeaf_def] <;> split_ifs <;> simp
  · intro hn1200
    have hne0 : (n == 0) = false := beq_false_of_ne (by omega)
    simp [evalLeaf_def, hne0, hn1200]

private theorem solveTailAux_inRangeZero (d l : ℕ) {pref : ValTree} {acc : AccTree}
    (hp : ValTreeDepth d pref) (ha : AccTreeDepth d acc) :
    InRangeZero l d (solveTailAux (mkBaseDesc d) (mkTwoDesc d) l pref acc) := by
  induction d generalizing l pref acc with
  | zero =>
    rw [mkBaseDesc_def, mkTwoDesc_def, solveTailAux_nil]
    exact inRangeZero_evalLeaf l acc
  | succ d ih =>
    cases pref with
    | leaf => exact False.elim (by simp at hp)
    | node prefL prefR =>
      cases acc with
      | leaf => exact False.elim (by simp at ha)
      | node accL accR =>
        rw [valTreeDepth_succ_node] at hp
        rw [accTreeDepth_succ_node] at ha
        rw [mkBaseDesc_succ, mkTwoDesc_succ, solveTailAux_cons]
        by_cases hl : 1200 < l
        · simp only [hl, ↓reduceIte, mkBaseDesc_length]
          exact inRangeZero_zeroVal l (d + 1)
        · simp only [hl, ↓reduceIte]
          have hL := ih l hp.1 ha.1
          by_cases hlp : 1200 < l + 2 ^ d
          · simp only [hlp, ↓reduceIte, mkBaseDesc_length]
            exact ⟨hL, inRangeZero_zeroVal (l + 2 ^ d) d⟩
          · simp only [hlp, ↓reduceIte]
            have haR' : AccTreeDepth d
                (addCrossConv (seamBaseB ^ (2 ^ d)) (mkBaseDesc d)
                  (solveTailAux (mkBaseDesc d) (mkTwoDesc d) l prefL accL)
                  (.node prefL prefR) accR) := by
              rw [addCrossConv_def]
              exact unpackAcc_depth _ accR d _ _ _ _ _ _ _ _ (mkBaseDesc_length d) ha.2
            exact ⟨hL, ih (l + 2 ^ d) hp.1 haR'⟩

private theorem solvePrefixAux_inRangeZero (d : ℕ) {acc : AccTree} (ha : AccTreeDepth d acc) :
    InRangeZero 0 d (solvePrefixAux (mkBaseDesc d) (mkTwoDesc d) acc) := by
  induction d generalizing acc with
  | zero =>
    rw [mkBaseDesc_def, mkTwoDesc_def, solvePrefixAux_nil]
    exact inRangeZero_evalLeaf 0 acc
  | succ d ih =>
    cases acc with
    | leaf => exact False.elim (by simp at ha)
    | node accL accR =>
      rw [accTreeDepth_succ_node] at ha
      rw [mkBaseDesc_succ, mkTwoDesc_succ, solvePrefixAux_cons]
      have hL := ih ha.1
      have haR' : AccTreeDepth d
          (addSelfConv (seamBaseB ^ (2 ^ d)) (mkBaseDesc d)
            (solvePrefixAux (mkBaseDesc d) (mkTwoDesc d) accL) accR) := by
        rw [addSelfConv_def]
        exact unpackAcc_depth _ accR d _ _ _ _ _ _ _ _ (mkBaseDesc_length d) ha.2
      have hR := solveTailAux_inRangeZero d (2 ^ d) (inRangeZero_valTreeDepth hL) haR'
      have hR0 : InRangeZero (0 + 2 ^ d) d
          (solveTailAux (mkBaseDesc d) (mkTwoDesc d) (2 ^ d)
            (solvePrefixAux (mkBaseDesc d) (mkTwoDesc d) accL)
            (addSelfConv (seamBaseB ^ (2 ^ d)) (mkBaseDesc d)
              (solvePrefixAux (mkBaseDesc d) (mkTwoDesc d) accL) accR)) := by
        simpa [zero_add] using hR
      exact ⟨hL, hR0⟩

private theorem inRangeZero_allHiLe_of_gt {idx d : ℕ} {tr : ValTree}
    (hz : InRangeZero idx d tr) (hgt : 1200 < idx) : AllHiLe tr = true := by
  induction d generalizing idx tr with
  | zero => exact hz.2 hgt
  | succ d ih =>
    cases tr with
    | leaf => exact False.elim hz
    | node l r =>
      rw [allHiLe_node, Bool.and_eq_true]
      exact ⟨ih hz.1 hgt, ih hz.2 (Nat.lt_of_lt_of_le hgt (Nat.le_add_right idx (2 ^ d)))⟩

private def combineTreeCheck (cl cr : TreeCheck) : TreeCheck :=
  if cl.hasRange && cr.hasRange then
    { ok := cl.ok && cr.ok && adjStepOk cl.last cr.first,
      hasRange := true, first := cl.first, last := cr.last }
  else if cl.hasRange then
    { ok := cl.ok && cr.ok, hasRange := true, first := cl.first, last := cl.last }
  else if cr.hasRange then
    { ok := cl.ok && cr.ok, hasRange := true, first := cr.first, last := cr.last }
  else
    { ok := cl.ok && cr.ok, hasRange := false, first := cl.first, last := cl.last }

private theorem checkValTree_cons_node_combine (idx p2d : ℕ) (p2s : List ℕ) (l r : ValTree) :
    checkValTree idx (p2d :: p2s) (.node l r) =
      if 1200 < idx then
        { ok := true, hasRange := false, first := dummyLeaf, last := dummyLeaf }
      else
        combineTreeCheck (checkValTree idx p2s l) (checkValTree (idx + p2d) p2s r) := by
  rw [checkValTree_cons_node]; rfl

private theorem checkValTree_hasRange_iff (idx d : ℕ) (tr : ValTree) (hz : ValTreeDepth d tr) :
    (checkValTree idx (mkTwoDesc d) tr).hasRange = true ↔
      max idx 81 ≤ min (idx + 2 ^ d - 1) 1200 := by
  induction d generalizing idx tr with
  | zero =>
    cases tr with
    | node _ _ => exact False.elim (by simp at hz)
    | leaf tl th wl wh vl vh sl sh fl fh =>
      rw [mkTwoDesc_def, checkValTree_nil_leaf]
      dsimp only
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [pow_zero]; exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [pow_zero]
        exact ⟨False.elim, fun hle ↦ absurd (by omega) h⟩
  | succ d ih =>
    cases tr with
    | leaf => exact False.elim (by simp at hz)
    | node l r =>
      rw [valTreeDepth_succ_node] at hz
      rw [mkTwoDesc_succ, checkValTree_cons_node_combine]
      by_cases hgt : 1200 < idx
      · simp only [hgt, ↓reduceIte, Bool.false_eq_true, false_iff]
        omega
      · simp only [hgt, ↓reduceIte]
        set cl := checkValTree idx (mkTwoDesc d) l
        set cr := checkValTree (idx + 2 ^ d) (mkTwoDesc d) r
        have h1 : cl.hasRange = true ↔ max idx 81 ≤ min (idx + 2 ^ d - 1) 1200 :=
          ih idx l hz.1
        have h2 : cr.hasRange = true ↔
            max (idx + 2 ^ d) 81 ≤ min (idx + 2 ^ d + 2 ^ d - 1) 1200 :=
          ih (idx + 2 ^ d) r hz.2
        have hp2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ', two_mul]
        have hsub : (combineTreeCheck cl cr).hasRange = true ↔
            (cl.hasRange = true ∨ cr.hasRange = true) := by
          unfold combineTreeCheck
          by_cases hcl : cl.hasRange = true <;> by_cases hcr : cr.hasRange = true <;>
            simp [hcl, hcr]
        refine hsub.trans ?_
        rw [h1, h2, hp2]
        have hp2_pos : 0 < 2 ^ d := by positivity
        omega

private theorem checkValTree_sound_aux (idx d : ℕ) (tr : ValTree) (hz : InRangeZero idx d tr)
    (hck : (checkValTree idx (mkTwoDesc d) tr).ok = true) :
    AllHiLe tr = true ∧
    (∀ i < 2 ^ d, idx + i ≤ 1200 →
      let r := getVal idx d tr i
      leafCheck (idx + i) r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) ∧
    (idx + 2 ^ d ≤ 81 → (checkValTree idx (mkTwoDesc d) tr).hasRange = false) ∧
    (1200 < idx → (checkValTree idx (mkTwoDesc d) tr).hasRange = false) ∧
    ((checkValTree idx (mkTwoDesc d) tr).hasRange = true →
      let c := checkValTree idx (mkTwoDesc d) tr
      ∃ iF iL : ℕ,
        iF < 2 ^ d ∧ iL < 2 ^ d ∧ iF ≤ iL ∧
        81 ≤ idx + iF ∧ idx + iL ≤ 1200 ∧
        idx + iF = max idx 81 ∧
        idx + iL = min (idx + 2 ^ d - 1) 1200 ∧
        c.first = getVal idx d tr iF ∧
        c.last = getVal idx d tr iL ∧
        ∀ m, iF ≤ m → m < iL →
          adjStepOk (getVal idx d tr m) (getVal idx d tr (m + 1)) = true) := by
  induction d generalizing idx tr with
  | zero =>
    have hdepth : ValTreeDepth 0 tr := hz.1
    cases tr with
    | node _ _ => exact False.elim (by simp at hdepth)
    | leaf tl th wl wh vl vh sl sh fl fh =>
      rw [mkTwoDesc_def, checkValTree_nil_leaf] at hck ⊢
      dsimp only at hck ⊢
      have h_all : ∀ b : Bool,
          (if b = true then
            ({ ok := leafCheck idx tl th wl wh vl vh sl sh fl fh, hasRange := true,
               first := { n := idx, tl, th, wl, wh, vl, vh, sl, sh, fl, fh },
               last := { n := idx, tl, th, wl, wh, vl, vh, sl, sh, fl, fh } } : TreeCheck)
          else
            { ok := leafCheck idx tl th wl wh vl vh sl sh fl fh, hasRange := false,
              first := { n := idx, tl, th, wl, wh, vl, vh, sl, sh, fl, fh },
              last := { n := idx, tl, th, wl, wh, vl, vh, sl, sh, fl, fh } }).ok =
          leafCheck idx tl th wl wh vl vh sl sh fl fh := fun b ↦ by cases b <;> rfl
      rw [h_all] at hck
      have hhi : AllHiLe (.leaf tl th wl wh vl vh sl sh fl fh) = true := by
        have hlc := hck
        rw [leafCheck_def] at hlc
        simp only [Bool.and_eq_true] at hlc
        simpa [allHiLe_leaf] using hlc.1.1.1.1.1.1.1.1.1.1.1.1.1.1
      have hleaf : ∀ i < 2 ^ 0, idx + i ≤ 1200 →
          let r := getVal idx 0 (.leaf tl th wl wh vl vh sl sh fl fh) i
          leafCheck (idx + i) r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true := by
        intro i hi _
        have hi0 : i = 0 := by rw [pow_zero] at hi; omega
        subst hi0; simpa [getVal_zero_leaf] using hck
      split_ifs with hrb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrb
        refine ⟨hhi, hleaf, fun hle ↦ by rw [pow_zero] at hle; omega, fun hgt ↦ by omega,
          fun _ ↦ ?_⟩
        refine ⟨0, 0, by simp, by simp, le_rfl, hrb.1, hrb.2, by omega, by rw [pow_zero]; omega,
          by simp [getVal_zero_leaf], by simp [getVal_zero_leaf], fun _ h1 h2 ↦ by omega⟩
      · refine ⟨hhi, hleaf, fun _ ↦ rfl, fun _ ↦ rfl, fun hc ↦ by simp at hc⟩
  | succ d ih =>
    cases tr with
    | leaf => exact False.elim hz
    | node l r =>
      have hzL := hz.1
      have hzR := hz.2
      rw [mkTwoDesc_succ, checkValTree_cons_node_combine] at hck ⊢
      by_cases hgt : 1200 < idx
      · simp only [hgt, ↓reduceIte]
        refine ⟨inRangeZero_allHiLe_of_gt hz hgt, fun i _ hle ↦ by exfalso; omega,
          fun _ ↦ trivial, fun _ ↦ trivial, fun hc ↦ by simp at hc⟩
      · simp only [hgt, ↓reduceIte] at hck ⊢
        set cl := checkValTree idx (mkTwoDesc d) l
        set cr := checkValTree (idx + 2 ^ d) (mkTwoDesc d) r
        have h_ok_lr : cl.ok = true ∧ cr.ok = true := by
          unfold combineTreeCheck at hck
          by_cases hcl : cl.hasRange = true <;> by_cases hcr : cr.hasRange = true
          · have hc : (cl.hasRange && cr.hasRange) = true := by simp [hcl, hcr]
            rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hc)] at hck
            simp only [Bool.and_eq_true] at hck
            exact ⟨hck.1.1, hck.1.2⟩
          · have hcrF : cr.hasRange = false := Bool.eq_false_iff.mpr hcr
            rw [hcl, hcrF] at hck
            simpa only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] using hck
          · have hclF : cl.hasRange = false := Bool.eq_false_iff.mpr hcl
            rw [hclF, hcr] at hck
            simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] using hck
          · have hclF : cl.hasRange = false := Bool.eq_false_iff.mpr hcl
            have hcrF : cr.hasRange = false := Bool.eq_false_iff.mpr hcr
            rw [hclF, hcrF] at hck
            simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] using hck
        have ihL := ih idx l hzL h_ok_lr.1
        have ihR := ih (idx + 2 ^ d) r hzR h_ok_lr.2
        have h_allHi : AllHiLe (.node l r) = true := by
          rw [allHiLe_node, Bool.and_eq_true]; exact ⟨ihL.1, ihR.1⟩
        have h_leaves : ∀ i < 2 ^ (d + 1), idx + i ≤ 1200 →
            let rec' := getVal idx (d + 1) (.node l r) i
            leafCheck (idx + i) rec'.tl rec'.th rec'.wl rec'.wh
              rec'.vl rec'.vh rec'.sl rec'.sh rec'.fl rec'.fh = true := by
          intro i hi hle
          rw [getVal_succ_node]
          split_ifs with hlt
          · exact ihL.2.1 i hlt hle
          · have hi' : i - 2 ^ d < 2 ^ d := by rw [pow_succ', two_mul] at hi; omega
            have hle' : idx + 2 ^ d + (i - 2 ^ d) ≤ 1200 := by omega
            have res := ihR.2.1 (i - 2 ^ d) hi' hle'
            rwa [show idx + 2 ^ d + (i - 2 ^ d) = idx + i by omega] at res
        have h_outL : idx + 2 ^ (d + 1) ≤ 81 → (combineTreeCheck cl cr).hasRange = false := by
          intro hle
          have hp2 : 0 < 2 ^ d := by positivity
          have h1 : cl.hasRange = false :=
            ihL.2.2.1 (by rw [pow_succ', two_mul] at hle; omega)
          have h2 : cr.hasRange = false :=
            ihR.2.2.1 (by rw [pow_succ', two_mul] at hle; omega)
          unfold combineTreeCheck; simp [h1, h2]
        refine ⟨h_allHi, h_leaves, h_outL, False.elim, ?_⟩
        intro hr_true
        have hrL_iff := checkValTree_hasRange_iff idx d l (inRangeZero_valTreeDepth hzL)
        have hrR_iff := checkValTree_hasRange_iff (idx + 2 ^ d) d r (inRangeZero_valTreeDepth hzR)
        unfold combineTreeCheck at hck hr_true ⊢
        by_cases hcl : cl.hasRange = true <;> by_cases hcr : cr.hasRange = true
        · have hcond : (cl.hasRange && cr.hasRange) = true := by simp [hcl, hcr]
          simp only [hcond, ↓reduceIte, Bool.and_eq_true] at hck ⊢
          obtain ⟨iFL, iLL, hiFL, hiLL, hFL_le, h81L, h1200L, hmaxL, hminL, hfL, hlL, hadjL⟩ :=
            ihL.2.2.2.2 hcl
          obtain ⟨iFR, iLR, hiFR, hiLR, hFR_le, h81R, h1200R, hmaxR, hminR, hfR, hlR, hadjR⟩ :=
            ihR.2.2.2.2 hcr
          have hiLL_eq : iLL = 2 ^ d - 1 := by omega
          have hiFR_eq : iFR = 0 := by omega
          have hadj_cross : adjStepOk (getVal idx d l (2 ^ d - 1))
              (getVal (idx + 2 ^ d) d r 0) = true := by
            rw [← hiLL_eq, ← hlL, ← hiFR_eq, ← hfR]
            exact hck.2
          refine ⟨iFL, 2 ^ d + iLR, by rw [pow_succ', two_mul]; omega,
            by rw [pow_succ', two_mul]; omega, by omega, h81L, by omega,
            by omega, by rw [pow_succ', two_mul]; omega,
            by rw [getVal_succ_node]; simp only [hiFL, ↓reduceIte]; exact hfL,
            by
              rw [getVal_succ_node]
              have hnot : ¬ (2 ^ d + iLR < 2 ^ d) := by omega
              simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
              exact hlR,
            fun m hm1 hm2 ↦ ?_⟩
          rw [getVal_succ_node, getVal_succ_node]
          by_cases hm_lt : m + 1 < 2 ^ d
          · have hm_lt0 : m < 2 ^ d := by omega
            simp only [hm_lt0, hm_lt, ↓reduceIte]
            exact hadjL m hm1 (by omega)
          · by_cases hm_eq : m = 2 ^ d - 1
            · subst hm_eq
              have hlt1 : 2 ^ d - 1 < 2 ^ d := Nat.sub_lt (by positivity) (by omega)
              have hnot1 : ¬ (2 ^ d - 1 + 1 < 2 ^ d) := by omega
              simp only [hlt1, hnot1, ↓reduceIte, show 2 ^ d - 1 + 1 - 2 ^ d = 0 by omega]
              exact hadj_cross
            · have hm_ge : ¬ m < 2 ^ d := by omega
              have hm1_ge : ¬ m + 1 < 2 ^ d := by omega
              simp only [hm_ge, hm1_ge, ↓reduceIte, show m + 1 - 2 ^ d = m - 2 ^ d + 1 by omega]
              exact hadjR (m - 2 ^ d) (by omega) (by omega)
        · simp only [hcl, hcr, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨iFL, iLL, hiFL, hiLL, hFL_le, h81L, h1200L, hmaxL, hminL, hfL, hlL, hadjL⟩ :=
            ihL.2.2.2.2 hcl
          have hnotR : ¬ max (idx + 2 ^ d) 81 ≤ min (idx + 2 ^ d + 2 ^ d - 1) 1200 := by
            rw [← hrR_iff]; exact hcr
          have hp2 : 0 < 2 ^ d := by positivity
          have h1200_gt : 1200 < idx + 2 ^ d := by omega
          refine ⟨iFL, iLL, by rw [pow_succ', two_mul]; omega,
            by rw [pow_succ', two_mul]; omega, hFL_le, h81L, h1200L, hmaxL,
            by rw [pow_succ', two_mul]; omega,
            by rw [getVal_succ_node]; simp only [hiFL, ↓reduceIte]; exact hfL,
            by rw [getVal_succ_node]; simp only [hiLL, ↓reduceIte]; exact hlL,
            fun m hm1 hm2 ↦ by
              rw [getVal_succ_node, getVal_succ_node]
              have hm_lt1 : m < 2 ^ d := by omega
              have hm_lt2 : m + 1 < 2 ^ d := by omega
              simp only [hm_lt1, hm_lt2, ↓reduceIte]
              exact hadjL m hm1 hm2⟩
        · simp only [hcl, hcr, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨iFR, iLR, hiFR, hiLR, hFR_le, h81R, h1200R, hmaxR, hminR, hfR, hlR, hadjR⟩ :=
            ihR.2.2.2.2 hcr
          have hnotL : ¬ max idx 81 ≤ min (idx + 2 ^ d - 1) 1200 := by
            rw [← hrL_iff]; exact hcl
          have hp2 : 0 < 2 ^ d := by positivity
          have h81_le : idx + 2 ^ d ≤ 81 := by omega
          refine ⟨2 ^ d + iFR, 2 ^ d + iLR, by rw [pow_succ', two_mul]; omega,
            by rw [pow_succ', two_mul]; omega, by omega, by omega, by omega,
            by omega, by rw [pow_succ', two_mul]; omega,
            by
              rw [getVal_succ_node]
              have hnot : ¬ (2 ^ d + iFR < 2 ^ d) := by omega
              simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
              exact hfR,
            by
              rw [getVal_succ_node]
              have hnot : ¬ (2 ^ d + iLR < 2 ^ d) := by omega
              simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
              exact hlR,
            fun m hm1 hm2 ↦ by
              rw [getVal_succ_node, getVal_succ_node]
              have hnot1 : ¬ (m < 2 ^ d) := by omega
              have hnot2 : ¬ (m + 1 < 2 ^ d) := by omega
              simp only [hnot1, hnot2, ↓reduceIte, show m + 1 - 2 ^ d = m - 2 ^ d + 1 by omega]
              exact hadjR (m - 2 ^ d) (by omega) (by omega)⟩
        · simp only [hcl, hcr, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr_true

/-- Main soundness theorem for `runSeamCheck`: whenever `runSeamCheck = true`, every leaf
`1 ≤ n ≤ 1200` satisfies `LeafBoundsOk n` and `leafCheck n`, and every consecutive pair
`81 ≤ n < 1200` satisfies `adjStepOk`. -/
theorem runSeamCheck_sound (hok : runSeamCheck = true) :
    (∀ n, 1 ≤ n → n ≤ 1200 →
      let tr := solvePrefixAux (mkBaseDesc 11) (mkTwoDesc 11) (zeroAcc 11)
      let r := getVal 0 11 tr n
      LeafBoundsOk n r ∧
        leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) ∧
    (∀ n, 81 ≤ n → n < 1200 →
      let tr := solvePrefixAux (mkBaseDesc 11) (mkTwoDesc 11) (zeroAcc 11)
      adjStepOk (getVal 0 11 tr n) (getVal 0 11 tr (n + 1)) = true) := by
  rw [runSeamCheck_def] at hok
  dsimp only at hok
  rw [Bool.and_eq_true] at hok
  set tr := solvePrefixAux (mkBaseDesc 11) (mkTwoDesc 11) (zeroAcc 11)
  have hz : InRangeZero 0 11 tr := solvePrefixAux_inRangeZero 11 (accTreeDepth_zeroAcc 11)
  obtain ⟨hhi, hleaves, _, _, hrange⟩ := checkValTree_sound_aux 0 11 tr hz hok.1
  have hval := solvePrefixAux_sound 11 (by omega) (accInvAt_zero 11) hhi
  rw [valBoundsOk_def] at hval
  obtain ⟨iF, iL, hiF, hiL, _, _, _, hmax, hmin, _, _, hadj⟩ := hrange hok.2
  have hiF_eq : iF = 81 := by simpa using hmax
  have hiL_eq : iL = 1200 := by norm_num at hmin; exact hmin
  refine ⟨fun n hn1 hn12 ↦ ?_, fun n hn81 hn1200 ↦ ?_⟩
  · have hn2048 : n < 2 ^ 11 := by norm_num; omega
    have h1 := hval.2 n hn2048
    have h2 := hleaves n hn2048 (by omega)
    rw [zero_add] at h1 h2
    exact ⟨h1, h2⟩
  · rw [hiF_eq, hiL_eq] at hadj
    exact hadj n hn81 hn1200

end Papers.arxiv_2609_26134
