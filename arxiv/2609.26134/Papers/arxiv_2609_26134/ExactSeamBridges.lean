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
public import Papers.arxiv_2609_26134.ForestEgf
public import Papers.arxiv_2609_26134.ExactSeamCore
public import Papers.arxiv_2609_26134.ExactSeamPack
public import Papers.arxiv_2609_26134.ExactSeamSound
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Scale-Cancellation and Moment Bridges for `runSeamCheck`

This module proves structural tree depth for `solvePrefixAux`, homogeneous scale cancellation at
$r_0 = 135 / 367$, exact real orbit-ratio identities (`adjRatio_exact_formula`,
`disRatio_exact_formula`, `disOrbit_poly_diff_eq`), unpacking lemmas for `leafCheck`, and
moment/enclosure extraction theorems for `normForestCount`, `meanComp`, `secondMomentComp`, and
`meanDegSq` from `LeafBoundsOk` and `leafCheck`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators

/-! ### Structural tree depth of the CDQ solver output -/

private theorem valTreeDepth_evalLeaf (n : ℕ) (acc : AccTree) :
    ValTreeDepth 0 (evalLeaf n acc) := by
  cases acc <;> simp [evalLeaf_def] <;> split_ifs <;> simp

private theorem valTreeDepth_solveTailAux (d l : ℕ) {pref : ValTree} {acc : AccTree}
    (hp : ValTreeDepth d pref) (ha : AccTreeDepth d acc) :
    ValTreeDepth d (solveTailAux (mkBaseDesc d) (mkTwoDesc d) l pref acc) := by
  induction d generalizing l pref acc with
  | zero =>
    rw [mkBaseDesc_def, mkTwoDesc_def, solveTailAux_nil]
    exact valTreeDepth_evalLeaf l acc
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
          exact valTreeDepth_zeroVal (d + 1)
        · simp only [hl, ↓reduceIte]
          have hL := ih l hp.1 ha.1
          by_cases hlp : 1200 < l + 2 ^ d
          · simp only [hlp, ↓reduceIte, mkBaseDesc_length, valTreeDepth_succ_node]
            exact ⟨hL, valTreeDepth_zeroVal d⟩
          · simp only [hlp, ↓reduceIte, valTreeDepth_succ_node]
            have haR' : AccTreeDepth d
                (addCrossConv (seamBaseB ^ (2 ^ d)) (mkBaseDesc d)
                  (solveTailAux (mkBaseDesc d) (mkTwoDesc d) l prefL accL)
                  (.node prefL prefR) accR) := by
              rw [addCrossConv_def]
              exact unpackAcc_depth _ accR d _ _ _ _ _ _ _ _ (mkBaseDesc_length d) ha.2
            exact ⟨hL, ih (l + 2 ^ d) hp.1 haR'⟩

private theorem valTreeDepth_solvePrefixAux (d : ℕ) {acc : AccTree} (ha : AccTreeDepth d acc) :
    ValTreeDepth d (solvePrefixAux (mkBaseDesc d) (mkTwoDesc d) acc) := by
  induction d generalizing acc with
  | zero =>
    rw [mkBaseDesc_def, mkTwoDesc_def, solvePrefixAux_nil]
    exact valTreeDepth_evalLeaf 0 acc
  | succ d ih =>
    cases acc with
    | leaf => exact False.elim (by simp at ha)
    | node accL accR =>
      rw [accTreeDepth_succ_node] at ha
      rw [mkBaseDesc_succ, mkTwoDesc_succ, solvePrefixAux_cons, valTreeDepth_succ_node]
      have hL := ih ha.1
      have haR' : AccTreeDepth d
          (addSelfConv (seamBaseB ^ (2 ^ d)) (mkBaseDesc d)
            (solvePrefixAux (mkBaseDesc d) (mkTwoDesc d) accL) accR) := by
        rw [addSelfConv_def]
        exact unpackAcc_depth _ accR d _ _ _ _ _ _ _ _ (mkBaseDesc_length d) ha.2
      exact ⟨hL, valTreeDepth_solveTailAux d (2 ^ d) hL haR'⟩

/-- Global vertex-count label equality `(getVal 0 11 tr n).n = n` for `n ≤ 1200`. -/
theorem seamTree_getVal_n_eq {n : ℕ} (hn : n ≤ 1200) :
    let tr := solvePrefixAux (mkBaseDesc 11) (mkTwoDesc 11) (zeroAcc 11)
    (getVal 0 11 tr n).n = n := by
  have hd : ValTreeDepth 11 (solvePrefixAux (mkBaseDesc 11) (mkTwoDesc 11) (zeroAcc 11)) :=
    valTreeDepth_solvePrefixAux 11 (accTreeDepth_zeroAcc 11)
  simpa [zero_add] using getVal_n_eq (idx := 0) hd (by norm_num; omega : n < 2 ^ 11)

/-! ### Homogeneous scale cancellation at $r_0 = 135 / 367$ -/

/-- Homogeneous EGF unscaling factor $n! / (M r_0^n)$ cancelling `seamScaleM` and
`seamRadius ^ n`. -/
noncomputable def seamScaleFactor (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / ((seamScaleM : ℝ) * seamRadius ^ n)

/-- Unfolding identity for `seamScaleFactor`. -/
theorem seamScaleFactor_def (n : ℕ) :
    seamScaleFactor n = (n.factorial : ℝ) / ((seamScaleM : ℝ) * seamRadius ^ n) := by rfl

/-- Strict positivity `0 < seamScaleFactor n`. -/
theorem seamScaleFactor_pos (n : ℕ) : 0 < seamScaleFactor n := by
  rw [seamScaleFactor_def]
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (mul_pos (Nat.cast_pos.mpr seamScaleM_pos) (pow_pos seamRadius_pos n))

private theorem scaled_wExact_mul {n : ℕ} (hn : 1 ≤ n) :
    ((seamScaleM : ℝ) * wExact n) * seamScaleFactor n = (n : ℝ) ^ ((n : ℤ) - 2) := by
  rw [wExact_def, coeff_unrootedTreeEgf, cast_treeFormula_eq_zpow hn, seamScaleFactor_def]
  have hM : (seamScaleM : ℝ) ≠ 0 := (Nat.cast_pos.mpr seamScaleM_pos).ne'
  have hr : seamRadius ^ n ≠ 0 := (pow_pos seamRadius_pos n).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
  field_simp

private theorem scaled_vExact_mul (n : ℕ) :
    ((seamScaleM : ℝ) * vExact n) * seamScaleFactor n = (forestCount n : ℝ) := by
  rw [vExact_def, coeff_forestEgf, seamScaleFactor_def]
  have hM : (seamScaleM : ℝ) ≠ 0 := (Nat.cast_pos.mpr seamScaleM_pos).ne'
  have hr : seamRadius ^ n ≠ 0 := (pow_pos seamRadius_pos n).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
  field_simp

private theorem scaled_sExact_mul (n : ℕ) :
    ((seamScaleM : ℝ) * sExact n) * seamScaleFactor n = (sumComp n : ℝ) := by
  rw [sExact_def, coeff_unrootedTreeEgf_mul_forestEgf, seamScaleFactor_def]
  have hM : (seamScaleM : ℝ) ≠ 0 := (Nat.cast_pos.mpr seamScaleM_pos).ne'
  have hr : seamRadius ^ n ≠ 0 := (pow_pos seamRadius_pos n).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
  field_simp

private theorem scaled_fExact_mul (n : ℕ) :
    ((seamScaleM : ℝ) * fExact n) * seamScaleFactor n = (sumCompFalling n : ℝ) := by
  rw [fExact_def, coeff_unrootedTreeEgf_sq_mul_forestEgf, seamScaleFactor_def]
  have hM : (seamScaleM : ℝ) ≠ 0 := (Nat.cast_pos.mpr seamScaleM_pos).ne'
  have hr : seamRadius ^ n ≠ 0 := (pow_pos seamRadius_pos n).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
  field_simp

/-- Unscaled real enclosures for $n^{n-2}$, $A(n)$, $S_c(n)$, and $\sum_F c(c-1)$ obtained from
`LeafBoundsOk n r` on `1 ≤ n ≤ 1200`. -/
theorem leafBoundsOk_scaled {n : ℕ} {r : LeafRec} (hn1 : 1 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r) :
    ((r.wl : ℝ) * seamScaleFactor n ≤ (n : ℝ) ^ ((n : ℤ) - 2) ∧
      (n : ℝ) ^ ((n : ℤ) - 2) ≤ (r.wh : ℝ) * seamScaleFactor n) ∧
    ((r.vl : ℝ) * seamScaleFactor n ≤ (forestCount n : ℝ) ∧
      (forestCount n : ℝ) ≤ (r.vh : ℝ) * seamScaleFactor n) ∧
    ((r.sl : ℝ) * seamScaleFactor n ≤ (sumComp n : ℝ) ∧
      (sumComp n : ℝ) ≤ (r.sh : ℝ) * seamScaleFactor n) ∧
    ((r.fl : ℝ) * seamScaleFactor n ≤ (sumCompFalling n : ℝ) ∧
      (sumCompFalling n : ℝ) ≤ (r.fh : ℝ) * seamScaleFactor n) := by
  rw [leafBoundsOk_def] at hb
  have hc := hb.2.2.2.2.2
  have hnot : ¬ (n = 0 ∨ 1200 < n) := by omega
  simp only [hnot, ↓reduceIte] at hc
  have hT := (seamScaleFactor_pos n).le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [scaled_wExact_mul hn1] using mul_le_mul_of_nonneg_right hc.2.1.1 hT
  · simpa [scaled_wExact_mul hn1] using mul_le_mul_of_nonneg_right hc.2.1.2 hT
  · simpa [scaled_vExact_mul n] using mul_le_mul_of_nonneg_right hc.2.2.1.1 hT
  · simpa [scaled_vExact_mul n] using mul_le_mul_of_nonneg_right hc.2.2.1.2 hT
  · simpa [scaled_sExact_mul n] using mul_le_mul_of_nonneg_right hc.2.2.2.1.1 hT
  · simpa [scaled_sExact_mul n] using mul_le_mul_of_nonneg_right hc.2.2.2.1.2 hT
  · simpa [scaled_fExact_mul n] using mul_le_mul_of_nonneg_right hc.2.2.2.2.1 hT
  · simpa [scaled_fExact_mul n] using mul_le_mul_of_nonneg_right hc.2.2.2.2.2 hT

/-! ### Exact real orbit and degree-square algebraic identities -/

/-- Exact real identity $n(n-1) N_e(n) = 2 (n A(n) - S_c(n))$ for $n \ge 2$. -/
theorem mul_edgeForestCount_real_eq {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * ((n : ℝ) - 1) * (edgeForestCount n : ℝ) =
      2 * ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) := by
  have hint := congrArg (Int.cast (R := ℝ)) (int_mul_edgeForestCount_eq n)
  push_cast at hint
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hint
  exact hint

/-- Strict positivity $0 < n A(n) - S_c(n)$ for $n \ge 2$. -/
theorem nat_mul_forestCount_sub_sumComp_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ) := by
  have hne : (0 : ℝ) < (edgeForestCount n : ℝ) := Nat.cast_pos.mpr (edgeForestCount_pos hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [this]
  linarith only [mul_edgeForestCount_real_eq hn, mul_pos (mul_pos hn_pos hn1_pos) hne]

/-- Exact real identity $n(n-1)(n-2) N_{\mathrm{adj}}(n) = 2 (3 n A(n) - (n + 2) S_c(n))$
for $n \ge 3$. -/
theorem mul_adjForestCount_real_eq {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (adjForestCount n : ℝ) =
      2 * (3 * (n : ℝ) * (forestCount n : ℝ) - ((n : ℝ) + 2) * (sumComp n : ℝ)) := by
  have hint := congrArg (Int.cast (R := ℝ)) (int_mul_adjForestCount_eq n)
  push_cast at hint
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_one, Nat.cast_ofNat] at hint
  have hsd := sumDegSq_eq_linear_forestCount_sumComp (by omega : 1 ≤ n)
  linarith only [hint, hsd]

/-- Exact real identity
$n(n-1)(n-2)(n-3) N_{\mathrm{dis}}(n) = 4 ((n^2 - 7n) A(n) + 6 S_c(n) + S_{\mathrm{falling}}(n))$
for $n \ge 4$. -/
theorem mul_disForestCount_real_eq {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (disForestCount n : ℝ) =
      4 * (((n : ℝ) ^ 2 - 7 * (n : ℝ)) * (forestCount n : ℝ) +
        6 * (sumComp n : ℝ) + (sumCompFalling n : ℝ)) := by
  have hint := congrArg (Int.cast (R := ℝ)) (int_mul_disForestCount_eq n)
  push_cast at hint
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hint
  have hsd := sumDegSq_eq_linear_forestCount_sumComp (by omega : 1 ≤ n)
  linarith only [hint, hsd]

/-- Exact rational expression for the adjacent correlation ratio
$N_{\mathrm{adj}}(n) A(n) / N_e(n)^2$ in terms of $A(n)$ and $S_c(n)$ for $n \ge 3$. -/
theorem adjRatio_exact_formula {n : ℕ} (hn : 3 ≤ n) :
    (adjForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 =
      ((n : ℝ) * ((n : ℝ) - 1) *
          (3 * (n : ℝ) * (forestCount n : ℝ) - ((n : ℝ) + 2) * (sumComp n : ℝ)) *
          (forestCount n : ℝ)) /
        (2 * ((n : ℝ) - 2) * ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2) := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith only [hn_r]
  have hne : (edgeForestCount n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (edgeForestCount_pos (by omega))).ne'
  have hed : (n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ) ≠ 0 :=
    (nat_mul_forestCount_sub_sumComp_pos (by omega)).ne'
  have he := mul_edgeForestCount_real_eq (by omega : 2 ≤ n)
  have ha := mul_adjForestCount_real_eq hn
  have hden_ne : 2 * ((n : ℝ) - 2) * ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero h2) (pow_ne_zero 2 hed)
  rw [div_eq_div_iff (pow_ne_zero 2 hne) hden_ne]
  apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  calc 4 * ((adjForestCount n : ℝ) * (forestCount n : ℝ) *
        (2 * ((n : ℝ) - 2) * ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2))
      = 2 * ((n : ℝ) - 2) * (adjForestCount n : ℝ) * (forestCount n : ℝ) *
          (2 * ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ))) ^ 2 := by ring
    _ = 2 * ((n : ℝ) - 2) * (adjForestCount n : ℝ) * (forestCount n : ℝ) *
          ((n : ℝ) * ((n : ℝ) - 1) * (edgeForestCount n : ℝ)) ^ 2 := by rw [← he]
    _ = ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (adjForestCount n : ℝ)) *
          (2 * (n : ℝ) * ((n : ℝ) - 1) * (forestCount n : ℝ) *
            (edgeForestCount n : ℝ) ^ 2) := by ring
    _ = (2 * (3 * (n : ℝ) * (forestCount n : ℝ) - ((n : ℝ) + 2) * (sumComp n : ℝ))) *
          (2 * (n : ℝ) * ((n : ℝ) - 1) * (forestCount n : ℝ) *
            (edgeForestCount n : ℝ) ^ 2) := by rw [ha]
    _ = 4 * (((n : ℝ) * ((n : ℝ) - 1) *
          (3 * (n : ℝ) * (forestCount n : ℝ) - ((n : ℝ) + 2) * (sumComp n : ℝ)) *
          (forestCount n : ℝ)) * (edgeForestCount n : ℝ) ^ 2) := by ring

/-- Exact rational expression for the disjoint correlation ratio
$N_{\mathrm{dis}}(n) A(n) / N_e(n)^2$ in terms of $A(n)$, $S_c(n)$, and $S_{\mathrm{falling}}(n)$
for $n \ge 4$. -/
theorem disRatio_exact_formula {n : ℕ} (hn : 4 ≤ n) :
    (disForestCount n : ℝ) * (forestCount n : ℝ) / (edgeForestCount n : ℝ) ^ 2 =
      ((n : ℝ) * ((n : ℝ) - 1) *
          (((n : ℝ) ^ 2 - 7 * (n : ℝ)) * (forestCount n : ℝ) ^ 2 +
            6 * (sumComp n : ℝ) * (forestCount n : ℝ) +
            (sumCompFalling n : ℝ) * (forestCount n : ℝ))) /
        (((n : ℝ) - 2) * ((n : ℝ) - 3) *
          ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2) := by
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith only [hn_r]
  have h3 : (n : ℝ) - 3 ≠ 0 := by linarith only [hn_r]
  have hne : (edgeForestCount n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (edgeForestCount_pos (by omega))).ne'
  have hed : (n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ) ≠ 0 :=
    (nat_mul_forestCount_sub_sumComp_pos (by omega)).ne'
  have he := mul_edgeForestCount_real_eq (by omega : 2 ≤ n)
  have hd := mul_disForestCount_real_eq hn
  rw [div_eq_div_iff (pow_ne_zero 2 hne) (mul_ne_zero (mul_ne_zero h2 h3) (pow_ne_zero 2 hed))]
  apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  calc 4 * ((disForestCount n : ℝ) * (forestCount n : ℝ) *
        (((n : ℝ) - 2) * ((n : ℝ) - 3) *
          ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ)) ^ 2))
      = ((n : ℝ) - 2) * ((n : ℝ) - 3) * (disForestCount n : ℝ) * (forestCount n : ℝ) *
          (2 * ((n : ℝ) * (forestCount n : ℝ) - (sumComp n : ℝ))) ^ 2 := by ring
    _ = ((n : ℝ) - 2) * ((n : ℝ) - 3) * (disForestCount n : ℝ) * (forestCount n : ℝ) *
          ((n : ℝ) * ((n : ℝ) - 1) * (edgeForestCount n : ℝ)) ^ 2 := by rw [← he]
    _ = ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (disForestCount n : ℝ)) *
          ((n : ℝ) * ((n : ℝ) - 1) * (forestCount n : ℝ) * (edgeForestCount n : ℝ) ^ 2) := by ring
    _ = (4 * (((n : ℝ) ^ 2 - 7 * (n : ℝ)) * (forestCount n : ℝ) +
          6 * (sumComp n : ℝ) + (sumCompFalling n : ℝ))) *
          ((n : ℝ) * ((n : ℝ) - 1) * (forestCount n : ℝ) *
            (edgeForestCount n : ℝ) ^ 2) := by rw [hd]
    _ = 4 * (((n : ℝ) * ((n : ℝ) - 1) *
          (((n : ℝ) ^ 2 - 7 * (n : ℝ)) * (forestCount n : ℝ) ^ 2 +
            6 * (sumComp n : ℝ) * (forestCount n : ℝ) +
            (sumCompFalling n : ℝ) * (forestCount n : ℝ))) * (edgeForestCount n : ℝ) ^ 2) := by
          ring

/-- Cancellation polynomial identity isolating the degree-2 vs degree-3 positive/negative split in
the disjoint-orbit inequality. -/
theorem disOrbit_poly_diff_eq (n A Sc Scc : ℝ) :
    (n - 2) * (n - 3) * (n * A - Sc) ^ 2 -
        n * (n - 1) * ((n ^ 2 - 7 * n) * A ^ 2 + 6 * Sc * A + Scc * A) =
      (n * n * (3 * n - 1) * A ^ 2 + 4 * n * n * Sc * A + (n - 2) * (n - 3) * Sc ^ 2) -
        ((2 * n ^ 3 + 6 * n) * Sc * A + n * (n - 1) * Scc * A) := by
  ring

/-! ### Unpacking `leafCheck` components -/

private theorem leafCheck_parts {n tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck n tl th wl wh vl vh sl sh fl fh = true) :
    ((wl ≤ wh ∧ vl ≤ vh ∧ sl ≤ sh ∧ fl ≤ fh) ∧
     (1 ≤ n → n ≤ 80 → n ≠ 4 → 8 * vh < 19 * wl) ∧
     (81 ≤ n → n ≤ 1200 → 1647767 * wh ≤ 10 ^ 6 * vl) ∧
     (81 ≤ n → n ≤ 1200 → 10 * vh ≤ 17 * wl) ∧
     (81 ≤ n → n ≤ 1200 → sh ≤ 2 * vl) ∧
     (81 ≤ n → n ≤ 700 → 10 ^ 4 * sh ≤ 15604 * vl)) ∧
    ((651 ≤ n → n ≤ 1200 → 14819 * vh ≤ 10 ^ 4 * sl ∧ 10 ^ 6 * sh ≤ 1538952 * vl) ∧
     (651 ≤ n → n ≤ 1200 → 10 ^ 4 * (fh + sh) ≤ 29123 * vl) ∧
     (81 ≤ n → n ≤ 650 → (4 * n + 12) * sh ≤ (6 * n + 29) * vl) ∧
     (81 ≤ n → n ≤ 1200 →
       n * (n - 1) * (3 * n * vh - (n + 2) * sl) * vh < 2 * (n - 2) * (n * vl - sh) ^ 2 ∧
       (n + 2) * sl < 3 * n * vh ∧ sh < n * vl) ∧
     (81 ≤ n → n ≤ 1200 →
       (2 * n ^ 3 + 6 * n) * sh * vh + n * (n - 1) * fh * vh <
         n * n * (3 * n - 1) * vl ^ 2 + 4 * n * n * sl * vl + (n - 2) * (n - 3) * sl ^ 2)) ∧
    ((n = 651 →
      1655058038 * wh < 10 ^ 9 * vl ∧ 10 ^ 9 * vh < 1655058039 * wl ∧
      1503838989 * vh < 10 ^ 9 * sl ∧ 10 ^ 9 * sh < 1503838990 * vl ∧
      2765376527 * vh < 10 ^ 9 * (fl + sl) ∧ 10 ^ 9 * (fh + sh) < 2765376528 * vl) ∧
     (n = 81 →
      10 ^ 4 * (81 * (81 - 1) * (3 * 81 * vh - (81 + 2) * sl) * vh) <
        7530 * (2 * (81 - 2) * (81 * vl - sh) ^ 2) ∧
      999846 * ((81 - 2) * (81 - 3) * (81 * vh - sl) ^ 2) <
        10 ^ 6 * (81 * (81 - 1) * ((81 * 81 - 7 * 81) * vl ^ 2 + 6 * sl * vl + fl * vl))) ∧
     (n = 1200 →
      999999305561 * ((1200 - 2) * (1200 - 3) * (1200 * vh - sl) ^ 2) <
        10 ^ 12 * (1200 * (1200 - 1) *
          ((1200 * 1200 - 7 * 1200) * vl ^ 2 + 6 * sl * vl + fl * vl)) ∧
      10 ^ 12 * (1200 * (1200 - 1) *
        ((1200 * 1200 - 7 * 1200) * vh ^ 2 + 6 * sh * vh + fh * vh)) <
        999999305562 * ((1200 - 2) * (1200 - 3) * (1200 * vl - sh) ^ 2))) := by
  rw [leafCheck_def] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hOrd⟩, hSmall⟩, hLo⟩, hUp⟩, hMean2⟩, hMean700⟩,
    hMean651⟩, hSec651⟩, hDegSq⟩, hAdj⟩, hDis⟩, hDisp651⟩, hB81⟩, hD1200⟩
  simp only [decide_eq_true_eq] at hOrd
  refine ⟨⟨⟨hOrd.1.1.1.2, hOrd.1.1.2, hOrd.1.2, hOrd.2⟩,
      fun h1 h2 h3 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩,
    ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩,
    ⟨fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩⟩
  · split_ifs at hSmall with hc
    · exact decide_eq_true_eq.mp hSmall
    · simp only [decide_eq_true_eq] at hc
      exact False.elim (hc ⟨⟨h1, h2⟩, h3⟩)
  · split_ifs at hLo with hc
    · exact decide_eq_true_eq.mp hLo
    · simp only [decide_eq_true_eq] at hc
      exact False.elim (hc ⟨h1, h2⟩)
  · split_ifs at hUp with hc
    · exact decide_eq_true_eq.mp hUp
    · simp only [decide_eq_true_eq] at hc
      exact False.elim (hc ⟨h1, h2⟩)
  · split_ifs at hMean2 with hc
    · exact decide_eq_true_eq.mp hMean2
    · simp only [decide_eq_true_eq] at hc
      exact False.elim (hc ⟨h1, h2⟩)
  · split_ifs at hMean700 with hc
    · exact decide_eq_true_eq.mp hMean700
    · simp only [decide_eq_true_eq] at hc
      exact False.elim (hc ⟨h1, h2⟩)
  · split_ifs at hMean651 with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hMean651; exact hMean651
    · simp only [decide_eq_true_eq] at hc
      exact False.elim (hc ⟨h1, h2⟩)
  · split_ifs at hSec651 with hc
    · exact decide_eq_true_eq.mp hSec651
    · simp only [decide_eq_true_eq] at hc
      exact False.elim (hc ⟨h1, h2⟩)
  · split_ifs at hDegSq with hc
    · exact decide_eq_true_eq.mp hDegSq
    · simp only [decide_eq_true_eq] at hc
      exact False.elim (hc ⟨h1, h2⟩)
  · split_ifs at hAdj with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hAdj
      exact ⟨hAdj.1.1, hAdj.1.2, hAdj.2⟩
    · simp only [decide_eq_true_eq] at hc
      exact False.elim (hc ⟨h1, h2⟩)
  · split_ifs at hDis with hc
    · exact decide_eq_true_eq.mp hDis
    · simp only [decide_eq_true_eq] at hc
      exact False.elim (hc ⟨h1, h2⟩)
  · subst hc
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hDisp651
    exact ⟨hDisp651.1.1.1.1.1, hDisp651.1.1.1.1.2, hDisp651.1.1.1.2,
      hDisp651.1.1.2, hDisp651.1.2, hDisp651.2⟩
  · subst hc
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hB81
    exact hB81
  · subst hc
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hD1200
    exact hD1200

/-- Ordering inequalities `wl ≤ wh`, `vl ≤ vh`, `sl ≤ sh`, `fl ≤ fh` from `leafCheck`. -/
theorem leafCheck_ord {n tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck n tl th wl wh vl vh sl sh fl fh = true) :
    wl ≤ wh ∧ vl ≤ vh ∧ sl ≤ sh ∧ fl ≤ fh :=
  (leafCheck_parts h).1.1

/-- Small-range bound `8 * vh < 19 * wl` from `leafCheck` on `1 ≤ n ≤ 80`, `n ≠ 4`. -/
theorem leafCheck_smallMax {n tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck n tl th wl wh vl vh sl sh fl fh = true)
    (h1 : 1 ≤ n) (h80 : n ≤ 80) (h4 : n ≠ 4) : 8 * vh < 19 * wl :=
  (leafCheck_parts h).1.2.1 h1 h80 h4

/-- Lower `a_n` bound `1647767 * wh ≤ 10^6 * vl` from `leafCheck` on `81 ≤ n ≤ 1200`. -/
theorem leafCheck_lo {n tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck n tl th wl wh vl vh sl sh fl fh = true)
    (h81 : 81 ≤ n) (h12 : n ≤ 1200) : 1647767 * wh ≤ 10 ^ 6 * vl :=
  (leafCheck_parts h).1.2.2.1 h81 h12

/-- Upper `a_n` bound `10 * vh ≤ 17 * wl` from `leafCheck` on `81 ≤ n ≤ 1200`. -/
theorem leafCheck_up {n tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck n tl th wl wh vl vh sl sh fl fh = true)
    (h81 : 81 ≤ n) (h12 : n ≤ 1200) : 10 * vh ≤ 17 * wl :=
  (leafCheck_parts h).1.2.2.2.1 h81 h12

/-- Component-mean bound `sh ≤ 2 * vl` from `leafCheck` on `81 ≤ n ≤ 1200`. -/
theorem leafCheck_mean2 {n tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck n tl th wl wh vl vh sl sh fl fh = true)
    (h81 : 81 ≤ n) (h12 : n ≤ 1200) : sh ≤ 2 * vl :=
  (leafCheck_parts h).1.2.2.2.2.1 h81 h12

/-- Component-mean tail bound `10^4 * sh ≤ 15604 * vl` from `leafCheck` on `81 ≤ n ≤ 700`. -/
theorem leafCheck_mean700 {n tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck n tl th wl wh vl vh sl sh fl fh = true)
    (h81 : 81 ≤ n) (h700 : n ≤ 700) : 10 ^ 4 * sh ≤ 15604 * vl :=
  (leafCheck_parts h).1.2.2.2.2.2 h81 h700

/-- Two-sided component-mean check from `leafCheck` on `651 ≤ n ≤ 1200`. -/
theorem leafCheck_mean651 {n tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck n tl th wl wh vl vh sl sh fl fh = true)
    (h651 : 651 ≤ n) (h12 : n ≤ 1200) :
    14819 * vh ≤ 10 ^ 4 * sl ∧ 10 ^ 6 * sh ≤ 1538952 * vl :=
  (leafCheck_parts h).2.1.1 h651 h12

/-- Second-moment check `10^4 * (fh + sh) ≤ 29123 * vl` from `leafCheck` on `651 ≤ n ≤ 1200`. -/
theorem leafCheck_sec651 {n tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck n tl th wl wh vl vh sl sh fl fh = true)
    (h651 : 651 ≤ n) (h12 : n ≤ 1200) : 10 ^ 4 * (fh + sh) ≤ 29123 * vl :=
  (leafCheck_parts h).2.1.2.1 h651 h12

/-- Degree-square check `(4n + 12) * sh ≤ (6n + 29) * vl` from `leafCheck` on `81 ≤ n ≤ 650`. -/
theorem leafCheck_degSq {n tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck n tl th wl wh vl vh sl sh fl fh = true)
    (h81 : 81 ≤ n) (h650 : n ≤ 650) : (4 * n + 12) * sh ≤ (6 * n + 29) * vl :=
  (leafCheck_parts h).2.1.2.2.1 h81 h650

/-- Strict adjacent-orbit check and subtraction guards from `leafCheck` on `81 ≤ n ≤ 1200`. -/
theorem leafCheck_adj {n tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck n tl th wl wh vl vh sl sh fl fh = true)
    (h81 : 81 ≤ n) (h12 : n ≤ 1200) :
    n * (n - 1) * (3 * n * vh - (n + 2) * sl) * vh < 2 * (n - 2) * (n * vl - sh) ^ 2 ∧
      (n + 2) * sl < 3 * n * vh ∧ sh < n * vl :=
  (leafCheck_parts h).2.1.2.2.2.1 h81 h12

/-- Strict disjoint-orbit check from `leafCheck` on `81 ≤ n ≤ 1200`. -/
theorem leafCheck_dis {n tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck n tl th wl wh vl vh sl sh fl fh = true)
    (h81 : 81 ≤ n) (h12 : n ≤ 1200) :
    (2 * n ^ 3 + 6 * n) * sh * vh + n * (n - 1) * fh * vh <
      n * n * (3 * n - 1) * vl ^ 2 + 4 * n * n * sl * vl + (n - 2) * (n - 3) * sl ^ 2 :=
  (leafCheck_parts h).2.1.2.2.2.2 h81 h12

/-- Nine-decimal display check at `n = 651` from `leafCheck`. -/
theorem leafCheck_disp651 {tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck 651 tl th wl wh vl vh sl sh fl fh = true) :
    1655058038 * wh < 10 ^ 9 * vl ∧ 10 ^ 9 * vh < 1655058039 * wl ∧
    1503838989 * vh < 10 ^ 9 * sl ∧ 10 ^ 9 * sh < 1503838990 * vl ∧
    2765376527 * vh < 10 ^ 9 * (fl + sl) ∧ 10 ^ 9 * (fh + sh) < 2765376528 * vl :=
  (leafCheck_parts h).2.2.1 rfl

/-- Seam bridge check at `n = 81` from `leafCheck`. -/
theorem leafCheck_bridge81 {tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck 81 tl th wl wh vl vh sl sh fl fh = true) :
    10 ^ 4 * (81 * (81 - 1) * (3 * 81 * vh - (81 + 2) * sl) * vh) <
      7530 * (2 * (81 - 2) * (81 * vl - sh) ^ 2) ∧
    999846 * ((81 - 2) * (81 - 3) * (81 * vh - sl) ^ 2) <
      10 ^ 6 * (81 * (81 - 1) * ((81 * 81 - 7 * 81) * vl ^ 2 + 6 * sl * vl + fl * vl)) :=
  (leafCheck_parts h).2.2.2.1 rfl

/-- Twelve-decimal disjoint-ratio check at `n = 1200` from `leafCheck`. -/
theorem leafCheck_disp1200 {tl th wl wh vl vh sl sh fl fh : ℕ}
    (h : leafCheck 1200 tl th wl wh vl vh sl sh fl fh = true) :
    999999305561 * ((1200 - 2) * (1200 - 3) * (1200 * vh - sl) ^ 2) <
      10 ^ 12 * (1200 * (1200 - 1) *
        ((1200 * 1200 - 7 * 1200) * vl ^ 2 + 6 * sl * vl + fl * vl)) ∧
    10 ^ 12 * (1200 * (1200 - 1) *
      ((1200 * 1200 - 7 * 1200) * vh ^ 2 + 6 * sh * vh + fh * vh)) <
      999999305562 * ((1200 - 2) * (1200 - 3) * (1200 * vl - sh) ^ 2) :=
  (leafCheck_parts h).2.2.2.2 rfl

/-! ### Moment and normalised-count extraction from `LeafBoundsOk` -/

private theorem scaled_cmp_le {T x y l h k₁ k₂ : ℝ} (hT : 0 < T) (hk1 : 0 ≤ k₁) (hk2 : 0 ≤ k₂)
    (hx : x ≤ h * T) (hy : l * T ≤ y) (hcmp : k₁ * h ≤ k₂ * l) : k₁ * x ≤ k₂ * y :=
  calc k₁ * x ≤ k₁ * (h * T) := mul_le_mul_of_nonneg_left hx hk1
    _ = (k₁ * h) * T := (mul_assoc _ _ _).symm
    _ ≤ (k₂ * l) * T := mul_le_mul_of_nonneg_right hcmp hT.le
    _ = k₂ * (l * T) := mul_assoc _ _ _
    _ ≤ k₂ * y := mul_le_mul_of_nonneg_left hy hk2

private theorem scaled_cmp_lt {T x y l h k₁ k₂ : ℝ} (hT : 0 < T) (hk1 : 0 ≤ k₁) (hk2 : 0 ≤ k₂)
    (hx : x ≤ h * T) (hy : l * T ≤ y) (hcmp : k₁ * h < k₂ * l) : k₁ * x < k₂ * y :=
  calc k₁ * x ≤ k₁ * (h * T) := mul_le_mul_of_nonneg_left hx hk1
    _ = (k₁ * h) * T := (mul_assoc _ _ _).symm
    _ < (k₂ * l) * T := mul_lt_mul_of_pos_right hcmp hT
    _ = k₂ * (l * T) := mul_assoc _ _ _
    _ ≤ k₂ * y := mul_le_mul_of_nonneg_left hy hk2

/-- Strict upper bound `normForestCount n < 19 / 8` on `1 ≤ n ≤ 80`, `n ≠ 4`. -/
theorem leaf_normForestCount_lt_nineteen_eighths {n : ℕ} {r : LeafRec}
    (hn1 : 1 ≤ n) (hn80 : n ≤ 80) (hne4 : n ≠ 4) (hb : LeafBoundsOk n r)
    (hc : leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    normForestCount n < 19 / 8 := by
  have hs := leafBoundsOk_scaled hn1 (by omega) hb
  have hcmp : (8 : ℝ) * (r.vh : ℝ) < 19 * (r.wl : ℝ) := by
    exact_mod_cast leafCheck_smallMax hc hn1 hn80 hne4
  have hmul := scaled_cmp_lt (seamScaleFactor_pos n) (by norm_num) (by norm_num)
    hs.2.1.2 hs.1.1 hcmp
  have hpow : (0 : ℝ) < (n : ℝ) ^ ((n : ℤ) - 2) := zpow_pos (Nat.cast_pos.mpr hn1) _
  rw [normForestCount_def, div_lt_iff₀ hpow]
  linarith only [hmul]

/-- Strict upper bound `normForestCount n < 5 / 2` on `1 ≤ n ≤ 80`, `n ≠ 4`. -/
theorem leaf_normForestCount_lt_five_halves {n : ℕ} {r : LeafRec}
    (hn1 : 1 ≤ n) (hn80 : n ≤ 80) (hne4 : n ≠ 4) (hb : LeafBoundsOk n r)
    (hc : leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    normForestCount n < 5 / 2 :=
  (leaf_normForestCount_lt_nineteen_eighths hn1 hn80 hne4 hb hc).trans (by norm_num)

/-- Lower bound `1.647767 ≤ normForestCount n` from a leaf check on `81 ≤ n ≤ 1200`. -/
theorem leaf_normForestCount_ge {n : ℕ} {r : LeafRec} (hn81 : 81 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r)
    (hc : leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    (1647767 / 10 ^ 6 : ℝ) ≤ normForestCount n := by
  have hs := leafBoundsOk_scaled (by omega) hn12 hb
  have hcmp : (1647767 : ℝ) * (r.wh : ℝ) ≤ 10 ^ 6 * (r.vl : ℝ) := by
    exact_mod_cast leafCheck_lo hc hn81 hn12
  have hmul := scaled_cmp_le (seamScaleFactor_pos n) (by norm_num) (by norm_num)
    hs.1.2 hs.2.1.1 hcmp
  have hpow : (0 : ℝ) < (n : ℝ) ^ ((n : ℤ) - 2) := zpow_pos (Nat.cast_pos.mpr (by omega)) _
  rw [normForestCount_def, le_div_iff₀ hpow]
  linarith only [hmul]

/-- Upper bound `normForestCount n ≤ 17 / 10` from a leaf check on `81 ≤ n ≤ 1200`. -/
theorem leaf_normForestCount_le {n : ℕ} {r : LeafRec} (hn81 : 81 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r)
    (hc : leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    normForestCount n ≤ 17 / 10 := by
  have hs := leafBoundsOk_scaled (by omega) hn12 hb
  have hcmp : (10 : ℝ) * (r.vh : ℝ) ≤ 17 * (r.wl : ℝ) := by
    exact_mod_cast leafCheck_up hc hn81 hn12
  have hmul := scaled_cmp_le (seamScaleFactor_pos n) (by norm_num) (by norm_num)
    hs.2.1.2 hs.1.1 hcmp
  have hpow : (0 : ℝ) < (n : ℝ) ^ ((n : ℤ) - 2) := zpow_pos (Nat.cast_pos.mpr (by omega)) _
  rw [normForestCount_def, div_le_iff₀ hpow]
  linarith only [hmul]

/-- Component-mean bound `meanComp n ≤ 2` from a leaf check on `81 ≤ n ≤ 1200`. -/
theorem leaf_meanComp_le_two {n : ℕ} {r : LeafRec} (hn81 : 81 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r)
    (hc : leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    meanComp n ≤ 2 := by
  have hs := leafBoundsOk_scaled (by omega) hn12 hb
  have hcmp : (1 : ℝ) * (r.sh : ℝ) ≤ 2 * (r.vl : ℝ) := by
    have h : r.sh ≤ 2 * r.vl := leafCheck_mean2 hc hn81 hn12
    exact_mod_cast (by omega : 1 * r.sh ≤ 2 * r.vl)
  have hmul := scaled_cmp_le (seamScaleFactor_pos n) (by norm_num) (by norm_num)
    hs.2.2.1.2 hs.2.1.1 hcmp
  rw [meanComp_eq_div, div_le_iff₀ (Nat.cast_pos.mpr (forestCount_pos n))]
  linarith only [hmul]

/-- Component-mean tail bound `meanComp n ≤ 15604 / 10 ^ 4` on `81 ≤ n ≤ 700`. -/
theorem leaf_meanComp_le_tail {n : ℕ} {r : LeafRec} (hn81 : 81 ≤ n) (hn700 : n ≤ 700)
    (hb : LeafBoundsOk n r)
    (hc : leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    meanComp n ≤ 15604 / 10 ^ 4 := by
  have hs := leafBoundsOk_scaled (by omega) (by omega) hb
  have hcmp : (10 ^ 4 : ℝ) * (r.sh : ℝ) ≤ 15604 * (r.vl : ℝ) := by
    exact_mod_cast leafCheck_mean700 hc hn81 hn700
  have hmul := scaled_cmp_le (seamScaleFactor_pos n) (by norm_num) (by norm_num)
    hs.2.2.1.2 hs.2.1.1 hcmp
  rw [meanComp_eq_div, div_le_iff₀ (Nat.cast_pos.mpr (forestCount_pos n))]
  linarith only [hmul]

/-- Two-sided component-mean bounds `1.4819 ≤ meanComp n ≤ 1.538952` on `651 ≤ n ≤ 1200`. -/
theorem leaf_meanComp_bounds_651 {n : ℕ} {r : LeafRec} (hn651 : 651 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r)
    (hc : leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    (14819 / 10 ^ 4 : ℝ) ≤ meanComp n ∧ meanComp n ≤ 1538952 / 10 ^ 6 := by
  have hs := leafBoundsOk_scaled (by omega) hn12 hb
  have hM := leafCheck_mean651 hc hn651 hn12
  have hlo : (14819 : ℝ) * (r.vh : ℝ) ≤ 10 ^ 4 * (r.sl : ℝ) := by exact_mod_cast hM.1
  have hhi : (10 ^ 6 : ℝ) * (r.sh : ℝ) ≤ 1538952 * (r.vl : ℝ) := by exact_mod_cast hM.2
  have hT := seamScaleFactor_pos n
  have hA : (0 : ℝ) < (forestCount n : ℝ) := Nat.cast_pos.mpr (forestCount_pos n)
  have hm1 := scaled_cmp_le hT (by norm_num) (by norm_num) hs.2.1.2 hs.2.2.1.1 hlo
  have hm2 := scaled_cmp_le hT (by norm_num) (by norm_num) hs.2.2.1.2 hs.2.1.1 hhi
  rw [meanComp_eq_div, le_div_iff₀ hA, div_le_iff₀ hA]
  exact ⟨by linarith only [hm1], by linarith only [hm2]⟩

/-- Second-moment upper bound `secondMomentComp n ≤ 2.9123` on `651 ≤ n ≤ 1200`. -/
theorem leaf_secondMomentComp_le_651 {n : ℕ} {r : LeafRec} (hn651 : 651 ≤ n) (hn12 : n ≤ 1200)
    (hb : LeafBoundsOk n r)
    (hc : leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    secondMomentComp n ≤ 29123 / 10 ^ 4 := by
  have hs := leafBoundsOk_scaled (by omega) hn12 hb
  have hS : (10 ^ 4 : ℝ) * ((r.fh : ℝ) + (r.sh : ℝ)) ≤ 29123 * (r.vl : ℝ) := by
    exact_mod_cast leafCheck_sec651 hc hn651 hn12
  have hsum : (sumCompFalling n : ℝ) + (sumComp n : ℝ) ≤
      ((r.fh : ℝ) + (r.sh : ℝ)) * seamScaleFactor n := by
    linarith only [hs.2.2.1.2, hs.2.2.2.2]
  have hmul := scaled_cmp_le (seamScaleFactor_pos n) (by norm_num) (by norm_num) hsum hs.2.1.1 hS
  rw [secondMomentComp_eq_div, div_le_iff₀ (Nat.cast_pos.mpr (forestCount_pos n))]
  linarith only [hmul]

/-- Degree-square lower bound `5 * n - 29 / 2 ≤ meanDegSq n` on `81 ≤ n ≤ 650`. -/
theorem leaf_meanDegSq_ge {n : ℕ} {r : LeafRec} (hn81 : 81 ≤ n) (hn650 : n ≤ 650)
    (hb : LeafBoundsOk n r)
    (hc : leafCheck n r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    5 * (n : ℝ) - 29 / 2 ≤ meanDegSq n := by
  have hs := leafBoundsOk_scaled (by omega) (by omega) hb
  have hD : (4 * (n : ℝ) + 12) * (r.sh : ℝ) ≤ (6 * (n : ℝ) + 29) * (r.vl : ℝ) := by
    exact_mod_cast leafCheck_degSq hc hn81 hn650
  have hmul := scaled_cmp_le (seamScaleFactor_pos n) (by positivity) (by positivity)
    hs.2.2.1.2 hs.2.1.1 hD
  have hsd := sumDegSq_eq_linear_forestCount_sumComp (by omega : 1 ≤ n)
  rw [meanDegSq_eq_div, le_div_iff₀ (Nat.cast_pos.mpr (forestCount_pos n))]
  linarith only [hmul, hsd]

/-- Exact nine-decimal enclosures at `n = 651` (`\label{comp:vals}`). -/
theorem leaf_disp_651 {r : LeafRec} (hb : LeafBoundsOk 651 r)
    (hc : leafCheck 651 r.tl r.th r.wl r.wh r.vl r.vh r.sl r.sh r.fl r.fh = true) :
    ((1655058038 / 10 ^ 9 : ℝ) < normForestCount 651 ∧
      normForestCount 651 < 1655058039 / 10 ^ 9) ∧
    ((1503838989 / 10 ^ 9 : ℝ) < meanComp 651 ∧ meanComp 651 < 1503838990 / 10 ^ 9) ∧
    ((2765376527 / 10 ^ 9 : ℝ) < secondMomentComp 651 ∧
      secondMomentComp 651 < 2765376528 / 10 ^ 9) := by
  have hs := leafBoundsOk_scaled (n := 651) (by omega) (by omega) hb
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := leafCheck_disp651 hc
  have hT := seamScaleFactor_pos 651
  have hpow : (0 : ℝ) < ((651 : ℕ) : ℝ) ^ (((651 : ℕ) : ℤ) - 2) := zpow_pos (by positivity) _
  have hA : (0 : ℝ) < (forestCount 651 : ℝ) := Nat.cast_pos.mpr (forestCount_pos 651)
  have h1 := scaled_cmp_lt hT (by norm_num) (by norm_num) hs.1.2 hs.2.1.1
    (show (1655058038 : ℝ) * (r.wh : ℝ) < 10 ^ 9 * (r.vl : ℝ) by exact_mod_cast hd1)
  have h2 := scaled_cmp_lt hT (by norm_num) (by norm_num) hs.2.1.2 hs.1.1
    (show (10 ^ 9 : ℝ) * (r.vh : ℝ) < 1655058039 * (r.wl : ℝ) by exact_mod_cast hd2)
  have h3 := scaled_cmp_lt hT (by norm_num) (by norm_num) hs.2.1.2 hs.2.2.1.1
    (show (1503838989 : ℝ) * (r.vh : ℝ) < 10 ^ 9 * (r.sl : ℝ) by exact_mod_cast hd3)
  have h4 := scaled_cmp_lt hT (by norm_num) (by norm_num) hs.2.2.1.2 hs.2.1.1
    (show (10 ^ 9 : ℝ) * (r.sh : ℝ) < 1503838990 * (r.vl : ℝ) by exact_mod_cast hd4)
  have hs_lo_bnd : ((r.fl : ℝ) + (r.sl : ℝ)) * seamScaleFactor 651 ≤
      (sumCompFalling 651 : ℝ) + (sumComp 651 : ℝ) := by linarith only [hs.2.2.2.1, hs.2.2.1.1]
  have hs_hi_bnd : (sumCompFalling 651 : ℝ) + (sumComp 651 : ℝ) ≤
      ((r.fh : ℝ) + (r.sh : ℝ)) * seamScaleFactor 651 := by linarith only [hs.2.2.2.2, hs.2.2.1.2]
  have h5 := scaled_cmp_lt hT (by norm_num) (by norm_num) hs.2.1.2 hs_lo_bnd
    (show (2765376527 : ℝ) * (r.vh : ℝ) < 10 ^ 9 * ((r.fl : ℝ) + (r.sl : ℝ)) by
      exact_mod_cast hd5)
  have h6 := scaled_cmp_lt hT (by norm_num) (by norm_num) hs_hi_bnd hs.2.1.1
    (show (10 ^ 9 : ℝ) * ((r.fh : ℝ) + (r.sh : ℝ)) < 2765376528 * (r.vl : ℝ) by
      exact_mod_cast hd6)
  rw [normForestCount_def, lt_div_iff₀ hpow, div_lt_iff₀ hpow,
    meanComp_eq_div, lt_div_iff₀ hA, div_lt_iff₀ hA,
    secondMomentComp_eq_div, lt_div_iff₀ hA, div_lt_iff₀ hA]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 9)]; linarith only [h1]
  · rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 9)]; linarith only [h2]
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 9)]; linarith only [h3]
  · rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 9)]; linarith only [h4]
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 9)]; linarith only [h5]
  · rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 9)]; linarith only [h6]

end Papers.arxiv_2609_26134
