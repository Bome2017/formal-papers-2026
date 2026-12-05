module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.ColeBracket
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Constant-Depth Single-Node CREW Merge for Cole's Parallel Merge Sort

This module implements `coleNodeMergeProg`, the `O(1)`-depth, `O(|A_new| + |B_new| + 1)`-work
CREW PRAM subroutine executed at every active node `(i, u)` during stage `t` of Cole's (1988)
pipelined parallel merge sort.

## Main definitions

- `coleRankOldProg`: ranks every element of `L_old` in `A_new` and `B_new` in `O(1)` depth using
  the 3-cover ranks from `rSup_prev` and `coleBracketScanProg`.
- `coleInvertRankProg`: inverts a monotone rank array with step size `≤ 5` in `O(1)` depth.
- `coleScatterHalfProg`: cross-ranks one sorted half (`A_new` or `B_new`) against the other in
  `O(1)` depth and scatters into `L_next` and `rA_next`.
- `coleNodeMergeProg`: complete 5-step `O(1)`-depth node update producing `L_next`, `rA_next`,
  and (when `szSupCur > 0`) `rSup_next`.

## Main results

- `eval_coleNodeMergeProg`: exact CREW specification of `coleNodeMergeProg` with `O(szANew + 1)`
  work and `O(1)` depth.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Pure bracket and scatter combinatorics -/

/-- Bracket from `A_old`'s rank in `A_new` for any `x` with `r = rankOf lt A_old x`:
`lo ≤ rankOf lt A_new x ≤ hi`, `hi ≤ A_new.length`, and `hi - lo ≤ 5`. -/
theorem bracket_from_sup {lt : ℕ → ℕ → Bool}
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true)
    {Aold Anew : List ℕ}
    (hAold : Aold.Pairwise (fun a b ↦ lt a b = true))
    (hCov : GoodCover lt Aold Anew) (x : ℕ) :
    let r := rankOf lt Aold x
    let lo := if h0 : 0 < r then rankOf lt Anew (Aold[r - 1]'(by
      have := rankOf_le_length lt Aold x; omega)) else 0
    let hi := if hlt : r < Aold.length then rankOf lt Anew (Aold[r]'hlt) else Anew.length
    lo ≤ rankOf lt Anew x ∧ rankOf lt Anew x ≤ hi ∧ hi ≤ Anew.length ∧ hi - lo ≤ 5 := by
  set r := rankOf lt Aold x
  have hrLe : r ≤ Aold.length := rankOf_le_length lt Aold x
  set lo := if h0 : 0 < r then rankOf lt Anew (Aold[r - 1]'(by omega)) else 0
  set hi := if hlt : r < Aold.length then rankOf lt Anew (Aold[r]'hlt) else Anew.length
  have hiff := getElem_lt_iff_lt_rankOf lt hirrefl htrans htotal hAold x
  have hloLe : lo ≤ rankOf lt Anew x := by
    dsimp only [lo]
    split_ifs with h0
    · have hlt : lt (Aold[r - 1]'(by omega)) x = true := (hiff (r - 1) (by omega)).mpr (by omega)
      exact rankOf_mono_of_lt lt htrans hlt
    · exact Nat.zero_le _
  have hhiGe : rankOf lt Anew x ≤ hi := by
    dsimp only [hi]
    split_ifs with hlt
    · have hnot : ¬ lt (Aold[r]'hlt) x = true := fun h ↦ by
        have := (hiff r hlt).mp h; omega
      rcases htotal x (Aold[r]'hlt) with h1 | hEq | h2
      · exact rankOf_mono_of_lt lt htrans h1
      · rw [hEq]
      · exact absurd h2 hnot
    · exact rankOf_le_length lt Anew x
  have hhiLen : hi ≤ Anew.length := by
    dsimp only [hi]
    split_ifs with hlt
    · exact rankOf_le_length lt Anew _
    · exact le_refl _
  have hWidth : hi - lo ≤ 5 := by
    let optLo : Option ℕ := if h0 : 0 < r then some (Aold[r - 1]'(by omega)) else none
    let optHi : Option ℕ := if hlt : r < Aold.length then some (Aold[r]'hlt) else none
    have hEqA : intervalCnt lt Anew optLo optHi = hi - lo := by
      rw [intervalCnt_eq]
      dsimp only [optLo, optHi, lo, hi]
      split_ifs <;> simp
    have hCntOld : intervalCnt lt Aold optLo optHi ≤ 1 := by
      rw [intervalCnt_eq]
      by_cases h0 : 0 < r <;> by_cases hlt : r < Aold.length
      · simp only [optLo, optHi, h0, hlt, dite_true, optRankLo_some, optRankHi_some]
        rw [rankOf_getElem lt hirrefl htrans htotal hAold hlt,
          rankOf_getElem lt hirrefl htrans htotal hAold (by omega)]
        omega
      · simp only [optLo, optHi, h0, hlt, dite_true, dite_false, optRankLo_some, optRankHi_none]
        rw [rankOf_getElem lt hirrefl htrans htotal hAold (by omega)]
        omega
      · simp only [optLo, optHi, h0, hlt, dite_true, dite_false, optRankLo_none, optRankHi_some]
        rw [rankOf_getElem lt hirrefl htrans htotal hAold hlt]
        omega
      · simp only [optLo, optHi, h0, hlt, dite_false, optRankLo_none, optRankHi_none]
        omega
    have hgc := hCov optLo optHi
    omega
  exact ⟨hloLe, hhiGe, hhiLen, hWidth⟩

/-- Bracket endpoints induced by `Lold` in `Xnew` (`Xold ⊆ Lold`, `GoodCover lt Xold Xnew`):
for every `q ≤ Lold.length`, the interval `[p1, p2)` has `p1 ≤ p2 ≤ Xnew.length` and `p2 - p1 ≤ 5`,
and if `p1 ≤ j < p2` for `Anew`, then `loB(q) ≤ rankOf lt Bnew Anew[j] ≤ hiB(q)`. -/
theorem bracket_by_oldList {lt : ℕ → ℕ → Bool}
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true)
    {Xold Xnew Lold : List ℕ}
    (hXold : Xold.Pairwise (fun a b ↦ lt a b = true))
    (hLold : Lold.Pairwise (fun a b ↦ lt a b = true))
    (hSub : ∀ a ∈ Xold, a ∈ Lold)
    (hCov : GoodCover lt Xold Xnew) {q : ℕ} (hq : q ≤ Lold.length) :
    let lo := if h0 : 0 < q then rankOf lt Xnew (Lold[q - 1]'(by omega)) else 0
    let hi := if hlt : q < Lold.length then rankOf lt Xnew (Lold[q]'hlt) else Xnew.length
    lo ≤ hi ∧ hi ≤ Xnew.length ∧ hi - lo ≤ 5 := by
  have hw := bracket_width_le_five lt hirrefl htrans htotal hXold hLold hSub hCov q hq
  dsimp only at hw
  rw [intervalCnt_eq] at hw
  split_ifs at hw ⊢ with h0 hlt
  · have hltL : lt (Lold[q - 1]'(by omega)) (Lold[q]'hlt) = true :=
      List.pairwise_iff_getElem.mp hLold _ _ (by omega) hlt (by omega)
    exact ⟨rankOf_mono_of_lt lt htrans hltL, rankOf_le_length lt Xnew _, hw⟩
  · exact ⟨rankOf_le_length lt Xnew _, le_refl _, hw⟩
  · exact ⟨Nat.zero_le _, rankOf_le_length lt Xnew _, hw⟩
  · exact ⟨Nat.zero_le _, le_refl _, hw⟩

/-- If `Anew[j]` lies in the `q`-th interval `[p1A(q), p2A(q))` determined by `Lold`, then its
rank in `Bnew` lies inside `[p1B(q), p2B(q)]`. -/
theorem rankOf_in_cross_bracket {lt : ℕ → ℕ → Bool}
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true)
    {Anew Bnew Lold : List ℕ}
    (hAnew : Anew.Pairwise (fun a b ↦ lt a b = true))
    {q j : ℕ} (hq : q ≤ Lold.length) (hj : j < Anew.length)
    (hge : (if h0 : 0 < q then rankOf lt Anew (Lold[q - 1]'(by omega)) else 0) ≤ j)
    (hlt : j < (if hlt : q < Lold.length then rankOf lt Anew (Lold[q]'hlt) else Anew.length)) :
    (if h0 : 0 < q then rankOf lt Bnew (Lold[q - 1]'(by omega)) else 0) ≤
      rankOf lt Bnew (Anew[j]'hj) ∧
    rankOf lt Bnew (Anew[j]'hj) ≤
      (if hlt : q < Lold.length then rankOf lt Bnew (Lold[q]'hlt) else Bnew.length) := by
  have hiff := getElem_lt_iff_lt_rankOf lt hirrefl htrans htotal hAnew
  constructor
  · split_ifs with h0
    · simp only [h0, dite_true] at hge
      have hnot : ¬ lt (Anew[j]'hj) (Lold[q - 1]'(by omega)) = true := fun h ↦ by
        have := (hiff _ j hj).mp h; omega
      rcases htotal (Lold[q - 1]'(by omega)) (Anew[j]'hj) with h1 | hEq | h2
      · exact rankOf_mono_of_lt lt htrans h1
      · rw [hEq]
      · exact absurd h2 hnot
    · exact Nat.zero_le _
  · split_ifs with hqLt
    · simp only [hqLt, dite_true] at hlt
      have h1 : lt (Anew[j]'hj) (Lold[q]'hqLt) = true := (hiff _ j hj).mpr hlt
      exact rankOf_mono_of_lt lt htrans h1
    · exact rankOf_le_length lt Bnew _

/-- Exact covering of `[0, Xnew.length)` by the disjoint intervals `[p1(q), p2(q))` for
`q ≤ Lold.length`. -/
theorem exists_unique_interval {lt : ℕ → ℕ → Bool}
    {Xnew Lold : List ℕ}
    {j : ℕ} (hj : j < Xnew.length) :
    ∃ (q : ℕ) (hq : q ≤ Lold.length),
      (if h0 : 0 < q then rankOf lt Xnew (Lold[q - 1]'(by omega)) else 0) ≤ j ∧
      j < (if hlt : q < Lold.length then rankOf lt Xnew (Lold[q]'hlt) else Xnew.length) := by
  let hi (q : ℕ) : ℕ :=
    if hlt : q < Lold.length then rankOf lt Xnew (Lold[q]'hlt) else Xnew.length
  have hEx : ∃ q, j < hi q := ⟨Lold.length, by simp [hi, hj]⟩
  classical
  set q := Nat.find hEx
  have hqSpec : j < hi q := Nat.find_spec hEx
  have hqLe : q ≤ Lold.length := Nat.find_min' hEx (by simp [hi, hj])
  refine ⟨q, hqLe, ?_, hqSpec⟩
  split_ifs with h0
  · have hmin := Nat.find_min hEx (by omega : q - 1 < q)
    simp only [hi, show q - 1 < Lold.length by omega, dite_true, not_lt] at hmin
    exact hmin
  · exact Nat.zero_le _

/-- Disjointness of distinct intervals `[p1(q₁), p2(q₁))` and `[p1(q₂), p2(q₂))`. -/
theorem interval_disjoint {lt : ℕ → ℕ → Bool}
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    {Xnew Lold : List ℕ} (hLold : Lold.Pairwise (fun a b ↦ lt a b = true))
    {q₁ q₂ j : ℕ} (hq₁ : q₁ ≤ Lold.length) (hq₂ : q₂ ≤ Lold.length) (hne : q₁ ≠ q₂)
    (h1 : (if h0 : 0 < q₁ then rankOf lt Xnew (Lold[q₁ - 1]'(by omega)) else 0) ≤ j ∧
      j < (if hlt : q₁ < Lold.length then rankOf lt Xnew (Lold[q₁]'hlt) else Xnew.length))
    (h2 : (if h0 : 0 < q₂ then rankOf lt Xnew (Lold[q₂ - 1]'(by omega)) else 0) ≤ j ∧
      j < (if hlt : q₂ < Lold.length then rankOf lt Xnew (Lold[q₂]'hlt) else Xnew.length)) :
    False := by
  have hAux : ∀ (a b : ℕ), a < b → a ≤ Lold.length → ∀ (hb : b ≤ Lold.length),
      (if hlt : a < Lold.length then rankOf lt Xnew (Lold[a]'hlt) else Xnew.length) ≤
      (if h0 : 0 < b then rankOf lt Xnew (Lold[b - 1]'(by omega)) else 0) := by
    intro a b hab _ hb
    have haLt : a < Lold.length := by omega
    have hbPos : 0 < b := by omega
    simp only [haLt, hbPos, dite_true]
    by_cases hEq : a = b - 1
    · subst hEq; exact le_refl _
    · exact rankOf_mono_of_lt lt htrans
        (List.pairwise_iff_getElem.mp hLold a (b - 1) haLt (by omega) (by omega))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hAux q₁ q₂ hlt hq₁ hq₂; omega
  · have := hAux q₂ q₁ hgt hq₂ hq₁; omega

/-- Position of `Anew[j]` in `coleMerge lt Anew Bnew` is `j + rankOf lt Bnew Anew[j]`,
strictly increasing in `j`. -/
theorem coleMerge_getElem_left {lt : ℕ → ℕ → Bool}
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true)
    {Anew Bnew : List ℕ}
    (hA : Anew.Pairwise (fun a b ↦ lt a b = true))
    (hB : Bnew.Pairwise (fun a b ↦ lt a b = true))
    (hDisj : ∀ x ∈ Anew, x ∉ Bnew) {j : ℕ} (hj : j < Anew.length) :
    let pos := j + rankOf lt Bnew (Anew[j]'hj)
    ∃ hpos : pos < (coleMerge lt Anew Bnew).length,
      (coleMerge lt Anew Bnew)[pos]'hpos = Anew[j]'hj := by
  set M := coleMerge lt Anew Bnew
  have hM : M.Pairwise (fun a b ↦ lt a b = true) :=
    pairwise_coleMerge lt htrans htotal hA hB hDisj
  have hMem : Anew[j]'hj ∈ M :=
    (coleMerge_perm lt Anew Bnew).mem_iff.mpr (List.mem_append_left _ (List.getElem_mem hj))
  rcases List.mem_iff_getElem.mp hMem with ⟨p, hpM, hpEq⟩
  have hrp : rankOf lt M (Anew[j]'hj) = p := by
    rw [← hpEq]; exact rankOf_getElem lt hirrefl htrans htotal hM hpM
  have hrSum : rankOf lt M (Anew[j]'hj) = j + rankOf lt Bnew (Anew[j]'hj) := by
    rw [rankOf_coleMerge lt Anew Bnew, rankOf_getElem lt hirrefl htrans htotal hA hj]
  have hpPos : p = j + rankOf lt Bnew (Anew[j]'hj) := hrp.symm.trans hrSum
  subst hpPos
  exact ⟨hpM, hpEq⟩

/-- Position of `Bnew[j]` in `coleMerge lt Anew Bnew` is `rankOf lt Anew Bnew[j] + j`. -/
theorem coleMerge_getElem_right {lt : ℕ → ℕ → Bool}
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true)
    {Anew Bnew : List ℕ}
    (hA : Anew.Pairwise (fun a b ↦ lt a b = true))
    (hB : Bnew.Pairwise (fun a b ↦ lt a b = true))
    (hDisj : ∀ x ∈ Anew, x ∉ Bnew) {j : ℕ} (hj : j < Bnew.length) :
    let pos := rankOf lt Anew (Bnew[j]'hj) + j
    ∃ hpos : pos < (coleMerge lt Anew Bnew).length,
      (coleMerge lt Anew Bnew)[pos]'hpos = Bnew[j]'hj := by
  set M := coleMerge lt Anew Bnew
  have hM : M.Pairwise (fun a b ↦ lt a b = true) :=
    pairwise_coleMerge lt htrans htotal hA hB hDisj
  have hMem : Bnew[j]'hj ∈ M :=
    (coleMerge_perm lt Anew Bnew).mem_iff.mpr (List.mem_append_right _ (List.getElem_mem hj))
  rcases List.mem_iff_getElem.mp hMem with ⟨p, hpM, hpEq⟩
  have hrp : rankOf lt M (Bnew[j]'hj) = p := by
    rw [← hpEq]; exact rankOf_getElem lt hirrefl htrans htotal hM hpM
  have hrSum : rankOf lt M (Bnew[j]'hj) = rankOf lt Anew (Bnew[j]'hj) + j := by
    rw [rankOf_coleMerge lt Anew Bnew, rankOf_getElem lt hirrefl htrans htotal hB hj]
  have hpPos : p = rankOf lt Anew (Bnew[j]'hj) + j := hrp.symm.trans hrSum
  subst hpPos
  exact ⟨hpM, hpEq⟩

/-! ### Step 2 subroutine: `coleRankOldProg` -/

/-- CREW subroutine ranking `L_old[q]` in `A_new` and `B_new` (`q < szOld`) in `O(1)` depth.
Inputs: `k = reg 0`, `szOld = reg 1`, `szAOld = reg 2`, `szANew = reg 3`, `baseOld = reg 4`,
`baseChildA = reg 5`, `baseChildB = reg 6`.
Arrays: `0 = keys`, `1 = L_prev`, `2 = rA_prev`, `3 = rSup_prev`, `4 = A_new`, `5 = B_new`,
`6 = rANew` (out), `7 = rBNew` (out). -/
def coleRankOldProg : PRAMProg :=
  .parFor 8 (.reg 1) <|
    .seq (.setReg 9 (.load 1 (.add (.reg 4) (.reg 8)))) <|
    .seq (.setReg 10 (.load 2 (.add (.reg 4) (.reg 8)))) <|
    .seq (.setReg 11 (.sub (.reg 8) (.reg 10))) <|
    .seq (.setReg 12 (.ite (.reg 10)
      (.load 3 (.sub (.add (.reg 5) (.reg 10)) (.const 1))) (.const 0))) <|
    .seq (.setReg 13 (.ite (.lt (.reg 10) (.reg 2))
      (.load 3 (.add (.reg 5) (.reg 10))) (.reg 3))) <|
    .seq (.call [.reg 0, .const 0, .reg 9, .reg 12, .reg 13] [4, 0] [14] []
      coleBracketScanProg) <|
    .seq (.parWrite 16 (.const 1) (.const 1) 6 (.reg 8) (.reg 14)) <|
    .seq (.setReg 12 (.ite (.reg 11)
      (.load 3 (.sub (.add (.reg 6) (.reg 11)) (.const 1))) (.const 0))) <|
    .seq (.setReg 13 (.ite (.lt (.reg 11) (.reg 2))
      (.load 3 (.add (.reg 6) (.reg 11))) (.reg 3))) <|
    .seq (.call [.reg 0, .const 0, .reg 9, .reg 12, .reg 13] [5, 0] [15] []
      coleBracketScanProg) <|
    .parWrite 16 (.const 1) (.const 1) 7 (.reg 8) (.reg 15)

/-- Exact CREW specification of `coleRankOldProg`: writes `rANew[q] = rankOf Anew Lold[q]` and
`rBNew[q] = rankOf Bnew Lold[q]` in `O(szOld + 1)` work and `O(1)` depth. -/
theorem eval_coleRankOldProg {w : ℕ} {s : PRAMState} {Lold Aold Bold Anew Bnew : List ℕ}
    (hw : 4 ≤ w)
    (hk : s.env 0 < 2 ^ w)
    (hLenOld : s.env 1 = Lold.length)
    (hLenAO : s.env 2 = Aold.length) (hLenBO : s.env 2 = Bold.length)
    (hLenAN : s.env 3 = Anew.length) (hLenBN : s.env 3 = Bnew.length)
    (hBaseOld : s.env 4 + Lold.length < 2 ^ w)
    (hBaseCA : s.env 5 + Aold.length < 2 ^ w)
    (hBaseCB : s.env 6 + Bold.length < 2 ^ w)
    (hSzAN : Anew.length < 2 ^ w)
    (hDisjArr :
      s.arrEnv 6 ≠ s.arrEnv 7 ∧
      s.arrEnv 6 ≠ s.arrEnv 0 ∧ s.arrEnv 6 ≠ s.arrEnv 1 ∧ s.arrEnv 6 ≠ s.arrEnv 2 ∧
      s.arrEnv 6 ≠ s.arrEnv 3 ∧ s.arrEnv 6 ≠ s.arrEnv 4 ∧ s.arrEnv 6 ≠ s.arrEnv 5 ∧
      s.arrEnv 7 ≠ s.arrEnv 0 ∧ s.arrEnv 7 ≠ s.arrEnv 1 ∧ s.arrEnv 7 ≠ s.arrEnv 2 ∧
      s.arrEnv 7 ≠ s.arrEnv 3 ∧ s.arrEnv 7 ≠ s.arrEnv 4 ∧ s.arrEnv 7 ≠ s.arrEnv 5)
    (hkeysFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w)
    (hLoldMem : ∀ q (hq : q < Lold.length), s.mem (s.arrEnv 1) (s.env 4 + q) = Lold[q]'hq)
    (hLoldFit : ∀ q (hq : q < Lold.length), Lold[q]'hq < 2 ^ w)
    (hrAMem : ∀ q (hq : q < Lold.length),
      s.mem (s.arrEnv 2) (s.env 4 + q) =
        rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Aold (Lold[q]'hq))
    (hLoldEq : Lold = coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Aold Bold)
    (hAoldPw : Aold.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hBoldPw : Bold.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hDisjOld : ∀ x ∈ Aold, x ∉ Bold)
    (hAnewPw : Anew.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hBnewPw : Bnew.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hCovA : GoodCover (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Aold Anew)
    (hCovB : GoodCover (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Bold Bnew)
    (hrSupA : ∀ a (ha : a < Aold.length),
      s.mem (s.arrEnv 3) (s.env 5 + a) =
        rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew (Aold[a]'ha))
    (hrSupB : ∀ b (hb : b < Bold.length),
      s.mem (s.arrEnv 3) (s.env 6 + b) =
        rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Bnew (Bold[b]'hb))
    (hAnewMem : ∀ j (hj : j < Anew.length), s.mem (s.arrEnv 4) j = Anew[j]'hj)
    (hAnewFit : ∀ j (hj : j < Anew.length), Anew[j]'hj < 2 ^ w)
    (hBnewMem : ∀ j (hj : j < Bnew.length), s.mem (s.arrEnv 5) j = Bnew[j]'hj)
    (hBnewFit : ∀ j (hj : j < Bnew.length), Bnew[j]'hj < 2 ^ w) :
    ∃ mem' W D R_set T_set,
      Eval .crew w coleRankOldProg s { s with mem := mem', nextArr := s.nextArr + 1 }
        W D R_set T_set ∧
      (∀ q (hq : q < Lold.length),
        mem' (s.arrEnv 6) q =
          rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew (Lold[q]'hq)) ∧
      (∀ q (hq : q < Lold.length),
        mem' (s.arrEnv 7) q =
          rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Bnew (Lold[q]'hq)) ∧
      (∀ aid j, aid ≠ s.arrEnv 6 → aid ≠ s.arrEnv 7 → mem' aid j = s.mem aid j) ∧
      (∀ p, T_set p →
        (p.1 = s.arrEnv 6 ∧ p.2 < Lold.length) ∨ (p.1 = s.arrEnv 7 ∧ p.2 < Lold.length)) ∧
      (∀ p, R_set p →
        (p.1 = s.arrEnv 0 ∧ p.2 < s.env 0) ∨
        (p.1 = s.arrEnv 1 ∧ s.env 4 ≤ p.2 ∧ p.2 < s.env 4 + Lold.length) ∨
        (p.1 = s.arrEnv 2 ∧ s.env 4 ≤ p.2 ∧ p.2 < s.env 4 + Lold.length) ∨
        (p.1 = s.arrEnv 3 ∧ s.env 5 ≤ p.2 ∧ p.2 < s.env 5 + Aold.length) ∨
        (p.1 = s.arrEnv 3 ∧ s.env 6 ≤ p.2 ∧ p.2 < s.env 6 + Bold.length) ∨
        (p.1 = s.arrEnv 4 ∧ p.2 < Anew.length) ∨
        (p.1 = s.arrEnv 5 ∧ p.2 < Bnew.length)) ∧
      W ≤ 620 * (Lold.length + 1) ∧ D ≤ 620 := by
  set k := s.env 0
  set keys := s.arrEnv 0
  set lt := coleLt k (s.mem keys)
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hLoldPw : Lold.Pairwise (fun a b ↦ lt a b = true) :=
    hLoldEq ▸ pairwise_coleMerge lt (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _) hAoldPw hBoldPw
      hDisjOld
  let Post (q : ℕ) (st : PRAMState) : Prop :=
    ∃ hq : q < Lold.length,
      st.mem (s.arrEnv 6) q = rankOf lt Anew (Lold[q]'hq) ∧
      st.mem (s.arrEnv 7) q = rankOf lt Bnew (Lold[q]'hq)
  let Rq (q : ℕ) (p : ArrId × ℕ) : Prop :=
    (p.1 = keys ∧ p.2 < k) ∨
    (p.1 = s.arrEnv 1 ∧ s.env 4 ≤ p.2 ∧ p.2 < s.env 4 + Lold.length) ∨
    (p.1 = s.arrEnv 2 ∧ s.env 4 ≤ p.2 ∧ p.2 < s.env 4 + Lold.length) ∨
    (p.1 = s.arrEnv 3 ∧ s.env 5 ≤ p.2 ∧ p.2 < s.env 5 + Aold.length) ∨
    (p.1 = s.arrEnv 3 ∧ s.env 6 ≤ p.2 ∧ p.2 < s.env 6 + Bold.length) ∨
    (p.1 = s.arrEnv 4 ∧ p.2 < Anew.length) ∨
    (p.1 = s.arrEnv 5 ∧ p.2 < Bnew.length)
  let Tq (q : ℕ) (p : ArrId × ℕ) : Prop :=
    (p.1 = s.arrEnv 6 ∧ p.2 = q) ∨ (p.1 = s.arrEnv 7 ∧ p.2 = q)
  have hPar := Eval.parFor_of_spec (mode := .crew) (w := w) (var := 8)
    (countExpr := .reg 1)
    (body :=
      .seq (.setReg 9 (.load 1 (.add (.reg 4) (.reg 8)))) <|
      .seq (.setReg 10 (.load 2 (.add (.reg 4) (.reg 8)))) <|
      .seq (.setReg 11 (.sub (.reg 8) (.reg 10))) <|
      .seq (.setReg 12 (.ite (.reg 10)
        (.load 3 (.sub (.add (.reg 5) (.reg 10)) (.const 1))) (.const 0))) <|
      .seq (.setReg 13 (.ite (.lt (.reg 10) (.reg 2))
        (.load 3 (.add (.reg 5) (.reg 10))) (.reg 3))) <|
      .seq (.call [.reg 0, .const 0, .reg 9, .reg 12, .reg 13] [4, 0] [14] []
        coleBracketScanProg) <|
      .seq (.parWrite 16 (.const 1) (.const 1) 6 (.reg 8) (.reg 14)) <|
      .seq (.setReg 12 (.ite (.reg 11)
        (.load 3 (.sub (.add (.reg 6) (.reg 11)) (.const 1))) (.const 0))) <|
      .seq (.setReg 13 (.ite (.lt (.reg 11) (.reg 2))
        (.load 3 (.add (.reg 6) (.reg 11))) (.reg 3))) <|
      .seq (.call [.reg 0, .const 0, .reg 9, .reg 12, .reg 13] [5, 0] [15] []
        coleBracketScanProg) <|
      .parWrite 16 (.const 1) (.const 1) 7 (.reg 8) (.reg 15))
    (s := s) (WExpr.fits_reg (by omega))
    Post (fun _ ↦ 615) (fun _ ↦ 615) Rq Tq
    (by
      intro q hq'
      have hq : q < Lold.length := by simpa [hLenOld] using hq'
      refine ⟨by omega, ?_⟩
      set x := Lold[q]'hq
      have hxFit : x < 2 ^ w := hLoldFit q hq
      set rAO := rankOf lt Aold x
      set rBO := rankOf lt Bold x
      have hrAOle : rAO ≤ Aold.length := rankOf_le_length lt Aold x
      have hrBOle : rBO ≤ Bold.length := rankOf_le_length lt Bold x
      have hrSum : rAO + rBO = q := by
        have h1 : rankOf lt Lold x = q := rankOf_getElem lt (coleLt_irrefl k _)
          (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _) hLoldPw hq
        have h2 : rankOf lt Lold x = rAO + rBO := by
          dsimp only [rAO, rBO]; rw [hLoldEq, rankOf_coleMerge]
        omega
      have hrBOeq : q - rAO = rBO := by omega
      have hBrA := bracket_from_sup (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans)
        (coleLt_total k _) hAoldPw hCovA x
      have hBrB := bracket_from_sup (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans)
        (coleLt_total k _) hBoldPw hCovB x
      set loA := if h0 : 0 < rAO then rankOf lt Anew (Aold[rAO - 1]'(by omega)) else 0
      set hiA := if hlt : rAO < Aold.length then rankOf lt Anew (Aold[rAO]'hlt) else Anew.length
      set loB := if h0 : 0 < rBO then rankOf lt Bnew (Bold[rBO - 1]'(by omega)) else 0
      set hiB := if hlt : rBO < Bold.length then rankOf lt Bnew (Bold[rBO]'hlt) else Bnew.length
      have hloA_le : loA ≤ rankOf lt Anew x := hBrA.1
      have hhiA_ge : rankOf lt Anew x ≤ hiA := hBrA.2.1
      have hhiA_len : hiA ≤ Anew.length := hBrA.2.2.1
      have hwidA : hiA - loA ≤ 5 := hBrA.2.2.2
      have hloB_le : loB ≤ rankOf lt Bnew x := hBrB.1
      have hhiB_ge : rankOf lt Bnew x ≤ hiB := hBrB.2.1
      have hhiB_len : hiB ≤ Bnew.length := hBrB.2.2.1
      have hwidB : hiB - loB ≤ 5 := hBrB.2.2.2
      let u0 : PRAMState :=
        { s with
          env := Function.update s.env 8 q
          scope := q :: s.nextArr :: s.scope
          nextArr := 0 }
      let u1 := u0.setReg 9 x
      have hU1 : Eval .crew w (.setReg 9 (.load 1 (.add (.reg 4) (.reg 8)))) u0 u1 4 4
          (fun p ↦ p = (s.arrEnv 1, s.env 4 + q)) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_load
            (WExpr.fits_add (WExpr.fits_reg (by simp [u0]; omega))
              (WExpr.fits_reg (by simp [u0]; omega))
              (by simp [u0]; omega))
            (by
              simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, u0,
                  Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 8),
                  hLoldMem q hq]
              exact hxFit))
          (by simp [u0, hLoldMem q hq, x])
          (by funext p; simp [u0])
      let u2 := u1.setReg 10 rAO
      have hU2 : Eval .crew w (.setReg 10 (.load 2 (.add (.reg 4) (.reg 8)))) u1 u2 4 4
          (fun p ↦ p = (s.arrEnv 2, s.env 4 + q)) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_load
            (WExpr.fits_add (WExpr.fits_reg (by simp [u1, u0]; omega))
              (WExpr.fits_reg (by simp [u1, u0]; omega))
              (by simp [u1, u0]; omega))
            (by
              simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, u1, u0,
                  PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
                  Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 9),
                  Function.update_of_ne (by decide : (4 : ℕ) ≠ 8),
                  Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), hrAMem q hq]
              change rAO < 2 ^ w; omega))
          (by simp [u1, u0, hrAMem q hq]; rfl)
          (by funext p; simp [u1, u0])
      let u3 := u2.setReg 11 rBO
      have hU3 : Eval .crew w (.setReg 11 (.sub (.reg 8) (.reg 10))) u2 u3 3 3
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_sub (WExpr.fits_reg (by simp [u2, u1, u0]; omega))
            (WExpr.fits_reg (by simp [u2]; omega)))
          (by simp [u2, u1, u0, hrBOeq])
          (by funext p; simp)
      have hu3_5 : u3.env 5 = s.env 5 := by simp [u3, u2, u1, u0]
      have hu3_10 : u3.env 10 = rAO := by simp [u3, u2]
      have hu3_a3 : u3.arrEnv 3 = s.arrEnv 3 := rfl
      have hu3_mem : u3.mem = s.mem := rfl
      let u4 := u3.setReg 12 loA
      have hU4 : Eval .crew w (.setReg 12 (.ite (.reg 10)
            (.load 3 (.sub (.add (.reg 5) (.reg 10)) (.const 1))) (.const 0))) u3 u4 9 9
          (fun p ↦ if rAO ≠ 0 then p = (s.arrEnv 3, s.env 5 + rAO - 1) else False)
          (fun _ ↦ False) :=
        Eval.setReg_eq (v := loA)
          (WExpr.fits_ite (WExpr.fits_reg (by rw [hu3_10]; omega))
            (fun hne ↦ by
              have hpos : 0 < rAO := by simp only [WExpr.eval_reg, hu3_10] at hne; omega
              refine WExpr.fits_load (WExpr.fits_sub
                (WExpr.fits_add (WExpr.fits_reg (by rw [hu3_5]; omega))
                  (WExpr.fits_reg (by rw [hu3_10]; omega))
                  (by simp only [WExpr.eval_reg, hu3_5, hu3_10]; omega))
                (WExpr.fits_const (by omega))) ?_
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub,
                  WordBinOp.eval_add, hu3_5, hu3_10, hu3_a3, hu3_mem]
              rw [show s.env 5 + rAO - 1 = s.env 5 + (rAO - 1) by omega,
                hrSupA (rAO - 1) (by omega)]
              have := rankOf_le_length lt Anew (Aold[rAO - 1]'(by omega)); omega)
            (fun _ ↦ WExpr.fits_const (by omega)))
          (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WExpr.eval_ite, WordBinOp.eval_sub, WordBinOp.eval_add, hu3_5, hu3_10, hu3_a3,
                hu3_mem]
            by_cases h0 : 0 < rAO
            · have hne : rAO ≠ 0 := by omega
              simp only [hne, ne_eq, not_false_eq_true, ite_true, loA, h0, dite_true]
              rw [show s.env 5 + rAO - 1 = s.env 5 + (rAO - 1) by omega,
                hrSupA (rAO - 1) (by omega)]
            · have hz : rAO = 0 := by omega
              simp [hz, loA])
          (by
            funext p
            simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
                WExpr.reads_ite, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                WordBinOp.eval_sub, WordBinOp.eval_add, hu3_5, hu3_10, hu3_a3, false_or, or_false])
      have hu4_2 : u4.env 2 = Aold.length := by simp [u4, u3, u2, u1, u0, hLenAO]
      have hu4_3 : u4.env 3 = Anew.length := by simp [u4, u3, u2, u1, u0, hLenAN]
      have hu4_5 : u4.env 5 = s.env 5 := by simp [u4, hu3_5]
      have hu4_10 : u4.env 10 = rAO := by simp [u4, hu3_10]
      let u5 := u4.setReg 13 hiA
      have hU5 : Eval .crew w (.setReg 13 (.ite (.lt (.reg 10) (.reg 2))
            (.load 3 (.add (.reg 5) (.reg 10))) (.reg 3))) u4 u5 9 9
          (fun p ↦ if rAO < Aold.length then p = (s.arrEnv 3, s.env 5 + rAO) else False)
          (fun _ ↦ False) :=
        Eval.setReg_eq (v := hiA)
          (WExpr.fits_ite
            (WExpr.fits_lt (w := w) (by omega)
              (WExpr.fits_reg (by rw [hu4_10]; omega))
              (WExpr.fits_reg (by rw [hu4_2]; omega)))
            (fun hne ↦ by
              have hlt : rAO < Aold.length := by
                simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, hu4_10,
                    hu4_2] at hne
                by_contra hn; simp [hn] at hne
              refine WExpr.fits_load
                (WExpr.fits_add (WExpr.fits_reg (by rw [hu4_5]; omega))
                  (WExpr.fits_reg (by rw [hu4_10]; omega))
                  (by simp only [WExpr.eval_reg, hu4_5, hu4_10]; omega)) ?_
              simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, hu4_5, hu4_10]
              change s.mem (s.arrEnv 3) (s.env 5 + rAO) < 2 ^ w
              rw [hrSupA rAO hlt]
              have := rankOf_le_length lt Anew (Aold[rAO]'hlt); omega)
            (fun _ ↦ WExpr.fits_reg (by rw [hu4_3]; omega)))
          (by
            simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
                WordBinOp.eval_lt, WordBinOp.eval_add, hu4_2, hu4_3, hu4_5, hu4_10]
            by_cases hlt : rAO < Aold.length
            · simp only [hlt, ite_true, ne_eq, one_ne_zero, not_false_eq_true, hiA, dite_true]
              exact hrSupA rAO hlt
            · simp [hlt, hiA])
          (by
            funext p
            simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.reads_ite,
                WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, WordBinOp.eval_add, hu4_2,
                hu4_5, hu4_10, false_or, or_false]
            by_cases hlt : rAO < Aold.length <;> simp [hlt, u4, u3, u2, u1, u0])
      -- Call coleBracketScanProg for Anew
      let argsA : List WExpr := [.reg 0, .const 0, .reg 9, .reg 12, .reg 13]
      let cA0 : PRAMState :=
        { mem := u5.mem
          env := fun i ↦ (argsA.map (WExpr.eval w u5.mem u5.arrEnv u5.env)).getD i 0
          arrEnv := fun i ↦ u5.arrEnv ([4, 0].getD i 0)
          scope := u5.nextArr :: u5.scope
          nextArr := 0 }
      have hu5_0 : u5.env 0 = k := by simp [u5, u4, u3, u2, u1, u0, k]
      have hu5_9 : u5.env 9 = x := by simp [u5, u4, u3, u2, u1]
      have hu5_12 : u5.env 12 = loA := by simp [u5, u4]
      have hu5_13 : u5.env 13 = hiA := by simp [u5]
      have hcA0_e0 : cA0.env 0 = k := by simp [cA0, argsA, hu5_0]
      have hcA0_e1 : cA0.env 1 = 0 := by simp [cA0, argsA]
      have hcA0_e2 : cA0.env 2 = x := by simp [cA0, argsA, hu5_9]
      have hcA0_e3 : cA0.env 3 = loA := by simp [cA0, argsA, hu5_12]
      have hcA0_e4 : cA0.env 4 = hiA := by simp [cA0, argsA, hu5_13]
      have hcA0_a0 : cA0.arrEnv 0 = s.arrEnv 4 := rfl
      have hcA0_a1 : cA0.arrEnv 1 = keys := rfl
      have hcA0_mem : cA0.mem = s.mem := rfl
      rcases eval_coleBracketScanProg (w := w) (s := cA0) (B := Anew) (by omega)
          (hcA0_e0 ▸ hk) (by rw [hcA0_e1]; omega) (hcA0_e2 ▸ hxFit)
          (by simpa [hcA0_e0, hcA0_e2, hcA0_e3, hcA0_a1, hcA0_mem] using hloA_le)
          (by simpa [hcA0_e0, hcA0_e2, hcA0_e4, hcA0_a1, hcA0_mem] using hhiA_ge)
          (hcA0_e4 ▸ hhiA_len)
          (by simpa [hcA0_e0, hcA0_a1, hcA0_mem] using hAnewPw)
          (fun j hj ↦ by simpa [hcA0_e1, hcA0_a0, hcA0_mem] using hAnewMem j hj)
          hAnewFit (by simpa [hcA0_e0, hcA0_a1, hcA0_mem] using hkeysFit) with
        ⟨cA1, WA, DA, RA, TA, hEvalA, hAmem, _, _, _, hAres, hTA, hRA, hWA, hDA⟩
      let u6 : PRAMState :=
        { mem := cA1.mem
          env := writeRegs u5.env [14] ((List.range 1).map cA1.env)
          arrEnv := writeRegs u5.arrEnv [] ((List.range 0).map cA1.arrEnv)
          scope := u5.scope
          nextArr := u5.nextArr + 1 }
      have hU6 : Eval .crew w (.call argsA [4, 0] [14] [] coleBracketScanProg)
          u5 u6 (1 + 5 + WA) (1 + 1 + DA)
          (fun p ↦ (∃ e ∈ argsA, e.Reads w u5.mem u5.arrEnv u5.env p) ∨ RA p) TA := by
        have h := Eval.call (mode := .crew) (w := w) (argExprs := argsA) (arrArgs := [4, 0])
          (retRegs := [14]) (retArrs := []) (body := coleBracketScanProg)
          (by
            intro e he
            simp only [argsA, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl
            · exact WExpr.fits_reg (hu5_0 ▸ hk)
            · exact WExpr.fits_const (by omega)
            · exact WExpr.fits_reg (hu5_9 ▸ hxFit)
            · exact WExpr.fits_reg (by rw [hu5_12]; omega)
            · exact WExpr.fits_reg (by rw [hu5_13]; omega))
          hEvalA
        simpa [u6, argsA] using h
      have hu6_mem : u6.mem = s.mem := hAmem
      have hu6_14 : u6.env 14 = rankOf lt Anew x := by
        simpa [u6, hcA0_e0, hcA0_e2, hcA0_a1, hcA0_mem] using hAres
      have hu6_8 : u6.env 8 = q := by simp [u6, u5, u4, u3, u2, u1, u0]
      have hu6_a6 : u6.arrEnv 6 = s.arrEnv 6 := rfl
      -- Write rANew[q] := rankOf lt Anew x
      rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 16) (arrReg := 6)
          (countExpr := .const 1) (condExpr := .const 1)
          (idxExpr := .reg 8) (valExpr := .reg 14) (s := u6)
          (WExpr.fits_const (by omega))
          (fun t ht ↦ by
            simp only [WExpr.eval_const] at ht
            exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
              ⟨WExpr.fits_reg (by simp [hu6_8]; omega),
               WExpr.fits_reg (by
                 simp only [Function.update_of_ne (by decide : (14 : ℕ) ≠ 16), hu6_14]
                 have := rankOf_le_length lt Anew x; omega)⟩⟩)
          (fun t₁ ht₁ t₂ ht₂ _ _ _ ↦ by simp only [WExpr.eval_const] at ht₁ ht₂; omega) with
        ⟨mem7, hU7, hw7, ho7⟩
      let u7 : PRAMState := { u6 with mem := mem7 }
      have hu7_rA : u7.mem (s.arrEnv 6) q = rankOf lt Anew x := by
        have hw := hw7 0 (by simp) (by simp)
        simpa [u7, hu6_a6, hu6_8, hu6_14] using hw
      have hu7_pres : ∀ aid j, aid ≠ s.arrEnv 6 → u7.mem aid j = s.mem aid j := fun aid j hne ↦ by
        change mem7 aid j = _
        rw [ho7 aid j (Or.inl (by rw [hu6_a6]; exact hne)), hu6_mem]
      -- Compute loB, hiB and call coleBracketScanProg for Bnew
      have hu7_0 : u7.env 0 = k := by simp [u7, u6, hu5_0]
      have hu7_2 : u7.env 2 = Bold.length := by
        have h2 : u7.env 2 = s.env 2 := by
          simp [u7, u6, u5, u4, u3, u2, u1, u0]
        rw [h2, hLenBO]
      have hu7_3 : u7.env 3 = Bnew.length := by
        have h3 : u7.env 3 = s.env 3 := by
          simp [u7, u6, u5, u4, u3, u2, u1, u0]
        rw [h3, hLenBN]
      have hu7_6 : u7.env 6 = s.env 6 := by
        simp [u7, u6, u5, u4, u3, u2, u1, u0]
      have hu7_8 : u7.env 8 = q := hu6_8
      have hu7_9 : u7.env 9 = x := by simp [u7, u6, hu5_9]
      have hu7_11 : u7.env 11 = rBO := by
        simp [u7, u6, u5, u4, u3]
      let u8 := u7.setReg 12 loB
      have hU8 : Eval .crew w (.setReg 12 (.ite (.reg 11)
            (.load 3 (.sub (.add (.reg 6) (.reg 11)) (.const 1))) (.const 0))) u7 u8 9 9
          (fun p ↦ if rBO ≠ 0 then p = (s.arrEnv 3, s.env 6 + rBO - 1) else False)
          (fun _ ↦ False) :=
        Eval.setReg_eq (v := loB)
          (WExpr.fits_ite (WExpr.fits_reg (by rw [hu7_11]; omega))
            (fun hne ↦ by
              have hpos : 0 < rBO := by simp only [WExpr.eval_reg, hu7_11] at hne; omega
              refine WExpr.fits_load (WExpr.fits_sub
                (WExpr.fits_add (WExpr.fits_reg (by rw [hu7_6]; omega))
                  (WExpr.fits_reg (by rw [hu7_11]; omega))
                  (by simp only [WExpr.eval_reg, hu7_6, hu7_11]; omega))
                (WExpr.fits_const (by omega))) ?_
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub,
                  WordBinOp.eval_add, hu7_6, hu7_11]
              change u7.mem (s.arrEnv 3) (s.env 6 + rBO - 1) < 2 ^ w
              rw [hu7_pres _ _ hDisjArr.2.2.2.2.1.symm,
                show s.env 6 + rBO - 1 = s.env 6 + (rBO - 1) by omega,
                hrSupB (rBO - 1) (by omega)]
              have := rankOf_le_length lt Bnew (Bold[rBO - 1]'(by omega)); omega)
            (fun _ ↦ WExpr.fits_const (by omega)))
          (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WExpr.eval_ite, WordBinOp.eval_sub, WordBinOp.eval_add, hu7_6, hu7_11]
            by_cases h0 : 0 < rBO
            · have hne : rBO ≠ 0 := by omega
              simp only [hne, ne_eq, not_false_eq_true, ite_true, loB, h0, dite_true]
              change u7.mem (s.arrEnv 3) (s.env 6 + rBO - 1) = _
              rw [hu7_pres _ _ hDisjArr.2.2.2.2.1.symm,
                show s.env 6 + rBO - 1 = s.env 6 + (rBO - 1) by omega,
                hrSupB (rBO - 1) (by omega)]
            · have hz : rBO = 0 := by omega
              simp [hz, loB])
          (by
            funext p
            simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
                WExpr.reads_ite, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                WordBinOp.eval_sub, WordBinOp.eval_add, hu7_6, hu7_11, false_or, or_false]
            change (if rBO ≠ 0 then p = (s.arrEnv 3, s.env 6 + rBO - 1) else False) = _
            rfl)
      have hu8_2 : u8.env 2 = Bold.length := by simp [u8, hu7_2]
      have hu8_3 : u8.env 3 = Bnew.length := by simp [u8, hu7_3]
      have hu8_6 : u8.env 6 = s.env 6 := by simp [u8, hu7_6]
      have hu8_11 : u8.env 11 = rBO := by simp [u8, hu7_11]
      let u9 := u8.setReg 13 hiB
      have hU9 : Eval .crew w (.setReg 13 (.ite (.lt (.reg 11) (.reg 2))
            (.load 3 (.add (.reg 6) (.reg 11))) (.reg 3))) u8 u9 9 9
          (fun p ↦ if rBO < Bold.length then p = (s.arrEnv 3, s.env 6 + rBO) else False)
          (fun _ ↦ False) :=
        Eval.setReg_eq (v := hiB)
          (WExpr.fits_ite
            (WExpr.fits_lt (w := w) (by omega)
              (WExpr.fits_reg (by rw [hu8_11]; omega))
              (WExpr.fits_reg (by rw [hu8_2]; omega)))
            (fun hne ↦ by
              have hlt : rBO < Bold.length := by
                simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, hu8_11,
                    hu8_2] at hne
                by_contra hn; simp [hn] at hne
              refine WExpr.fits_load
                (WExpr.fits_add (WExpr.fits_reg (by rw [hu8_6]; omega))
                  (WExpr.fits_reg (by rw [hu8_11]; omega))
                  (by simp only [WExpr.eval_reg, hu8_6, hu8_11]; omega)) ?_
              simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, hu8_6, hu8_11]
              change u7.mem (s.arrEnv 3) (s.env 6 + rBO) < 2 ^ w
              rw [hu7_pres _ _ hDisjArr.2.2.2.2.1.symm, hrSupB rBO hlt]
              have := rankOf_le_length lt Bnew (Bold[rBO]'hlt); omega)
            (fun _ ↦ WExpr.fits_reg (by rw [hu8_3]; omega)))
          (by
            simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
                WordBinOp.eval_lt, WordBinOp.eval_add, hu8_2, hu8_3, hu8_6, hu8_11]
            by_cases hlt : rBO < Bold.length
            · simp only [hlt, ite_true, ne_eq, one_ne_zero, not_false_eq_true, hiB, dite_true]
              change u7.mem (s.arrEnv 3) (s.env 6 + rBO) = _
              rw [hu7_pres _ _ hDisjArr.2.2.2.2.1.symm, hrSupB rBO hlt]
            · simp [hlt, hiB])
          (by
            funext p
            simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.reads_ite,
                WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, WordBinOp.eval_add, hu8_2,
                hu8_6, hu8_11, false_or, or_false]
            by_cases hlt : rBO < Bold.length <;> simp [hlt, u8, u7, u6, u5, u4, u3, u2, u1, u0])
      let cB0 : PRAMState :=
        { mem := u9.mem
          env := fun i ↦ (argsA.map (WExpr.eval w u9.mem u9.arrEnv u9.env)).getD i 0
          arrEnv := fun i ↦ u9.arrEnv ([5, 0].getD i 0)
          scope := u9.nextArr :: u9.scope
          nextArr := 0 }
      have hu9_0 : u9.env 0 = k := by simp [u9, u8, hu7_0]
      have hu9_9 : u9.env 9 = x := by simp [u9, u8, hu7_9]
      have hu9_12 : u9.env 12 = loB := by simp [u9, u8]
      have hu9_13 : u9.env 13 = hiB := by simp [u9]
      have hcB0_e0 : cB0.env 0 = k := by simp [cB0, argsA, hu9_0]
      have hcB0_e1 : cB0.env 1 = 0 := by simp [cB0, argsA]
      have hcB0_e2 : cB0.env 2 = x := by simp [cB0, argsA, hu9_9]
      have hcB0_e3 : cB0.env 3 = loB := by simp [cB0, argsA, hu9_12]
      have hcB0_e4 : cB0.env 4 = hiB := by simp [cB0, argsA, hu9_13]
      have hcB0_a0 : cB0.arrEnv 0 = s.arrEnv 5 := rfl
      have hcB0_a1 : cB0.arrEnv 1 = keys := rfl
      have hcB0_keys : cB0.mem keys = s.mem keys :=
        funext fun i ↦ hu7_pres keys i hDisjArr.2.1.symm
      have hcB0_B : ∀ j (hj : j < Bnew.length), cB0.mem (s.arrEnv 5) j = Bnew[j]'hj := fun j hj ↦
        (hu7_pres _ j hDisjArr.2.2.2.2.2.2.1.symm).trans (hBnewMem j hj)
      rcases eval_coleBracketScanProg (w := w) (s := cB0) (B := Bnew) (by omega)
          (hcB0_e0 ▸ hk) (by rw [hcB0_e1]; omega) (hcB0_e2 ▸ hxFit)
          (by simpa [hcB0_e0, hcB0_e2, hcB0_e3, hcB0_a1, hcB0_keys] using hloB_le)
          (by simpa [hcB0_e0, hcB0_e2, hcB0_e4, hcB0_a1, hcB0_keys] using hhiB_ge)
          (hcB0_e4 ▸ hhiB_len)
          (by simpa [hcB0_e0, hcB0_a1, hcB0_keys] using hBnewPw)
          (fun j hj ↦ by simpa [hcB0_e1, hcB0_a0] using hcB0_B j hj)
          hBnewFit (by simpa [hcB0_e0, hcB0_a1, hcB0_keys] using hkeysFit) with
        ⟨cB1, WB, DB, RB, TB, hEvalB, hBmem, _, _, _, hBres, hTB, hRB, hWB, hDB⟩
      let u10 : PRAMState :=
        { mem := cB1.mem
          env := writeRegs u9.env [15] ((List.range 1).map cB1.env)
          arrEnv := writeRegs u9.arrEnv [] ((List.range 0).map cB1.arrEnv)
          scope := u9.scope
          nextArr := u9.nextArr + 1 }
      have hU10 : Eval .crew w (.call argsA [5, 0] [15] [] coleBracketScanProg)
          u9 u10 (1 + 5 + WB) (1 + 1 + DB)
          (fun p ↦ (∃ e ∈ argsA, e.Reads w u9.mem u9.arrEnv u9.env p) ∨ RB p) TB := by
        have h := Eval.call (mode := .crew) (w := w) (argExprs := argsA) (arrArgs := [5, 0])
          (retRegs := [15]) (retArrs := []) (body := coleBracketScanProg)
          (by
            intro e he
            simp only [argsA, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl
            · exact WExpr.fits_reg (hu9_0 ▸ hk)
            · exact WExpr.fits_const (by omega)
            · exact WExpr.fits_reg (hu9_9 ▸ hxFit)
            · exact WExpr.fits_reg (by rw [hu9_12]; omega)
            · exact WExpr.fits_reg (by rw [hu9_13]; omega))
          hEvalB
        simpa [u10, argsA] using h
      have hu10_mem : u10.mem = u7.mem := hBmem
      have hu10_15 : u10.env 15 = rankOf lt Bnew x := by
        simpa [u10, hcB0_e0, hcB0_e2, hcB0_a1, hcB0_keys] using hBres
      have hu10_8 : u10.env 8 = q := by simp [u10, u9, u8, hu7_8]
      have hu10_a7 : u10.arrEnv 7 = s.arrEnv 7 := rfl
      rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 16) (arrReg := 7)
          (countExpr := .const 1) (condExpr := .const 1)
          (idxExpr := .reg 8) (valExpr := .reg 15) (s := u10)
          (WExpr.fits_const (by omega))
          (fun t ht ↦ by
            simp only [WExpr.eval_const] at ht
            exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
              ⟨WExpr.fits_reg (by simp [hu10_8]; omega),
               WExpr.fits_reg (by
                 simp only [Function.update_of_ne (by decide : (15 : ℕ) ≠ 16), hu10_15]
                 have := rankOf_le_length lt Bnew x; omega)⟩⟩)
          (fun t₁ ht₁ t₂ ht₂ _ _ _ ↦ by simp only [WExpr.eval_const] at ht₁ ht₂; omega) with
        ⟨mem11, hU11, hw11, ho11⟩
      let u11 : PRAMState := { u10 with mem := mem11 }
      have hu11_rA : u11.mem (s.arrEnv 6) q = rankOf lt Anew x := by
        change mem11 (s.arrEnv 6) q = _
        rw [ho11 _ _ (Or.inl (by rw [hu10_a7]; exact hDisjArr.1)), hu10_mem]
        exact hu7_rA
      have hu11_rB : u11.mem (s.arrEnv 7) q = rankOf lt Bnew x := by
        have hw := hw11 0 (by simp) (by simp)
        simpa [u11, hu10_a7, hu10_8, hu10_15] using hw
      have hBody := Eval.seq hU1 (Eval.seq hU2 (Eval.seq hU3 (Eval.seq hU4 (Eval.seq hU5
        (Eval.seq hU6 (Eval.seq hU7 (Eval.seq hU8 (Eval.seq hU9 (Eval.seq hU10 hU11)))))))))
      refine ⟨u11, _, _, _, _, hBody, ⟨hq, hu11_rA, hu11_rB⟩, ?_, ?_, ?_, ?_⟩
      · simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.eval_const, hcA0_e3, hcA0_e4, hcB0_e3,
          hcB0_e4] at hWA hWB ⊢
        omega
      · simp only [WExpr.cost_const, WExpr.cost_reg, hcA0_e3, hcA0_e4, hcB0_e3,
          hcB0_e4] at hDA hDB ⊢
        omega
      · intro p hp
        rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
        · right; left; cases h1; exact ⟨rfl, by omega, by omega⟩
        · right; right; left; cases h2; exact ⟨rfl, by omega, by omega⟩
        · exact False.elim h3
        · split_ifs at h4 with hne
          right; right; right; left; cases h4; exact ⟨rfl, by omega, by omega⟩
        · split_ifs at h5 with hlt
          right; right; right; left; cases h5; exact ⟨rfl, by omega, by omega⟩
        · rcases h6 with ⟨e, he, hr⟩ | hra
          · simp only [argsA, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl <;> simp at hr
          · rcases hRA p hra with ⟨ha, _, hlt⟩ | ⟨ha, hlt⟩
            · right; right; right; right; right; left
              rw [hcA0_a0] at ha; rw [hcA0_e1, hcA0_e4] at hlt; exact ⟨ha, by omega⟩
            · left; rw [hcA0_a1] at ha; rw [hcA0_e0] at hlt; exact ⟨ha, hlt⟩
        · rcases h7 with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩
          · simp at hr
          · simp at hc
          · simp at hi
          · simp at hv
        · split_ifs at h8 with hne
          right; right; right; right; left; cases h8; exact ⟨rfl, by omega, by omega⟩
        · split_ifs at h9 with hlt
          right; right; right; right; left; cases h9; exact ⟨rfl, by omega, by omega⟩
        · rcases h10 with ⟨e, he, hr⟩ | hrb
          · simp only [argsA, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl <;> simp at hr
          · rcases hRB p hrb with ⟨ha, _, hlt⟩ | ⟨ha, hlt⟩
            · right; right; right; right; right; right
              rw [hcB0_a0] at ha; rw [hcB0_e1, hcB0_e4] at hlt; exact ⟨ha, by omega⟩
            · left; rw [hcB0_a1] at ha; rw [hcB0_e0] at hlt; exact ⟨ha, hlt⟩
        · rcases h11 with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩
          · simp at hr
          · simp at hc
          · simp at hi
          · simp at hv
      · intro p hp
        rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
        · exact False.elim h1
        · exact False.elim h2
        · exact False.elim h3
        · exact False.elim h4
        · exact False.elim h5
        · exact False.elim (hTA p h6)
        · left; rcases h7 with ⟨ha, t, _, _, hEq⟩
          simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (8 : ℕ) ≠ 16), hu6_8] at hEq
          exact ⟨ha.trans hu6_a6, hEq.symm⟩
        · exact False.elim h8
        · exact False.elim h9
        · exact False.elim (hTB p h10)
        · right; rcases h11 with ⟨ha, t, _, _, hEq⟩
          simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (8 : ℕ) ≠ 16),
              hu10_8] at hEq
          exact ⟨ha.trans hu10_a7, hEq.symm⟩)
    (by
      intro q₁ _ q₂ _ hne p ⟨h1, h2⟩
      rcases h1 with ⟨ha1, hq1⟩ | ⟨ha1, hq1⟩ <;> rcases h2 with ⟨ha2, hq2⟩ | ⟨ha2, hq2⟩
      · exact hne (hq1.symm.trans hq2)
      · exact hDisjArr.1 (ha1.symm.trans ha2)
      · exact hDisjArr.1 (ha2.symm.trans ha1)
      · exact hne (hq1.symm.trans hq2))
    (by
      intro q₁ _ q₂ _ _ p ⟨hr, ht⟩
      rcases ht with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        rcases hr with ⟨hr', _⟩ | ⟨hr', _⟩ | ⟨hr', _⟩ | ⟨hr', _⟩ | ⟨hr', _⟩ | ⟨hr', _⟩ | ⟨hr', _⟩
      · exact hDisjArr.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.2.2.2.2.2.2 (ha.symm.trans hr'))
  rcases hPar with ⟨mem', stF, W, D, R_set, T_set, hEv, hPost, hWr, hUnch, hW, hD, hR, hT⟩
  have hCnt : (WExpr.reg 1).eval w s.mem s.arrEnv s.env = Lold.length := hLenOld
  simp only [hCnt] at hPost hWr hUnch hW hD hR hT
  refine ⟨mem', W, D, R_set, T_set, hEv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [hWr q hq (s.arrEnv 6) q (Or.inl ⟨rfl, rfl⟩)]
    rcases hPost q hq with ⟨_, h1, _⟩; exact h1
  · intro q hq
    rw [hWr q hq (s.arrEnv 7) q (Or.inr ⟨rfl, rfl⟩)]
    rcases hPost q hq with ⟨_, _, h2⟩; exact h2
  · intro aid j h6 h7
    exact hUnch aid j (fun q _ ht ↦ ht.elim (fun h ↦ h6 h.1) (fun h ↦ h7 h.1))
  · intro p hp
    rcases hT p hp with ⟨q, hq, ⟨ha, hqp⟩ | ⟨ha, hqp⟩⟩
    · left; exact ⟨ha, hqp ▸ hq⟩
    · right; exact ⟨ha, hqp ▸ hq⟩
  · intro p hp
    rcases hR p hp with hr | ⟨_, _, hres⟩
    · simp at hr
    · exact hres
  · rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at hW
    simp at hW; omega
  · have hsup : (Finset.range Lold.length).sup (fun _ ↦ 615) ≤ 615 :=
      Finset.sup_le (fun _ _ ↦ le_refl _)
    simp at hD; omega

/-! ### Step 3 subroutine: `coleInvertRankProg` -/

/-- CREW subroutine inverting a monotone rank array `rArr` (`len szOld`) with step size `≤ 5`
into `qOut` (`len szNew`) in `O(szOld + 1)` work and `O(1)` depth.
Inputs: `szOld = reg 0`, `szNew = reg 1`, `rArr = arr 0`, `qOut = arr 1` (out). -/
def coleInvertRankProg : PRAMProg :=
  .parFor 2 (.add (.reg 0) (.const 1)) <|
    .seq (.setReg 3 (.ite (.reg 2) (.load 0 (.sub (.reg 2) (.const 1))) (.const 0))) <|
    .seq (.setReg 4 (.ite (.lt (.reg 2) (.reg 0)) (.load 0 (.reg 2)) (.reg 1))) <|
    .forLoop 5 (.sub (.reg 4) (.reg 3)) <|
      .parWrite 6 (.const 1) (.const 1) 1 (.add (.reg 3) (.reg 5)) (.reg 2)

/-- Exact CREW specification of `coleInvertRankProg`: for every `j < Xnew.length`, writes the
unique `q ≤ Lold.length` with `p1(q) ≤ j < p2(q)` into `qOut[j]`. -/
theorem eval_coleInvertRankProg {w : ℕ} {s : PRAMState} {lt : ℕ → ℕ → Bool}
    {Xold Xnew Lold : List ℕ}
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true)
    (hw : 4 ≤ w)
    (hLenOld : s.env 0 = Lold.length) (hLenNew : s.env 1 = Xnew.length)
    (hFitOld : Lold.length + 2 < 2 ^ w) (hFitNew : Xnew.length + 2 < 2 ^ w)
    (hArrNe : s.arrEnv 1 ≠ s.arrEnv 0)
    (hXoldPw : Xold.Pairwise (fun a b ↦ lt a b = true))
    (hLoldPw : Lold.Pairwise (fun a b ↦ lt a b = true))
    (hSub : ∀ a ∈ Xold, a ∈ Lold)
    (hCov : GoodCover lt Xold Xnew)
    (hrMem : ∀ q (hq : q < Lold.length), s.mem (s.arrEnv 0) q = rankOf lt Xnew (Lold[q]'hq)) :
    ∃ mem' W D R_set T_set,
      Eval .crew w coleInvertRankProg s { s with mem := mem', nextArr := s.nextArr + 1 }
        W D R_set T_set ∧
      (∀ j < Xnew.length,
        let q := mem' (s.arrEnv 1) j
        ∃ hq : q ≤ Lold.length,
          (if h0 : 0 < q then rankOf lt Xnew (Lold[q - 1]'(by omega)) else 0) ≤ j ∧
          j < (if hlt : q < Lold.length then rankOf lt Xnew (Lold[q]'hlt) else Xnew.length)) ∧
      (∀ aid j, aid ≠ s.arrEnv 1 → mem' aid j = s.mem aid j) ∧
      (∀ p, T_set p → p.1 = s.arrEnv 1 ∧ p.2 < Xnew.length) ∧
      (∀ p, R_set p → p.1 = s.arrEnv 0 ∧ p.2 < Lold.length) ∧
      W ≤ 110 * (Lold.length + 1) ∧ D ≤ 110 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  let loF (q : ℕ) : ℕ :=
    if h0 : 0 < q ∧ q ≤ Lold.length then rankOf lt Xnew (Lold[q - 1]'(by omega)) else 0
  let hiF (q : ℕ) : ℕ :=
    if hlt : q < Lold.length then rankOf lt Xnew (Lold[q]'hlt) else Xnew.length
  let Post (q : ℕ) (st : PRAMState) : Prop :=
    ∀ j, loF q ≤ j → j < hiF q → st.mem (s.arrEnv 1) j = q
  let Tq (q : ℕ) (p : ArrId × ℕ) : Prop :=
    p.1 = s.arrEnv 1 ∧ loF q ≤ p.2 ∧ p.2 < hiF q
  have hPar := Eval.parFor_of_spec (mode := .crew) (w := w) (var := 2)
    (countExpr := .add (.reg 0) (.const 1))
    (body :=
      .seq (.setReg 3 (.ite (.reg 2) (.load 0 (.sub (.reg 2) (.const 1))) (.const 0))) <|
      .seq (.setReg 4 (.ite (.lt (.reg 2) (.reg 0)) (.load 0 (.reg 2)) (.reg 1))) <|
      .forLoop 5 (.sub (.reg 4) (.reg 3)) <|
        .parWrite 6 (.const 1) (.const 1) 1 (.add (.reg 3) (.reg 5)) (.reg 2))
    (s := s)
    (WExpr.fits_add (WExpr.fits_reg (by omega)) (WExpr.fits_const (by omega))
      (by simp [hLenOld]; omega))
    Post (fun _ ↦ 100) (fun _ ↦ 100)
    (fun _ p ↦ p.1 = s.arrEnv 0 ∧ p.2 < Lold.length) Tq
    (by
      intro q hq'
      have hq : q ≤ Lold.length := by
        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
            hLenOld] at hq'; omega
      refine ⟨by omega, ?_⟩
      have hBr := bracket_by_oldList hirrefl htrans htotal hXoldPw hLoldPw hSub hCov hq
      have hloEq : loF q =
          (if h0 : 0 < q then rankOf lt Xnew (Lold[q - 1]'(by omega)) else 0) := by
        dsimp only [loF]; split_ifs <;> first | rfl | omega
      have hloLe : loF q ≤ hiF q := by rw [hloEq]; exact hBr.1
      have hhiLen : hiF q ≤ Xnew.length := hBr.2.1
      have hWid : hiF q - loF q ≤ 5 := by rw [hloEq]; exact hBr.2.2
      let u0 : PRAMState :=
        { s with
          env := Function.update s.env 2 q
          scope := q :: s.nextArr :: s.scope
          nextArr := 0 }
      let u1 := u0.setReg 3 (loF q)
      have hU1 : Eval .crew w
          (.setReg 3 (.ite (.reg 2) (.load 0 (.sub (.reg 2) (.const 1))) (.const 0)))
          u0 u1 7 7 (fun p ↦ if q ≠ 0 then p = (s.arrEnv 0, q - 1) else False) (fun _ ↦ False) :=
        Eval.setReg_eq (v := loF q)
          (WExpr.fits_ite (WExpr.fits_reg (by simp [u0]; omega))
            (fun hne ↦ by
              have hpos : 0 < q := by simp only [WExpr.eval_reg, u0,
                  Function.update_self] at hne; omega
              refine WExpr.fits_load (WExpr.fits_sub (WExpr.fits_reg (by simp [u0]; omega))
                (WExpr.fits_const (by omega))) ?_
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub, u0,
                  Function.update_self]
              rw [hrMem (q - 1) (by omega)]
              have := rankOf_le_length lt Xnew (Lold[q - 1]'(by omega)); omega)
            (fun _ ↦ WExpr.fits_const (by omega)))
          (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WExpr.eval_ite, WordBinOp.eval_sub, u0, Function.update_self]
            by_cases h0 : 0 < q
            · have hne : q ≠ 0 := by omega
              simp only [hne, ne_eq, not_false_eq_true, ite_true, hloEq, h0, dite_true]
              exact hrMem (q - 1) (by omega)
            · have hz : q = 0 := by omega
              simp [hz, loF])
          (by
            funext p
            simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
                WExpr.reads_ite, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                WordBinOp.eval_sub, u0, Function.update_self, false_or, or_false])
      have hu1_0 : u1.env 0 = Lold.length := by simp [u1, u0, hLenOld]
      have hu1_1 : u1.env 1 = Xnew.length := by simp [u1, u0, hLenNew]
      have hu1_2 : u1.env 2 = q := by simp [u1, u0]
      have hu1_3 : u1.env 3 = loF q := by simp [u1]
      let u2 := u1.setReg 4 (hiF q)
      have hU2 : Eval .crew w (.setReg 4 (.ite (.lt (.reg 2) (.reg 0)) (.load 0 (.reg 2)) (.reg 1)))
          u1 u2 7 7 (fun p ↦ if q < Lold.length then p = (s.arrEnv 0, q) else False)
          (fun _ ↦ False) :=
        Eval.setReg_eq (v := hiF q)
          (WExpr.fits_ite
            (WExpr.fits_lt (w := w) (by omega)
              (WExpr.fits_reg (by rw [hu1_2]; omega)) (WExpr.fits_reg (by rw [hu1_0]; omega)))
            (fun hne ↦ by
              have hlt : q < Lold.length := by
                simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, hu1_2, hu1_0] at hne
                by_contra hn; simp [hn] at hne
              refine WExpr.fits_load (WExpr.fits_reg (by rw [hu1_2]; omega)) ?_
              simp only [WExpr.eval_reg, hu1_2]
              change s.mem (s.arrEnv 0) q < 2 ^ w
              rw [hrMem q hlt]; have := rankOf_le_length lt Xnew (Lold[q]'hlt); omega)
            (fun _ ↦ WExpr.fits_reg (by rw [hu1_1]; omega)))
          (by
            simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
                WordBinOp.eval_lt, hu1_0, hu1_1, hu1_2]
            by_cases hlt : q < Lold.length
            · simp only [hlt, ite_true, ne_eq, one_ne_zero, not_false_eq_true, hiF, dite_true]
              exact hrMem q hlt
            · simp [hlt, hiF])
          (by
            funext p
            simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.reads_ite,
                WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, hu1_0, hu1_2, false_or,
                or_false]
            by_cases hlt : q < Lold.length <;> simp [hlt, u1, u0])
      let LInv (d : ℕ) (st : PRAMState) : Prop :=
        d ≤ hiF q - loF q ∧ st.arrEnv = u2.arrEnv ∧ st.env 2 = q ∧ st.env 3 = loF q ∧
        (∀ j, loF q ≤ j → j < loF q + d → st.mem (s.arrEnv 1) j = q)
      have hL0 : LInv 0 u2 :=
        ⟨Nat.zero_le _, rfl, by simp [u2, hu1_2],
          by simp [u2, hu1_3], fun j h1 h2 ↦ by omega⟩
      have hLoop := Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 5)
        (countExpr := .sub (.reg 4) (.reg 3))
        (body := .parWrite 6 (.const 1) (.const 1) 1 (.add (.reg 3) (.reg 5)) (.reg 2))
        (s := u2)
        (WExpr.fits_sub (WExpr.fits_reg (by simp [u2]; omega))
          (WExpr.fits_reg (by simp [u2, hu1_3]; omega)))
        LInv (fun _ ↦ 15) (fun _ ↦ 15) (fun _ _ ↦ False) (fun _ p ↦ Tq q p) hL0
        (by
          intro d hd st ⟨_, harr, he2, he3, hmemSt⟩
          have hdLen : d < hiF q - loF q := by
            simpa [u2, hu1_3] using hd
          refine ⟨by omega, ?_⟩
          let v0 := st.setReg 5 d
          have hv0_2 : v0.env 2 = q := by simp [v0, he2]
          have hv0_3 : v0.env 3 = loF q := by simp [v0, he3]
          have hv0_5 : v0.env 5 = d := by simp [v0]
          have hv0_a1 : v0.arrEnv 1 = s.arrEnv 1 := by simp [v0, harr, u2, u1, u0]
          rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 6) (arrReg := 1)
              (countExpr := .const 1) (condExpr := .const 1)
              (idxExpr := .add (.reg 3) (.reg 5)) (valExpr := .reg 2) (s := v0)
              (WExpr.fits_const (by omega))
              (fun t ht ↦ by
                simp only [WExpr.eval_const] at ht
                exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
                  ⟨WExpr.fits_add (WExpr.fits_reg (by simp [hv0_3]; omega))
                    (WExpr.fits_reg (by simp [hv0_5]; omega))
                    (by simp [hv0_3, hv0_5]; omega),
                   WExpr.fits_reg (by simp [hv0_2]; omega)⟩⟩)
              (fun t₁ ht₁ t₂ ht₂ _ _ _ ↦ by simp only [WExpr.eval_const] at ht₁ ht₂; omega) with
            ⟨memV, hV, hwV, hoV⟩
          let v1 : PRAMState := { v0 with mem := memV }
          refine ⟨v1, _, _, _, _, hV,
            ⟨hdLen, harr, hv0_2, hv0_3, fun j h1 h2 ↦ ?_⟩,
            by simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_binop,
                WExpr.eval_const]; omega,
            by simp,
            fun p hp ↦ by
              rcases hp with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩ <;> simp at *,
            fun p hp ↦ by
              rcases hp with ⟨ha, _, _, _, hEq⟩
              simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_of_ne (by decide : (3 : ℕ) ≠ 6),
                  Function.update_of_ne (by decide : (5 : ℕ) ≠ 6), hv0_3, hv0_5] at hEq
              exact ⟨ha.trans hv0_a1, by omega, by omega⟩⟩
          change memV (s.arrEnv 1) j = q
          by_cases hjEq : j = loF q + d
          · subst hjEq
            have hw := hwV 0 (by simp) (by simp)
            simpa [hv0_a1, hv0_3, hv0_5, hv0_2] using hw
          · rw [hoV _ _ (Or.inr fun t _ _ hEq ↦ by
              simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_of_ne (by decide : (3 : ℕ) ≠ 6),
                  Function.update_of_ne (by decide : (5 : ℕ) ≠ 6), hv0_3, hv0_5] at hEq
              exact hjEq hEq.symm)]
            exact hmemSt j h1 (by omega))
      rcases hLoop with ⟨uEnd, WL, DL, RL, TL, hEvalL, ⟨_, _, _, _, hMemEnd⟩, hWL, hDl, hRl, hTl⟩
      have hu2_cnt : (WExpr.sub (.reg 4) (.reg 3)).eval w u2.mem u2.arrEnv u2.env =
          hiF q - loF q := by
        simp [u2, hu1_3]
      simp only [hu2_cnt] at hMemEnd hWL hDl hRl hTl
      refine ⟨uEnd, _, _, _, _, Eval.seq hU1 (Eval.seq hU2 hEvalL),
        fun j h1 h2 ↦ hMemEnd j h1 (by omega), ?_, ?_, ?_, ?_⟩
      · rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at hWL
        simp at hWL; omega
      · rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at hDl
        simp at hDl; omega
      · intro p hp
        rcases hp with h1 | h2 | h3
        · split_ifs at h1 with hne
          cases h1; exact ⟨rfl, by omega⟩
        · split_ifs at h2 with hlt
          cases h2; exact ⟨rfl, hlt⟩
        · rcases hRl p h3 with hr | ⟨_, _, hf⟩
          · simp at hr
          · exact False.elim hf
      · intro p hp
        rcases hp with h1 | h2 | h3
        · exact False.elim h1
        · exact False.elim h2
        · rcases hTl p h3 with ⟨_, _, hres⟩; exact hres)
    (by
      intro q₁ hq₁' q₂ hq₂' hne p ⟨⟨_, h1a, h1b⟩, ⟨_, h2a, h2b⟩⟩
      have hq₁ : q₁ ≤ Lold.length := by
        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
            hLenOld] at hq₁'; omega
      have hq₂ : q₂ ≤ Lold.length := by
        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
            hLenOld] at hq₂'; omega
      have h1a' : (if h0 : 0 < q₁ then rankOf lt Xnew (Lold[q₁ - 1]'(by omega)) else 0) ≤ p.2 := by
        dsimp only [loF] at h1a; split_ifs at h1a ⊢ <;> first | exact h1a | omega
      have h2a' : (if h0 : 0 < q₂ then rankOf lt Xnew (Lold[q₂ - 1]'(by omega)) else 0) ≤ p.2 := by
        dsimp only [loF] at h2a; split_ifs at h2a ⊢ <;> first | exact h2a | omega
      exact interval_disjoint htrans hLoldPw hq₁ hq₂ hne ⟨h1a', h1b⟩ ⟨h2a', h2b⟩)
    (by
      intro _ _ _ _ _ p ⟨⟨hr, _⟩, ⟨ht, _⟩⟩
      exact hArrNe (ht.symm.trans hr))
  rcases hPar with ⟨mem', stF, W, D, R_set, T_set, hEv, hPost, hWr, hUnch, hW, hD, hR, hT⟩
  have hCnt : (WExpr.add (.reg 0) (.const 1)).eval w s.mem s.arrEnv s.env = Lold.length + 1 := by
    simp [hLenOld]
  simp only [hCnt] at hPost hWr hUnch hW hD hR hT
  refine ⟨mem', W, D, R_set, T_set, hEv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases exists_unique_interval (lt := lt) (Lold := Lold) hj with ⟨q, hq, hge, hlt⟩
    have hqLt : q < Lold.length + 1 := by omega
    have hloEq : loF q ≤ j := by
      dsimp only [loF]; split_ifs at hge ⊢ <;> first | exact hge | omega
    have hMem : mem' (s.arrEnv 1) j = q := by
      rw [hWr q hqLt (s.arrEnv 1) j ⟨rfl, hloEq, hlt⟩]
      exact hPost q hqLt j hloEq hlt
    exact ⟨hMem ▸ hq, by simpa [hMem] using hge, by simpa [hMem] using hlt⟩
  · intro aid j hne
    exact hUnch aid j (fun _ _ ht ↦ hne ht.1)
  · intro p hp
    rcases hT p hp with ⟨q, hq, ha, _, hlt⟩
    have hqLe : q ≤ Lold.length := by omega
    have hBr := bracket_by_oldList hirrefl htrans htotal hXoldPw hLoldPw hSub hCov hqLe
    exact ⟨ha, lt_of_lt_of_le hlt hBr.2.1⟩
  · intro p hp
    rcases hR p hp with hr | ⟨_, _, hres⟩
    · simp at hr
    · exact hres
  · rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at hW
    simp at hW; omega
  · have hsup : (Finset.range (Lold.length + 1)).sup (fun _ ↦ 100) ≤ 100 :=
      Finset.sup_le (fun _ _ ↦ le_refl _)
    simp at hD; omega

end Papers.arxiv_2608_08296
