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

public import Papers.arxiv_2608_08296.PrefixSum
public import Papers.arxiv_2608_08296.SortSpec
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Stable Small-Range Parallel Sort (Lemma `\ref{lem:small-range-sort}`)

This module formalizes stable sorting predicates (`IsStableSortPerm`, `stablePos`) and
Lemma `\ref{lem:small-range-sort}` (`main.tex` L214–228): deterministically stable-sorting
`m` items with integer keys in `[0, R)` (and `[1, R]`) in `O(m + R)` work and
`O(R + log (m + 2))` depth on a CREW PRAM.

## Main definitions

- `IsStableSortPerm`: specification of a stable sorting permutation on `0..m-1`.
- `stablePos`: canonical rank of index `i < m` in the unique stable sort order.
- `smallRangeSort0Prog`: CREW PRAM stable sort for keys in `[0, R)`.
- `smallRangeSortProg`: CREW PRAM stable sort for keys in `[1, R]` (`lem:small-range-sort`).

## Main results

- `eval_smallRangeSort0Prog`: exact stable-sort specification for keys in `[0, R)`.
- `small_range_sort`: Lemma `\ref{lem:small-range-sort}` (`main.tex` L214–217) in `O(m + R)` work
  and `O(R + log (m + 2))` depth on a CREW PRAM.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### CREW PRAM small-range sort for keys in `[0, R)` -/

/-- Per-block sequential histogram & within-block rank pass for `smallRangeSort0Prog`
(`b = reg 4`, `m = reg 0`, `R = reg 1`, `B = reg 2`, `keys = arr 1`, `hist = arr 2`,
`rank = arr 3`). -/
def smallRangeBlockBody : PRAMProg :=
  .seq (.setReg 5 (.mul (.reg 4) (.reg 1))) <|
  .seq (.setReg 6 (.ite (.lt (.reg 0) (.add (.reg 5) (.reg 1)))
    (.sub (.reg 0) (.reg 5)) (.reg 1))) <|
  .forLoop 7 (.reg 6) <|
    .seq (.setReg 8 (.add (.reg 5) (.reg 7))) <|
    .seq (.setReg 9 (.load 1 (.reg 8))) <|
    .seq (.setReg 10 (.add (.mul (.reg 9) (.reg 2)) (.reg 4))) <|
    .seq (.setReg 11 (.load 2 (.reg 10))) <|
    .seq (.parWrite 12 (.const 1) (.const 1) 3 (.reg 8) (.reg 11)) <|
    .parWrite 12 (.const 1) (.const 1) 2 (.reg 10) (.add (.reg 11) (.const 1))

/-- CREW PRAM stable small-range sort for `m` items with keys in `[0, R)` (`1 ≤ R`).
Takes `m = env 0`, `R = env 1`, `items = arrEnv 0`, `keys = arrEnv 1`.
Returns fresh arrays: `arrEnv 0 = outItems`, `arrEnv 1 = outKeys`, `arrEnv 2 = outPerm`
such that `IsStableSortPerm m keys outPerm`, `outItems[p] = items[outPerm[p]]`,
and `outKeys[p] = keys[outPerm[p]]`. -/
def smallRangeSort0Prog : PRAMProg :=
  .seq (.setReg 2 (.add (.div (.reg 0) (.reg 1)) (.const 1))) <|
  .seq (.setReg 3 (.mul (.reg 1) (.reg 2))) <|
  .seq (.allocFill 2 8 (.reg 3) (.const 0)) <|
  .seq (.allocFill 3 8 (.reg 0) (.const 0)) <|
  .seq (.parFor 4 (.reg 2) smallRangeBlockBody) <|
  .seq (.call [.reg 3] [2] [12] [4] prefixSumProg) <|
  .seq (.allocFill 5 8 (.reg 0) (.const 0)) <|
  .seq (.allocFill 6 8 (.reg 0) (.const 0)) <|
  .seq (.allocFill 7 8 (.reg 0) (.const 0)) <|
  .seq (.parWrite 8 (.reg 0) (.const 1) 5
    (.add (.load 4 (.add (.mul (.load 1 (.reg 8)) (.reg 2)) (.div (.reg 8) (.reg 1))))
      (.load 3 (.reg 8)))
    (.load 0 (.reg 8))) <|
  .seq (.parWrite 8 (.reg 0) (.const 1) 6
    (.add (.load 4 (.add (.mul (.load 1 (.reg 8)) (.reg 2)) (.div (.reg 8) (.reg 1))))
      (.load 3 (.reg 8)))
    (.load 1 (.reg 8))) <|
  .seq (.parWrite 8 (.reg 0) (.const 1) 7
    (.add (.load 4 (.add (.mul (.load 1 (.reg 8)) (.reg 2)) (.div (.reg 8) (.reg 1))))
      (.load 3 (.reg 8)))
    (.reg 8)) <|
  .seq (.copyArrReg 0 5) <|
  .seq (.copyArrReg 1 6) <|
  .copyArrReg 2 7

/-- Specification of a single block scan `smallRangeBlockBody` for block `b < B`. -/
private theorem eval_smallRangeBlockBody {w m R B b : ℕ} {s4 : PRAMState}
    {keys histArr rankArr : ArrId} {origKeys : ℕ → ℕ}
    (hw : 4 ≤ w) (hRpos : 1 ≤ R) (hBpos : 1 ≤ B) (hbB : b < B)
    (hBound : 8 * (m + R + 2) < 2 ^ w) (hRBl : R * B < 2 ^ w)
    (hHistNeKeys : histArr ≠ keys) (hRankNeKeys : rankArr ≠ keys)
    (hRankNeHist : rankArr ≠ histArr)
    (hs4_e0 : s4.env 0 = m) (hs4_e1 : s4.env 1 = R) (hs4_e2 : s4.env 2 = B)
    (hs4_a1 : s4.arrEnv 1 = keys) (hs4_a2 : s4.arrEnv 2 = histArr)
    (hs4_a3 : s4.arrEnv 3 = rankArr)
    (hs4_keys : ∀ j, s4.mem keys j = origKeys j)
    (hkeysRange : ∀ i < m, origKeys i < R)
    (hs4_hist0 : ∀ j < R * B, s4.mem histArr j = 0) :
    let blockLen := min m ((b + 1) * R) - b * R
    let t0 : PRAMState :=
      { s4 with
        env := Function.update s4.env 4 b
        scope := b :: s4.nextArr :: s4.scope
        nextArr := 0 }
    ∃ tEnd W D R_set T_set,
      Eval .crew w smallRangeBlockBody t0 tEnd W D R_set T_set ∧
      ((∀ k < R, tEnd.mem histArr (k * B + b) =
          ((Finset.Ico (b * R) (min m ((b + 1) * R))).filter
            (fun j ↦ origKeys j = k)).card) ∧
       (∀ j < blockLen, tEnd.mem rankArr (b * R + j) =
          ((Finset.Ico (((b * R + j) / R) * R) (b * R + j)).filter
            (fun j' ↦ origKeys j' = origKeys (b * R + j))).card)) ∧
      W ≤ 15 + 42 * blockLen ∧
      D ≤ 15 + 42 * blockLen ∧
      (∀ p, R_set p →
        (p.1 = keys ∧ b * R ≤ p.2 ∧ p.2 < min m ((b + 1) * R)) ∨
        (p.1 = histArr ∧ ∃ k < R, p.2 = k * B + b)) ∧
      (∀ p, T_set p →
        (p.1 = rankArr ∧ b * R ≤ p.2 ∧ p.2 < min m ((b + 1) * R)) ∨
        (p.1 = histArr ∧ ∃ k < R, p.2 = k * B + b)) := by
  set RB := R * B
  set blockLen := min m ((b + 1) * R) - b * R
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hbLt : b < 2 ^ w := by
    have : b < R * B := lt_of_lt_of_le hbB (Nat.le_mul_of_pos_left B hRpos)
    omega
  have hloLe : b * R ≤ RB := by
    have h1 : b * R ≤ B * R := Nat.mul_le_mul_right R (le_of_lt hbB)
    rw [mul_comm B R] at h1; exact h1
  have hhiLe : (b + 1) * R ≤ RB := by
    have h1 : (b + 1) * R ≤ B * R := Nat.mul_le_mul_right R hbB
    rw [mul_comm B R] at h1; exact h1
  have hhiEq : (b + 1) * R = b * R + R := by rw [add_mul, one_mul]
  have hlenEq : (if m < b * R + R then m - b * R else R) = blockLen := by
    dsimp [blockLen]; rw [hhiEq]
    by_cases hlt : m < b * R + R
    · simp [hlt, min_eq_left (le_of_lt hlt)]
    · simp [hlt, min_eq_right (not_lt.mp hlt)]
  have hlenLeR : blockLen ≤ R := by dsimp [blockLen]; omega
  let t0 : PRAMState :=
    { s4 with
      env := Function.update s4.env 4 b
      scope := b :: s4.nextArr :: s4.scope
      nextArr := 0 }
  let t1 := t0.setReg 5 (b * R)
  have hT1 : Eval .crew w (.setReg 5 (.mul (.reg 4) (.reg 1))) t0 t1 3 3
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_mul (WExpr.fits_reg (by simp [t0, hbLt]))
        (WExpr.fits_reg (by simp [t0, hs4_e1]; omega))
        (by simp [t0, hs4_e1]; omega))
      (by simp [t0, hs4_e1])
      (by funext p; simp)
  have ht1_0 : t1.env 0 = m := by simp [t1, t0, hs4_e0]
  have ht1_1 : t1.env 1 = R := by simp [t1, t0, hs4_e1]
  have ht1_5 : t1.env 5 = b * R := by simp [t1]
  let t2 := t1.setReg 6 blockLen
  have hT2 : Eval .crew w (.setReg 6
      (.ite (.lt (.reg 0) (.add (.reg 5) (.reg 1))) (.sub (.reg 0) (.reg 5)) (.reg 1)))
      t1 t2 10 10 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq (v := blockLen)
      (WExpr.fits_ite
        (WExpr.fits_lt (w := w) (by omega)
          (WExpr.fits_reg (by rw [ht1_0]; omega))
          (WExpr.fits_add
            (WExpr.fits_reg (by rw [ht1_5]; omega))
            (WExpr.fits_reg (by rw [ht1_1]; omega))
            (by simp only [WExpr.eval_reg, ht1_5, ht1_1]; omega)))
        (fun _ ↦ WExpr.fits_sub
          (WExpr.fits_reg (by rw [ht1_0]; omega))
          (WExpr.fits_reg (by rw [ht1_5]; omega)))
        (fun _ ↦ WExpr.fits_reg (by rw [ht1_1]; omega)))
      (by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_lt,
            WordBinOp.eval_add, WordBinOp.eval_sub, ht1_0, ht1_1, ht1_5]
        rw [← hlenEq]
        by_cases hlt : m < b * R + R <;> simp [hlt])
      (by funext p; simp)
  let LInv (off : ℕ) (st : PRAMState) : Prop :=
    off ≤ blockLen ∧ st.scope = t2.scope ∧ st.nextArr = 0 ∧
    st.arrEnv 1 = keys ∧ st.arrEnv 2 = histArr ∧ st.arrEnv 3 = rankArr ∧
    st.env 2 = B ∧ st.env 4 = b ∧ st.env 5 = b * R ∧ st.env 6 = blockLen ∧
    (∀ j, st.mem keys j = origKeys j) ∧
    (∀ k < R, st.mem histArr (k * B + b) =
      ((Finset.Ico (b * R) (b * R + off)).filter (fun j ↦ origKeys j = k)).card) ∧
    (∀ j < off, st.mem rankArr (b * R + j) =
      ((Finset.Ico (b * R) (b * R + j)).filter
        (fun j' ↦ origKeys j' = origKeys (b * R + j))).card) ∧
    (∀ aid j,
      (aid ≠ rankArr ∨ ¬ (b * R ≤ j ∧ j < b * R + off)) →
      (aid ≠ histArr ∨ ∀ k < R, j ≠ k * B + b) →
      st.mem aid j = s4.mem aid j)
  have hL0 : LInv 0 t2 := by
    refine ⟨Nat.zero_le _, rfl, rfl, hs4_a1, hs4_a2, hs4_a3,
      by simp [t2, t1, t0, hs4_e2],
      by simp [t2, t1, t0],
      by simp [t2, t1],
      by simp [t2],
      hs4_keys, ?_, fun j hj ↦ by omega, fun _ _ _ _ ↦ rfl⟩
    intro k hk
    have hkB : k * B + b < RB := by
      have h1 : (k + 1) * B ≤ R * B := Nat.mul_le_mul_right B hk
      rw [add_mul, one_mul] at h1; omega
    simp [t2, t1, t0, hs4_hist0 _ hkB]
  have hInner := Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 7)
    (countExpr := .reg 6) (body :=
      .seq (.setReg 8 (.add (.reg 5) (.reg 7))) <|
      .seq (.setReg 9 (.load 1 (.reg 8))) <|
      .seq (.setReg 10 (.add (.mul (.reg 9) (.reg 2)) (.reg 4))) <|
      .seq (.setReg 11 (.load 2 (.reg 10))) <|
      .seq (.parWrite 12 (.const 1) (.const 1) 3 (.reg 8) (.reg 11)) <|
      .parWrite 12 (.const 1) (.const 1) 2 (.reg 10) (.add (.reg 11) (.const 1)))
    (s := t2) (WExpr.fits_reg (by simp [t2]; omega))
    LInv (fun _ ↦ 42) (fun _ ↦ 42)
    (fun _ p ↦ (p.1 = keys ∧ b * R ≤ p.2 ∧ p.2 < min m ((b + 1) * R)) ∨
      (p.1 = histArr ∧ ∃ k < R, p.2 = k * B + b))
    (fun _ p ↦ (p.1 = rankArr ∧ b * R ≤ p.2 ∧ p.2 < min m ((b + 1) * R)) ∨
      (p.1 = histArr ∧ ∃ k < R, p.2 = k * B + b)) hL0
    (by
      intro off hoff st
        ⟨_, hsc, hnx, ha1, ha2, ha3, he2, he4, he5, he6, hkeysSt, hhistSt, hrankSt, hothSt⟩
      have hoffLen : off < blockLen := by simpa [t2] using hoff
      have hidxLtM : b * R + off < m := by dsimp [blockLen] at hoffLen; omega
      have hidxLtHi : b * R + off < min m ((b + 1) * R) := by
        dsimp [blockLen] at hoffLen; omega
      set idx := b * R + off
      set kv := origKeys idx
      have hkvR : kv < R := hkeysRange idx hidxLtM
      set hidx := kv * B + b
      have hhidxRB : hidx < RB := by
        have h1 : (kv + 1) * B ≤ R * B := Nat.mul_le_mul_right B hkvR
        rw [add_mul, one_mul] at h1; omega
      set cv := st.mem histArr hidx
      have hcvLe : cv ≤ off := by
        rw [show cv = ((Finset.Ico (b * R) (b * R + off)).filter
          (fun j ↦ origKeys j = kv)).card from hhistSt kv hkvR]
        exact le_trans (Finset.card_filter_le _ _) (by simp)
      refine ⟨by omega, ?_⟩
      let u0 := st.setReg 7 off
      let u1 := u0.setReg 8 idx
      have hU1 : Eval .crew w (.setReg 8 (.add (.reg 5) (.reg 7))) u0 u1 3 3
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_add (WExpr.fits_reg (by simp [u0, he5]; omega))
            (WExpr.fits_reg (by simp [u0]; omega))
            (by simp [u0, he5]; omega))
          (by simp [u0, he5, idx])
          (by funext p; simp)
      let u2 := u1.setReg 9 kv
      have hU2 : Eval .crew w (.setReg 9 (.load 1 (.reg 8))) u1 u2 2 2
          (fun p ↦ p = (keys, idx)) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_load (WExpr.fits_reg (by simp [u1]; omega))
            (by simp [u1, u0, ha1, hkeysSt]; omega))
          (by simp [u1, u0, ha1, hkeysSt, kv])
          (by funext p; simp [u1, u0, ha1])
      let u3 := u2.setReg 10 hidx
      have hU3 : Eval .crew w (.setReg 10 (.add (.mul (.reg 9) (.reg 2)) (.reg 4))) u2 u3 5 5
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_add
            (WExpr.fits_mul (WExpr.fits_reg (by simp [u2]; omega))
              (WExpr.fits_reg (by
                have hBle : B < 2 ^ w :=
                  lt_of_le_of_lt (Nat.le_mul_of_pos_left B hRpos) hRBl
                simpa [u2, u1, u0, he2] using hBle))
              (by simp [u2, u1, u0, he2]; omega))
            (WExpr.fits_reg (by simp [u2, u1, u0, he4]; omega))
            (by simp [u2, u1, u0, he2, he4]; omega))
          (by simp [u2, u1, u0, he2, he4, hidx])
          (by funext p; simp)
      let u4 := u3.setReg 11 cv
      have hU4 : Eval .crew w (.setReg 11 (.load 2 (.reg 10))) u3 u4 2 2
          (fun p ↦ p = (histArr, hidx)) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_load (WExpr.fits_reg (by simp [u3]; omega))
            (by simp [u3, u2, u1, u0, ha2]; omega))
          (by simp [u3, u2, u1, u0, ha2, cv])
          (by funext p; simp [u3, u2, u1, u0, ha2])
      have hu4_8 : u4.env 8 = idx := by simp [u4, u3, u2, u1]
      have hu4_10 : u4.env 10 = hidx := by simp [u4, u3]
      have hu4_11 : u4.env 11 = cv := by simp [u4]
      have hu4_a2 : u4.arrEnv 2 = histArr := ha2
      have hu4_a3 : u4.arrEnv 3 = rankArr := ha3
      rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 12) (arrReg := 3)
          (countExpr := .const 1) (condExpr := .const 1)
          (idxExpr := .reg 8) (valExpr := .reg 11) (s := u4)
          (WExpr.fits_const (by omega))
          (fun t ht ↦ by
            simp only [WExpr.eval_const] at ht
            exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
              ⟨WExpr.fits_reg (by simp [hu4_8]; omega),
               WExpr.fits_reg (by simp [hu4_11]; omega)⟩⟩)
          (fun t₁ ht₁ t₂ ht₂ _ _ _ ↦ by simp only [WExpr.eval_const] at ht₁ ht₂; omega) with
        ⟨memU5, hU5, hwU5, hoU5⟩
      let u5 : PRAMState := { u4 with mem := memU5 }
      rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 12) (arrReg := 2)
          (countExpr := .const 1) (condExpr := .const 1)
          (idxExpr := .reg 10) (valExpr := .add (.reg 11) (.const 1)) (s := u5)
          (WExpr.fits_const (by omega))
          (fun t ht ↦ by
            simp only [WExpr.eval_const] at ht
            exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
              ⟨WExpr.fits_reg (by simp [u5, hu4_10]; omega),
               WExpr.fits_add (WExpr.fits_reg (by simp [u5, hu4_11]; omega))
                 (WExpr.fits_const (by omega)) (by simp [u5, hu4_11]; omega)⟩⟩)
          (fun t₁ ht₁ t₂ ht₂ _ _ _ ↦ by simp only [WExpr.eval_const] at ht₁ ht₂; omega) with
        ⟨memU6, hU6, hwU6, hoU6⟩
      let u6 : PRAMState := { u5 with mem := memU6 }
      have hRankWr : memU5 rankArr idx = cv := by
        have hw := hwU5 0 (by simp) (by simp)
        simpa [hu4_a3, hu4_8, hu4_11] using hw
      have hHistWr : memU6 histArr hidx = cv + 1 := by
        have hw := hwU6 0 (by simp) (by simp)
        simpa [u5, hu4_a2, hu4_10, hu4_11] using hw
      have hU6_other : ∀ aid j, (aid ≠ histArr ∨ j ≠ hidx) → memU6 aid j = memU5 aid j :=
        fun aid j hne ↦ hoU6 aid j (by
          rcases hne with ha | hj
          · left; simpa [u5, hu4_a2] using ha
          · right; intro t _ _ hEq; simp only [WExpr.eval_reg,
              Function.update_of_ne (by decide : (10 : ℕ) ≠ 12), u5, hu4_10] at hEq
            exact hj hEq.symm)
      have hU5_other : ∀ aid j, (aid ≠ rankArr ∨ j ≠ idx) → memU5 aid j = st.mem aid j :=
        fun aid j hne ↦ hoU5 aid j (by
          rcases hne with ha | hj
          · left; simpa [hu4_a3] using ha
          · right; intro t _ _ hEq; simp only [WExpr.eval_reg,
              Function.update_of_ne (by decide : (8 : ℕ) ≠ 12), hu4_8] at hEq
            exact hj hEq.symm)
      have hLNext : LInv (off + 1) u6 := by
        refine ⟨hoffLen, hsc, hnx, ha1, ha2, ha3,
          by simp [u6, u5, u4, u3, u2, u1, u0, he2],
          by simp [u6, u5, u4, u3, u2, u1, u0, he4],
          by simp [u6, u5, u4, u3, u2, u1, u0, he5],
          by simp [u6, u5, u4, u3, u2, u1, u0, he6],
          fun j ↦ by
            change memU6 keys j = _
            rw [hU6_other keys j (Or.inl hHistNeKeys.symm),
              hU5_other keys j (Or.inl hRankNeKeys.symm), hkeysSt j],
          ?_, ?_, ?_⟩
        · intro k hk
          change memU6 histArr (k * B + b) = _
          rw [show b * R + (off + 1) = idx + 1 by omega,
            Nat.Ico_succ_right_eq_insert_Ico (by omega : b * R ≤ idx),
            Finset.filter_insert]
          by_cases hkeq : k = kv
          · subst hkeq
            have hNotMem :
                idx ∉ (Finset.Ico (b * R) idx).filter (fun j ↦ origKeys j = kv) := by
              simp [Finset.mem_filter, Finset.mem_Ico]
            rw [hHistWr]
            have hCond : origKeys idx = kv := rfl
            simp only [hCond, ite_true, Finset.card_insert_of_notMem hNotMem]
            exact congrArg (· + 1) (hhistSt kv hkvR)
          · have hne : k * B + b ≠ hidx := fun hEq ↦ by
              have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < B) (by omega : k * B = kv * B)
              exact hkeq this
            rw [hU6_other histArr _ (Or.inr hne),
              hU5_other histArr _ (Or.inl hRankNeHist.symm)]
            have hCond : origKeys idx ≠ k := fun h ↦ hkeq h.symm
            simp only [hCond, ite_false, hhistSt k hk]
        · intro j hj
          change memU6 rankArr (b * R + j) = _
          rw [hU6_other rankArr _ (Or.inl hRankNeHist)]
          by_cases hjOff : j < off
          · rw [hU5_other rankArr _ (Or.inr (by omega)), hrankSt j hjOff]
          · have hjEq : j = off := by omega
            subst hjEq
            rw [hRankWr]; exact hhistSt kv hkvR
        · intro aid j hnr hnh
          change memU6 aid j = _
          have hneHist : aid ≠ histArr ∨ j ≠ hidx := by
            rcases hnh with h | h
            · left; exact h
            · right; exact h kv hkvR
          have hneRank : aid ≠ rankArr ∨ j ≠ idx := by
            rcases hnr with h | h
            · left; exact h
            · right; intro hEq; apply h; omega
          rw [hU6_other aid j hneHist, hU5_other aid j hneRank]
          exact hothSt aid j (hnr.imp id fun h ↦ by omega) hnh
      refine ⟨u6, _, _, _, _,
        Eval.seq hU1 (Eval.seq hU2 (Eval.seq hU3 (Eval.seq hU4 (Eval.seq hU5 hU6)))),
        hLNext,
        by simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_binop, WExpr.eval_const]; omega,
        by simp, ?_, ?_⟩
      · intro p hp
        rcases hp with h | h | h | h | h | h
        · exact False.elim h
        · left; cases h; exact ⟨rfl, by omega, hidxLtHi⟩
        · exact False.elim h
        · right; cases h; exact ⟨rfl, kv, hkvR, rfl⟩
        · rcases h with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩ <;> simp at *
        · rcases h with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩ <;> simp at *
      · intro p hp
        rcases hp with h | h | h | h | h | h
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · left
          rcases h with ⟨ha, t, _, _, hEq⟩
          simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (8 : ℕ) ≠ 12), hu4_8] at hEq
          exact ⟨ha.trans hu4_a3, by omega, by omega⟩
        · right
          rcases h with ⟨ha, t, _, _, hEq⟩
          simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (10 : ℕ) ≠ 12), u5,
              hu4_10] at hEq
          exact ⟨ha.trans hu4_a2, kv, hkvR, hEq.symm⟩)
  rcases hInner with ⟨tEnd, WL, DL, RL, TL, hEvalL, hInvEnd, hWL, hDL, hRL, hTL⟩
  have ht2_6 : (WExpr.reg 6).eval w t2.mem t2.arrEnv t2.env = blockLen := by
    simp [t2]
  simp only [ht2_6] at hInvEnd hWL hDL hRL hTL
  rcases hInvEnd with ⟨_, _, _, _, _, _, _, _, _, _, _, hhistEnd, hrankEnd, _⟩
  refine ⟨tEnd, _, _, _, _, Eval.seq hT1 (Eval.seq hT2 hEvalL), ⟨fun k hk ↦ ?_, fun j hj ↦ ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hhistEnd k hk]
    dsimp [blockLen]
    by_cases hbm : b * R ≤ min m ((b + 1) * R)
    · rw [Nat.add_sub_of_le hbm]
    · have h0 : min m ((b + 1) * R) - b * R = 0 := by omega
      rw [h0, Nat.add_zero, Finset.Ico_self, Finset.Ico_eq_empty (by omega)]
  · rw [hrankEnd j hj]
    have hjR : j < R := lt_of_lt_of_le hj hlenLeR
    have hdiv : (b * R + j) / R = b := by
      rw [mul_comm b R, Nat.mul_add_div (by omega : 0 < R), Nat.div_eq_of_lt hjR, Nat.add_zero]
    rw [hdiv]
  · rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at hWL
    simp at hWL; omega
  · rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at hDL
    simp at hDL; omega
  · intro p hp
    rcases hp with h | h | h
    · exact False.elim h
    · exact False.elim h
    · rcases hRL p h with hr | ⟨_, _, hres⟩
      · simp at hr
      · exact hres
  · intro p hp
    rcases hp with h | h | h
    · exact False.elim h
    · exact False.elim h
    · rcases hTL p h with ⟨_, _, hres⟩; exact hres

private theorem smallRange_work_arith {m R B RB Wpar WP : ℕ}
    (hBle : B ≤ m + 1) (hRBle : RB ≤ m + R)
    (hWpar : Wpar ≤ 2 + 15 * B + 42 * m) (hWP : WP ≤ 360 * (RB + 1)) :
    5 + (3 + ((1 + max 1 RB * (1 + 1)) + ((1 + max 1 m * (1 + 1)) + (Wpar + ((1 + 1 + WP) +
      ((1 + max 1 m * (1 + 1)) + ((1 + max 1 m * (1 + 1)) + ((1 + max 1 m * (1 + 1)) +
      ((1 + max 1 m * (1 + 1 + 12 + (1 + 1))) + ((1 + max 1 m * (1 + 1 + 12 + (1 + 1))) +
      ((1 + max 1 m * (1 + 1 + 12 + 1)) + (1 + (1 + 1))))))))))))) ≤ 550 * (m + R + 1) := by
  omega

private theorem smallRange_depth_arith {m R RB Dpar DP : ℕ}
    (hDpar : Dpar ≤ 17 + 42 * R) (hDP : DP ≤ 160 * (Nat.clog 2 RB + 1))
    (hClog : Nat.clog 2 RB ≤ R + Nat.clog 2 m + 1) :
    5 + (3 + ((1 + 1 + 1) + ((1 + 1 + 1) + (Dpar + ((1 + 1 + DP) + ((1 + 1 + 1) +
      ((1 + 1 + 1) + ((1 + 1 + 1) + ((1 + 1 + 1 + 12 + (1 + 1)) +
      ((1 + 1 + 1 + 12 + (1 + 1)) + ((1 + 1 + 1 + 12 + 1) + (1 + (1 + 1))))))))))))) ≤
      450 * (R + Nat.clog 2 m + 1) := by
  omega

/-- Exact specification of `smallRangeSort0Prog` on a CREW PRAM: stable sort of `m` items with
keys in `[0, R)` in `O(m + R)` work and `O(R + log (m + 2))` depth. -/
theorem eval_smallRangeSort0Prog {w : ℕ} {s : PRAMState}
    (hw : 4 ≤ w)
    (hRpos : 1 ≤ s.env 1)
    (hBound : 8 * (s.env 0 + s.env 1 + 2) < 2 ^ w)
    (hitemsFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hkeysFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hitemsFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w)
    (hkeysRange : ∀ i < s.env 0, s.mem (s.arrEnv 1) i < s.env 1) :
    ∃ s' W D R_set T_set,
      Eval .crew w smallRangeSort0Prog s s' W D R_set T_set ∧
      s'.scope = s.scope ∧
      s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 1) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 2) ∧
      (∀ aid j, T_set (aid, j) → AllocUnder s.scope s.nextArr aid) ∧
      (∀ aid j, R_set (aid, j) →
        (aid = s.arrEnv 0 ∧ j < s.env 0) ∨
        (aid = s.arrEnv 1 ∧ j < s.env 0) ∨
        AllocUnder s.scope s.nextArr aid) ∧
      IsStableSortPerm (s.env 0) (fun i ↦ s.mem (s.arrEnv 1) i)
        (fun p ↦ s'.mem (s'.arrEnv 2) p) ∧
      (∀ p < s.env 0, s'.mem (s'.arrEnv 0) p = s.mem (s.arrEnv 0) (s'.mem (s'.arrEnv 2) p)) ∧
      (∀ p < s.env 0, s'.mem (s'.arrEnv 1) p = s.mem (s.arrEnv 1) (s'.mem (s'.arrEnv 2) p)) ∧
      W ≤ 550 * (s.env 0 + s.env 1 + 1) ∧
      D ≤ 450 * (s.env 1 + Nat.clog 2 (s.env 0) + 1) := by
  set m := s.env 0
  set R := s.env 1
  set items := s.arrEnv 0
  set keys := s.arrEnv 1
  set B := m / R + 1
  set RB := R * B
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hBle : B ≤ m + 1 := by
    have : m / R ≤ m := Nat.div_le_self m R; omega
  have hRBle : RB ≤ m + R := by
    have hmul : R * (m / R) ≤ m := Nat.mul_div_le m R
    have : R * B = R * (m / R) + R := by dsimp [B]; rw [mul_add, mul_one]
    omega
  have hmLtRB : m < RB := by
    have hmod := Nat.div_add_mod m R
    have hmlt := Nat.mod_lt m (by omega : 0 < R)
    have : R * B = R * (m / R) + R := by dsimp [B]; rw [mul_add, mul_one]
    omega
  have hBpos : 1 ≤ B := Nat.succ_pos _
  have hRBl : RB < 2 ^ w := by omega
  -- Step 1: setReg 2 := B, setReg 3 := RB
  let s1 := s.setReg 2 B
  have hE1 : Eval .crew w (.setReg 2 (.add (.div (.reg 0) (.reg 1)) (.const 1))) s s1 5 5
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_add
        (WExpr.fits_div (WExpr.fits_reg (by omega)) (WExpr.fits_reg (by omega))
          (by simp; omega))
        (WExpr.fits_const (by omega))
        (by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_div]
          have : m / R ≤ m := Nat.div_le_self m R
          dsimp [m, R] at this ⊢; omega))
      (by simp [B, m, R])
      (by funext p; simp)
  let s2 := s1.setReg 3 RB
  have hs1_e1 : s1.env 1 = R := by simp [s1, R]
  have hs1_e2 : s1.env 2 = B := by simp [s1]
  have hE2 : Eval .crew w (.setReg 3 (.mul (.reg 1) (.reg 2))) s1 s2 3 3
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_mul (WExpr.fits_reg (by rw [hs1_e1]; omega))
        (WExpr.fits_reg (by rw [hs1_e2]; omega))
        (by simp only [WExpr.eval_reg, hs1_e1, hs1_e2]; exact hRBl))
      (by simp [hs1_e1, hs1_e2, RB])
      (by funext p; simp)
  have hs2_e0 : s2.env 0 = m := by simp [s2, s1, m]
  have hs2_e1 : s2.env 1 = R := by simp [s2, s1, R]
  have hs2_e2 : s2.env 2 = B := by simp [s2, s1]
  have hs2_e3 : s2.env 3 = RB := by simp [s2]
  -- Step 2: allocFill hist (arr 2, len RB) and rank (arr 3, len m)
  let histArr : ArrId := s.nextArr :: s.scope
  let rankArr : ArrId := (s.nextArr + 1) :: s.scope
  have hHistAlloc : AllocUnder s.scope s.nextArr histArr := AllocUnder.self s.scope s.nextArr
  have hRankAlloc : AllocUnder s.scope s.nextArr rankArr :=
    AllocUnder.mono (Nat.le_succ _) (AllocUnder.self s.scope _)
  have hHistNeItems : histArr ≠ items := (AllocUnder.ne_of_not hitemsFresh hHistAlloc).symm
  have hHistNeKeys : histArr ≠ keys := (AllocUnder.ne_of_not hkeysFresh hHistAlloc).symm
  have hRankNeItems : rankArr ≠ items := (AllocUnder.ne_of_not hitemsFresh hRankAlloc).symm
  have hRankNeKeys : rankArr ≠ keys := (AllocUnder.ne_of_not hkeysFresh hRankAlloc).symm
  have hRankNeHist : rankArr ≠ histArr := by
    intro hEq; have := congrArg List.head? hEq; simp [rankArr, histArr] at this
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 2) (var := 8)
      (lenExpr := .reg 3) (initExpr := .const 0) (s := s2)
      (WExpr.fits_reg (hs2_e3 ▸ hRBl))
      (fun i hi ↦ ⟨lt_trans (by simpa [hs2_e3] using hi) hRBl,
        WExpr.fits_const (by omega)⟩) with
    ⟨mem3, hE3, hw3, ho3⟩
  let s3 : PRAMState :=
    { s2 with
      mem := mem3
      arrEnv := Function.update s2.arrEnv 2 histArr
      nextArr := s2.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 3) (var := 8)
      (lenExpr := .reg 0) (initExpr := .const 0) (s := s3)
      (WExpr.fits_reg (by simp [s3, hs2_e0]; omega))
      (fun i hi ↦ by
        have him : i < m := by simpa [s3, hs2_e0] using hi
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem4, hE4, hw4, ho4⟩
  let s4 : PRAMState :=
    { s3 with
      mem := mem4
      arrEnv := Function.update s3.arrEnv 3 rankArr
      nextArr := s3.nextArr + 1 }
  have hs4_e0 : s4.env 0 = m := hs2_e0
  have hs4_e1 : s4.env 1 = R := hs2_e1
  have hs4_e2 : s4.env 2 = B := hs2_e2
  have hs4_e3 : s4.env 3 = RB := hs2_e3
  have hs4_a0 : s4.arrEnv 0 = items := by simp [s4, s3, s2, s1, items]
  have hs4_a1 : s4.arrEnv 1 = keys := by simp [s4, s3, s2, s1, keys]
  have hs4_a2 : s4.arrEnv 2 = histArr := by simp [s4, s3]
  have hs4_a3 : s4.arrEnv 3 = rankArr := by simp [s4]
  have hs4_items : ∀ j, s4.mem items j = s.mem items j := fun j ↦ by
    change mem4 items j = _
    rw [ho4 items j (Or.inl hRankNeItems.symm)]
    change mem3 items j = _
    rw [ho3 items j (Or.inl hHistNeItems.symm)]; rfl
  have hs4_keys : ∀ j, s4.mem keys j = s.mem keys j := fun j ↦ by
    change mem4 keys j = _
    rw [ho4 keys j (Or.inl hRankNeKeys.symm)]
    change mem3 keys j = _
    rw [ho3 keys j (Or.inl hHistNeKeys.symm)]; rfl
  have hs4_hist0 : ∀ j < RB, s4.mem histArr j = 0 := fun j hj ↦ by
    change mem4 histArr j = 0
    rw [ho4 histArr j (Or.inl hRankNeHist.symm)]
    have h3 := hw3 j (by simpa [hs2_e3] using hj)
    simp only [WExpr.eval_const] at h3
    exact h3
  -- Step 3: parFor over blocks b < B
  let blockLen (b : ℕ) : ℕ := min m ((b + 1) * R) - b * R
  let blockHist (b k : ℕ) : ℕ :=
    ((Finset.Ico (b * R) (min m ((b + 1) * R))).filter (fun j ↦ s.mem keys j = k)).card
  let blockRank (j : ℕ) : ℕ :=
    ((Finset.Ico ((j / R) * R) j).filter (fun j' ↦ s.mem keys j' = s.mem keys j)).card
  let BlockPost (b : ℕ) (st : PRAMState) : Prop :=
    (∀ k < R, st.mem histArr (k * B + b) = blockHist b k) ∧
    (∀ j < blockLen b, st.mem rankArr (b * R + j) = blockRank (b * R + j))
  have hPar := Eval.parFor_of_spec (mode := .crew) (w := w) (var := 4)
    (countExpr := .reg 2) (body := smallRangeBlockBody) (s := s4)
    (WExpr.fits_reg (by rw [hs4_e2]; omega))
    BlockPost
    (fun b ↦ 15 + 42 * blockLen b)
    (fun b ↦ 15 + 42 * blockLen b)
    (fun b p ↦ (p.1 = keys ∧ b * R ≤ p.2 ∧ p.2 < min m ((b + 1) * R)) ∨
      (p.1 = histArr ∧ ∃ k < R, p.2 = k * B + b))
    (fun b p ↦ (p.1 = rankArr ∧ b * R ≤ p.2 ∧ p.2 < min m ((b + 1) * R)) ∨
      (p.1 = histArr ∧ ∃ k < R, p.2 = k * B + b))
    (by
      intro b hb
      have hbB : b < B := by simpa [hs4_e2] using hb
      have hbLt : b < 2 ^ w := by omega
      exact ⟨hbLt, eval_smallRangeBlockBody hw hRpos hBpos hbB hBound hRBl
        hHistNeKeys hRankNeKeys hRankNeHist hs4_e0 hs4_e1 hs4_e2 hs4_a1 hs4_a2 hs4_a3
        hs4_keys hkeysRange hs4_hist0⟩)
    (by
      intro b₁ hb₁' b₂ hb₂' hne p ⟨hp₁, hp₂⟩
      rcases hp₁ with ⟨h1, hlo1, hhi1⟩ | ⟨h1, k₁, _, hk1⟩ <;>
        rcases hp₂ with ⟨h2, hlo2, hhi2⟩ | ⟨h2, k₂, _, hk2⟩
      · have hdiv1 : p.2 / R = b₁ := by
          have hlt : p.2 < (b₁ + 1) * R := lt_of_lt_of_le hhi1 (min_le_right _ _)
          have h1' : b₁ ≤ p.2 / R := (Nat.le_div_iff_mul_le (by omega)).mpr hlo1
          have h2' : p.2 / R < b₁ + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
          omega
        have hdiv2 : p.2 / R = b₂ := by
          have hlt : p.2 < (b₂ + 1) * R := lt_of_lt_of_le hhi2 (min_le_right _ _)
          have h1' : b₂ ≤ p.2 / R := (Nat.le_div_iff_mul_le (by omega)).mpr hlo2
          have h2' : p.2 / R < b₂ + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
          omega
        exact hne (hdiv1.symm.trans hdiv2)
      · exact hRankNeHist (h1.symm.trans h2)
      · exact hRankNeHist (h2.symm.trans h1)
      · have hEq : k₁ * B + b₁ = k₂ * B + b₂ := hk1.symm.trans hk2
        have hb₁ : b₁ < B := by simpa [hs4_e2] using hb₁'
        have hb₂ : b₂ < B := by simpa [hs4_e2] using hb₂'
        have hm1 : (k₁ * B + b₁) % B = b₁ := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb₁]
        have hm2 : (k₂ * B + b₂) % B = b₂ := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb₂]
        exact hne (by rw [← hm1, hEq, hm2]))
    (by
      intro b₁ hb₁' b₂ hb₂' hne p ⟨hp₁, hp₂⟩
      rcases hp₁ with ⟨h1, _⟩ | ⟨h1, k₁, _, hk1⟩ <;>
        rcases hp₂ with ⟨h2, _⟩ | ⟨h2, k₂, _, hk2⟩
      · exact hRankNeKeys (h2.symm.trans h1)
      · exact hHistNeKeys (h2.symm.trans h1)
      · exact hRankNeHist (h2.symm.trans h1)
      · have hEq : k₁ * B + b₁ = k₂ * B + b₂ := hk1.symm.trans hk2
        have hb₁ : b₁ < B := by simpa [hs4_e2] using hb₁'
        have hb₂ : b₂ < B := by simpa [hs4_e2] using hb₂'
        have hm1 : (k₁ * B + b₁) % B = b₁ := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb₁]
        have hm2 : (k₂ * B + b₂) % B = b₂ := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb₂]
        exact hne (by rw [← hm1, hEq, hm2]))
  rcases hPar with ⟨mem5, stPar, Wpar, Dpar, Rpar, Tpar, hEvalPar, hPostPar,
    hMemWr, hMemUnch, hWpar, hDpar, hRpar, hTpar⟩
  have hs4_e2eval : (WExpr.reg 2).eval w s4.mem s4.arrEnv s4.env = B := hs4_e2
  simp only [hs4_e2eval] at hPostPar hMemWr hMemUnch hWpar hDpar hRpar hTpar
  let s5 : PRAMState := { s4 with mem := mem5, nextArr := s4.nextArr + 1 }
  have hs5_items : ∀ j, s5.mem items j = s.mem items j := fun j ↦ by
    change mem5 items j = _
    rw [hMemUnch items j (fun b _ hT ↦ by
      rcases hT with ⟨h, _⟩ | ⟨h, _⟩
      · exact hRankNeItems h.symm
      · exact hHistNeItems h.symm)]
    exact hs4_items j
  have hs5_keys : ∀ j, s5.mem keys j = s.mem keys j := fun j ↦ by
    change mem5 keys j = _
    rw [hMemUnch keys j (fun b _ hT ↦ by
      rcases hT with ⟨h, _⟩ | ⟨h, _⟩
      · exact hRankNeKeys h.symm
      · exact hHistNeKeys h.symm)]
    exact hs4_keys j
  have hs5_hist : ∀ k < R, ∀ b < B, s5.mem histArr (k * B + b) = blockHist b k := fun k hk b hb ↦ by
    change mem5 histArr (k * B + b) = _
    rw [hMemWr b hb histArr (k * B + b) (Or.inr ⟨rfl, k, hk, rfl⟩)]
    exact (hPostPar b hb).1 k hk
  have hs5_rank : ∀ i < m, s5.mem rankArr i = blockRank i := fun i hi ↦ by
    set b := i / R
    have hbB : b < B := by
      have : i / R ≤ m / R := Nat.div_le_div_right (le_of_lt hi)
      omega
    have hlo : b * R ≤ i := Nat.div_mul_le_self i R
    have hhi : i < (b + 1) * R := by
      rw [add_mul, one_mul]
      have hdiv := Nat.div_add_mod i R
      have hmod := Nat.mod_lt i (by omega : 0 < R)
      rw [mul_comm R (i / R)] at hdiv
      dsimp [b]; omega
    have hmin : i < min m ((b + 1) * R) := lt_min hi hhi
    change mem5 rankArr i = _
    rw [hMemWr b hbB rankArr i (Or.inl ⟨rfl, hlo, hmin⟩)]
    have hjLen : i - b * R < blockLen b := by dsimp [blockLen]; omega
    have h := (hPostPar b hbB).2 (i - b * R) hjLen
    rwa [Nat.add_sub_of_le hlo] at h
  -- Key-major prefix sum algebra
  have hKeyCount : ∀ k < R, ∑ b ∈ Finset.range B, blockHist b k =
      ((Finset.range m).filter (fun j ↦ s.mem keys j = k)).card := fun k _ ↦ by
    exact (card_range_eq_sum_blocks hRpos (le_of_lt (by rw [mul_comm]; exact hmLtRB))
      (fun j ↦ s.mem keys j = k)).symm
  have hSplitRect : ∀ r : ℕ, ∑ q ∈ Finset.range (r * B), s5.mem histArr q =
      ∑ k ∈ Finset.range r, ∑ b ∈ Finset.range B, s5.mem histArr (k * B + b) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ← ih, add_mul, one_mul,
        ← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) (Nat.le_add_right _ B),
        Nat.Ico_zero_eq_range]
      congr 1
      rw [Finset.sum_Ico_eq_sum_range]
      simp
  have hHistSumAll : ∑ q ∈ Finset.range RB, s5.mem histArr q = m := by
    rw [show RB = R * B from rfl, hSplitRect R]
    have hInnerSum : ∀ k ∈ Finset.range R,
        ∑ b ∈ Finset.range B, s5.mem histArr (k * B + b) =
          ((Finset.range m).filter (fun j ↦ s.mem keys j = k)).card := fun k hk ↦ by
      rw [Finset.sum_congr rfl fun b hb ↦
        hs5_hist k (Finset.mem_range.mp hk) b (Finset.mem_range.mp hb)]
      exact hKeyCount k (Finset.mem_range.mp hk)
    rw [Finset.sum_congr rfl hInnerSum, ← Finset.card_biUnion]
    · have hEq : (Finset.range R).biUnion
          (fun k ↦ (Finset.range m).filter (fun j ↦ s.mem keys j = k)) =
          Finset.range m := by
        ext j; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hjm, _⟩; exact hjm
        · intro hjm; exact ⟨s.mem keys j, hkeysRange j hjm, hjm, rfl⟩
      rw [hEq, Finset.card_range]
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hPrefixEq : ∀ k < R, ∀ b < B,
      ∑ q ∈ Finset.range (k * B + b), s5.mem histArr q =
        ((Finset.range m).filter (fun j ↦ s.mem keys j < k)).card +
        ((Finset.range (min m (b * R))).filter (fun j ↦ s.mem keys j = k)).card := by
    intro k hk b hb
    have hSplit1 : ∑ q ∈ Finset.range (k * B + b), s5.mem histArr q =
        (∑ q ∈ Finset.range (k * B), s5.mem histArr q) +
        (∑ b' ∈ Finset.range b, s5.mem histArr (k * B + b')) := by
      rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le (k * B)) (Nat.le_add_right _ b),
        Nat.Ico_zero_eq_range, Finset.sum_Ico_eq_sum_range]
      simp
    rw [hSplit1]
    congr 1
    · rw [hSplitRect k]
      have hEach : ∀ k' ∈ Finset.range k,
          ∑ b' ∈ Finset.range B, s5.mem histArr (k' * B + b') =
            ((Finset.range m).filter (fun j ↦ s.mem keys j = k')).card := fun k' hk' ↦ by
        have hk'R : k' < R := lt_trans (Finset.mem_range.mp hk') hk
        rw [Finset.sum_congr rfl fun b' hb' ↦ hs5_hist k' hk'R b' (Finset.mem_range.mp hb')]
        exact hKeyCount k' hk'R
      rw [Finset.sum_congr rfl hEach, ← Finset.card_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨k', hk', hjm, hkj⟩; exact ⟨hjm, hkj.symm ▸ hk'⟩
        · rintro ⟨hjm, hlt⟩; exact ⟨s.mem keys j, hlt, hjm, rfl⟩
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    · rw [Finset.sum_congr rfl fun b' hb' ↦
        hs5_hist k hk b' (lt_trans (Finset.mem_range.mp hb') hb)]
      have hStep : ∀ b' ≤ B,
          ∑ t ∈ Finset.range b', blockHist t k =
            ((Finset.range (min m (b' * R))).filter (fun j ↦ s.mem keys j = k)).card := by
        intro b' hb'
        induction b' with
        | zero => simp
        | succ b' ih =>
          rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hb')]
          dsimp [blockHist]
          by_cases hle : b' * R ≤ m
          · have h1 : min m (b' * R) = b' * R := min_eq_right hle
            have h2 : b' * R ≤ min m ((b' + 1) * R) := le_min hle (by rw [add_mul, one_mul]; omega)
            rw [h1]
            have hDisj : Disjoint ((Finset.range (b' * R)).filter (fun j ↦ s.mem keys j = k))
                ((Finset.Ico (b' * R) (min m ((b' + 1) * R))).filter (fun j ↦ s.mem keys j = k)) :=
              Finset.disjoint_left.mpr fun j h1 h2 ↦ by
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
            rw [← Finset.card_union_of_disjoint hDisj]
            congr 1; ext j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            constructor
            · rintro (⟨hj, hkj⟩ | ⟨⟨_, hj⟩, hkj⟩)
              · exact ⟨lt_of_lt_of_le hj h2, hkj⟩
              · exact ⟨hj, hkj⟩
            · rintro ⟨hj, hkj⟩
              by_cases hlt : j < b' * R
              · left; exact ⟨hlt, hkj⟩
              · right; exact ⟨⟨by omega, hj⟩, hkj⟩
          · have h1 : min m (b' * R) = m := min_eq_left (by omega)
            have h2 : min m ((b' + 1) * R) = m := min_eq_left (by rw [add_mul, one_mul]; omega)
            rw [h1, h2, Finset.Ico_eq_empty (by omega)]; simp
      exact hStep b (le_of_lt hb)
  -- Step 4: call prefixSumProg on (RB, histArr)
  let sCal0 : PRAMState :=
    { mem := s5.mem
      env := fun i ↦ ([WExpr.reg 3].map (WExpr.eval w s5.mem s5.arrEnv s5.env)).getD i 0
      arrEnv := fun i ↦ s5.arrEnv ([2].getD i 0)
      scope := s5.nextArr :: s5.scope
      nextArr := 0 }
  have hCal0_e0 : sCal0.env 0 = RB := hs4_e3
  have hCal0_a0 : sCal0.arrEnv 0 = histArr := hs4_a2
  have hCal0_mem : sCal0.mem = s5.mem := rfl
  rcases eval_prefixSumProg (w := w) (s := sCal0) hw (by rw [hCal0_e0]; omega)
      (by simp only [hCal0_e0, hCal0_a0, hCal0_mem]; rw [hHistSumAll]; omega) with
    ⟨sP, WP, DP, RP, TP, hEvalP, _, _, hOffAllocChild, hTP, hRP, _, hPmem, hWP, hDP⟩
  set offArr := sP.arrEnv 0
  have hOffAlloc : AllocUnder s.scope s.nextArr offArr :=
    AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1 + 1 + 1; omega)
      (AllocUnder.of_child hOffAllocChild)
  have hOffNotAlloc6 : ¬ AllocUnder s.scope (s5.nextArr + 1) offArr :=
    not_allocUnder_succ_of_child hOffAllocChild
  have hTP' : ∀ aid j, TP (aid, j) → AllocUnder s5.scope s5.nextArr aid := fun aid j ht ↦
    AllocUnder.of_child (hTP aid j ht)
  have hTPs : ∀ aid j, TP (aid, j) → AllocUnder s.scope s.nextArr aid := fun aid j ht ↦
    AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1 + 1 + 1; omega) (hTP' aid j ht)
  have hRankNotAlloc5 : ¬ AllocUnder s5.scope s5.nextArr rankArr :=
    not_allocUnder_cons_of_lt (sc := s.scope)
      (by change s.nextArr + 1 < s.nextArr + 1 + 1 + 1; omega)
  let s6 : PRAMState :=
    { mem := sP.mem
      env := writeRegs s5.env [12] ((List.range 1).map sP.env)
      arrEnv := writeRegs s5.arrEnv [4] ((List.range 1).map sP.arrEnv)
      scope := s5.scope
      nextArr := s5.nextArr + 1 }
  have hCall6 : Eval .crew w (.call [.reg 3] [2] [12] [4] prefixSumProg) s5 s6
      (1 + 1 + WP) (1 + 1 + DP)
      (fun p ↦ (∃ e ∈ [WExpr.reg 3], e.Reads w s5.mem s5.arrEnv s5.env p) ∨ RP p) TP := by
    have h := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 3]) (arrArgs := [2])
      (retRegs := [12]) (retArrs := [4]) (body := prefixSumProg)
      (by intro e he; simp only [List.mem_singleton] at he; subst he
          exact WExpr.fits_reg (by rw [show s5.env 3 = RB from hs4_e3]; exact hRBl))
      hEvalP
    simpa [s6] using h
  have hs6_e0 : s6.env 0 = m := by simp [s6, s5, hs4_e0]
  have hs6_e1 : s6.env 1 = R := by simp [s6, s5, hs4_e1]
  have hs6_e2 : s6.env 2 = B := by simp [s6, s5, hs4_e2]
  have hs6_a0 : s6.arrEnv 0 = items := by simp [s6, s5, hs4_a0]
  have hs6_a1 : s6.arrEnv 1 = keys := by simp [s6, s5, hs4_a1]
  have hs6_a3 : s6.arrEnv 3 = rankArr := by simp [s6, s5, hs4_a3]
  have hs6_a4 : s6.arrEnv 4 = offArr := by simp [s6, offArr]
  have hs6_items : ∀ j, s6.mem items j = s.mem items j := fun j ↦
    (Eval.mem_eq_of_not_writes hEvalP (fun ht ↦ hitemsFresh (hTPs items j ht))).trans (hs5_items j)
  have hs6_keys : ∀ j, s6.mem keys j = s.mem keys j := fun j ↦
    (Eval.mem_eq_of_not_writes hEvalP (fun ht ↦ hkeysFresh (hTPs keys j ht))).trans (hs5_keys j)
  have hs6_rank : ∀ i < m, s6.mem rankArr i = blockRank i := fun i hi ↦
    (Eval.mem_eq_of_not_writes hEvalP (fun ht ↦ hRankNotAlloc5 (hTP' rankArr i ht))).trans
      (hs5_rank i hi)
  have hs6_off : ∀ q ≤ RB, s6.mem offArr q = ∑ j ∈ Finset.range q, s5.mem histArr j := fun q hq ↦ by
    have hm := hPmem q (by simpa [hCal0_e0] using hq)
    simpa [s6, offArr, hCal0_a0, hCal0_mem] using hm
  -- Exact identity: off[keys[i] * B + i / R] + rank[i] = stablePos m (s.mem keys) i
  have hPosExact : ∀ i < m,
      s6.mem offArr (s.mem keys i * B + i / R) + s6.mem rankArr i =
        stablePos m (fun j ↦ s.mem keys j) i := by
    intro i hi
    set k := s.mem keys i
    set b := i / R
    have hkR : k < R := hkeysRange i hi
    have hbB : b < B := by have := Nat.div_le_div_right (le_of_lt hi) (c := R); omega
    have hqLe : k * B + b ≤ RB := by
      have h1 : (k + 1) * B ≤ R * B := Nat.mul_le_mul_right B hkR
      rw [add_mul, one_mul] at h1; omega
    rw [hs6_off _ hqLe, hPrefixEq k hkR b hbB, hs6_rank i hi]
    have hloLe : b * R ≤ i := Nat.div_mul_le_self i R
    have hminEq : min m (b * R) = b * R := min_eq_right (le_trans hloLe (le_of_lt hi))
    rw [hminEq, stablePos_eq_add_card]
    dsimp [blockRank]
    rw [add_assoc]
    congr 1
    have hDisj : Disjoint ((Finset.range (b * R)).filter (fun j ↦ s.mem keys j = k))
        ((Finset.Ico (b * R) i).filter (fun j ↦ s.mem keys j = k)) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [← Finset.card_union_of_disjoint hDisj]
    congr 1; ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro (⟨h1, hkj⟩ | ⟨⟨_, h2⟩, hkj⟩)
      · exact ⟨lt_of_lt_of_le h1 hloLe, hkj⟩
      · exact ⟨h2, hkj⟩
    · rintro ⟨hji, hkj⟩
      by_cases hlt : j < b * R
      · left; exact ⟨hlt, hkj⟩
      · right; exact ⟨⟨by omega, hji⟩, hkj⟩
  -- Step 5: allocFill outItems (arr 5), outKeys (arr 6), outPerm (arr 7)
  let outItemsArr : ArrId := s6.nextArr :: s6.scope
  let outKeysArr : ArrId := (s6.nextArr + 1) :: s6.scope
  let outPermArr : ArrId := (s6.nextArr + 2) :: s6.scope
  have hNx6 : s.nextArr ≤ s6.nextArr := by change s.nextArr ≤ s.nextArr + 1 + 1 + 1 + 1; omega
  have hOutIAlloc : AllocUnder s.scope s.nextArr outItemsArr :=
    AllocUnder.mono hNx6 (AllocUnder.self s.scope _)
  have hOutKAlloc : AllocUnder s.scope s.nextArr outKeysArr :=
    AllocUnder.mono (by omega) (AllocUnder.self s.scope _)
  have hOutPAlloc : AllocUnder s.scope s.nextArr outPermArr :=
    AllocUnder.mono (by omega) (AllocUnder.self s.scope _)
  have hNeRead : ∀ outA : ArrId, AllocUnder s.scope s6.nextArr outA →
      outA ≠ items ∧ outA ≠ keys ∧ outA ≠ rankArr ∧ outA ≠ offArr := fun outA hA ↦
    ⟨(AllocUnder.ne_of_not hitemsFresh (AllocUnder.mono hNx6 hA)).symm,
     (AllocUnder.ne_of_not hkeysFresh (AllocUnder.mono hNx6 hA)).symm,
     (AllocUnder.ne_of_not (not_allocUnder_cons_of_lt (sc := s.scope)
       (by change s.nextArr + 1 < s.nextArr + 1 + 1 + 1 + 1; omega)) hA).symm,
     (AllocUnder.ne_of_not hOffNotAlloc6 hA).symm⟩
  have hNeI := hNeRead outItemsArr (AllocUnder.self s.scope s6.nextArr)
  have hNeK := hNeRead outKeysArr (AllocUnder.mono (Nat.le_succ _) (AllocUnder.self s.scope _))
  have hNeP := hNeRead outPermArr (AllocUnder.mono (by omega) (AllocUnder.self s.scope _))
  have hIKne : outKeysArr ≠ outItemsArr := by
    intro h; have := congrArg List.head? h; simp [outKeysArr, outItemsArr] at this
  have hIPne : outPermArr ≠ outItemsArr := by
    intro h; have := congrArg List.head? h; simp [outPermArr, outItemsArr] at this
  have hKPne : outPermArr ≠ outKeysArr := by
    intro h; have := congrArg List.head? h; simp [outPermArr, outKeysArr] at this
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 5) (var := 8)
      (lenExpr := .reg 0) (initExpr := .const 0) (s := s6)
      (WExpr.fits_reg (by rw [hs6_e0]; omega))
      (fun i hi ↦ by
        have him : i < m := by simpa [hs6_e0] using hi
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem7, hE7, _, ho7⟩
  let s7 : PRAMState :=
    { s6 with
      mem := mem7
      arrEnv := Function.update s6.arrEnv 5 outItemsArr
      nextArr := s6.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 6) (var := 8)
      (lenExpr := .reg 0) (initExpr := .const 0) (s := s7)
      (WExpr.fits_reg (by simp [s7, hs6_e0]; omega))
      (fun i hi ↦ by
        have him : i < m := by simpa [s7, hs6_e0] using hi
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem8, hE8, _, ho8⟩
  let s8 : PRAMState :=
    { s7 with
      mem := mem8
      arrEnv := Function.update s7.arrEnv 6 outKeysArr
      nextArr := s7.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 7) (var := 8)
      (lenExpr := .reg 0) (initExpr := .const 0) (s := s8)
      (WExpr.fits_reg (by simp [s8, s7, hs6_e0]; omega))
      (fun i hi ↦ by
        have him : i < m := by simpa [s8, s7, hs6_e0] using hi
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem9, hE9, _, ho9⟩
  let s9 : PRAMState :=
    { s8 with
      mem := mem9
      arrEnv := Function.update s8.arrEnv 7 outPermArr
      nextArr := s8.nextArr + 1 }
  have hs9_pres : ∀ aid j, aid ≠ outItemsArr → aid ≠ outKeysArr → aid ≠ outPermArr →
      s9.mem aid j = s6.mem aid j := fun aid j h1 h2 h3 ↦ by
    change mem9 aid j = _
    rw [ho9 aid j (Or.inl h3)]
    change mem8 aid j = _
    rw [ho8 aid j (Or.inl h2)]
    change mem7 aid j = _
    exact ho7 aid j (Or.inl h1)
  have hs9_e0 : s9.env 0 = m := hs6_e0
  have hs9_e1 : s9.env 1 = R := hs6_e1
  have hs9_e2 : s9.env 2 = B := hs6_e2
  have hs9_a0 : s9.arrEnv 0 = items := by simp [s9, s8, s7, hs6_a0]
  have hs9_a1 : s9.arrEnv 1 = keys := by simp [s9, s8, s7, hs6_a1]
  have hs9_a3 : s9.arrEnv 3 = rankArr := by simp [s9, s8, s7, hs6_a3]
  have hs9_a4 : s9.arrEnv 4 = offArr := by simp [s9, s8, s7, hs6_a4]
  have hs9_a5 : s9.arrEnv 5 = outItemsArr := by simp [s9, s8, s7]
  have hs9_a6 : s9.arrEnv 6 = outKeysArr := by simp [s9, s8]
  have hs9_a7 : s9.arrEnv 7 = outPermArr := by simp [s9]
  -- Shared scatter position expression
  let posE : WExpr :=
    .add (.load 4 (.add (.mul (.load 1 (.reg 8)) (.reg 2)) (.div (.reg 8) (.reg 1))))
      (.load 3 (.reg 8))
  have hPosEval : ∀ (st : PRAMState),
      st.env 1 = R → st.env 2 = B →
      st.arrEnv 1 = keys → st.arrEnv 3 = rankArr → st.arrEnv 4 = offArr →
      (∀ j, st.mem keys j = s.mem keys j) →
      (∀ j < m, st.mem rankArr j = s6.mem rankArr j) →
      (∀ j ≤ RB, st.mem offArr j = s6.mem offArr j) →
      ∀ i < m,
        posE.Fits w st.mem st.arrEnv (Function.update st.env 8 i) ∧
        posE.eval w st.mem st.arrEnv (Function.update st.env 8 i) =
          stablePos m (fun j ↦ s.mem keys j) i := by
    intro st he1 he2 ha1 ha3 ha4 hkm hrm hom i hi
    have hiFit : i < 2 ^ w := by omega
    have hkR : s.mem keys i < R := hkeysRange i hi
    have hbB : i / R < B := by have := Nat.div_le_div_right (le_of_lt hi) (c := R); omega
    have hqLe : s.mem keys i * B + i / R ≤ RB := by
      have h1 : (s.mem keys i + 1) * B ≤ R * B := Nat.mul_le_mul_right B hkR
      rw [add_mul, one_mul] at h1; omega
    have hqLt : s.mem keys i * B + i / R < RB := by
      have h1 : (s.mem keys i + 1) * B ≤ R * B := Nat.mul_le_mul_right B hkR
      rw [add_mul, one_mul] at h1; omega
    have hSP := hPosExact i hi
    have hSPlt : stablePos m (fun j ↦ s.mem keys j) i < m := stablePos_lt hi
    have hIdxF : (WExpr.add (.mul (.load 1 (.reg 8)) (.reg 2)) (.div (.reg 8) (.reg 1))).Fits
        w st.mem st.arrEnv (Function.update st.env 8 i) :=
      WExpr.fits_add
        (WExpr.fits_mul
          (WExpr.fits_load (WExpr.fits_reg (by simp [hiFit]))
            (by simp [ha1, hkm]; omega))
          (WExpr.fits_reg (by simp [he2]; omega))
          (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                Function.update_of_ne (by decide : (2 : ℕ) ≠ 8), ha1, hkm, he2]
            exact lt_of_le_of_lt (Nat.le_add_right _ (i / R)) (lt_trans hqLt hRBl)))
        (WExpr.fits_div (WExpr.fits_reg (by simp [hiFit]))
          (WExpr.fits_reg (by simp [he1]; omega))
          (by simp [he1]; omega))
        (by simp [ha1, hkm, he1, he2]; omega)
    have hEval : posE.eval w st.mem st.arrEnv (Function.update st.env 8 i) =
        stablePos m (fun j ↦ s.mem keys j) i := by
      simp only [posE, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
          WordBinOp.eval_mul, WordBinOp.eval_div, Function.update_self,
          Function.update_of_ne (by decide : (1 : ℕ) ≠ 8),
          Function.update_of_ne (by decide : (2 : ℕ) ≠ 8), he1, he2, ha1, ha3, ha4, hkm, hrm i hi,
          hom _ hqLe]
      exact hSP
    refine ⟨WExpr.fits_add
      (WExpr.fits_load hIdxF (by
        simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
            WordBinOp.eval_mul, WordBinOp.eval_div, Function.update_self,
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 8),
            Function.update_of_ne (by decide : (2 : ℕ) ≠ 8), he1, he2, ha1, ha4, hkm, hom _ hqLe]
        omega))
      (WExpr.fits_load (WExpr.fits_reg (by simp [hiFit]))
        (by simp only [WExpr.eval_reg, Function.update_self, ha3, hrm i hi]; omega))
      (by
        simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
            WordBinOp.eval_mul, WordBinOp.eval_div, Function.update_self,
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 8),
            Function.update_of_ne (by decide : (2 : ℕ) ≠ 8), he1, he2, ha1, ha3, ha4, hkm, hrm i hi,
            hom _ hqLe]
        omega), hEval⟩
  have hPosReads : ∀ (st : PRAMState) (i : ℕ) (p : ArrId × ℕ), i < m →
      st.arrEnv 1 = keys → st.arrEnv 3 = rankArr → st.arrEnv 4 = offArr →
      posE.Reads w st.mem st.arrEnv (Function.update st.env 8 i) p →
      (p.1 = keys ∧ p.2 < m) ∨ AllocUnder s.scope s.nextArr p.1 := by
    intro st i p hi ha1 ha3 ha4 hr
    simp only [posE, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
        WExpr.eval_load, WExpr.eval_binop, Function.update_self, ha1, ha3, ha4, false_or,
        or_false] at hr
    rcases hr with (h | h) | h
    · left; cases h; exact ⟨rfl, hi⟩
    · right; cases h; exact hOffAlloc
    · right; cases h; exact hRankAlloc
  -- Scatter 1: outItems (arr 5)
  have hPos9 := hPosEval s9 hs9_e1 hs9_e2 hs9_a1 hs9_a3 hs9_a4
    (fun j ↦ (hs9_pres keys j hNeI.2.1.symm hNeK.2.1.symm hNeP.2.1.symm).trans (hs6_keys j))
    (fun j _ ↦ hs9_pres rankArr j hNeI.2.2.1.symm hNeK.2.2.1.symm hNeP.2.2.1.symm)
    (fun j _ ↦ hs9_pres offArr j hNeI.2.2.2.symm hNeK.2.2.2.symm hNeP.2.2.2.symm)
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 8) (arrReg := 5)
      (countExpr := .reg 0) (condExpr := .const 1) (idxExpr := posE) (valExpr := .load 0 (.reg 8))
      (s := s9) (WExpr.fits_reg (by rw [hs9_e0]; omega))
      (fun i hi ↦ by
        have him : i < m := by simpa [hs9_e0] using hi
        refine ⟨by omega, WExpr.fits_const (by omega), fun _ ↦ ⟨(hPos9 i him).1,
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs9_a0,
                hs9_pres items i hNeI.1.symm hNeK.1.symm hNeP.1.symm, hs6_items]
                exact hitemsFit i him)⟩⟩)
      (fun i₁ hi₁ i₂ hi₂ _ _ hEq ↦ by
        have h1 : i₁ < m := by simpa [hs9_e0] using hi₁
        have h2 : i₂ < m := by simpa [hs9_e0] using hi₂
        rw [(hPos9 i₁ h1).2, (hPos9 i₂ h2).2] at hEq
        exact stablePos_injOn h1 h2 hEq) with
    ⟨mem10, hE10, hw10, ho10⟩
  let s10 : PRAMState := { s9 with mem := mem10 }
  have hs10_pres : ∀ aid j, aid ≠ outItemsArr → s10.mem aid j = s9.mem aid j := fun aid j hne ↦
    ho10 aid j (Or.inl (by rw [hs9_a5]; exact hne))
  -- Scatter 2: outKeys (arr 6)
  have hPos10 := hPosEval s10 hs9_e1 hs9_e2 hs9_a1 hs9_a3 hs9_a4
    (fun j ↦ (hs10_pres keys j hNeI.2.1.symm).trans
      ((hs9_pres keys j hNeI.2.1.symm hNeK.2.1.symm hNeP.2.1.symm).trans (hs6_keys j)))
    (fun j _ ↦ (hs10_pres rankArr j hNeI.2.2.1.symm).trans
      (hs9_pres rankArr j hNeI.2.2.1.symm hNeK.2.2.1.symm hNeP.2.2.1.symm))
    (fun j _ ↦ (hs10_pres offArr j hNeI.2.2.2.symm).trans
      (hs9_pres offArr j hNeI.2.2.2.symm hNeK.2.2.2.symm hNeP.2.2.2.symm))
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 8) (arrReg := 6)
      (countExpr := .reg 0) (condExpr := .const 1) (idxExpr := posE) (valExpr := .load 1 (.reg 8))
      (s := s10) (WExpr.fits_reg (by rw [show s10.env 0 = m from hs9_e0]; omega))
      (fun i hi ↦ by
        have him : i < m := by simpa [s10, hs9_e0] using hi
        refine ⟨by omega, WExpr.fits_const (by omega), fun _ ↦ ⟨(hPos10 i him).1,
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self,
                show s10.arrEnv 1 = keys from hs9_a1, hs10_pres keys i hNeI.2.1.symm,
                hs9_pres keys i hNeI.2.1.symm hNeK.2.1.symm hNeP.2.1.symm, hs6_keys]
                have := hkeysRange i him; omega)⟩⟩)
      (fun i₁ hi₁ i₂ hi₂ _ _ hEq ↦ by
        have h1 : i₁ < m := by simpa [s10, hs9_e0] using hi₁
        have h2 : i₂ < m := by simpa [s10, hs9_e0] using hi₂
        rw [(hPos10 i₁ h1).2, (hPos10 i₂ h2).2] at hEq
        exact stablePos_injOn h1 h2 hEq) with
    ⟨mem11, hE11, hw11, ho11⟩
  let s11 : PRAMState := { s10 with mem := mem11 }
  have hs11_pres : ∀ aid j, aid ≠ outKeysArr → s11.mem aid j = s10.mem aid j := fun aid j hne ↦
    ho11 aid j (Or.inl (by rw [show s10.arrEnv 6 = outKeysArr from hs9_a6]; exact hne))
  -- Scatter 3: outPerm (arr 7)
  have hPos11 := hPosEval s11 hs9_e1 hs9_e2 hs9_a1 hs9_a3 hs9_a4
    (fun j ↦ (hs11_pres keys j hNeK.2.1.symm).trans ((hs10_pres keys j hNeI.2.1.symm).trans
      ((hs9_pres keys j hNeI.2.1.symm hNeK.2.1.symm hNeP.2.1.symm).trans (hs6_keys j))))
    (fun j _ ↦ (hs11_pres rankArr j hNeK.2.2.1.symm).trans
      ((hs10_pres rankArr j hNeI.2.2.1.symm).trans
        (hs9_pres rankArr j hNeI.2.2.1.symm hNeK.2.2.1.symm hNeP.2.2.1.symm)))
    (fun j _ ↦ (hs11_pres offArr j hNeK.2.2.2.symm).trans
      ((hs10_pres offArr j hNeI.2.2.2.symm).trans
        (hs9_pres offArr j hNeI.2.2.2.symm hNeK.2.2.2.symm hNeP.2.2.2.symm)))
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 8) (arrReg := 7)
      (countExpr := .reg 0) (condExpr := .const 1) (idxExpr := posE) (valExpr := .reg 8)
      (s := s11) (WExpr.fits_reg (by rw [show s11.env 0 = m from hs9_e0]; omega))
      (fun i hi ↦ by
        have him : i < m := by simpa [s11, s10, hs9_e0] using hi
        exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
          ⟨(hPos11 i him).1, WExpr.fits_reg (by simp; omega)⟩⟩)
      (fun i₁ hi₁ i₂ hi₂ _ _ hEq ↦ by
        have h1 : i₁ < m := by simpa [s11, s10, hs9_e0] using hi₁
        have h2 : i₂ < m := by simpa [s11, s10, hs9_e0] using hi₂
        rw [(hPos11 i₁ h1).2, (hPos11 i₂ h2).2] at hEq
        exact stablePos_injOn h1 h2 hEq) with
    ⟨mem12, hE12, hw12, ho12⟩
  let s12 : PRAMState := { s11 with mem := mem12 }
  let s13 : PRAMState := s12.setArr 0 (s12.arrEnv 5)
  let s14 : PRAMState := s13.setArr 1 (s13.arrEnv 6)
  let s15 : PRAMState := s14.setArr 2 (s14.arrEnv 7)
  have hE13 : Eval .crew w (.copyArrReg 0 5) s12 s13 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 5 s12
  have hE14 : Eval .crew w (.copyArrReg 1 6) s13 s14 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 1 6 s13
  have hE15 : Eval .crew w (.copyArrReg 2 7) s14 s15 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 2 7 s14
  have hFull := Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hEvalPar
    (Eval.seq hCall6 (Eval.seq hE7 (Eval.seq hE8 (Eval.seq hE9 (Eval.seq hE10
      (Eval.seq hE11 (Eval.seq hE12 (Eval.seq hE13 (Eval.seq hE14 hE15)))))))))))))
  have hs15_a0 : s15.arrEnv 0 = outItemsArr := by
    simp [s15, s14, s13, s12, s11, s10, hs9_a5]
  have hs15_a1 : s15.arrEnv 1 = outKeysArr := by
    simp [s15, s14, s13, s12, s11, s10, hs9_a6]
  have hs15_a2 : s15.arrEnv 2 = outPermArr := by
    simp [s15, s14, s13, s12, s11, s10, hs9_a7]
  have hScatP : ∀ i < m,
      s15.mem outPermArr (stablePos m (fun j ↦ s.mem keys j) i) = i := fun i hi ↦ by
    have hw := hw12 i (by simpa [s11, s10, hs9_e0] using hi) (by simp)
    rw [show s11.arrEnv 7 = outPermArr from hs9_a7, (hPos11 i hi).2] at hw
    change mem12 outPermArr (stablePos m (fun j ↦ s.mem keys j) i) = i
    simpa using hw
  have hScatI : ∀ i < m,
      s15.mem outItemsArr (stablePos m (fun j ↦ s.mem keys j) i) = s.mem items i := fun i hi ↦ by
    change mem12 outItemsArr _ = _
    rw [ho12 outItemsArr _ (Or.inl (by
        rw [show s11.arrEnv 7 = outPermArr from hs9_a7]; exact hIPne.symm)),
      hs11_pres outItemsArr _ hIKne.symm]
    have hw := hw10 i (by simpa [hs9_e0] using hi) (by simp)
    rw [hs9_a5, (hPos9 i hi).2] at hw
    simpa [s10, hs9_a0, hs9_pres items i hNeI.1.symm hNeK.1.symm hNeP.1.symm, hs6_items] using hw
  have hScatK : ∀ i < m,
      s15.mem outKeysArr (stablePos m (fun j ↦ s.mem keys j) i) = s.mem keys i := fun i hi ↦ by
    change mem12 outKeysArr _ = _
    rw [ho12 outKeysArr _ (Or.inl (by
        rw [show s11.arrEnv 7 = outPermArr from hs9_a7]; exact hKPne.symm))]
    have hw := hw11 i (by simpa [s10, hs9_e0] using hi) (by simp)
    rw [show s10.arrEnv 6 = outKeysArr from hs9_a6, (hPos10 i hi).2] at hw
    simpa [s11, show s10.arrEnv 1 = keys from hs9_a1, hs10_pres keys i hNeI.2.1.symm,
        hs9_pres keys i hNeI.2.1.symm hNeK.2.1.symm hNeP.2.1.symm, hs6_keys] using hw
  have hPerm : IsStableSortPerm m (fun j ↦ s.mem keys j) (fun p ↦ s15.mem outPermArr p) :=
    isStableSortPerm_of_scatter hScatP
  have hSumBL : ∑ b ∈ Finset.range B, blockLen b = m :=
    sum_block_lens hRpos (le_of_lt (by rw [mul_comm]; exact hmLtRB))
  have hWparBound : Wpar ≤ 2 + 15 * B + 42 * m := by
    have hs : ∑ b ∈ Finset.range B, (15 + 42 * blockLen b) = 15 * B + 42 * m := by
      rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range,
        mul_comm, ← Finset.mul_sum, hSumBL]
    simp only [WExpr.cost_reg] at hWpar; rw [hs] at hWpar; omega
  have hDparBound : Dpar ≤ 17 + 42 * R := by
    have hsup : (Finset.range B).sup (fun b ↦ 15 + 42 * blockLen b) ≤ 15 + 42 * R :=
      Finset.sup_le fun b _ ↦ by
        have : blockLen b ≤ R := by dsimp [blockLen]; rw [add_mul, one_mul]; omega
        omega
    simp at hDpar; omega
  have hClogRB : Nat.clog 2 RB ≤ R + Nat.clog 2 m + 1 :=
    le_trans (Nat.clog_mono_right 2 hRBle) (clog_add_le m R hRpos)
  refine ⟨s15, _, _, _, _, hFull, rfl,
    by change s.nextArr < s.nextArr + 1 + 1 + 1 + 1 + 1 + 1 + 1; omega,
    hs15_a0 ▸ hOutIAlloc, hs15_a1 ▸ hOutKAlloc, hs15_a2 ▸ hOutPAlloc, ?_, ?_,
    hs15_a2 ▸ hPerm, ?_, ?_, ?_, ?_⟩
  · intro aid j hT
    rcases hT with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
    · exact False.elim h1
    · exact False.elim h2
    · have h' : aid = histArr := h3.1; rw [h']; exact hHistAlloc
    · have h' : aid = rankArr := h4.1; rw [h']; exact hRankAlloc
    · rcases hTpar (aid, j) h5 with ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩
      · have h' : aid = rankArr := h; rw [h']; exact hRankAlloc
      · have h' : aid = histArr := h; rw [h']; exact hHistAlloc
    · exact hTPs aid j h6
    · have h' : aid = outItemsArr := h7.1; rw [h']; exact hOutIAlloc
    · have h' : aid = outKeysArr := h8.1; rw [h']; exact hOutKAlloc
    · have h' : aid = outPermArr := h9.1; rw [h']; exact hOutPAlloc
    · have h' : aid = outItemsArr := h10.1.trans hs9_a5; rw [h']; exact hOutIAlloc
    · have h' : aid = outKeysArr := h11.1.trans hs9_a6; rw [h']; exact hOutKAlloc
    · have h' : aid = outPermArr := h12.1.trans hs9_a7; rw [h']; exact hOutPAlloc
    · exact False.elim h13
    · exact False.elim h14
    · exact False.elim h15
  · intro aid j hR
    rcases hR with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
    · exact False.elim h1
    · exact False.elim h2
    · rcases h3 with hr | ⟨_, _, hr⟩ <;> simp at hr
    · rcases h4 with hr | ⟨_, _, hr⟩ <;> simp at hr
    · rcases hRpar (aid, j) h5 with hr | ⟨_, _, ⟨h, _, hlt⟩ | ⟨h, _⟩⟩
      · simp at hr
      · right; left; exact ⟨h, lt_of_lt_of_le hlt (min_le_left _ _)⟩
      · right; right; have h' : aid = histArr := h; rw [h']; exact hHistAlloc
    · rcases h6 with ⟨e, he, hr⟩ | hrp
      · simp only [List.mem_singleton] at he; subst he; simp at hr
      · rcases hRP aid j hrp with ⟨ha, _⟩ | hAu
        · right; right; rw [ha]; exact hHistAlloc
        · right; right; exact AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1 + 1 + 1; omega)
            (AllocUnder.of_child hAu)
    · rcases h7 with hr | ⟨_, _, hr⟩ <;> simp at hr
    · rcases h8 with hr | ⟨_, _, hr⟩ <;> simp at hr
    · rcases h9 with hr | ⟨_, _, hr⟩ <;> simp at hr
    · rcases h10 with hr | ⟨i, hi, hc | ⟨_, hri | hv⟩⟩
      · simp at hr
      · simp at hc
      · have him : i < m := by simpa [hs9_e0] using hi
        rcases hPosReads s9 i (aid, j) him hs9_a1 hs9_a3 hs9_a4 hri with h | h
        · right; left; exact h
        · right; right; exact h
      · have him : i < m := by simpa [hs9_e0] using hi
        simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.eval_reg, Function.update_self,
            hs9_a0] at hv
        rcases hv with hf | hEq
        · exact False.elim hf
        · left; cases hEq; exact ⟨rfl, him⟩
    · rcases h11 with hr | ⟨i, hi, hc | ⟨_, hri | hv⟩⟩
      · simp at hr
      · simp at hc
      · have him : i < m := by simpa [s10, hs9_e0] using hi
        rcases hPosReads s10 i (aid, j) him hs9_a1 hs9_a3 hs9_a4 hri with h | h
        · right; left; exact h
        · right; right; exact h
      · have him : i < m := by simpa [s10, hs9_e0] using hi
        simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.eval_reg, Function.update_self,
            show s10.arrEnv 1 = keys from hs9_a1] at hv
        rcases hv with hf | hEq
        · exact False.elim hf
        · right; left; cases hEq; exact ⟨rfl, him⟩
    · rcases h12 with hr | ⟨i, hi, hc | ⟨_, hri | hv⟩⟩
      · simp at hr
      · simp at hc
      · have him : i < m := by simpa [s11, s10, hs9_e0] using hi
        rcases hPosReads s11 i (aid, j) him hs9_a1 hs9_a3 hs9_a4 hri with h | h
        · right; left; exact h
        · right; right; exact h
      · simp at hv
    · exact False.elim h13
    · exact False.elim h14
    · exact False.elim h15
  · intro p hp
    rw [hs15_a0, hs15_a2]
    set i := s15.mem outPermArr p
    have him : i < m := hPerm.1 p hp
    have hsp : stablePos m (fun j ↦ s.mem keys j) i = p := by
      have hpEq : s15.mem outPermArr (stablePos m (fun j ↦ s.mem keys j) i) = i := hScatP i him
      rcases hPerm.2.1 i him with ⟨p', hp'm, hp'Eq⟩
      have hInj : ∀ a < m, ∀ b < m, s15.mem outPermArr a = s15.mem outPermArr b → a = b := by
        intro a ha b hb hEq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hst := hPerm.2.2.2 a b hlt hb (by dsimp only; rw [hEq])
          dsimp only at hst; omega
        · have hst := hPerm.2.2.2 b a hgt ha (by dsimp only; rw [hEq])
          dsimp only at hst; omega
      exact hInj _ (stablePos_lt him) _ hp hpEq
    rw [← hsp]; exact hScatI i him
  · intro p hp
    rw [hs15_a1, hs15_a2]
    set i := s15.mem outPermArr p
    have him : i < m := hPerm.1 p hp
    have hsp : stablePos m (fun j ↦ s.mem keys j) i = p := by
      have hpEq : s15.mem outPermArr (stablePos m (fun j ↦ s.mem keys j) i) = i := hScatP i him
      have hInj : ∀ a < m, ∀ b < m, s15.mem outPermArr a = s15.mem outPermArr b → a = b := by
        intro a ha b hb hEq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hst := hPerm.2.2.2 a b hlt hb (by dsimp only; rw [hEq])
          dsimp only at hst; omega
        · have hst := hPerm.2.2.2 b a hgt ha (by dsimp only; rw [hEq])
          dsimp only at hst; omega
      exact hInj _ (stablePos_lt him) _ hp hpEq
    rw [← hsp]; exact hScatK i him
  · have hL3 : (WExpr.reg 3).eval w s2.mem s2.arrEnv s2.env = RB := hs2_e3
    have hL0a : (WExpr.reg 0).eval w s3.mem s3.arrEnv s3.env = m := hs2_e0
    have hL0b : (WExpr.reg 0).eval w s6.mem s6.arrEnv s6.env = m := hs6_e0
    have hL0c : (WExpr.reg 0).eval w s7.mem s7.arrEnv s7.env = m := hs6_e0
    have hL0d : (WExpr.reg 0).eval w s8.mem s8.arrEnv s8.env = m := hs6_e0
    have hL0e : (WExpr.reg 0).eval w s9.mem s9.arrEnv s9.env = m := hs9_e0
    have hL0f : (WExpr.reg 0).eval w s10.mem s10.arrEnv s10.env = m := hs9_e0
    have hL0g : (WExpr.reg 0).eval w s11.mem s11.arrEnv s11.env = m := hs9_e0
    have hcostPos : posE.cost = 12 := rfl
    have hWP' : WP ≤ 360 * (RB + 1) := by simpa [hCal0_e0] using hWP
    rw [hL3, hL0a, hL0b, hL0c, hL0d, hL0e, hL0f, hL0g, hcostPos]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load]
    exact smallRange_work_arith hBle hRBle hWparBound hWP'
  · have hcostPos : posE.cost = 12 := rfl
    have hDP' : DP ≤ 160 * (Nat.clog 2 RB + 1) := by simpa [hCal0_e0] using hDP
    rw [hcostPos]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load]
    exact smallRange_depth_arith hDparBound hDP' hClogRB

end Papers.arxiv_2608_08296
