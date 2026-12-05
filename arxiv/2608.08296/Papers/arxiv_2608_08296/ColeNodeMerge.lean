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


public import Papers.arxiv_2608_08296.ColeScatter
import Mathlib.Tactic.IntervalCases

/-!
# Constant-Depth Single-Node CREW Merge for Cole's Parallel Merge Sort

This module implements `coleNodeMergeProg`, the 5-step `O(1)`-depth, `O(|A_new| + |B_new| + 1)`-work
CREW PRAM subroutine executed at every active node `(i, u)` during stage `t` of Cole's (1988)
pipelined parallel merge sort.

## Main definitions

- `coleNodeMergeProg`: complete 5-step `O(1)`-depth CREW node merge updating `L_next`, `rA_next`,
  and (when `szSupCur > 0`) `rSup_next`.

## Main results

- `eval_coleNodeMergeProg`: exact CREW specification of `coleNodeMergeProg`.
-/

public section

namespace Papers.arxiv_2608_08296

/-- Phase A of `coleNodeMergeProg` (Steps 1–3): materialize contiguous `A_new` (arr 7) and `B_new`
(arr 8), compute cross-ranks `rANew` (arr 9) and `rBNew` (arr 10) for `L_old`, and invert them to
`qA` (arr 11) and `qB` (arr 12). -/
private def coleNodeMergePhaseA : PRAMProg :=
  -- Step 1: materialize contiguous A_new (arr 7) and B_new (arr 8)
  .seq (.allocFill 7 10 (.reg 3)
    (.load 1 (.add (.reg 5) (.add (.mul (.reg 7) (.reg 10)) (.sub (.reg 7) (.const 1)))))) <|
  .seq (.allocFill 8 10 (.reg 3)
    (.load 1 (.add (.reg 6) (.add (.mul (.reg 7) (.reg 10)) (.sub (.reg 7) (.const 1)))))) <|
  -- Step 2: allocate rANew (arr 9), rBNew (arr 10) and call coleRankOldProg
  .seq (.allocFill 9 10 (.reg 1) (.const 0)) <|
  .seq (.allocFill 10 10 (.reg 1) (.const 0)) <|
  .seq (.call [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6]
    [0, 1, 2, 3, 7, 8, 9, 10] [] [] coleRankOldProg) <|
  -- Step 3: allocate qA (arr 11), qB (arr 12) and call coleInvertRankProg twice
  .seq (.allocFill 11 10 (.reg 3) (.const 0)) <|
  .seq (.allocFill 12 10 (.reg 3) (.const 0)) <|
  .seq (.call [.reg 1, .reg 3] [9, 11] [] [] coleInvertRankProg) <|
  .call [.reg 1, .reg 3] [10, 12] [] [] coleInvertRankProg

/-- Phase B of `coleNodeMergeProg` (Steps 4–5): scatter `A_new` and `B_new` into `L_next` (arr 4)
and `rA_next` (arr 5), and populate `rSup_next` (arr 6) for `p < szSupCur`. -/
private def coleNodeMergePhaseB : PRAMProg :=
  -- Step 4: scatter A_new (isB = 0) and B_new (isB = 1) into L_next (4) & rA_next (5)
  .seq (.call [.reg 0, .reg 1, .reg 3, .reg 8, .const 0]
    [0, 7, 8, 11, 10, 4, 5] [] [] coleScatterHalfProg) <|
  .seq (.call [.reg 0, .reg 1, .reg 3, .reg 8, .const 1]
    [0, 8, 7, 12, 9, 4, 5] [] [] coleScatterHalfProg) <|
  -- Step 5: write rSup_next[baseCur + p] := (rANew[4*p+3] + rBNew[4*p+3]) / 4
  .parWrite 10 (.reg 9) (.const 1) 6 (.add (.reg 8) (.reg 10))
    (.div (.add (.load 9 (.add (.mul (.const 4) (.reg 10)) (.const 3)))
                (.load 10 (.add (.mul (.const 4) (.reg 10)) (.const 3)))) (.const 4))

/-- Complete 5-step `O(1)`-depth CREW single-node merge subroutine for an active node `(i, u)`
at stage `t` (`1 ≤ i ≤ h`, `2 * i < t ≤ 3 * i`).
Inputs: `k = reg 0`, `szOld = reg 1`, `szAOld = reg 2`, `szANew = reg 3`, `baseOld = reg 4`,
`baseChildA = reg 5`, `baseChildB = reg 6`, `childStride = reg 7`, `baseCur = reg 8`,
`szSupCur = reg 9` (`0` if `i = h ∨ t ≤ 2 * i + 2`, else `szOld / 4`).
Arrays: `0 = keys`, `1 = L_prev`, `2 = rA_prev`, `3 = rSup_prev`,
`4 = L_next` (out), `5 = rA_next` (out), `6 = rSup_next` (out). -/
def coleNodeMergeProg : PRAMProg :=
  .seq coleNodeMergePhaseA coleNodeMergePhaseB

private theorem coleNodeMergeA_work_arith {szANew szOld WRO WIA WIB c1 : ℕ}
    (hc1 : c1 ≤ 15)
    (hWRO : WRO ≤ 620 * (szOld + 1)) (hWIA : WIA ≤ 110 * (szOld + 1))
    (hWIB : WIB ≤ 110 * (szOld + 1)) :
    1 + max 1 szANew * (c1 + 1) +
      (1 + max 1 szANew * (c1 + 1) +
        (1 + max 1 szOld * (1 + 1) +
          (1 + max 1 szOld * (1 + 1) +
            (1 + 7 + WRO +
              (1 + max 1 szANew * (1 + 1) +
                (1 + max 1 szANew * (1 + 1) +
                  (1 + 2 + WIA + (1 + 2 + WIB)))))))) ≤
      1000 * (szANew + szOld + 1) := by
  have hm : max 1 szANew * (c1 + 1) ≤ max 1 szANew * 16 := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem coleNodeMergeA_depth_arith {DRO DIA DIB c1 : ℕ}
    (hc1 : c1 ≤ 15) (hDRO : DRO ≤ 620) (hDIA : DIA ≤ 110) (hDIB : DIB ≤ 110) :
    1 + c1 + 1 +
      (1 + c1 + 1 +
        (1 + 1 + 1 +
          (1 + 1 + 1 +
            (1 + 1 + DRO +
              (1 + 1 + 1 +
                (1 + 1 + 1 +
                  (1 + 1 + DIA + (1 + 1 + DIB)))))))) ≤
      1000 := by
  omega

private theorem coleNodeMergeB_work_arith {szANew szOld szSup WSA WSB c12 : ℕ}
    (hSup : szSup = 0 ∨ 4 * szSup = szOld) (hc12 : c12 ≤ 25)
    (hWSA : WSA ≤ 340 * (szANew + 1)) (hWSB : WSB ≤ 340 * (szANew + 1)) :
    1 + 5 + WSA + (1 + 5 + WSB + (1 + max 1 szSup * c12)) ≤
      800 * (szANew + szOld + 1) := by
  have hm : max 1 szSup * c12 ≤ max 1 szSup * 25 := Nat.mul_le_mul_left _ hc12
  omega

private theorem coleNodeMergeB_depth_arith {DSA DSB d12 : ℕ}
    (hd12 : d12 ≤ 25) (hDSA : DSA ≤ 340) (hDSB : DSB ≤ 340) :
    1 + 1 + DSA + (1 + 1 + DSB + d12) ≤ 800 := by
  omega

private theorem eval_coleNodeMergePhaseA {w : ℕ} {s : PRAMState}
    {Lold Aold Bold childA childB : List ℕ}
    (hw : 4 ≤ w)
    (hk : s.env 0 < 2 ^ w)
    (hLenOld : s.env 1 = Lold.length)
    (hLenAO : s.env 2 = Aold.length) (hLenBO : s.env 2 = Bold.length)
    (hStridePos : 1 ≤ s.env 7) (hStrideLe : s.env 7 ≤ 4)
    (hLenAN : s.env 3 = childA.length / s.env 7)
    (hLenBN : s.env 3 = childB.length / s.env 7)
    (hBaseOld : s.env 4 + Lold.length < 2 ^ w)
    (hBaseCA : s.env 5 + childA.length < 2 ^ w)
    (hBaseCB : s.env 6 + childB.length < 2 ^ w)
    (hAoldLeCh : Aold.length ≤ childA.length)
    (hBoldLeCh : Bold.length ≤ childB.length)
    (hFitOld : Lold.length + 2 < 2 ^ w)
    (hFitAN : s.env 3 + 2 < 2 ^ w)
    (hInputsNotAlloc : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hkeysFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w)
    (hLoldMem : ∀ q (hq : q < Lold.length), s.mem (s.arrEnv 1) (s.env 4 + q) = Lold[q]'hq)
    (hLoldFit : ∀ q (hq : q < Lold.length), Lold[q]'hq < 2 ^ w)
    (hChAMem : ∀ j (hj : j < childA.length), s.mem (s.arrEnv 1) (s.env 5 + j) = childA[j]'hj)
    (hChAFit : ∀ j (hj : j < childA.length), childA[j]'hj < 2 ^ w)
    (hChBMem : ∀ j (hj : j < childB.length), s.mem (s.arrEnv 1) (s.env 6 + j) = childB[j]'hj)
    (hChBFit : ∀ j (hj : j < childB.length), childB[j]'hj < 2 ^ w)
    (hrAMem : ∀ q (hq : q < Lold.length),
      s.mem (s.arrEnv 2) (s.env 4 + q) =
        rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Aold (Lold[q]'hq))
    (hLoldEq : Lold = coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Aold Bold)
    (hAoldPw : Aold.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hBoldPw : Bold.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hDisjOld : ∀ x ∈ Aold, x ∉ Bold)
    (hChAPw : childA.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hChBPw : childB.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hCovA : GoodCover (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Aold (coleSample (s.env 7) childA))
    (hCovB : GoodCover (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Bold (coleSample (s.env 7) childB))
    (hrSupA : ∀ a (ha : a < Aold.length),
      s.mem (s.arrEnv 3) (s.env 5 + a) =
        rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) (coleSample (s.env 7) childA) (Aold[a]'ha))
    (hrSupB : ∀ b (hb : b < Bold.length),
      s.mem (s.arrEnv 3) (s.env 6 + b) =
        rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) (coleSample (s.env 7) childB) (Bold[b]'hb)) :
    ∃ (s' : PRAMState) (W D : ℕ) (R T : ArrId × ℕ → Prop),
      Eval .crew w coleNodeMergePhaseA s s' W D R T ∧
      s'.env = s.env ∧ s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      (∀ r ≤ 6, s'.arrEnv r = s.arrEnv r) ∧
      (∀ r ∈ [7, 8, 9, 10, 11, 12], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid idx = s.mem aid idx) ∧
      (∀ j (hj : j < (coleSample (s.env 7) childA).length),
        s'.mem (s'.arrEnv 7) j = (coleSample (s.env 7) childA)[j]'hj) ∧
      (∀ j (hj : j < (coleSample (s.env 7) childB).length),
        s'.mem (s'.arrEnv 8) j = (coleSample (s.env 7) childB)[j]'hj) ∧
      (∀ q (hq : q < Lold.length),
        s'.mem (s'.arrEnv 9) q =
          rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
            (coleSample (s.env 7) childA) (Lold[q]'hq)) ∧
      (∀ q (hq : q < Lold.length),
        s'.mem (s'.arrEnv 10) q =
          rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
            (coleSample (s.env 7) childB) (Lold[q]'hq)) ∧
      (∀ j (_ : j < (coleSample (s.env 7) childA).length),
        let q := s'.mem (s'.arrEnv 11) j
        (∃ hq : q ≤ Lold.length,
          (if h0 : 0 < q then
            rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
              (coleSample (s.env 7) childA) (Lold[q - 1]'(by omega))
          else 0) ≤ j) ∧
        j < if hlt : q < Lold.length then
            rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
              (coleSample (s.env 7) childA) (Lold[q]'hlt)
          else (coleSample (s.env 7) childA).length) ∧
      (∀ j (_ : j < (coleSample (s.env 7) childB).length),
        let q := s'.mem (s'.arrEnv 12) j
        (∃ hq : q ≤ Lold.length,
          (if h0 : 0 < q then
            rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
              (coleSample (s.env 7) childB) (Lold[q - 1]'(by omega))
          else 0) ≤ j) ∧
        j < if hlt : q < Lold.length then
            rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
              (coleSample (s.env 7) childB) (Lold[q]'hlt)
          else (coleSample (s.env 7) childB).length) ∧
      (∀ p, T p → AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ p.2 < s.env 0) ∨
        (p.1 = s.arrEnv 1 ∧
          ((s.env 4 ≤ p.2 ∧ p.2 < s.env 4 + Lold.length) ∨
           (s.env 5 ≤ p.2 ∧ p.2 < s.env 5 + childA.length) ∨
           (s.env 6 ≤ p.2 ∧ p.2 < s.env 6 + childB.length))) ∨
        (p.1 = s.arrEnv 2 ∧ s.env 4 ≤ p.2 ∧ p.2 < s.env 4 + Lold.length) ∨
        (p.1 = s.arrEnv 3 ∧
          ((s.env 5 ≤ p.2 ∧ p.2 < s.env 5 + Aold.length) ∨
           (s.env 6 ≤ p.2 ∧ p.2 < s.env 6 + Bold.length))) ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      W ≤ 1000 * (s.env 3 + Lold.length + 1) ∧ D ≤ 1000 := by
  set k := s.env 0
  set szOld := s.env 1
  set szANew := s.env 3
  set c := s.env 7
  set keys := s.arrEnv 0
  set lt := coleLt k (s.mem keys)
  set Anew := coleSample c childA
  set Bnew := coleSample c childB
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hAnewLen : Anew.length = szANew := (length_coleSample hStridePos childA).trans hLenAN.symm
  have hBnewLen : Bnew.length = szANew := (length_coleSample hStridePos childB).trans hLenBN.symm
  have hAnewPw : Anew.Pairwise (fun a b ↦ lt a b = true) :=
    pairwise_coleSample lt hStridePos hChAPw
  have hBnewPw : Bnew.Pairwise (fun a b ↦ lt a b = true) :=
    pairwise_coleSample lt hStridePos hChBPw
  have hLoldPw : Lold.Pairwise (fun a b ↦ lt a b = true) :=
    hLoldEq ▸ pairwise_coleMerge lt (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _)
      hAoldPw hBoldPw hDisjOld
  have hSubAold : ∀ a ∈ Aold, a ∈ Lold := fun a ha ↦
    hLoldEq ▸ (coleMerge_perm lt Aold Bold).mem_iff.mpr (List.mem_append_left _ ha)
  have hSubBold : ∀ b ∈ Bold, b ∈ Lold := fun b hb ↦
    hLoldEq ▸ (coleMerge_perm lt Aold Bold).mem_iff.mpr (List.mem_append_right _ hb)
  have hIdxChA : ∀ j < szANew, c * j + (c - 1) < childA.length := fun j hj ↦ by
    have h1 : (j + 1) * c ≤ childA.length :=
      (Nat.le_div_iff_mul_le (by omega : 0 < c)).mp (by omega)
    rw [add_mul, one_mul, mul_comm] at h1; omega
  have hIdxChB : ∀ j < szANew, c * j + (c - 1) < childB.length := fun j hj ↦ by
    have h1 : (j + 1) * c ≤ childB.length :=
      (Nat.le_div_iff_mul_le (by omega : 0 < c)).mp (by omega)
    rw [add_mul, one_mul, mul_comm] at h1; omega
  have hAnewGet : ∀ j (hj : j < Anew.length),
      Anew[j]'hj = childA[c * j + (c - 1)]'(hIdxChA j (by omega)) := fun j hj ↦
    getElem_coleSample hStridePos childA hj
  have hBnewGet : ∀ j (hj : j < Bnew.length),
      Bnew[j]'hj = childB[c * j + (c - 1)]'(hIdxChB j (by omega)) := fun j hj ↦
    getElem_coleSample hStridePos childB hj
  have hAnewFit : ∀ j (hj : j < Anew.length), Anew[j]'hj < 2 ^ w := fun j hj ↦ by
    rw [hAnewGet j hj]; exact hChAFit _ _
  have hBnewFit : ∀ j (hj : j < Bnew.length), Bnew[j]'hj < 2 ^ w := fun j hj ↦ by
    rw [hBnewGet j hj]; exact hChBFit _ _
  have hNeFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ∀ d : ℕ,
      (s.nextArr + d) :: s.scope ≠ s.arrEnv r := fun r hr d ↦
    (AllocUnder.ne_of_not (hInputsNotAlloc r hr)
      (AllocUnder.mono (Nat.le_add_right s.nextArr d) (AllocUnder.self s.scope _))).symm
  have hNeIdx : ∀ d₁ d₂ : ℕ, d₁ ≠ d₂ →
      (s.nextArr + d₁) :: s.scope ≠ (s.nextArr + d₂) :: s.scope := fun d₁ d₂ hne hEq ↦ by
    have := congrArg List.head? hEq; simp at this; omega
  have hAllocD : ∀ d : ℕ, AllocUnder s.scope s.nextArr ((s.nextArr + d) :: s.scope) := fun d ↦
    AllocUnder.mono (Nat.le_add_right s.nextArr d) (AllocUnder.self s.scope _)
  -- Step 1a: allocFill A_new (arr 7)
  let aNewArr : ArrId := (s.nextArr + 0) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 7) (var := 10)
      (lenExpr := .reg 3)
      (initExpr := .load 1 (.add (.reg 5)
        (.add (.mul (.reg 7) (.reg 10)) (.sub (.reg 7) (.const 1)))))
      (s := s) (WExpr.fits_reg (by omega))
      (fun j hj ↦ by
        have hj' : j < szANew := by simpa using hj
        have hidx := hIdxChA j hj'
        have hmul : c * j ≤ c * j + (c - 1) := Nat.le_add_right _ _
        refine ⟨by omega, WExpr.fits_load (WExpr.fits_add
          (WExpr.fits_reg (by simp; omega))
          (WExpr.fits_add
            (WExpr.fits_mul (WExpr.fits_reg (by simp; omega)) (WExpr.fits_reg (by simp; omega))
              (by
                simp only [WExpr.eval_reg, Function.update_self,
                    Function.update_of_ne (by decide : (7 : ℕ) ≠ 10)]
                change c * j < 2 ^ w; omega))
            (WExpr.fits_sub (WExpr.fits_reg (by simp; omega)) (WExpr.fits_const (by omega)))
            (by
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul,
                  WordBinOp.eval_sub, Function.update_self,
                  Function.update_of_ne (by decide : (7 : ℕ) ≠ 10)]
              change c * j + (c - 1) < 2 ^ w; omega))
          (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                WordBinOp.eval_mul, WordBinOp.eval_sub, Function.update_self,
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 10),
                Function.update_of_ne (by decide : (7 : ℕ) ≠ 10)]
            change s.env 5 + (c * j + (c - 1)) < 2 ^ w; omega)) ?_⟩
        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
            WordBinOp.eval_mul, WordBinOp.eval_sub, Function.update_self,
            Function.update_of_ne (by decide : (5 : ℕ) ≠ 10),
            Function.update_of_ne (by decide : (7 : ℕ) ≠ 10)]
        rw [hChAMem _ hidx]; exact hChAFit _ hidx) with
    ⟨mem1, hE1, hw1, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 7 aNewArr, nextArr := s.nextArr + 1 }
  -- Step 1b: allocFill B_new (arr 8)
  let bNewArr : ArrId := (s.nextArr + 1) :: s.scope
  have hs1_pres : ∀ aid idx, aid ≠ aNewArr → s1.mem aid idx = s.mem aid idx := fun aid idx hne ↦
    ho1 aid idx (Or.inl hne)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 8) (var := 10)
      (lenExpr := .reg 3)
      (initExpr := .load 1 (.add (.reg 6)
        (.add (.mul (.reg 7) (.reg 10)) (.sub (.reg 7) (.const 1)))))
      (s := s1) (WExpr.fits_reg (by simp [s1]; omega))
      (fun j hj ↦ by
        have hj' : j < szANew := by simpa [s1] using hj
        have hidx := hIdxChB j hj'
        have hmul : c * j ≤ c * j + (c - 1) := Nat.le_add_right _ _
        refine ⟨by omega, WExpr.fits_load (WExpr.fits_add
          (WExpr.fits_reg (by simp [s1]; omega))
          (WExpr.fits_add
            (WExpr.fits_mul (WExpr.fits_reg (by simp [s1]; omega)) (WExpr.fits_reg (by simp; omega))
              (by
                simp only [WExpr.eval_reg, s1, Function.update_self,
                    Function.update_of_ne (by decide : (7 : ℕ) ≠ 10)]
                change c * j < 2 ^ w; omega))
            (WExpr.fits_sub (WExpr.fits_reg (by simp [s1]; omega)) (WExpr.fits_const (by omega)))
            (by
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul,
                  WordBinOp.eval_sub, s1, Function.update_self,
                  Function.update_of_ne (by decide : (7 : ℕ) ≠ 10)]
              change c * j + (c - 1) < 2 ^ w; omega))
          (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                WordBinOp.eval_mul, WordBinOp.eval_sub, s1, Function.update_self,
                Function.update_of_ne (by decide : (6 : ℕ) ≠ 10),
                Function.update_of_ne (by decide : (7 : ℕ) ≠ 10)]
            change s.env 6 + (c * j + (c - 1)) < 2 ^ w; omega)) ?_⟩
        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
            WordBinOp.eval_mul, WordBinOp.eval_sub, s1, Function.update_self,
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 7),
            Function.update_of_ne (by decide : (6 : ℕ) ≠ 10),
            Function.update_of_ne (by decide : (7 : ℕ) ≠ 10)]
        change s1.mem (s.arrEnv 1) _ < 2 ^ w
        rw [hs1_pres _ _ (hNeFresh 1 (by decide) 0).symm, hChBMem _ hidx]
        exact hChBFit _ hidx) with
    ⟨mem2, hE2, hw2, ho2⟩
  let s2 : PRAMState :=
    { s1 with
      mem := mem2
      arrEnv := Function.update s1.arrEnv 8 bNewArr
      nextArr := s1.nextArr + 1 }
  -- Step 2a: allocFill rANew (arr 9), rBNew (arr 10)
  let rANewArr : ArrId := (s.nextArr + 2) :: s.scope
  let rBNewArr : ArrId := (s.nextArr + 3) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 9) (var := 10)
      (lenExpr := .reg 1) (initExpr := .const 0) (s := s2)
      (WExpr.fits_reg (by simp [s2, s1]; omega))
      (fun j hj ↦ by
        have hjs : j < szOld := by simpa [s2, s1] using hj
        rw [hLenOld] at hjs
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem3, hE3, _, ho3⟩
  let s3 : PRAMState :=
    { s2 with
      mem := mem3
      arrEnv := Function.update s2.arrEnv 9 rANewArr
      nextArr := s2.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 10) (var := 10)
      (lenExpr := .reg 1) (initExpr := .const 0) (s := s3)
      (WExpr.fits_reg (by simp [s3, s2, s1]; omega))
      (fun j hj ↦ by
        have hjs : j < szOld := by simpa [s3, s2, s1] using hj
        rw [hLenOld] at hjs
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem4, hE4, _, ho4⟩
  let s4 : PRAMState :=
    { s3 with
      mem := mem4
      arrEnv := Function.update s3.arrEnv 10 rBNewArr
      nextArr := s3.nextArr + 1 }
  have hs4_pres : ∀ aid idx, aid ≠ aNewArr → aid ≠ bNewArr → aid ≠ rANewArr → aid ≠ rBNewArr →
      s4.mem aid idx = s.mem aid idx := fun aid idx h1 h2 h3 h4 ↦ by
    change mem4 aid idx = _
    rw [ho4 _ _ (Or.inl h4)]; change mem3 aid idx = _
    rw [ho3 _ _ (Or.inl h3)]; change mem2 aid idx = _
    rw [ho2 _ _ (Or.inl h2)]; exact hs1_pres aid idx h1
  have hs4_aNew : ∀ j (hj : j < Anew.length), s4.mem aNewArr j = Anew[j]'hj := fun j hj ↦ by
    change mem4 aNewArr j = _
    rw [ho4 _ _ (Or.inl (hNeIdx 0 3 (by decide)))]
    change mem3 aNewArr j = _
    rw [ho3 _ _ (Or.inl (hNeIdx 0 2 (by decide)))]
    change mem2 aNewArr j = _
    rw [ho2 _ _ (Or.inl (hNeIdx 0 1 (by decide)))]
    have hw := hw1 j (by simpa using (by omega : j < szANew))
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_add, WordBinOp.eval_mul, WordBinOp.eval_sub, Function.update_self,
        Function.update_of_ne (by decide : (5 : ℕ) ≠ 10),
        Function.update_of_ne (by decide : (7 : ℕ) ≠ 10)] at hw
    rw [hChAMem _ (hIdxChA j (by omega)), ← hAnewGet j hj] at hw
    exact hw
  have hs4_bNew : ∀ j (hj : j < Bnew.length), s4.mem bNewArr j = Bnew[j]'hj := fun j hj ↦ by
    change mem4 bNewArr j = _
    rw [ho4 _ _ (Or.inl (hNeIdx 1 3 (by decide)))]
    change mem3 bNewArr j = _
    rw [ho3 _ _ (Or.inl (hNeIdx 1 2 (by decide)))]
    have hw := hw2 j (by simpa [s1] using (by omega : j < szANew))
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_add, WordBinOp.eval_mul, WordBinOp.eval_sub, s1, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 7),
        Function.update_of_ne (by decide : (6 : ℕ) ≠ 10),
        Function.update_of_ne (by decide : (7 : ℕ) ≠ 10)] at hw
    change mem2 bNewArr j = _
    rw [show mem1 (s.arrEnv 1) _ = s.mem (s.arrEnv 1) _ from
      hs1_pres _ _ (hNeFresh 1 (by decide) 0).symm,
      hChBMem _ (hIdxChB j (by omega)), ← hBnewGet j hj] at hw
    exact hw
  -- Step 2b: call coleRankOldProg
  let argsRO : List WExpr := [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6]
  let cRO0 : PRAMState :=
    { mem := s4.mem
      env := fun i ↦ (argsRO.map (WExpr.eval w s4.mem s4.arrEnv s4.env)).getD i 0
      arrEnv := fun i ↦ s4.arrEnv ([0, 1, 2, 3, 7, 8, 9, 10].getD i 0)
      scope := s4.nextArr :: s4.scope
      nextArr := 0 }
  have hcRO_e : ∀ r < 7, cRO0.env r = s.env r := fun r hr ↦ by
    interval_cases r <;> simp [cRO0, argsRO, s4, s3, s2, s1]
  have hcRO_a : cRO0.arrEnv 0 = keys ∧ cRO0.arrEnv 1 = s.arrEnv 1 ∧ cRO0.arrEnv 2 = s.arrEnv 2 ∧
      cRO0.arrEnv 3 = s.arrEnv 3 ∧ cRO0.arrEnv 4 = aNewArr ∧ cRO0.arrEnv 5 = bNewArr ∧
      cRO0.arrEnv 6 = rANewArr ∧ cRO0.arrEnv 7 = rBNewArr := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [cRO0, s4, s3, s2, s1, keys]
  have hcRO_pres : ∀ r ∈ [0, 1, 2, 3], ∀ idx, cRO0.mem (s.arrEnv r) idx = s.mem (s.arrEnv r) idx :=
    fun r hr idx ↦
      have hr' : r ∈ [0, 1, 2, 3, 4, 5, 6] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl | rfl <;> simp
      hs4_pres (s.arrEnv r) idx (hNeFresh r hr' 0).symm (hNeFresh r hr' 1).symm
        (hNeFresh r hr' 2).symm (hNeFresh r hr' 3).symm
  have hcRO_keys : cRO0.mem keys = s.mem keys := funext (hcRO_pres 0 (by decide))
  rcases eval_coleRankOldProg (w := w) (s := cRO0) (Lold := Lold) (Aold := Aold) (Bold := Bold)
      (Anew := Anew) (Bnew := Bnew) hw
      (by rw [hcRO_e 0 (by omega)]; exact hk)
      (by rw [hcRO_e 1 (by omega)]; exact hLenOld)
      (by rw [hcRO_e 2 (by omega)]; exact hLenAO)
      (by rw [hcRO_e 2 (by omega)]; exact hLenBO)
      (by rw [hcRO_e 3 (by omega)]; exact hAnewLen.symm)
      (by rw [hcRO_e 3 (by omega)]; exact hBnewLen.symm)
      (by rw [hcRO_e 4 (by omega)]; exact hBaseOld)
      (by rw [hcRO_e 5 (by omega)]; omega)
      (by rw [hcRO_e 6 (by omega)]; omega)
      (by omega)
      (by
        rw [hcRO_a.1, hcRO_a.2.1, hcRO_a.2.2.1, hcRO_a.2.2.2.1, hcRO_a.2.2.2.2.1,
          hcRO_a.2.2.2.2.2.1, hcRO_a.2.2.2.2.2.2.1, hcRO_a.2.2.2.2.2.2.2]
        exact ⟨hNeIdx 2 3 (by decide),
          hNeFresh 0 (by decide) 2, hNeFresh 1 (by decide) 2, hNeFresh 2 (by decide) 2,
          hNeFresh 3 (by decide) 2, hNeIdx 2 0 (by decide), hNeIdx 2 1 (by decide),
          hNeFresh 0 (by decide) 3, hNeFresh 1 (by decide) 3, hNeFresh 2 (by decide) 3,
          hNeFresh 3 (by decide) 3, hNeIdx 3 0 (by decide), hNeIdx 3 1 (by decide)⟩)
      (by simpa [hcRO_e 0 (by omega), hcRO_a.1, hcRO_keys] using hkeysFit)
      (fun q hq ↦ by
        rw [hcRO_e 4 (by omega), hcRO_a.2.1, hcRO_pres 1 (by decide)]; exact hLoldMem q hq)
      hLoldFit
      (fun q hq ↦ by
        rw [hcRO_e 0 (by omega), hcRO_e 4 (by omega), hcRO_a.1, hcRO_a.2.2.1,
          hcRO_pres 2 (by decide), hcRO_keys]; exact hrAMem q hq)
      (by simpa [hcRO_e 0 (by omega), hcRO_a.1, hcRO_keys] using hLoldEq)
      (by simpa [hcRO_e 0 (by omega), hcRO_a.1, hcRO_keys] using hAoldPw)
      (by simpa [hcRO_e 0 (by omega), hcRO_a.1, hcRO_keys] using hBoldPw)
      hDisjOld
      (by simpa [hcRO_e 0 (by omega), hcRO_a.1, hcRO_keys] using hAnewPw)
      (by simpa [hcRO_e 0 (by omega), hcRO_a.1, hcRO_keys] using hBnewPw)
      (by simpa [hcRO_e 0 (by omega), hcRO_a.1, hcRO_keys] using hCovA)
      (by simpa [hcRO_e 0 (by omega), hcRO_a.1, hcRO_keys] using hCovB)
      (fun a ha ↦ by
        rw [hcRO_e 0 (by omega), hcRO_e 5 (by omega), hcRO_a.1, hcRO_a.2.2.2.1,
          hcRO_pres 3 (by decide), hcRO_keys]; exact hrSupA a ha)
      (fun b hb ↦ by
        rw [hcRO_e 0 (by omega), hcRO_e 6 (by omega), hcRO_a.1, hcRO_a.2.2.2.1,
          hcRO_pres 3 (by decide), hcRO_keys]; exact hrSupB b hb)
      (fun j hj ↦ by rw [hcRO_a.2.2.2.2.1]; exact hs4_aNew j hj) hAnewFit
      (fun j hj ↦ by rw [hcRO_a.2.2.2.2.2.1]; exact hs4_bNew j hj) hBnewFit with
    ⟨mem5, WRO, DRO, RRO, TRO, hEvalRO, hRO_A, hRO_B, hRO_unch, hTRO, hRRO, hWRO, hDRO⟩
  let s5 : PRAMState := { s4 with mem := mem5, nextArr := s4.nextArr + 1 }
  have hCall5 : Eval .crew w
      (.call argsRO [0, 1, 2, 3, 7, 8, 9, 10] [] [] coleRankOldProg)
      s4 s5 (1 + 7 + WRO) (1 + 1 + DRO)
      (fun p ↦ (∃ e ∈ argsRO, e.Reads w s4.mem s4.arrEnv s4.env p) ∨ RRO p) TRO := by
    have h := Eval.call (mode := .crew) (w := w) (argExprs := argsRO)
      (arrArgs := [0, 1, 2, 3, 7, 8, 9, 10]) (retRegs := []) (retArrs := [])
      (body := coleRankOldProg)
      (by
        intro e he
        simp only [argsRO, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact WExpr.fits_reg (by simp [s4, s3, s2, s1]; omega))
      hEvalRO
    simpa [s5, argsRO] using h
  have hs5_rA : ∀ q (hq : q < Lold.length), s5.mem rANewArr q = rankOf lt Anew (Lold[q]'hq) :=
    fun q hq ↦ by
      simpa [hcRO_e 0 (by omega), hcRO_a.1, hcRO_a.2.2.2.2.2.2.1, hcRO_keys] using hRO_A q hq
  have hs5_rB : ∀ q (hq : q < Lold.length), s5.mem rBNewArr q = rankOf lt Bnew (Lold[q]'hq) :=
    fun q hq ↦ by
      simpa [hcRO_e 0 (by omega), hcRO_a.1, hcRO_a.2.2.2.2.2.2.2, hcRO_keys] using hRO_B q hq
  have hs5_unch : ∀ aid idx, aid ≠ rANewArr → aid ≠ rBNewArr → s5.mem aid idx = s4.mem aid idx :=
    fun aid idx h1 h2 ↦ hRO_unch aid idx
      (hcRO_a.2.2.2.2.2.2.1.symm ▸ h1) (hcRO_a.2.2.2.2.2.2.2.symm ▸ h2)
  -- Step 3a: allocFill qA (arr 11), qB (arr 12)
  let qAArr : ArrId := (s.nextArr + 5) :: s.scope
  let qBArr : ArrId := (s.nextArr + 6) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 11) (var := 10)
      (lenExpr := .reg 3) (initExpr := .const 0) (s := s5)
      (WExpr.fits_reg (by simp [s5, s4, s3, s2, s1]; omega))
      (fun j hj ↦ by
        have : j < szANew := by simpa [s5, s4, s3, s2, s1] using hj
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem6, hE6, _, ho6⟩
  let s6 : PRAMState :=
    { s5 with mem := mem6, arrEnv := Function.update s5.arrEnv 11 qAArr, nextArr := s5.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 12) (var := 10)
      (lenExpr := .reg 3) (initExpr := .const 0) (s := s6)
      (WExpr.fits_reg (by simp [s6, s5, s4, s3, s2, s1]; omega))
      (fun j hj ↦ by
        have : j < szANew := by simpa [s6, s5, s4, s3, s2, s1] using hj
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem7, hE7, _, ho7⟩
  let s7 : PRAMState :=
    { s6 with mem := mem7, arrEnv := Function.update s6.arrEnv 12 qBArr, nextArr := s6.nextArr + 1 }
  have hs7_pres : ∀ aid idx, aid ≠ qAArr → aid ≠ qBArr → s7.mem aid idx = s5.mem aid idx :=
    fun aid idx h1 h2 ↦ by
      change mem7 aid idx = _; rw [ho7 _ _ (Or.inl h2)]; change mem6 aid idx = _
      exact ho6 _ _ (Or.inl h1)
  -- Step 3b: call coleInvertRankProg twice
  let cIA0 : PRAMState :=
    { mem := s7.mem
      env := fun i ↦ ([WExpr.reg 1, .reg 3].map (WExpr.eval w s7.mem s7.arrEnv s7.env)).getD i 0
      arrEnv := fun i ↦ s7.arrEnv ([9, 11].getD i 0)
      scope := s7.nextArr :: s7.scope
      nextArr := 0 }
  have hcIA_e0 : cIA0.env 0 = Lold.length := by
    simp only [cIA0, List.map, List.getD, WExpr.eval_reg, s7, s6, s5, s4, s3, s2, s1]
    exact hLenOld
  have hcIA_e1 : cIA0.env 1 = Anew.length := by
    simp only [cIA0, List.map, List.getD, WExpr.eval_reg, s7, s6, s5, s4, s3, s2, s1]
    exact hAnewLen.symm
  have hcIA_a0 : cIA0.arrEnv 0 = rANewArr := by simp [cIA0, s7, s6, s5, s4, s3]
  have hcIA_a1 : cIA0.arrEnv 1 = qAArr := by simp [cIA0, s7, s6]
  rcases eval_coleInvertRankProg (w := w) (s := cIA0) (lt := lt)
      (Xold := Aold) (Xnew := Anew) (Lold := Lold)
      (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _) hw
      hcIA_e0 hcIA_e1 hFitOld (by omega)
      (by rw [hcIA_a1, hcIA_a0]; exact hNeIdx 5 2 (by decide))
      hAoldPw hLoldPw hSubAold hCovA
      (fun q hq ↦ by
        rw [hcIA_a0]; change s7.mem rANewArr q = _
        rw [hs7_pres _ _ (hNeIdx 2 5 (by decide)) (hNeIdx 2 6 (by decide))]; exact hs5_rA q hq) with
    ⟨mem8, WIA, DIA, RIA, TIA, hEvalIA, hIA_q, hIA_unch, hTIA, hRIA, hWIA, hDIA⟩
  let s8 : PRAMState := { s7 with mem := mem8, nextArr := s7.nextArr + 1 }
  have hCall8 : Eval .crew w (.call [.reg 1, .reg 3] [9, 11] [] [] coleInvertRankProg)
      s7 s8 (1 + 2 + WIA) (1 + 1 + DIA)
      (fun p ↦ (∃ e ∈ [WExpr.reg 1, .reg 3], e.Reads w s7.mem s7.arrEnv s7.env p) ∨ RIA p) TIA := by
    have h := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1, .reg 3])
      (arrArgs := [9, 11]) (retRegs := []) (retArrs := []) (body := coleInvertRankProg)
      (by
        intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;>
          exact WExpr.fits_reg (by simp [s7, s6, s5, s4, s3, s2, s1]; omega))
      hEvalIA
    simpa [s8] using h
  have hs8_unch : ∀ aid idx, aid ≠ qAArr → s8.mem aid idx = s7.mem aid idx := fun aid idx hne ↦
    hIA_unch aid idx (hcIA_a1.symm ▸ hne)
  let cIB0 : PRAMState :=
    { mem := s8.mem
      env := fun i ↦ ([WExpr.reg 1, .reg 3].map (WExpr.eval w s8.mem s8.arrEnv s8.env)).getD i 0
      arrEnv := fun i ↦ s8.arrEnv ([10, 12].getD i 0)
      scope := s8.nextArr :: s8.scope
      nextArr := 0 }
  have hcIB_e0 : cIB0.env 0 = Lold.length := by
    simp only [cIB0, List.map, List.getD, WExpr.eval_reg, s8, s7, s6, s5, s4, s3, s2, s1]
    exact hLenOld
  have hcIB_e1 : cIB0.env 1 = Bnew.length := by
    simp only [cIB0, List.map, List.getD, WExpr.eval_reg, s8, s7, s6, s5, s4, s3, s2, s1]
    exact hBnewLen.symm
  have hcIB_a0 : cIB0.arrEnv 0 = rBNewArr := by simp [cIB0, s8, s7, s6, s5, s4]
  have hcIB_a1 : cIB0.arrEnv 1 = qBArr := by simp [cIB0, s8, s7]
  rcases eval_coleInvertRankProg (w := w) (s := cIB0) (lt := lt)
      (Xold := Bold) (Xnew := Bnew) (Lold := Lold)
      (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _) hw
      hcIB_e0 hcIB_e1 hFitOld (by omega)
      (by rw [hcIB_a1, hcIB_a0]; exact hNeIdx 6 3 (by decide))
      hBoldPw hLoldPw hSubBold hCovB
      (fun q hq ↦ by
        rw [hcIB_a0]; change s8.mem rBNewArr q = _
        rw [hs8_unch _ _ (hNeIdx 3 5 (by decide)),
          hs7_pres _ _ (hNeIdx 3 5 (by decide)) (hNeIdx 3 6 (by decide))]
        exact hs5_rB q hq) with
    ⟨mem9, WIB, DIB, RIB, TIB, hEvalIB, hIB_q, hIB_unch, hTIB, hRIB, hWIB, hDIB⟩
  let s9 : PRAMState := { s8 with mem := mem9, nextArr := s8.nextArr + 1 }
  have hCall9 : Eval .crew w (.call [.reg 1, .reg 3] [10, 12] [] [] coleInvertRankProg)
      s8 s9 (1 + 2 + WIB) (1 + 1 + DIB)
      (fun p ↦ (∃ e ∈ [WExpr.reg 1, .reg 3], e.Reads w s8.mem s8.arrEnv s8.env p) ∨ RIB p) TIB := by
    have h := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1, .reg 3])
      (arrArgs := [10, 12]) (retRegs := []) (retArrs := []) (body := coleInvertRankProg)
      (by
        intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;>
          exact WExpr.fits_reg (by simp [s8, s7, s6, s5, s4, s3, s2, s1]; omega))
      hEvalIB
    simpa [s9] using h
  have hs9_unch : ∀ aid idx, aid ≠ qBArr → s9.mem aid idx = s8.mem aid idx := fun aid idx hne ↦
    hIB_unch aid idx (hcIB_a1.symm ▸ hne)
  have hs9_arr : s9.arrEnv 7 = aNewArr ∧ s9.arrEnv 8 = bNewArr ∧ s9.arrEnv 9 = rANewArr ∧
      s9.arrEnv 10 = rBNewArr ∧ s9.arrEnv 11 = qAArr ∧ s9.arrEnv 12 = qBArr := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s9, s8, s7, s6, s5, s4, s3, s2, s1]
  have hFullA := Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hCall5
    (Eval.seq hE6 (Eval.seq hE7 (Eval.seq hCall8 hCall9)))))))
  refine ⟨s9, _, _, _, _, hFullA, rfl, rfl, by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1]; omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; interval_cases r <;> simp [s9, s8, s7, s6, s5, s4, s3, s2, s1]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs9_arr.1]; exact hAllocD 0
    · rw [hs9_arr.2.1]; exact hAllocD 1
    · rw [hs9_arr.2.2.1]; exact hAllocD 2
    · rw [hs9_arr.2.2.2.1]; exact hAllocD 3
    · rw [hs9_arr.2.2.2.2.1]; exact hAllocD 5
    · rw [hs9_arr.2.2.2.2.2]; exact hAllocD 6
  · intro aid idx hAu
    exact (hs9_unch _ _ (AllocUnder.ne_of_not hAu (hAllocD 6))).trans <|
      (hs8_unch _ _ (AllocUnder.ne_of_not hAu (hAllocD 5))).trans <|
      (hs7_pres _ _ (AllocUnder.ne_of_not hAu (hAllocD 5))
        (AllocUnder.ne_of_not hAu (hAllocD 6))).trans <|
      (hs5_unch _ _ (AllocUnder.ne_of_not hAu (hAllocD 2))
        (AllocUnder.ne_of_not hAu (hAllocD 3))).trans <|
      hs4_pres _ _ (AllocUnder.ne_of_not hAu (hAllocD 0)) (AllocUnder.ne_of_not hAu (hAllocD 1))
        (AllocUnder.ne_of_not hAu (hAllocD 2)) (AllocUnder.ne_of_not hAu (hAllocD 3))
  · intro j hj; rw [hs9_arr.1]
    exact (hs9_unch _ _ (hNeIdx 0 6 (by decide))).trans <|
      (hs8_unch _ _ (hNeIdx 0 5 (by decide))).trans <|
      (hs7_pres _ _ (hNeIdx 0 5 (by decide)) (hNeIdx 0 6 (by decide))).trans <|
      (hs5_unch _ _ (hNeIdx 0 2 (by decide)) (hNeIdx 0 3 (by decide))).trans (hs4_aNew j hj)
  · intro j hj; rw [hs9_arr.2.1]
    exact (hs9_unch _ _ (hNeIdx 1 6 (by decide))).trans <|
      (hs8_unch _ _ (hNeIdx 1 5 (by decide))).trans <|
      (hs7_pres _ _ (hNeIdx 1 5 (by decide)) (hNeIdx 1 6 (by decide))).trans <|
      (hs5_unch _ _ (hNeIdx 1 2 (by decide)) (hNeIdx 1 3 (by decide))).trans (hs4_bNew j hj)
  · intro q hq; rw [hs9_arr.2.2.1]
    exact (hs9_unch _ _ (hNeIdx 2 6 (by decide))).trans <|
      (hs8_unch _ _ (hNeIdx 2 5 (by decide))).trans <|
      (hs7_pres _ _ (hNeIdx 2 5 (by decide)) (hNeIdx 2 6 (by decide))).trans (hs5_rA q hq)
  · intro q hq; rw [hs9_arr.2.2.2.1]
    exact (hs9_unch _ _ (hNeIdx 3 6 (by decide))).trans <|
      (hs8_unch _ _ (hNeIdx 3 5 (by decide))).trans <|
      (hs7_pres _ _ (hNeIdx 3 5 (by decide)) (hNeIdx 3 6 (by decide))).trans (hs5_rB q hq)
  · intro j hj
    have hEq : s9.mem (s9.arrEnv 11) j = mem8 (cIA0.arrEnv 1) j := by
      rw [hs9_arr.2.2.2.2.1, hcIA_a1]; exact hs9_unch _ _ (hNeIdx 5 6 (by decide))
    simpa [hEq] using hIA_q j hj
  · intro j hj
    have hEq : s9.mem (s9.arrEnv 12) j = mem9 (cIB0.arrEnv 1) j := by
      rw [hs9_arr.2.2.2.2.2, hcIB_a1]
    simpa [hEq] using hIB_q j hj
  · intro p hp
    rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · rw [h1.1]; exact hAllocD 0
    · rw [h2.1]; exact hAllocD 1
    · rw [h3.1]; exact hAllocD 2
    · rw [h4.1]; exact hAllocD 3
    · rcases hTRO p h5 with ⟨ha, _⟩ | ⟨ha, _⟩
      · rw [ha, hcRO_a.2.2.2.2.2.2.1]; exact hAllocD 2
      · rw [ha, hcRO_a.2.2.2.2.2.2.2]; exact hAllocD 3
    · rw [h6.1]; exact hAllocD 5
    · rw [h7.1]; exact hAllocD 6
    · rw [(hTIA p h8).1, hcIA_a1]; exact hAllocD 5
    · rw [(hTIB p h9).1, hcIB_a1]; exact hAllocD 6
  · intro p hp
    rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · rcases h1 with hr | ⟨j, hj, hr⟩
      · simp at hr
      · have hj' : j < szANew := by simpa using hj
        simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
            WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
            WordBinOp.eval_mul, WordBinOp.eval_sub, Function.update_self,
            Function.update_of_ne (by decide : (5 : ℕ) ≠ 10),
            Function.update_of_ne (by decide : (7 : ℕ) ≠ 10), false_or, or_false] at hr
        right; left; cases hr
        have hidx : s.env 7 * j + (s.env 7 - 1) < childA.length := hIdxChA j hj'
        exact ⟨rfl, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    · rcases h2 with hr | ⟨j, hj, hr⟩
      · simp at hr
      · have hj' : j < szANew := by simpa [s1] using hj
        simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
            WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
            WordBinOp.eval_mul, WordBinOp.eval_sub, s1, Function.update_self,
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 7),
            Function.update_of_ne (by decide : (6 : ℕ) ≠ 10),
            Function.update_of_ne (by decide : (7 : ℕ) ≠ 10), false_or, or_false] at hr
        right; left; cases hr
        have hidx : s.env 7 * j + (s.env 7 - 1) < childB.length := hIdxChB j hj'
        exact ⟨rfl, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
    · rcases h3 with hr | ⟨_, _, hr⟩ <;> simp at hr
    · rcases h4 with hr | ⟨_, _, hr⟩ <;> simp at hr
    · rcases h5 with ⟨e, he, hr⟩ | hro
      · simp only [argsRO, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hr
      · rcases hRRO p hro with ⟨ha, hi⟩ | ⟨ha, hlo, hhi⟩ | ⟨ha, hlo, hhi⟩ |
            ⟨ha, hlo, hhi⟩ | ⟨ha, hlo, hhi⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
        · left; rw [hcRO_e 0 (by omega)] at hi; exact ⟨ha.trans hcRO_a.1, hi⟩
        · right; left
          rw [hcRO_e 4 (by omega)] at hlo hhi; exact ⟨ha.trans hcRO_a.2.1, Or.inl ⟨hlo, hhi⟩⟩
        · right; right; left
          rw [hcRO_e 4 (by omega)] at hlo hhi; exact ⟨ha.trans hcRO_a.2.2.1, hlo, hhi⟩
        · right; right; right; left
          rw [hcRO_e 5 (by omega)] at hlo hhi
          exact ⟨ha.trans hcRO_a.2.2.2.1, Or.inl ⟨hlo, hhi⟩⟩
        · right; right; right; left
          rw [hcRO_e 6 (by omega)] at hlo hhi
          exact ⟨ha.trans hcRO_a.2.2.2.1, Or.inr ⟨hlo, hhi⟩⟩
        · right; right; right; right; rw [ha, hcRO_a.2.2.2.2.1]; exact hAllocD 0
        · right; right; right; right; rw [ha, hcRO_a.2.2.2.2.2.1]; exact hAllocD 1
    · rcases h6 with hr | ⟨_, _, hr⟩ <;> simp at hr
    · rcases h7 with hr | ⟨_, _, hr⟩ <;> simp at hr
    · rcases h8 with ⟨e, he, hr⟩ | hri
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp at hr
      · right; right; right; right; rw [(hRIA p hri).1, hcIA_a0]; exact hAllocD 2
    · rcases h9 with ⟨e, he, hr⟩ | hri
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp at hr
      · right; right; right; right; rw [(hRIB p hri).1, hcIB_a0]; exact hAllocD 3
  · have hL1 : (WExpr.reg 3).eval w s.mem s.arrEnv s.env = szANew := rfl
    have hL2 : (WExpr.reg 3).eval w s1.mem s1.arrEnv s1.env = szANew := rfl
    have hL3 : (WExpr.reg 1).eval w s2.mem s2.arrEnv s2.env = Lold.length := hLenOld
    have hL4 : (WExpr.reg 1).eval w s3.mem s3.arrEnv s3.env = Lold.length := hLenOld
    have hL6 : (WExpr.reg 3).eval w s5.mem s5.arrEnv s5.env = szANew := rfl
    have hL7 : (WExpr.reg 3).eval w s6.mem s6.arrEnv s6.env = szANew := rfl
    rw [hL1, hL2, hL3, hL4, hL6, hL7]
    exact coleNodeMergeA_work_arith (by decide) hWRO hWIA hWIB
  · exact coleNodeMergeA_depth_arith (by decide) hDRO hDIA hDIB

private theorem eval_coleNodeMergePhaseB {w : ℕ} {s : PRAMState}
    {Lold Aold Bold Anew Bnew : List ℕ}
    (hw : 4 ≤ w)
    (hk : s.env 0 < 2 ^ w)
    (hLenOld : s.env 1 = Lold.length)
    (hLenAN : s.env 3 = Anew.length)
    (hLenBN : s.env 3 = Bnew.length)
    (hBaseCur : s.env 8 + (s.env 3 + s.env 3) < 2 ^ w)
    (hFitOld : Lold.length + 2 < 2 ^ w)
    (hFitAN : s.env 3 + 2 < 2 ^ w)
    (hSupBound : s.env 9 = 0 ∨ 4 * s.env 9 = Lold.length)
    (hSupLeCur : s.env 9 ≤ s.env 3 + s.env 3)
    (hOutDisj :
      s.arrEnv 4 ≠ s.arrEnv 5 ∧ s.arrEnv 4 ≠ s.arrEnv 6 ∧ s.arrEnv 5 ≠ s.arrEnv 6 ∧
      s.arrEnv 4 ≠ s.arrEnv 0 ∧ s.arrEnv 5 ≠ s.arrEnv 0 ∧
      (∀ r ∈ [7, 8, 9, 10, 11, 12], s.arrEnv 4 ≠ s.arrEnv r ∧ s.arrEnv 5 ≠ s.arrEnv r))
    (hkeysFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w)
    (hAnewMem : ∀ j (hj : j < Anew.length), s.mem (s.arrEnv 7) j = Anew[j]'hj)
    (hAnewFit : ∀ j (hj : j < Anew.length), Anew[j]'hj < 2 ^ w)
    (hBnewMem : ∀ j (hj : j < Bnew.length), s.mem (s.arrEnv 8) j = Bnew[j]'hj)
    (hBnewFit : ∀ j (hj : j < Bnew.length), Bnew[j]'hj < 2 ^ w)
    (hLoldEq : Lold = coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Aold Bold)
    (hAoldPw : Aold.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hBoldPw : Bold.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hDisjOld : ∀ x ∈ Aold, x ∉ Bold)
    (hAnewPw : Anew.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hBnewPw : Bnew.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hDisjNew : ∀ x ∈ Anew, x ∉ Bnew)
    (hCovA : GoodCover (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Aold Anew)
    (hCovB : GoodCover (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Bold Bnew)
    (hrAMem : ∀ q (hq : q < Lold.length),
      s.mem (s.arrEnv 9) q = rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew (Lold[q]'hq))
    (hrBMem : ∀ q (hq : q < Lold.length),
      s.mem (s.arrEnv 10) q = rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Bnew (Lold[q]'hq))
    (hqAMem : ∀ j (_ : j < Anew.length),
      let q := s.mem (s.arrEnv 11) j
      (∃ hq : q ≤ Lold.length,
        (if h0 : 0 < q then
          rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew (Lold[q - 1]'(by omega))
        else 0) ≤ j) ∧
      j < if hlt : q < Lold.length then
          rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew (Lold[q]'hlt)
        else Anew.length)
    (hqBMem : ∀ j (_ : j < Bnew.length),
      let q := s.mem (s.arrEnv 12) j
      (∃ hq : q ≤ Lold.length,
        (if h0 : 0 < q then
          rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Bnew (Lold[q - 1]'(by omega))
        else 0) ≤ j) ∧
      j < if hlt : q < Lold.length then
          rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Bnew (Lold[q]'hlt)
        else Bnew.length) :
    ∃ (s' : PRAMState) (W D : ℕ) (R T : ArrId × ℕ → Prop),
      Eval .crew w coleNodeMergePhaseB s s' W D R T ∧
      s'.scope = s.scope ∧
      (∀ p (hp : p < (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew Bnew).length),
        s'.mem (s.arrEnv 4) (s.env 8 + p) =
          (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew Bnew)[p]'hp ∧
        s'.mem (s.arrEnv 5) (s.env 8 + p) =
          rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew
            ((coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew Bnew)[p]'hp)) ∧
      (∀ p (hp : p < s.env 9),
        s'.mem (s.arrEnv 6) (s.env 8 + p) =
          rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
            (coleSample 4 (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew Bnew))
            (Lold[4 * p + 3]'(by omega))) ∧
      (∀ aid idx,
        (aid = s.arrEnv 4 ∧ s.env 8 ≤ idx ∧
          idx < s.env 8 + (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew Bnew).length) ∨
        (aid = s.arrEnv 5 ∧ s.env 8 ≤ idx ∧
          idx < s.env 8 + (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew Bnew).length) ∨
        (aid = s.arrEnv 6 ∧ s.env 8 ≤ idx ∧ idx < s.env 8 + s.env 9) ∨
        s'.mem aid idx = s.mem aid idx) ∧
      (∀ p, T p →
        (p.1 = s.arrEnv 4 ∧ s.env 8 ≤ p.2 ∧
          p.2 < s.env 8 + (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew Bnew).length) ∨
        (p.1 = s.arrEnv 5 ∧ s.env 8 ≤ p.2 ∧
          p.2 < s.env 8 + (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Anew Bnew).length) ∨
        (p.1 = s.arrEnv 6 ∧ s.env 8 ≤ p.2 ∧ p.2 < s.env 8 + s.env 9)) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ p.2 < s.env 0) ∨
        (∃ r ∈ [7, 8, 9, 10, 11, 12], p.1 = s.arrEnv r)) ∧
      W ≤ 800 * (s.env 3 + Lold.length + 1) ∧ D ≤ 800 := by
  set k := s.env 0
  set szANew := s.env 3
  set keys := s.arrEnv 0
  set lt := coleLt k (s.mem keys)
  set Lnew := coleMerge lt Anew Bnew
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hLnewLen : Lnew.length = szANew + szANew := by
    rw [length_coleMerge, ← hLenAN, ← hLenBN]
  have hLoldPw : Lold.Pairwise (fun a b ↦ lt a b = true) :=
    hLoldEq ▸ pairwise_coleMerge lt (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _)
      hAoldPw hBoldPw hDisjOld
  have hSubAold : ∀ a ∈ Aold, a ∈ Lold := fun a ha ↦
    hLoldEq ▸ (coleMerge_perm lt Aold Bold).mem_iff.mpr (List.mem_append_left _ ha)
  have hSubBold : ∀ b ∈ Bold, b ∈ Lold := fun b hb ↦
    hLoldEq ▸ (coleMerge_perm lt Aold Bold).mem_iff.mpr (List.mem_append_right _ hb)
  -- Step 4a: scatter A_new (isB = 0)
  let argsSA : List WExpr := [.reg 0, .reg 1, .reg 3, .reg 8, .const 0]
  let cSA0 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ (argsSA.map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([0, 7, 8, 11, 10, 4, 5].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hcSA_e : cSA0.env 0 = k ∧ cSA0.env 1 = Lold.length ∧ cSA0.env 2 = Anew.length ∧
      cSA0.env 3 = s.env 8 ∧ cSA0.env 4 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [cSA0, argsSA, k, szANew, hLenOld, hLenAN]
  have hcSA_a : cSA0.arrEnv 0 = keys ∧ cSA0.arrEnv 1 = s.arrEnv 7 ∧ cSA0.arrEnv 2 = s.arrEnv 8 ∧
      cSA0.arrEnv 3 = s.arrEnv 11 ∧ cSA0.arrEnv 4 = s.arrEnv 10 ∧ cSA0.arrEnv 5 = s.arrEnv 4 ∧
      cSA0.arrEnv 6 = s.arrEnv 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [cSA0, keys]
  rcases eval_coleScatterHalfProg (w := w) (s := cSA0) (Yold := Bold) (Xnew := Anew) (Ynew := Bnew)
      (Lold := Lold) hw (hcSA_e.1 ▸ hk) hcSA_e.2.1 hcSA_e.2.2.1
      (by rw [hcSA_e.2.2.1, ← hLenAN, hLenBN])
      (by rw [hcSA_e.2.2.2.1, ← hLenAN, ← hLenBN]; exact hBaseCur) hFitOld
      (by rw [hcSA_e.2.2.2.2]; omega)
      (by
        rw [hcSA_a.1, hcSA_a.2.1, hcSA_a.2.2.1, hcSA_a.2.2.2.1, hcSA_a.2.2.2.2.1,
          hcSA_a.2.2.2.2.2.1, hcSA_a.2.2.2.2.2.2]
        exact ⟨hOutDisj.1, hOutDisj.2.2.2.1,
          (hOutDisj.2.2.2.2.2 7 (by decide)).1, (hOutDisj.2.2.2.2.2 8 (by decide)).1,
          (hOutDisj.2.2.2.2.2 11 (by decide)).1, (hOutDisj.2.2.2.2.2 10 (by decide)).1,
          hOutDisj.2.2.2.2.1,
          (hOutDisj.2.2.2.2.2 7 (by decide)).2, (hOutDisj.2.2.2.2.2 8 (by decide)).2,
          (hOutDisj.2.2.2.2.2 11 (by decide)).2, (hOutDisj.2.2.2.2.2 10 (by decide)).2⟩)
      (by simpa [hcSA_e.1, hcSA_a.1] using hkeysFit)
      (fun j hj ↦ by rw [hcSA_a.2.1]; exact hAnewMem j hj) hAnewFit
      (fun j hj ↦ by rw [hcSA_a.2.2.1]; exact hBnewMem j hj) hBnewFit
      (by simpa [hcSA_e.1, hcSA_a.1] using hAnewPw)
      (by simpa [hcSA_e.1, hcSA_a.1] using hBnewPw)
      (by simpa [hcSA_e.1, hcSA_a.1] using hBoldPw)
      (by simpa [hcSA_e.1, hcSA_a.1] using hLoldPw)
      hSubBold (by simpa [hcSA_e.1, hcSA_a.1] using hCovB)
      (fun j hj ↦ by simpa [hcSA_e.1, hcSA_a.1, hcSA_a.2.2.2.1] using hqAMem j hj)
      (fun q hq ↦ by simpa [hcSA_e.1, hcSA_a.1, hcSA_a.2.2.2.2.1] using hrBMem q hq) with
    ⟨mem10, WSA, DSA, RSA, TSA, hEvalSA, hSA_wr, hSA_unch, hTSA, hRSA, hWSA, hDSA⟩
  let s10 : PRAMState := { s with mem := mem10, nextArr := s.nextArr + 1 }
  have hCall10 : Eval .crew w
      (.call argsSA [0, 7, 8, 11, 10, 4, 5] [] [] coleScatterHalfProg)
      s s10 (1 + 5 + WSA) (1 + 1 + DSA)
      (fun p ↦ (∃ e ∈ argsSA, e.Reads w s.mem s.arrEnv s.env p) ∨ RSA p) TSA := by
    have h := Eval.call (mode := .crew) (w := w) (argExprs := argsSA)
      (arrArgs := [0, 7, 8, 11, 10, 4, 5]) (retRegs := []) (retArrs := [])
      (body := coleScatterHalfProg)
      (by
        intro e he; simp only [argsSA, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact WExpr.fits_reg (by omega)
        · exact WExpr.fits_reg (by omega)
        · exact WExpr.fits_reg (by omega)
        · exact WExpr.fits_reg (by omega)
        · exact WExpr.fits_const (by omega))
      hEvalSA
    simpa [s10, argsSA] using h
  have hs10_unch_arr : ∀ aid idx, aid ≠ s.arrEnv 4 → aid ≠ s.arrEnv 5 →
      s10.mem aid idx = s.mem aid idx := fun aid idx h4 h5 ↦
    hSA_unch aid idx (Or.inl ⟨hcSA_a.2.2.2.2.2.1.symm ▸ h4, hcSA_a.2.2.2.2.2.2.symm ▸ h5⟩)
  -- Step 4b: scatter B_new (isB = 1)
  let argsSB : List WExpr := [.reg 0, .reg 1, .reg 3, .reg 8, .const 1]
  let cSB0 : PRAMState :=
    { mem := s10.mem
      env := fun i ↦ (argsSB.map (WExpr.eval w s10.mem s10.arrEnv s10.env)).getD i 0
      arrEnv := fun i ↦ s10.arrEnv ([0, 8, 7, 12, 9, 4, 5].getD i 0)
      scope := s10.nextArr :: s10.scope
      nextArr := 0 }
  have hcSB_e : cSB0.env 0 = k ∧ cSB0.env 1 = Lold.length ∧ cSB0.env 2 = Bnew.length ∧
      cSB0.env 3 = s.env 8 ∧ cSB0.env 4 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [cSB0, argsSB, s10, k, szANew, hLenOld, hLenBN]
  have hcSB_a : cSB0.arrEnv 0 = keys ∧ cSB0.arrEnv 1 = s.arrEnv 8 ∧ cSB0.arrEnv 2 = s.arrEnv 7 ∧
      cSB0.arrEnv 3 = s.arrEnv 12 ∧ cSB0.arrEnv 4 = s.arrEnv 9 ∧ cSB0.arrEnv 5 = s.arrEnv 4 ∧
      cSB0.arrEnv 6 = s.arrEnv 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [cSB0, s10, keys]
  have hcSB_keys : cSB0.mem keys = s.mem keys := funext fun i ↦
    hs10_unch_arr keys i hOutDisj.2.2.2.1.symm hOutDisj.2.2.2.2.1.symm
  have hcSB_reg : ∀ r ∈ [7, 8, 9, 10, 11, 12], ∀ idx,
      cSB0.mem (s.arrEnv r) idx = s.mem (s.arrEnv r) idx := fun r hr idx ↦
    hs10_unch_arr (s.arrEnv r) idx (hOutDisj.2.2.2.2.2 r hr).1.symm
      (hOutDisj.2.2.2.2.2 r hr).2.symm
  rcases eval_coleScatterHalfProg (w := w) (s := cSB0) (Yold := Aold) (Xnew := Bnew) (Ynew := Anew)
      (Lold := Lold) hw (hcSB_e.1 ▸ hk) hcSB_e.2.1 hcSB_e.2.2.1
      (by rw [hcSB_e.2.2.1, ← hLenBN, hLenAN])
      (by rw [hcSB_e.2.2.2.1, ← hLenAN, ← hLenBN]; exact hBaseCur) hFitOld
      (by rw [hcSB_e.2.2.2.2]; omega)
      (by
        rw [hcSB_a.1, hcSB_a.2.1, hcSB_a.2.2.1, hcSB_a.2.2.2.1, hcSB_a.2.2.2.2.1,
          hcSB_a.2.2.2.2.2.1, hcSB_a.2.2.2.2.2.2]
        exact ⟨hOutDisj.1, hOutDisj.2.2.2.1,
          (hOutDisj.2.2.2.2.2 8 (by decide)).1, (hOutDisj.2.2.2.2.2 7 (by decide)).1,
          (hOutDisj.2.2.2.2.2 12 (by decide)).1, (hOutDisj.2.2.2.2.2 9 (by decide)).1,
          hOutDisj.2.2.2.2.1,
          (hOutDisj.2.2.2.2.2 8 (by decide)).2, (hOutDisj.2.2.2.2.2 7 (by decide)).2,
          (hOutDisj.2.2.2.2.2 12 (by decide)).2, (hOutDisj.2.2.2.2.2 9 (by decide)).2⟩)
      (by simpa [hcSB_e.1, hcSB_a.1, hcSB_keys] using hkeysFit)
      (fun j hj ↦ by rw [hcSB_a.2.1, hcSB_reg 8 (by decide)]; exact hBnewMem j hj) hBnewFit
      (fun j hj ↦ by rw [hcSB_a.2.2.1, hcSB_reg 7 (by decide)]; exact hAnewMem j hj) hAnewFit
      (by simpa [hcSB_e.1, hcSB_a.1, hcSB_keys] using hBnewPw)
      (by simpa [hcSB_e.1, hcSB_a.1, hcSB_keys] using hAnewPw)
      (by simpa [hcSB_e.1, hcSB_a.1, hcSB_keys] using hAoldPw)
      (by simpa [hcSB_e.1, hcSB_a.1, hcSB_keys] using hLoldPw)
      hSubAold (by simpa [hcSB_e.1, hcSB_a.1, hcSB_keys] using hCovA)
      (fun j hj ↦ by
        simpa [hcSB_e.1, hcSB_a.1, hcSB_a.2.2.2.1, hcSB_keys, hcSB_reg 12 (by decide)]
          using hqBMem j hj)
      (fun q hq ↦ by
        simpa [hcSB_e.1, hcSB_a.1, hcSB_a.2.2.2.2.1, hcSB_keys, hcSB_reg 9 (by decide)]
          using hrAMem q hq) with
    ⟨mem11, WSB, DSB, RSB, TSB, hEvalSB, hSB_wr, hSB_unch, hTSB, hRSB, hWSB, hDSB⟩
  let s11 : PRAMState := { s10 with mem := mem11, nextArr := s10.nextArr + 1 }
  have hCall11 : Eval .crew w
      (.call argsSB [0, 8, 7, 12, 9, 4, 5] [] [] coleScatterHalfProg)
      s10 s11 (1 + 5 + WSB) (1 + 1 + DSB)
      (fun p ↦ (∃ e ∈ argsSB, e.Reads w s10.mem s10.arrEnv s10.env p) ∨ RSB p) TSB := by
    have h := Eval.call (mode := .crew) (w := w) (argExprs := argsSB)
      (arrArgs := [0, 8, 7, 12, 9, 4, 5]) (retRegs := []) (retArrs := [])
      (body := coleScatterHalfProg)
      (by
        intro e he; simp only [argsSB, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact WExpr.fits_reg (by simp [s10]; omega)
        · exact WExpr.fits_reg (by simp [s10]; omega)
        · exact WExpr.fits_reg (by simp [s10]; omega)
        · exact WExpr.fits_reg (by simp [s10]; omega)
        · exact WExpr.fits_const (by omega))
      hEvalSB
    simpa [s11, argsSB] using h
  have hs11_unch_arr : ∀ aid idx, aid ≠ s.arrEnv 4 → aid ≠ s.arrEnv 5 →
      s11.mem aid idx = s10.mem aid idx := fun aid idx h4 h5 ↦
    hSB_unch aid idx (Or.inl ⟨hcSB_a.2.2.2.2.2.1.symm ▸ h4, hcSB_a.2.2.2.2.2.2.symm ▸ h5⟩)
  -- Step 5: write rSup_next[baseCur + p] := (rANew[4*p+3] + rBNew[4*p+3]) / 4
  have hs11_rA : ∀ q (hq : q < Lold.length), s11.mem (s.arrEnv 9) q = rankOf lt Anew (Lold[q]'hq) :=
    fun q hq ↦
      (hs11_unch_arr _ q (hOutDisj.2.2.2.2.2 9 (by decide)).1.symm
        (hOutDisj.2.2.2.2.2 9 (by decide)).2.symm).trans <|
      (hcSB_reg 9 (by decide) q).trans (hrAMem q hq)
  have hs11_rB : ∀ q (hq : q < Lold.length),
      s11.mem (s.arrEnv 10) q = rankOf lt Bnew (Lold[q]'hq) :=
    fun q hq ↦
      (hs11_unch_arr _ q (hOutDisj.2.2.2.2.2 10 (by decide)).1.symm
        (hOutDisj.2.2.2.2.2 10 (by decide)).2.symm).trans <|
      (hcSB_reg 10 (by decide) q).trans (hrBMem q hq)
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 10) (arrReg := 6)
      (countExpr := .reg 9) (condExpr := .const 1)
      (idxExpr := .add (.reg 8) (.reg 10))
      (valExpr := .div (.add (.load 9 (.add (.mul (.const 4) (.reg 10)) (.const 3)))
                              (.load 10 (.add (.mul (.const 4) (.reg 10)) (.const 3)))) (.const 4))
      (s := s11) (WExpr.fits_reg (by simp [s11, s10]; omega))
      (fun p hp ↦ by
        have hp' : p < s.env 9 := by simpa [s11, s10] using hp
        have h4p : 4 * p + 3 < Lold.length := by omega
        have hIdxF : (WExpr.add (.mul (.const 4) (.reg 10)) (.const 3)).Fits w s11.mem s11.arrEnv
            (Function.update s11.env 10 p) :=
          WExpr.fits_add
            (WExpr.fits_mul (WExpr.fits_const (by omega)) (WExpr.fits_reg (by simp; omega))
              (by simp; omega))
            (WExpr.fits_const (by omega))
            (by simp; omega)
        have hrA_le := rankOf_le_length lt Anew (Lold[4 * p + 3]'h4p)
        have hrB_le := rankOf_le_length lt Bnew (Lold[4 * p + 3]'h4p)
        refine ⟨by omega, WExpr.fits_const (by omega), fun _ ↦ ⟨WExpr.fits_add
          (WExpr.fits_reg (by simp [s11, s10]; omega)) (WExpr.fits_reg (by simp; omega))
          (by
            simp only [WExpr.eval_reg, s11, s10, Function.update_self,
                Function.update_of_ne (by decide : (8 : ℕ) ≠ 10)]
            omega),
          WExpr.fits_div (WExpr.fits_add
            (WExpr.fits_load hIdxF (by
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  WordBinOp.eval_mul, s11, s10, Function.update_self]
              change s11.mem (s.arrEnv 9) (4 * p + 3) < 2 ^ w
              rw [hs11_rA _ h4p]; omega))
            (WExpr.fits_load hIdxF (by
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  WordBinOp.eval_mul, s11, s10, Function.update_self]
              change s11.mem (s.arrEnv 10) (4 * p + 3) < 2 ^ w
              rw [hs11_rB _ h4p]; omega))
            (by
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                  WordBinOp.eval_add, WordBinOp.eval_mul, s11, s10, Function.update_self]
              change s11.mem (s.arrEnv 9) (4 * p + 3) + s11.mem (s.arrEnv 10) (4 * p + 3) < 2 ^ w
              rw [hs11_rA _ h4p, hs11_rB _ h4p]; omega))
            (WExpr.fits_const (by omega)) (by simp)⟩⟩)
      (fun p₁ _ p₂ _ _ _ hEq ↦ by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, s11, s10,
            Function.update_self, Function.update_of_ne (by decide : (8 : ℕ) ≠ 10)] at hEq
        omega) with
    ⟨mem12, hE12, hw12, ho12⟩
  let s12 : PRAMState := { s11 with mem := mem12 }
  have hs12_unch : ∀ aid idx, (aid ≠ s.arrEnv 6 ∨ ¬ (s.env 8 ≤ idx ∧ idx < s.env 8 + s.env 9)) →
      s12.mem aid idx = s11.mem aid idx := fun aid idx hne ↦
    ho12 aid idx (by
      rcases hne with ha | hi
      · left; exact ha
      · right; intro p hp _ hEq
        have hp' : p < s.env 9 := by simpa [s11, s10] using hp
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, s11, s10,
            Function.update_self, Function.update_of_ne (by decide : (8 : ℕ) ≠ 10)] at hEq
        apply hi; omega)
  have hFullB := Eval.seq hCall10 (Eval.seq hCall11 hE12)
  refine ⟨s12, _, _, _, _, hFullB, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hMemL : Lnew[p]'hp ∈ Anew ∨ Lnew[p]'hp ∈ Bnew :=
      List.mem_append.mp ((coleMerge_perm lt Anew Bnew).subset (List.getElem_mem hp))
    have hLnewPw : Lnew.Pairwise (fun a b ↦ lt a b = true) :=
      pairwise_coleMerge lt (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _) hAnewPw hBnewPw hDisjNew
    have hrp : rankOf lt Lnew (Lnew[p]'hp) = p :=
      rankOf_getElem lt (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _) hLnewPw hp
    rcases hMemL with hA | hB
    · rcases List.mem_iff_getElem.mp hA with ⟨j, hj, hjEq⟩
      have hpEq : p = j + rankOf lt Bnew (Anew[j]'hj) := by
        rw [← hrp, ← hjEq, rankOf_coleMerge lt Anew Bnew,
          rankOf_getElem lt (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _)
            hAnewPw hj]
      have hNotB : ∀ j' (hj' : j' < Bnew.length),
          s.env 8 + p ≠ s.env 8 + (j' + rankOf lt Anew (Bnew[j']'hj')) := by
        intro j' hj' hEq
        rcases coleMerge_getElem_right (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans)
          (coleLt_total k _) hAnewPw hBnewPw hDisjNew hj' with ⟨hpb, hpbEq⟩
        have hElemEq : Lnew[p]'hp = Bnew[j']'hj' := by
          have : Lnew[rankOf lt Anew (Bnew[j']'hj') + j']'hpb = Lnew[p]'hp := by
            congr 1; omega
          exact this.symm.trans hpbEq
        exact hDisjNew (Lnew[p]'hp) hA (hElemEq ▸ List.getElem_mem hj')
      have h12_4 : s12.mem (s.arrEnv 4) (s.env 8 + p) = s10.mem (s.arrEnv 4) (s.env 8 + p) := by
        rw [hs12_unch _ _ (Or.inl hOutDisj.2.1)]
        exact hSB_unch _ _ (Or.inr fun j' hj' ↦ by
          simpa [hcSB_e.1, hcSB_e.2.2.2.1, hcSB_a.1, hcSB_keys] using hNotB j' hj')
      have h12_5 : s12.mem (s.arrEnv 5) (s.env 8 + p) = s10.mem (s.arrEnv 5) (s.env 8 + p) := by
        rw [hs12_unch _ _ (Or.inl hOutDisj.2.2.1)]
        exact hSB_unch _ _ (Or.inr fun j' hj' ↦ by
          simpa [hcSB_e.1, hcSB_e.2.2.2.1, hcSB_a.1, hcSB_keys] using hNotB j' hj')
      have hWrA := hSA_wr j hj
      simp only [hcSA_e.1, hcSA_e.2.2.2.1, hcSA_e.2.2.2.2, hcSA_a.1, hcSA_a.2.2.2.2.2.1,
        hcSA_a.2.2.2.2.2.2, ne_eq, not_true_eq_false, ite_false] at hWrA
      have hp4 : s12.mem (s.arrEnv 4) (s.env 8 + p) =
          s10.mem (s.arrEnv 4) (s.env 8 + (j + rankOf lt Bnew (Anew[j]'hj))) := by
        rw [h12_4, hpEq]
      have hp5 : s12.mem (s.arrEnv 5) (s.env 8 + p) =
          s10.mem (s.arrEnv 5) (s.env 8 + (j + rankOf lt Bnew (Anew[j]'hj))) := by
        rw [h12_5, hpEq]
      rw [hp4, hp5]
      refine ⟨hWrA.1.trans hjEq, hWrA.2.trans ?_⟩
      rw [← hjEq, rankOf_getElem lt (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans)
        (coleLt_total k _) hAnewPw hj]
    · rcases List.mem_iff_getElem.mp hB with ⟨j, hj, hjEq⟩
      have hpEq : p = j + rankOf lt Anew (Bnew[j]'hj) := by
        rw [← hrp, ← hjEq, rankOf_coleMerge lt Anew Bnew,
          rankOf_getElem lt (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _)
            hBnewPw hj, add_comm]
      have hWrB := hSB_wr j hj
      simp only [hcSB_e.1, hcSB_e.2.2.2.1, hcSB_e.2.2.2.2, hcSB_a.1, hcSB_a.2.2.2.2.2.1,
        hcSB_a.2.2.2.2.2.2, hcSB_keys, ne_eq, one_ne_zero, not_false_eq_true, ite_true] at hWrB
      have hp4 : s12.mem (s.arrEnv 4) (s.env 8 + p) =
          s11.mem (s.arrEnv 4) (s.env 8 + (j + rankOf lt Anew (Bnew[j]'hj))) := by
        rw [hs12_unch _ _ (Or.inl hOutDisj.2.1), hpEq]
      have hp5 : s12.mem (s.arrEnv 5) (s.env 8 + p) =
          s11.mem (s.arrEnv 5) (s.env 8 + (j + rankOf lt Anew (Bnew[j]'hj))) := by
        rw [hs12_unch _ _ (Or.inl hOutDisj.2.2.1), hpEq]
      rw [hp4, hp5]
      exact ⟨hWrB.1.trans hjEq, hWrB.2.trans (by rw [hjEq])⟩
  · intro p hp
    have h4p : 4 * p + 3 < Lold.length := by omega
    have hw := hw12 p (by simpa [s11, s10] using hp) (by simp)
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_add, WordBinOp.eval_mul, WordBinOp.eval_div, s11, s10, Function.update_self,
        Function.update_of_ne (by decide : (8 : ℕ) ≠ 10)] at hw
    change mem12 (s.arrEnv 6) (s.env 8 + p) = _
    rw [hw]
    change (s11.mem (s.arrEnv 9) (4 * p + 3) + s11.mem (s.arrEnv 10) (4 * p + 3)) / 4 = _
    rw [hs11_rA _ h4p, hs11_rB _ h4p, ← rankOf_coleMerge lt Anew Bnew,
      ← rankOf_coleSample lt (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _)
        (by omega : 1 ≤ 4)
        (pairwise_coleMerge lt (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _)
          hAnewPw hBnewPw hDisjNew)]
  · intro aid idx
    by_cases h4 : aid = s.arrEnv 4 ∧ s.env 8 ≤ idx ∧ idx < s.env 8 + Lnew.length
    · exact Or.inl h4
    · by_cases h5 : aid = s.arrEnv 5 ∧ s.env 8 ≤ idx ∧ idx < s.env 8 + Lnew.length
      · exact Or.inr (Or.inl h5)
      · by_cases h6 : aid = s.arrEnv 6 ∧ s.env 8 ≤ idx ∧ idx < s.env 8 + s.env 9
        · exact Or.inr (Or.inr (Or.inl h6))
        · right; right; right
          have h12 : s12.mem aid idx = s11.mem aid idx :=
            hs12_unch aid idx (by
              by_cases h : aid = s.arrEnv 6
              · exact Or.inr (fun hi ↦ h6 ⟨h, hi⟩)
              · exact Or.inl h)
          have hNotOut : (aid ≠ s.arrEnv 4 ∧ aid ≠ s.arrEnv 5) ∨
              ¬ (s.env 8 ≤ idx ∧ idx < s.env 8 + Lnew.length) := by
            by_cases hidx : s.env 8 ≤ idx ∧ idx < s.env 8 + Lnew.length
            · left; exact ⟨fun h ↦ h4 ⟨h, hidx⟩, fun h ↦ h5 ⟨h, hidx⟩⟩
            · right; exact hidx
          have h11 : s11.mem aid idx = s10.mem aid idx :=
            hSB_unch aid idx (by
              rcases hNotOut with ⟨ha4, ha5⟩ | hidx
              · left; exact ⟨hcSB_a.2.2.2.2.2.1.symm ▸ ha4, hcSB_a.2.2.2.2.2.2.symm ▸ ha5⟩
              · right; intro j hj hEq
                rw [hcSB_e.1, hcSB_e.2.2.2.1, hcSB_a.1, hcSB_keys] at hEq
                have := rankOf_le_length (coleLt k (s.mem keys)) Anew (Bnew[j]'hj)
                have hAB : Anew.length = Bnew.length := hLenAN.symm.trans hLenBN
                apply hidx; rw [hLnewLen, hLenAN]; omega)
          have h10 : s10.mem aid idx = s.mem aid idx :=
            hSA_unch aid idx (by
              rcases hNotOut with ⟨ha4, ha5⟩ | hidx
              · left; exact ⟨hcSA_a.2.2.2.2.2.1.symm ▸ ha4, hcSA_a.2.2.2.2.2.2.symm ▸ ha5⟩
              · right; intro j hj hEq
                rw [hcSA_e.1, hcSA_e.2.2.2.1, hcSA_a.1] at hEq
                have := rankOf_le_length (coleLt k (cSA0.mem keys)) Bnew (Anew[j]'hj)
                have hAB : Anew.length = Bnew.length := hLenAN.symm.trans hLenBN
                apply hidx; rw [hLnewLen, hLenAN]; omega)
          rw [h12, h11, h10]
  · intro p hp
    rcases hp with h10 | h11 | h12
    · rcases hTSA p h10 with ⟨ha, hlo, hhi⟩
      rw [hcSA_e.2.2.2.1] at hlo hhi
      have hAB : Anew.length = Bnew.length := hLenAN.symm.trans hLenBN
      have hhi' : p.2 < s.env 8 + Lnew.length := by rw [hLnewLen, hLenAN]; omega
      rcases ha with h | h
      · left; exact ⟨h.trans hcSA_a.2.2.2.2.2.1, hlo, hhi'⟩
      · right; left; exact ⟨h.trans hcSA_a.2.2.2.2.2.2, hlo, hhi'⟩
    · rcases hTSB p h11 with ⟨ha, hlo, hhi⟩
      rw [hcSB_e.2.2.2.1] at hlo hhi
      have hAB : Anew.length = Bnew.length := hLenAN.symm.trans hLenBN
      have hhi' : p.2 < s.env 8 + Lnew.length := by rw [hLnewLen, hLenAN]; omega
      rcases ha with h | h
      · left; exact ⟨h.trans hcSB_a.2.2.2.2.2.1, hlo, hhi'⟩
      · right; left; exact ⟨h.trans hcSB_a.2.2.2.2.2.2, hlo, hhi'⟩
    · right; right
      rcases h12 with ⟨ha, t, ht, _, hEq⟩
      have ht' : t < s.env 9 := by simpa [s11, s10] using ht
      simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, s11, s10,
          Function.update_self, Function.update_of_ne (by decide : (8 : ℕ) ≠ 10)] at hEq
      exact ⟨ha, by omega, by omega⟩
  · intro p hp
    rcases hp with h10 | h11 | h12
    · rcases h10 with ⟨e, he, hr⟩ | hrs
      · simp only [argsSA, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> simp at hr
      · rcases hRSA p hrs with ⟨ha, hi⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
        · left; exact ⟨ha.trans hcSA_a.1, hcSA_e.1 ▸ hi⟩
        · right; exact ⟨7, by decide, ha.trans hcSA_a.2.1⟩
        · right; exact ⟨8, by decide, ha.trans hcSA_a.2.2.1⟩
        · right; exact ⟨11, by decide, ha.trans hcSA_a.2.2.2.1⟩
        · right; exact ⟨10, by decide, ha.trans hcSA_a.2.2.2.2.1⟩
    · rcases h11 with ⟨e, he, hr⟩ | hrs
      · simp only [argsSB, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> simp at hr
      · rcases hRSB p hrs with ⟨ha, hi⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
        · left; exact ⟨ha.trans hcSB_a.1, hcSB_e.1 ▸ hi⟩
        · right; exact ⟨8, by decide, ha.trans hcSB_a.2.1⟩
        · right; exact ⟨7, by decide, ha.trans hcSB_a.2.2.1⟩
        · right; exact ⟨12, by decide, ha.trans hcSB_a.2.2.2.1⟩
        · right; exact ⟨9, by decide, ha.trans hcSB_a.2.2.2.2.1⟩
    · rcases h12 with hr | ⟨t, _, hc | ⟨_, hi | hv⟩⟩
      · simp at hr
      · simp at hc
      · simp at hi
      · simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, s11,
          s10, false_or, or_false] at hv
        right
        rcases hv with h | h
        · exact ⟨9, by decide, congrArg Prod.fst h⟩
        · exact ⟨10, by decide, congrArg Prod.fst h⟩
  · have hL12 : (WExpr.reg 9).eval w s11.mem s11.arrEnv s11.env = s.env 9 := rfl
    rw [hL12]
    exact coleNodeMergeB_work_arith hSupBound (by decide) (hLenAN ▸ hWSA) (hLenBN ▸ hWSB)
  · exact coleNodeMergeB_depth_arith (by decide) hDSA hDSB

/-- Exact CREW specification of `coleNodeMergeProg`: merges `Anew = sample childStride childA` and
`Bnew = sample childStride childB` into `L_next[baseCur .. baseCur + 2*szANew)`, populates
`rA_next`, and (for `p < szSupCur`) populates `rSup_next[baseCur + p]`, writing ONLY fresh local
arrays and the three output slices, in `O(szANew + szOld + 1)` work and `O(1)` depth! -/
theorem eval_coleNodeMergeProg {w : ℕ} {s : PRAMState}
    {Lold Aold Bold childA childB : List ℕ}
    (hw : 4 ≤ w)
    (hk : s.env 0 < 2 ^ w)
    (hLenOld : s.env 1 = Lold.length)
    (hLenAO : s.env 2 = Aold.length) (hLenBO : s.env 2 = Bold.length)
    (hStridePos : 1 ≤ s.env 7) (hStrideLe : s.env 7 ≤ 4)
    (hLenAN : s.env 3 = childA.length / s.env 7)
    (hLenBN : s.env 3 = childB.length / s.env 7)
    (hBaseOld : s.env 4 + Lold.length < 2 ^ w)
    (hBaseCA : s.env 5 + childA.length < 2 ^ w)
    (hBaseCB : s.env 6 + childB.length < 2 ^ w)
    (hAoldLeCh : Aold.length ≤ childA.length)
    (hBoldLeCh : Bold.length ≤ childB.length)
    (hBaseCur : s.env 8 + (s.env 3 + s.env 3) < 2 ^ w)
    (hFitOld : Lold.length + 2 < 2 ^ w)
    (hFitAN : s.env 3 + 2 < 2 ^ w)
    (hSupBound : s.env 9 = 0 ∨ 4 * s.env 9 = Lold.length)
    (hSupLeCur : s.env 9 ≤ s.env 3 + s.env 3)
    (hInputsNotAlloc : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hOutDisj :
      s.arrEnv 4 ≠ s.arrEnv 5 ∧ s.arrEnv 4 ≠ s.arrEnv 6 ∧ s.arrEnv 5 ≠ s.arrEnv 6 ∧
      s.arrEnv 4 ≠ s.arrEnv 0 ∧ s.arrEnv 4 ≠ s.arrEnv 1 ∧ s.arrEnv 4 ≠ s.arrEnv 2 ∧
      s.arrEnv 4 ≠ s.arrEnv 3 ∧
      s.arrEnv 5 ≠ s.arrEnv 0 ∧ s.arrEnv 5 ≠ s.arrEnv 1 ∧ s.arrEnv 5 ≠ s.arrEnv 2 ∧
      s.arrEnv 5 ≠ s.arrEnv 3 ∧
      s.arrEnv 6 ≠ s.arrEnv 0 ∧ s.arrEnv 6 ≠ s.arrEnv 1 ∧ s.arrEnv 6 ≠ s.arrEnv 2 ∧
      s.arrEnv 6 ≠ s.arrEnv 3)
    (hkeysFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w)
    (hLoldMem : ∀ q (hq : q < Lold.length), s.mem (s.arrEnv 1) (s.env 4 + q) = Lold[q]'hq)
    (hLoldFit : ∀ q (hq : q < Lold.length), Lold[q]'hq < 2 ^ w)
    (hChAMem : ∀ j (hj : j < childA.length), s.mem (s.arrEnv 1) (s.env 5 + j) = childA[j]'hj)
    (hChAFit : ∀ j (hj : j < childA.length), childA[j]'hj < 2 ^ w)
    (hChBMem : ∀ j (hj : j < childB.length), s.mem (s.arrEnv 1) (s.env 6 + j) = childB[j]'hj)
    (hChBFit : ∀ j (hj : j < childB.length), childB[j]'hj < 2 ^ w)
    (hrAMem : ∀ q (hq : q < Lold.length),
      s.mem (s.arrEnv 2) (s.env 4 + q) =
        rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Aold (Lold[q]'hq))
    (hLoldEq : Lold = coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Aold Bold)
    (hAoldPw : Aold.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hBoldPw : Bold.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hDisjOld : ∀ x ∈ Aold, x ∉ Bold)
    (hChAPw : childA.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hChBPw : childB.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hDisjCh : ∀ x ∈ childA, x ∉ childB)
    (hCovA : GoodCover (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Aold (coleSample (s.env 7) childA))
    (hCovB : GoodCover (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Bold (coleSample (s.env 7) childB))
    (hrSupA : ∀ a (ha : a < Aold.length),
      s.mem (s.arrEnv 3) (s.env 5 + a) =
        rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) (coleSample (s.env 7) childA) (Aold[a]'ha))
    (hrSupB : ∀ b (hb : b < Bold.length),
      s.mem (s.arrEnv 3) (s.env 6 + b) =
        rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) (coleSample (s.env 7) childB) (Bold[b]'hb)) :
    ∃ (s' : PRAMState) (W D : ℕ) (R T : ArrId × ℕ → Prop),
      Eval .crew w coleNodeMergeProg s s' W D R T ∧
      s'.scope = s.scope ∧
      (∀ p (hp : p < (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
          (coleSample (s.env 7) childA) (coleSample (s.env 7) childB)).length),
        s'.mem (s.arrEnv 4) (s.env 8 + p) =
          (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
            (coleSample (s.env 7) childA) (coleSample (s.env 7) childB))[p]'hp ∧
        s'.mem (s.arrEnv 5) (s.env 8 + p) =
          rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) (coleSample (s.env 7) childA)
            ((coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
              (coleSample (s.env 7) childA) (coleSample (s.env 7) childB))[p]'hp)) ∧
      (∀ p (hp : p < s.env 9),
        s'.mem (s.arrEnv 6) (s.env 8 + p) =
          rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
            (coleSample 4 (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
              (coleSample (s.env 7) childA) (coleSample (s.env 7) childB)))
            (Lold[4 * p + 3]'(by omega))) ∧
      (∀ aid idx,
        (aid = s.arrEnv 4 ∧ s.env 8 ≤ idx ∧ idx < s.env 8 +
          (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
            (coleSample (s.env 7) childA) (coleSample (s.env 7) childB)).length) ∨
        (aid = s.arrEnv 5 ∧ s.env 8 ≤ idx ∧ idx < s.env 8 +
          (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
            (coleSample (s.env 7) childA) (coleSample (s.env 7) childB)).length) ∨
        (aid = s.arrEnv 6 ∧ s.env 8 ≤ idx ∧ idx < s.env 8 + s.env 9) ∨
        AllocUnder s.scope s.nextArr aid ∨
        s'.mem aid idx = s.mem aid idx) ∧
      (∀ p, T p →
        (p.1 = s.arrEnv 4 ∧ s.env 8 ≤ p.2 ∧ p.2 < s.env 8 +
          (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
            (coleSample (s.env 7) childA) (coleSample (s.env 7) childB)).length) ∨
        (p.1 = s.arrEnv 5 ∧ s.env 8 ≤ p.2 ∧ p.2 < s.env 8 +
          (coleMerge (coleLt (s.env 0) (s.mem (s.arrEnv 0)))
            (coleSample (s.env 7) childA) (coleSample (s.env 7) childB)).length) ∨
        (p.1 = s.arrEnv 6 ∧ s.env 8 ≤ p.2 ∧ p.2 < s.env 8 + s.env 9) ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ p.2 < s.env 0) ∨
        (p.1 = s.arrEnv 1 ∧
          ((s.env 4 ≤ p.2 ∧ p.2 < s.env 4 + Lold.length) ∨
           (s.env 5 ≤ p.2 ∧ p.2 < s.env 5 + childA.length) ∨
           (s.env 6 ≤ p.2 ∧ p.2 < s.env 6 + childB.length))) ∨
        (p.1 = s.arrEnv 2 ∧ s.env 4 ≤ p.2 ∧ p.2 < s.env 4 + Lold.length) ∨
        (p.1 = s.arrEnv 3 ∧
          ((s.env 5 ≤ p.2 ∧ p.2 < s.env 5 + Aold.length) ∨
           (s.env 6 ≤ p.2 ∧ p.2 < s.env 6 + Bold.length))) ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      W ≤ 1800 * (s.env 3 + Lold.length + 1) ∧ D ≤ 1800 := by
  set Anew := coleSample (s.env 7) childA
  set Bnew := coleSample (s.env 7) childB
  have hAnewLen : Anew.length = s.env 3 := (length_coleSample hStridePos childA).trans hLenAN.symm
  have hBnewLen : Bnew.length = s.env 3 := (length_coleSample hStridePos childB).trans hLenBN.symm
  have hAnewFit : ∀ j (hj : j < Anew.length), Anew[j]'hj < 2 ^ w := fun j hj ↦ by
    have hidx : s.env 7 * j + (s.env 7 - 1) < childA.length := by
      have h1 : (j + 1) * s.env 7 ≤ childA.length :=
        (Nat.le_div_iff_mul_le (by omega : 0 < s.env 7)).mp (by omega)
      rw [add_mul, one_mul, mul_comm] at h1; omega
    rw [getElem_coleSample hStridePos childA hj]; exact hChAFit _ hidx
  have hBnewFit : ∀ j (hj : j < Bnew.length), Bnew[j]'hj < 2 ^ w := fun j hj ↦ by
    have hidx : s.env 7 * j + (s.env 7 - 1) < childB.length := by
      have h1 : (j + 1) * s.env 7 ≤ childB.length :=
        (Nat.le_div_iff_mul_le (by omega : 0 < s.env 7)).mp (by omega)
      rw [add_mul, one_mul, mul_comm] at h1; omega
    rw [getElem_coleSample hStridePos childB hj]; exact hChBFit _ hidx
  rcases eval_coleNodeMergePhaseA (w := w) (s := s) (Lold := Lold) (Aold := Aold) (Bold := Bold)
      (childA := childA) (childB := childB) hw hk hLenOld hLenAO hLenBO hStridePos hStrideLe
      hLenAN hLenBN hBaseOld hBaseCA hBaseCB hAoldLeCh hBoldLeCh hFitOld hFitAN
      hInputsNotAlloc hkeysFit hLoldMem hLoldFit hChAMem hChAFit hChBMem hChBFit hrAMem
      hLoldEq hAoldPw hBoldPw hDisjOld hChAPw hChBPw hCovA hCovB hrSupA hrSupB with
    ⟨sA, WA, DA, RA, TA, hEA, hsA_e, hsA_sc, _, hsA_a, hsA_fresh, hsA_pres, hsA_A, hsA_B,
      hsA_rA, hsA_rB, hsA_qA, hsA_qB, hTA, hRA, hWA, hDA⟩
  have hkeysA : sA.mem (s.arrEnv 0) = s.mem (s.arrEnv 0) :=
    funext fun i ↦ hsA_pres (s.arrEnv 0) i (hInputsNotAlloc 0 (by decide))
  have ha0 : sA.arrEnv 0 = s.arrEnv 0 := hsA_a 0 (by omega)
  have ha4 : sA.arrEnv 4 = s.arrEnv 4 := hsA_a 4 (by omega)
  have ha5 : sA.arrEnv 5 = s.arrEnv 5 := hsA_a 5 (by omega)
  have ha6 : sA.arrEnv 6 = s.arrEnv 6 := hsA_a 6 (by omega)
  rcases eval_coleNodeMergePhaseB (w := w) (s := sA) (Lold := Lold) (Aold := Aold) (Bold := Bold)
      (Anew := Anew) (Bnew := Bnew) hw
      (hsA_e ▸ hk) (hsA_e ▸ hLenOld) (hsA_e ▸ hAnewLen.symm) (hsA_e ▸ hBnewLen.symm)
      (hsA_e ▸ hBaseCur) hFitOld (hsA_e ▸ hFitAN) (hsA_e ▸ hSupBound) (hsA_e ▸ hSupLeCur)
      (by
        rw [ha0, ha4, ha5, ha6]
        exact ⟨hOutDisj.1, hOutDisj.2.1, hOutDisj.2.2.1, hOutDisj.2.2.2.1,
          hOutDisj.2.2.2.2.2.2.2.1, fun r hr ↦
            ⟨AllocUnder.ne_of_not (hInputsNotAlloc 4 (by decide)) (hsA_fresh r hr),
             AllocUnder.ne_of_not (hInputsNotAlloc 5 (by decide)) (hsA_fresh r hr)⟩⟩)
      (by simpa [hsA_e, ha0, hkeysA] using hkeysFit)
      hsA_A hAnewFit hsA_B hBnewFit
      (by simpa [hsA_e, ha0, hkeysA] using hLoldEq)
      (by simpa [hsA_e, ha0, hkeysA] using hAoldPw)
      (by simpa [hsA_e, ha0, hkeysA] using hBoldPw)
      hDisjOld
      (by simpa [hsA_e, ha0, hkeysA] using pairwise_coleSample _ hStridePos hChAPw)
      (by simpa [hsA_e, ha0, hkeysA] using pairwise_coleSample _ hStridePos hChBPw)
      (fun x h1 h2 ↦ hDisjCh x (mem_of_mem_coleSample hStridePos h1)
        (mem_of_mem_coleSample hStridePos h2))
      (by simpa [hsA_e, ha0, hkeysA] using hCovA)
      (by simpa [hsA_e, ha0, hkeysA] using hCovB)
      (fun q hq ↦ by simpa [hsA_e, ha0, hkeysA] using hsA_rA q hq)
      (fun q hq ↦ by simpa [hsA_e, ha0, hkeysA] using hsA_rB q hq)
      (fun j hj ↦ by simpa [hsA_e, ha0, hkeysA] using hsA_qA j hj)
      (fun j hj ↦ by simpa [hsA_e, ha0, hkeysA] using hsA_qB j hj) with
    ⟨sB, WB, DB, RB, TB, hEB, hsB_sc, hB_L, hB_sup, hB_frame, hTB, hRB, hWB, hDB⟩
  refine ⟨sB, WA + WB, DA + DB, _, _, Eval.seq hEA hEB, hsB_sc.trans hsA_sc, ?_, ?_, ?_, ?_, ?_,
    by rw [hsA_e] at hWB; omega, by omega⟩
  · simpa [hsA_e, ha0, ha4, ha5, hkeysA] using hB_L
  · simpa [hsA_e, ha0, ha6, hkeysA] using hB_sup
  · intro aid idx
    by_cases hAu : AllocUnder s.scope s.nextArr aid
    · exact Or.inr (Or.inr (Or.inr (Or.inl hAu)))
    · have hf := hB_frame aid idx
      simp only [hsA_e, ha0, ha4, ha5, ha6, hkeysA] at hf
      rcases hf with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (h.trans (hsA_pres aid idx hAu)))))
  · intro p hp
    rcases hp with h | h
    · exact Or.inr (Or.inr (Or.inr (hTA p h)))
    · have ht := hTB p h
      simp only [hsA_e, ha0, ha4, ha5, ha6, hkeysA] at ht
      rcases ht with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  · intro p hp
    rcases hp with h | h
    · exact hRA p h
    · rcases hRB p h with ⟨ha, hi⟩ | ⟨r, hr, ha⟩
      · left; exact ⟨ha.trans ha0, hsA_e ▸ hi⟩
      · right; right; right; right; rw [ha]; exact hsA_fresh r hr

end Papers.arxiv_2608_08296
