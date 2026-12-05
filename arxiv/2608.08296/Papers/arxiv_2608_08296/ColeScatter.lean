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


public import Papers.arxiv_2608_08296.ColeMergeSteps
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Constant-Depth Half-List Scatter for Cole's Parallel Merge Sort

This module implements `coleScatterHalfProg`, which cross-ranks one sorted half (`A_new` or
`B_new`) against the other in `O(1)` depth using the inverted brackets from `coleInvertRankProg`
and scatters both merged values and left-half ranks into `L_next` and `rA_next`.

## Main definitions

- `coleScatterHalfProg`: reusable CREW PRAM subroutine parameterized by `isB ∈ {0, 1}`.

## Main results

- `eval_coleScatterHalfProg`: exact CREW specification with `O(szNew + 1)` work and `O(1)` depth.
-/

public section

namespace Papers.arxiv_2608_08296

/-- Reusable CREW subroutine scattering one sorted half (`Xnew`, length `szNew`) against the
other half (`Ynew`, length `szNew`) into `L_next` and `rA_next` at `baseCur`, in `O(szNew + 1)`
work and `O(1)` depth.
Inputs: `k = reg 0`, `szOld = reg 1`, `szNew = reg 2`, `baseCur = reg 3`, `isB = reg 4` (`0`/`1`).
Arrays: `0 = keys`, `1 = Xnew`, `2 = Ynew`, `3 = qX`, `4 = rYNew`,
`5 = L_next` (out), `6 = rA_next` (out). -/
def coleScatterHalfProg : PRAMProg :=
  .parFor 5 (.reg 2) <|
    .seq (.setReg 6 (.load 1 (.reg 5))) <|
    .seq (.setReg 7 (.load 3 (.reg 5))) <|
    .seq (.setReg 8 (.ite (.reg 7) (.load 4 (.sub (.reg 7) (.const 1))) (.const 0))) <|
    .seq (.setReg 9 (.ite (.lt (.reg 7) (.reg 1)) (.load 4 (.reg 7)) (.reg 2))) <|
    .seq (.call [.reg 0, .const 0, .reg 6, .reg 8, .reg 9] [2, 0] [10] []
      coleBracketScanProg) <|
    .seq (.setReg 11 (.add (.reg 3) (.add (.reg 5) (.reg 10)))) <|
    .seq (.setReg 12 (.ite (.reg 4) (.reg 10) (.reg 5))) <|
    .seq (.parWrite 13 (.const 1) (.const 1) 5 (.reg 11) (.reg 6)) <|
    .parWrite 13 (.const 1) (.const 1) 6 (.reg 11) (.reg 12)

/-- Exact CREW specification of `coleScatterHalfProg`: scatters `Xnew[j]` into
`L_next[baseCur + j + rankOf Ynew Xnew[j]]` and writes `j` (when `isB = 0`) or
`rankOf Ynew Xnew[j]` (when `isB ≠ 0`) into `rA_next[baseCur + j + rankOf Ynew Xnew[j]]`. -/
theorem eval_coleScatterHalfProg {w : ℕ} {s : PRAMState} {Yold Xnew Ynew Lold : List ℕ}
    (hw : 4 ≤ w)
    (hk : s.env 0 < 2 ^ w)
    (hLenOld : s.env 1 = Lold.length)
    (hLenX : s.env 2 = Xnew.length) (hLenY : s.env 2 = Ynew.length)
    (hBase : s.env 3 + (Xnew.length + Ynew.length) < 2 ^ w)
    (hFitOld : Lold.length + 2 < 2 ^ w)
    (hFitIsB : s.env 4 < 2 ^ w)
    (hDisjArr :
      s.arrEnv 5 ≠ s.arrEnv 6 ∧
      s.arrEnv 5 ≠ s.arrEnv 0 ∧ s.arrEnv 5 ≠ s.arrEnv 1 ∧ s.arrEnv 5 ≠ s.arrEnv 2 ∧
      s.arrEnv 5 ≠ s.arrEnv 3 ∧ s.arrEnv 5 ≠ s.arrEnv 4 ∧
      s.arrEnv 6 ≠ s.arrEnv 0 ∧ s.arrEnv 6 ≠ s.arrEnv 1 ∧ s.arrEnv 6 ≠ s.arrEnv 2 ∧
      s.arrEnv 6 ≠ s.arrEnv 3 ∧ s.arrEnv 6 ≠ s.arrEnv 4)
    (hkeysFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w)
    (hXMem : ∀ j (hj : j < Xnew.length), s.mem (s.arrEnv 1) j = Xnew[j]'hj)
    (hXFit : ∀ j (hj : j < Xnew.length), Xnew[j]'hj < 2 ^ w)
    (hYMem : ∀ j (hj : j < Ynew.length), s.mem (s.arrEnv 2) j = Ynew[j]'hj)
    (hYFit : ∀ j (hj : j < Ynew.length), Ynew[j]'hj < 2 ^ w)
    (hXPw : Xnew.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hYPw : Ynew.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hYoldPw : Yold.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hLoldPw : Lold.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 0)) a b = true))
    (hSubY : ∀ a ∈ Yold, a ∈ Lold)
    (hCovY : GoodCover (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Yold Ynew)
    (hqX : ∀ j < Xnew.length,
      let q := s.mem (s.arrEnv 3) j
      ∃ hq : q ≤ Lold.length,
        (if h0 : 0 < q then rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Xnew
          (Lold[q - 1]'(by omega)) else 0) ≤ j ∧
        j < (if hlt : q < Lold.length then rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Xnew
          (Lold[q]'hlt) else Xnew.length))
    (hrYMem : ∀ q (hq : q < Lold.length),
      s.mem (s.arrEnv 4) q =
        rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Ynew (Lold[q]'hq)) :
    ∃ mem' W D R_set T_set,
      Eval .crew w coleScatterHalfProg s { s with mem := mem', nextArr := s.nextArr + 1 }
        W D R_set T_set ∧
      (∀ j (hj : j < Xnew.length),
        let r := rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Ynew (Xnew[j]'hj)
        mem' (s.arrEnv 5) (s.env 3 + (j + r)) = Xnew[j]'hj ∧
        mem' (s.arrEnv 6) (s.env 3 + (j + r)) = (if s.env 4 ≠ 0 then r else j)) ∧
      (∀ aid idx,
        ((aid ≠ s.arrEnv 5 ∧ aid ≠ s.arrEnv 6) ∨
          ∀ j (hj : j < Xnew.length),
            idx ≠ s.env 3 +
              (j + rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 0))) Ynew (Xnew[j]'hj))) →
        mem' aid idx = s.mem aid idx) ∧
      (∀ p, T_set p →
        (p.1 = s.arrEnv 5 ∨ p.1 = s.arrEnv 6) ∧
        s.env 3 ≤ p.2 ∧ p.2 < s.env 3 + (Xnew.length + Ynew.length)) ∧
      (∀ p, R_set p →
        (p.1 = s.arrEnv 0 ∧ p.2 < s.env 0) ∨
        (p.1 = s.arrEnv 1 ∧ p.2 < Xnew.length) ∨
        (p.1 = s.arrEnv 2 ∧ p.2 < Ynew.length) ∨
        (p.1 = s.arrEnv 3 ∧ p.2 < Xnew.length) ∨
        (p.1 = s.arrEnv 4 ∧ p.2 < Lold.length)) ∧
      W ≤ 340 * (Xnew.length + 1) ∧ D ≤ 340 := by
  set k := s.env 0
  set keys := s.arrEnv 0
  set lt := coleLt k (s.mem keys)
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  let posF (j : ℕ) : ℕ :=
    if hj : j < Xnew.length then j + rankOf lt Ynew (Xnew[j]'hj) else 0
  have hposInj : ∀ j₁ (h1 : j₁ < Xnew.length) j₂ (h2 : j₂ < Xnew.length),
      posF j₁ = posF j₂ → j₁ = j₂ := by
    intro j₁ h1 j₂ h2 hEq
    simp only [posF, h1, h2, dite_true] at hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := rankOf_mono_of_lt (L := Ynew) lt (fun _ _ _ ↦ coleLt_trans)
        (List.pairwise_iff_getElem.mp hXPw j₁ j₂ h1 h2 hlt)
      omega
    · have := rankOf_mono_of_lt (L := Ynew) lt (fun _ _ _ ↦ coleLt_trans)
        (List.pairwise_iff_getElem.mp hXPw j₂ j₁ h2 h1 hgt)
      omega
  let Post (j : ℕ) (st : PRAMState) : Prop :=
    ∃ hj : j < Xnew.length,
      let r := rankOf lt Ynew (Xnew[j]'hj)
      st.mem (s.arrEnv 5) (s.env 3 + (j + r)) = Xnew[j]'hj ∧
      st.mem (s.arrEnv 6) (s.env 3 + (j + r)) = (if s.env 4 ≠ 0 then r else j)
  let Rj (_ : ℕ) (p : ArrId × ℕ) : Prop :=
    (p.1 = keys ∧ p.2 < k) ∨
    (p.1 = s.arrEnv 1 ∧ p.2 < Xnew.length) ∨
    (p.1 = s.arrEnv 2 ∧ p.2 < Ynew.length) ∨
    (p.1 = s.arrEnv 3 ∧ p.2 < Xnew.length) ∨
    (p.1 = s.arrEnv 4 ∧ p.2 < Lold.length)
  let Tj (j : ℕ) (p : ArrId × ℕ) : Prop :=
    (p.1 = s.arrEnv 5 ∨ p.1 = s.arrEnv 6) ∧ p.2 = s.env 3 + posF j
  have hPar := Eval.parFor_of_spec (mode := .crew) (w := w) (var := 5)
    (countExpr := .reg 2)
    (body :=
      .seq (.setReg 6 (.load 1 (.reg 5))) <|
      .seq (.setReg 7 (.load 3 (.reg 5))) <|
      .seq (.setReg 8 (.ite (.reg 7) (.load 4 (.sub (.reg 7) (.const 1))) (.const 0))) <|
      .seq (.setReg 9 (.ite (.lt (.reg 7) (.reg 1)) (.load 4 (.reg 7)) (.reg 2))) <|
      .seq (.call [.reg 0, .const 0, .reg 6, .reg 8, .reg 9] [2, 0] [10] []
        coleBracketScanProg) <|
      .seq (.setReg 11 (.add (.reg 3) (.add (.reg 5) (.reg 10)))) <|
      .seq (.setReg 12 (.ite (.reg 4) (.reg 10) (.reg 5))) <|
      .seq (.parWrite 13 (.const 1) (.const 1) 5 (.reg 11) (.reg 6)) <|
      .parWrite 13 (.const 1) (.const 1) 6 (.reg 11) (.reg 12))
    (s := s) (WExpr.fits_reg (by omega))
    Post (fun _ ↦ 335) (fun _ ↦ 335) Rj Tj
    (by
      intro j hj'
      have hj : j < Xnew.length := by simpa [hLenX] using hj'
      refine ⟨by omega, ?_⟩
      set x := Xnew[j]'hj
      have hxFit : x < 2 ^ w := hXFit j hj
      set q := s.mem (s.arrEnv 3) j
      rcases hqX j hj with ⟨hqLe, hqGe, hqLt⟩
      have hCross := rankOf_in_cross_bracket (Bnew := Ynew) (coleLt_irrefl k _)
        (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _) hXPw hqLe hj hqGe hqLt
      have hBrY := bracket_by_oldList (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans)
        (coleLt_total k _) hYoldPw hLoldPw hSubY hCovY hqLe
      set loY := if h0 : 0 < q then rankOf lt Ynew (Lold[q - 1]'(by omega)) else 0
      set hiY := if hlt : q < Lold.length then rankOf lt Ynew (Lold[q]'hlt) else Ynew.length
      set r := rankOf lt Ynew x
      have hrLeY : r ≤ Ynew.length := rankOf_le_length lt Ynew x
      have hposEq : posF j = j + r := by simp [posF, hj, x, r]
      let u0 : PRAMState :=
        { s with
          env := Function.update s.env 5 j
          scope := j :: s.nextArr :: s.scope
          nextArr := 0 }
      let u1 := u0.setReg 6 x
      have hU1 : Eval .crew w (.setReg 6 (.load 1 (.reg 5))) u0 u1 2 2
          (fun p ↦ p = (s.arrEnv 1, j)) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_load (WExpr.fits_reg (by simp [u0]; omega))
            (by simp only [WExpr.eval_reg, u0, Function.update_self, hXMem j hj]; exact hxFit))
          (by simp [u0, hXMem j hj, x])
          (by funext p; simp [u0])
      let u2 := u1.setReg 7 q
      have hU2 : Eval .crew w (.setReg 7 (.load 3 (.reg 5))) u1 u2 2 2
          (fun p ↦ p = (s.arrEnv 3, j)) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_load (WExpr.fits_reg (by simp [u1, u0]; omega))
            (by
              simp only [WExpr.eval_reg, u1, u0, PRAMState.setReg_mem, PRAMState.setReg_env,
                  PRAMState.setReg_arrEnv, Function.update_self,
                  Function.update_of_ne (by decide : (5 : ℕ) ≠ 6)]
              change q < 2 ^ w; omega))
          (by simp [u1, u0, q])
          (by funext p; simp [u1, u0])
      have hu2_1 : u2.env 1 = Lold.length := by simp [u2, u1, u0, hLenOld]
      have hu2_2 : u2.env 2 = Ynew.length := by simp [u2, u1, u0, hLenY]
      have hu2_7 : u2.env 7 = q := by simp [u2]
      let u3 := u2.setReg 8 loY
      have hU3 : Eval .crew w (.setReg 8 (.ite (.reg 7)
            (.load 4 (.sub (.reg 7) (.const 1))) (.const 0))) u2 u3 7 7
          (fun p ↦ if q ≠ 0 then p = (s.arrEnv 4, q - 1) else False) (fun _ ↦ False) :=
        Eval.setReg_eq (v := loY)
          (WExpr.fits_ite (WExpr.fits_reg (by rw [hu2_7]; omega))
            (fun hne ↦ by
              have hpos : 0 < q := by simp only [WExpr.eval_reg, hu2_7] at hne; omega
              refine WExpr.fits_load (WExpr.fits_sub (WExpr.fits_reg (by rw [hu2_7]; omega))
                (WExpr.fits_const (by omega))) ?_
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub,
                  hu2_7]
              change s.mem (s.arrEnv 4) (q - 1) < 2 ^ w
              rw [hrYMem (q - 1) (by omega)]
              have := rankOf_le_length lt Ynew (Lold[q - 1]'(by omega)); omega)
            (fun _ ↦ WExpr.fits_const (by omega)))
          (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WExpr.eval_ite, WordBinOp.eval_sub, hu2_7]
            by_cases h0 : 0 < q
            · have hne : q ≠ 0 := by omega
              simp only [hne, ne_eq, not_false_eq_true, ite_true, loY, h0, dite_true]
              exact hrYMem (q - 1) (by omega)
            · have hz : q = 0 := by omega
              simp [hz, loY])
          (by
            funext p
            simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
                WExpr.reads_ite, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                WordBinOp.eval_sub, hu2_7, false_or, or_false]
            change (if q ≠ 0 then p = (s.arrEnv 4, q - 1) else False) = _
            rfl)
      have hu3_1 : u3.env 1 = Lold.length := by simp [u3, hu2_1]
      have hu3_2 : u3.env 2 = Ynew.length := by simp [u3, hu2_2]
      have hu3_7 : u3.env 7 = q := by simp [u3, hu2_7]
      let u4 := u3.setReg 9 hiY
      have hU4 : Eval .crew w (.setReg 9 (.ite (.lt (.reg 7) (.reg 1))
            (.load 4 (.reg 7)) (.reg 2))) u3 u4 7 7
          (fun p ↦ if q < Lold.length then p = (s.arrEnv 4, q) else False) (fun _ ↦ False) :=
        Eval.setReg_eq (v := hiY)
          (WExpr.fits_ite
            (WExpr.fits_lt (w := w) (by omega)
              (WExpr.fits_reg (by rw [hu3_7]; omega)) (WExpr.fits_reg (by rw [hu3_1]; omega)))
            (fun hne ↦ by
              have hlt : q < Lold.length := by
                simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, hu3_7, hu3_1] at hne
                by_contra hn; simp [hn] at hne
              refine WExpr.fits_load (WExpr.fits_reg (by rw [hu3_7]; omega)) ?_
              simp only [WExpr.eval_reg, hu3_7]
              change s.mem (s.arrEnv 4) q < 2 ^ w
              rw [hrYMem q hlt]; have := rankOf_le_length lt Ynew (Lold[q]'hlt); omega)
            (fun _ ↦ WExpr.fits_reg (by rw [hu3_2]; omega)))
          (by
            simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
                WordBinOp.eval_lt, hu3_1, hu3_2, hu3_7]
            by_cases hlt : q < Lold.length
            · simp only [hlt, ite_true, ne_eq, one_ne_zero, not_false_eq_true, hiY, dite_true]
              exact hrYMem q hlt
            · simp [hlt, hiY])
          (by
            funext p
            simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.reads_ite,
                WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, hu3_1, hu3_7, false_or,
                or_false]
            by_cases hlt : q < Lold.length <;> simp [hlt, u3, u2, u1, u0])
      let argsC : List WExpr := [.reg 0, .const 0, .reg 6, .reg 8, .reg 9]
      let c0 : PRAMState :=
        { mem := u4.mem
          env := fun i ↦ (argsC.map (WExpr.eval w u4.mem u4.arrEnv u4.env)).getD i 0
          arrEnv := fun i ↦ u4.arrEnv ([2, 0].getD i 0)
          scope := u4.nextArr :: u4.scope
          nextArr := 0 }
      have hu4_0 : u4.env 0 = k := by simp [u4, u3, u2, u1, u0, k]
      have hu4_6 : u4.env 6 = x := by simp [u4, u3, u2, u1]
      have hu4_8 : u4.env 8 = loY := by simp [u4, u3]
      have hu4_9 : u4.env 9 = hiY := by simp [u4]
      have hc0_e0 : c0.env 0 = k := by simp [c0, argsC, hu4_0]
      have hc0_e1 : c0.env 1 = 0 := by simp [c0, argsC]
      have hc0_e2 : c0.env 2 = x := by simp [c0, argsC, hu4_6]
      have hc0_e3 : c0.env 3 = loY := by simp [c0, argsC, hu4_8]
      have hc0_e4 : c0.env 4 = hiY := by simp [c0, argsC, hu4_9]
      have hc0_a0 : c0.arrEnv 0 = s.arrEnv 2 := rfl
      have hc0_a1 : c0.arrEnv 1 = keys := rfl
      have hc0_mem : c0.mem = s.mem := rfl
      rcases eval_coleBracketScanProg (w := w) (s := c0) (B := Ynew) (by omega)
          (hc0_e0 ▸ hk) (by rw [hc0_e1]; omega) (hc0_e2 ▸ hxFit)
          (by simpa [hc0_e0, hc0_e2, hc0_e3, hc0_a1, hc0_mem] using hCross.1)
          (by simpa [hc0_e0, hc0_e2, hc0_e4, hc0_a1, hc0_mem] using hCross.2)
          (hc0_e4 ▸ hBrY.2.1)
          (by simpa [hc0_e0, hc0_a1, hc0_mem] using hYPw)
          (fun i hi ↦ by simpa [hc0_e1, hc0_a0, hc0_mem] using hYMem i hi)
          hYFit (by simpa [hc0_e0, hc0_a1, hc0_mem] using hkeysFit) with
        ⟨c1, WC, DC, RC, TC, hEvalC, hCmem, _, _, _, hCres, hTC, hRC, hWC, hDC⟩
      let u5 : PRAMState :=
        { mem := c1.mem
          env := writeRegs u4.env [10] ((List.range 1).map c1.env)
          arrEnv := writeRegs u4.arrEnv [] ((List.range 0).map c1.arrEnv)
          scope := u4.scope
          nextArr := u4.nextArr + 1 }
      have hU5 : Eval .crew w (.call argsC [2, 0] [10] [] coleBracketScanProg)
          u4 u5 (1 + 5 + WC) (1 + 1 + DC)
          (fun p ↦ (∃ e ∈ argsC, e.Reads w u4.mem u4.arrEnv u4.env p) ∨ RC p) TC := by
        have h := Eval.call (mode := .crew) (w := w) (argExprs := argsC) (arrArgs := [2, 0])
          (retRegs := [10]) (retArrs := []) (body := coleBracketScanProg)
          (by
            intro e he
            simp only [argsC, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl
            · exact WExpr.fits_reg (hu4_0 ▸ hk)
            · exact WExpr.fits_const (by omega)
            · exact WExpr.fits_reg (hu4_6 ▸ hxFit)
            · exact WExpr.fits_reg (by rw [hu4_8]; omega)
            · exact WExpr.fits_reg (by rw [hu4_9]; omega))
          hEvalC
        simpa [u5, argsC] using h
      have hu5_3 : u5.env 3 = s.env 3 := by
        simp [u5, u4, u3, u2, u1, u0]
      have hu5_4 : u5.env 4 = s.env 4 := by
        simp [u5, u4, u3, u2, u1, u0]
      have hu5_5 : u5.env 5 = j := by
        simp [u5, u4, u3, u2, u1, u0]
      have hu5_6 : u5.env 6 = x := by simp [u5, hu4_6]
      have hu5_10 : u5.env 10 = r := by
        simpa [u5, hc0_e0, hc0_e2, hc0_a1, hc0_mem] using hCres
      let u6 := u5.setReg 11 (s.env 3 + (j + r))
      have hU6 : Eval .crew w (.setReg 11 (.add (.reg 3) (.add (.reg 5) (.reg 10)))) u5 u6 5 5
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_add (WExpr.fits_reg (by rw [hu5_3]; omega))
            (WExpr.fits_add (WExpr.fits_reg (by rw [hu5_5]; omega))
              (WExpr.fits_reg (by rw [hu5_10]; omega))
              (by simp only [WExpr.eval_reg, hu5_5, hu5_10]; omega))
            (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, hu5_3, hu5_5,
                hu5_10]; omega))
          (by simp [hu5_3, hu5_5, hu5_10])
          (by funext p; simp)
      have hu6_4 : u6.env 4 = s.env 4 := by simp [u6, hu5_4]
      have hu6_5 : u6.env 5 = j := by simp [u6, hu5_5]
      have hu6_6 : u6.env 6 = x := by simp [u6, hu5_6]
      have hu6_10 : u6.env 10 = r := by simp [u6, hu5_10]
      have hu6_11 : u6.env 11 = s.env 3 + (j + r) := by simp [u6]
      let rVal := if s.env 4 ≠ 0 then r else j
      let u7 := u6.setReg 12 rVal
      have hU7 : Eval .crew w (.setReg 12 (.ite (.reg 4) (.reg 10) (.reg 5))) u6 u7 4 4
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq (v := rVal)
          (WExpr.fits_ite (WExpr.fits_reg (hu6_4 ▸ hFitIsB))
            (fun _ ↦ WExpr.fits_reg (by rw [hu6_10]; omega))
            (fun _ ↦ WExpr.fits_reg (by rw [hu6_5]; omega)))
          (by simp [hu6_4, hu6_5, hu6_10, rVal])
          (by
            funext p
            refine propext ?_
            simp only [WExpr.reads_ite, WExpr.reads_reg, false_or]
            split_ifs <;> exact Iff.rfl)
      have hu7_6 : u7.env 6 = x := by simp [u7, hu6_6]
      have hu7_11 : u7.env 11 = s.env 3 + (j + r) := by simp [u7, hu6_11]
      have hu7_12 : u7.env 12 = rVal := by simp [u7]
      have hu7_a5 : u7.arrEnv 5 = s.arrEnv 5 := rfl
      have hu7_a6 : u7.arrEnv 6 = s.arrEnv 6 := rfl
      rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 13) (arrReg := 5)
          (countExpr := .const 1) (condExpr := .const 1)
          (idxExpr := .reg 11) (valExpr := .reg 6) (s := u7)
          (WExpr.fits_const (by omega))
          (fun t ht ↦ by
            simp only [WExpr.eval_const] at ht
            exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
              ⟨WExpr.fits_reg (by simp [hu7_11]; omega),
               WExpr.fits_reg (by simp [hu7_6, hxFit])⟩⟩)
          (fun t₁ ht₁ t₂ ht₂ _ _ _ ↦ by simp only [WExpr.eval_const] at ht₁ ht₂; omega) with
        ⟨mem8, hU8, hw8, ho8⟩
      let u8 : PRAMState := { u7 with mem := mem8 }
      rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 13) (arrReg := 6)
          (countExpr := .const 1) (condExpr := .const 1)
          (idxExpr := .reg 11) (valExpr := .reg 12) (s := u8)
          (WExpr.fits_const (by omega))
          (fun t ht ↦ by
            simp only [WExpr.eval_const] at ht
            exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
              ⟨WExpr.fits_reg (by simp [u8, hu7_11]; omega),
               WExpr.fits_reg (by simp [u8, hu7_12, rVal]; split_ifs <;> omega)⟩⟩)
          (fun t₁ ht₁ t₂ ht₂ _ _ _ ↦ by simp only [WExpr.eval_const] at ht₁ ht₂; omega) with
        ⟨mem9, hU9, hw9, ho9⟩
      let u9 : PRAMState := { u8 with mem := mem9 }
      have hu9_L : u9.mem (s.arrEnv 5) (s.env 3 + (j + r)) = x := by
        change mem9 (s.arrEnv 5) _ = x
        rw [ho9 _ _ (Or.inl (by rw [show u8.arrEnv 6 = s.arrEnv 6 from hu7_a6]; exact hDisjArr.1))]
        have hw := hw8 0 (by simp) (by simp)
        simpa [hu7_a5, hu7_11, hu7_6] using hw
      have hu9_rA : u9.mem (s.arrEnv 6) (s.env 3 + (j + r)) = rVal := by
        have hw := hw9 0 (by simp) (by simp)
        change mem9 (s.arrEnv 6) (s.env 3 + (j + r)) = rVal
        rw [show u8.arrEnv 6 = s.arrEnv 6 from hu7_a6] at hw
        simpa [u8, hu7_11, hu7_12] using hw
      have hBody := Eval.seq hU1 (Eval.seq hU2 (Eval.seq hU3 (Eval.seq hU4 (Eval.seq hU5
        (Eval.seq hU6 (Eval.seq hU7 (Eval.seq hU8 hU9)))))))
      refine ⟨u9, _, _, _, _, hBody, ⟨hj, hu9_L, hu9_rA⟩, ?_, ?_, ?_, ?_⟩
      · simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.eval_const, hc0_e3, hc0_e4] at hWC ⊢
        have := hBrY.2.2; omega
      · simp only [WExpr.cost_const, WExpr.cost_reg, hc0_e3, hc0_e4] at hDC ⊢
        have := hBrY.2.2; omega
      · intro p hp
        rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
        · right; left; cases h1; exact ⟨rfl, hj⟩
        · right; right; right; left; cases h2; exact ⟨rfl, hj⟩
        · split_ifs at h3 with hne
          right; right; right; right; cases h3; exact ⟨rfl, by omega⟩
        · split_ifs at h4 with hlt
          right; right; right; right; cases h4; exact ⟨rfl, hlt⟩
        · rcases h5 with ⟨e, he, hr⟩ | hrc
          · simp only [argsC, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl <;> simp at hr
          · rcases hRC p hrc with ⟨ha, _, hlt⟩ | ⟨ha, hlt⟩
            · right; right; left
              rw [hc0_a0] at ha; rw [hc0_e1, hc0_e4] at hlt
              exact ⟨ha, lt_of_lt_of_le (by omega) hBrY.2.1⟩
            · left; rw [hc0_a1] at ha; rw [hc0_e0] at hlt; exact ⟨ha, hlt⟩
        · exact False.elim h6
        · exact False.elim h7
        · rcases h8 with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩
          · simp at hr
          · simp at hc
          · simp at hi
          · simp at hv
        · rcases h9 with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩
          · simp at hr
          · simp at hc
          · simp at hi
          · simp at hv
      · intro p hp
        rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
        · exact False.elim h1
        · exact False.elim h2
        · exact False.elim h3
        · exact False.elim h4
        · exact False.elim (hTC p h5)
        · exact False.elim h6
        · exact False.elim h7
        · rcases h8 with ⟨ha, _, _, _, hEq⟩
          simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (11 : ℕ) ≠ 13),
              hu7_11] at hEq
          exact ⟨Or.inl (ha.trans hu7_a5), hEq.symm.trans (by rw [hposEq])⟩
        · rcases h9 with ⟨ha, _, _, _, hEq⟩
          simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (11 : ℕ) ≠ 13), u8,
              hu7_11] at hEq
          exact ⟨Or.inr (ha.trans hu7_a6), hEq.symm.trans (by rw [hposEq])⟩)
    (by
      intro j₁ hj₁' j₂ hj₂' hne p ⟨⟨_, hp1⟩, ⟨_, hp2⟩⟩
      have h1 : j₁ < Xnew.length := by simpa [hLenX] using hj₁'
      have h2 : j₂ < Xnew.length := by simpa [hLenX] using hj₂'
      have hEq : posF j₁ = posF j₂ := by omega
      exact hne (hposInj j₁ h1 j₂ h2 hEq))
    (by
      intro _ _ _ _ _ p ⟨hr, ht, _⟩
      rcases ht with ha | ha <;>
        rcases hr with ⟨hr', _⟩ | ⟨hr', _⟩ | ⟨hr', _⟩ | ⟨hr', _⟩ | ⟨hr', _⟩
      · exact hDisjArr.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.2.2.2.1 (ha.symm.trans hr')
      · exact hDisjArr.2.2.2.2.2.2.2.2.2.2 (ha.symm.trans hr'))
  rcases hPar with ⟨mem', stF, W, D, R_set, T_set, hEv, hPost, hWr, hUnch, hW, hD, hR, hT⟩
  have hCnt : (WExpr.reg 2).eval w s.mem s.arrEnv s.env = Xnew.length := hLenX
  simp only [hCnt] at hPost hWr hUnch hW hD hR hT
  refine ⟨mem', W, D, R_set, T_set, hEv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hposEq : posF j = j + rankOf lt Ynew (Xnew[j]'hj) := by simp [posF, hj]
    rcases hPost j hj with ⟨_, h1, h2⟩
    constructor
    · rw [hWr j hj (s.arrEnv 5) _ ⟨Or.inl rfl, by rw [hposEq]⟩]; exact h1
    · rw [hWr j hj (s.arrEnv 6) _ ⟨Or.inr rfl, by rw [hposEq]⟩]; exact h2
  · intro aid idx hcond
    exact hUnch aid idx (fun j hj ⟨ha, hidx⟩ ↦ by
      rcases hcond with ⟨h5, h6⟩ | hne
      · exact ha.elim h5 h6
      · have hposEq : posF j = j + rankOf lt Ynew (Xnew[j]'hj) := by simp [posF, hj]
        exact hne j hj (hposEq ▸ hidx))
  · intro p hp
    rcases hT p hp with ⟨j, hj, ha, hidx⟩
    have hposEq : posF j = j + rankOf lt Ynew (Xnew[j]'hj) := by simp [posF, hj]
    have hrLe := rankOf_le_length lt Ynew (Xnew[j]'hj)
    exact ⟨ha, by omega, by omega⟩
  · intro p hp
    rcases hR p hp with hr | ⟨_, _, hres⟩
    · simp at hr
    · exact hres
  · rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at hW
    simp at hW; omega
  · have hsup : (Finset.range Xnew.length).sup (fun _ ↦ 335) ≤ 335 :=
      Finset.sup_le (fun _ _ ↦ le_refl _)
    simp at hD; omega

end Papers.arxiv_2608_08296
