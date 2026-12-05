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


public import Papers.arxiv_2608_08296.ColeLayout
import Mathlib.Tactic.IntervalCases

/-!
# Height-Level Workers for Cole's Parallel Merge Sort

This module implements and verifies the two core height-level CREW PRAM workers used in each stage
of Cole's (1988) pipelined parallel merge sort:
- `coleHeightCopyProg`: copies completed lists and populates `rSup_next` (`2 * p + 1`) at stages
  `t = 3 * i + 1` and `t = 3 * i + 2`;
- `coleHeightMergeBodyProg`: launches `coleNodeMergeProg` in parallel across all `2^(h - i)` nodes
  at an active height `i` (`1 ≤ i ≤ h`, `2 * i < t ≤ 3 * i`).

## Main definitions

- `coleHeightCopyProg`: CREW completed-height copy and rank-update worker.
- `coleHeightMergeBodyProg`: CREW parallel node-merge loop across a single active height.

## Main results

- `eval_coleHeightCopyProg`: `O(coleHeightSpan h t i)` work, `O(1)` depth CREW spec.
- `eval_coleHeightMergeBodyProg`: `O(coleHeightSpan h t i)` work, `O(1)` depth CREW spec.
-/

public section

namespace Papers.arxiv_2608_08296

/-- Completed-height worker for `i ≥ 1` at `t = 3 * i + 1` or `t = 3 * i + 2`.
Inputs: `reg 1 = h`, `reg 2 = P`, `reg 3 = t`, `reg 4 = i`.
Arrays: `1 = L_prev`, `4 = L_next`, `6 = rSup_next`. -/
def coleHeightCopyProg : PRAMProg :=
  .seq (.setReg 5 (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4))) <|
  .seq (.setReg 6 (coleStageOffExpr (.reg 1) (.reg 2) (.sub (.reg 3) (.const 1)) (.reg 4))) <|
  .seq (.parWrite 10 (.reg 2) (.const 1) 4 (.add (.reg 5) (.reg 10))
    (.load 1 (.add (.reg 6) (.reg 10)))) <|
  .ifNz (.lt (.reg 4) (.reg 1))
    (.seq (.setReg 7 (coleSupSizeExpr (.reg 4) (.reg 3))) <|
     .seq (.setReg 8 (.shl (.const 1) (.reg 4))) <|
     .seq (.setReg 9 (.mul (.shl (.const 1) (.sub (.reg 1) (.reg 4))) (.reg 7))) <|
     .parWrite 10 (.reg 9) (.const 1) 6
       (.add (.reg 5)
         (.add (.mul (.div (.reg 10) (.reg 7)) (.reg 8)) (.mod (.reg 10) (.reg 7))))
       (.add (.mul (.const 2) (.mod (.reg 10) (.reg 7))) (.const 1)))
    .skip

/-- Active-height merge body assuming registers `5..15` are precomputed:
`reg 5 = offCur`, `reg 6 = offPrev`, `reg 7 = offChPrev`, `reg 8 = szCur`, `reg 9 = szOld`,
`reg 10 = szChPrev`, `reg 11 = szAOld`, `reg 12 = szANew`, `reg 13 = cStride`,
`reg 14 = szSupCur`, `reg 15 = nNodes (= 2^(h - i))`. -/
def coleHeightMergeBodyProg : PRAMProg :=
  .parFor 16 (.reg 15)
    (.call
      [.reg 0, .reg 9, .reg 11, .reg 12,
       .add (.reg 6) (.mul (.reg 16) (.reg 9)),
       .add (.reg 7) (.mul (.mul (.const 2) (.reg 16)) (.reg 10)),
       .add (.reg 7) (.mul (.add (.mul (.const 2) (.reg 16)) (.const 1)) (.reg 10)),
       .reg 13,
       .add (.reg 5) (.mul (.reg 16) (.reg 8)),
       .reg 14]
      [0, 1, 2, 3, 4, 5, 6] [] [] coleNodeMergeProg)

private theorem coleHeightCopy_work_arith {P nSup cO cS c1 c2 : ℕ}
    (hnSup : nSup ≤ P) (hP : 1 ≤ P) (hcO : cO ≤ 100) (hcS : cS ≤ 30)
    (hc1 : c1 ≤ 10) (hc2 : c2 ≤ 25) :
    cO + (cO + ((1 + max 1 P * c1) +
      (3 + (cS + (3 + (7 + (1 + max 1 nSup * c2))))))) ≤ 6000 * P := by
  have h1 : max 1 P * c1 ≤ P * 10 := by
    rw [max_eq_right hP]; exact Nat.mul_le_mul_left P hc1
  have h2 : max 1 nSup * c2 ≤ P * 25 := by
    have : max 1 nSup ≤ P := by omega
    exact le_trans (Nat.mul_le_mul_left _ hc2) (Nat.mul_le_mul_right 25 this)
  omega

private theorem coleHeightCopy_work_arith_root {P cO c1 : ℕ}
    (hP : 1 ≤ P) (hcO : cO ≤ 100) (hc1 : c1 ≤ 10) :
    cO + (cO + ((1 + max 1 P * c1) + (3 + 0))) ≤ 6000 * P := by
  have h1 : max 1 P * c1 ≤ P * 10 := by
    rw [max_eq_right hP]; exact Nat.mul_le_mul_left P hc1
  omega

/-- Exact CREW specification of `coleHeightCopyProg` for completed height `i ≥ 1` at
`t = 3 * i + 1` or `t = 3 * i + 2`. -/
theorem eval_coleHeightCopyProg {w : ℕ} {s : PRAMState} {k h t i : ℕ}
    (hw : 4 ≤ w) (h4P : 4 * 2 ^ h < 2 ^ w) (hht : h + t + 2 < 2 ^ w) (h3h : 3 * h + 3 < 2 ^ w)
    (he1 : s.env 1 = h) (he2 : s.env 2 = 2 ^ h) (he3 : s.env 3 = t) (he4 : s.env 4 = i)
    (hi1 : 1 ≤ i) (hih : i ≤ h) (ht : t = 3 * i + 1 ∨ t = 3 * i + 2)
    (hOutDisj : s.arrEnv 4 ≠ s.arrEnv 6 ∧ s.arrEnv 4 ≠ s.arrEnv 1 ∧ s.arrEnv 6 ≠ s.arrEnv 1)
    (hInv : ColeStageInv k (s.mem (s.arrEnv 0)) h (t - 1) s.mem
      (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)) :
    ∃ s' W D R T,
      Eval .crew w coleHeightCopyProg s s' W D R T ∧
      s'.scope = s.scope ∧
      (∀ u < 2 ^ (h - i), ∀ p (hp : p < coleListSize i t),
        s'.mem (s.arrEnv 4) (coleStageOff h t i + u * coleListSize i t + p) =
          (coleList (coleLt k (s.mem (s.arrEnv 0))) i u t)[p]'(by rw [length_coleList]; exact hp)) ∧
      (∀ _ : i < h, ∀ u < 2 ^ (h - i), ∀ p (hp : p < coleSupSize i t),
        s'.mem (s.arrEnv 6) (coleStageOff h t i + u * coleListSize i t + p) =
          rankOf (coleLt k (s.mem (s.arrEnv 0)))
            (coleSup (coleLt k (s.mem (s.arrEnv 0))) i u (t + 1))
            ((coleSup (coleLt k (s.mem (s.arrEnv 0))) i u t)[p]'(by
              rw [length_coleSup _ (by omega)]; exact hp))) ∧
      (∀ p, T p →
        (p.1 = s.arrEnv 4 ∨ p.1 = s.arrEnv 6) ∧
        coleStageOff h t i ≤ p.2 ∧ p.2 < coleStageOff h t i + coleHeightSpan h t i) ∧
      (∀ p, R p → p.1 = s.arrEnv 1) ∧
      W ≤ 6000 * coleHeightSpan h t i ∧ D ≤ 300 := by
  set P := 2 ^ h
  set lt := coleLt k (s.mem (s.arrEnv 0))
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hPpos : 1 ≤ P := Nat.one_le_two_pow
  have hspan : coleHeightSpan h t i = P := by
    rw [coleHeightSpan_eq hih (by omega)]
    have hdisj : t = 3 * i + 2 ∨ t = 3 * i + 1 := ht.symm
    simp [hdisj, P]
  have hszCur : coleListSize i t = 2 ^ i := by
    rw [coleListSize_eq_if]
    simp [show i ≠ 0 by omega, show ¬ t ≤ 2 * i by omega,
      show min i (t - 2 * i) = i by omega]
  have hszPrev : coleListSize i (t - 1) = 2 ^ i := by
    rw [coleListSize_eq_if]
    simp [show i ≠ 0 by omega, show ¬ t - 1 ≤ 2 * i by omega,
      show min i (t - 1 - 2 * i) = i by omega]
  have hMulP : 2 ^ (h - i) * 2 ^ i = P := by
    rw [← pow_add, Nat.sub_add_cancel hih]
  have hoffCurLe : coleStageOff h t i + P ≤ 4 * P := by
    have := coleStageOff_add_span_le hih (by omega : t ≤ 3 * i + 2); rwa [hspan] at this
  have hoffPrevLe : coleStageOff h (t - 1) i + P ≤ 4 * P := by
    have hsp : coleHeightSpan h (t - 1) i = P := by
      rw [coleHeightSpan_eq_mul, hszPrev, hMulP]
    have := coleStageOff_add_span_le hih (by omega : t - 1 ≤ 3 * i + 2); rwa [hsp] at this
  have hOff1 := coleStageOffExpr_spec (w := w) (mem := s.mem) (arrEnv := s.arrEnv) (env := s.env)
    (hE := .reg 1) (PE := .reg 2) (tE := .reg 3) (iE := .reg 4) (h := h) (t := t) (i := i)
    hw (WExpr.fits_reg (by omega)) (WExpr.fits_reg (by omega)) (WExpr.fits_reg (by omega))
    (WExpr.fits_reg (by omega)) he1 he2 he3 he4 rfl rfl rfl rfl (by omega) h4P hht (by omega)
  let s1 := s.setReg 5 (coleStageOff h t i)
  have hE1 : Eval .crew w (.setReg 5 (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4))) s s1
      (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4)).cost
      (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4)).cost
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq hOff1.1 hOff1.2.1 (funext fun p ↦ propext ⟨hOff1.2.2 p, False.elim⟩)
  have hOff2 := coleStageOffExpr_spec (w := w) (mem := s1.mem) (arrEnv := s1.arrEnv)
    (env := s1.env) (hE := .reg 1) (PE := .reg 2) (tE := .sub (.reg 3) (.const 1)) (iE := .reg 4)
    (h := h) (t := t - 1) (i := i)
    hw (WExpr.fits_reg (by simp [s1, he1]; omega))
    (WExpr.fits_reg (by simp [s1, he2]; omega))
    (WExpr.fits_sub (WExpr.fits_reg (by simp [s1, he3]; omega))
      (WExpr.fits_const (by omega)))
    (WExpr.fits_reg (by simp [s1, he4]; omega))
    (by simp [s1, he1])
    (by simp [s1, he2, P])
    (by simp [s1, he3])
    (by simp [s1, he4])
    rfl rfl rfl rfl (by omega) h4P (by omega) (by omega)
  let s2 := s1.setReg 6 (coleStageOff h (t - 1) i)
  have hE2 : Eval .crew w
      (.setReg 6 (coleStageOffExpr (.reg 1) (.reg 2) (.sub (.reg 3) (.const 1)) (.reg 4))) s1 s2
      (coleStageOffExpr (.reg 1) (.reg 2) (.sub (.reg 3) (.const 1)) (.reg 4)).cost
      (coleStageOffExpr (.reg 1) (.reg 2) (.sub (.reg 3) (.const 1)) (.reg 4)).cost
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq hOff2.1 hOff2.2.1 (funext fun p ↦ propext ⟨hOff2.2.2 p, False.elim⟩)
  -- Copy L_next[offCur + q] := L_prev[offPrev + q] for q < P
  have hLprevFit : ∀ q < P, s.mem (s.arrEnv 1) (coleStageOff h (t - 1) i + q) < 2 ^ w := by
    intro q hq
    have hu : q / 2 ^ i < 2 ^ (h - i) := by
      have : q < 2 ^ (h - i) * 2 ^ i := hMulP.symm ▸ hq
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hp : q % 2 ^ i < coleListSize i (t - 1) := by
      rw [hszPrev]; exact Nat.mod_lt q (Nat.two_pow_pos i)
    have hEq : coleStageOff h (t - 1) i + q =
        coleStageOff h (t - 1) i + (q / 2 ^ i) * coleListSize i (t - 1) + q % 2 ^ i := by
      rw [hszPrev, add_assoc, mul_comm (q / 2 ^ i), Nat.div_add_mod]
    rw [hEq, hInv.1 i hih (by omega) (q / 2 ^ i) hu (q % 2 ^ i) hp]
    have hr := mem_coleList_range (coleLt k (s.mem (s.arrEnv 0)))
      (List.getElem_mem (l := coleList (coleLt k (s.mem (s.arrEnv 0))) i (q / 2 ^ i) (t - 1))
        (n := q % 2 ^ i) (by rw [length_coleList]; exact hp))
    have : (q / 2 ^ i + 1) * 2 ^ i ≤ 2 ^ (h - i) * 2 ^ i :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 10) (arrReg := 4)
      (countExpr := .reg 2) (condExpr := .const 1)
      (idxExpr := .add (.reg 5) (.reg 10)) (valExpr := .load 1 (.add (.reg 6) (.reg 10)))
      (s := s2) (WExpr.fits_reg (by simp [s2, s1, he2]; omega))
      (fun q hq ↦ by
        have hqP : q < P := by simpa [s2, s1, he2] using hq
        refine ⟨by omega, WExpr.fits_const (by omega), fun _ ↦ ⟨WExpr.fits_add
          (WExpr.fits_reg (by simp [s2, s1]; omega))
          (WExpr.fits_reg (by simp; omega))
          (by simp [s2, s1]; omega),
          WExpr.fits_load (WExpr.fits_add
            (WExpr.fits_reg (by simp [s2, s1]; omega))
            (WExpr.fits_reg (by simp; omega))
            (by simp [s2, s1]; omega))
            (by
              simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, s2, s1,
                  PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
                  Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 10)]
              exact hLprevFit q hqP)⟩⟩)
      (fun q₁ _ q₂ _ _ _ hEq ↦ by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, s2, s1,
            PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
            Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 10)] at hEq
        omega) with
    ⟨mem3, hE3, hw3, _⟩
  let s3 : PRAMState := { s2 with mem := mem3 }
  have hs3_L : ∀ u < 2 ^ (h - i), ∀ p (hp : p < coleListSize i t),
      s3.mem (s.arrEnv 4) (coleStageOff h t i + u * coleListSize i t + p) =
        (coleList lt i u t)[p]'(by rw [length_coleList]; exact hp) := by
    intro u hu p hp
    have hq : u * 2 ^ i + p < P := by
      have : (u + 1) * 2 ^ i ≤ 2 ^ (h - i) * 2 ^ i := Nat.mul_le_mul_right _ (by omega)
      rw [hszCur] at hp; rw [add_mul, one_mul, hMulP] at this; omega
    have hw := hw3 (u * 2 ^ i + p) (by simpa [s2, s1, he2] using hq)
      (by simp)
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add, s2, s1,
        PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv, Function.update_self,
        Function.update_of_ne (by decide : (5 : ℕ) ≠ 10),
        Function.update_of_ne (by decide : (5 : ℕ) ≠ 6),
        Function.update_of_ne (by decide : (6 : ℕ) ≠ 10)] at hw
    have hAddrCur : coleStageOff h t i + u * coleListSize i t + p =
        coleStageOff h t i + (u * 2 ^ i + p) := by rw [hszCur, add_assoc]
    have hAddrPrev : coleStageOff h (t - 1) i + (u * 2 ^ i + p) =
        coleStageOff h (t - 1) i + u * coleListSize i (t - 1) + p := by rw [hszPrev, add_assoc]
    have hFreeze : coleList lt i u (t - 1) = coleList lt i u t :=
      (coleList_eq_complete_of_ge lt (by omega)).trans
        (coleList_eq_complete_of_ge lt (by omega)).symm
    change mem3 (s.arrEnv 4) _ = _
    rw [hAddrCur, hw, hAddrPrev,
      hInv.1 i hih (by omega) u hu p (by rw [hszPrev, ← hszCur]; exact hp)]
    congr 1
  have hCondFit : (WExpr.lt (.reg 4) (.reg 1)).Fits w s3.mem s3.arrEnv s3.env :=
    WExpr.fits_lt (w := w) (by omega)
      (WExpr.fits_reg (by simp [s3, s2, s1, he4]; omega))
      (WExpr.fits_reg (by simp [s3, s2, s1, he1]; omega))
  by_cases hlt : i < h
  · -- Branch i < h: fill rSup_next
    have hCondNe : (WExpr.lt (.reg 4) (.reg 1)).eval w s3.mem s3.arrEnv s3.env ≠ 0 := by
      simp [s3, s2, s1, he4, he1, hlt]
    have hSupS := coleSupSizeExpr_spec (w := w) (mem := s3.mem) (arrEnv := s3.arrEnv)
      (env := s3.env) (iE := .reg 4) (tE := .reg 3) (i := i) (t := t) hw
      (WExpr.fits_reg (by simp [s3, s2, s1, he4]; omega))
      (WExpr.fits_reg (by simp [s3, s2, s1, he3]; omega))
      (by simp [s3, s2, s1, he4])
      (by simp [s3, s2, s1, he3])
      rfl rfl (by omega) (lt_of_le_of_lt (two_pow_le_of_le hih) (by omega))
    let s4 := s3.setReg 7 (coleSupSize i t)
    have hE4 : Eval .crew w (.setReg 7 (coleSupSizeExpr (.reg 4) (.reg 3))) s3 s4
        (coleSupSizeExpr (.reg 4) (.reg 3)).cost (coleSupSizeExpr (.reg 4) (.reg 3)).cost
        (fun _ ↦ False) (fun _ ↦ False) :=
      Eval.setReg_eq hSupS.1 hSupS.2.1 (funext fun p ↦ propext ⟨hSupS.2.2 p, False.elim⟩)
    let s5 := s4.setReg 8 (2 ^ i)
    have hE5 : Eval .crew w (.setReg 8 (.shl (.const 1) (.reg 4))) s4 s5 3 3
        (fun _ ↦ False) (fun _ ↦ False) :=
      Eval.setReg_eq
        (WExpr.fits_shl (WExpr.fits_const (by omega))
          (WExpr.fits_reg (by simp [s4, s3, s2, s1, he4]; omega))
          (by
            simp only [WExpr.eval_const, WExpr.eval_reg, s4, s3, s2, s1, PRAMState.setReg_mem,
                PRAMState.setReg_env, PRAMState.setReg_arrEnv, PRAMState.setReg_scope,
                PRAMState.setReg_nextArr, Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
                Function.update_of_ne (by decide : (4 : ℕ) ≠ 6),
                Function.update_of_ne (by decide : (4 : ℕ) ≠ 5), he4]
            rw [Nat.shiftLeft_eq, one_mul]
            exact lt_of_le_of_lt (two_pow_le_of_le hih) (by omega)))
        (by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_shl, s4, s3,
              s2, s1, PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
              PRAMState.setReg_scope, PRAMState.setReg_nextArr,
              Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
              Function.update_of_ne (by decide : (4 : ℕ) ≠ 6),
              Function.update_of_ne (by decide : (4 : ℕ) ≠ 5), he4]
          rw [Nat.shiftLeft_eq, one_mul])
        (funext fun p ↦ propext ⟨WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p, False.elim⟩)
    have hSupLe2i : coleSupSize i t ≤ 2 ^ i := by
      rw [← hszCur]; exact coleSupSize_le_coleListSize i t
    have hNSupLe : 2 ^ (h - i) * coleSupSize i t ≤ P := by
      rw [← hMulP]; exact Nat.mul_le_mul_left _ hSupLe2i
    let s6 := s5.setReg 9 (2 ^ (h - i) * coleSupSize i t)
    have hs5_1 : s5.env 1 = h := by simp [s5, s4, s3, s2, s1, he1]
    have hs5_4 : s5.env 4 = i := by simp [s5, s4, s3, s2, s1, he4]
    have hs5_7 : s5.env 7 = coleSupSize i t := by simp [s5, s4]
    have hE6 : Eval .crew w
        (.setReg 9 (.mul (.shl (.const 1) (.sub (.reg 1) (.reg 4))) (.reg 7))) s5 s6 7 7
        (fun _ ↦ False) (fun _ ↦ False) :=
      Eval.setReg_eq
        (WExpr.fits_mul
          (WExpr.fits_shl (WExpr.fits_const (by omega))
            (WExpr.fits_sub (WExpr.fits_reg (by rw [hs5_1]; omega))
              (WExpr.fits_reg (by rw [hs5_4]; omega)))
            (by
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub,
                  hs5_1, hs5_4]
              rw [Nat.shiftLeft_eq, one_mul]
              exact lt_of_le_of_lt (two_pow_le_of_le (Nat.sub_le h i)) (by omega)))
          (WExpr.fits_reg (by
            rw [hs5_7]; have : 2 ^ i ≤ P := two_pow_le_of_le hih; omega))
          (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_shl,
                WordBinOp.eval_sub, hs5_1, hs5_4, hs5_7]
            rw [Nat.shiftLeft_eq, one_mul]; omega))
        (by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul,
              WordBinOp.eval_shl, WordBinOp.eval_sub, hs5_1, hs5_4, hs5_7]
          rw [Nat.shiftLeft_eq, one_mul])
        (funext fun p ↦ propext ⟨WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p, False.elim⟩)
    have hs6_5 : s6.env 5 = coleStageOff h t i := by
      simp [s6, s5, s4, s3, s2, s1]
    have hs6_7 : s6.env 7 = coleSupSize i t := by simp [s6, s5, s4]
    have hs6_8 : s6.env 8 = 2 ^ i := by simp [s6, s5]
    have hs6_9 : s6.env 9 = 2 ^ (h - i) * coleSupSize i t := by simp [s6]
    have h2iLeP : 2 ^ i ≤ P := two_pow_le_of_le hih
    rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 10) (arrReg := 6)
        (countExpr := .reg 9) (condExpr := .const 1)
        (idxExpr := .add (.reg 5)
          (.add (.mul (.div (.reg 10) (.reg 7)) (.reg 8)) (.mod (.reg 10) (.reg 7))))
        (valExpr := .add (.mul (.const 2) (.mod (.reg 10) (.reg 7))) (.const 1))
        (s := s6) (WExpr.fits_reg (by rw [hs6_9]; omega))
        (fun idx hidx ↦ by
          have hidx' : idx < 2 ^ (h - i) * coleSupSize i t := by
            simpa [hs6_9] using hidx
          have hSupPos : 0 < coleSupSize i t := by
            by_contra h0; simp [show coleSupSize i t = 0 by omega] at hidx'
          have hu : idx / coleSupSize i t < 2 ^ (h - i) :=
            Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hp : idx % coleSupSize i t < coleSupSize i t := Nat.mod_lt idx hSupPos
          have hmul : (idx / coleSupSize i t) * 2 ^ i + idx % coleSupSize i t < P := by
            have : (idx / coleSupSize i t + 1) * 2 ^ i ≤ 2 ^ (h - i) * 2 ^ i :=
              Nat.mul_le_mul_right _ (by omega)
            rw [add_mul, one_mul, hMulP] at this; omega
          have h2p : 2 * (idx % coleSupSize i t) + 1 < 2 ^ w := by omega
          have hdivF : (WExpr.div (.reg 10) (.reg 7)).Fits w s6.mem s6.arrEnv
              (Function.update s6.env 10 idx) :=
            WExpr.fits_div (WExpr.fits_reg (by simp; omega))
              (WExpr.fits_reg (by simp [hs6_7]; omega))
              (by simp [hs6_7]; omega)
          have hmodF : (WExpr.mod (.reg 10) (.reg 7)).Fits w s6.mem s6.arrEnv
              (Function.update s6.env 10 idx) :=
            WExpr.fits_mod (WExpr.fits_reg (by simp; omega))
              (WExpr.fits_reg (by simp [hs6_7]; omega))
              (by simp [hs6_7]; omega)
          refine ⟨by omega, WExpr.fits_const (by omega), fun _ ↦ ⟨WExpr.fits_add
            (WExpr.fits_reg (by simp [hs6_5]; omega))
            (WExpr.fits_add
              (WExpr.fits_mul hdivF (WExpr.fits_reg (by simp [hs6_8]; omega))
                (by simp [hs6_7, hs6_8]; omega))
              hmodF
              (by simp [hs6_7, hs6_8]; omega))
            (by simp [hs6_5, hs6_7, hs6_8]; omega),
            WExpr.fits_add
              (WExpr.fits_mul (WExpr.fits_const (by omega)) hmodF
                (by simp [hs6_7]; omega))
              (WExpr.fits_const (by omega))
              (by simp [hs6_7]; omega)⟩⟩)
        (fun idx₁ h1 idx₂ h2 _ _ hEq ↦ by
          have h1' : idx₁ < 2 ^ (h - i) * coleSupSize i t := by
            simpa [hs6_9] using h1
          have hSupPos : 0 < coleSupSize i t := by
            by_contra h0; simp [show coleSupSize i t = 0 by omega] at h1'
          simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, WordBinOp.eval_mul,
              WordBinOp.eval_div, WordBinOp.eval_mod, Function.update_self,
              Function.update_of_ne (by decide : (5 : ℕ) ≠ 10),
              Function.update_of_ne (by decide : (7 : ℕ) ≠ 10),
              Function.update_of_ne (by decide : (8 : ℕ) ≠ 10), hs6_5, hs6_7, hs6_8] at hEq
          have hp1 : idx₁ % coleSupSize i t < 2 ^ i :=
            lt_of_lt_of_le (Nat.mod_lt idx₁ hSupPos) hSupLe2i
          have hp2 : idx₂ % coleSupSize i t < 2 ^ i :=
            lt_of_lt_of_le (Nat.mod_lt idx₂ hSupPos) hSupLe2i
          have hqEq : idx₁ / coleSupSize i t = idx₂ / coleSupSize i t := by
            have hlin : 2 ^ i * (idx₁ / coleSupSize i t) + idx₁ % coleSupSize i t =
                2 ^ i * (idx₂ / coleSupSize i t) + idx₂ % coleSupSize i t := by
              rw [mul_comm (2 ^ i), mul_comm (2 ^ i)]; omega
            have hd := congrArg (· / 2 ^ i) hlin
            rw [Nat.mul_add_div (Nat.two_pow_pos i), Nat.mul_add_div (Nat.two_pow_pos i),
              Nat.div_eq_of_lt hp1, Nat.div_eq_of_lt hp2] at hd
            omega
          have hrEq : idx₁ % coleSupSize i t = idx₂ % coleSupSize i t := by
            rw [hqEq] at hEq; omega
          have hm1 := Nat.div_add_mod idx₁ (coleSupSize i t)
          have hm2 := Nat.div_add_mod idx₂ (coleSupSize i t)
          rw [hqEq, hrEq] at hm1; omega) with
      ⟨mem7, hE7, hw7, ho7⟩
    let s7 : PRAMState := { s6 with mem := mem7 }
    have hFull : Eval .crew w coleHeightCopyProg s s7 _ _ _ _ :=
      Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3
        (Eval.ifNz_true hCondFit hCondNe (Eval.seq hE4 (Eval.seq hE5 (Eval.seq hE6 hE7))))))
    refine ⟨s7, _, _, _, _, hFull, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu p hp
      change mem7 (s.arrEnv 4) _ = _
      rw [ho7 _ _ (Or.inl hOutDisj.1)]
      exact hs3_L u hu p hp
    · intro _ u hu p hp
      have hidx : u * coleSupSize i t + p < 2 ^ (h - i) * coleSupSize i t := by
        have : (u + 1) * coleSupSize i t ≤ 2 ^ (h - i) * coleSupSize i t :=
          Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at this; omega
      have hw := hw7 (u * coleSupSize i t + p)
        (by simpa [hs6_9] using hidx) (by simp)
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
          WordBinOp.eval_mul, WordBinOp.eval_div, WordBinOp.eval_mod, Function.update_self,
          Function.update_of_ne (by decide : (5 : ℕ) ≠ 10),
          Function.update_of_ne (by decide : (7 : ℕ) ≠ 10),
          Function.update_of_ne (by decide : (8 : ℕ) ≠ 10), hs6_5, hs6_7, hs6_8] at hw
      have hSupPos : 0 < coleSupSize i t := by omega
      rw [mul_comm u (coleSupSize i t), Nat.mul_add_div hSupPos, Nat.div_eq_of_lt hp, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hp] at hw
      change mem7 (s6.arrEnv 6) _ = _
      have hAddr : coleStageOff h t i + u * coleListSize i t + p =
          coleStageOff h t i + (u * 2 ^ i + p) := by rw [hszCur, add_assoc]
      rw [hAddr, hw]
      exact (rankOf_coleSup_completed lt (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans)
        (coleLt_total k _) ht hp).symm
    · intro p hp
      rcases hp with h | h | h | h
      · exact False.elim h
      · exact False.elim h
      · rcases h with ⟨ha, q, hq, _, hEq⟩
        have hqP : q < P := by simpa [s2, s1, he2] using hq
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, s2, s1,
            PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
            Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 10),
            Function.update_of_ne (by decide : (5 : ℕ) ≠ 6)] at hEq
        exact ⟨Or.inl ha, by omega, by rw [hspan]; omega⟩
      · rcases h with h | h | h | ⟨ha, idx, hidx, _, hEq⟩
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · have hidx' : idx < 2 ^ (h - i) * coleSupSize i t := by
            simpa [hs6_9] using hidx
          have hSupPos : 0 < coleSupSize i t := by
            by_contra h0; simp [show coleSupSize i t = 0 by omega] at hidx'
          have hu : idx / coleSupSize i t < 2 ^ (h - i) :=
            Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hmod : idx % coleSupSize i t < coleSupSize i t := Nat.mod_lt idx hSupPos
          have hmul : (idx / coleSupSize i t) * 2 ^ i + idx % coleSupSize i t < P := by
            have : (idx / coleSupSize i t + 1) * 2 ^ i ≤ 2 ^ (h - i) * 2 ^ i :=
              Nat.mul_le_mul_right _ (by omega)
            rw [add_mul, one_mul, hMulP] at this; omega
          simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, WordBinOp.eval_mul,
              WordBinOp.eval_div, WordBinOp.eval_mod, Function.update_self,
              Function.update_of_ne (by decide : (5 : ℕ) ≠ 10),
              Function.update_of_ne (by decide : (7 : ℕ) ≠ 10),
              Function.update_of_ne (by decide : (8 : ℕ) ≠ 10), hs6_5, hs6_7, hs6_8] at hEq
          exact ⟨Or.inr ha, by omega, by rw [hspan]; omega⟩
    · intro p hp
      rcases hp with h | h | h | h
      · exact False.elim h
      · exact False.elim h
      · rcases h with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩
        · simp at hr
        · simp at hc
        · simp at hi
        · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, false_or, or_false] at hv
          exact congrArg Prod.fst hv
      · rcases h with hr | h | h | h | h
        · simp at hr
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · rcases h with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩
          · simp at hr
          · simp at hc
          · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hi)
          · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hv)
    · have hL3 : (WExpr.reg 2).eval w s2.mem s2.arrEnv s2.env = P := he2
      have hL7 : (WExpr.reg 9).eval w s6.mem s6.arrEnv s6.env =
          2 ^ (h - i) * coleSupSize i t := hs6_9
      rw [hspan, hL3, hL7]
      have hcO1 : (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4)).cost ≤ 100 := by decide
      have hcO2 : (coleStageOffExpr (.reg 1) (.reg 2) (.sub (.reg 3) (.const 1)) (.reg 4)).cost ≤
          100 := by decide
      have hcS : (coleSupSizeExpr (.reg 4) (.reg 3)).cost ≤ 30 := by decide
      have h1 : (WExpr.reg 2).cost + max 1 P *
          (1 + (WExpr.const 1).cost + (WExpr.add (.reg 5) (.reg 10)).cost +
            (WExpr.load 1 (.add (.reg 6) (.reg 10))).cost) ≤ 1 + max 1 P * 10 := by
        have : 1 + (WExpr.const 1).cost + (WExpr.add (.reg 5) (.reg 10)).cost +
            (WExpr.load 1 (.add (.reg 6) (.reg 10))).cost ≤ 10 := by decide
        exact Nat.add_le_add (le_refl 1) (Nat.mul_le_mul_left (max 1 P) this)
      have h2 : (WExpr.reg 9).cost + max 1 (2 ^ (h - i) * coleSupSize i t) *
          (1 + (WExpr.const 1).cost +
            (WExpr.add (.reg 5) (.add (.mul (.div (.reg 10) (.reg 7)) (.reg 8))
              (.mod (.reg 10) (.reg 7)))).cost +
            (WExpr.add (.mul (.const 2) (.mod (.reg 10) (.reg 7))) (.const 1)).cost) ≤
          1 + max 1 (2 ^ (h - i) * coleSupSize i t) * 25 := by
        have : 1 + (WExpr.const 1).cost +
            (WExpr.add (.reg 5) (.add (.mul (.div (.reg 10) (.reg 7)) (.reg 8))
              (.mod (.reg 10) (.reg 7)))).cost +
            (WExpr.add (.mul (.const 2) (.mod (.reg 10) (.reg 7))) (.const 1)).cost ≤ 25 := by
          decide
        exact Nat.add_le_add (le_refl 1)
          (Nat.mul_le_mul_left (max 1 (2 ^ (h - i) * coleSupSize i t)) this)
      have hCondC : (WExpr.lt (.reg 4) (.reg 1)).cost = 3 := rfl
      rw [hCondC]
      have hFinal := coleHeightCopy_work_arith hNSupLe hPpos (le_refl 100) (le_refl 30)
        (le_refl 10) (le_refl 25)
      omega
    · have hCondC : (WExpr.lt (.reg 4) (.reg 1)).cost = 3 := rfl
      have hcO1 : (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4)).cost ≤ 100 := by decide
      have hcO2 : (coleStageOffExpr (.reg 1) (.reg 2) (.sub (.reg 3) (.const 1)) (.reg 4)).cost ≤
          100 := by decide
      have hcS : (coleSupSizeExpr (.reg 4) (.reg 3)).cost ≤ 30 := by decide
      have hd1 : (WExpr.reg 2).cost + 1 + (WExpr.const 1).cost +
          (WExpr.add (.reg 5) (.reg 10)).cost +
          (WExpr.load 1 (.add (.reg 6) (.reg 10))).cost ≤ 15 := by decide
      have hd2 : (WExpr.reg 9).cost + 1 + (WExpr.const 1).cost +
          (WExpr.add (.reg 5) (.add (.mul (.div (.reg 10) (.reg 7)) (.reg 8))
            (.mod (.reg 10) (.reg 7)))).cost +
          (WExpr.add (.mul (.const 2) (.mod (.reg 10) (.reg 7))) (.const 1)).cost ≤ 30 := by decide
      rw [hCondC]; omega
  · -- Branch i = h: skip rSup_next
    have hCondZ : (WExpr.lt (.reg 4) (.reg 1)).eval w s3.mem s3.arrEnv s3.env = 0 := by
      simp [s3, s2, s1, he4, he1, hlt]
    have hFull : Eval .crew w coleHeightCopyProg s s3 _ _ _ _ :=
      Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.ifNz_false hCondFit hCondZ (Eval.skip s3))))
    refine ⟨s3, _, _, _, _, hFull, rfl, hs3_L, fun hiLt ↦ absurd hiLt hlt, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases hp with h | h | h | h
      · exact False.elim h
      · exact False.elim h
      · rcases h with ⟨ha, q, hq, _, hEq⟩
        have hqP : q < P := by simpa [s2, s1, he2] using hq
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, s2, s1,
            PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
            Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 10),
            Function.update_of_ne (by decide : (5 : ℕ) ≠ 6)] at hEq
        exact ⟨Or.inl ha, by omega, by rw [hspan]; omega⟩
      · exact False.elim h
    · intro p hp
      rcases hp with h | h | h | h
      · exact False.elim h
      · exact False.elim h
      · rcases h with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩
        · simp at hr
        · simp at hc
        · simp at hi
        · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, false_or, or_false] at hv
          exact congrArg Prod.fst hv
      · rcases h with hr | h
        · simp at hr
        · exact False.elim h
    · have hL3 : (WExpr.reg 2).eval w s2.mem s2.arrEnv s2.env = P := he2
      rw [hspan, hL3]
      have hcO1 : (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4)).cost ≤ 100 := by decide
      have hcO2 : (coleStageOffExpr (.reg 1) (.reg 2) (.sub (.reg 3) (.const 1)) (.reg 4)).cost ≤
          100 := by decide
      have h1 : (WExpr.reg 2).cost + max 1 P *
          (1 + (WExpr.const 1).cost + (WExpr.add (.reg 5) (.reg 10)).cost +
            (WExpr.load 1 (.add (.reg 6) (.reg 10))).cost) ≤ 1 + max 1 P * 10 := by
        have : 1 + (WExpr.const 1).cost + (WExpr.add (.reg 5) (.reg 10)).cost +
            (WExpr.load 1 (.add (.reg 6) (.reg 10))).cost ≤ 10 := by decide
        exact Nat.add_le_add (le_refl 1) (Nat.mul_le_mul_left (max 1 P) this)
      have hCondC : (WExpr.lt (.reg 4) (.reg 1)).cost = 3 := rfl
      rw [hCondC]
      have hFinal := coleHeightCopy_work_arith_root hPpos (le_refl 100) (le_refl 10)
      omega
    · have hCondC : (WExpr.lt (.reg 4) (.reg 1)).cost = 3 := rfl
      have hcO1 : (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4)).cost ≤ 100 := by decide
      have hcO2 : (coleStageOffExpr (.reg 1) (.reg 2) (.sub (.reg 3) (.const 1)) (.reg 4)).cost ≤
          100 := by decide
      have hd1 : (WExpr.reg 2).cost + 1 + (WExpr.const 1).cost +
          (WExpr.add (.reg 5) (.reg 10)).cost +
          (WExpr.load 1 (.add (.reg 6) (.reg 10))).cost ≤ 15 := by decide
      rw [hCondC]; omega

/-- Exact CREW specification of `coleHeightMergeBodyProg` for active height `i`
(`1 ≤ i ≤ h`, `2 * i < t ≤ 3 * i`). -/
theorem eval_coleHeightMergeBodyProg {w : ℕ} {s : PRAMState} {k h t i : ℕ}
    (hw : 4 ≤ w) (hkP : k ≤ 2 ^ h) (h4P : 4 * 2 ^ h < 2 ^ w) (hP2 : 2 ^ h + 2 < 2 ^ w)
    (he0 : s.env 0 = k) (he5 : s.env 5 = coleStageOff h t i)
    (he6 : s.env 6 = coleStageOff h (t - 1) i)
    (he7 : s.env 7 = coleStageOff h (t - 1) (i - 1))
    (he8 : s.env 8 = coleListSize i t)
    (he9 : s.env 9 = coleListSize i (t - 1))
    (he10 : s.env 10 = coleListSize (i - 1) (t - 1))
    (he11 : s.env 11 = coleSupSize (i - 1) (t - 1))
    (he12 : s.env 12 = coleSupSize (i - 1) t)
    (he13 : s.env 13 = coleStride (i - 1) t)
    (he14 : s.env 14 = if i = h then 0 else coleSupSize i t)
    (he15 : s.env 15 = 2 ^ (h - i))
    (hi1 : 1 ≤ i) (hih : i ≤ h) (ht1 : 2 * i < t) (ht2 : t ≤ 3 * i)
    (hInputsNotAlloc : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hOutDisj :
      s.arrEnv 4 ≠ s.arrEnv 5 ∧ s.arrEnv 4 ≠ s.arrEnv 6 ∧ s.arrEnv 5 ≠ s.arrEnv 6 ∧
      s.arrEnv 4 ≠ s.arrEnv 0 ∧ s.arrEnv 4 ≠ s.arrEnv 1 ∧ s.arrEnv 4 ≠ s.arrEnv 2 ∧
      s.arrEnv 4 ≠ s.arrEnv 3 ∧
      s.arrEnv 5 ≠ s.arrEnv 0 ∧ s.arrEnv 5 ≠ s.arrEnv 1 ∧ s.arrEnv 5 ≠ s.arrEnv 2 ∧
      s.arrEnv 5 ≠ s.arrEnv 3 ∧
      s.arrEnv 6 ≠ s.arrEnv 0 ∧ s.arrEnv 6 ≠ s.arrEnv 1 ∧ s.arrEnv 6 ≠ s.arrEnv 2 ∧
      s.arrEnv 6 ≠ s.arrEnv 3)
    (hkeysFit : ∀ j < k, s.mem (s.arrEnv 0) j < 2 ^ w)
    (hInv : ColeStageInv k (s.mem (s.arrEnv 0)) h (t - 1) s.mem
      (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)) :
    ∃ s' W D R T,
      Eval .crew w coleHeightMergeBodyProg s s' W D R T ∧
      s'.scope = s.scope ∧
      (∀ u < 2 ^ (h - i), ∀ p (hp : p < coleListSize i t),
        s'.mem (s.arrEnv 4) (coleStageOff h t i + u * coleListSize i t + p) =
          (coleList (coleLt k (s.mem (s.arrEnv 0))) i u t)[p]'(by rw [length_coleList]; exact hp) ∧
        s'.mem (s.arrEnv 5) (coleStageOff h t i + u * coleListSize i t + p) =
          rankOf (coleLt k (s.mem (s.arrEnv 0)))
            (coleSup (coleLt k (s.mem (s.arrEnv 0))) (i - 1) (2 * u) t)
            ((coleList (coleLt k (s.mem (s.arrEnv 0))) i u t)[p]'(by
              rw [length_coleList]; exact hp))) ∧
      (∀ _ : i < h, ∀ u < 2 ^ (h - i), ∀ p (hp : p < coleSupSize i t),
        s'.mem (s.arrEnv 6) (coleStageOff h t i + u * coleListSize i t + p) =
          rankOf (coleLt k (s.mem (s.arrEnv 0)))
            (coleSup (coleLt k (s.mem (s.arrEnv 0))) i u (t + 1))
            ((coleSup (coleLt k (s.mem (s.arrEnv 0))) i u t)[p]'(by
              rw [length_coleSup _ (by omega)]; exact hp))) ∧
      (∀ p, T p →
        ((p.1 = s.arrEnv 4 ∨ p.1 = s.arrEnv 5 ∨ p.1 = s.arrEnv 6) ∧
          coleStageOff h t i ≤ p.2 ∧ p.2 < coleStageOff h t i + coleHeightSpan h t i) ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ p.2 < k) ∨ p.1 = s.arrEnv 1 ∨ p.1 = s.arrEnv 2 ∨ p.1 = s.arrEnv 3 ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      W ≤ 5600 * coleHeightSpan h t i ∧ D ≤ 1900 := by
  set P := 2 ^ h
  set lt := coleLt k (s.mem (s.arrEnv 0))
  set offCur := coleStageOff h t i
  set offPrev := coleStageOff h (t - 1) i
  set offChPrev := coleStageOff h (t - 1) (i - 1)
  set szCur := coleListSize i t
  set szOld := coleListSize i (t - 1)
  set szChPrev := coleListSize (i - 1) (t - 1)
  set szAOld := coleSupSize (i - 1) (t - 1)
  set szANew := coleSupSize (i - 1) t
  set cStride := coleStride (i - 1) t
  set szSupCur := if i = h then 0 else coleSupSize i t
  set nNodes := 2 ^ (h - i)
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hSzCurPos : 2 ≤ szCur := by
    dsimp only [szCur]; rw [coleListSize_eq_if]
    simp only [show i ≠ 0 by omega, show ¬ t ≤ 2 * i by omega, ite_false]
    have h1 : 1 ≤ min i (t - 2 * i) := by omega
    simpa using two_pow_le_of_le h1
  have hSzCurSum : szANew + szANew = szCur := by
    have := coleSupSize_add_self (i := i - 1) (t := t) (by omega)
    simpa [Nat.sub_add_cancel hi1, szANew, szCur] using this
  have hSzOldLe : szOld ≤ szCur := coleListSize_pred_le i t
  have hSzSupLe : szSupCur ≤ szCur := by
    dsimp only [szSupCur]; split_ifs
    · omega
    · exact coleSupSize_le_coleListSize i t
  have hSupBound : szSupCur = 0 ∨ 4 * szSupCur = szOld := by
    dsimp only [szSupCur]
    by_cases hih' : i = h
    · simp [hih']
    · simp only [hih', ite_false]
      by_cases hsm : t ≤ 2 * i + 2
      · left; rw [coleSupSize_eq_if]; simp [hsm]
      · right; rw [coleSupSize_eq_if]; simp only [hsm, ite_false]
        dsimp only [szOld]; rw [coleListSize_eq_if]
        simp only [show i ≠ 0 by omega, show ¬ t - 1 ≤ 2 * i by omega, ite_false]
        have hm1 : min i (t - 2 * i - 3) = t - 2 * i - 3 := by omega
        have hm2 : min i (t - 1 - 2 * i) = t - 2 * i - 1 := by omega
        rw [hm1, hm2, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
        exact congrArg (2 ^ ·) (by omega)
  have hnNodesLeP : nNodes ≤ P := two_pow_le_of_le (Nat.sub_le h i)
  have hSpanCurLe : offCur + coleHeightSpan h t i ≤ 4 * P :=
    coleStageOff_add_span_le hih (by omega)
  have hSpanPrevLe : offPrev + coleHeightSpan h (t - 1) i ≤ 4 * P :=
    coleStageOff_add_span_le hih (by omega)
  have hSpanChLe : offChPrev + coleHeightSpan h (t - 1) (i - 1) ≤ 4 * P :=
    coleStageOff_add_span_le (by omega) (by omega)
  have h2Nodes : 2 * nNodes = 2 ^ (h - (i - 1)) := by
    dsimp only [nNodes]; rw [mul_comm, ← pow_succ]; exact congrArg (2 ^ ·) (by omega)
  have hSzCurLeP : szCur ≤ P := by
    dsimp only [szCur]; rw [coleListSize_eq_if]
    split_ifs
    · exact Nat.one_le_two_pow
    · exact Nat.zero_le _
    · exact two_pow_le_of_le (le_trans (Nat.min_le_left _ _) hih)
  have hSzOldLeP : szOld ≤ P := le_trans hSzOldLe hSzCurLeP
  have hSzChLeP : szChPrev ≤ P := by
    dsimp only [szChPrev]; rw [coleListSize_eq_if]
    split_ifs
    · exact Nat.one_le_two_pow
    · exact Nat.zero_le _
    · exact two_pow_le_of_le (le_trans (Nat.min_le_left _ _) (by omega))
  have hChANLe : szANew = szChPrev / cStride :=
    (coleListSize_div_stride (i := i - 1) (t := t) (by omega) (by omega)).symm
  have hStrideLe : cStride ≤ 4 := coleStride_le_four (i - 1) t
  let Tbound (u : ℕ) (p : ArrId × ℕ) : Prop :=
    ((p.1 = s.arrEnv 4 ∨ p.1 = s.arrEnv 5 ∨ p.1 = s.arrEnv 6) ∧
      offCur + u * szCur ≤ p.2 ∧ p.2 < offCur + u * szCur + szCur) ∨
    AllocUnder (u :: s.nextArr :: s.scope) 0 p.1
  let Rbound (u : ℕ) (p : ArrId × ℕ) : Prop :=
    (p.1 = s.arrEnv 0 ∧ p.2 < k) ∨ p.1 = s.arrEnv 1 ∨ p.1 = s.arrEnv 2 ∨ p.1 = s.arrEnv 3 ∨
    AllocUnder (u :: s.nextArr :: s.scope) 0 p.1
  let Post (u : ℕ) (st' : PRAMState) : Prop :=
    (∀ p (hp : p < szCur),
      st'.mem (s.arrEnv 4) (offCur + u * szCur + p) =
        (coleList lt i u t)[p]'(by rw [length_coleList]; exact hp) ∧
      st'.mem (s.arrEnv 5) (offCur + u * szCur + p) =
        rankOf lt (coleSup lt (i - 1) (2 * u) t)
          ((coleList lt i u t)[p]'(by rw [length_coleList]; exact hp))) ∧
    (∀ _ : i < h, ∀ p (hp : p < coleSupSize i t),
      st'.mem (s.arrEnv 6) (offCur + u * szCur + p) =
        rankOf lt (coleSup lt i u (t + 1))
          ((coleSup lt i u t)[p]'(by rw [length_coleSup lt (by omega)]; exact hp)))
  have hNotAllocThread : ∀ u, ∀ r ∈ [0, 1, 2, 3, 4, 5, 6],
      ¬ AllocUnder (u :: s.nextArr :: s.scope) 0 (s.arrEnv r) := fun u r hr hA ↦
    hInputsNotAlloc r hr (AllocUnder.of_parChild hA)
  let argsM : List WExpr :=
    [.reg 0, .reg 9, .reg 11, .reg 12,
     .add (.reg 6) (.mul (.reg 16) (.reg 9)),
     .add (.reg 7) (.mul (.mul (.const 2) (.reg 16)) (.reg 10)),
     .add (.reg 7) (.mul (.add (.mul (.const 2) (.reg 16)) (.const 1)) (.reg 10)),
     .reg 13,
     .add (.reg 5) (.mul (.reg 16) (.reg 8)),
     .reg 14]
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 16) (countExpr := .reg 15)
      (body := .call argsM [0, 1, 2, 3, 4, 5, 6] [] [] coleNodeMergeProg) (s := s)
      (WExpr.fits_reg (by omega)) Post (fun _ ↦ 5500 * szCur) (fun _ ↦ 1860) Rbound Tbound
      (fun u hu ↦ by
        have huN : u < nNodes := by simpa [he15] using hu
        have hu2A : 2 * u < 2 ^ (h - (i - 1)) := by rw [← h2Nodes]; omega
        have hu2B : 2 * u + 1 < 2 ^ (h - (i - 1)) := by rw [← h2Nodes]; omega
        have hBaseOld : offPrev + u * szOld + szOld ≤ 4 * P := by
          have : (u + 1) * szOld ≤ nNodes * szOld := Nat.mul_le_mul_right _ (by omega)
          rw [add_mul, one_mul] at this
          have : nNodes * szOld = coleHeightSpan h (t - 1) i := rfl
          omega
        have hBaseCA : offChPrev + (2 * u) * szChPrev + szChPrev ≤ 4 * P := by
          have : (2 * u + 1) * szChPrev ≤ 2 ^ (h - (i - 1)) * szChPrev :=
            Nat.mul_le_mul_right _ (by omega)
          rw [add_mul, one_mul] at this
          have : 2 ^ (h - (i - 1)) * szChPrev = coleHeightSpan h (t - 1) (i - 1) := rfl
          omega
        have hBaseCB : offChPrev + (2 * u + 1) * szChPrev + szChPrev ≤ 4 * P := by
          have : (2 * u + 1 + 1) * szChPrev ≤ 2 ^ (h - (i - 1)) * szChPrev :=
            Nat.mul_le_mul_right _ (by omega)
          rw [add_mul, one_mul] at this
          have : 2 ^ (h - (i - 1)) * szChPrev = coleHeightSpan h (t - 1) (i - 1) := rfl
          omega
        have hBaseCur : offCur + u * szCur + szCur ≤ 4 * P := by
          have : (u + 1) * szCur ≤ nNodes * szCur := Nat.mul_le_mul_right _ (by omega)
          rw [add_mul, one_mul] at this
          have : nNodes * szCur = coleHeightSpan h t i := rfl
          omega
        let stU : PRAMState :=
          { s with env := Function.update s.env 16 u, scope := u :: s.nextArr :: s.scope,
                   nextArr := 0 }
        let cU : PRAMState :=
          { mem := stU.mem
            env := fun j ↦ (argsM.map (WExpr.eval w stU.mem stU.arrEnv stU.env)).getD j 0
            arrEnv := fun j ↦ stU.arrEnv ([0, 1, 2, 3, 4, 5, 6].getD j 0)
            scope := 0 :: u :: s.nextArr :: s.scope
            nextArr := 0 }
        have hcU_e : cU.env 0 = k ∧ cU.env 1 = szOld ∧ cU.env 2 = szAOld ∧ cU.env 3 = szANew ∧
            cU.env 4 = offPrev + u * szOld ∧ cU.env 5 = offChPrev + (2 * u) * szChPrev ∧
            cU.env 6 = offChPrev + (2 * u + 1) * szChPrev ∧ cU.env 7 = cStride ∧
            cU.env 8 = offCur + u * szCur ∧ cU.env 9 = szSupCur := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [cU, argsM, stU, he0, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14,
                offCur, offPrev, offChPrev, szCur, szOld, szChPrev, szAOld, szANew, cStride,
                szSupCur]
        have hcU_a : ∀ r ≤ 6, cU.arrEnv r = s.arrEnv r := fun r hr ↦ by
          interval_cases r <;> simp [cU, stU]
        set Lold := coleList lt i u (t - 1)
        set Aold := coleSup lt (i - 1) (2 * u) (t - 1)
        set Bold := coleSup lt (i - 1) (2 * u + 1) (t - 1)
        set childA := coleList lt (i - 1) (2 * u) (t - 1)
        set childB := coleList lt (i - 1) (2 * u + 1) (t - 1)
        have hLoldLen : Lold.length = szOld := length_coleList lt i u (t - 1)
        have hAoldLen : Aold.length = szAOld := length_coleSup lt (by omega)
        have hBoldLen : Bold.length = szAOld := length_coleSup lt (by omega)
        have hChALen : childA.length = szChPrev := length_coleList lt (i - 1) (2 * u) (t - 1)
        have hChBLen : childB.length = szChPrev := length_coleList lt (i - 1) (2 * u + 1) (t - 1)
        have hElemFit : ∀ i' (hi' : i' ≤ h) u' (hu' : u' < 2 ^ (h - i')) t' x,
            x ∈ coleList lt i' u' t' → x < 2 ^ w := by
          intro i' hi' u' hu' t' x hx
          have hr := mem_coleList_range lt hx
          have : (u' + 1) * 2 ^ i' ≤ 2 ^ (h - i') * 2 ^ i' := Nat.mul_le_mul_right _ (by omega)
          rw [← pow_add, Nat.sub_add_cancel hi'] at this; omega
        have hSupA_eq : coleSample cStride childA = coleSup lt (i - 1) (2 * u) t :=
          (coleSup_pos lt (by omega : 1 ≤ t)).symm
        have hSupB_eq : coleSample cStride childB = coleSup lt (i - 1) (2 * u + 1) t :=
          (coleSup_pos lt (by omega : 1 ≤ t)).symm
        rcases eval_coleNodeMergeProg (w := w) (s := cU) (Lold := Lold) (Aold := Aold)
            (Bold := Bold) (childA := childA) (childB := childB) hw
            (by rw [hcU_e.1]; omega)
            (by rw [hcU_e.2.1, hLoldLen]) (by rw [hcU_e.2.2.1, hAoldLen])
            (by rw [hcU_e.2.2.1, hBoldLen])
            (by rw [hcU_e.2.2.2.2.2.2.2.1]; exact coleStride_pos _ _)
            (by rw [hcU_e.2.2.2.2.2.2.2.1]; exact hStrideLe)
            (by rw [hcU_e.2.2.2.1, hcU_e.2.2.2.2.2.2.2.1, hChALen]; exact hChANLe)
            (by rw [hcU_e.2.2.2.1, hcU_e.2.2.2.2.2.2.2.1, hChBLen]; exact hChANLe)
            (by rw [hcU_e.2.2.2.2.1, hLoldLen]; omega)
            (by rw [hcU_e.2.2.2.2.2.1, hChALen]; omega)
            (by rw [hcU_e.2.2.2.2.2.2.1, hChBLen]; omega)
            (by rw [hAoldLen, hChALen]; exact coleSupSize_le_coleListSize _ _)
            (by rw [hBoldLen, hChBLen]; exact coleSupSize_le_coleListSize _ _)
            (by rw [hcU_e.2.2.2.2.2.2.2.2.1, hcU_e.2.2.2.1, hSzCurSum]; omega)
            (by rw [hLoldLen]; omega)
            (by rw [hcU_e.2.2.2.1]; omega)
            (by rw [hcU_e.2.2.2.2.2.2.2.2.2, hLoldLen]; exact hSupBound)
            (by rw [hcU_e.2.2.2.2.2.2.2.2.2, hcU_e.2.2.2.1, hSzCurSum]; exact hSzSupLe)
            (fun r hr hAu ↦ by
              have hr6 : r ≤ 6 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
              rw [hcU_a r hr6] at hAu
              exact hNotAllocThread u r hr (AllocUnder.of_child hAu))
            (by
              rw [hcU_a 0 (by omega), hcU_a 1 (by omega), hcU_a 2 (by omega), hcU_a 3 (by omega),
                hcU_a 4 (by omega), hcU_a 5 (by omega), hcU_a 6 (by omega)]
              exact hOutDisj)
            (by simpa [hcU_e.1, hcU_a 0 (by omega)] using hkeysFit)
            (fun q hq ↦ by
              rw [hcU_a 1 (by omega), hcU_e.2.2.2.2.1]
              exact hInv.1 i hih (by omega) u huN q (by rwa [← length_coleList lt i u (t - 1)]))
            (fun q hq ↦ hElemFit i hih u huN (t - 1) _ (List.getElem_mem hq))
            (fun j hj ↦ by
              rw [hcU_a 1 (by omega), hcU_e.2.2.2.2.2.1]
              exact hInv.1 (i - 1) (by omega) (by omega) (2 * u) hu2A j
                (by rwa [← length_coleList lt (i - 1) (2 * u) (t - 1)]))
            (fun j hj ↦ hElemFit (i - 1) (by omega) (2 * u) hu2A (t - 1) _ (List.getElem_mem hj))
            (fun j hj ↦ by
              rw [hcU_a 1 (by omega), hcU_e.2.2.2.2.2.2.1]
              exact hInv.1 (i - 1) (by omega) (by omega) (2 * u + 1) hu2B j
                (by rwa [← length_coleList lt (i - 1) (2 * u + 1) (t - 1)]))
            (fun j hj ↦
              hElemFit (i - 1) (by omega) (2 * u + 1) hu2B (t - 1) _ (List.getElem_mem hj))
            (fun q hq ↦ by
              have hq' : q < coleListSize i (t - 1) := by
                rwa [← length_coleList lt i u (t - 1)]
              have htPrev : 2 * i < t - 1 := by
                by_contra hle; rw [coleListSize_eq_if] at hq'
                simp [show i ≠ 0 by omega, show t - 1 ≤ 2 * i by omega] at hq'
              rw [hcU_a 2 (by omega), hcU_a 0 (by omega), hcU_e.1, hcU_e.2.2.2.2.1]
              exact hInv.2.1 i hi1 hih htPrev (by omega) u huN q hq')
            (by
              rw [hcU_a 0 (by omega), hcU_e.1]
              exact coleList_pred_eq_coleMerge_sup lt hi1 ht1 ht2)
            (by
              rw [hcU_a 0 (by omega), hcU_e.1]
              dsimp only [Aold]
              by_cases h0 : t - 1 = 0
              · rw [h0, coleSup_zero]; simp
              · rw [coleSup_pos lt (by omega)]
                exact pairwise_coleSample lt (coleStride_pos _ _)
                  (pairwise_coleList lt (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _) _ _ _))
            (by
              rw [hcU_a 0 (by omega), hcU_e.1]
              dsimp only [Bold]
              by_cases h0 : t - 1 = 0
              · rw [h0, coleSup_zero]; simp
              · rw [coleSup_pos lt (by omega)]
                exact pairwise_coleSample lt (coleStride_pos _ _)
                  (pairwise_coleList lt (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _) _ _ _))
            (fun x h1 h2 ↦ by
              dsimp only [Aold, Bold] at h1 h2
              by_cases h0 : t - 1 = 0
              · rw [h0, coleSup_zero] at h1; simp at h1
              · rw [coleSup_pos lt (by omega)] at h1 h2
                exact coleList_disjoint_children lt (i - 1) u _ _ x
                  (mem_of_mem_coleSample (coleStride_pos _ _) h1)
                  (mem_of_mem_coleSample (coleStride_pos _ _) h2))
            (by
              rw [hcU_a 0 (by omega), hcU_e.1]
              exact pairwise_coleList lt (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _) _ _ _)
            (by
              rw [hcU_a 0 (by omega), hcU_e.1]
              exact pairwise_coleList lt (fun _ _ _ ↦ coleLt_trans) (coleLt_total k _) _ _ _)
            (coleList_disjoint_children lt (i - 1) u (t - 1) (t - 1))
            (by
              rw [hcU_a 0 (by omega), hcU_e.1, hcU_e.2.2.2.2.2.2.2.1, hSupA_eq]
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using
                goodCover_coleSup lt (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans)
                  (coleLt_total k _) (i - 1) (2 * u) (t - 1) (by omega))
            (by
              rw [hcU_a 0 (by omega), hcU_e.1, hcU_e.2.2.2.2.2.2.2.1, hSupB_eq]
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using
                goodCover_coleSup lt (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans)
                  (coleLt_total k _) (i - 1) (2 * u + 1) (t - 1) (by omega))
            (fun a ha ↦ by
              rw [hcU_a 3 (by omega), hcU_a 0 (by omega), hcU_e.1, hcU_e.2.2.2.2.2.1,
                hcU_e.2.2.2.2.2.2.2.1, hSupA_eq]
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using
                hInv.2.2 (i - 1) (by omega) (by omega) (2 * u) hu2A a
                  (by rwa [← length_coleSup lt (by omega : t - 1 ≤ 3 * (i - 1) + 3)]))
            (fun b hb ↦ by
              rw [hcU_a 3 (by omega), hcU_a 0 (by omega), hcU_e.1, hcU_e.2.2.2.2.2.2.1,
                hcU_e.2.2.2.2.2.2.2.1, hSupB_eq]
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using
                hInv.2.2 (i - 1) (by omega) (by omega) (2 * u + 1) hu2B b
                  (by rwa [← length_coleSup lt (by omega : t - 1 ≤ 3 * (i - 1) + 3)])) with
          ⟨sBody, Wb, Db, Rb, Tb, hEvalB, _, hB_L, hB_sup, _, hTb, hRb, hWb, hDb⟩
        have hArgsFit : ∀ e ∈ argsM, e.Fits w stU.mem stU.arrEnv stU.env := by
          intro e he
          simp only [argsM, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact WExpr.fits_reg (by simp [stU, he0]; omega)
          · exact WExpr.fits_reg (by simp [stU, he9]; omega)
          · exact WExpr.fits_reg (by
              simp [stU, he11]; have := coleSupSize_le_coleListSize (i - 1) (t - 1); omega)
          · exact WExpr.fits_reg (by simp [stU, he12]; omega)
          · exact WExpr.fits_add (WExpr.fits_reg (by simp [stU, he6]; omega))
              (WExpr.fits_mul (WExpr.fits_reg (by simp [stU]; omega))
                (WExpr.fits_reg (by simp [stU, he9]; omega))
                (by simp [stU, he9]; omega))
              (by simp [stU, he6, he9]; omega)
          · exact WExpr.fits_add (WExpr.fits_reg (by simp [stU, he7]; omega))
              (WExpr.fits_mul
                (WExpr.fits_mul (WExpr.fits_const (by omega))
                  (WExpr.fits_reg (by simp [stU]; omega)) (by simp [stU]; omega))
                (WExpr.fits_reg (by simp [stU, he10]; omega))
                (by simp [stU, he10]; omega))
              (by simp [stU, he7, he10]; omega)
          · exact WExpr.fits_add (WExpr.fits_reg (by simp [stU, he7]; omega))
              (WExpr.fits_mul
                (WExpr.fits_add
                  (WExpr.fits_mul (WExpr.fits_const (by omega))
                    (WExpr.fits_reg (by simp [stU]; omega)) (by simp [stU]; omega))
                  (WExpr.fits_const (by omega))
                  (by simp [stU]; omega))
                (WExpr.fits_reg (by simp [stU, he10]; omega))
                (by simp [stU, he10]; omega))
              (by simp [stU, he7, he10]; omega)
          · exact WExpr.fits_reg (by simp [stU, he13]; omega)
          · exact WExpr.fits_add (WExpr.fits_reg (by simp [stU, he5]; omega))
              (WExpr.fits_mul (WExpr.fits_reg (by simp [stU]; omega))
                (WExpr.fits_reg (by simp [stU, he8]; omega))
                (by simp [stU, he8]; omega))
              (by simp [stU, he5, he8]; omega)
          · exact WExpr.fits_reg (by simp [stU, he14]; omega)
        have hCall := Eval.call (mode := .crew) (w := w) (argExprs := argsM)
          (arrArgs := [0, 1, 2, 3, 4, 5, 6]) (retRegs := []) (retArrs := [])
          (body := coleNodeMergeProg) hArgsFit hEvalB
        have hLnewEq : coleMerge lt (coleSample cStride childA) (coleSample cStride childB) =
            coleList lt i u t :=
          (coleList_active_eq lt hi1 ht1 ht2).symm
        have hLnewLen :
            (coleMerge lt (coleSample cStride childA) (coleSample cStride childB)).length =
            szCur := by rw [hLnewEq, length_coleList]
        refine ⟨by omega, _, _, _, _, _, hCall, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · intro p hp
          have hL := hB_L p (by
            rw [hcU_e.1, hcU_a 0 (by omega), hcU_e.2.2.2.2.2.2.2.1, hLnewLen]; exact hp)
          simp only [hcU_e.1, hcU_a 0 (by omega), hcU_a 4 (by omega), hcU_a 5 (by omega),
            hcU_e.2.2.2.2.2.2.2.1, hcU_e.2.2.2.2.2.2.2.2.1] at hL
          have hElem :
              (coleMerge lt (coleSample cStride childA) (coleSample cStride childB))[p]'(by
                rw [hLnewLen]; exact hp) =
              (coleList lt i u t)[p]'(by rw [length_coleList]; exact hp) := by
            congr 1
          refine ⟨hL.1.trans hElem, hL.2.trans ?_⟩
          rw [hElem, hSupA_eq]
        · intro hiLt p hp
          have hszSupEq : szSupCur = coleSupSize i t := by
            dsimp only [szSupCur]; simp [show i ≠ h by omega]
          have hS := hB_sup p (by rw [hcU_e.2.2.2.2.2.2.2.2.2, hszSupEq]; exact hp)
          simp only [hcU_e.1, hcU_a 0 (by omega), hcU_a 6 (by omega), hcU_e.2.2.2.2.2.2.2.1,
            hcU_e.2.2.2.2.2.2.2.2.1] at hS
          have hSup1 : coleSup lt i u t = coleSample 4 Lold := by
            rw [coleSup_pos lt (by omega : 1 ≤ t)]
            simp [show coleStride i t = 4 by
              rw [coleStride_eq_if]; simp [show t ≤ 3 * i + 1 by omega], Lold]
          have hSup2 : coleSup lt i u (t + 1) = coleSample 4 (coleList lt i u t) := by
            rw [coleSup_pos lt (by omega : 1 ≤ t + 1)]
            simp [show coleStride i (t + 1) = 4 by
              rw [coleStride_eq_if]; simp [show t + 1 ≤ 3 * i + 1 by omega]]
          have hp4 : p < (coleSample 4 Lold).length := by
            rw [← hSup1, length_coleSup lt (by omega)]; exact hp
          rw [hS, hLnewEq, ← hSup2]
          congr 1
          have hE : (coleSup lt i u t)[p]'(by rw [length_coleSup lt (by omega)]; exact hp) =
              (coleSample 4 Lold)[p]'hp4 := by congr 1
          rw [hE, getElem_coleSample (by omega : 1 ≤ 4) Lold hp4]
        · have hArgC : (argsM.map WExpr.cost).sum ≤ 40 := by decide
          rw [hcU_e.2.2.2.1, hLoldLen] at hWb
          omega
        · have hArgD : (argsM.map WExpr.cost).foldr max 0 ≤ 15 := by decide
          omega
        · intro p hp
          rcases hp with ⟨e, he, hr⟩ | hrb
          · simp only [argsM, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
          · rcases hRb p hrb with ⟨ha, hi⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | hAu
            · left; exact ⟨ha.trans (hcU_a 0 (by omega)), hcU_e.1 ▸ hi⟩
            · right; left; exact ha.trans (hcU_a 1 (by omega))
            · right; right; left; exact ha.trans (hcU_a 2 (by omega))
            · right; right; right; left; exact ha.trans (hcU_a 3 (by omega))
            · right; right; right; right; exact AllocUnder.of_child hAu
        · intro p hp
          rcases hTb p hp with ⟨ha, hlo, hhi⟩ | ⟨ha, hlo, hhi⟩ | ⟨ha, hlo, hhi⟩ | hAu
          · left
            rw [hcU_e.2.2.2.2.2.2.2.2.1] at hlo hhi
            rw [hcU_e.1, hcU_a 0 (by omega), hcU_e.2.2.2.2.2.2.2.1, hLnewLen] at hhi
            exact ⟨Or.inl (ha.trans (hcU_a 4 (by omega))), hlo, hhi⟩
          · left
            rw [hcU_e.2.2.2.2.2.2.2.2.1] at hlo hhi
            rw [hcU_e.1, hcU_a 0 (by omega), hcU_e.2.2.2.2.2.2.2.1, hLnewLen] at hhi
            exact ⟨Or.inr (Or.inl (ha.trans (hcU_a 5 (by omega)))), hlo, hhi⟩
          · left
            rw [hcU_e.2.2.2.2.2.2.2.2.1] at hlo hhi
            rw [hcU_e.2.2.2.2.2.2.2.2.2] at hhi
            exact ⟨Or.inr (Or.inr (ha.trans (hcU_a 6 (by omega)))), hlo, by omega⟩
          · right; exact AllocUnder.of_child hAu)
      (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ ↦ by
        rcases h1 with ⟨ha1, hlo1, hhi1⟩ | hAu1
        · rcases h2 with ⟨_, hlo2, hhi2⟩ | hAu2
          · rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (u₁ + 1) * szCur ≤ u₂ * szCur := Nat.mul_le_mul_right _ (by omega)
              rw [add_mul, one_mul] at this; omega
            · have : (u₂ + 1) * szCur ≤ u₁ * szCur := Nat.mul_le_mul_right _ (by omega)
              rw [add_mul, one_mul] at this; omega
          · rcases ha1 with h | h | h
            · exact hNotAllocThread u₂ 4 (by decide) (h ▸ hAu2)
            · exact hNotAllocThread u₂ 5 (by decide) (h ▸ hAu2)
            · exact hNotAllocThread u₂ 6 (by decide) (h ▸ hAu2)
        · rcases h2 with ⟨ha2, _, _⟩ | hAu2
          · rcases ha2 with h | h | h
            · exact hNotAllocThread u₁ 4 (by decide) (h ▸ hAu1)
            · exact hNotAllocThread u₁ 5 (by decide) (h ▸ hAu1)
            · exact hNotAllocThread u₁ 6 (by decide) (h ▸ hAu1)
          · exact not_allocUnder_both_of_ne hne ⟨hAu1, hAu2⟩)
      (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ ↦ by
        rcases h1 with ⟨h0, _⟩ | h1' | h2' | h3' | hAu1
        · rcases h2 with ⟨ha2, _, _⟩ | hAu2
          · rcases ha2 with h | h | h
            · exact hOutDisj.2.2.2.1 (h.symm.trans h0)
            · exact hOutDisj.2.2.2.2.2.2.2.1 (h.symm.trans h0)
            · exact hOutDisj.2.2.2.2.2.2.2.2.2.2.2.1 (h.symm.trans h0)
          · exact hNotAllocThread u₂ 0 (by decide) (h0 ▸ hAu2)
        · rcases h2 with ⟨ha2, _, _⟩ | hAu2
          · rcases ha2 with h | h | h
            · exact hOutDisj.2.2.2.2.1 (h.symm.trans h1')
            · exact hOutDisj.2.2.2.2.2.2.2.2.1 (h.symm.trans h1')
            · exact hOutDisj.2.2.2.2.2.2.2.2.2.2.2.2.1 (h.symm.trans h1')
          · exact hNotAllocThread u₂ 1 (by decide) (h1' ▸ hAu2)
        · rcases h2 with ⟨ha2, _, _⟩ | hAu2
          · rcases ha2 with h | h | h
            · exact hOutDisj.2.2.2.2.2.1 (h.symm.trans h2')
            · exact hOutDisj.2.2.2.2.2.2.2.2.2.1 (h.symm.trans h2')
            · exact hOutDisj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (h.symm.trans h2')
          · exact hNotAllocThread u₂ 2 (by decide) (h2' ▸ hAu2)
        · rcases h2 with ⟨ha2, _, _⟩ | hAu2
          · rcases ha2 with h | h | h
            · exact hOutDisj.2.2.2.2.2.2.1 (h.symm.trans h3')
            · exact hOutDisj.2.2.2.2.2.2.2.2.2.2.1 (h.symm.trans h3')
            · exact hOutDisj.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (h.symm.trans h3')
          · exact hNotAllocThread u₂ 3 (by decide) (h3' ▸ hAu2)
        · rcases h2 with ⟨ha2, _, _⟩ | hAu2
          · rcases ha2 with h | h | h
            · exact hNotAllocThread u₁ 4 (by decide) (h ▸ hAu1)
            · exact hNotAllocThread u₁ 5 (by decide) (h ▸ hAu1)
            · exact hNotAllocThread u₁ 6 (by decide) (h ▸ hAu1)
          · exact not_allocUnder_both_of_ne hne ⟨hAu1, hAu2⟩) with
    ⟨mem', st, W, D, R, T, hEval, hPost, hwB, _, hW, hD, hR, hT⟩
  refine ⟨{ s with mem := mem', nextArr := s.nextArr + 1 }, W, D, R, T, hEval, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu p hp
    have hu' : u < (WExpr.reg 15).eval w s.mem s.arrEnv s.env := by
      simpa [he15] using hu
    have h4 := hwB u hu' (s.arrEnv 4) (offCur + u * szCur + p)
      (Or.inl ⟨Or.inl rfl, by omega, by omega⟩)
    have h5 := hwB u hu' (s.arrEnv 5) (offCur + u * szCur + p)
      (Or.inl ⟨Or.inr (Or.inl rfl), by omega, by omega⟩)
    change mem' (s.arrEnv 4) (offCur + u * szCur + p) = _ ∧
      mem' (s.arrEnv 5) (offCur + u * szCur + p) = _
    rw [h4, h5]
    exact (hPost u hu').1 p hp
  · intro hiLt u hu p hp
    have hu' : u < (WExpr.reg 15).eval w s.mem s.arrEnv s.env := by
      simpa [he15] using hu
    have hpLe : p < szCur := lt_of_lt_of_le hp (coleSupSize_le_coleListSize i t)
    have h6 := hwB u hu' (s.arrEnv 6) (offCur + u * szCur + p)
      (Or.inl ⟨Or.inr (Or.inr rfl), by omega, by omega⟩)
    change mem' (s.arrEnv 6) (offCur + u * szCur + p) = _
    rw [h6]
    exact (hPost u hu').2 hiLt p hp
  · intro p hp
    rcases hT p hp with ⟨u, hu, hTb⟩
    have huN : u < nNodes := by simpa [he15] using hu
    rcases hTb with ⟨ha, hlo, hhi⟩ | hAu
    · left
      have : (u + 1) * szCur ≤ nNodes * szCur := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at this
      exact ⟨ha, by omega, by change p.2 < offCur + nNodes * szCur; omega⟩
    · right; exact AllocUnder.of_parChild hAu
  · intro p hp
    rcases hR p hp with hr | ⟨u, _, hRb⟩
    · simp at hr
    · rcases hRb with h | h | h | h | hAu
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (AllocUnder.of_parChild hAu))))
  · have hCnt : (WExpr.reg 15).eval w s.mem s.arrEnv s.env = nNodes := he15
    rw [hCnt, Finset.sum_const, Finset.card_range, smul_eq_mul] at hW
    have hSpanPos : 1 ≤ coleHeightSpan h t i := by
      have : 1 * 2 ≤ nNodes * szCur := Nat.mul_le_mul Nat.one_le_two_pow hSzCurPos
      change 1 ≤ nNodes * szCur; omega
    have hmul : nNodes * (5500 * szCur) = 5500 * coleHeightSpan h t i :=
      Nat.mul_left_comm nNodes 5500 szCur
    have hC : (WExpr.reg 15).cost = 1 := rfl
    rw [hC, hmul] at hW; omega
  · have hSup : (Finset.range ((WExpr.reg 15).eval w s.mem s.arrEnv s.env)).sup (fun _ ↦ 1860) ≤
        1860 := Finset.sup_le fun _ _ ↦ le_refl 1860
    have hC : (WExpr.reg 15).cost = 1 := rfl
    rw [hC] at hD; omega

end Papers.arxiv_2608_08296
