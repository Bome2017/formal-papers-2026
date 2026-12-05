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


public import Papers.arxiv_2608_08296.ColeHeight
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Single-Stage Pipeline Step for Cole's Parallel Merge Sort

This module implements `coleStageProg`, executing one complete `O(1)`-depth, `O(2^h)`-work CREW
PRAM stage `t` (`1 ≤ t ≤ 3 * h`) of Cole's (1988) pipelined parallel merge sort across all heights
`0 ≤ i ≤ h` simultaneously.

## Main definitions

- `coleStageProg`: one `O(1)`-depth, `O(2^h)`-work CREW PRAM stage transitioning from `t - 1`
  to `t`.

## Main results

- `eval_coleStageProg`: exact CREW specification preserving `ColeStageInv` from `t - 1` to `t`
  in `≤ 25000 * 2^h` work and `≤ 2600` depth, writing only freshly allocated arrays.
-/

public section

namespace Papers.arxiv_2608_08296

/-- First half of active-height register setup (`reg 5..10`). -/
private def coleHeightMergeSetupA : PRAMProg :=
  .seq (.setReg 5 (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4))) <|
  .seq (.setReg 6 (coleStageOffExpr (.reg 1) (.reg 2) (.sub (.reg 3) (.const 1)) (.reg 4))) <|
  .seq (.setReg 7 (coleStageOffExpr (.reg 1) (.reg 2)
    (.sub (.reg 3) (.const 1)) (.sub (.reg 4) (.const 1)))) <|
  .seq (.setReg 8 (coleListSizeExpr (.reg 4) (.reg 3))) <|
  .seq (.setReg 9 (coleListSizeExpr (.reg 4) (.sub (.reg 3) (.const 1)))) <|
  .setReg 10 (coleListSizeExpr (.sub (.reg 4) (.const 1)) (.sub (.reg 3) (.const 1)))

/-- Second half of active-height register setup (`reg 11..15`). -/
private def coleHeightMergeSetupB : PRAMProg :=
  .seq (.setReg 11 (coleSupSizeExpr (.sub (.reg 4) (.const 1)) (.sub (.reg 3) (.const 1)))) <|
  .seq (.setReg 12 (coleSupSizeExpr (.sub (.reg 4) (.const 1)) (.reg 3))) <|
  .seq (.setReg 13 (coleStrideExpr (.sub (.reg 4) (.const 1)) (.reg 3))) <|
  .seq (.setReg 14 (.ite (.eq (.reg 4) (.reg 1)) (.const 0)
    (coleSupSizeExpr (.reg 4) (.reg 3)))) <|
  .setReg 15 (.shl (.const 1) (.sub (.reg 1) (.reg 4)))

/-- Active-height merge worker for `1 ≤ i ≤ h` and `2 * i < t ≤ 3 * i`: computes layout registers
`5..15` once per height and delegates to `coleHeightMergeBodyProg`. -/
private def coleHeightMergeProg : PRAMProg :=
  .seq coleHeightMergeSetupA (.seq coleHeightMergeSetupB coleHeightMergeBodyProg)

/-- Complete per-height worker for height `i = reg 4` (`0 ≤ i ≤ h`) at stage `t = reg 3`
(`1 ≤ t ≤ 3 * h`). -/
private def coleHeightProg : PRAMProg :=
  .ifNz (.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2)))
    (.ifNz (.eq (.reg 4) (.const 0))
      (.seq (.setReg 5 (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4))) <|
       .parWrite 10 (.reg 2) (.const 1) 4 (.add (.reg 5) (.reg 10)) (.reg 10))
      (.ifNz (.le (.reg 3) (.mul (.const 2) (.reg 4)))
        .skip
        (.ifNz (.le (.reg 3) (.mul (.const 3) (.reg 4)))
          coleHeightMergeProg
          coleHeightCopyProg)))
    .skip

/-- Complete single-stage CREW transition from stage `t - 1` to stage `t` (`1 ≤ t ≤ 3 * h`).
Inputs: `reg 0 = k`, `reg 1 = h`, `reg 2 = P`, `reg 3 = t`;
arrays: `0 = keys`, `1 = L_prev`, `2 = rA_prev`, `3 = rSup_prev`.
Outputs: updates `arr 1, 2, 3` to fresh `L_next, rA_next, rSup_next`. -/
def coleStageProg : PRAMProg :=
  .seq (.allocFill 4 10 (.mul (.const 4) (.reg 2)) (.const 0)) <|
  .seq (.allocFill 5 10 (.mul (.const 4) (.reg 2)) (.const 0)) <|
  .seq (.allocFill 6 10 (.mul (.const 4) (.reg 2)) (.const 0)) <|
  .seq (.parFor 4 (.add (.reg 1) (.const 1)) coleHeightProg) <|
  .seq (.copyArrReg 1 4) <|
  .seq (.copyArrReg 2 5) <|
  .copyArrReg 3 6

private theorem eval_coleHeightMergeSetupA {w : ℕ} {s : PRAMState} {h t i : ℕ}
    (hw : 4 ≤ w) (h4P : 4 * 2 ^ h < 2 ^ w) (hht : h + t + 2 < 2 ^ w) (h3h : 3 * h + 3 < 2 ^ w)
    (he1 : s.env 1 = h) (he2 : s.env 2 = 2 ^ h) (he3 : s.env 3 = t) (he4 : s.env 4 = i)
    (hi1 : 1 ≤ i) (hih : i ≤ h) (ht1 : 2 * i < t) (ht2 : t ≤ 3 * i) :
    ∃ sA WA DA,
      Eval .crew w coleHeightMergeSetupA s sA WA DA (fun _ ↦ False) (fun _ ↦ False) ∧
      sA.mem = s.mem ∧ sA.arrEnv = s.arrEnv ∧ sA.scope = s.scope ∧ sA.nextArr = s.nextArr ∧
      sA.env 0 = s.env 0 ∧ sA.env 1 = h ∧ sA.env 2 = 2 ^ h ∧ sA.env 3 = t ∧ sA.env 4 = i ∧
      sA.env 5 = coleStageOff h t i ∧
      sA.env 6 = coleStageOff h (t - 1) i ∧
      sA.env 7 = coleStageOff h (t - 1) (i - 1) ∧
      sA.env 8 = coleListSize i t ∧
      sA.env 9 = coleListSize i (t - 1) ∧
      sA.env 10 = coleListSize (i - 1) (t - 1) ∧
      WA ≤ 400 ∧ DA ≤ 400 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hpowI : 2 ^ i < 2 ^ w := lt_of_le_of_lt (two_pow_le_of_le hih) (by omega)
  have hpowIm : 2 ^ (i - 1) < 2 ^ w :=
    lt_of_le_of_lt (two_pow_le_of_le (by omega : i - 1 ≤ h)) (by omega)
  have hPure : ∀ (r : ℕ) (e : WExpr) (v : ℕ) (st : PRAMState),
      (e.Fits w st.mem st.arrEnv st.env ∧ e.eval w st.mem st.arrEnv st.env = v ∧
        ∀ p, ¬ e.Reads w st.mem st.arrEnv st.env p) →
      Eval .crew w (.setReg r e) st (st.setReg r v) e.cost e.cost
        (fun _ ↦ False) (fun _ ↦ False) := fun r e v st h ↦
    Eval.setReg_eq h.1 h.2.1 (funext fun p ↦ propext ⟨h.2.2 p, False.elim⟩)
  have hmk : ∀ (st : PRAMState), st.env 1 = h → st.env 2 = 2 ^ h → st.env 3 = t → st.env 4 = i →
      (WExpr.reg 1).Fits w st.mem st.arrEnv st.env ∧
      (WExpr.reg 2).Fits w st.mem st.arrEnv st.env ∧
      (WExpr.reg 3).Fits w st.mem st.arrEnv st.env ∧
      (WExpr.reg 4).Fits w st.mem st.arrEnv st.env ∧
      (WExpr.sub (.reg 3) (.const 1)).Fits w st.mem st.arrEnv st.env ∧
      (WExpr.sub (.reg 4) (.const 1)).Fits w st.mem st.arrEnv st.env := by
    intro st h1 h2 h3 h4
    exact ⟨WExpr.fits_reg (by omega), WExpr.fits_reg (by omega), WExpr.fits_reg (by omega),
      WExpr.fits_reg (by omega),
      WExpr.fits_sub (WExpr.fits_reg (by omega)) (WExpr.fits_const (by omega)),
      WExpr.fits_sub (WExpr.fits_reg (by omega)) (WExpr.fits_const (by omega))⟩
  let s1 := s.setReg 5 (coleStageOff h t i)
  let s2 := s1.setReg 6 (coleStageOff h (t - 1) i)
  let s3 := s2.setReg 7 (coleStageOff h (t - 1) (i - 1))
  let s4 := s3.setReg 8 (coleListSize i t)
  let s5 := s4.setReg 9 (coleListSize i (t - 1))
  let s6 := s5.setReg 10 (coleListSize (i - 1) (t - 1))
  have hE1 := hPure 5 _ _ s (coleStageOffExpr_spec hw (hmk s he1 he2 he3 he4).1
    (hmk s he1 he2 he3 he4).2.1 (hmk s he1 he2 he3 he4).2.2.1 (hmk s he1 he2 he3 he4).2.2.2.1
    he1 he2 he3 he4 rfl rfl rfl rfl (by omega) h4P hht (by omega))
  have hs1 : s1.env 1 = h ∧ s1.env 2 = 2 ^ h ∧ s1.env 3 = t ∧ s1.env 4 = i := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s1, he1, he2, he3, he4]
  have hE2 := hPure 6 _ _ s1 (coleStageOffExpr_spec (h := h) (t := t - 1) (i := i) hw
    (hmk s1 hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2).1
    (hmk s1 hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2).2.1
    (hmk s1 hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2).2.2.2.2.1
    (hmk s1 hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2).2.2.2.1
    hs1.1 hs1.2.1 (by simp [hs1.2.2.1]) hs1.2.2.2
    rfl rfl rfl rfl (by omega) h4P (by omega) (by omega))
  have hs2 : s2.env 1 = h ∧ s2.env 2 = 2 ^ h ∧ s2.env 3 = t ∧ s2.env 4 = i := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s2, hs1]
  have hE3 := hPure 7 _ _ s2 (coleStageOffExpr_spec (h := h) (t := t - 1) (i := i - 1) hw
    (hmk s2 hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2).1
    (hmk s2 hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2).2.1
    (hmk s2 hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2).2.2.2.2.1
    (hmk s2 hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2).2.2.2.2.2
    hs2.1 hs2.2.1 (by simp [hs2.2.2.1])
    (by simp [hs2.2.2.2])
    rfl rfl rfl rfl (by omega) h4P (by omega) (by omega))
  have hs3 : s3.env 1 = h ∧ s3.env 2 = 2 ^ h ∧ s3.env 3 = t ∧ s3.env 4 = i := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s3, hs2]
  have hE4 := hPure 8 _ _ s3 (coleListSizeExpr_spec (i := i) (t := t) hw
    (hmk s3 hs3.1 hs3.2.1 hs3.2.2.1 hs3.2.2.2).2.2.2.1
    (hmk s3 hs3.1 hs3.2.1 hs3.2.2.1 hs3.2.2.2).2.2.1 hs3.2.2.2 hs3.2.2.1
    rfl rfl (by omega) hpowI)
  have hs4 : s4.env 1 = h ∧ s4.env 2 = 2 ^ h ∧ s4.env 3 = t ∧ s4.env 4 = i := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s4, hs3]
  have hE5 := hPure 9 _ _ s4 (coleListSizeExpr_spec (i := i) (t := t - 1) hw
    (hmk s4 hs4.1 hs4.2.1 hs4.2.2.1 hs4.2.2.2).2.2.2.1
    (hmk s4 hs4.1 hs4.2.1 hs4.2.2.1 hs4.2.2.2).2.2.2.2.1
    hs4.2.2.2 (by simp [hs4.2.2.1])
    rfl rfl (by omega) hpowI)
  have hs5 : s5.env 1 = h ∧ s5.env 2 = 2 ^ h ∧ s5.env 3 = t ∧ s5.env 4 = i := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s5, hs4]
  have hE6 := hPure 10 _ _ s5 (coleListSizeExpr_spec (i := i - 1) (t := t - 1) hw
    (hmk s5 hs5.1 hs5.2.1 hs5.2.2.1 hs5.2.2.2).2.2.2.2.2
    (hmk s5 hs5.1 hs5.2.1 hs5.2.2.1 hs5.2.2.2).2.2.2.2.1
    (by simp [hs5.2.2.2])
    (by simp [hs5.2.2.1])
    rfl rfl (by omega) hpowIm)
  have hFull := Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 hE6))))
  have hC :
      (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4)).cost +
      ((coleStageOffExpr (.reg 1) (.reg 2) (.sub (.reg 3) (.const 1)) (.reg 4)).cost +
      ((coleStageOffExpr (.reg 1) (.reg 2)
        (.sub (.reg 3) (.const 1)) (.sub (.reg 4) (.const 1))).cost +
      ((coleListSizeExpr (.reg 4) (.reg 3)).cost +
      ((coleListSizeExpr (.reg 4) (.sub (.reg 3) (.const 1))).cost +
      (coleListSizeExpr (.sub (.reg 4) (.const 1)) (.sub (.reg 3) (.const 1))).cost)))) ≤ 400 := by
    decide
  refine ⟨s6, _, _, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hC, hC⟩
  · simpa [coleHeightMergeSetupA, or_self] using hFull
  all_goals simp [s6, s5, s4, s3, s2, s1, he1, he2, he3, he4]

private theorem eval_coleHeightMergeSetupB {w : ℕ} {s : PRAMState} {h t i : ℕ}
    (hw : 4 ≤ w) (h4P : 4 * 2 ^ h < 2 ^ w) (h3h : 3 * h + 3 < 2 ^ w)
    (he1 : s.env 1 = h) (he2 : s.env 2 = 2 ^ h) (he3 : s.env 3 = t) (he4 : s.env 4 = i)
    (hi1 : 1 ≤ i) (hih : i ≤ h) (ht2 : t ≤ 3 * i) :
    ∃ sB WB DB,
      Eval .crew w coleHeightMergeSetupB s sB WB DB (fun _ ↦ False) (fun _ ↦ False) ∧
      sB.mem = s.mem ∧ sB.arrEnv = s.arrEnv ∧ sB.scope = s.scope ∧ sB.nextArr = s.nextArr ∧
      (∀ r ≤ 10, sB.env r = s.env r) ∧
      sB.env 11 = coleSupSize (i - 1) (t - 1) ∧
      sB.env 12 = coleSupSize (i - 1) t ∧
      sB.env 13 = coleStride (i - 1) t ∧
      sB.env 14 = (if i = h then 0 else coleSupSize i t) ∧
      sB.env 15 = 2 ^ (h - i) ∧
      WB ≤ 200 ∧ DB ≤ 200 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hpowI : 2 ^ i < 2 ^ w := lt_of_le_of_lt (two_pow_le_of_le hih) (by omega)
  have hpowIm : 2 ^ (i - 1) < 2 ^ w :=
    lt_of_le_of_lt (two_pow_le_of_le (by omega : i - 1 ≤ h)) (by omega)
  have hPure : ∀ (r : ℕ) (e : WExpr) (v : ℕ) (st : PRAMState),
      (e.Fits w st.mem st.arrEnv st.env ∧ e.eval w st.mem st.arrEnv st.env = v ∧
        ∀ p, ¬ e.Reads w st.mem st.arrEnv st.env p) →
      Eval .crew w (.setReg r e) st (st.setReg r v) e.cost e.cost
        (fun _ ↦ False) (fun _ ↦ False) := fun r e v st h ↦
    Eval.setReg_eq h.1 h.2.1 (funext fun p ↦ propext ⟨h.2.2 p, False.elim⟩)
  have hmk : ∀ (st : PRAMState), st.env 1 = h → st.env 2 = 2 ^ h → st.env 3 = t → st.env 4 = i →
      (WExpr.reg 1).Fits w st.mem st.arrEnv st.env ∧
      (WExpr.reg 3).Fits w st.mem st.arrEnv st.env ∧
      (WExpr.reg 4).Fits w st.mem st.arrEnv st.env ∧
      (WExpr.sub (.reg 3) (.const 1)).Fits w st.mem st.arrEnv st.env ∧
      (WExpr.sub (.reg 4) (.const 1)).Fits w st.mem st.arrEnv st.env := by
    intro st h1 h2 h3 h4
    exact ⟨WExpr.fits_reg (by omega), WExpr.fits_reg (by omega), WExpr.fits_reg (by omega),
      WExpr.fits_sub (WExpr.fits_reg (by omega)) (WExpr.fits_const (by omega)),
      WExpr.fits_sub (WExpr.fits_reg (by omega)) (WExpr.fits_const (by omega))⟩
  let s1 := s.setReg 11 (coleSupSize (i - 1) (t - 1))
  let s2 := s1.setReg 12 (coleSupSize (i - 1) t)
  let s3 := s2.setReg 13 (coleStride (i - 1) t)
  let s4 := s3.setReg 14 (if i = h then 0 else coleSupSize i t)
  let s5 := s4.setReg 15 (2 ^ (h - i))
  have hE1 := hPure 11 _ _ s (coleSupSizeExpr_spec (i := i - 1) (t := t - 1) hw
    (hmk s he1 he2 he3 he4).2.2.2.2 (hmk s he1 he2 he3 he4).2.2.2.1
    (by simp [he4])
    (by simp [he3])
    rfl rfl (by omega) hpowIm)
  have hs1 : s1.env 1 = h ∧ s1.env 2 = 2 ^ h ∧ s1.env 3 = t ∧ s1.env 4 = i := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s1, he1, he2, he3, he4]
  have hE2 := hPure 12 _ _ s1 (coleSupSizeExpr_spec (i := i - 1) (t := t) hw
    (hmk s1 hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2).2.2.2.2
    (hmk s1 hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2).2.1
    (by simp [hs1.2.2.2]) hs1.2.2.1
    rfl rfl (by omega) hpowIm)
  have hs2 : s2.env 1 = h ∧ s2.env 2 = 2 ^ h ∧ s2.env 3 = t ∧ s2.env 4 = i := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s2, hs1]
  have hE3 := hPure 13 _ _ s2 (coleStrideExpr_spec (i := i - 1) (t := t) hw
    (hmk s2 hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2).2.2.2.2
    (hmk s2 hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2).2.1
    (by simp [hs2.2.2.2]) hs2.2.2.1
    rfl rfl (by omega))
  have hs3 : s3.env 1 = h ∧ s3.env 2 = 2 ^ h ∧ s3.env 3 = t ∧ s3.env 4 = i := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s3, hs2]
  have hSup3 := coleSupSizeExpr_spec (i := i) (t := t) hw
    (hmk s3 hs3.1 hs3.2.1 hs3.2.2.1 hs3.2.2.2).2.2.1
    (hmk s3 hs3.1 hs3.2.1 hs3.2.2.1 hs3.2.2.2).2.1 hs3.2.2.2 hs3.2.2.1
    rfl rfl (by omega) hpowI
  have hE4 := hPure 14
    (.ite (.eq (.reg 4) (.reg 1)) (.const 0) (coleSupSizeExpr (.reg 4) (.reg 3)))
    (if i = h then 0 else coleSupSize i t) s3 ⟨
    WExpr.fits_ite
      (WExpr.fits_eq (w := w) (by omega) (hmk s3 hs3.1 hs3.2.1 hs3.2.2.1 hs3.2.2.2).2.2.1
        (hmk s3 hs3.1 hs3.2.1 hs3.2.2.1 hs3.2.2.2).1)
      (fun _ ↦ WExpr.fits_const (by omega)) (fun _ ↦ hSup3.1),
    by
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WExpr.eval_ite,
          WordBinOp.eval_eq, hs3.1, hs3.2.2.2]
      by_cases hEq : i = h
      · simp [hEq]
      · simp only [hEq, ite_false]; exact hSup3.2.1,
    fun p ↦ WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p⟩
  have hs4 : s4.env 1 = h ∧ s4.env 2 = 2 ^ h ∧ s4.env 3 = t ∧ s4.env 4 = i := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s4, hs3]
  have hE5 := hPure 15 (.shl (.const 1) (.sub (.reg 1) (.reg 4))) (2 ^ (h - i)) s4 ⟨
    WExpr.fits_shl (WExpr.fits_const (by omega))
      (WExpr.fits_sub (hmk s4 hs4.1 hs4.2.1 hs4.2.2.1 hs4.2.2.2).1
        (hmk s4 hs4.1 hs4.2.1 hs4.2.2.1 hs4.2.2.2).2.2.1)
      (by
        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub, hs4.1,
            hs4.2.2.2]
        rw [Nat.shiftLeft_eq, one_mul]
        exact lt_of_le_of_lt (two_pow_le_of_le (Nat.sub_le h i)) (by omega)),
    by
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_shl,
          WordBinOp.eval_sub, hs4.1, hs4.2.2.2]
      rw [Nat.shiftLeft_eq, one_mul],
    fun p ↦ WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p⟩
  have hFull := Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 hE5)))
  have hC :
      (coleSupSizeExpr (.sub (.reg 4) (.const 1)) (.sub (.reg 3) (.const 1))).cost +
      ((coleSupSizeExpr (.sub (.reg 4) (.const 1)) (.reg 3)).cost +
      ((coleStrideExpr (.sub (.reg 4) (.const 1)) (.reg 3)).cost +
      ((WExpr.ite (.eq (.reg 4) (.reg 1)) (.const 0)
        (coleSupSizeExpr (.reg 4) (.reg 3))).cost +
      (WExpr.shl (.const 1) (.sub (.reg 1) (.reg 4))).cost))) ≤ 200 := by decide
  refine ⟨s5, _, _, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hC, hC⟩
  · simpa [coleHeightMergeSetupB, or_self] using hFull
  · intro r hr
    simp only [s5, s4, s3, s2, s1, PRAMState.setReg_env]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  all_goals simp [s5, s4, s3, s2, s1]

private theorem eval_coleHeightMergeProg {w : ℕ} {s : PRAMState} {k h t i : ℕ}
    (hw : 4 ≤ w) (hkP : k ≤ 2 ^ h) (h4P : 4 * 2 ^ h < 2 ^ w) (hP2 : 2 ^ h + 2 < 2 ^ w)
    (hht : h + t + 2 < 2 ^ w) (h3h : 3 * h + 3 < 2 ^ w)
    (he0 : s.env 0 = k) (he1 : s.env 1 = h) (he2 : s.env 2 = 2 ^ h)
    (he3 : s.env 3 = t) (he4 : s.env 4 = i)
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
      Eval .crew w coleHeightMergeProg s s' W D R T ∧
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
      W ≤ 6000 * coleHeightSpan h t i ∧ D ≤ 2500 := by
  rcases eval_coleHeightMergeSetupA hw h4P hht h3h he1 he2 he3 he4 hi1 hih ht1 ht2 with
    ⟨sA, WA, DA, hEA, hAm, hAa, hAs, hAn, hAe0, hAe1, hAe2, hAe3, hAe4,
      hAe5, hAe6, hAe7, hAe8, hAe9, hAe10, hWA, hDA⟩
  rcases eval_coleHeightMergeSetupB hw h4P h3h hAe1 hAe2 hAe3 hAe4 hi1 hih ht2 with
    ⟨sB, WB, DB, hEB, hBm, hBa, hBs, hBn, hBpres,
      hBe11, hBe12, hBe13, hBe14, hBe15, hWB, hDB⟩
  rcases eval_coleHeightMergeBodyProg (w := w) (s := sB) (k := k) (h := h) (t := t) (i := i)
      hw hkP h4P hP2
      ((hBpres 0 (by omega)).trans (hAe0.trans he0))
      ((hBpres 5 (by omega)).trans hAe5) ((hBpres 6 (by omega)).trans hAe6)
      ((hBpres 7 (by omega)).trans hAe7) ((hBpres 8 (by omega)).trans hAe8)
      ((hBpres 9 (by omega)).trans hAe9) ((hBpres 10 (by omega)).trans hAe10)
      hBe11 hBe12 hBe13 hBe14 hBe15
      hi1 hih ht1 ht2
      (by simpa [hBs, hBn, hBa, hAs, hAn, hAa] using hInputsNotAlloc)
      (by simpa [hBa, hAa] using hOutDisj)
      (by simpa [hBm, hBa, hAm, hAa] using hkeysFit)
      (by simpa [hBm, hBa, hAm, hAa] using hInv) with
    ⟨s', Wb, Db, Rb, Tb, hEC, hsc', hL, hS, hT, hR, hWb, hDb⟩
  have hSpanPos : 2 ≤ coleHeightSpan h t i := by
    rw [coleHeightSpan_eq_mul, coleListSize_eq_if]
    simp only [Nat.ne_of_gt hi1, Nat.not_le.mpr ht1, ite_false]
    have h1 : 1 ≤ 2 ^ (h - i) := Nat.one_le_two_pow
    have h2 : 2 ≤ 2 ^ min i (t - 2 * i) := by
      simpa using two_pow_le_of_le (show 1 ≤ min i (t - 2 * i) by omega)
    exact le_trans (by omega : 2 ≤ 1 * 2) (Nat.mul_le_mul h1 h2)
  refine ⟨s', _, _, _, _, Eval.seq hEA (Eval.seq hEB hEC), hsc'.trans (hBs.trans hAs),
    by simpa [hBa, hAa, hBm, hAm] using hL, by simpa [hBa, hAa, hBm, hAm] using hS,
    ?_, ?_, by omega, by omega⟩
  · intro p hp
    rcases hp with h | h | h
    · exact False.elim h
    · exact False.elim h
    · simpa [hBa, hAa, hBs, hAs, hBn, hAn] using hT p h
  · intro p hp
    rcases hp with h | h | h
    · exact False.elim h
    · exact False.elim h
    · simpa [hBa, hAa, hBs, hAs, hBn, hAn] using hR p h

private theorem eval_coleHeightProg {w : ℕ} {s : PRAMState} {k h t i : ℕ}
    (hw : 4 ≤ w) (hkP : k ≤ 2 ^ h) (h4P : 4 * 2 ^ h < 2 ^ w) (hP2 : 2 ^ h + 2 < 2 ^ w)
    (hht : h + t + 2 < 2 ^ w) (h3h : 3 * h + 3 < 2 ^ w)
    (he0 : s.env 0 = k) (he1 : s.env 1 = h) (he2 : s.env 2 = 2 ^ h)
    (he3 : s.env 3 = t) (he4 : s.env 4 = i)
    (hih : i ≤ h)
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
      Eval .crew w coleHeightProg s s' W D R T ∧
      (t ≤ 3 * i + 2 → ∀ u < 2 ^ (h - i), ∀ p (hp : p < coleListSize i t),
        s'.mem (s.arrEnv 4) (coleStageOff h t i + u * coleListSize i t + p) =
          (coleList (coleLt k (s.mem (s.arrEnv 0))) i u t)[p]'(by rw [length_coleList]; exact hp)) ∧
      (1 ≤ i → 2 * i < t → t ≤ 3 * i → ∀ u < 2 ^ (h - i), ∀ p (hp : p < coleListSize i t),
        s'.mem (s.arrEnv 5) (coleStageOff h t i + u * coleListSize i t + p) =
          rankOf (coleLt k (s.mem (s.arrEnv 0)))
            (coleSup (coleLt k (s.mem (s.arrEnv 0))) (i - 1) (2 * u) t)
            ((coleList (coleLt k (s.mem (s.arrEnv 0))) i u t)[p]'(by
              rw [length_coleList]; exact hp))) ∧
      (i < h → ∀ ht' : t ≤ 3 * i + 2, ∀ u < 2 ^ (h - i), ∀ p (hp : p < coleSupSize i t),
        s'.mem (s.arrEnv 6) (coleStageOff h t i + u * coleListSize i t + p) =
          rankOf (coleLt k (s.mem (s.arrEnv 0)))
            (coleSup (coleLt k (s.mem (s.arrEnv 0))) i u (t + 1))
            ((coleSup (coleLt k (s.mem (s.arrEnv 0))) i u t)[p]'(by
              rw [length_coleSup _ (by omega)]; exact hp))) ∧
      (∀ p, T p →
        ((p.1 = s.arrEnv 4 ∨ p.1 = s.arrEnv 5 ∨ p.1 = s.arrEnv 6) ∧
          t ≤ 3 * i + 2 ∧ 0 < coleHeightSpan h t i ∧
          coleStageOff h t i ≤ p.2 ∧ p.2 < coleStageOff h t i + coleHeightSpan h t i) ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ p.2 < k) ∨ p.1 = s.arrEnv 1 ∨ p.1 = s.arrEnv 2 ∨ p.1 = s.arrEnv 3 ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      W ≤ 40 + 6000 * (if t ≤ 3 * i + 2 then coleHeightSpan h t i else 0) ∧ D ≤ 2550 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hc1F : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).Fits
      w s.mem s.arrEnv s.env :=
    WExpr.fits_le (w := w) (by omega) (WExpr.fits_reg (by omega))
      (WExpr.fits_add
        (WExpr.fits_mul (WExpr.fits_const (by omega)) (WExpr.fits_reg (by omega))
          (by simp [he4]; omega))
        (WExpr.fits_const (by omega))
        (by simp [he4]; omega))
  have hc1R : ∀ p, ¬ (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).Reads
      w s.mem s.arrEnv s.env p := fun p ↦ WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p
  by_cases hact : t ≤ 3 * i + 2
  · have hc1T : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).eval
        w s.mem s.arrEnv s.env ≠ 0 := by
      simp [he3, he4, hact]
    have hc2F : (WExpr.eq (.reg 4) (.const 0)).Fits w s.mem s.arrEnv s.env :=
      WExpr.fits_eq (w := w) (by omega) (WExpr.fits_reg (by omega)) (WExpr.fits_const (by omega))
    by_cases hi0 : i = 0
    · -- Height 0 leaf copy (t ∈ {1, 2})
      have hc2T : (WExpr.eq (.reg 4) (.const 0)).eval w s.mem s.arrEnv s.env ≠ 0 := by
        simp [he4, hi0]
      have hOff := coleStageOffExpr_spec (w := w) (mem := s.mem) (arrEnv := s.arrEnv)
        (env := s.env) (hE := .reg 1) (PE := .reg 2) (tE := .reg 3) (iE := .reg 4)
        (h := h) (t := t) (i := i) hw (WExpr.fits_reg (by omega)) (WExpr.fits_reg (by omega))
        (WExpr.fits_reg (by omega)) (WExpr.fits_reg (by omega)) he1 he2 he3 he4
        rfl rfl rfl rfl hact h4P hht (by omega)
      let s1 := s.setReg 5 (coleStageOff h t i)
      have hE1 := Eval.setReg_eq (mode := .crew) (r := 5) hOff.1 hOff.2.1
        (funext fun p ↦ propext ⟨hOff.2.2 p, False.elim⟩)
      have hspan : coleHeightSpan h t i = 2 ^ h := by
        subst hi0; rw [coleHeightSpan_eq_mul, coleListSize_eq_if]; simp
      have hoffLe : coleStageOff h t i + 2 ^ h ≤ 4 * 2 ^ h := by
        have := coleStageOff_add_span_le hih hact; rwa [hspan] at this
      rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 10) (arrReg := 4)
          (countExpr := .reg 2) (condExpr := .const 1)
          (idxExpr := .add (.reg 5) (.reg 10)) (valExpr := .reg 10)
          (s := s1) (WExpr.fits_reg (by simp [s1, he2]; omega))
          (fun u hu ↦ by
            have hu' : u < 2 ^ h := by simpa [s1, he2] using hu
            refine ⟨by omega, WExpr.fits_const (by omega), fun _ ↦ ⟨WExpr.fits_add
              (WExpr.fits_reg (by simp [s1]; omega))
              (WExpr.fits_reg (by simp; omega))
              (by simp [s1]; omega),
              WExpr.fits_reg (by simp; omega)⟩⟩)
          (fun u₁ _ u₂ _ _ _ hEq ↦ by
            simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, s1,
                PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
                Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 10)] at hEq
            omega) with
        ⟨mem2, hE2, hw2, _⟩
      let s2 : PRAMState := { s1 with mem := mem2 }
      have hFull : Eval .crew w coleHeightProg s s2 _ _ _ _ :=
        Eval.ifNz_true hc1F hc1T (Eval.ifNz_true hc2F hc2T (Eval.seq hE1 hE2))
      refine ⟨s2, _, _, _, _, hFull, ?_, fun h1 ↦ by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ u hu p hp
        subst hi0
        have hp0 : p = 0 := by rw [coleListSize_eq_if] at hp; simp at hp; omega
        subst hp0
        have hw := hw2 u (by simpa [s1, he2] using hu)
          (by simp)
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, s1, PRAMState.setReg_mem,
            PRAMState.setReg_env, PRAMState.setReg_arrEnv, Function.update_self,
            Function.update_of_ne (by decide : (5 : ℕ) ≠ 10)] at hw
        change mem2 (s.arrEnv 4) _ = _
        have hAddr : coleStageOff h t 0 + u * coleListSize 0 t + 0 = coleStageOff h t 0 + u := by
          rw [coleListSize_eq_if]; simp
        rw [hAddr, hw]; simp [coleList_zero]
      · intro _ _ u _ p hp
        subst hi0; rw [coleSupSize_eq_if] at hp; simp [show t ≤ 2 by omega] at hp
      · intro p hp
        rcases hp with h | ⟨ha, u, hu, _, hEq⟩
        · exact False.elim h
        · have hu' : u < 2 ^ h := by simpa [s1, he2] using hu
          simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, s1, PRAMState.setReg_mem,
              PRAMState.setReg_env, PRAMState.setReg_arrEnv, Function.update_self,
              Function.update_of_ne (by decide : (5 : ℕ) ≠ 10)] at hEq
          left; exact ⟨Or.inl ha, hact, by rw [hspan]; exact Nat.two_pow_pos _, by omega,
            by rw [hspan]; omega⟩
      · intro p hp
        rcases hp with hr | hr | h | h
        · exact False.elim (hc1R p hr)
        · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
        · exact False.elim h
        · rcases h with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩
          · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
          · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hc)
          · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hi)
          · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hv)
      · simp only [hact, ite_true, hspan]
        have hL : (WExpr.reg 2).eval w s1.mem s1.arrEnv s1.env = 2 ^ h := he2
        rw [hL]
        have hcO : (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4)).cost ≤ 100 := by decide
        have hc12 : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).cost +
            (WExpr.eq (.reg 4) (.const 0)).cost ≤ 15 := by decide
        have hcW : 1 + (WExpr.const 1).cost + (WExpr.add (.reg 5) (.reg 10)).cost +
            (WExpr.reg 10).cost ≤ 10 := by decide
        have hPpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
        have hmw : max 1 (2 ^ h) * (1 + (WExpr.const 1).cost + (WExpr.add (.reg 5) (.reg 10)).cost +
            (WExpr.reg 10).cost) ≤ 2 ^ h * 10 := by
          rw [max_eq_right hPpos]; exact Nat.mul_le_mul_left _ hcW
        have hC : (WExpr.reg 2).cost = 1 := rfl
        rw [hC]; omega
      · have hcO : (coleStageOffExpr (.reg 1) (.reg 2) (.reg 3) (.reg 4)).cost ≤ 100 := by decide
        have hc12 : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).cost +
            (WExpr.eq (.reg 4) (.const 0)).cost ≤ 15 := by decide
        have hcD : (WExpr.reg 2).cost + 1 + (WExpr.const 1).cost +
            (WExpr.add (.reg 5) (.reg 10)).cost + (WExpr.reg 10).cost ≤ 15 := by decide
        omega
    · -- i ≥ 1
      have hi1 : 1 ≤ i := by omega
      have hc2F' : (WExpr.eq (.reg 4) (.const 0)).eval w s.mem s.arrEnv s.env = 0 := by
        simp [he4, hi0]
      have hc3F : (WExpr.le (.reg 3) (.mul (.const 2) (.reg 4))).Fits w s.mem s.arrEnv s.env :=
        WExpr.fits_le (w := w) (by omega) (WExpr.fits_reg (by omega))
          (WExpr.fits_mul (WExpr.fits_const (by omega)) (WExpr.fits_reg (by omega))
            (by simp [he4]; omega))
      by_cases hle2i : t ≤ 2 * i
      · have hc3T : (WExpr.le (.reg 3) (.mul (.const 2) (.reg 4))).eval
            w s.mem s.arrEnv s.env ≠ 0 := by
          simp [he3, he4, hle2i]
        have hFull : Eval .crew w coleHeightProg s s _ _ _ _ :=
          Eval.ifNz_true hc1F hc1T
            (Eval.ifNz_false hc2F hc2F' (Eval.ifNz_true hc3F hc3T (Eval.skip s)))
        refine ⟨s, _, _, _, _, hFull, ?_, fun _ h2 ↦ by omega, ?_, fun _ h ↦ False.elim h, ?_,
          ?_, ?_⟩
        · intro _ _ _ p hp; rw [coleListSize_eq_if] at hp; simp [hi0, hle2i] at hp
        · intro _ _ _ _ p hp; rw [coleSupSize_eq_if] at hp; simp [show t ≤ 2 * i + 2 by omega] at hp
        · intro p hp
          rcases hp with hr | hr | hr | h
          · exact False.elim (hc1R p hr)
          · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
          · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
          · exact False.elim h
        · have hC : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).cost +
              ((WExpr.eq (.reg 4) (.const 0)).cost +
                ((WExpr.le (.reg 3) (.mul (.const 2) (.reg 4))).cost + 0)) ≤ 40 := by decide
          omega
        · have hC : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).cost +
              ((WExpr.eq (.reg 4) (.const 0)).cost +
                ((WExpr.le (.reg 3) (.mul (.const 2) (.reg 4))).cost + 0)) ≤ 40 := by decide
          omega
      · have hc3F' : (WExpr.le (.reg 3) (.mul (.const 2) (.reg 4))).eval
            w s.mem s.arrEnv s.env = 0 := by
          simp [he3, he4, hle2i]
        have hc4F : (WExpr.le (.reg 3) (.mul (.const 3) (.reg 4))).Fits w s.mem s.arrEnv s.env :=
          WExpr.fits_le (w := w) (by omega) (WExpr.fits_reg (by omega))
            (WExpr.fits_mul (WExpr.fits_const (by omega)) (WExpr.fits_reg (by omega))
              (by simp [he4]; omega))
        by_cases hle3i : t ≤ 3 * i
        · -- Active merge
          have hc4T : (WExpr.le (.reg 3) (.mul (.const 3) (.reg 4))).eval
              w s.mem s.arrEnv s.env ≠ 0 := by
            simp [he3, he4, hle3i]
          rcases eval_coleHeightMergeProg hw hkP h4P hP2 hht h3h he0 he1 he2 he3 he4
              hi1 hih (by omega) hle3i hInputsNotAlloc hOutDisj hkeysFit hInv with
            ⟨s', Wb, Db, Rb, Tb, hEb, _, hLb, hSb, hTb, hRb, hWb, hDb⟩
          have hFull : Eval .crew w coleHeightProg s s' _ _ _ _ :=
            Eval.ifNz_true hc1F hc1T
              (Eval.ifNz_false hc2F hc2F' (Eval.ifNz_false hc3F hc3F'
                (Eval.ifNz_true hc4F hc4T hEb)))
          have hSpanPos : 0 < coleHeightSpan h t i := by
            rw [coleHeightSpan_eq_mul, coleListSize_eq_if]; simp only [hi0, hle2i, ite_false]
            exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
          refine ⟨s', _, _, _, _, hFull, fun _ u hu p hp ↦ (hLb u hu p hp).1,
            fun _ _ _ u hu p hp ↦ (hLb u hu p hp).2, fun hiLt _ u hu p hp ↦ hSb hiLt u hu p hp,
            ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases hTb p hp with ⟨ha, hlo, hhi⟩ | hAu
            · left; exact ⟨ha, hact, hSpanPos, hlo, hhi⟩
            · right; exact hAu
          · intro p hp
            rcases hp with hr | hr | hr | hr | hr
            · exact False.elim (hc1R p hr)
            · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
            · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
            · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
            · exact hRb p hr
          · simp only [hact, ite_true]
            have hC : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).cost +
                ((WExpr.eq (.reg 4) (.const 0)).cost +
                  ((WExpr.le (.reg 3) (.mul (.const 2) (.reg 4))).cost +
                    (WExpr.le (.reg 3) (.mul (.const 3) (.reg 4))).cost)) ≤ 40 := by decide
            omega
          · have hC : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).cost +
                ((WExpr.eq (.reg 4) (.const 0)).cost +
                  ((WExpr.le (.reg 3) (.mul (.const 2) (.reg 4))).cost +
                    (WExpr.le (.reg 3) (.mul (.const 3) (.reg 4))).cost)) ≤ 30 := by decide
            omega
        · -- Completed copy (t = 3 * i + 1 or 3 * i + 2)
          have hc4F' : (WExpr.le (.reg 3) (.mul (.const 3) (.reg 4))).eval
              w s.mem s.arrEnv s.env = 0 := by
            simp [he3, he4, hle3i]
          have htCopy : t = 3 * i + 1 ∨ t = 3 * i + 2 := by omega
          rcases eval_coleHeightCopyProg hw h4P hht h3h he1 he2 he3 he4 hi1 hih htCopy
              ⟨hOutDisj.2.1, hOutDisj.2.2.2.2.1, hOutDisj.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ hInv with
            ⟨s', Wb, Db, Rb, Tb, hEb, _, hLb, hSb, hTb, hRb, hWb, hDb⟩
          have hFull : Eval .crew w coleHeightProg s s' _ _ _ _ :=
            Eval.ifNz_true hc1F hc1T
              (Eval.ifNz_false hc2F hc2F' (Eval.ifNz_false hc3F hc3F'
                (Eval.ifNz_false hc4F hc4F' hEb)))
          have hSpanPos : 0 < coleHeightSpan h t i := by
            rw [coleHeightSpan_eq hih hact]
            have hdisj : t = 3 * i + 2 ∨ t = 3 * i + 1 := htCopy.symm
            simp only [hdisj, ite_true]; exact Nat.two_pow_pos h
          refine ⟨s', _, _, _, _, hFull, fun _ ↦ hLb, fun _ _ h3 ↦ by omega,
            fun hiLt _ ↦ hSb hiLt, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases hTb p hp with ⟨ha, hlo, hhi⟩
            left
            exact ⟨ha.elim Or.inl (fun h ↦ Or.inr (Or.inr h)), hact, hSpanPos, hlo, hhi⟩
          · intro p hp
            rcases hp with hr | hr | hr | hr | hr
            · exact False.elim (hc1R p hr)
            · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
            · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
            · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
            · exact Or.inr (Or.inl (hRb p hr))
          · simp only [hact, ite_true]
            have hC : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).cost +
                ((WExpr.eq (.reg 4) (.const 0)).cost +
                  ((WExpr.le (.reg 3) (.mul (.const 2) (.reg 4))).cost +
                    (WExpr.le (.reg 3) (.mul (.const 3) (.reg 4))).cost)) ≤ 40 := by decide
            omega
          · have hC : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).cost +
                ((WExpr.eq (.reg 4) (.const 0)).cost +
                  ((WExpr.le (.reg 3) (.mul (.const 2) (.reg 4))).cost +
                    (WExpr.le (.reg 3) (.mul (.const 3) (.reg 4))).cost)) ≤ 30 := by decide
            omega
  · -- Retired height (t > 3 * i + 2)
    have hc1Z : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).eval
        w s.mem s.arrEnv s.env = 0 := by
      simp [he3, he4, hact]
    have hFull : Eval .crew w coleHeightProg s s _ _ _ _ :=
      Eval.ifNz_false hc1F hc1Z (Eval.skip s)
    refine ⟨s, _, _, _, _, hFull,
      fun h ↦ absurd h hact, fun _ _ h ↦ by omega, fun _ h ↦ absurd h hact,
      fun _ h ↦ False.elim h, ?_, ?_, ?_⟩
    · intro p hp
      rcases hp with hr | h
      · exact False.elim (hc1R p hr)
      · exact False.elim h
    · have hC : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).cost ≤ 15 := by
        decide
      omega
    · have hC : (WExpr.le (.reg 3) (.add (.mul (.const 3) (.reg 4)) (.const 2))).cost ≤ 15 := by
        decide
      omega

/-- Exact CREW specification of `coleStageProg`: advances `ColeStageInv` from stage `t - 1` to
stage `t` (`1 ≤ t ≤ 3 * h`), allocating fresh `(L_next, rA_next, rSup_next)` in `arr 1, 2, 3`,
writing ONLY fresh `AllocUnder s.scope s.nextArr` arrays, in `≤ 25000 * 2^h` work and `≤ 2600`
depth! -/
theorem eval_coleStageProg {w : ℕ} {s : PRAMState} {k h t : ℕ}
    (hw : 4 ≤ w) (hkP : k ≤ 2 ^ h) (h4P : 4 * 2 ^ h < 2 ^ w) (hP2 : 2 ^ h + 2 < 2 ^ w)
    (hht : h + t + 2 < 2 ^ w) (h3h : 3 * h + 3 < 2 ^ w)
    (he0 : s.env 0 = k) (he1 : s.env 1 = h) (he2 : s.env 2 = 2 ^ h) (he3 : s.env 3 = t)
    (hInputsNotAlloc : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hkeysFit : ∀ j < k, s.mem (s.arrEnv 0) j < 2 ^ w)
    (hInv : ColeStageInv k (s.mem (s.arrEnv 0)) h (t - 1) s.mem
      (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)) :
    ∃ s' W D R T,
      Eval .crew w coleStageProg s s' W D R T ∧
      s'.env = s.env ∧ s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.arrEnv 0 = s.arrEnv 0 ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 1) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 2) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 3) ∧
      (∀ r ∈ [1, 2, 3], ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv r)) ∧
      (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid idx = s.mem aid idx) ∧
      ColeStageInv k (s.mem (s.arrEnv 0)) h t s'.mem (s'.arrEnv 1) (s'.arrEnv 2) (s'.arrEnv 3) ∧
      (∀ p, T p → AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ p.2 < k) ∨ p.1 = s.arrEnv 1 ∨ p.1 = s.arrEnv 2 ∨ p.1 = s.arrEnv 3 ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      W ≤ 25000 * 2 ^ h ∧ D ≤ 2600 := by
  set P := 2 ^ h
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hPpos : 1 ≤ P := Nat.one_le_two_pow
  have hAllocD : ∀ d : ℕ, AllocUnder s.scope s.nextArr ((s.nextArr + d) :: s.scope) := fun d ↦
    AllocUnder.mono (Nat.le_add_right s.nextArr d) (AllocUnder.self s.scope _)
  have hNeFresh : ∀ r ∈ [0, 1, 2, 3], ∀ d : ℕ,
      (s.nextArr + d) :: s.scope ≠ s.arrEnv r := fun r hr d ↦
    (AllocUnder.ne_of_not (hInputsNotAlloc r hr) (hAllocD d)).symm
  have hNeIdx : ∀ d₁ d₂ : ℕ, d₁ ≠ d₂ →
      (s.nextArr + d₁) :: s.scope ≠ (s.nextArr + d₂) :: s.scope := fun d₁ d₂ hne hEq ↦ by
    have := congrArg List.head? hEq; simp at this; omega
  -- Step 1: allocate L_next (arr 4), rA_next (arr 5), rSup_next (arr 6) of length 4 * P
  let Lnext : ArrId := (s.nextArr + 0) :: s.scope
  let rAnext : ArrId := (s.nextArr + 1) :: s.scope
  let rSnext : ArrId := (s.nextArr + 2) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 4) (var := 10)
      (lenExpr := .mul (.const 4) (.reg 2)) (initExpr := .const 0) (s := s)
      (WExpr.fits_mul (WExpr.fits_const (by omega)) (WExpr.fits_reg (by omega))
        (by simp [he2]; omega))
      (fun j hj ↦ by
        have : j < 4 * P := by simpa [he2] using hj
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem1, hE1, _, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 4 Lnext, nextArr := s.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 5) (var := 10)
      (lenExpr := .mul (.const 4) (.reg 2)) (initExpr := .const 0) (s := s1)
      (WExpr.fits_mul (WExpr.fits_const (by omega)) (WExpr.fits_reg (by simp [s1]; omega))
        (by simp [s1, he2]; omega))
      (fun j hj ↦ by
        have : j < 4 * P := by simpa [s1, he2] using hj
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem2, hE2, _, ho2⟩
  let s2 : PRAMState :=
    { s1 with mem := mem2, arrEnv := Function.update s1.arrEnv 5 rAnext, nextArr := s1.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 6) (var := 10)
      (lenExpr := .mul (.const 4) (.reg 2)) (initExpr := .const 0) (s := s2)
      (WExpr.fits_mul (WExpr.fits_const (by omega)) (WExpr.fits_reg (by simp [s2, s1]; omega))
        (by simp [s2, s1, he2]; omega))
      (fun j hj ↦ by
        have : j < 4 * P := by simpa [s2, s1, he2] using hj
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem3, hE3, _, ho3⟩
  let s3 : PRAMState :=
    { s2 with mem := mem3, arrEnv := Function.update s2.arrEnv 6 rSnext, nextArr := s2.nextArr + 1 }
  have hs3_pres : ∀ aid idx, aid ≠ Lnext → aid ≠ rAnext → aid ≠ rSnext →
      s3.mem aid idx = s.mem aid idx := fun aid idx h1 h2 h3 ↦ by
    change mem3 aid idx = _; rw [ho3 _ _ (Or.inl h3)]
    change mem2 aid idx = _; rw [ho2 _ _ (Or.inl h2)]
    exact ho1 _ _ (Or.inl h1)
  have hs3_a : s3.arrEnv 0 = s.arrEnv 0 ∧ s3.arrEnv 1 = s.arrEnv 1 ∧ s3.arrEnv 2 = s.arrEnv 2 ∧
      s3.arrEnv 3 = s.arrEnv 3 ∧ s3.arrEnv 4 = Lnext ∧ s3.arrEnv 5 = rAnext ∧
      s3.arrEnv 6 = rSnext := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s3, s2, s1]
  have hs3_inMem : ∀ r ∈ [0, 1, 2, 3], ∀ idx, s3.mem (s.arrEnv r) idx = s.mem (s.arrEnv r) idx :=
    fun r hr idx ↦ hs3_pres _ idx (hNeFresh r hr 0).symm (hNeFresh r hr 1).symm
      (hNeFresh r hr 2).symm
  have hs3_keys : s3.mem (s.arrEnv 0) = s.mem (s.arrEnv 0) := funext (hs3_inMem 0 (by decide))
  have hs3_Inv : ColeStageInv k (s3.mem (s3.arrEnv 0)) h (t - 1) s3.mem
      (s3.arrEnv 1) (s3.arrEnv 2) (s3.arrEnv 3) := by
    rw [hs3_a.1, hs3_a.2.1, hs3_a.2.2.1, hs3_a.2.2.2.1, hs3_keys]
    refine ⟨fun i hi hti u hu p hp ↦ ?_, fun i hi1 hi ht1' ht2' u hu p hp ↦ ?_,
      fun i hi hti u hu p hp ↦ ?_⟩
    · rw [hs3_inMem 1 (by decide)]; exact hInv.1 i hi hti u hu p hp
    · rw [hs3_inMem 2 (by decide)]; exact hInv.2.1 i hi1 hi ht1' ht2' u hu p hp
    · rw [hs3_inMem 3 (by decide)]; exact hInv.2.2 i hi hti u hu p hp
  have hs3_notAlloc : ∀ i, ∀ r ∈ [0, 1, 2, 3, 4, 5, 6],
      ¬ AllocUnder (i :: s3.nextArr :: s3.scope) 0 (s3.arrEnv r) := fun i r hr hAu ↦ by
    have hAu' : AllocUnder s.scope (s.nextArr + 3) (s3.arrEnv r) := AllocUnder.of_parChild hAu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hInputsNotAlloc 0 (by decide) (hs3_a.1 ▸ AllocUnder.mono (by omega) hAu')
    · exact hInputsNotAlloc 1 (by decide) (hs3_a.2.1 ▸ AllocUnder.mono (by omega) hAu')
    · exact hInputsNotAlloc 2 (by decide) (hs3_a.2.2.1 ▸ AllocUnder.mono (by omega) hAu')
    · exact hInputsNotAlloc 3 (by decide) (hs3_a.2.2.2.1 ▸ AllocUnder.mono (by omega) hAu')
    · exact not_allocUnder_cons_of_lt (by omega : s.nextArr + 0 < s.nextArr + 3)
        (hs3_a.2.2.2.2.1 ▸ hAu')
    · exact not_allocUnder_cons_of_lt (by omega : s.nextArr + 1 < s.nextArr + 3)
        (hs3_a.2.2.2.2.2.1 ▸ hAu')
    · exact not_allocUnder_cons_of_lt (by omega : s.nextArr + 2 < s.nextArr + 3)
        (hs3_a.2.2.2.2.2.2 ▸ hAu')
  have hs3_disj :
      s3.arrEnv 4 ≠ s3.arrEnv 5 ∧ s3.arrEnv 4 ≠ s3.arrEnv 6 ∧ s3.arrEnv 5 ≠ s3.arrEnv 6 ∧
      s3.arrEnv 4 ≠ s3.arrEnv 0 ∧ s3.arrEnv 4 ≠ s3.arrEnv 1 ∧ s3.arrEnv 4 ≠ s3.arrEnv 2 ∧
      s3.arrEnv 4 ≠ s3.arrEnv 3 ∧
      s3.arrEnv 5 ≠ s3.arrEnv 0 ∧ s3.arrEnv 5 ≠ s3.arrEnv 1 ∧ s3.arrEnv 5 ≠ s3.arrEnv 2 ∧
      s3.arrEnv 5 ≠ s3.arrEnv 3 ∧
      s3.arrEnv 6 ≠ s3.arrEnv 0 ∧ s3.arrEnv 6 ≠ s3.arrEnv 1 ∧ s3.arrEnv 6 ≠ s3.arrEnv 2 ∧
      s3.arrEnv 6 ≠ s3.arrEnv 3 := by
    rw [hs3_a.1, hs3_a.2.1, hs3_a.2.2.1, hs3_a.2.2.2.1, hs3_a.2.2.2.2.1, hs3_a.2.2.2.2.2.1,
      hs3_a.2.2.2.2.2.2]
    exact ⟨hNeIdx 0 1 (by decide), hNeIdx 0 2 (by decide), hNeIdx 1 2 (by decide),
      hNeFresh 0 (by decide) 0, hNeFresh 1 (by decide) 0, hNeFresh 2 (by decide) 0,
      hNeFresh 3 (by decide) 0,
      hNeFresh 0 (by decide) 1, hNeFresh 1 (by decide) 1, hNeFresh 2 (by decide) 1,
      hNeFresh 3 (by decide) 1,
      hNeFresh 0 (by decide) 2, hNeFresh 1 (by decide) 2, hNeFresh 2 (by decide) 2,
      hNeFresh 3 (by decide) 2⟩
  -- Step 2: parFor i < h + 1 running coleHeightProg
  let Tbound (i : ℕ) (p : ArrId × ℕ) : Prop :=
    ((p.1 = Lnext ∨ p.1 = rAnext ∨ p.1 = rSnext) ∧
      t ≤ 3 * i + 2 ∧ 0 < coleHeightSpan h t i ∧
      coleStageOff h t i ≤ p.2 ∧ p.2 < coleStageOff h t i + coleHeightSpan h t i) ∨
    AllocUnder (i :: s3.nextArr :: s3.scope) 0 p.1
  let Rbound (i : ℕ) (p : ArrId × ℕ) : Prop :=
    (p.1 = s.arrEnv 0 ∧ p.2 < k) ∨ p.1 = s.arrEnv 1 ∨ p.1 = s.arrEnv 2 ∨ p.1 = s.arrEnv 3 ∨
    AllocUnder (i :: s3.nextArr :: s3.scope) 0 p.1
  let Post (i : ℕ) (st' : PRAMState) : Prop :=
    (t ≤ 3 * i + 2 → ∀ u < 2 ^ (h - i), ∀ p (hp : p < coleListSize i t),
      st'.mem Lnext (coleStageOff h t i + u * coleListSize i t + p) =
        (coleList (coleLt k (s.mem (s.arrEnv 0))) i u t)[p]'(by rw [length_coleList]; exact hp)) ∧
    (1 ≤ i → 2 * i < t → t ≤ 3 * i → ∀ u < 2 ^ (h - i), ∀ p (hp : p < coleListSize i t),
      st'.mem rAnext (coleStageOff h t i + u * coleListSize i t + p) =
        rankOf (coleLt k (s.mem (s.arrEnv 0)))
          (coleSup (coleLt k (s.mem (s.arrEnv 0))) (i - 1) (2 * u) t)
          ((coleList (coleLt k (s.mem (s.arrEnv 0))) i u t)[p]'(by
            rw [length_coleList]; exact hp))) ∧
    (i < h → ∀ ht' : t ≤ 3 * i + 2, ∀ u < 2 ^ (h - i), ∀ p (hp : p < coleSupSize i t),
      st'.mem rSnext (coleStageOff h t i + u * coleListSize i t + p) =
        rankOf (coleLt k (s.mem (s.arrEnv 0)))
          (coleSup (coleLt k (s.mem (s.arrEnv 0))) i u (t + 1))
          ((coleSup (coleLt k (s.mem (s.arrEnv 0))) i u t)[p]'(by
            rw [length_coleSup _ (by omega)]; exact hp)))
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 4)
      (countExpr := .add (.reg 1) (.const 1)) (body := coleHeightProg) (s := s3)
      (WExpr.fits_add (WExpr.fits_reg (by simp [s3, s2, s1]; omega))
        (WExpr.fits_const (by omega)) (by simp [s3, s2, s1, he1]; omega))
      Post (fun i ↦ 40 + 6000 * (if t ≤ 3 * i + 2 then coleHeightSpan h t i else 0))
      (fun _ ↦ 2550) Rbound Tbound
      (fun i hi ↦ by
        have hih : i ≤ h := by
          have : i < h + 1 := by
            simpa [s3, s2, s1, he1] using hi
          omega
        let stI : PRAMState :=
          { s3 with env := Function.update s3.env 4 i, scope := i :: s3.nextArr :: s3.scope,
                    nextArr := 0 }
        rcases eval_coleHeightProg (w := w) (s := stI) (k := k) (h := h) (t := t) (i := i)
            hw hkP h4P hP2 hht h3h
            (by simp [stI, s3, s2, s1, he0]) (by simp [stI, s3, s2, s1, he1])
            (by simp [stI, s3, s2, s1, he2, P]) (by simp [stI, s3, s2, s1, he3])
            (by simp [stI]) hih (hs3_notAlloc i) hs3_disj
            (by simpa [stI, hs3_a.1, hs3_keys] using hkeysFit) hs3_Inv with
          ⟨st', Wi, Di, Ri, Ti, hEi, hLi, hAi, hSi, hTi, hRi, hWi, hDi⟩
        refine ⟨by omega, st', Wi, Di, Ri, Ti, hEi, ⟨?_, ?_, ?_⟩, hWi, hDi, ?_, ?_⟩
        · simpa [stI, hs3_a.1, hs3_a.2.2.2.2.1, hs3_keys] using hLi
        · simpa [stI, hs3_a.1, hs3_a.2.2.2.2.2.1, hs3_keys] using hAi
        · simpa [stI, hs3_a.1, hs3_a.2.2.2.2.2.2, hs3_keys] using hSi
        · intro p hp
          simpa [stI, hs3_a.1, hs3_a.2.1, hs3_a.2.2.1, hs3_a.2.2.2.1] using hRi p hp
        · intro p hp
          simpa [stI, hs3_a.2.2.2.2.1, hs3_a.2.2.2.2.2.1, hs3_a.2.2.2.2.2.2] using hTi p hp)
      (fun i₁ h1 i₂ h2 hne p ⟨hT1, hT2⟩ ↦ by
        have h1h : i₁ ≤ h := by
          have : i₁ < h + 1 := by
            simpa [s3, s2, s1, he1] using h1
          omega
        have h2h : i₂ ≤ h := by
          have : i₂ < h + 1 := by
            simpa [s3, s2, s1, he1] using h2
          omega
        rcases hT1 with ⟨ha1, ht1', hsp1, hlo1, hhi1⟩ | hAu1
        · rcases hT2 with ⟨_, ht2', hsp2, hlo2, hhi2⟩ | hAu2
          · rcases coleStageOff_disjoint h1h h2h ht1' ht2' hsp1 hsp2 hne with h | h <;> omega
          · rcases ha1 with h | h | h
            · exact hs3_notAlloc i₂ 4 (by decide) (hs3_a.2.2.2.2.1.symm ▸ h ▸ hAu2)
            · exact hs3_notAlloc i₂ 5 (by decide) (hs3_a.2.2.2.2.2.1.symm ▸ h ▸ hAu2)
            · exact hs3_notAlloc i₂ 6 (by decide) (hs3_a.2.2.2.2.2.2.symm ▸ h ▸ hAu2)
        · rcases hT2 with ⟨ha2, _, _, _, _⟩ | hAu2
          · rcases ha2 with h | h | h
            · exact hs3_notAlloc i₁ 4 (by decide) (hs3_a.2.2.2.2.1.symm ▸ h ▸ hAu1)
            · exact hs3_notAlloc i₁ 5 (by decide) (hs3_a.2.2.2.2.2.1.symm ▸ h ▸ hAu1)
            · exact hs3_notAlloc i₁ 6 (by decide) (hs3_a.2.2.2.2.2.2.symm ▸ h ▸ hAu1)
          · exact not_allocUnder_both_of_ne hne ⟨hAu1, hAu2⟩)
      (fun i₁ _ i₂ _ hne p ⟨hR1, hT2⟩ ↦ by
        rcases hR1 with ⟨h0, _⟩ | h1' | h2' | h3' | hAu1
        · rcases hT2 with ⟨ha2, _, _, _, _⟩ | hAu2
          · rcases ha2 with h | h | h
            · exact hNeFresh 0 (by decide) 0 (h.symm.trans h0)
            · exact hNeFresh 0 (by decide) 1 (h.symm.trans h0)
            · exact hNeFresh 0 (by decide) 2 (h.symm.trans h0)
          · exact hs3_notAlloc i₂ 0 (by decide) (hs3_a.1.symm ▸ h0 ▸ hAu2)
        · rcases hT2 with ⟨ha2, _, _, _, _⟩ | hAu2
          · rcases ha2 with h | h | h
            · exact hNeFresh 1 (by decide) 0 (h.symm.trans h1')
            · exact hNeFresh 1 (by decide) 1 (h.symm.trans h1')
            · exact hNeFresh 1 (by decide) 2 (h.symm.trans h1')
          · exact hs3_notAlloc i₂ 1 (by decide) (hs3_a.2.1.symm ▸ h1' ▸ hAu2)
        · rcases hT2 with ⟨ha2, _, _, _, _⟩ | hAu2
          · rcases ha2 with h | h | h
            · exact hNeFresh 2 (by decide) 0 (h.symm.trans h2')
            · exact hNeFresh 2 (by decide) 1 (h.symm.trans h2')
            · exact hNeFresh 2 (by decide) 2 (h.symm.trans h2')
          · exact hs3_notAlloc i₂ 2 (by decide) (hs3_a.2.2.1.symm ▸ h2' ▸ hAu2)
        · rcases hT2 with ⟨ha2, _, _, _, _⟩ | hAu2
          · rcases ha2 with h | h | h
            · exact hNeFresh 3 (by decide) 0 (h.symm.trans h3')
            · exact hNeFresh 3 (by decide) 1 (h.symm.trans h3')
            · exact hNeFresh 3 (by decide) 2 (h.symm.trans h3')
          · exact hs3_notAlloc i₂ 3 (by decide) (hs3_a.2.2.2.1.symm ▸ h3' ▸ hAu2)
        · rcases hT2 with ⟨ha2, _, _, _, _⟩ | hAu2
          · rcases ha2 with h | h | h
            · exact hs3_notAlloc i₁ 4 (by decide) (hs3_a.2.2.2.2.1.symm ▸ h ▸ hAu1)
            · exact hs3_notAlloc i₁ 5 (by decide) (hs3_a.2.2.2.2.2.1.symm ▸ h ▸ hAu1)
            · exact hs3_notAlloc i₁ 6 (by decide) (hs3_a.2.2.2.2.2.2.symm ▸ h ▸ hAu1)
          · exact not_allocUnder_both_of_ne hne ⟨hAu1, hAu2⟩) with
    ⟨mem4, st4, W4, D4, R4, T4, hE4, hPost4, hwB4, hoB4, hW4, hD4, hR4, hT4⟩
  let s4 : PRAMState := { s3 with mem := mem4, nextArr := s3.nextArr + 1 }
  let s5 := s4.setArr 1 (s4.arrEnv 4)
  let s6 := s5.setArr 2 (s5.arrEnv 5)
  let s7 := s6.setArr 3 (s6.arrEnv 6)
  have hE5 : Eval .crew w (.copyArrReg 1 4) s4 s5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    .copyArrReg 1 4 s4
  have hE6 : Eval .crew w (.copyArrReg 2 5) s5 s6 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    .copyArrReg 2 5 s5
  have hE7 : Eval .crew w (.copyArrReg 3 6) s6 s7 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    .copyArrReg 3 6 s6
  have hFull := Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3
    (Eval.seq hE4 (Eval.seq hE5 (Eval.seq hE6 hE7)))))
  have hs7_a : s7.arrEnv 0 = s.arrEnv 0 ∧ s7.arrEnv 1 = Lnext ∧ s7.arrEnv 2 = rAnext ∧
      s7.arrEnv 3 = rSnext := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s7, s6, s5, s4, s3, s2, s1]
  have hs3_nx : s3.nextArr = s.nextArr + 3 := rfl
  refine ⟨s7, _, _, _, _, hFull, rfl, rfl,
    by simp [s7, s6, s5, s4, s3, s2, s1]; omega,
    hs7_a.1, hs7_a.2.1 ▸ hAllocD 0, hs7_a.2.2.1 ▸ hAllocD 1, hs7_a.2.2.2 ▸ hAllocD 2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hnx : s7.nextArr = s.nextArr + 4 := by
      change s.nextArr + 1 + 1 + 1 + 1 = s.nextArr + 4; omega
    rcases hr with rfl | rfl | rfl
    · rw [hs7_a.2.1, hnx]; exact not_allocUnder_cons_of_lt (by omega)
    · rw [hs7_a.2.2.1, hnx]; exact not_allocUnder_cons_of_lt (by omega)
    · rw [hs7_a.2.2.2, hnx]; exact not_allocUnder_cons_of_lt (by omega)
  · intro aid idx hAu
    change mem4 aid idx = _
    rw [hoB4 aid idx (fun i _ hTb ↦ by
      rcases hTb with ⟨ha, _, _, _, _⟩ | hAu'
      · rcases ha with h | h | h
        · change aid = Lnext at h; rw [h] at hAu; exact hAu (hAllocD 0)
        · change aid = rAnext at h; rw [h] at hAu; exact hAu (hAllocD 1)
        · change aid = rSnext at h; rw [h] at hAu; exact hAu (hAllocD 2)
      · exact hAu (AllocUnder.mono (by rw [hs3_nx]; omega)
          (AllocUnder.of_parChild hAu')))]
    exact hs3_pres aid idx (AllocUnder.ne_of_not hAu (hAllocD 0))
      (AllocUnder.ne_of_not hAu (hAllocD 1)) (AllocUnder.ne_of_not hAu (hAllocD 2))
  · rw [hs7_a.2.1, hs7_a.2.2.1, hs7_a.2.2.2]
    refine ⟨fun i hih hti u hu p hp ↦ ?_, fun i hi1 hih ht1' ht2' u hu p hp ↦ ?_,
      fun i hih hti u hu p hp ↦ ?_⟩
    · have hi' : i < (WExpr.add (.reg 1) (.const 1)).eval w s3.mem s3.arrEnv s3.env := by
        simp [s3, s2, s1, he1]; omega
      have hspPos : 0 < coleHeightSpan h t i := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      have hidxHi : coleStageOff h t i + u * coleListSize i t + p <
          coleStageOff h t i + coleHeightSpan h t i := by
        have : (u + 1) * coleListSize i t ≤ 2 ^ (h - i) * coleListSize i t :=
          Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at this
        change coleStageOff h t i + u * coleListSize i t + p <
          coleStageOff h t i + 2 ^ (h - i) * coleListSize i t; omega
      change mem4 Lnext _ = _
      rw [hwB4 i hi' Lnext _ (Or.inl ⟨Or.inl rfl, hti, hspPos, by omega, hidxHi⟩)]
      exact (hPost4 i hi').1 hti u hu p hp
    · have hi' : i < (WExpr.add (.reg 1) (.const 1)).eval w s3.mem s3.arrEnv s3.env := by
        simp [s3, s2, s1, he1]; omega
      have hspPos : 0 < coleHeightSpan h t i := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      have hidxHi : coleStageOff h t i + u * coleListSize i t + p <
          coleStageOff h t i + coleHeightSpan h t i := by
        have : (u + 1) * coleListSize i t ≤ 2 ^ (h - i) * coleListSize i t :=
          Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at this
        change coleStageOff h t i + u * coleListSize i t + p <
          coleStageOff h t i + 2 ^ (h - i) * coleListSize i t; omega
      change mem4 rAnext _ = _
      rw [hwB4 i hi' rAnext _ (Or.inl ⟨Or.inr (Or.inl rfl), by omega, hspPos, by omega, hidxHi⟩)]
      exact (hPost4 i hi').2.1 hi1 ht1' ht2' u hu p hp
    · have hi' : i < (WExpr.add (.reg 1) (.const 1)).eval w s3.mem s3.arrEnv s3.env := by
        simp [s3, s2, s1, he1]; omega
      have hpL : p < coleListSize i t := lt_of_lt_of_le hp (coleSupSize_le_coleListSize i t)
      have hspPos : 0 < coleHeightSpan h t i := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      have hidxHi : coleStageOff h t i + u * coleListSize i t + p <
          coleStageOff h t i + coleHeightSpan h t i := by
        have : (u + 1) * coleListSize i t ≤ 2 ^ (h - i) * coleListSize i t :=
          Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at this
        change coleStageOff h t i + u * coleListSize i t + p <
          coleStageOff h t i + 2 ^ (h - i) * coleListSize i t; omega
      change mem4 rSnext _ = _
      rw [hwB4 i hi' rSnext _ (Or.inl ⟨Or.inr (Or.inr rfl), hti, hspPos, by omega, hidxHi⟩)]
      exact (hPost4 i hi').2.2 hih hti u hu p hp
  · intro p hp
    rcases hp with h | h | h | h | h | h | h
    · rw [h.1]; exact hAllocD 0
    · rw [h.1]; exact hAllocD 1
    · rw [h.1]; exact hAllocD 2
    · rcases hT4 p h with ⟨i, _, hTb⟩
      rcases hTb with ⟨ha, _, _, _, _⟩ | hAu
      · rcases ha with h | h | h
        · rw [h]; exact hAllocD 0
        · rw [h]; exact hAllocD 1
        · rw [h]; exact hAllocD 2
      · exact AllocUnder.mono (by rw [hs3_nx]; omega) (AllocUnder.of_parChild hAu)
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
  · intro p hp
    rcases hp with h | h | h | h | h | h | h
    · rcases h with hr | ⟨_, _, hr⟩ <;> simp at hr
    · rcases h with hr | ⟨_, _, hr⟩ <;> simp at hr
    · rcases h with hr | ⟨_, _, hr⟩ <;> simp at hr
    · rcases hR4 p h with hr | ⟨i, _, hRb⟩
      · simp at hr
      · rcases hRb with h | h | h | h | hAu
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (AllocUnder.mono (by rw [hs3_nx]; omega) (AllocUnder.of_parChild hAu)))))
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
  · have hCnt : (WExpr.add (.reg 1) (.const 1)).eval w s3.mem s3.arrEnv s3.env = h + 1 := by
      simp [s3, s2, s1, he1]
    have hL1 : (WExpr.mul (.const 4) (.reg 2)).eval w s.mem s.arrEnv s.env = 4 * P := by
      simp [he2, P]
    have hL2 : (WExpr.mul (.const 4) (.reg 2)).eval w s1.mem s1.arrEnv s1.env = 4 * P := by
      simp [s1, he2, P]
    have hL3 : (WExpr.mul (.const 4) (.reg 2)).eval w s2.mem s2.arrEnv s2.env = 4 * P := by
      simp [s2, s1, he2, P]
    rw [hCnt] at hW4
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum] at hW4
    have hSumSp := sum_coleHeightSpan_le h t
    have hHLt : h < P := Nat.lt_pow_self (by omega : 1 < 2)
    have hCmul : (WExpr.mul (.const 4) (.reg 2)).cost = 3 := rfl
    have hC0 : (WExpr.const 0).cost = 1 := rfl
    have hCadd : (WExpr.add (.reg 1) (.const 1)).cost = 3 := rfl
    rw [hL1, hL2, hL3, hCmul, hC0]
    rw [hCadd] at hW4
    omega
  · have hSup : (Finset.range ((WExpr.add (.reg 1) (.const 1)).eval w s3.mem s3.arrEnv s3.env)).sup
        (fun _ ↦ 2550) ≤ 2550 := Finset.sup_le fun _ _ ↦ le_refl 2550
    have hCmul : (WExpr.mul (.const 4) (.reg 2)).cost = 3 := rfl
    have hC0 : (WExpr.const 0).cost = 1 := rfl
    have hCadd : (WExpr.add (.reg 1) (.const 1)).cost = 3 := rfl
    rw [hCmul, hC0]; rw [hCadd] at hD4; omega

end Papers.arxiv_2608_08296
