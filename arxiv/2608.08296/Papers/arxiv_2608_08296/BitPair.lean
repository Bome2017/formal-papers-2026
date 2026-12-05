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

public import Papers.arxiv_2608_08296.Benefit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Work CREW PRAM General Bit-Pair Benefit Solver (Section 3)

This module builds the general bit-pair benefit solver `bitPairLinearProg` (`main.tex` L247–255)
on top of `monomialLinearProg` (`Theorem~\ref{thm:monomial-linear}`). Given `m` general bit-pair
constraints `(u, v, w00, w01, w10, w11)`, it symmetrizes them into XOR constraints
`(u, v, w00 + w11, w01 + w10)`, calls `monomialLinearProg` to find a good point `x`, evaluates
both `bitPairEval cs x` and `bitPairEval cs (!x)` via `prefixSumProg`, and returns the better of
`x` and `!x`.

## Main definitions

- `bitPairLinearProg`: CREW PRAM solver for general bit-pair benefit functions.

## Main results

- `eval_bitPairLinearProg` / `bitPair_linear`: computes a good point for `bitPairEval cs` in
  `O(n + m)` work and `O(log (n + 2) * log (m + 2))` depth on a CREW PRAM.
-/

public section

namespace Papers.arxiv_2608_08296

private theorem bp_weight_at_le_sum {n m : ℕ} {cs : List (BitPairConstraint n)}
    (hLen : cs.length = m) {e : ℕ} (he : e < m) :
    let c := cs[e]'(hLen ▸ he)
    c.w00 + c.w01 + c.w10 + c.w11 ≤
      ∑ j ∈ Finset.range m,
        (if h : j < m then
          let cj := cs[j]'(hLen ▸ h)
          cj.w00 + cj.w01 + cj.w10 + cj.w11
        else 0) := by
  have hMem : e ∈ Finset.range m := Finset.mem_range.mpr he
  have hLe := Finset.single_le_sum (f := fun j ↦
    if h : j < m then
      let cj := cs[j]'(hLen ▸ h)
      cj.w00 + cj.w01 + cj.w10 + cj.w11
    else 0) (fun _ _ ↦ Nat.zero_le _) hMem
  simpa [he] using hLe

private theorem bitPairEval_eq_sum {n m : ℕ} {cs : List (BitPairConstraint n)}
    (hLen : cs.length = m) (x : Fin n → Bool) :
    bitPairEval cs x =
      ∑ e ∈ Finset.range m,
        if he : e < m then (cs[e]'(hLen ▸ he)).eval x else 0 := by
  subst hLen
  induction cs with
  | nil => simp [bitPairEval_nil]
  | cons c rest ih =>
    rw [bitPairEval_cons]
    simp only [List.length_cons]
    rw [Finset.sum_range_succ', add_comm]
    simp only [Nat.zero_lt_succ, dite_true, List.getElem_cons_zero, add_lt_add_iff_right,
      List.getElem_cons_succ, ih]

private theorem bitPairEval_le_total {n m : ℕ} {cs : List (BitPairConstraint n)}
    (hLen : cs.length = m) (x : Fin n → Bool) :
    bitPairEval cs x ≤
      ∑ e ∈ Finset.range m,
        (if he : e < m then
          let c := cs[e]'(hLen ▸ he)
          c.w00 + c.w01 + c.w10 + c.w11
        else 0) := by
  rw [bitPairEval_eq_sum hLen]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs with he
  · rw [BitPairConstraint.eval_cases]
    cases x (cs[e]'(hLen ▸ he)).u <;> cases x (cs[e]'(hLen ▸ he)).v <;> simp <;> omega
  · exact le_refl 0

private def bpEvalXExpr : WExpr :=
  .ite (.load 8 (.load 0 (.reg 15)))
    (.ite (.load 8 (.load 1 (.reg 15))) (.load 5 (.reg 15)) (.load 4 (.reg 15)))
    (.ite (.load 8 (.load 1 (.reg 15))) (.load 3 (.reg 15)) (.load 2 (.reg 15)))

private def bpEvalNotXExpr : WExpr :=
  .ite (.load 8 (.load 0 (.reg 15)))
    (.ite (.load 8 (.load 1 (.reg 15))) (.load 2 (.reg 15)) (.load 3 (.reg 15)))
    (.ite (.load 8 (.load 1 (.reg 15))) (.load 4 (.reg 15)) (.load 5 (.reg 15)))

/-- Sub-program evaluating `bitPairEval cs x` (into `reg 10`) and `bitPairEval cs (!x)`
(into `reg 11`), then writing the better of `x` and `!x` into fresh `arr 0`. -/
private def bpPickBetterProg : PRAMProg :=
  .seq (.allocFill 9 15 (.reg 1) bpEvalXExpr) <|
  .seq (.allocFill 10 15 (.reg 1) bpEvalNotXExpr) <|
  .seq (.call [.reg 1] [9] [10] [] prefixSumProg) <|
  .seq (.call [.reg 1] [10] [11] [] prefixSumProg) <|
  .allocFill 0 15 (.reg 0)
    (.ite (.lt (.reg 10) (.reg 11)) (.sub (.const 1) (.load 8 (.reg 15))) (.load 8 (.reg 15)))

/-- General bit-pair benefit solver (`main.tex` L247–255) on a CREW PRAM.
Input: `env 0 = n`, `env 1 = m`, `arrEnv 0 = u`, `arrEnv 1 = v`, `arrEnv 2..5 = w00, w01, w10, w11`.
Output: fresh array `arrEnv 0 = outX` with `outX[i] ∈ {0, 1}` representing a good point
`x : Fin n → Bool` with `uniformExpectation (fun y ↦ (bitPairEval cs y : ℝ)) ≤ bitPairEval cs x`. -/
def bitPairLinearProg : PRAMProg :=
  .seq (.allocFill 6 15 (.reg 1) (.add (.load 2 (.reg 15)) (.load 5 (.reg 15)))) <|
  .seq (.allocFill 7 15 (.reg 1) (.add (.load 3 (.reg 15)) (.load 4 (.reg 15)))) <|
  .seq (.call [.reg 0, .reg 1] [0, 1, 6, 7] [] [8] monomialLinearProg) <|
  bpPickBetterProg

private theorem eval_bpPickBetterProg {w n m : ℕ} {cs : List (BitPairConstraint n)}
    {x : Fin n → Bool} {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hBound : 16 * (n + m + 2) < 2 ^ w)
    (hLen : cs.length = m)
    (hWSum : ∑ e ∈ Finset.range m,
      (if h : e < m then
        let c := cs[e]'(hLen ▸ h)
        c.w00 + c.w01 + c.w10 + c.w11
      else 0) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he0 : s.env 0 = n) (he1 : s.env 1 = m)
    (hAlloc8 : AllocUnder sc baseNext (s.arrEnv 8))
    (hFresh : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 8], ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hIn : ∀ (e : ℕ) (he : e < m),
      let c := cs[e]'(hLen ▸ he)
      s.mem (s.arrEnv 0) e = c.u.1 ∧ s.mem (s.arrEnv 1) e = c.v.1 ∧
      s.mem (s.arrEnv 2) e = c.w00 ∧ s.mem (s.arrEnv 3) e = c.w01 ∧
      s.mem (s.arrEnv 4) e = c.w10 ∧ s.mem (s.arrEnv 5) e = c.w11)
    (hX : ∀ (i : ℕ) (hi : i < n), s.mem (s.arrEnv 8) i = (x ⟨i, hi⟩).toNat) :
    ∃ s' W D R T,
      Eval .crew w bpPickBetterProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr < s'.nextArr ∧
      AllocUnder sc baseNext (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ (i : ℕ) (hi : i < n),
        s'.mem (s'.arrEnv 0) i =
          ((if bitPairEval cs x < bitPairEval cs (fun j ↦ !x j)
            then (fun j ↦ !x j) else x) ⟨i, hi⟩).toNat) ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p → (∃ reg ≤ 5, p.1 = s.arrEnv reg ∧ p.2 < m) ∨
        AllocUnder sc baseNext p.1) ∧
      W ≤ 820 * (n + m + 2) ∧
      D ≤ 400 * (Nat.clog 2 m + 1) := by
  let v1Arr : ArrId := s.nextArr :: s.scope
  let v2Arr : ArrId := (s.nextArr + 1) :: s.scope
  have hA9 : AllocUnder sc baseNext v1Arr :=
    hsc ▸ AllocUnder.mono hnx (AllocUnder.self s.scope s.nextArr)
  have hA10 : AllocUnder sc baseNext v2Arr :=
    hsc ▸ AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1))
  have hNe910 : v1Arr ≠ v2Arr := by intro h; injection h with h0; omega
  have hEvalFits : ∀ (st : PRAMState) (e : ℕ), e < m →
      (∀ reg ∈ [0, 1, 2, 3, 4, 5, 8], st.arrEnv reg = s.arrEnv reg) →
      (∀ reg ∈ [0, 1, 2, 3, 4, 5, 8], ∀ j, st.mem (s.arrEnv reg) j = s.mem (s.arrEnv reg) j) →
      let env' := Function.update st.env 15 e
      bpEvalXExpr.Fits w st.mem st.arrEnv env' ∧
      bpEvalNotXExpr.Fits w st.mem st.arrEnv env' ∧
      (∀ he : e < m,
        bpEvalXExpr.eval w st.mem st.arrEnv env' = (cs[e]'(hLen ▸ he)).eval x ∧
        bpEvalNotXExpr.eval w st.mem st.arrEnv env' =
          (cs[e]'(hLen ▸ he)).eval (fun j ↦ !x j)) := by
    intro st e he hArr hMem
    dsimp only
    set env' := Function.update st.env 15 e
    set c := cs[e]'(hLen ▸ he)
    have hc := hIn e he
    have hWLe := bp_weight_at_le_sum hLen he
    have hReg15 : (WExpr.reg 15).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_reg (by simp [env']; omega)
    have hL0 : (WExpr.load 0 (.reg 15)).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hReg15 (by
        simp only [WExpr.eval_reg, env', Function.update_self, hArr 0 (by decide),
            hMem 0 (by decide), hc.1]; omega)
    have hL1 : (WExpr.load 1 (.reg 15)).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hReg15 (by
        simp only [WExpr.eval_reg, env', Function.update_self, hArr 1 (by decide),
            hMem 1 (by decide), hc.2.1]; omega)
    have hXuEv : (WExpr.load 8 (.load 0 (.reg 15))).eval w st.mem st.arrEnv env' =
        (x c.u).toNat := by
      simp only [WExpr.eval_reg, WExpr.eval_load, env', Function.update_self, hArr 0 (by decide),
          hArr 8 (by decide), hMem 0 (by decide), hMem 8 (by decide), hc.1]
      exact hX c.u.1 c.u.2
    have hXvEv : (WExpr.load 8 (.load 1 (.reg 15))).eval w st.mem st.arrEnv env' =
        (x c.v).toNat := by
      simp only [WExpr.eval_reg, WExpr.eval_load, env', Function.update_self, hArr 1 (by decide),
          hArr 8 (by decide), hMem 1 (by decide), hMem 8 (by decide), hc.2.1]
      exact hX c.v.1 c.v.2
    have hXuF : (WExpr.load 8 (.load 0 (.reg 15))).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hL0 (by
        change (WExpr.load 8 (.load 0 (.reg 15))).eval w st.mem st.arrEnv env' < 2 ^ w
        rw [hXuEv]; cases x c.u <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega)
    have hXvF : (WExpr.load 8 (.load 1 (.reg 15))).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hL1 (by
        change (WExpr.load 8 (.load 1 (.reg 15))).eval w st.mem st.arrEnv env' < 2 ^ w
        rw [hXvEv]; cases x c.v <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega)
    have hL2 : (WExpr.load 2 (.reg 15)).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hReg15 (by
        simp only [WExpr.eval_reg, env', Function.update_self, hArr 2 (by decide),
            hMem 2 (by decide), hc.2.2.1]; omega)
    have hL3 : (WExpr.load 3 (.reg 15)).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hReg15 (by
        simp only [WExpr.eval_reg, env', Function.update_self, hArr 3 (by decide),
            hMem 3 (by decide), hc.2.2.2.1]; omega)
    have hL4 : (WExpr.load 4 (.reg 15)).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hReg15 (by
        simp only [WExpr.eval_reg, env', Function.update_self, hArr 4 (by decide),
            hMem 4 (by decide), hc.2.2.2.2.1]; omega)
    have hL5 : (WExpr.load 5 (.reg 15)).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hReg15 (by
        simp only [WExpr.eval_reg, env', Function.update_self, hArr 5 (by decide),
            hMem 5 (by decide), hc.2.2.2.2.2]; omega)
    refine ⟨WExpr.fits_ite hXuF (fun _ ↦ WExpr.fits_ite hXvF (fun _ ↦ hL5) (fun _ ↦ hL4))
        (fun _ ↦ WExpr.fits_ite hXvF (fun _ ↦ hL3) (fun _ ↦ hL2)),
      WExpr.fits_ite hXuF (fun _ ↦ WExpr.fits_ite hXvF (fun _ ↦ hL2) (fun _ ↦ hL3))
        (fun _ ↦ WExpr.fits_ite hXvF (fun _ ↦ hL4) (fun _ ↦ hL5)),
      fun he' ↦ ?_⟩
    have hE2 : (WExpr.load 2 (.reg 15)).eval w st.mem st.arrEnv env' = c.w00 := by
      simp only [WExpr.eval_reg, WExpr.eval_load, env', Function.update_self, hArr 2 (by decide),
          hMem 2 (by decide)]
      exact hc.2.2.1
    have hE3 : (WExpr.load 3 (.reg 15)).eval w st.mem st.arrEnv env' = c.w01 := by
      simp only [WExpr.eval_reg, WExpr.eval_load, env', Function.update_self, hArr 3 (by decide),
          hMem 3 (by decide)]
      exact hc.2.2.2.1
    have hE4 : (WExpr.load 4 (.reg 15)).eval w st.mem st.arrEnv env' = c.w10 := by
      simp only [WExpr.eval_reg, WExpr.eval_load, env', Function.update_self, hArr 4 (by decide),
          hMem 4 (by decide)]
      exact hc.2.2.2.2.1
    have hE5 : (WExpr.load 5 (.reg 15)).eval w st.mem st.arrEnv env' = c.w11 := by
      simp only [WExpr.eval_reg, WExpr.eval_load, env', Function.update_self, hArr 5 (by decide),
          hMem 5 (by decide)]
      exact hc.2.2.2.2.2
    constructor
    · change (if (WExpr.load 8 (.load 0 (.reg 15))).eval w st.mem st.arrEnv env' ≠ 0 then
        if (WExpr.load 8 (.load 1 (.reg 15))).eval w st.mem st.arrEnv env' ≠ 0 then
          (WExpr.load 5 (.reg 15)).eval w st.mem st.arrEnv env'
        else (WExpr.load 4 (.reg 15)).eval w st.mem st.arrEnv env'
      else if (WExpr.load 8 (.load 1 (.reg 15))).eval w st.mem st.arrEnv env' ≠ 0 then
          (WExpr.load 3 (.reg 15)).eval w st.mem st.arrEnv env'
        else (WExpr.load 2 (.reg 15)).eval w st.mem st.arrEnv env') = c.eval x
      rw [hXuEv, hXvEv, hE2, hE3, hE4, hE5, BitPairConstraint.eval_cases]
      cases x c.u <;> cases x c.v <;> simp
    · change (if (WExpr.load 8 (.load 0 (.reg 15))).eval w st.mem st.arrEnv env' ≠ 0 then
        if (WExpr.load 8 (.load 1 (.reg 15))).eval w st.mem st.arrEnv env' ≠ 0 then
          (WExpr.load 2 (.reg 15)).eval w st.mem st.arrEnv env'
        else (WExpr.load 3 (.reg 15)).eval w st.mem st.arrEnv env'
      else if (WExpr.load 8 (.load 1 (.reg 15))).eval w st.mem st.arrEnv env' ≠ 0 then
          (WExpr.load 4 (.reg 15)).eval w st.mem st.arrEnv env'
        else (WExpr.load 5 (.reg 15)).eval w st.mem st.arrEnv env') = c.eval (fun j ↦ !x j)
      rw [hXuEv, hXvEv, hE2, hE3, hE4, hE5, BitPairConstraint.eval_cases]
      cases x c.u <;> cases x c.v <;> simp
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 9) (var := 15)
      (lenExpr := .reg 1) (initExpr := bpEvalXExpr) (s := s)
      (WExpr.fits_reg (by rw [he1]; omega))
      (fun e he ↦ by
        have hem : e < m := by simpa [he1] using he
        exact ⟨by omega, (hEvalFits s e hem (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)).1⟩) with
    ⟨mem1, hE1, hw1, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 9 v1Arr, nextArr := s.nextArr + 1 }
  have hs1_arr : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 8], s1.arrEnv reg = s.arrEnv reg := fun reg hreg ↦ by
    have hne : reg ≠ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    simp [s1, Function.update_of_ne hne]
  have hs1_mem : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 8], ∀ j,
      s1.mem (s.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
    fun reg hreg j ↦ ho1 _ _ (Or.inl (AllocUnder.ne_of_not (hFresh reg hreg)
      (AllocUnder.self s.scope s.nextArr)))
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 10) (var := 15)
      (lenExpr := .reg 1) (initExpr := bpEvalNotXExpr) (s := s1)
      (WExpr.fits_reg (by simp [s1, he1]; omega))
      (fun e he ↦ by
        have hem : e < m := by simpa [s1, he1] using he
        exact ⟨by omega, (hEvalFits s1 e hem hs1_arr hs1_mem).2.1⟩) with
    ⟨mem2, hE2, hw2, ho2⟩
  let s2 : PRAMState :=
    { s1 with mem := mem2, arrEnv := Function.update s1.arrEnv 10 v2Arr, nextArr := s1.nextArr + 1 }
  have hSum1 : ∑ e ∈ Finset.range m, s2.mem (s2.arrEnv 9) e = bitPairEval cs x := by
    rw [bitPairEval_eq_sum hLen]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hem := Finset.mem_range.mp he
    have ha9 : s2.arrEnv 9 = v1Arr := by simp [s2, s1]
    rw [ha9]
    change mem2 v1Arr e = _
    rw [ho2 v1Arr e (Or.inl hNe910)]
    change mem1 v1Arr e = _
    rw [hw1 e (by simpa [he1] using hem)]
    simpa [hem] using ((hEvalFits s e hem (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)).2.2 hem).1
  have hSum2 : ∑ e ∈ Finset.range m, s2.mem (s2.arrEnv 10) e = bitPairEval cs (fun j ↦ !x j) := by
    rw [bitPairEval_eq_sum hLen]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hem := Finset.mem_range.mp he
    have ha10 : s2.arrEnv 10 = v2Arr := by simp [s2]
    rw [ha10]
    change mem2 v2Arr e = _
    rw [hw2 e (by simpa [s1, he1] using hem)]
    simpa [hem] using ((hEvalFits s1 e hem hs1_arr hs1_mem).2.2 hem).2
  have hVal1Lt : bitPairEval cs x < 2 ^ w := lt_of_le_of_lt (bitPairEval_le_total hLen x) hWSum
  have hVal2Lt : bitPairEval cs (fun j ↦ !x j) < 2 ^ w :=
    lt_of_le_of_lt (bitPairEval_le_total hLen _) hWSum
  let sc3 : PRAMState :=
    { mem := s2.mem
      env := fun i ↦ ([WExpr.reg 1].map (WExpr.eval w s2.mem s2.arrEnv s2.env)).getD i 0
      arrEnv := fun i ↦ s2.arrEnv ([9].getD i 0)
      scope := s2.nextArr :: s2.scope
      nextArr := 0 }
  have hsc3_0 : sc3.env 0 = m := he1
  have hsc3_a0 : sc3.arrEnv 0 = s2.arrEnv 9 := rfl
  rcases eval_prefixSumProg (w := w) (s := sc3) hw (by rw [hsc3_0]; omega)
      (by rw [hsc3_0, hsc3_a0, hSum1]; exact hVal1Lt) with
    ⟨sb3, W3, D3, R3, T3, hEb3, _, _, _, hTb3, hRb3, hsb3_0, _, hW3, hD3⟩
  rw [hsc3_0, hsc3_a0, hSum1] at hsb3_0
  rw [hsc3_0] at hW3 hD3
  have hCall3 : Eval .crew w (.call [.reg 1] [9] [10] [] prefixSumProg) s2 _ _ _ _ _ :=
    Eval.call (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s2, s1, he1]; omega)) hEb3
  set s3 : PRAMState :=
    { s2 with
      mem := sb3.mem
      env := writeRegs s2.env [10] ((List.range 1).map sb3.env)
      arrEnv := writeRegs s2.arrEnv [] ((List.range 0).map sb3.arrEnv)
      nextArr := s2.nextArr + 1 }
  have hs3_pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hAu ↦ Eval.mem_eq_of_not_writes hEb3 fun hT ↦
      hAu (AllocUnder.of_child (hTb3 aid j hT))
  have hs3_sum2 : ∑ e ∈ Finset.range m, s3.mem (s3.arrEnv 10) e =
      bitPairEval cs (fun j ↦ !x j) := by
    rw [← hSum2]
    refine Finset.sum_congr rfl fun e _ ↦ hs3_pres2 _ _ (by
      change ¬ AllocUnder s.scope (s.nextArr + 2) v2Arr
      exact not_allocUnder_cons_of_lt (by omega))
  let sc4 : PRAMState :=
    { mem := s3.mem
      env := fun i ↦ ([WExpr.reg 1].map (WExpr.eval w s3.mem s3.arrEnv s3.env)).getD i 0
      arrEnv := fun i ↦ s3.arrEnv ([10].getD i 0)
      scope := s3.nextArr :: s3.scope
      nextArr := 0 }
  have hsc4_0 : sc4.env 0 = m := by
    change (WExpr.reg 1).eval w s3.mem s3.arrEnv s3.env = m
    simp [s3, s2, s1, he1]
  have hsc4_a0 : sc4.arrEnv 0 = s3.arrEnv 10 := rfl
  rcases eval_prefixSumProg (w := w) (s := sc4) hw (by rw [hsc4_0]; omega)
      (by rw [hsc4_0, hsc4_a0, hs3_sum2]; exact hVal2Lt) with
    ⟨sb4, W4, D4, R4, T4, hEb4, _, _, _, hTb4, hRb4, hsb4_0, _, hW4, hD4⟩
  rw [hsc4_0, hsc4_a0, hs3_sum2] at hsb4_0
  rw [hsc4_0] at hW4 hD4
  have hCall4 : Eval .crew w (.call [.reg 1] [10] [11] [] prefixSumProg) s3 _ _ _ _ _ :=
    Eval.call (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s3, s2, s1, he1]; omega)) hEb4
  set s4 : PRAMState :=
    { s3 with
      mem := sb4.mem
      env := writeRegs s3.env [11] ((List.range 1).map sb4.env)
      arrEnv := writeRegs s3.arrEnv [] ((List.range 0).map sb4.arrEnv)
      nextArr := s3.nextArr + 1 }
  have hs2Nx : s2.nextArr = s.nextArr + 2 := rfl
  have hs3Nx : s3.nextArr = s.nextArr + 3 := rfl
  have hs4Nx : s4.nextArr = s.nextArr + 4 := rfl
  have hs4_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hAu ↦ by
      have h4 := Eval.mem_eq_of_not_writes hEb4 fun hT ↦
        hAu (AllocUnder.mono (by omega) (AllocUnder.of_child (hTb4 aid j hT)))
      have h3 := hs3_pres2 aid j fun hA ↦ hAu (AllocUnder.mono (by omega) hA)
      have h2 := ho2 aid j (Or.inl (AllocUnder.ne_of_not hAu
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)))))
      have h1 := ho1 aid j (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.self s.scope s.nextArr)))
      exact h4.trans (h3.trans (h2.trans h1))
  have hs4_e0 : s4.env 0 = n := by simp [s4, s3, s2, s1, he0]
  have hs4_e10 : s4.env 10 = bitPairEval cs x := by simp [s4, s3, hsb3_0]
  have hs4_e11 : s4.env 11 = bitPairEval cs (fun j ↦ !x j) := by simp [s4, hsb4_0]
  have hs4_a8 : s4.arrEnv 8 = s.arrEnv 8 := by simp [s4, s3, s2, s1]
  have hs4_x : ∀ (i : ℕ) (hi : i < n), s4.mem (s4.arrEnv 8) i = (x ⟨i, hi⟩).toNat := fun i hi ↦ by
    rw [hs4_a8, hs4_pres _ _ (hFresh 8 (by decide))]; exact hX i hi
  let outArr : ArrId := s4.nextArr :: s4.scope
  have hOutAlloc : AllocUnder sc baseNext outArr :=
    hsc ▸ AllocUnder.mono (by omega) (AllocUnder.self s.scope s4.nextArr)
  let pickE : WExpr :=
    .ite (.lt (.reg 10) (.reg 11)) (.sub (.const 1) (.load 8 (.reg 15))) (.load 8 (.reg 15))
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 0) (var := 15)
      (lenExpr := .reg 0) (initExpr := pickE) (s := s4)
      (WExpr.fits_reg (by rw [hs4_e0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [hs4_e0] using hi
        have hLtF : (WExpr.lt (.reg 10) (.reg 11)).Fits w s4.mem s4.arrEnv
            (Function.update s4.env 15 i) :=
          WExpr.fits_lt (by omega) (WExpr.fits_reg (by simp [hs4_e10, hVal1Lt]))
            (WExpr.fits_reg (by simp [hs4_e11, hVal2Lt]))
        have hL8 : (WExpr.load 8 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega)) (by
            simp only [WExpr.eval_reg, Function.update_self, hs4_x i hin]
            cases x ⟨i, hin⟩ <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega)
        exact ⟨by omega, WExpr.fits_ite hLtF
          (fun _ ↦ WExpr.fits_sub (WExpr.fits_const (by omega)) hL8)
          (fun _ ↦ hL8)⟩) with ⟨mem5, hE5, hw5, ho5⟩
  let s5 : PRAMState :=
    { s4 with mem := mem5, arrEnv := Function.update s4.arrEnv 0 outArr, nextArr := s4.nextArr + 1 }
  have hReadsBp : ∀ (st : PRAMState) (e : ℕ) (p : ArrId × ℕ), e < m →
      (∀ reg ∈ [0, 1, 2, 3, 4, 5, 8], st.arrEnv reg = s.arrEnv reg) →
      (bpEvalXExpr.Reads w st.mem st.arrEnv (Function.update st.env 15 e) p ∨
       bpEvalNotXExpr.Reads w st.mem st.arrEnv (Function.update st.env 15 e) p) →
      (∃ reg ≤ 5, p.1 = s.arrEnv reg ∧ p.2 < m) ∨ AllocUnder sc baseNext p.1 := by
    intro st e p hem hArr hr
    have hL : ∀ reg, reg ≤ 5 →
        (WExpr.load reg (.reg 15)).Reads w st.mem st.arrEnv (Function.update st.env 15 e) p →
        ∃ r ≤ 5, p.1 = s.arrEnv r ∧ p.2 < m := fun reg hreg hp ↦ by
      simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.eval_reg, Function.update_self,
          false_or] at hp
      have hArrReg : st.arrEnv reg = s.arrEnv reg := hArr reg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      rw [hp, hArrReg]; exact ⟨reg, hreg, rfl, hem⟩
    have hXRead : ∀ r0, r0 ≤ 1 →
        (WExpr.load 8 (.load r0 (.reg 15))).Reads w st.mem st.arrEnv
          (Function.update st.env 15 e) p →
        (∃ reg ≤ 5, p.1 = s.arrEnv reg ∧ p.2 < m) ∨ AllocUnder sc baseNext p.1 := fun r0 hr0 hp ↦ by
      simp only [WExpr.reads_reg, WExpr.reads_load] at hp
      rcases hp with h | h
      · exact Or.inl (hL r0 (by omega) h)
      · right; rw [h, hArr 8 (by decide)]; exact hAlloc8
    rcases hr with h | h
    · rcases h with h1 | h2
      · exact hXRead 0 (by omega) h1
      · split_ifs at h2
        · rcases h2 with h3 | h4
          · exact hXRead 1 (by omega) h3
          · split_ifs at h4
            · exact Or.inl (hL 5 (by omega) h4)
            · exact Or.inl (hL 4 (by omega) h4)
        · rcases h2 with h3 | h4
          · exact hXRead 1 (by omega) h3
          · split_ifs at h4
            · exact Or.inl (hL 3 (by omega) h4)
            · exact Or.inl (hL 2 (by omega) h4)
    · rcases h with h1 | h2
      · exact hXRead 0 (by omega) h1
      · split_ifs at h2
        · rcases h2 with h3 | h4
          · exact hXRead 1 (by omega) h3
          · split_ifs at h4
            · exact Or.inl (hL 2 (by omega) h4)
            · exact Or.inl (hL 3 (by omega) h4)
        · rcases h2 with h3 | h4
          · exact hXRead 1 (by omega) h3
          · split_ifs at h4
            · exact Or.inl (hL 4 (by omega) h4)
            · exact Or.inl (hL 5 (by omega) h4)
  have hC1 : bpEvalXExpr.cost = 20 := by decide
  have hC2 : bpEvalNotXExpr.cost = 20 := by decide
  have hC5 : pickE.cost = 10 := by decide
  have hL1 : (WExpr.reg 1).eval w s.mem s.arrEnv s.env = m := he1
  have hL2 : (WExpr.reg 1).eval w s1.mem s1.arrEnv s1.env = m := he1
  have hL5 : (WExpr.reg 0).eval w s4.mem s4.arrEnv s4.env = n := hs4_e0
  refine ⟨s5, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hCall3 (Eval.seq hCall4 hE5))),
    hsc, by change s.nextArr < s.nextArr + 5; omega, by simpa [s5] using hOutAlloc,
    fun aid j hAu ↦
      (ho5 aid j (Or.inl (AllocUnder.ne_of_not hAu
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope s4.nextArr))))).trans
        (hs4_pres aid j hAu),
    fun i hi ↦ by
      have hw := hw5 i (by simpa [hs4_e0] using hi)
      change mem5 outArr i = _
      rw [hw]
      simp only [pickE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WExpr.eval_ite, WordBinOp.eval_lt, WordBinOp.eval_sub, Function.update_self,
          Function.update_of_ne (by decide : (10 : ℕ) ≠ 15),
          Function.update_of_ne (by decide : (11 : ℕ) ≠ 15), hs4_e10, hs4_e11, hs4_x i hi]
      by_cases hlt : bitPairEval cs x < bitPairEval cs (fun j ↦ !x j)
      · simp only [hlt, ite_true, ne_eq, one_ne_zero, not_false_eq_true]
        cases x ⟨i, hi⟩ <;> simp
      · simp only [hlt, ite_false, ne_eq, not_true_eq_false],
    fun p hp ↦ by
      rcases hp with h | h | h | h | h
      · rw [h.1]; exact hA9
      · rw [h.1]; exact hA10
      · exact hsc ▸ AllocUnder.mono (by omega) (AllocUnder.of_child (hTb3 p.1 p.2 h))
      · exact hsc ▸ AllocUnder.mono (by omega) (AllocUnder.of_child (hTb4 p.1 p.2 h))
      · rw [h.1]; exact hOutAlloc,
    fun p hp ↦ by
      rcases hp with h | h | h | h | h
      · rcases h with hr | ⟨e, he, hri⟩
        · exact False.elim hr
        · exact hReadsBp s e p (by simpa [he1] using he) (fun _ _ ↦ rfl) (Or.inl hri)
      · rcases h with hr | ⟨e, he, hri⟩
        · exact False.elim hr
        · exact hReadsBp s1 e p (by simpa [s1, he1] using he) hs1_arr (Or.inr hri)
      · rcases h with ⟨e, he, hr'⟩ | hrc
        · simp only [List.mem_singleton] at he; subst he; exact False.elim hr'
        · rcases hRb3 p.1 p.2 hrc with ⟨ha, _⟩ | hAu
          · right; rw [ha, hsc3_a0]; simpa [s2, s1] using hA9
          · right; exact hsc ▸ AllocUnder.mono (by omega) (AllocUnder.of_child hAu)
      · rcases h with ⟨e, he, hr'⟩ | hrc
        · simp only [List.mem_singleton] at he; subst he; exact False.elim hr'
        · rcases hRb4 p.1 p.2 hrc with ⟨ha, _⟩ | hAu
          · right; rw [ha, hsc4_a0]; simpa [s3, s2] using hA10
          · right; exact hsc ▸ AllocUnder.mono (by omega) (AllocUnder.of_child hAu)
      · rcases h with hr | ⟨i, _, hri⟩
        · exact False.elim hr
        · simp only [pickE, WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
            WExpr.reads_ite, false_or, or_false] at hri
          split_ifs at hri
          · right; rw [congrArg Prod.fst hri, hs4_a8]; exact hAlloc8
          · right; rw [congrArg Prod.fst hri, hs4_a8]; exact hAlloc8,
    by
      rw [hL1, hL2, hL5, hC1, hC2, hC5]
      simp; omega,
    by
      rw [hC1, hC2, hC5]
      simp; omega⟩

/-- Full operational specification of `bitPairLinearProg` on a CREW PRAM. -/
theorem eval_bitPairLinearProg {w n m : ℕ} {cs : List (BitPairConstraint n)} {s : PRAMState}
    (hw : 4 ≤ w) (hBound : 16 * (n + m + 2) < 2 ^ w)
    (hLen : cs.length = m)
    (hWSum : ∑ e ∈ Finset.range m,
      (if h : e < m then
        let c := cs[e]'(hLen ▸ h)
        c.w00 + c.w01 + c.w10 + c.w11
      else 0) < 2 ^ w)
    (he0 : s.env 0 = n) (he1 : s.env 1 = m)
    (hFresh : ∀ reg ≤ 5, ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hIn : ∀ (e : ℕ) (he : e < m),
      let c := cs[e]'(hLen ▸ he)
      s.mem (s.arrEnv 0) e = c.u.1 ∧ s.mem (s.arrEnv 1) e = c.v.1 ∧
      s.mem (s.arrEnv 2) e = c.w00 ∧ s.mem (s.arrEnv 3) e = c.w01 ∧
      s.mem (s.arrEnv 4) e = c.w10 ∧ s.mem (s.arrEnv 5) e = c.w11) :
    ∃ s' W D R T,
      Eval .crew w bitPairLinearProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ i < n, s'.mem (s'.arrEnv 0) i ≤ 1) ∧
      IsGoodPoint (fun y ↦ (bitPairEval cs y : ℝ))
        (fun i ↦ decide (s'.mem (s'.arrEnv 0) i.1 = 1)) ∧
      (∀ p, T p → AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, R p → (∃ reg ≤ 5, p.1 = s.arrEnv reg ∧ p.2 < m) ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      W ≤ 2700 * (n + m + 2) ∧
      D ≤ 2200 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 m + 1) := by
  let wEqArr : ArrId := s.nextArr :: s.scope
  let wNeArr : ArrId := (s.nextArr + 1) :: s.scope
  have hA6 : AllocUnder s.scope s.nextArr wEqArr := AllocUnder.self s.scope s.nextArr
  have hA7 : AllocUnder s.scope s.nextArr wNeArr :=
    AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1))
  have hNe67 : wEqArr ≠ wNeArr := by intro h; injection h with h0; omega
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 6) (var := 15)
      (lenExpr := .reg 1) (initExpr := .add (.load 2 (.reg 15)) (.load 5 (.reg 15))) (s := s)
      (WExpr.fits_reg (by rw [he1]; omega))
      (fun e he ↦ by
        have hem : e < m := by simpa [he1] using he
        have hc := hIn e hem
        have hWLe := bp_weight_at_le_sum hLen hem
        refine ⟨by omega, WExpr.fits_add
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [hc.2.2.1]; omega))
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [hc.2.2.2.2.2]; omega))
          (by simp [hc.2.2.1, hc.2.2.2.2.2]; omega)⟩) with ⟨mem1, hE1, hw1, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 6 wEqArr, nextArr := s.nextArr + 1 }
  have hs1_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hAu ↦ ho1 aid j (Or.inl (AllocUnder.ne_of_not hAu hA6))
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 7) (var := 15)
      (lenExpr := .reg 1) (initExpr := .add (.load 3 (.reg 15)) (.load 4 (.reg 15))) (s := s1)
      (WExpr.fits_reg (by simp [s1, he1]; omega))
      (fun e he ↦ by
        have hem : e < m := by simpa [s1, he1] using he
        have hc := hIn e hem
        have hWLe := bp_weight_at_le_sum hLen hem
        have ha3 : s1.arrEnv 3 = s.arrEnv 3 := by simp [s1]
        have ha4 : s1.arrEnv 4 = s.arrEnv 4 := by simp [s1]
        refine ⟨by omega, WExpr.fits_add
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [ha3, hs1_pres _ _ (hFresh 3 (by omega)), hc.2.2.2.1]; omega))
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [ha4, hs1_pres _ _ (hFresh 4 (by omega)), hc.2.2.2.2.1]; omega))
          (by
            simp [ha3, ha4, hs1_pres _ _ (hFresh 3 (by omega)), hs1_pres _ _ (hFresh 4 (by omega)),
                hc.2.2.2.1, hc.2.2.2.2.1]; omega)⟩) with
    ⟨mem2, hE2, hw2, ho2⟩
  let s2 : PRAMState :=
    { s1 with mem := mem2, arrEnv := Function.update s1.arrEnv 7 wNeArr, nextArr := s1.nextArr + 1 }
  have hs2_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hAu ↦
      (ho2 aid j (Or.inl (AllocUnder.ne_of_not hAu hA7))).trans (hs1_pres aid j hAu)
  let xcs : List (XorConstraint n) := cs.map BitPairConstraint.toXor
  have hxLen : xcs.length = m := by simp [xcs, hLen]
  have hxWSum : ∑ e ∈ Finset.range m,
      (if h : e < m then (xcs[e]'(hxLen ▸ h)).wEq + (xcs[e]'(hxLen ▸ h)).wNe else 0) < 2 ^ w := by
    have hEq : ∀ e ∈ Finset.range m,
        (if h : e < m then (xcs[e]'(hxLen ▸ h)).wEq + (xcs[e]'(hxLen ▸ h)).wNe else 0) =
        (if h : e < m then
          let c := cs[e]'(hLen ▸ h)
          c.w00 + c.w01 + c.w10 + c.w11
        else 0) := fun e _ ↦ by
      split_ifs with he
      · simp only [xcs, List.getElem_map, BitPairConstraint.toXor_wEq,
          BitPairConstraint.toXor_wNe]; omega
      · rfl
    rw [Finset.sum_congr rfl hEq]; exact hWSum
  let sc3 : PRAMState :=
    { mem := s2.mem
      env := fun i ↦
        ([WExpr.reg 0, WExpr.reg 1].map (WExpr.eval w s2.mem s2.arrEnv s2.env)).getD i 0
      arrEnv := fun i ↦ s2.arrEnv ([0, 1, 6, 7].getD i 0)
      scope := s2.nextArr :: s2.scope
      nextArr := 0 }
  have hsc3_0 : sc3.env 0 = n := he0
  have hsc3_1 : sc3.env 1 = m := he1
  have hsc3_a : sc3.arrEnv 0 = s.arrEnv 0 ∧ sc3.arrEnv 1 = s.arrEnv 1 ∧
      sc3.arrEnv 2 = wEqArr ∧ sc3.arrEnv 3 = wNeArr := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sc3, s2, s1]
  rcases eval_monomialLinearProg (w := w) (n := n) (m := m) (cs := xcs) (s := sc3)
      hw hBound hxLen hxWSum hsc3_0 hsc3_1
      (fun reg hreg hA ↦ by
        have hAu := AllocUnder.of_child hA
        have hSc : s2.scope = s.scope := rfl
        have hNx : s2.nextArr = s.nextArr + 2 := rfl
        rw [hSc, hNx] at hAu
        interval_cases reg
        · rw [hsc3_a.1] at hAu; exact hFresh 0 (by omega) (AllocUnder.mono (by omega) hAu)
        · rw [hsc3_a.2.1] at hAu; exact hFresh 1 (by omega) (AllocUnder.mono (by omega) hAu)
        · rw [hsc3_a.2.2.1] at hAu; exact not_allocUnder_cons_of_lt (by omega) hAu
        · rw [hsc3_a.2.2.2] at hAu; exact not_allocUnder_cons_of_lt (by omega) hAu)
      (fun e he ↦ by
        have hc := hIn e he
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hsc3_a.1]
          exact (hs2_pres _ _ (hFresh 0 (by omega))).trans
            (by simp only [xcs, List.getElem_map, BitPairConstraint.toXor_u]; exact hc.1)
        · rw [hsc3_a.2.1]
          exact (hs2_pres _ _ (hFresh 1 (by omega))).trans
            (by simp only [xcs, List.getElem_map, BitPairConstraint.toXor_v]; exact hc.2.1)
        · rw [hsc3_a.2.2.1]
          change mem2 wEqArr e = _
          rw [ho2 wEqArr e (Or.inl hNe67)]
          change mem1 wEqArr e = _
          rw [hw1 e (by simpa [he1] using he)]
          simp [xcs, List.getElem_map, BitPairConstraint.toXor_wEq, hc.2.2.1, hc.2.2.2.2.2]
        · rw [hsc3_a.2.2.2]
          change mem2 wNeArr e = _
          rw [hw2 e (by simpa [s1, he1] using he)]
          have ha3 : s1.arrEnv 3 = s.arrEnv 3 := by simp [s1]
          have ha4 : s1.arrEnv 4 = s.arrEnv 4 := by simp [s1]
          simp [xcs, List.getElem_map, BitPairConstraint.toXor_wNe, ha3, ha4,
              hs1_pres _ _ (hFresh 3 (by omega)), hs1_pres _ _ (hFresh 4 (by omega)), hc.2.2.2.1,
              hc.2.2.2.2.1]) with
    ⟨sb3, W3, D3, R3, T3, hEb3, _, _, hsb3A0, hsb3Pres, hsb301, ⟨_, hxGood⟩,
      hTb3, hRb3, hW3, hD3⟩
  have hCall3 : Eval .crew w (.call [.reg 0, .reg 1] [0, 1, 6, 7] [] [8] monomialLinearProg)
      s2 _ _ _ _ _ :=
    Eval.call (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by simp [s2, s1, he0]; omega)
      · exact WExpr.fits_reg (by simp [s2, s1, he1]; omega)) hEb3
  set s3 : PRAMState :=
    { s2 with
      mem := sb3.mem
      env := writeRegs s2.env [] ((List.range 0).map sb3.env)
      arrEnv := writeRegs s2.arrEnv [8] ((List.range 1).map sb3.arrEnv)
      nextArr := s2.nextArr + 1 }
  have hs2Nx : s2.nextArr = s.nextArr + 2 := rfl
  have hs3Nx : s3.nextArr = s.nextArr + 3 := rfl
  have hs3_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hAu ↦
      (Eval.mem_eq_of_not_writes hEb3 fun hT ↦
        hAu (AllocUnder.mono (by omega) (AllocUnder.of_child (hTb3 (aid, j) hT)))).trans
        (hs2_pres aid j hAu)
  let x0 : Fin n → Bool := fun i ↦ decide (sb3.mem (sb3.arrEnv 0) i.1 = 1)
  have hs3_a8 : s3.arrEnv 8 = sb3.arrEnv 0 := by simp [s3]
  have hs3_A8 : AllocUnder s.scope s.nextArr (s3.arrEnv 8) := by
    rw [hs3_a8]; exact AllocUnder.mono (by omega) (AllocUnder.of_child hsb3A0)
  have hs3_F8 : ¬ AllocUnder s3.scope s3.nextArr (s3.arrEnv 8) := by
    rw [hs3_a8]
    exact not_allocUnder_succ_of_child hsb3A0
  rcases eval_bpPickBetterProg (w := w) (n := n) (m := m) (cs := cs) (x := x0) (s := s3)
      (sc := s.scope) (baseNext := s.nextArr) hw hBound hLen hWSum rfl (by omega)
      (by simp [s3, s2, s1, he0]) (by simp [s3, s2, s1, he1])
      hs3_A8
      (fun reg hreg ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun hA ↦ hFresh 0 (by omega) (AllocUnder.mono (by omega) hA)
        · exact fun hA ↦ hFresh 1 (by omega) (AllocUnder.mono (by omega) hA)
        · exact fun hA ↦ hFresh 2 (by omega) (AllocUnder.mono (by omega) hA)
        · exact fun hA ↦ hFresh 3 (by omega) (AllocUnder.mono (by omega) hA)
        · exact fun hA ↦ hFresh 4 (by omega) (AllocUnder.mono (by omega) hA)
        · exact fun hA ↦ hFresh 5 (by omega) (AllocUnder.mono (by omega) hA)
        · exact hs3_F8)
      (fun e he ↦ by
        have hc := hIn e he
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (hs3_pres _ _ (hFresh 0 (by omega))).trans hc.1
        · exact (hs3_pres _ _ (hFresh 1 (by omega))).trans hc.2.1
        · exact (hs3_pres _ _ (hFresh 2 (by omega))).trans hc.2.2.1
        · exact (hs3_pres _ _ (hFresh 3 (by omega))).trans hc.2.2.2.1
        · exact (hs3_pres _ _ (hFresh 4 (by omega))).trans hc.2.2.2.2.1
        · exact (hs3_pres _ _ (hFresh 5 (by omega))).trans hc.2.2.2.2.2)
      (fun i hi ↦ by
        rw [hs3_a8]
        have hle := hsb301 i hi
        change sb3.mem (sb3.arrEnv 0) i = (decide (sb3.mem (sb3.arrEnv 0) i = 1)).toNat
        interval_cases (sb3.mem (sb3.arrEnv 0) i) <;> rfl) with
    ⟨s4, W4, D4, R4, T4, hE4, hs4Sc, hs4Nx, hs4A0, hs4Pres, hs4Out, hT4, hR4, hW4, hD4⟩
  let xFinal : Fin n → Bool :=
    if bitPairEval cs x0 < bitPairEval cs (fun j ↦ !x0 j) then (fun j ↦ !x0 j) else x0
  have hXFinalEq : (fun i : Fin n ↦ decide (s4.mem (s4.arrEnv 0) i.1 = 1)) = xFinal := by
    funext i
    rw [hs4Out i.1 i.2]
    change decide ((xFinal i).toNat = 1) = xFinal i
    cases xFinal i <;> decide
  have hGoodFinal : IsGoodPoint (fun y ↦ (bitPairEval cs y : ℝ)) xFinal :=
    isGoodPoint_bitPairEval_of_xor cs x0 hxGood
  have hL1 : (WExpr.reg 1).eval w s.mem s.arrEnv s.env = m := he1
  have hL2 : (WExpr.reg 1).eval w s1.mem s1.arrEnv s1.env = m := he1
  have hDTotal : 7 + (7 + (2 + D3 + D4)) ≤
      2200 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 m + 1) := by
    set d := Nat.clog 2 (n + 1)
    set lm := Nat.clog 2 m
    have hRhs : 2200 * (d + 1) * (lm + 1) =
        2200 * (d * lm) + 2200 * d + 2200 * lm + 2200 := by ring
    have h3 : 1700 * (d + 1) * (lm + 1) =
        1700 * (d * lm) + 1700 * d + 1700 * lm + 1700 := by ring
    omega
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hCall3 hE4)),
    hs4Sc, by change s.nextArr + 3 < s4.nextArr at hs4Nx; omega,
    hs4A0,
    fun aid j hAu ↦
      (hs4Pres aid j fun hA ↦ hAu (AllocUnder.mono (by omega) hA)).trans (hs3_pres aid j hAu),
    fun i hi ↦ by
      rw [hs4Out i hi]; change (xFinal ⟨i, hi⟩).toNat ≤ 1; cases xFinal ⟨i, hi⟩ <;> decide,
    by rw [hXFinalEq]; exact hGoodFinal,
    fun p hp ↦ by
      rcases hp with h | h | h | h
      · rw [h.1]; exact hA6
      · rw [h.1]; exact hA7
      · exact AllocUnder.mono (by omega) (AllocUnder.of_child (hTb3 p h))
      · exact hT4 p h,
    fun p hp ↦ by
      rcases hp with h | h | h | h
      · rcases h with hr | ⟨e, he, hri⟩
        · exact False.elim hr
        · have hem : e < m := by simpa [he1] using he
          simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
              Function.update_self, false_or] at hri
          rcases hri with h2 | h5
          · exact Or.inl ⟨2, by omega, h2 ▸ ⟨rfl, hem⟩⟩
          · exact Or.inl ⟨5, by omega, h5 ▸ ⟨rfl, hem⟩⟩
      · rcases h with hr | ⟨e, he, hri⟩
        · exact False.elim hr
        · have hem : e < m := by simpa [s1, he1] using he
          simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
              Function.update_self, false_or] at hri
          rcases hri with h3 | h4
          · left; rw [h3]; exact ⟨3, by omega, by simp [s1], hem⟩
          · left; rw [h4]; exact ⟨4, by omega, by simp [s1], hem⟩
      · rcases h with ⟨e, he, hr'⟩ | hrc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> exact False.elim hr'
        · rcases hRb3 p hrc with ⟨reg, hreg, hEq, hlt⟩ | hAu
          · interval_cases reg
            · rw [hsc3_a.1] at hEq; exact Or.inl ⟨0, by omega, hEq, hlt⟩
            · rw [hsc3_a.2.1] at hEq; exact Or.inl ⟨1, by omega, hEq, hlt⟩
            · rw [hsc3_a.2.2.1] at hEq; exact Or.inr (hEq ▸ hA6)
            · rw [hsc3_a.2.2.2] at hEq; exact Or.inr (hEq ▸ hA7)
          · exact Or.inr (AllocUnder.mono (by omega) (AllocUnder.of_child hAu))
      · rcases hR4 p h with ⟨reg, hreg, hEq, hlt⟩ | hAu
        · left
          have hArrEq : s3.arrEnv reg = s.arrEnv reg := by
            interval_cases reg <;> simp [s3, s2, s1]
          exact ⟨reg, hreg, hEq.trans hArrEq, hlt⟩
        · exact Or.inr hAu,
    by
      rw [hL1, hL2]
      simp; omega,
    by
      simp only [WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons, List.map_nil,
          List.foldr_cons, List.foldr_nil]
      exact hDTotal⟩

/-- **General Bit-Pair Benefit Theorem (`main.tex` L247–255)**:
Given a general bit-pair benefit function on `n` boolean variables with `m` constraints,
`bitPairLinearProg` deterministically computes a good point `x : Fin n → Bool` in `O(n + m)`
work and `O(log (n + 2) * log (m + 2))` depth on a CREW PRAM. -/
theorem bitPair_linear {w n m : ℕ} {cs : List (BitPairConstraint n)} {s : PRAMState}
    (hw : 4 ≤ w) (hBound : 16 * (n + m + 2) < 2 ^ w)
    (hLen : cs.length = m)
    (hWSum : ∑ e ∈ Finset.range m,
      (if h : e < m then
        let c := cs[e]'(hLen ▸ h)
        c.w00 + c.w01 + c.w10 + c.w11
      else 0) < 2 ^ w)
    (he0 : s.env 0 = n) (he1 : s.env 1 = m)
    (hFresh : ∀ reg ≤ 5, ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hIn : ∀ (e : ℕ) (he : e < m),
      let c := cs[e]'(hLen ▸ he)
      s.mem (s.arrEnv 0) e = c.u.1 ∧ s.mem (s.arrEnv 1) e = c.v.1 ∧
      s.mem (s.arrEnv 2) e = c.w00 ∧ s.mem (s.arrEnv 3) e = c.w01 ∧
      s.mem (s.arrEnv 4) e = c.w10 ∧ s.mem (s.arrEnv 5) e = c.w11) :
    ∃ s' W D R T,
      Eval .crew w bitPairLinearProg s s' W D R T ∧
      (∀ i < n, s'.mem (s'.arrEnv 0) i ≤ 1) ∧
      IsGoodPoint (fun y ↦ (bitPairEval cs y : ℝ))
        (fun i ↦ decide (s'.mem (s'.arrEnv 0) i.1 = 1)) ∧
      W ≤ 2700 * (n + m + 2) ∧
      D ≤ 2200 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 m + 1) := by
  rcases eval_bitPairLinearProg hw hBound hLen hWSum he0 he1 hFresh hIn with
    ⟨s', W, D, R, T, hE, _, _, _, _, h01, hGood, _, _, hW, hD⟩
  exact ⟨s', W, D, R, T, hE, h01, hGood, hW, hD⟩

end Papers.arxiv_2608_08296
