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

public import Papers.arxiv_2608_08296.ColeStage
import Mathlib.Tactic.Ring

/-!
# Cole's (1988) Deterministic `O(k log k)`-Work, `O(log k)`-Depth CREW Merge Sort

This module assembles the complete top-level CREW PRAM merge sort `coleMergeSortProg` by running
`3 * Nat.clog 2 k` stages of `coleStageProg` and extracting the sorted permutation, items, and
keys from the completed root node.

## Main definitions

- `coleMergeSortProg`: deterministic stable CREW PRAM merge sort in `O((k + 1) log (k + 2))` work
  and `O(log (k + 2))` depth.

## Main results

- `eval_coleMergeSortProg`: full CREW PRAM specification producing `IsStableSortPerm`, matching
  the calling convention of `smallRangeSortProg`.
-/

public section

namespace Papers.arxiv_2608_08296

/-- Initialization phase of Cole's merge sort: computes `(h, P) = (⌈log₂ k⌉, 2^h)`, allocates
initial stage buffers `(L_0, rA_0, rSup_0)` of length `4 * P`, and writes leaf indices `0..P-1`. -/
private def coleMergeSortInitProg : PRAMProg :=
  .seq (.call [.reg 0] [] [1, 2] [] ceilLog2Prog) <|
  .seq (.allocFill 2 10 (.mul (.const 4) (.reg 2)) (.const 0)) <|
  .seq (.allocFill 3 10 (.mul (.const 4) (.reg 2)) (.const 0)) <|
  .seq (.allocFill 4 10 (.mul (.const 4) (.reg 2)) (.const 0)) <|
  .parWrite 10 (.reg 2) (.const 1) 2 (.add (.mul (.const 2) (.reg 2)) (.reg 10)) (.reg 10)

/-- Extraction phase of Cole's merge sort: reads the sorted root permutation `outPerm`, permutes
`items` and `keys` into fresh output arrays, and moves them into `arr 0, 1, 2`. -/
private def coleMergeSortExtractProg : PRAMProg :=
  .seq (.allocFill 5 10 (.reg 0) (.load 2 (.add (.mul (.const 2) (.reg 2)) (.reg 10)))) <|
  .seq (.allocFill 6 10 (.reg 0) (.load 0 (.load 5 (.reg 10)))) <|
  .seq (.allocFill 7 10 (.reg 0) (.load 1 (.load 5 (.reg 10)))) <|
  .seq (.copyArrReg 0 6) <|
  .seq (.copyArrReg 1 7) <|
  .copyArrReg 2 5

/-- Cole's (1988) deterministic stable CREW PRAM merge sort.
Inputs: `reg 0 = k`, `arr 0 = items`, `arr 1 = keys`.
Outputs (freshly allocated): `arr 0 = outItems`, `arr 1 = outKeys`, `arr 2 = outPerm`. -/
def coleMergeSortProg : PRAMProg :=
  .seq coleMergeSortInitProg <|
  .seq (.forLoop 5 (.mul (.const 3) (.reg 1))
    (.call [.reg 0, .reg 1, .reg 2, .add (.reg 5) (.const 1)]
      [1, 2, 3, 4] [] [8, 2, 3, 4] coleStageProg)) <|
  coleMergeSortExtractProg

private theorem coleSort_work_arith {k h P Wi Wf We : ℕ}
    (hP : P ≤ 2 * k + 1)
    (hWi : Wi ≤ 60 * P + 12 * h + 40)
    (hWf : Wf ≤ 4 + 3 * h * (25020 * P))
    (hWe : We ≤ 20 * k + 30) :
    Wi + (Wf + We) ≤ 180000 * (k + 1) * (h + 1) := by
  have h1 : 3 * h * (25020 * P) ≤ 3 * h * (25020 * (2 * k + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP)
  have h2 : 3 * h * (25020 * (2 * k + 1)) ≤ 150120 * ((k + 1) * (h + 1)) := by
    have heq : 3 * h * (25020 * (2 * k + 1)) = 75060 * (2 * k + 1) * h := by ring
    have h3 : 75060 * (2 * k + 1) * h ≤ 150120 * (k + 1) * (h + 1) := by
      have ha : 75060 * (2 * k + 1) ≤ 150120 * (k + 1) := by omega
      exact Nat.mul_le_mul ha (by omega)
    rw [heq]
    calc 75060 * (2 * k + 1) * h ≤ 150120 * (k + 1) * (h + 1) := h3
      _ = 150120 * ((k + 1) * (h + 1)) := by ring
  have h4 : k + 1 ≤ (k + 1) * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h5 : h + 1 ≤ (k + 1) * (h + 1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [mul_assoc]
  omega

private theorem eval_coleMergeSortInitProg {w : ℕ} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 8 * (s.env 0 + 2) < 2 ^ w)
    (hkeysFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1)) :
    ∃ s5 Wi Di Ri Ti,
      Eval .crew w coleMergeSortInitProg s s5 Wi Di Ri Ti ∧
      s5.scope = s.scope ∧ s5.nextArr = s.nextArr + 4 ∧
      s5.env 0 = s.env 0 ∧ s5.env 1 = Nat.clog 2 (s.env 0) ∧
      s5.env 2 = 2 ^ Nat.clog 2 (s.env 0) ∧
      s5.arrEnv 0 = s.arrEnv 0 ∧ s5.arrEnv 1 = s.arrEnv 1 ∧
      AllocUnder s.scope s.nextArr (s5.arrEnv 2) ∧
      AllocUnder s.scope s.nextArr (s5.arrEnv 3) ∧
      AllocUnder s.scope s.nextArr (s5.arrEnv 4) ∧
      (∀ r ∈ [1, 2, 3, 4], ¬ AllocUnder s5.scope s5.nextArr (s5.arrEnv r)) ∧
      (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s5.mem aid idx = s.mem aid idx) ∧
      ColeStageInv (s.env 0) (s.mem (s.arrEnv 1)) (Nat.clog 2 (s.env 0)) 0
        s5.mem (s5.arrEnv 2) (s5.arrEnv 3) (s5.arrEnv 4) ∧
      (∀ p, Ti p → AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, ¬ Ri p) ∧
      Wi ≤ 60 * 2 ^ Nat.clog 2 (s.env 0) + 12 * Nat.clog 2 (s.env 0) + 40 ∧
      Di ≤ 12 * Nat.clog 2 (s.env 0) + 60 := by
  set k := s.env 0
  set h := Nat.clog 2 k
  set P := 2 ^ h
  set items := s.arrEnv 0
  set keys := s.arrEnv 1
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hPbound : P ≤ 2 * k + 1 := pow_clog_le_two_mul_add_one k
  have hPpos : 1 ≤ P := Nat.one_le_two_pow
  have h4P : 4 * P < 2 ^ w := by omega
  have hAllocD : ∀ d : ℕ, AllocUnder s.scope s.nextArr ((s.nextArr + d) :: s.scope) := fun d ↦
    AllocUnder.mono (Nat.le_add_right s.nextArr d) (AllocUnder.self s.scope _)
  let c0 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv (([] : List ℕ).getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hc0_e0 : c0.env 0 = k := by simp [c0, k]
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := c0) (by omega)
      (by rw [hc0_e0]; omega) with
    ⟨c1, Wc, Dc, Rc, Tc, hEc, hc1_mem, _, _, _, hc1_e0, hc1_e1, hWc, hDc, hRc, hTc⟩
  rw [hc0_e0] at hc1_e0 hc1_e1 hWc hDc
  let s1 : PRAMState :=
    { s with
      mem := c1.mem
      env := writeRegs s.env [1, 2] [c1.env 0, c1.env 1]
      nextArr := s.nextArr + 1 }
  have hCall1 : Eval .crew w (.call [.reg 0] [] [1, 2] [] ceilLog2Prog)
      s s1 (1 + 1 + Wc) (1 + 1 + Dc)
      (fun p ↦ (∃ e ∈ [WExpr.reg 0], e.Reads w s.mem s.arrEnv s.env p) ∨ Rc p) Tc := by
    have hcall := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [])
      (retRegs := [1, 2]) (retArrs := []) (body := ceilLog2Prog)
      (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        exact WExpr.fits_reg (by omega))
      hEc
    simpa [s1, List.range_succ] using hcall
  have hs1_mem : s1.mem = s.mem := hc1_mem
  have hs1_e : s1.env 0 = k ∧ s1.env 1 = h ∧ s1.env 2 = P := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [s1, hc1_e0, hc1_e1, k, h, P]
  let L0 : ArrId := (s.nextArr + 1) :: s.scope
  let rA0 : ArrId := (s.nextArr + 2) :: s.scope
  let rS0 : ArrId := (s.nextArr + 3) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 2) (var := 10)
      (lenExpr := .mul (.const 4) (.reg 2)) (initExpr := .const 0) (s := s1)
      (WExpr.fits_mul (WExpr.fits_const (by omega)) (WExpr.fits_reg (by rw [hs1_e.2.2]; omega))
        (by simp [hs1_e.2.2]; omega))
      (fun j hj ↦ by
        have : j < 4 * P := by simpa [hs1_e.2.2] using hj
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem2, hE2, _, ho2⟩
  let s2 : PRAMState :=
    { s1 with mem := mem2, arrEnv := Function.update s1.arrEnv 2 L0, nextArr := s1.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 3) (var := 10)
      (lenExpr := .mul (.const 4) (.reg 2)) (initExpr := .const 0) (s := s2)
      (WExpr.fits_mul (WExpr.fits_const (by omega))
        (WExpr.fits_reg (by simp [s2, hs1_e.2.2]; omega))
        (by simp [s2, hs1_e.2.2]; omega))
      (fun j hj ↦ by
        have : j < 4 * P := by simpa [s2, hs1_e.2.2] using hj
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem3, hE3, _, ho3⟩
  let s3 : PRAMState :=
    { s2 with mem := mem3, arrEnv := Function.update s2.arrEnv 3 rA0, nextArr := s2.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 4) (var := 10)
      (lenExpr := .mul (.const 4) (.reg 2)) (initExpr := .const 0) (s := s3)
      (WExpr.fits_mul (WExpr.fits_const (by omega))
        (WExpr.fits_reg (by simp [s3, s2, hs1_e.2.2]; omega))
        (by simp [s3, s2, hs1_e.2.2]; omega))
      (fun j hj ↦ by
        have : j < 4 * P := by
          simpa [s3, s2, hs1_e.2.2] using hj
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem4, hE4, _, ho4⟩
  let s4 : PRAMState :=
    { s3 with mem := mem4, arrEnv := Function.update s3.arrEnv 4 rS0, nextArr := s3.nextArr + 1 }
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 10) (arrReg := 2)
      (countExpr := .reg 2) (condExpr := .const 1)
      (idxExpr := .add (.mul (.const 2) (.reg 2)) (.reg 10)) (valExpr := .reg 10)
      (s := s4) (WExpr.fits_reg (by simp [s4, s3, s2, hs1_e.2.2]; omega))
      (fun u hu ↦ by
        have hu' : u < P := by simpa [s4, s3, s2, hs1_e.2.2] using hu
        refine ⟨by omega, WExpr.fits_const (by omega), fun _ ↦ ⟨WExpr.fits_add
          (WExpr.fits_mul (WExpr.fits_const (by omega))
            (WExpr.fits_reg (by simp [s4, s3, s2, hs1_e.2.2]; omega))
            (by simp [s4, s3, s2, hs1_e.2.2]; omega))
          (WExpr.fits_reg (by simp; omega))
          (by simp [s4, s3, s2, hs1_e.2.2]; omega),
          WExpr.fits_reg (by simp; omega)⟩⟩)
      (fun u₁ _ u₂ _ _ _ hEq ↦ by
        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
            WordBinOp.eval_mul, s4, s3, s2, Function.update_self,
            Function.update_of_ne (by decide : (2 : ℕ) ≠ 10), hs1_e.2.2] at hEq
        omega) with
    ⟨mem5, hE5, hw5, ho5⟩
  let s5 : PRAMState := { s4 with mem := mem5 }
  have hs5_pres : ∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s5.mem aid idx = s.mem aid idx :=
    fun aid idx hAu ↦ by
      have ha2 : s4.arrEnv 2 = L0 := by simp [s4, s3, s2]
      change mem5 aid idx = _
      rw [ho5 _ _ (Or.inl (ha2.symm ▸ AllocUnder.ne_of_not hAu (hAllocD 1)))]
      change mem4 aid idx = _
      rw [ho4 _ _ (Or.inl (AllocUnder.ne_of_not hAu (hAllocD 3)))]
      change mem3 aid idx = _
      rw [ho3 _ _ (Or.inl (AllocUnder.ne_of_not hAu (hAllocD 2)))]
      change mem2 aid idx = _
      rw [ho2 _ _ (Or.inl (AllocUnder.ne_of_not hAu (hAllocD 1)))]
      exact congrFun (congrFun hs1_mem aid) idx
  have hs5_a : s5.arrEnv 0 = items ∧ s5.arrEnv 1 = keys ∧ s5.arrEnv 2 = L0 ∧
      s5.arrEnv 3 = rA0 ∧ s5.arrEnv 4 = rS0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [s5, s4, s3, s2, s1, items, keys]
  have hs5_nx : s5.nextArr = s.nextArr + 4 := by simp [s5, s4, s3, s2, s1]
  have hFull := Eval.seq hCall1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 hE5)))
  refine ⟨s5, _, _, _, _, hFull, rfl, hs5_nx, hs1_e.1, hs1_e.2.1, hs1_e.2.2,
    hs5_a.1, hs5_a.2.1, hs5_a.2.2.1 ▸ hAllocD 1, hs5_a.2.2.2.1 ▸ hAllocD 2,
    hs5_a.2.2.2.2 ▸ hAllocD 3, ?_, hs5_pres, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hs5_a.2.1, hs5_nx]; exact fun hA ↦ hkeysFresh (AllocUnder.mono (by omega) hA)
    · rw [hs5_a.2.2.1, hs5_nx]; exact not_allocUnder_cons_of_lt (by omega)
    · rw [hs5_a.2.2.2.1, hs5_nx]; exact not_allocUnder_cons_of_lt (by omega)
    · rw [hs5_a.2.2.2.2, hs5_nx]; exact not_allocUnder_cons_of_lt (by omega)
  · refine ⟨fun i _ _ u hu p hp ↦ ?_, fun _ _ _ h2 ↦ by omega,
      fun _ _ _ _ _ p hp ↦ by rw [coleSupSize_eq_if] at hp; simp at hp⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hp0 : p = 0 := by rw [coleListSize_eq_if] at hp; simp at hp; omega
      subst hp0
      have hw := hw5 u (by simpa [s4, s3, s2, hs1_e.2.2] using hu)
        (by simp)
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
          WordBinOp.eval_mul, s4, s3, s2, Function.update_self,
          Function.update_of_ne (by decide : (2 : ℕ) ≠ 10), hs1_e.2.2] at hw
      have hAddr : coleStageOff h 0 0 + u * coleListSize 0 0 + 0 = 2 * P + u := by
        rw [coleStageOff_zero, coleListSize_eq_if]; simp [P]
      change mem5 (s4.arrEnv 2) _ = _
      rw [hAddr, hw]; simp [coleList_zero]
    · rw [coleListSize_eq_if] at hp; simp [hi0] at hp
  · intro p hp
    rcases hp with h1 | h2 | h3 | h4 | h5
    · exact False.elim (hTc p h1)
    · rw [h2.1]; exact hAllocD 1
    · rw [h3.1]; exact hAllocD 2
    · rw [h4.1]; exact hAllocD 3
    · rw [h5.1]; simpa [s4, s3, s2] using hAllocD 1
  · intro p hp
    rcases hp with h1 | h2 | h3 | h4 | h5
    · rcases h1 with ⟨e, he, hr⟩ | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hr
      · exact hRc p hr
    · rcases h2 with hr | ⟨_, _, hr⟩ <;> exact WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr
    · rcases h3 with hr | ⟨_, _, hr⟩ <;> exact WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr
    · rcases h4 with hr | ⟨_, _, hr⟩ <;> exact WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr
    · rcases h5 with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩ <;>
        exact WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p ‹_›
  · have hL2 : (WExpr.mul (.const 4) (.reg 2)).eval w s1.mem s1.arrEnv s1.env = 4 * P := by
      simp [hs1_e.2.2]
    have hL3 : (WExpr.mul (.const 4) (.reg 2)).eval w s2.mem s2.arrEnv s2.env = 4 * P := by
      simp [s2, hs1_e.2.2]
    have hL4 : (WExpr.mul (.const 4) (.reg 2)).eval w s3.mem s3.arrEnv s3.env = 4 * P := by
      simp [s3, s2, hs1_e.2.2]
    have hL5 : (WExpr.reg 2).eval w s4.mem s4.arrEnv s4.env = P := hs1_e.2.2
    rw [hL2, hL3, hL4, hL5]
    simp; omega
  · simp; omega

private theorem eval_coleMergeSortExtractProg {w : ℕ} {s6 : PRAMState}
    {k P : ℕ} {items keys : ArrId} {sc : List ℕ} {baseNext : ℕ} {rootL : List ℕ}
    (hw : 4 ≤ w) (hkP : k ≤ P) (h4P : 4 * P < 2 ^ w)
    (hsc : s6.scope = sc) (hnx : baseNext ≤ s6.nextArr)
    (he0 : s6.env 0 = k) (he2 : s6.env 2 = P)
    (ha0 : s6.arrEnv 0 = items) (ha1 : s6.arrEnv 1 = keys)
    (hA2 : AllocUnder sc baseNext (s6.arrEnv 2))
    (hitemsFresh : ¬ AllocUnder sc baseNext items)
    (hkeysFresh : ¬ AllocUnder sc baseNext keys)
    (hitemsFit : ∀ i < k, s6.mem items i < 2 ^ w)
    (hkeysFit : ∀ i < k, s6.mem keys i < 2 ^ w)
    (hRootGet : ∀ p < k, s6.mem (s6.arrEnv 2) (2 * P + p) = rootL.getD p 0)
    (hRootPerm : IsStableSortPerm k (s6.mem keys) (fun p ↦ rootL.getD p 0)) :
    ∃ s' We De Re Te,
      Eval .crew w coleMergeSortExtractProg s6 s' We De Re Te ∧
      s'.scope = sc ∧ s6.nextArr < s'.nextArr ∧
      AllocUnder sc baseNext (s'.arrEnv 0) ∧
      AllocUnder sc baseNext (s'.arrEnv 1) ∧
      AllocUnder sc baseNext (s'.arrEnv 2) ∧
      (∀ p, Te p → AllocUnder sc baseNext p.1) ∧
      (∀ p, Re p →
        (p.1 = items ∧ p.2 < k) ∨ (p.1 = keys ∧ p.2 < k) ∨ AllocUnder sc baseNext p.1) ∧
      IsStableSortPerm k (s6.mem keys) (fun p ↦ s'.mem (s'.arrEnv 2) p) ∧
      (∀ p < k, s'.mem (s'.arrEnv 0) p = s6.mem items (s'.mem (s'.arrEnv 2) p)) ∧
      (∀ p < k, s'.mem (s'.arrEnv 1) p = s6.mem keys (s'.mem (s'.arrEnv 2) p)) ∧
      We ≤ 20 * k + 30 ∧ De ≤ 30 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  let outPerm : ArrId := s6.nextArr :: s6.scope
  let outItems : ArrId := (s6.nextArr + 1) :: s6.scope
  let outKeys : ArrId := (s6.nextArr + 2) :: s6.scope
  have hAllocOut : ∀ d, AllocUnder sc baseNext ((s6.nextArr + d) :: s6.scope) := fun d ↦ by
    rw [hsc]; exact AllocUnder.mono (by omega) (AllocUnder.self sc _)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 5) (var := 10)
      (lenExpr := .reg 0) (initExpr := .load 2 (.add (.mul (.const 2) (.reg 2)) (.reg 10)))
      (s := s6) (WExpr.fits_reg (by rw [he0]; omega))
      (fun p hp ↦ by
        have hpk : p < k := by simpa [he0] using hp
        have hlt : rootL.getD p 0 < k := hRootPerm.1 p hpk
        refine ⟨by omega, WExpr.fits_load (WExpr.fits_add
          (WExpr.fits_mul (WExpr.fits_const (by omega))
            (WExpr.fits_reg (by simp [he2]; omega)) (by simp [he2]; omega))
          (WExpr.fits_reg (by simp; omega))
          (by simp [he2]; omega))
          (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                WordBinOp.eval_mul, Function.update_self,
                Function.update_of_ne (by decide : (2 : ℕ) ≠ 10), he2]
            rw [hRootGet p hpk]; omega)⟩) with
    ⟨mem7, hE7, hw7, ho7⟩
  let s7 : PRAMState :=
    { s6 with
      mem := mem7, arrEnv := Function.update s6.arrEnv 5 outPerm, nextArr := s6.nextArr + 1 }
  have hs7_perm : ∀ p < k, s7.mem outPerm p = rootL.getD p 0 := fun p hp ↦ by
    have hw := hw7 p (by simpa [he0] using hp)
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self,
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 10), he2] at hw
    change mem7 outPerm p = _
    exact hw.trans (hRootGet p hp)
  have hs7_items : ∀ j, s7.mem items j = s6.mem items j := fun j ↦
    ho7 _ _ (Or.inl (AllocUnder.ne_of_not hitemsFresh (hAllocOut 0)))
  have hs7_keys : ∀ j, s7.mem keys j = s6.mem keys j := fun j ↦
    ho7 _ _ (Or.inl (AllocUnder.ne_of_not hkeysFresh (hAllocOut 0)))
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 6) (var := 10)
      (lenExpr := .reg 0) (initExpr := .load 0 (.load 5 (.reg 10))) (s := s7)
      (WExpr.fits_reg (by simp [s7, he0]; omega))
      (fun p hp ↦ by
        have hpk : p < k := by simpa [s7, he0] using hp
        have hlt : rootL.getD p 0 < k := hRootPerm.1 p hpk
        refine ⟨by omega, WExpr.fits_load
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by
              simp only [WExpr.eval_reg, s7, Function.update_self]
              change s7.mem outPerm p < 2 ^ w; rw [hs7_perm p hpk]; omega))
          (by
            simp only [WExpr.eval_reg, WExpr.eval_load, s7, Function.update_self,
                Function.update_of_ne (by decide : (0 : ℕ) ≠ 5), ha0]
            change s7.mem items (s7.mem outPerm p) < 2 ^ w
            rw [hs7_items, hs7_perm p hpk]; exact hitemsFit _ hlt)⟩) with
    ⟨mem8, hE8, hw8, ho8⟩
  let s8 : PRAMState :=
    { s7 with mem := mem8, arrEnv := Function.update s7.arrEnv 6 outItems,
              nextArr := s7.nextArr + 1 }
  have hNe01 : outPerm ≠ outItems := fun hEq ↦ by
    have := congrArg List.head? hEq; simp [outPerm, outItems] at this
  have hNe02 : outPerm ≠ outKeys := fun hEq ↦ by
    have := congrArg List.head? hEq; simp [outPerm, outKeys] at this
  have hNe12 : outItems ≠ outKeys := fun hEq ↦ by
    have := congrArg List.head? hEq; simp [outItems, outKeys] at this
  have hs8_perm : ∀ p < k, s8.mem outPerm p = rootL.getD p 0 := fun p hp ↦ by
    change mem8 outPerm p = _
    rw [ho8 _ _ (Or.inl hNe01)]
    exact hs7_perm p hp
  have hs8_keys : ∀ j, s8.mem keys j = s6.mem keys j := fun j ↦ by
    change mem8 keys j = _
    rw [ho8 _ _ (Or.inl (AllocUnder.ne_of_not hkeysFresh (hAllocOut 1)))]
    exact hs7_keys j
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 7) (var := 10)
      (lenExpr := .reg 0) (initExpr := .load 1 (.load 5 (.reg 10))) (s := s8)
      (WExpr.fits_reg (by simp [s8, s7, he0]; omega))
      (fun p hp ↦ by
        have hpk : p < k := by simpa [s8, s7, he0] using hp
        have hlt : rootL.getD p 0 < k := hRootPerm.1 p hpk
        refine ⟨by omega, WExpr.fits_load
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by
              simp only [WExpr.eval_reg, s8, s7, Function.update_self,
                  Function.update_of_ne (by decide : (5 : ℕ) ≠ 6)]
              change s8.mem outPerm p < 2 ^ w; rw [hs8_perm p hpk]; omega))
          (by
            simp only [WExpr.eval_reg, WExpr.eval_load, s8, s7, Function.update_self,
                Function.update_of_ne (by decide : (1 : ℕ) ≠ 6),
                Function.update_of_ne (by decide : (1 : ℕ) ≠ 5),
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 6), ha1]
            change s8.mem keys (s8.mem outPerm p) < 2 ^ w
            rw [hs8_keys, hs8_perm p hpk]; exact hkeysFit _ hlt)⟩) with
    ⟨mem9, hE9, hw9, ho9⟩
  let s9 : PRAMState :=
    { s8 with
      mem := mem9, arrEnv := Function.update s8.arrEnv 7 outKeys, nextArr := s8.nextArr + 1 }
  let s10 := s9.setArr 0 (s9.arrEnv 6)
  let s11 := s10.setArr 1 (s10.arrEnv 7)
  let s12 := s11.setArr 2 (s11.arrEnv 5)
  have hE10 : Eval .crew w (.copyArrReg 0 6) s9 s10 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    .copyArrReg 0 6 s9
  have hE11 : Eval .crew w (.copyArrReg 1 7) s10 s11 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    .copyArrReg 1 7 s10
  have hE12 : Eval .crew w (.copyArrReg 2 5) s11 s12 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    .copyArrReg 2 5 s11
  have hFull := Eval.seq hE7 (Eval.seq hE8 (Eval.seq hE9 (Eval.seq hE10 (Eval.seq hE11 hE12))))
  have hs12_a : s12.arrEnv 0 = outItems ∧ s12.arrEnv 1 = outKeys ∧ s12.arrEnv 2 = outPerm := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [s12, s11, s10, s9, s8, s7]
  have hs12_perm : ∀ p < k, s12.mem outPerm p = rootL.getD p 0 := fun p hp ↦ by
    change mem9 outPerm p = _
    rw [ho9 _ _ (Or.inl hNe02)]
    exact hs8_perm p hp
  refine ⟨s12, _, _, _, _, hFull, hsc,
    by simp [s12, s11, s10, s9, s8, s7]; omega,
    hs12_a.1 ▸ hAllocOut 1, hs12_a.2.1 ▸ hAllocOut 2, hs12_a.2.2 ▸ hAllocOut 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hp with h7 | h8 | h9 | h10 | h11 | h12
    · rw [h7.1]; exact hAllocOut 0
    · rw [h8.1]; exact hAllocOut 1
    · rw [h9.1]; exact hAllocOut 2
    · exact False.elim h10
    · exact False.elim h11
    · exact False.elim h12
  · intro p hp
    rcases hp with h7 | h8 | h9 | h10 | h11 | h12
    · rcases h7 with hr | ⟨_, _, hr⟩
      · exact False.elim hr
      · simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
            false_or, or_false] at hr
        right; right; rw [congrArg Prod.fst hr]; exact hA2
    · rcases h8 with hr | ⟨q, hq, hr⟩
      · exact False.elim hr
      · have hqk : q < k := by simpa [s7, he0] using hq
        simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at hr
        rcases hr with hr | hr
        · right; right; rw [congrArg Prod.fst hr]; simpa [s7] using hAllocOut 0
        · left
          have h1 := congrArg Prod.fst hr
          have h2 := congrArg Prod.snd hr
          simp only [WExpr.eval_reg, WExpr.eval_load, s7, Function.update_self,
              Function.update_of_ne (by decide : (0 : ℕ) ≠ 5), ha0] at h1 h2
          refine ⟨h1, ?_⟩
          rw [h2]; change s7.mem outPerm q < k; rw [hs7_perm q hqk]; exact hRootPerm.1 q hqk
    · rcases h9 with hr | ⟨q, hq, hr⟩
      · exact False.elim hr
      · have hqk : q < k := by simpa [s8, s7, he0] using hq
        simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at hr
        rcases hr with hr | hr
        · right; right; rw [congrArg Prod.fst hr]; simpa [s8, s7] using hAllocOut 0
        · right; left
          have h1 := congrArg Prod.fst hr
          have h2 := congrArg Prod.snd hr
          simp only [WExpr.eval_reg, WExpr.eval_load, s8, s7, Function.update_self,
              Function.update_of_ne (by decide : (1 : ℕ) ≠ 6),
              Function.update_of_ne (by decide : (1 : ℕ) ≠ 5),
              Function.update_of_ne (by decide : (5 : ℕ) ≠ 6), ha1] at h1 h2
          refine ⟨h1, ?_⟩
          rw [h2]; change s8.mem outPerm q < k; rw [hs8_perm q hqk]; exact hRootPerm.1 q hqk
    · exact False.elim h10
    · exact False.elim h11
    · exact False.elim h12
  · rw [hs12_a.2.2]
    refine ⟨fun p hp ↦ by dsimp only; rw [hs12_perm p hp]; exact hRootPerm.1 p hp,
      fun i hi ↦ by
        rcases hRootPerm.2.1 i hi with ⟨p, hpk, hpEq⟩
        exact ⟨p, hpk, (hs12_perm p hpk).trans hpEq⟩,
      fun p₁ p₂ hlt hp₂ ↦ by
        dsimp only; rw [hs12_perm p₁ (lt_trans hlt hp₂), hs12_perm p₂ hp₂]
        exact hRootPerm.2.2.1 p₁ p₂ hlt hp₂,
      fun p₁ p₂ hlt hp₂ hkeq ↦ by
        dsimp only at hkeq ⊢
        rw [hs12_perm p₁ (lt_trans hlt hp₂), hs12_perm p₂ hp₂] at hkeq ⊢
        exact hRootPerm.2.2.2 p₁ p₂ hlt hp₂ hkeq⟩
  · intro p hp
    rw [hs12_a.1, hs12_a.2.2, hs12_perm p hp]
    change mem9 outItems p = _
    rw [ho9 _ _ (Or.inl hNe12)]
    have hw := hw8 p (by simpa [s7, he0] using hp)
    simp only [WExpr.eval_reg, WExpr.eval_load, s7, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 5), ha0] at hw
    change mem8 outItems p = _
    rw [hw]
    exact (hs7_items _).trans (congrArg (s6.mem items) (hs7_perm p hp))
  · intro p hp
    rw [hs12_a.2.1, hs12_a.2.2, hs12_perm p hp]
    have hw := hw9 p (by simpa [s8, s7, he0] using hp)
    simp only [WExpr.eval_reg, WExpr.eval_load, s8, s7, Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 6),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 5),
        Function.update_of_ne (by decide : (5 : ℕ) ≠ 6), ha1] at hw
    change mem9 outKeys p = _
    rw [hw]
    exact (hs8_keys _).trans (congrArg (s6.mem keys) (hs8_perm p hp))
  · have hL7 : (WExpr.reg 0).eval w s6.mem s6.arrEnv s6.env = k := he0
    have hL8 : (WExpr.reg 0).eval w s7.mem s7.arrEnv s7.env = k := he0
    have hL9 : (WExpr.reg 0).eval w s8.mem s8.arrEnv s8.env = k := he0
    rw [hL7, hL8, hL9]
    have hCr : (WExpr.reg 0).cost = 1 := rfl
    have hC7 : (WExpr.load 2 (.add (.mul (.const 2) (.reg 2)) (.reg 10))).cost = 6 := rfl
    have hC8 : (WExpr.load 0 (.load 5 (.reg 10))).cost = 3 := rfl
    have hC9 : (WExpr.load 1 (.load 5 (.reg 10))).cost = 3 := rfl
    rw [hCr, hC7, hC8, hC9]; omega
  · have hCr : (WExpr.reg 0).cost = 1 := rfl
    have hC7 : (WExpr.load 2 (.add (.mul (.const 2) (.reg 2)) (.reg 10))).cost = 6 := rfl
    have hC8 : (WExpr.load 0 (.load 5 (.reg 10))).cost = 3 := rfl
    have hC9 : (WExpr.load 1 (.load 5 (.reg 10))).cost = 3 := rfl
    rw [hCr, hC7, hC8, hC9]; omega

/-- Exact CREW PRAM specification of `coleMergeSortProg`: stably sorts `k` items with arbitrary
word keys in `≤ 180000 * (k + 1) * (Nat.clog 2 k + 1)` work and `≤ 9000 * (Nat.clog 2 k + 1)`
depth, writing ONLY freshly allocated arrays and reading ONLY `items[0..k)`, `keys[0..k)`, and
fresh arrays. -/
theorem eval_coleMergeSortProg {w : ℕ} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 8 * (s.env 0 + 2) < 2 ^ w)
    (hitemsFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hkeysFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hitemsFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w)
    (hkeysFit : ∀ i < s.env 0, s.mem (s.arrEnv 1) i < 2 ^ w) :
    ∃ s' W D R_set T_set,
      Eval .crew w coleMergeSortProg s s' W D R_set T_set ∧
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
      W ≤ 180000 * (s.env 0 + 1) * (Nat.clog 2 (s.env 0) + 1) ∧
      D ≤ 9000 * (Nat.clog 2 (s.env 0) + 1) := by
  set k := s.env 0
  set h := Nat.clog 2 k
  set P := 2 ^ h
  set items := s.arrEnv 0
  set keys := s.arrEnv 1
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hkP : k ≤ P := Nat.le_pow_clog (by omega : 1 < 2) k
  have hPbound : P ≤ 2 * k + 1 := pow_clog_le_two_mul_add_one k
  have h4P : 4 * P < 2 ^ w := by omega
  have hP2 : P + 2 < 2 ^ w := by omega
  have hhLtP : h < P := Nat.lt_pow_self (by omega : 1 < 2)
  have h3h : 3 * h + 3 < 2 ^ w := by omega
  -- Phase 1: Init
  rcases eval_coleMergeSortInitProg hw hBound hkeysFresh with
    ⟨s5, Wi, Di, Ri, Ti, hInit, hs5_sc, hs5_nx, hs5_e0, hs5_e1, hs5_e2,
      hs5_a0, hs5_a1, hs5_A2, hs5_A3, hs5_A4, hs5_notA, hs5_pres, hs5_Inv,
      hTi, hRi, hWi, hDi⟩
  -- Phase 2: 3 * h stages of coleStageProg
  let LoopInv (j : ℕ) (st : PRAMState) : Prop :=
    j ≤ 3 * h ∧ st.scope = s.scope ∧ s.nextArr + 4 ≤ st.nextArr ∧
    st.env 0 = k ∧ st.env 1 = h ∧ st.env 2 = P ∧
    st.arrEnv 0 = items ∧ st.arrEnv 1 = keys ∧
    AllocUnder s.scope s.nextArr (st.arrEnv 2) ∧
    AllocUnder s.scope s.nextArr (st.arrEnv 3) ∧
    AllocUnder s.scope s.nextArr (st.arrEnv 4) ∧
    (∀ r ∈ [1, 2, 3, 4], ¬ AllocUnder st.scope st.nextArr (st.arrEnv r)) ∧
    (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid idx = s.mem aid idx) ∧
    ColeStageInv k (s.mem keys) h j st.mem (st.arrEnv 2) (st.arrEnv 3) (st.arrEnv 4)
  have hInv0 : LoopInv 0 s5 :=
    ⟨Nat.zero_le _, hs5_sc, by omega, hs5_e0, hs5_e1, hs5_e2, hs5_a0, hs5_a1,
      hs5_A2, hs5_A3, hs5_A4, hs5_notA, hs5_pres, hs5_Inv⟩
  let argsSt : List WExpr := [.reg 0, .reg 1, .reg 2, .add (.reg 5) (.const 1)]
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 5)
      (countExpr := .mul (.const 3) (.reg 1))
      (body := .call argsSt [1, 2, 3, 4] [] [8, 2, 3, 4] coleStageProg)
      (s := s5)
      (WExpr.fits_mul (WExpr.fits_const (by omega))
        (WExpr.fits_reg (by rw [hs5_e1]; omega))
        (by simp [hs5_e1]; omega))
      LoopInv (fun _ ↦ 25020 * P) (fun _ ↦ 2610)
      (fun _ p ↦ (p.1 = keys ∧ p.2 < k) ∨ AllocUnder s.scope s.nextArr p.1)
      (fun _ p ↦ AllocUnder s.scope s.nextArr p.1)
      hInv0
      (fun j hj st hInvJ ↦ by
        have hjLt : j < 3 * h := by
          simpa [hs5_e1] using hj
        rcases hInvJ with ⟨_, hsc, hnx, he0, he1, he2, ha0, ha1, hA2, hA3, hA4, hNotA, hPres, hSt⟩
        let stJ := st.setReg 5 j
        let cJ : PRAMState :=
          { mem := stJ.mem
            env := fun r ↦ (argsSt.map (WExpr.eval w stJ.mem stJ.arrEnv stJ.env)).getD r 0
            arrEnv := fun r ↦ stJ.arrEnv ([1, 2, 3, 4].getD r 0)
            scope := stJ.nextArr :: stJ.scope
            nextArr := 0 }
        have hcJ_e : cJ.env 0 = k ∧ cJ.env 1 = h ∧ cJ.env 2 = P ∧ cJ.env 3 = j + 1 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            simp [cJ, argsSt, stJ, he0, he1, he2]
        have hcJ_a : cJ.arrEnv 0 = keys ∧ cJ.arrEnv 1 = st.arrEnv 2 ∧
            cJ.arrEnv 2 = st.arrEnv 3 ∧ cJ.arrEnv 3 = st.arrEnv 4 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cJ, stJ, ha1]
        have hcJ_keys : cJ.mem keys = s.mem keys := funext fun idx ↦ hPres keys idx hkeysFresh
        rcases eval_coleStageProg (w := w) (s := cJ) (k := k) (h := h) (t := j + 1)
            hw hkP h4P hP2 (by omega) h3h hcJ_e.1 hcJ_e.2.1 hcJ_e.2.2.1 hcJ_e.2.2.2
            (fun r hr hAu ↦ by
              have hAu' : AllocUnder st.scope st.nextArr (cJ.arrEnv r) := AllocUnder.of_child hAu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              · exact hNotA 1 (by decide) (ha1.symm ▸ hcJ_a.1 ▸ hAu')
              · exact hNotA 2 (by decide) (hcJ_a.2.1 ▸ hAu')
              · exact hNotA 3 (by decide) (hcJ_a.2.2.1 ▸ hAu')
              · exact hNotA 4 (by decide) (hcJ_a.2.2.2 ▸ hAu'))
            (by simpa [hcJ_a.1, hcJ_keys] using hkeysFit)
            (by
              rw [hcJ_a.1, hcJ_a.2.1, hcJ_a.2.2.1, hcJ_a.2.2.2, hcJ_keys]
              simpa [cJ, stJ] using hSt) with
          ⟨cOut, Wb, Db, Rb, Tb, hEb, _, _, _, _, hOut1, hOut2, hOut3, _, hPresB, hStB,
            hTb, hRb, hWb, hDb⟩
        let stNext : PRAMState :=
          { mem := cOut.mem
            env := writeRegs stJ.env [] ((List.range 0).map cOut.env)
            arrEnv := writeRegs stJ.arrEnv [8, 2, 3, 4] ((List.range 4).map cOut.arrEnv)
            scope := stJ.scope
            nextArr := stJ.nextArr + 1 }
        have hCallB : Eval .crew w (.call argsSt [1, 2, 3, 4] [] [8, 2, 3, 4] coleStageProg)
            stJ stNext (1 + (argsSt.map WExpr.cost).sum + Wb)
            (1 + (argsSt.map WExpr.cost).foldr max 0 + Db)
            (fun p ↦ (∃ e ∈ argsSt, e.Reads w stJ.mem stJ.arrEnv stJ.env p) ∨ Rb p) Tb :=
          Eval.call
            (fun e he ↦ by
              simp only [argsSt, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl
              · exact WExpr.fits_reg (by simp [stJ, he0]; omega)
              · exact WExpr.fits_reg (by simp [stJ, he1]; omega)
              · exact WExpr.fits_reg (by simp [stJ, he2]; omega)
              · exact WExpr.fits_add (WExpr.fits_reg (by simp [stJ]; omega))
                  (WExpr.fits_const (by omega))
                  (by simp [stJ]; omega))
            hEb
        have hLift : ∀ aid, AllocUnder cJ.scope cJ.nextArr aid →
            AllocUnder s.scope s.nextArr aid := fun aid hA ↦
          AllocUnder.mono (by change s.nextArr ≤ st.nextArr; omega)
            (hsc ▸ AllocUnder.of_child hA)
        have hLiftNot : ∀ aid, AllocUnder cJ.scope cJ.nextArr aid →
            ¬ AllocUnder stNext.scope stNext.nextArr aid := fun aid hA ↦
          not_allocUnder_succ_of_child hA
        have hstN_a : stNext.arrEnv 0 = items ∧ stNext.arrEnv 1 = keys ∧
            stNext.arrEnv 2 = cOut.arrEnv 1 ∧ stNext.arrEnv 3 = cOut.arrEnv 2 ∧
            stNext.arrEnv 4 = cOut.arrEnv 3 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [stNext, stJ, List.range_succ, ha0, ha1]
        refine ⟨by omega, stNext, _, _, _, _, hCallB, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨by omega, hsc, by simp [stNext, stJ]; omega,
            by simp [stNext, stJ, he0],
            by simp [stNext, stJ, he1],
            by simp [stNext, stJ, he2],
            hstN_a.1, hstN_a.2.1,
            hstN_a.2.2.1 ▸ hLift _ hOut1, hstN_a.2.2.2.1 ▸ hLift _ hOut2,
            hstN_a.2.2.2.2 ▸ hLift _ hOut3, ?_, ?_, ?_⟩
          · intro r hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · rw [hstN_a.2.1]
              exact fun hA ↦ hkeysFresh
                (AllocUnder.mono (by change s.nextArr ≤ st.nextArr + 1; omega) (hsc ▸ hA))
            · rw [hstN_a.2.2.1]; exact hLiftNot _ hOut1
            · rw [hstN_a.2.2.2.1]; exact hLiftNot _ hOut2
            · rw [hstN_a.2.2.2.2]; exact hLiftNot _ hOut3
          · intro aid idx hAu
            have hNotC : ¬ AllocUnder cJ.scope cJ.nextArr aid := fun hA ↦ hAu (hLift aid hA)
            exact (hPresB aid idx hNotC).trans (hPres aid idx hAu)
          · rw [hstN_a.2.2.1, hstN_a.2.2.2.1, hstN_a.2.2.2.2]
            simpa [hcJ_a.1, hcJ_keys] using hStB
        · have hC : (argsSt.map WExpr.cost).sum ≤ 10 := by decide
          omega
        · have hD : (argsSt.map WExpr.cost).foldr max 0 ≤ 5 := by decide
          omega
        · intro p hp
          rcases hp with ⟨e, he, hr⟩ | hrb
          · simp only [argsSt, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl <;>
              exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
          · rcases hRb p hrb with ⟨h0, hk0⟩ | h1 | h2 | h3 | hAu
            · left; exact ⟨h0.trans hcJ_a.1, hk0⟩
            · right; rw [h1, hcJ_a.2.1]; exact hA2
            · right; rw [h2, hcJ_a.2.2.1]; exact hA3
            · right; rw [h3, hcJ_a.2.2.2]; exact hA4
            · right; exact hLift p.1 hAu
        · intro p hp; exact hLift p.1 (hTb p hp)) with
    ⟨s6, Wf, Df, Rf, Tf, hLoop, ⟨_, hs6_sc, hs6_nx, hs6_e0, _, hs6_e2, hs6_a0, hs6_a1,
      hs6_A2, _, _, _, hs6_pres, hs6_Inv⟩, hWf, hDf, hRf, hTf⟩
  have hs6_cnt : (WExpr.mul (.const 3) (.reg 1)).eval w s5.mem s5.arrEnv s5.env = 3 * h := by
    simp [hs5_e1, h, k]
  rw [hs6_cnt] at hs6_Inv hWf hDf
  -- Phase 3: Root extraction
  have hRootSpec := coleList_root_isStableSortPerm hkP (s.mem keys)
  set rootL := coleList (coleLt k (s.mem keys)) h 0 (3 * h)
  have hs6_items_eq : ∀ i, s6.mem items i = s.mem items i := fun i ↦ hs6_pres items i hitemsFresh
  have hs6_keys_eq : ∀ i, s6.mem keys i = s.mem keys i := fun i ↦ hs6_pres keys i hkeysFresh
  have hRootGet : ∀ p < k, s6.mem (s6.arrEnv 2) (2 * P + p) = rootL.getD p 0 := fun p hp ↦ by
    have hSzRoot : coleListSize h (3 * h) = P := by
      rw [coleListSize_eq_if]
      by_cases hh0 : h = 0
      · rw [hh0]; simp [P, hh0]
      · simp [hh0, show ¬ 3 * h ≤ 2 * h by omega, show min h (3 * h - 2 * h) = h by omega, P]
    have hEq := hs6_Inv.1 h (le_refl h) (by omega) 0 (by simp) p (by rw [hSzRoot]; omega)
    rw [coleStageOff_root, zero_mul, add_zero] at hEq
    change s6.mem (s6.arrEnv 2) (2 * P + p) = rootL[p]'(by rw [hRootSpec.1]; omega) at hEq
    rw [hEq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hRootSpec.1]; omega), Option.getD_some]
  rcases eval_coleMergeSortExtractProg hw hkP h4P hs6_sc (by omega) hs6_e0 hs6_e2 hs6_a0 hs6_a1
      hs6_A2 hitemsFresh hkeysFresh
      (fun i hi ↦ by rw [hs6_items_eq]; exact hitemsFit i hi)
      (fun i hi ↦ by rw [hs6_keys_eq]; exact hkeysFit i hi)
      hRootGet (by simpa [funext hs6_keys_eq] using hRootSpec.2) with
    ⟨s', We, De, Re, Te, hExt, hsc', hnx', hA0', hA1', hA2', hTe, hRe,
      hPerm', hOutI', hOutK', hWe, hDe⟩
  refine ⟨s', _, _, _, _, Eval.seq hInit (Eval.seq hLoop hExt), hsc', by omega,
    hA0', hA1', hA2', ?_, ?_, by simpa [funext hs6_keys_eq] using hPerm',
    fun p hp ↦ by rw [hOutI' p hp, hs6_items_eq],
    fun p hp ↦ by rw [hOutK' p hp, hs6_keys_eq], ?_, ?_⟩
  · intro aid j hT
    rcases hT with h1 | h2 | h3
    · exact hTi _ h1
    · rcases hTf _ h2 with ⟨_, _, hA⟩; exact hA
    · exact hTe _ h3
  · intro aid j hR
    rcases hR with h1 | h2 | h3
    · exact False.elim (hRi _ h1)
    · rcases hRf _ h2 with hr | ⟨_, _, hr⟩
      · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ _ hr)
      · rcases hr with hK | hAu
        · right; left; exact hK
        · right; right; exact hAu
    · exact hRe _ h3
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hWf
    have hC3 : (WExpr.mul (.const 3) (.reg 1)).cost = 3 := rfl
    rw [hC3] at hWf
    exact coleSort_work_arith hPbound hWi hWf hWe
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hDf
    have hC3 : (WExpr.mul (.const 3) (.reg 1)).cost = 3 := rfl
    rw [hC3] at hDf
    omega

end Papers.arxiv_2608_08296
