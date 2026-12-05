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

public import Papers.arxiv_2608_08296.SmallRangeSort
public import Papers.arxiv_2608_08296.DegreeSort

/-!
# Small-Range Sort and Degree Sort (Lemmas `\ref{lem:small-range-sort}` & `\ref{lem:degree-sort}`)

This module provides Lemma `\ref{lem:small-range-sort}` (`main.tex` L214–228) and re-exports
Lemma `\ref{lem:degree-sort}` (`main.tex` L230–240) from `DegreeSort`.

## Main definitions

- `smallRangeSortProg`: CREW PRAM stable sort for keys in `[1, R]`.
- `degreeSortProg` (re-exported): CREW PRAM linear-work stable degree sort.

## Main results

- `small_range_sort`: Lemma `\ref{lem:small-range-sort}` (`main.tex` L214–217) in `O(m + R)` work
  and `O(R + log (m + 2))` depth on a CREW PRAM.
- `degree_sort` (re-exported): Lemma `\ref{lem:degree-sort}` (`main.tex` L230–240) in `O(n + m)`
  work and `O(log (n + 2))` depth on a CREW PRAM.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Lemma `\ref{lem:small-range-sort}`: keys in `[1, R]` (`main.tex` L214–228) -/

/-- CREW PRAM stable small-range sort for keys in `[1, R]` (Lemma `\ref{lem:small-range-sort}`,
`main.tex` L214–228). Shifts keys by `-1` into `[0, R)`, calls `smallRangeSort0Prog`, and restores
exact original keys. -/
def smallRangeSortProg : PRAMProg :=
  .seq (.allocFill 2 8 (.reg 0) (.sub (.load 1 (.reg 8)) (.const 1))) <|
  .seq (.call [.reg 0, .reg 1] [0, 2] [] [3, 4, 5] smallRangeSort0Prog) <|
  .seq (.allocFill 6 8 (.reg 0) (.load 1 (.load 5 (.reg 8)))) <|
  .seq (.copyArrReg 0 3) <|
  .seq (.copyArrReg 1 6) <|
  .copyArrReg 2 5

/-- **Lemma `\ref{lem:small-range-sort}`** (`main.tex` L214–228): A list of `m` items with
integer keys in `[1, R]` can be stable sorted deterministically on a CREW PRAM in `O(m + R)` work
and `O(R + log (m + 2))` depth. -/
theorem small_range_sort {w : ℕ} {s : PRAMState}
    (hw : 4 ≤ w)
    (hRpos : 1 ≤ s.env 1)
    (hBound : 8 * (s.env 0 + s.env 1 + 2) < 2 ^ w)
    (hitemsFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hkeysFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hitemsFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w)
    (hkeysRange : ∀ i < s.env 0, 1 ≤ s.mem (s.arrEnv 1) i ∧ s.mem (s.arrEnv 1) i ≤ s.env 1) :
    ∃ s' W D R_set T_set,
      Eval .crew w smallRangeSortProg s s' W D R_set T_set ∧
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
      W ≤ 600 * (s.env 0 + s.env 1 + 1) ∧
      D ≤ 480 * (s.env 1 + Nat.clog 2 (s.env 0) + 1) := by
  set m := s.env 0
  set R := s.env 1
  set items := s.arrEnv 0
  set keys := s.arrEnv 1
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  -- Step 1: allocate shifted keys0[i] = keys[i] - 1
  let keys0Arr : ArrId := s.nextArr :: s.scope
  have hK0Alloc : AllocUnder s.scope s.nextArr keys0Arr := AllocUnder.self s.scope s.nextArr
  have hK0NeI : keys0Arr ≠ items := (AllocUnder.ne_of_not hitemsFresh hK0Alloc).symm
  have hK0NeK : keys0Arr ≠ keys := (AllocUnder.ne_of_not hkeysFresh hK0Alloc).symm
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 2) (var := 8)
      (lenExpr := .reg 0) (initExpr := .sub (.load 1 (.reg 8)) (.const 1)) (s := s)
      (WExpr.fits_reg (by omega))
      (fun i hi ↦ by
        have him : i < m := by simpa using hi
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by
              simp only [WExpr.eval_reg, Function.update_self]
              have : s.mem (s.arrEnv 1) i ≤ R := (hkeysRange i him).2
              omega))
          (WExpr.fits_const (by omega))⟩) with
    ⟨mem1, hE1, hw1, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 2 keys0Arr, nextArr := s.nextArr + 1 }
  have hs1_items : ∀ j, s1.mem items j = s.mem items j := fun j ↦
    ho1 items j (Or.inl hK0NeI.symm)
  have hs1_keys : ∀ j, s1.mem keys j = s.mem keys j := fun j ↦
    ho1 keys j (Or.inl hK0NeK.symm)
  have hs1_keys0 : ∀ i < m, s1.mem keys0Arr i = s.mem keys i - 1 := fun i hi ↦ by
    have hw := hw1 i (by simpa using hi)
    simpa [s1, keys0Arr, keys] using hw
  -- Step 2: call smallRangeSort0Prog on (m, R, items, keys0)
  let sCal0 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 0, .reg 1].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv ([0, 2].getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hCal0_e0 : sCal0.env 0 = m := rfl
  have hCal0_e1 : sCal0.env 1 = R := rfl
  have hCal0_a0 : sCal0.arrEnv 0 = items := by simp [sCal0, s1, items]
  have hCal0_a1 : sCal0.arrEnv 1 = keys0Arr := by simp [sCal0, s1]
  have hCal0_mem : sCal0.mem = s1.mem := rfl
  have hNotUnderCal : ∀ aid, ¬ AllocUnder s1.scope s1.nextArr aid →
      ¬ AllocUnder (s1.nextArr :: s1.scope) 0 aid := fun aid h h2 ↦ h (AllocUnder.of_child h2)
  rcases eval_smallRangeSort0Prog (w := w) (s := sCal0) hw (by simpa [hCal0_e1] using hRpos)
      (by simpa [hCal0_e0, hCal0_e1] using hBound)
      (hNotUnderCal items (fun h ↦ hitemsFresh (AllocUnder.mono (Nat.le_succ _) h)))
      (hNotUnderCal keys0Arr (not_allocUnder_cons_of_lt (sc := s.scope) (Nat.lt_succ_self _)))
      (fun i hi ↦ by
        simp only [hCal0_e0] at hi
        simpa [hCal0_a0, hCal0_mem, hs1_items] using hitemsFit i hi)
      (fun i hi ↦ by
        simp only [hCal0_e0, hCal0_e1] at hi ⊢
        rw [hCal0_a1, hCal0_mem, hs1_keys0 i hi]
        have := hkeysRange i hi; omega) with
    ⟨sC, WC, DC, RC, TC, hEvalC, _, _, hC0, hC1, hC2, hTC, hRC, hPerm0, hOutI0, _, hWC, hDC⟩
  have hTC1 : ∀ aid j, TC (aid, j) → AllocUnder s1.scope s1.nextArr aid := fun aid j ht ↦
    AllocUnder.of_child (hTC aid j ht)
  have hTCs : ∀ aid j, TC (aid, j) → AllocUnder s.scope s.nextArr aid := fun aid j ht ↦
    AllocUnder.mono (Nat.le_succ _) (hTC1 aid j ht)
  let s2 : PRAMState :=
    { mem := sC.mem
      env := writeRegs s1.env [] ((List.range 0).map sC.env)
      arrEnv := writeRegs s1.arrEnv [3, 4, 5] ((List.range 3).map sC.arrEnv)
      scope := s1.scope
      nextArr := s1.nextArr + 1 }
  have hCall2 : Eval .crew w (.call [.reg 0, .reg 1] [0, 2] [] [3, 4, 5] smallRangeSort0Prog)
      s1 s2 (1 + 2 + WC) (1 + 1 + DC)
      (fun p ↦ (∃ e ∈ [WExpr.reg 0, .reg 1], e.Reads w s1.mem s1.arrEnv s1.env p) ∨ RC p) TC := by
    have h := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0, .reg 1]) (arrArgs := [0, 2])
      (retRegs := []) (retArrs := [3, 4, 5]) (body := smallRangeSort0Prog)
      (by
        intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact WExpr.fits_reg (by simp [s1]; omega))
      hEvalC
    simpa [s2] using h
  set outIArr := sC.arrEnv 0
  set outPArr := sC.arrEnv 2
  have hs2_e0 : s2.env 0 = m := rfl
  have hs2_a1 : s2.arrEnv 1 = keys := by simp [s2, List.range_succ, s1, keys]
  have hs2_a3 : s2.arrEnv 3 = outIArr := by simp [s2, List.range_succ, outIArr]
  have hs2_a5 : s2.arrEnv 5 = outPArr := by simp [s2, List.range_succ, outPArr]
  have hs2_keys : ∀ j, s2.mem keys j = s.mem keys j := fun j ↦
    (Eval.mem_eq_of_not_writes hEvalC (fun ht ↦ hkeysFresh (hTCs keys j ht))).trans (hs1_keys j)
  have hOutIAlloc : AllocUnder s.scope s.nextArr outIArr :=
    AllocUnder.mono (Nat.le_succ _) (AllocUnder.of_child hC0)
  have hOutPAlloc : AllocUnder s.scope s.nextArr outPArr :=
    AllocUnder.mono (Nat.le_succ _) (AllocUnder.of_child hC2)
  have hOutINot2 : ¬ AllocUnder s.scope s2.nextArr outIArr := not_allocUnder_succ_of_child hC0
  have hOutPNot2 : ¬ AllocUnder s.scope s2.nextArr outPArr := not_allocUnder_succ_of_child hC2
  -- Step 3: allocFill restored outKeys[p] = keys[outPerm[p]]
  let outKArr : ArrId := s2.nextArr :: s2.scope
  have hOutKAlloc : AllocUnder s.scope s.nextArr outKArr :=
    AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1 + 1; omega) (AllocUnder.self s.scope _)
  have hOKneI : outKArr ≠ outIArr :=
    (AllocUnder.ne_of_not hOutINot2 (AllocUnder.self s.scope s2.nextArr)).symm
  have hOKneP : outKArr ≠ outPArr :=
    (AllocUnder.ne_of_not hOutPNot2 (AllocUnder.self s.scope s2.nextArr)).symm
  have hs2_mem : s2.mem = sC.mem := rfl
  have hPermOrig : IsStableSortPerm m (fun i ↦ s.mem keys i) (fun p ↦ sC.mem outPArr p) := by
    rcases hPerm0 with ⟨h1, h2, h3, h4⟩
    simp only [hCal0_e0, hCal0_a1, hCal0_mem] at h1 h2 h3 h4
    refine ⟨h1, h2, fun p₁ p₂ hlt hp₂ ↦ ?_, fun p₁ p₂ hlt hp₂ hkeq ↦ ?_⟩
    · have hle := h3 p₁ p₂ hlt hp₂
      rw [hs1_keys0 _ (h1 p₁ (lt_trans hlt hp₂)), hs1_keys0 _ (h1 p₂ hp₂)] at hle
      have hk1 := (hkeysRange _ (h1 p₁ (lt_trans hlt hp₂))).1
      have hk2 := (hkeysRange _ (h1 p₂ hp₂)).1
      dsimp only; omega
    · apply h4 p₁ p₂ hlt hp₂
      dsimp only at hkeq
      rw [hs1_keys0 _ (h1 p₁ (lt_trans hlt hp₂)), hs1_keys0 _ (h1 p₂ hp₂), hkeq]
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 6) (var := 8)
      (lenExpr := .reg 0) (initExpr := .load 1 (.load 5 (.reg 8))) (s := s2)
      (WExpr.fits_reg (by rw [hs2_e0]; omega))
      (fun p hp ↦ by
        have hpm : p < m := by simpa [hs2_e0] using hp
        have hidxLt : sC.mem outPArr p < m := hPermOrig.1 p hpm
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by
              simp only [WExpr.eval_reg, Function.update_self, hs2_a5, hs2_mem]
              omega))
          (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs2_a1, hs2_a5,
                hs2_keys, hs2_mem]
            have := (hkeysRange _ hidxLt).2; omega)⟩) with
    ⟨mem3, hE3, hw3, ho3⟩
  let s3 : PRAMState :=
    { s2 with
      mem := mem3
      arrEnv := Function.update s2.arrEnv 6 outKArr
      nextArr := s2.nextArr + 1 }
  let s4 : PRAMState := s3.setArr 0 (s3.arrEnv 3)
  let s5 : PRAMState := s4.setArr 1 (s4.arrEnv 6)
  let s6 : PRAMState := s5.setArr 2 (s5.arrEnv 5)
  have hE4 : Eval .crew w (.copyArrReg 0 3) s3 s4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 3 s3
  have hE5 : Eval .crew w (.copyArrReg 1 6) s4 s5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 1 6 s4
  have hE6 : Eval .crew w (.copyArrReg 2 5) s5 s6 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 2 5 s5
  have hFull := Eval.seq hE1 (Eval.seq hCall2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 hE6))))
  have hs6_a0 : s6.arrEnv 0 = outIArr := by simp [s6, s5, s4, s3, hs2_a3]
  have hs6_a1 : s6.arrEnv 1 = outKArr := by simp [s6, s5, s4, s3]
  have hs6_a2 : s6.arrEnv 2 = outPArr := by simp [s6, s5, s4, s3, hs2_a5]
  have hs6_outI : ∀ p, s6.mem outIArr p = sC.mem outIArr p := fun p ↦
    ho3 outIArr p (Or.inl hOKneI.symm)
  have hs6_outP : ∀ p, s6.mem outPArr p = sC.mem outPArr p := fun p ↦
    ho3 outPArr p (Or.inl hOKneP.symm)
  refine ⟨s6, _, _, _, _, hFull, rfl, by change s.nextArr < s.nextArr + 1 + 1 + 1; omega,
    hs6_a0 ▸ hOutIAlloc, hs6_a1 ▸ hOutKAlloc, hs6_a2 ▸ hOutPAlloc, ?_, ?_,
    by simpa [hs6_a2, hs6_outP] using hPermOrig, ?_, ?_, ?_, ?_⟩
  · intro aid j hT
    rcases hT with h1 | h2 | h3 | h4 | h5 | h6
    · have h' : aid = keys0Arr := h1.1; rw [h']; exact hK0Alloc
    · exact hTCs aid j h2
    · have h' : aid = outKArr := h3.1; rw [h']; exact hOutKAlloc
    · exact False.elim h4
    · exact False.elim h5
    · exact False.elim h6
  · intro aid j hR
    rcases hR with h1 | h2 | h3 | h4 | h5 | h6
    · rcases h1 with hr | ⟨i, hi, hri⟩
      · simp at hr
      · have him : i < m := by simpa using hi
        simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
            WExpr.eval_reg, Function.update_self] at hri
        rcases hri with (hf | hEq) | hf
        · exact False.elim hf
        · right; left; cases hEq; exact ⟨rfl, him⟩
        · exact False.elim hf
    · rcases h2 with ⟨e, he, hr⟩ | hrc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp at hr
      · rcases hRC aid j hrc with ⟨ha, hj⟩ | ⟨ha, hj⟩ | hAu
        · left; exact ⟨ha.trans hCal0_a0, hj⟩
        · right; right; rw [ha.trans hCal0_a1]; exact hK0Alloc
        · right; right; exact AllocUnder.mono (Nat.le_succ _) (AllocUnder.of_child hAu)
    · rcases h3 with hr | ⟨p, hp, hri⟩
      · simp at hr
      · have hpm : p < m := by simpa [hs2_e0] using hp
        simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.eval_reg, WExpr.eval_load,
            Function.update_self, hs2_a1, hs2_a5] at hri
        rcases hri with (hf | hEq) | hEq
        · exact False.elim hf
        · right; right; cases hEq; exact hOutPAlloc
        · right; left; cases hEq; exact ⟨rfl, hPermOrig.1 p hpm⟩
    · exact False.elim h4
    · exact False.elim h5
    · exact False.elim h6
  · intro p hp
    rw [hs6_a0, hs6_a2, hs6_outI, hs6_outP]
    have h := hOutI0 p (by simpa [hCal0_e0] using hp)
    simpa [hCal0_a0, hCal0_mem, hs1_items] using h
  · intro p hp
    rw [hs6_a1, hs6_a2, hs6_outP]
    have hw := hw3 p (by simpa [hs2_e0] using hp)
    change mem3 outKArr p = s.mem keys (sC.mem outPArr p)
    simp only [WExpr.eval_load, WExpr.eval_reg, Function.update_self, hs2_a1, hs2_a5] at hw
    rw [hs2_keys, hs2_mem] at hw
    exact hw
  · have hL0a : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = m := rfl
    have hL0b : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = m := hs2_e0
    rw [hL0a, hL0b]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, hCal0_e0,
        hCal0_e1] at hWC ⊢
    have hmax : max 1 m ≤ m + 1 := by omega
    omega
  · simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, hCal0_e0,
      hCal0_e1] at hDC ⊢
    omega

end Papers.arxiv_2608_08296
