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
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# CREW PRAM Parallel Filter, Stable 2-Way Partition, and ArgMax

This module builds the fundamental CREW PRAM array primitives on top of `prefixSumProg`
(`main.tex` L205–209): order-preserving `filterProg`, stable 2-way `partitionProg`, and
parallel tournament `argMaxProg`, each in `O(k)` work and `O(log (k + 2))` depth.

## Main definitions

- `filterCount`: count of indices `< i` satisfying a Boolean predicate.
- `filterProg`: CREW parallel order-preserving array filter.
- `partitionProg`: CREW parallel stable 2-way partition (`flag = 0` before `flag = 1`).
- `argMaxProg`: CREW parallel maximum and argmax witness for a nonempty array.

## Main results

- `eval_filterProg`: exact order-preserving filter in `O(k)` work and `O(log k)` depth.
- `eval_partitionProg`: exact stable 2-way partition in `O(k)` work and `O(log k)` depth.
- `eval_argMaxProg`: exact maximum and witness index in `O(k)` work and `O(log k)` depth.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### List filter-index combinatorics -/

/-- Number of indices `j < i` satisfying `P j = true`. -/
@[expose] def filterCount (P : ℕ → Bool) (i : ℕ) : ℕ :=
  ((List.range i).filter P).length

/-- `filterCount P k` equals the `Finset.range k` sum of `{0, 1}` indicators. -/
theorem filterCount_eq_sum (P : ℕ → Bool) (k : ℕ) :
    filterCount P k = ∑ j ∈ Finset.range k, if P j then 1 else 0 := by
  induction k with
  | zero => simp [filterCount]
  | succ k ih =>
    simp only [filterCount, List.range_succ, List.filter_append, List.length_append,
      List.filter_cons, List.filter_nil, Finset.sum_range_succ]
    change filterCount P k + _ = _
    rw [ih]
    cases P k <;> simp

/-- `filterCount P` depends only on the values of `P` on `0, ..., k - 1`. -/
theorem filterCount_congr {P Q : ℕ → Bool} {k : ℕ} (h : ∀ j < k, P j = Q j) :
    filterCount P k = filterCount Q k := by
  simp only [filterCount]
  exact congrArg List.length (List.filter_congr fun j hj ↦ h j (List.mem_range.mp hj))

/-- `filterCount P` is monotone. -/
theorem filterCount_mono (P : ℕ → Bool) {a b : ℕ} (h : a ≤ b) :
    filterCount P a ≤ filterCount P b := by
  rw [filterCount_eq_sum, filterCount_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- `filterCount P` strictly increases across any index where `P i = true`. -/
theorem filterCount_lt_of_true {P : ℕ → Bool} {i k : ℕ} (hi : i < k) (hP : P i = true) :
    filterCount P i < filterCount P k := by
  have h1 : filterCount P (i + 1) = filterCount P i + 1 := by
    rw [filterCount_eq_sum, Finset.sum_range_succ, hP, ← filterCount_eq_sum]; simp
  have h2 := filterCount_mono P (by omega : i + 1 ≤ k)
  omega

/-- The element at position `filterCount P i` in `(List.range k).filter P` is `i`. -/
theorem getElem_filter_range {P : ℕ → Bool} {i k : ℕ} (hi : i < k) (hP : P i = true) :
    ((List.range k).filter P)[filterCount P i]'(filterCount_lt_of_true hi hP) = i := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hsplit : (List.range (k + 1)).filter P =
        (List.range k).filter P ++ ([k].filter P) := by
      rw [List.range_succ, List.filter_append]
    by_cases hik : i < k
    · have hlt : filterCount P i < ((List.range k).filter P).length :=
        filterCount_lt_of_true hik hP
      simp only [hsplit, List.getElem_append_left hlt]
      exact ih hik
    · have hiEq : i = k := by omega
      subst hiEq
      have hlen : ((List.range i).filter P).length = filterCount P i := rfl
      simp only [hsplit, List.filter_cons, hP, List.filter_nil]
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

/-- Every output index `p < filterCount P k` comes from a unique `i < k` with `P i = true`. -/
theorem exists_of_lt_filterCount {P : ℕ → Bool} {k p : ℕ} (hp : p < filterCount P k) :
    ∃ i < k, P i = true ∧ filterCount P i = p ∧
      ((List.range k).filter P)[p]'hp = i := by
  set i := ((List.range k).filter P)[p]'hp
  have hmem : i ∈ (List.range k).filter P := List.getElem_mem hp
  rw [List.mem_filter, List.mem_range] at hmem
  rcases hmem with ⟨hik, hPi⟩
  have hnodup : ((List.range k).filter P).Nodup := List.Nodup.filter P List.nodup_range
  have hget : ((List.range k).filter P)[filterCount P i]'(filterCount_lt_of_true hik hPi) = i :=
    getElem_filter_range hik hPi
  have hpEq : filterCount P i = p := (List.Nodup.getElem_inj_iff hnodup).mp hget
  exact ⟨i, hik, hPi, hpEq, rfl⟩

/-- Complementary predicates partition `0..k-1`. -/
theorem filterCount_add_not (P : ℕ → Bool) (k : ℕ) :
    filterCount P k + filterCount (fun i ↦ !(P i)) k = k := by
  rw [filterCount_eq_sum, filterCount_eq_sum, ← Finset.sum_add_distrib]
  have h1 : ∀ j ∈ Finset.range k,
      (if P j = true then 1 else 0) + (if (!P j) = true then 1 else 0) = 1 := fun j _ ↦ by
    cases P j <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range, mul_one]

/-- `filterCount P k ≤ k`. -/
theorem filterCount_le (P : ℕ → Bool) (k : ℕ) : filterCount P k ≤ k := by
  have := filterCount_add_not P k; omega

/-! ### CREW parallel filter (`main.tex` L206–209) -/

/-- Order-preserving CREW parallel filter (`main.tex` L206–209).
Takes length `k = env 0`, data array `src = arrEnv 0`, and `{0, 1}` flag array `flg = arrEnv 1`.
Returns `env 0 = cnt` and fresh output array `arrEnv 0` holding the entries `src[i]` with
`flg[i] ≠ 0` in their original order. -/
def filterProg : PRAMProg :=
  .seq (.call [.reg 0] [1] [1] [2] prefixSumProg) <|
  .seq (.allocFill 3 4 (.reg 1) (.const 0)) <|
  .seq (.parWrite 4 (.reg 0) (.load 1 (.reg 4)) 3 (.load 2 (.reg 4)) (.load 0 (.reg 4))) <|
  .seq (.copyArrReg 0 3) <|
  .setReg 0 (.reg 1)

/-- Exact specification of `filterProg` on a CREW PRAM: order-preserving compaction in
`O(k)` work and `O(log (k + 2))` depth, writing only to fresh arrays. -/
theorem eval_filterProg {w : ℕ} {s : PRAMState}
    (hw : 4 ≤ w)
    (hk : 4 * (s.env 0 + 1) < 2 ^ w)
    (hsrcFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hflgFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hsrcFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w)
    (hflg01 : ∀ i < s.env 0, s.mem (s.arrEnv 1) i ≤ 1) :
    ∃ s' W D R T,
      Eval .crew w filterProg s s' W D R T ∧
      s'.scope = s.scope ∧
      s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, T (aid, j) → AllocUnder s.scope s.nextArr aid) ∧
      (∀ aid j, R (aid, j) →
        (aid = s.arrEnv 0 ∧ j < s.env 0) ∨
        (aid = s.arrEnv 1 ∧ j < s.env 0) ∨
        AllocUnder s.scope s.nextArr aid) ∧
      s'.env 0 = filterCount (fun i ↦ decide (s.mem (s.arrEnv 1) i ≠ 0)) (s.env 0) ∧
      (∀ (p : ℕ) (hp : p < filterCount (fun i ↦ decide (s.mem (s.arrEnv 1) i ≠ 0)) (s.env 0)),
        s'.mem (s'.arrEnv 0) p =
          s.mem (s.arrEnv 0)
            (((List.range (s.env 0)).filter
              (fun i ↦ decide (s.mem (s.arrEnv 1) i ≠ 0)))[p]'hp)) ∧
      W ≤ 400 * (s.env 0 + 1) ∧
      D ≤ 200 * (Nat.clog 2 (s.env 0) + 1) := by
  set k := s.env 0
  set src := s.arrEnv 0
  set flg := s.arrEnv 1
  set P : ℕ → Bool := fun i ↦ decide (s.mem flg i ≠ 0)
  have hflgEq : ∀ i < k, s.mem flg i = if P i then 1 else 0 := fun i hi ↦ by
    have h01 := hflg01 i hi
    simp only [P, decide_eq_true_eq]
    by_cases h0 : s.mem flg i = 0
    · simp [h0]
    · simp [h0]; omega
  have hsumEq : ∀ i ≤ k,
      ∑ j ∈ Finset.range i, s.mem flg j = filterCount P i := fun i hi ↦ by
    rw [filterCount_eq_sum]
    exact Finset.sum_congr rfl fun j hj ↦ hflgEq j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)
  have hcntLe : filterCount P k ≤ k := filterCount_le P k
  have hsumLt : ∑ j ∈ Finset.range k, s.mem flg j < 2 ^ w := by
    rw [hsumEq k (le_refl k)]; omega
  -- Step 1: call prefixSumProg on (k, flg)
  let sCal0 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([1].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hCal0_e0 : sCal0.env 0 = k := rfl
  have hCal0_a0 : sCal0.arrEnv 0 = flg := rfl
  have hCal0_mem : sCal0.mem = s.mem := rfl
  rcases eval_prefixSumProg (w := w) (s := sCal0) hw (by simpa [hCal0_e0] using hk)
      (by simpa [hCal0_e0, hCal0_a0, hCal0_mem] using hsumLt) with
    ⟨sP, WP, DP, RP, TP, hEvalP, _, _, hPosAllocChild, hTP, hRP, hPe0, hPmem, hWP, hDP⟩
  set posArr := sP.arrEnv 0
  have hPosAlloc : AllocUnder s.scope s.nextArr posArr := AllocUnder.of_child hPosAllocChild
  have hPosNotAlloc1 : ¬ AllocUnder s.scope (s.nextArr + 1) posArr :=
    not_allocUnder_succ_of_child hPosAllocChild
  have hTP' : ∀ aid j, TP (aid, j) → AllocUnder s.scope s.nextArr aid := fun aid j ht ↦
    AllocUnder.of_child (hTP aid j ht)
  let s1 : PRAMState :=
    { mem := sP.mem
      env := writeRegs s.env [1] ((List.range 1).map sP.env)
      arrEnv := writeRegs s.arrEnv [2] ((List.range 1).map sP.arrEnv)
      scope := s.scope
      nextArr := s.nextArr + 1 }
  have hCall1 : Eval .crew w (.call [.reg 0] [1] [1] [2] prefixSumProg) s s1
      (1 + 1 + WP) (1 + 1 + DP)
      (fun p ↦ (∃ e ∈ [WExpr.reg 0], e.Reads w s.mem s.arrEnv s.env p) ∨ RP p) TP := by
    have h := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [1])
      (retRegs := [1]) (retArrs := [2]) (body := prefixSumProg)
      (by
        intro e he; simp only [List.mem_singleton] at he; subst he
        exact WExpr.fits_reg (by omega))
      hEvalP
    simpa [s1] using h
  have hs1_e0 : s1.env 0 = k := by simp [s1, k]
  have hs1_e1 : s1.env 1 = filterCount P k := by
    have he := hPe0
    simp only [hCal0_e0, hCal0_a0, hCal0_mem] at he
    rw [hsumEq k (le_refl k)] at he
    simpa [s1] using he
  have hs1_a0 : s1.arrEnv 0 = src := by simp [s1, src]
  have hs1_a1 : s1.arrEnv 1 = flg := by simp [s1, flg]
  have hs1_a2 : s1.arrEnv 2 = posArr := by simp [s1, posArr]
  have hs1_src : ∀ j, s1.mem src j = s.mem src j := fun j ↦
    Eval.mem_eq_of_not_writes hEvalP (fun ht ↦ hsrcFresh (hTP' src j ht))
  have hs1_flg : ∀ j, s1.mem flg j = s.mem flg j := fun j ↦
    Eval.mem_eq_of_not_writes hEvalP (fun ht ↦ hflgFresh (hTP' flg j ht))
  have hs1_pos : ∀ i ≤ k, s1.mem posArr i = filterCount P i := fun i hi ↦ by
    have hm := hPmem i (by simpa [hCal0_e0] using hi)
    simp only [hCal0_a0, hCal0_mem] at hm
    change sP.mem posArr i = _
    rw [hm, hsumEq i hi]
  -- Step 2: allocFill outArr of length cnt = filterCount P k
  let outArr : ArrId := s1.nextArr :: s1.scope
  have hOutAlloc : AllocUnder s.scope s.nextArr outArr :=
    AllocUnder.mono (Nat.le_succ _) (AllocUnder.self s.scope _)
  have hOutNeSrc : outArr ≠ src :=
    (AllocUnder.ne_of_not hsrcFresh hOutAlloc).symm
  have hOutNeFlg : outArr ≠ flg :=
    (AllocUnder.ne_of_not hflgFresh hOutAlloc).symm
  have hOutNePos : outArr ≠ posArr :=
    (AllocUnder.ne_of_not hPosNotAlloc1 (AllocUnder.self s.scope (s.nextArr + 1))).symm
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 3) (var := 4)
      (lenExpr := .reg 1) (initExpr := .const 0) (s := s1)
      (WExpr.fits_reg (by rw [hs1_e1]; omega))
      (fun i hi ↦ by
        have hik : i < filterCount P k := by simpa [hs1_e1] using hi
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem2, hEval2, _, ho2⟩
  let s2 : PRAMState :=
    { s1 with
      mem := mem2
      arrEnv := Function.update s1.arrEnv 3 outArr
      nextArr := s1.nextArr + 1 }
  have hs2_e0 : s2.env 0 = k := hs1_e0
  have hs2_e1 : s2.env 1 = filterCount P k := hs1_e1
  have hs2_a0 : s2.arrEnv 0 = src := by simp [s2, hs1_a0]
  have hs2_a1 : s2.arrEnv 1 = flg := by simp [s2, hs1_a1]
  have hs2_a2 : s2.arrEnv 2 = posArr := by simp [s2, hs1_a2]
  have hs2_a3 : s2.arrEnv 3 = outArr := by simp [s2]
  have hs2_src : ∀ j, s2.mem src j = s.mem src j := fun j ↦ by
    change mem2 src j = _; rw [ho2 src j (Or.inl hOutNeSrc.symm)]; exact hs1_src j
  have hs2_flg : ∀ j, s2.mem flg j = s.mem flg j := fun j ↦ by
    change mem2 flg j = _; rw [ho2 flg j (Or.inl hOutNeFlg.symm)]; exact hs1_flg j
  have hs2_pos : ∀ i ≤ k, s2.mem posArr i = filterCount P i := fun i hi ↦ by
    change mem2 posArr i = _; rw [ho2 posArr i (Or.inl hOutNePos.symm)]; exact hs1_pos i hi
  -- Step 3: parWrite scatter into outArr
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 4) (arrReg := 3)
      (countExpr := .reg 0) (condExpr := .load 1 (.reg 4))
      (idxExpr := .load 2 (.reg 4)) (valExpr := .load 0 (.reg 4)) (s := s2)
      (WExpr.fits_reg (by rw [hs2_e0]; omega))
      (by
        intro i hi
        have hik : i < k := by simpa [hs2_e0] using hi
        have hiFit : i < 2 ^ w := by omega
        refine ⟨hiFit,
          WExpr.fits_load (WExpr.fits_reg (by simp [hiFit]))
            (by simp only [WExpr.eval_reg, Function.update_self, hs2_a1, hs2_flg]; have :=
              hflg01 i hik; omega),
          fun _ ↦ ⟨
            WExpr.fits_load (WExpr.fits_reg (by simp [hiFit]))
              (by simp only [WExpr.eval_reg, Function.update_self, hs2_a2, hs2_pos i (le_of_lt hik)]
                  have := filterCount_le P i; omega),
            WExpr.fits_load (WExpr.fits_reg (by simp [hiFit]))
              (by simp only [WExpr.eval_reg, Function.update_self, hs2_a0,
                  hs2_src]; exact hsrcFit i hik)⟩⟩)
      (by
        intro i₁ hi₁ i₂ hi₂ hc₁ hc₂ hEq
        have hi₁k : i₁ < k := by simpa [hs2_e0] using hi₁
        have hi₂k : i₂ < k := by simpa [hs2_e0] using hi₂
        have hP₁ : P i₁ = true := by
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs2_a1, hs2_flg] at hc₁
          simp [P, hc₁]
        have hP₂ : P i₂ = true := by
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs2_a1, hs2_flg] at hc₂
          simp [P, hc₂]
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs2_a2,
            hs2_pos i₁ (le_of_lt hi₁k), hs2_pos i₂ (le_of_lt hi₂k)] at hEq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := filterCount_lt_of_true hlt hP₁; omega
        · have := filterCount_lt_of_true hgt hP₂; omega) with
    ⟨mem3, hEval3, hw3, _⟩
  let s3 : PRAMState := { s2 with mem := mem3 }
  let s4 : PRAMState := s3.setArr 0 (s3.arrEnv 3)
  have hEval4 : Eval .crew w (.copyArrReg 0 3) s3 s4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 3 s3
  let s5 := s4.setReg 0 (filterCount P k)
  have hEval5 : Eval .crew w (.setReg 0 (.reg 1)) s4 s5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq (WExpr.fits_reg (by simp [s4, s3, hs2_e1]; omega))
      (by simp [s4, s3, hs2_e1]) (by funext p; rfl)
  have hFull := Eval.seq hCall1 (Eval.seq hEval2 (Eval.seq hEval3 (Eval.seq hEval4 hEval5)))
  have hs5_a0 : s5.arrEnv 0 = outArr := by
    simp [s5, s4, s3, hs2_a3]
  refine ⟨s5, _, _, _, _, hFull, rfl, by change s.nextArr < s.nextArr + 1 + 1; omega,
    hs5_a0 ▸ hOutAlloc, ?_, ?_, by simp [s5], ?_, ?_, ?_⟩
  · intro aid j hT
    rcases hT with h1 | h2 | h3 | h4 | h5
    · exact hTP' aid j h1
    · have h2' : aid = outArr := h2.1; rw [h2']; exact hOutAlloc
    · have h3' : aid = outArr := h3.1.trans hs2_a3; rw [h3']; exact hOutAlloc
    · exact False.elim h4
    · exact False.elim h5
  · intro aid j hR
    rcases hR with h1 | h2 | h3 | h4 | h5
    · rcases h1 with ⟨e, he, hr⟩ | hrp
      · simp only [List.mem_singleton] at he; subst he; simp at hr
      · rcases hRP aid j hrp with ⟨ha, hj⟩ | hAu
        · right; left; exact ⟨ha, hj⟩
        · right; right; exact AllocUnder.of_child hAu
    · rcases h2 with hr | ⟨_, _, hr⟩
      · simp at hr
      · simp at hr
    · rcases h3 with hr | ⟨i, hi, hc | ⟨_, hi' | hv⟩⟩
      · simp at hr
      · have hik : i < k := by simpa [hs2_e0] using hi
        simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.eval_reg, Function.update_self,
            hs2_a1] at hc
        rcases hc with hf | hEq
        · exact False.elim hf
        · right; left; cases hEq; exact ⟨rfl, hik⟩
      · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.eval_reg, Function.update_self,
          hs2_a2] at hi'
        rcases hi' with hf | hEq
        · exact False.elim hf
        · right; right; cases hEq; exact hPosAlloc
      · have hik : i < k := by simpa [hs2_e0] using hi
        simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.eval_reg, Function.update_self,
            hs2_a0] at hv
        rcases hv with hf | hEq
        · exact False.elim hf
        · left; cases hEq; exact ⟨rfl, hik⟩
    · exact False.elim h4
    · exact False.elim h5
  · intro p hp
    rcases exists_of_lt_filterCount hp with ⟨i, hik, hPi, hposI, hgetI⟩
    rw [hgetI, hs5_a0]
    change mem3 outArr p = s.mem src i
    have hflNe : s2.mem flg i ≠ 0 := by
      rw [hs2_flg]; exact of_decide_eq_true hPi
    have hw := hw3 i (by simpa [hs2_e0] using hik)
      (by simpa [Function.update_self, hs2_a1] using hflNe)
    simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs2_a3, hs2_a2, hs2_a0,
        hs2_pos i (le_of_lt hik), hposI, hs2_src] at hw
    exact hw
  · have hL1 : (WExpr.reg 1).eval w s1.mem s1.arrEnv s1.env = filterCount P k := hs1_e1
    have hL0 : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = k := hs2_e0
    rw [hL1, hL0]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, hCal0_e0] at hWP ⊢
    have hmax1 : max 1 (filterCount P k) ≤ k + 1 := by omega
    have hmax2 : max 1 k ≤ k + 1 := by omega
    omega
  · simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, hCal0_e0] at hDP ⊢
    omega

/-! ### CREW parallel stable 2-way partition -/

/-- Stable 2-way CREW parallel partition.
Takes length `k = env 0`, data array `src = arrEnv 0`, and `{0, 1}` flag array `flg = arrEnv 1`.
Returns `env 0 = cnt0` (count of `flg[i] = 0`) and fresh output array `arrEnv 0` of length `k`
containing all entries with `flg[i] = 0` in order followed by all entries with `flg[i] = 1`
in order. -/
def partitionProg : PRAMProg :=
  .seq (.call [.reg 0] [1] [1] [2] prefixSumProg) <|
  .seq (.setReg 5 (.sub (.reg 0) (.reg 1))) <|
  .seq (.allocFill 3 4 (.reg 0) (.const 0)) <|
  .seq (.parWrite 4 (.reg 0) (.const 1) 3
    (.ite (.load 1 (.reg 4))
      (.add (.reg 5) (.load 2 (.reg 4)))
      (.sub (.reg 4) (.load 2 (.reg 4))))
    (.load 0 (.reg 4))) <|
  .seq (.copyArrReg 0 3) <|
  .setReg 0 (.reg 5)

/-- Exact specification of `partitionProg` on a CREW PRAM: stable 2-way partition in `O(k)` work
and `O(log (k + 2))` depth, writing only to fresh arrays. -/
theorem eval_partitionProg {w : ℕ} {s : PRAMState}
    (hw : 4 ≤ w)
    (hk : 4 * (s.env 0 + 1) < 2 ^ w)
    (hsrcFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hflgFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hsrcFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w)
    (hflg01 : ∀ i < s.env 0, s.mem (s.arrEnv 1) i ≤ 1) :
    ∃ s' W D R T,
      Eval .crew w partitionProg s s' W D R T ∧
      s'.scope = s.scope ∧
      s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, T (aid, j) → AllocUnder s.scope s.nextArr aid) ∧
      (∀ aid j, R (aid, j) →
        (aid = s.arrEnv 0 ∧ j < s.env 0) ∨
        (aid = s.arrEnv 1 ∧ j < s.env 0) ∨
        AllocUnder s.scope s.nextArr aid) ∧
      s'.env 0 = filterCount (fun i ↦ decide (s.mem (s.arrEnv 1) i = 0)) (s.env 0) ∧
      (∀ (p : ℕ) (hp : p < filterCount (fun i ↦ decide (s.mem (s.arrEnv 1) i = 0)) (s.env 0)),
        s'.mem (s'.arrEnv 0) p =
          s.mem (s.arrEnv 0)
            (((List.range (s.env 0)).filter
              (fun i ↦ decide (s.mem (s.arrEnv 1) i = 0)))[p]'hp)) ∧
      (∀ (q : ℕ) (hq : q < filterCount (fun i ↦ decide (s.mem (s.arrEnv 1) i ≠ 0)) (s.env 0)),
        s'.mem (s'.arrEnv 0)
            (filterCount (fun i ↦ decide (s.mem (s.arrEnv 1) i = 0)) (s.env 0) + q) =
          s.mem (s.arrEnv 0)
            (((List.range (s.env 0)).filter
              (fun i ↦ decide (s.mem (s.arrEnv 1) i ≠ 0)))[q]'hq)) ∧
      W ≤ 420 * (s.env 0 + 1) ∧
      D ≤ 210 * (Nat.clog 2 (s.env 0) + 1) := by
  set k := s.env 0
  set src := s.arrEnv 0
  set flg := s.arrEnv 1
  set P1 : ℕ → Bool := fun i ↦ decide (s.mem flg i ≠ 0)
  set P0 : ℕ → Bool := fun i ↦ decide (s.mem flg i = 0)
  have hP0eq : P0 = fun i ↦ !(P1 i) := by
    funext i; simp only [P0, P1]; by_cases h : s.mem flg i = 0 <;> simp [h]
  have hAdd : ∀ i, filterCount P1 i + filterCount P0 i = i := fun i ↦ by
    rw [hP0eq]; exact filterCount_add_not P1 i
  have hflgEq : ∀ i < k, s.mem flg i = if P1 i then 1 else 0 := fun i hi ↦ by
    have h01 := hflg01 i hi
    simp only [P1, decide_eq_true_eq]
    by_cases h0 : s.mem flg i = 0
    · simp [h0]
    · simp [h0]; omega
  have hsumEq : ∀ i ≤ k, ∑ j ∈ Finset.range i, s.mem flg j = filterCount P1 i := fun i hi ↦ by
    rw [filterCount_eq_sum]
    exact Finset.sum_congr rfl fun j hj ↦ hflgEq j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)
  have hcnt1Le : filterCount P1 k ≤ k := filterCount_le P1 k
  have hcnt0Eq : k - filterCount P1 k = filterCount P0 k := by have := hAdd k; omega
  have hsumLt : ∑ j ∈ Finset.range k, s.mem flg j < 2 ^ w := by
    rw [hsumEq k (le_refl k)]; omega
  -- Step 1: call prefixSumProg on (k, flg)
  let sCal0 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([1].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hCal0_e0 : sCal0.env 0 = k := rfl
  have hCal0_a0 : sCal0.arrEnv 0 = flg := rfl
  have hCal0_mem : sCal0.mem = s.mem := rfl
  rcases eval_prefixSumProg (w := w) (s := sCal0) hw (by simpa [hCal0_e0] using hk)
      (by simpa [hCal0_e0, hCal0_a0, hCal0_mem] using hsumLt) with
    ⟨sP, WP, DP, RP, TP, hEvalP, _, _, hPosAllocChild, hTP, hRP, hPe0, hPmem, hWP, hDP⟩
  set posArr := sP.arrEnv 0
  have hPosAlloc : AllocUnder s.scope s.nextArr posArr := AllocUnder.of_child hPosAllocChild
  have hPosNotAlloc1 : ¬ AllocUnder s.scope (s.nextArr + 1) posArr :=
    not_allocUnder_succ_of_child hPosAllocChild
  have hTP' : ∀ aid j, TP (aid, j) → AllocUnder s.scope s.nextArr aid := fun aid j ht ↦
    AllocUnder.of_child (hTP aid j ht)
  let s1 : PRAMState :=
    { mem := sP.mem
      env := writeRegs s.env [1] ((List.range 1).map sP.env)
      arrEnv := writeRegs s.arrEnv [2] ((List.range 1).map sP.arrEnv)
      scope := s.scope
      nextArr := s.nextArr + 1 }
  have hCall1 : Eval .crew w (.call [.reg 0] [1] [1] [2] prefixSumProg) s s1
      (1 + 1 + WP) (1 + 1 + DP)
      (fun p ↦ (∃ e ∈ [WExpr.reg 0], e.Reads w s.mem s.arrEnv s.env p) ∨ RP p) TP := by
    have h := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [1])
      (retRegs := [1]) (retArrs := [2]) (body := prefixSumProg)
      (by
        intro e he; simp only [List.mem_singleton] at he; subst he
        exact WExpr.fits_reg (by omega))
      hEvalP
    simpa [s1] using h
  have hs1_e0 : s1.env 0 = k := by simp [s1, k]
  have hs1_e1 : s1.env 1 = filterCount P1 k := by
    have he := hPe0
    simp only [hCal0_e0, hCal0_a0, hCal0_mem] at he
    rw [hsumEq k (le_refl k)] at he
    simpa [s1] using he
  have hs1_a0 : s1.arrEnv 0 = src := by simp [s1, src]
  have hs1_a1 : s1.arrEnv 1 = flg := by simp [s1, flg]
  have hs1_a2 : s1.arrEnv 2 = posArr := by simp [s1, posArr]
  have hs1_src : ∀ j, s1.mem src j = s.mem src j := fun j ↦
    Eval.mem_eq_of_not_writes hEvalP (fun ht ↦ hsrcFresh (hTP' src j ht))
  have hs1_flg : ∀ j, s1.mem flg j = s.mem flg j := fun j ↦
    Eval.mem_eq_of_not_writes hEvalP (fun ht ↦ hflgFresh (hTP' flg j ht))
  have hs1_pos : ∀ i ≤ k, s1.mem posArr i = filterCount P1 i := fun i hi ↦ by
    have hm := hPmem i (by simpa [hCal0_e0] using hi)
    simp only [hCal0_a0, hCal0_mem] at hm
    change sP.mem posArr i = _
    rw [hm, hsumEq i hi]
  -- Step 2: reg 5 := k - cnt1 = cnt0
  let s1b := s1.setReg 5 (filterCount P0 k)
  have hEval1b : Eval .crew w (.setReg 5 (.sub (.reg 0) (.reg 1))) s1 s1b 3 3
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_sub (WExpr.fits_reg (by rw [hs1_e0]; omega))
        (WExpr.fits_reg (by rw [hs1_e1]; omega)))
      (by simp [hs1_e0, hs1_e1, hcnt0Eq])
      (by funext p; simp)
  -- Step 3: allocFill outArr of length k
  let outArr : ArrId := s1b.nextArr :: s1b.scope
  have hOutAlloc : AllocUnder s.scope s.nextArr outArr :=
    AllocUnder.mono (Nat.le_succ _) (AllocUnder.self s.scope _)
  have hOutNeSrc : outArr ≠ src := (AllocUnder.ne_of_not hsrcFresh hOutAlloc).symm
  have hOutNeFlg : outArr ≠ flg := (AllocUnder.ne_of_not hflgFresh hOutAlloc).symm
  have hOutNePos : outArr ≠ posArr :=
    (AllocUnder.ne_of_not hPosNotAlloc1 (AllocUnder.self s.scope (s.nextArr + 1))).symm
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 3) (var := 4)
      (lenExpr := .reg 0) (initExpr := .const 0) (s := s1b)
      (WExpr.fits_reg (by simp [s1b, hs1_e0]; omega))
      (fun i hi ↦ by
        have hik : i < k := by simpa [s1b, hs1_e0] using hi
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with
    ⟨mem2, hEval2, _, ho2⟩
  let s2 : PRAMState :=
    { s1b with
      mem := mem2
      arrEnv := Function.update s1b.arrEnv 3 outArr
      nextArr := s1b.nextArr + 1 }
  have hs2_e0 : s2.env 0 = k := by simp [s2, s1b, hs1_e0]
  have hs2_e5 : s2.env 5 = filterCount P0 k := by simp [s2, s1b]
  have hs2_a0 : s2.arrEnv 0 = src := by simp [s2, s1b, hs1_a0]
  have hs2_a1 : s2.arrEnv 1 = flg := by simp [s2, s1b, hs1_a1]
  have hs2_a2 : s2.arrEnv 2 = posArr := by simp [s2, s1b, hs1_a2]
  have hs2_a3 : s2.arrEnv 3 = outArr := by simp [s2]
  have hs2_src : ∀ j, s2.mem src j = s.mem src j := fun j ↦ by
    change mem2 src j = _; rw [ho2 src j (Or.inl hOutNeSrc.symm)]; exact hs1_src j
  have hs2_flg : ∀ j, s2.mem flg j = s.mem flg j := fun j ↦ by
    change mem2 flg j = _; rw [ho2 flg j (Or.inl hOutNeFlg.symm)]; exact hs1_flg j
  have hs2_pos : ∀ i ≤ k, s2.mem posArr i = filterCount P1 i := fun i hi ↦ by
    change mem2 posArr i = _; rw [ho2 posArr i (Or.inl hOutNePos.symm)]; exact hs1_pos i hi
  -- Step 4: parWrite scatter into outArr
  let idxE : WExpr :=
    .ite (.load 1 (.reg 4)) (.add (.reg 5) (.load 2 (.reg 4))) (.sub (.reg 4) (.load 2 (.reg 4)))
  have hidxEval : ∀ i < k,
      idxE.eval w s2.mem s2.arrEnv (Function.update s2.env 4 i) =
        if P1 i then filterCount P0 k + filterCount P1 i else filterCount P0 i := fun i hik ↦ by
    have hsub : i - filterCount P1 i = filterCount P0 i := by have := hAdd i; omega
    simp only [idxE, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
        WordBinOp.eval_add, WordBinOp.eval_sub, Function.update_self,
        Function.update_of_ne (by decide : (5 : ℕ) ≠ 4), hs2_e5, hs2_a1, hs2_a2, hs2_flg,
        hs2_pos i (le_of_lt hik), hsub]
    by_cases h : s.mem flg i = 0
    · simp [P1, h]
    · simp [P1, h]
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 4) (arrReg := 3)
      (countExpr := .reg 0) (condExpr := .const 1)
      (idxExpr := idxE) (valExpr := .load 0 (.reg 4)) (s := s2)
      (WExpr.fits_reg (by rw [hs2_e0]; omega))
      (by
        intro i hi
        have hik : i < k := by simpa [hs2_e0] using hi
        have hiFit : i < 2 ^ w := by omega
        have hposFit : filterCount P1 i < 2 ^ w := by have := filterCount_le P1 i; omega
        have hcnt0Fit : filterCount P0 k < 2 ^ w := by have := filterCount_le P0 k; omega
        have hloadPos : (WExpr.load 2 (.reg 4)).Fits w s2.mem s2.arrEnv (Function.update s2.env 4 i)
          :=
          WExpr.fits_load (WExpr.fits_reg (by simp [hiFit]))
            (by simpa [Function.update_self, hs2_a2, hs2_pos i (le_of_lt hik)] using hposFit)
        have hidxF : idxE.Fits w s2.mem s2.arrEnv (Function.update s2.env 4 i) :=
          WExpr.fits_ite
            (WExpr.fits_load (WExpr.fits_reg (by simp [hiFit]))
              (by simp only [WExpr.eval_reg, Function.update_self, hs2_a1, hs2_flg]
                  have := hflg01 i hik; omega))
            (fun _ ↦ WExpr.fits_add
              (WExpr.fits_reg (by simp [hs2_e5, hcnt0Fit])) hloadPos
              (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                  Function.update_of_ne (by decide : (5 : ℕ) ≠ 4), hs2_e5, hs2_a2,
                  hs2_pos i (le_of_lt hik)]
                  have := filterCount_le P1 i; have := filterCount_le P0 k; omega))
            (fun _ ↦ WExpr.fits_sub (WExpr.fits_reg (by simp [hiFit])) hloadPos)
        exact ⟨hiFit, WExpr.fits_const (by omega), fun _ ↦ ⟨hidxF,
          WExpr.fits_load (WExpr.fits_reg (by simp [hiFit]))
            (by simp only [WExpr.eval_reg, Function.update_self, hs2_a0,
                hs2_src]; exact hsrcFit i hik)⟩⟩)
      (by
        intro i₁ hi₁ i₂ hi₂ _ _ hEq
        have hi₁k : i₁ < k := by simpa [hs2_e0] using hi₁
        have hi₂k : i₂ < k := by simpa [hs2_e0] using hi₂
        rw [hidxEval i₁ hi₁k, hidxEval i₂ hi₂k] at hEq
        by_cases h1 : P1 i₁ = true <;> by_cases h2 : P1 i₂ = true
        · simp only [h1, h2, ite_true] at hEq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := filterCount_lt_of_true hlt h1; omega
          · have := filterCount_lt_of_true hgt h2; omega
        · have h2f : P1 i₂ = false := Bool.eq_false_iff.mpr h2
          simp only [h1, h2f, ite_true, Bool.false_eq_true, ite_false] at hEq
          have hP0₂ : P0 i₂ = true := by rw [hP0eq]; simp [h2f]
          have := filterCount_lt_of_true hi₂k hP0₂; omega
        · have h1f : P1 i₁ = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, h2, ite_true, Bool.false_eq_true, ite_false] at hEq
          have hP0₁ : P0 i₁ = true := by rw [hP0eq]; simp [h1f]
          have := filterCount_lt_of_true hi₁k hP0₁; omega
        · have h1f : P1 i₁ = false := Bool.eq_false_iff.mpr h1
          have h2f : P1 i₂ = false := Bool.eq_false_iff.mpr h2
          simp only [h1f, h2f, Bool.false_eq_true, ite_false] at hEq
          have hP0₁ : P0 i₁ = true := by rw [hP0eq]; simp [h1f]
          have hP0₂ : P0 i₂ = true := by rw [hP0eq]; simp [h2f]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := filterCount_lt_of_true hlt hP0₁; omega
          · have := filterCount_lt_of_true hgt hP0₂; omega) with
    ⟨mem3, hEval3, hw3, _⟩
  let s3 : PRAMState := { s2 with mem := mem3 }
  let s4 : PRAMState := s3.setArr 0 (s3.arrEnv 3)
  have hEval4 : Eval .crew w (.copyArrReg 0 3) s3 s4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 3 s3
  let s5 := s4.setReg 0 (filterCount P0 k)
  have hEval5 : Eval .crew w (.setReg 0 (.reg 5)) s4 s5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_reg (by
        simp [s4, s3, hs2_e5]
        have := filterCount_le P0 k; omega))
      (by simp [s4, s3, hs2_e5]) (by funext p; rfl)
  have hFull := Eval.seq hCall1 (Eval.seq hEval1b
    (Eval.seq hEval2 (Eval.seq hEval3 (Eval.seq hEval4 hEval5))))
  have hs5_a0 : s5.arrEnv 0 = outArr := by
    simp [s5, s4, s3, hs2_a3]
  refine ⟨s5, _, _, _, _, hFull, rfl, by change s.nextArr < s.nextArr + 1 + 1; omega,
    hs5_a0 ▸ hOutAlloc, ?_, ?_, by simp [s5], ?_, ?_, ?_, ?_⟩
  · intro aid j hT
    rcases hT with h1 | h1b | h2 | h3 | h4 | h5
    · exact hTP' aid j h1
    · exact False.elim h1b
    · have h2' : aid = outArr := h2.1; rw [h2']; exact hOutAlloc
    · have h3' : aid = outArr := h3.1.trans hs2_a3; rw [h3']; exact hOutAlloc
    · exact False.elim h4
    · exact False.elim h5
  · intro aid j hR
    rcases hR with h1 | h1b | h2 | h3 | h4 | h5
    · rcases h1 with ⟨e, he, hr⟩ | hrp
      · simp only [List.mem_singleton] at he; subst he; simp at hr
      · rcases hRP aid j hrp with ⟨ha, hj⟩ | hAu
        · right; left; exact ⟨ha, hj⟩
        · right; right; exact AllocUnder.of_child hAu
    · exact False.elim h1b
    · rcases h2 with hr | ⟨_, _, hr⟩
      · simp at hr
      · simp at hr
    · rcases h3 with hr | ⟨i, hi, hc | ⟨_, hri | hv⟩⟩
      · simp at hr
      · simp at hc
      · have hik : i < k := by simpa [hs2_e0] using hi
        rcases hri with hcond | hbr
        · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.eval_reg, Function.update_self,
            hs2_a1] at hcond
          rcases hcond with hf | hEq
          · exact False.elim hf
          · right; left; cases hEq; exact ⟨rfl, hik⟩
        · split_ifs at hbr
          · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
              Function.update_self, hs2_a2] at hbr
            rcases hbr with hf | (hf2 | hEq)
            · exact False.elim hf
            · exact False.elim hf2
            · right; right; cases hEq; exact hPosAlloc
          · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
              Function.update_self, hs2_a2] at hbr
            rcases hbr with hf | (hf2 | hEq)
            · exact False.elim hf
            · exact False.elim hf2
            · right; right; cases hEq; exact hPosAlloc
      · have hik : i < k := by simpa [hs2_e0] using hi
        simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.eval_reg, Function.update_self,
            hs2_a0] at hv
        rcases hv with hf | hEq
        · exact False.elim hf
        · left; cases hEq; exact ⟨rfl, hik⟩
    · exact False.elim h4
    · exact False.elim h5
  · intro p hp
    rcases exists_of_lt_filterCount hp with ⟨i, hik, hPi, hposI, hgetI⟩
    rw [hgetI, hs5_a0]
    change mem3 outArr p = s.mem src i
    have hP1f : P1 i = false := by
      have : s.mem flg i = 0 := of_decide_eq_true hPi
      simp [P1, this]
    have hw := hw3 i (by simpa [hs2_e0] using hik) (by simp)
    rw [hs2_a3, hidxEval i hik] at hw
    simp only [hP1f, Bool.false_eq_true, ite_false, hposI, WExpr.eval_reg, WExpr.eval_load,
        Function.update_self, hs2_a0, hs2_src] at hw
    exact hw
  · intro q hq
    rcases exists_of_lt_filterCount hq with ⟨i, hik, hPi, hposI, hgetI⟩
    rw [hgetI, hs5_a0]
    change mem3 outArr (filterCount P0 k + q) = s.mem src i
    have hw := hw3 i (by simpa [hs2_e0] using hik) (by simp)
    rw [hs2_a3, hidxEval i hik] at hw
    simp only [hPi, ite_true, hposI, WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs2_a0,
        hs2_src] at hw
    exact hw
  · have hL0b : (WExpr.reg 0).eval w s1b.mem s1b.arrEnv s1b.env = k := hs2_e0
    have hL0 : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = k := hs2_e0
    rw [hL0b, hL0]
    simp only [idxE, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop,
        WExpr.cost_ite, hCal0_e0] at hWP ⊢
    have hmax : max 1 k ≤ k + 1 := by omega
    omega
  · simp only [idxE, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop,
      WExpr.cost_ite, hCal0_e0] at hDP ⊢
    omega

/-! ### CREW parallel tournament `argMaxProg` -/

/-- One tournament reduction level for `argMaxProg` (`lvl = reg 3`, `P = reg 2`,
`val = arr 1`, `idx = arr 2`). Updates `idx` before `val` so both compare old values. -/
def argMaxUpStep : PRAMProg :=
  .seq (.setReg 4 (.shl (.const 1) (.reg 3))) <|
  .seq (.setReg 5 (.shl (.const 1) (.add (.reg 3) (.const 1)))) <|
  .seq (.setReg 6 (.shr (.reg 2) (.add (.reg 3) (.const 1)))) <|
  .seq (.parWrite 7 (.reg 6) (.const 1) 2
    (.sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1))
    (.ite
      (.lt
        (.load 1 (.sub (.add (.mul (.reg 7) (.reg 5)) (.reg 4)) (.const 1)))
        (.load 1 (.sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1))))
      (.load 2 (.sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1)))
      (.load 2 (.sub (.add (.mul (.reg 7) (.reg 5)) (.reg 4)) (.const 1))))) <|
  .parWrite 7 (.reg 6) (.const 1) 1
    (.sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1))
    (.ite
      (.lt
        (.load 1 (.sub (.add (.mul (.reg 7) (.reg 5)) (.reg 4)) (.const 1)))
        (.load 1 (.sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1))))
      (.load 1 (.sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1)))
      (.load 1 (.sub (.add (.mul (.reg 7) (.reg 5)) (.reg 4)) (.const 1))))

/-- CREW parallel tournament maximum and argmax witness for a nonempty array `src[0..k-1]`.
Takes `k = env 0` (`1 ≤ k`) and `src = arrEnv 0`.
Returns `env 0 = max_{i<k} src[i]` and `env 1 = argIdx < k` with `src[argIdx] = env 0`. -/
def argMaxProg : PRAMProg :=
  .seq (.call [.reg 0] [] [1, 2] [] ceilLog2Prog) <|
  .seq (.allocFill 1 7 (.reg 2)
    (.ite (.lt (.reg 7) (.reg 0)) (.load 0 (.reg 7)) (.const 0))) <|
  .seq (.allocFill 2 7 (.reg 2)
    (.ite (.lt (.reg 7) (.reg 0)) (.reg 7) (.const 0))) <|
  .seq (.forLoop 3 (.reg 1) argMaxUpStep) <|
  .seq (.setReg 8 (.load 1 (.sub (.reg 2) (.const 1)))) <|
  .seq (.setReg 1 (.load 2 (.sub (.reg 2) (.const 1)))) <|
  .setReg 0 (.reg 8)

private theorem sum_pow_two_desc (L : ℕ) :
    ∑ i ∈ Finset.range L, max 1 (2 ^ (L - 1 - i)) = 2 ^ L - 1 := by
  have hmax : ∀ i ∈ Finset.range L, max 1 (2 ^ (L - 1 - i)) = 2 ^ (L - 1 - i) := fun i _ ↦
    max_eq_right (Nat.one_le_pow _ 2 (by omega))
  rw [Finset.sum_congr rfl hmax]
  clear hmax
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ']
    have hEq : ∑ k ∈ Finset.range L, 2 ^ (L + 1 - 1 - (k + 1)) =
        ∑ k ∈ Finset.range L, 2 ^ (L - 1 - k) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
    rw [hEq, ih, show L + 1 - 1 - 0 = L by omega, pow_succ]
    have := Nat.one_le_pow L 2 (by omega); omega

/-- Exact specification of `argMaxProg` on a CREW PRAM: finds the maximum value and a witness
index `< k` in `O(k)` work and `O(log (k + 2))` depth, writing only to fresh arrays. -/
theorem eval_argMaxProg {w : ℕ} {s : PRAMState}
    (hw : 4 ≤ w)
    (hkPos : 1 ≤ s.env 0)
    (hk : 4 * (s.env 0 + 1) < 2 ^ w)
    (hsrcFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w) :
    ∃ s' W D R T,
      Eval .crew w argMaxProg s s' W D R T ∧
      s'.scope = s.scope ∧
      s.nextArr < s'.nextArr ∧
      (∀ aid j, T (aid, j) → AllocUnder s.scope s.nextArr aid) ∧
      (∀ aid j, R (aid, j) →
        (aid = s.arrEnv 0 ∧ j < s.env 0) ∨ AllocUnder s.scope s.nextArr aid) ∧
      s'.env 1 < s.env 0 ∧
      s'.env 0 = s.mem (s.arrEnv 0) (s'.env 1) ∧
      (∀ i < s.env 0, s.mem (s.arrEnv 0) i ≤ s'.env 0) ∧
      W ≤ 320 * (s.env 0 + 1) ∧
      D ≤ 140 * (Nat.clog 2 (s.env 0) + 1) := by
  set k := s.env 0
  set src := s.arrEnv 0
  set L := Nat.clog 2 k
  set P := 2 ^ L
  set a0 : ℕ → ℕ := fun i ↦ if i < k then s.mem src i else 0
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hPpos : 1 ≤ P := Nat.one_le_pow L 2 (by omega)
  have hkLeP : k ≤ P := Nat.le_pow_clog (by omega) k
  have hP_le : P ≤ 2 * k + 1 := pow_clog_le_two_mul_add_one k
  have hPlt : P < 2 ^ w := by omega
  have hLlt : L < 2 ^ w := lt_trans (Nat.lt_pow_self (by omega : 1 < 2)) hPlt
  have ha0Lt : ∀ i, a0 i < 2 ^ w := fun i ↦ by
    dsimp [a0]; split_ifs with h
    · exact hsrcFit i h
    · omega
  -- Step 1: call ceilLog2Prog
  let sCal0 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hCal0e : sCal0.env 0 = k := rfl
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := sCal0) (by omega)
      (by rw [hCal0e]; omega) with
    ⟨sC, WC, DC, RC, TC, hEvalC, hCmem, _, _, _, hCe0, hCe1, hWC, hDC, hRC, hTC⟩
  let s1 : PRAMState :=
    { mem := sC.mem
      env := writeRegs s.env [1, 2] ((List.range 2).map sC.env)
      arrEnv := writeRegs s.arrEnv [] ((List.range 0).map sC.arrEnv)
      scope := s.scope
      nextArr := s.nextArr + 1 }
  have hCall1 : Eval .crew w (.call [.reg 0] [] [1, 2] [] ceilLog2Prog) s s1
      (1 + 1 + WC) (1 + 1 + DC)
      (fun p ↦ (∃ e ∈ [WExpr.reg 0], e.Reads w s.mem s.arrEnv s.env p) ∨ RC p) TC := by
    have h := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [])
      (retRegs := [1, 2]) (retArrs := []) (body := ceilLog2Prog)
      (by
        intro e he; simp only [List.mem_singleton] at he; subst he
        exact WExpr.fits_reg (by omega))
      hEvalC
    simpa [s1] using h
  have hs1_mem : s1.mem = s.mem := hCmem
  have hs1_arr : s1.arrEnv = s.arrEnv := rfl
  have hs1_e0 : s1.env 0 = k := by simp [s1, List.range_succ, k]
  have hs1_e1 : s1.env 1 = L := by simp [s1, List.range_succ, hCe0, hCal0e, L]
  have hs1_e2 : s1.env 2 = P := by simp [s1, List.range_succ, hCe1, hCal0e, P, L]
  -- Step 2: allocFill valArr (arr 1) of length P
  let valArr : ArrId := (s.nextArr + 1) :: s.scope
  have hValAlloc : AllocUnder s.scope s.nextArr valArr :=
    AllocUnder.mono (Nat.le_succ _) (AllocUnder.self s.scope _)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 1) (var := 7)
      (lenExpr := .reg 2)
      (initExpr := .ite (.lt (.reg 7) (.reg 0)) (.load 0 (.reg 7)) (.const 0)) (s := s1)
      (WExpr.fits_reg (hs1_e2 ▸ hPlt))
      (by
        intro i hi
        have hiP : i < P := by simpa [hs1_e2] using hi
        have hiFit : i < 2 ^ w := lt_trans hiP hPlt
        refine ⟨hiFit, WExpr.fits_ite
          (WExpr.fits_lt (by omega) (WExpr.fits_reg (by simp [hiFit]))
            (WExpr.fits_reg (by simp [hs1_e0]; omega))) ?_ (fun _ ↦ WExpr.fits_const (by omega))⟩
        intro hne
        have hik : i < k := by
          simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, Function.update_self,
              Function.update_of_ne (by decide : (0 : ℕ) ≠ 7), hs1_e0] at hne
          by_contra hn; simp [hn] at hne
        exact WExpr.fits_load (WExpr.fits_reg (by simp [hiFit]))
          (by simpa [hs1_mem, hs1_arr] using hsrcFit i hik)) with
    ⟨mem2, hEval2, hw2, _⟩
  let s2 : PRAMState :=
    { s1 with mem := mem2, arrEnv := Function.update s1.arrEnv 1 valArr, nextArr := s1.nextArr + 1 }
  -- Step 3: allocFill idxArr (arr 2) of length P
  let idxArr : ArrId := (s.nextArr + 2) :: s.scope
  have hIdxAlloc : AllocUnder s.scope s.nextArr idxArr :=
    AllocUnder.mono (by omega) (AllocUnder.self s.scope _)
  have hIdxNeVal : idxArr ≠ valArr := by
    intro hEq; have := congrArg List.head? hEq; simp [idxArr, valArr] at this
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 2) (var := 7)
      (lenExpr := .reg 2) (initExpr := .ite (.lt (.reg 7) (.reg 0)) (.reg 7) (.const 0)) (s := s2)
      (WExpr.fits_reg (by simpa [s2, hs1_e2] using hPlt))
      (by
        intro i hi
        have hiP : i < P := by simpa [s2, hs1_e2] using hi
        have hiFit : i < 2 ^ w := lt_trans hiP hPlt
        exact ⟨hiFit, WExpr.fits_ite
          (WExpr.fits_lt (by omega) (WExpr.fits_reg (by simp [hiFit]))
            (WExpr.fits_reg (by simp [s2, hs1_e0]; omega)))
          (fun _ ↦ WExpr.fits_reg (by simp [hiFit]))
          (fun _ ↦ WExpr.fits_const (by omega))⟩) with
    ⟨mem3, hEval3, hw3, ho3⟩
  let s3 : PRAMState :=
    { s2 with mem := mem3, arrEnv := Function.update s2.arrEnv 2 idxArr, nextArr := s2.nextArr + 1 }
  -- Step 4: Up-sweep tournament for `L` levels
  let Inv (lvl : ℕ) (st : PRAMState) : Prop :=
    lvl ≤ L ∧ st.scope = s.scope ∧ s3.nextArr ≤ st.nextArr ∧
    st.arrEnv 1 = valArr ∧ st.arrEnv 2 = idxArr ∧
    st.env 1 = L ∧ st.env 2 = P ∧
    ∀ t < 2 ^ (L - lvl),
      let r := (t + 1) * 2 ^ lvl - 1
      st.mem idxArr r < k ∧
      (t * 2 ^ lvl < k → st.mem valArr r = a0 (st.mem idxArr r)) ∧
      (k ≤ t * 2 ^ lvl → st.mem valArr r = 0) ∧
      (∀ j ∈ Finset.Ico (t * 2 ^ lvl) ((t + 1) * 2 ^ lvl), a0 j ≤ st.mem valArr r)
  have hInv0 : Inv 0 s3 := by
    refine ⟨Nat.zero_le L, rfl, le_refl _, by simp [s3, s2], by simp [s3],
      by simp [s3, s2, hs1_e1], by simp [s3, s2, hs1_e2], ?_⟩
    intro t ht
    have htP : t < P := by simpa using ht
    have hv : s3.mem valArr t = a0 t := by
      change mem3 valArr t = a0 t
      rw [ho3 valArr t (Or.inl hIdxNeVal.symm)]
      have hw := hw2 t (by simpa [hs1_e2] using htP)
      change mem2 valArr t = a0 t; rw [hw]
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WExpr.eval_ite, WordBinOp.eval_lt, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 7), hs1_e0, hs1_mem, hs1_arr, a0]
      by_cases htk : t < k <;> simp [htk, src]
    have hi : s3.mem idxArr t = if t < k then t else 0 := by
      change mem3 idxArr t = _
      have hw := hw3 t (by simpa [s2, hs1_e2] using htP)
      change mem3 idxArr t = _; rw [hw]
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WExpr.eval_ite,
          WordBinOp.eval_lt, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 7),
          s2, hs1_e0]
      by_cases htk : t < k <;> simp [htk]
    dsimp only
    simp only [pow_zero, mul_one, Nat.add_sub_cancel, hv, hi]
    refine ⟨by split_ifs <;> omega,
      fun htk ↦ by simp [htk],
      fun hkt ↦ by simp [a0, show ¬ t < k by omega],
      fun j hj ↦ by
        rw [Nat.Ico_succ_singleton, Finset.mem_singleton] at hj
        subst hj; exact le_refl _⟩
  have hLoop := Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 3)
    (countExpr := .reg 1) (body := argMaxUpStep) (s := s3)
    (WExpr.fits_reg (by simp [s3, s2, hs1_e1, hLlt])) Inv
    (fun lvl ↦ 20 + 96 * max 1 (2 ^ (L - 1 - lvl))) (fun _ ↦ 120)
    (fun _ p ↦ p.1 = valArr ∨ p.1 = idxArr)
    (fun _ p ↦ p.1 = valArr ∨ p.1 = idxArr) hInv0
    (by
      intro lvl hlvl st ⟨_, hsc, hnx, ha1, ha2, he1, he2, hInv⟩
      have hlvlL : lvl < L := by simpa [s3, s2, hs1_e1] using hlvl
      have hlvlLt : lvl < 2 ^ w := lt_trans hlvlL hLlt
      refine ⟨hlvlLt, ?_⟩
      let st0 := st.setReg 3 lvl
      have hhalfLt : 2 ^ lvl < 2 ^ w := lt_of_le_of_lt (two_pow_le_of_le (Nat.le_of_lt hlvlL)) hPlt
      have hstepLt : 2 ^ (lvl + 1) < 2 ^ w := lt_of_le_of_lt (two_pow_le_of_le hlvlL) hPlt
      have hstepEq : 2 ^ (lvl + 1) = 2 ^ lvl + 2 ^ lvl := by rw [pow_succ]; omega
      have hposL : 1 ≤ 2 ^ lvl := Nat.one_le_pow _ 2 (by omega)
      have hcntEq : P >>> (lvl + 1) = 2 ^ (L - 1 - lvl) := by
        rw [Nat.shiftRight_eq_div_pow]
        have hPeq : P = 2 ^ (L - 1 - lvl) * 2 ^ (lvl + 1) := by
          rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
        rw [hPeq, Nat.mul_div_cancel _ (Nat.pow_pos (by omega : 0 < 2))]
      have hcntLt : 2 ^ (L - 1 - lvl) < 2 ^ w :=
        lt_of_le_of_lt (two_pow_le_of_le (by omega)) hPlt
      let st1 := st0.setReg 4 (2 ^ lvl)
      have hE1 : Eval .crew w (.setReg 4 (.shl (.const 1) (.reg 3))) st0 st1 3 3
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_shl (WExpr.fits_const (by omega)) (WExpr.fits_reg (by simp [st0, hlvlLt]))
            (by simpa [st0, Nat.shiftLeft_eq] using hhalfLt))
          (by simp [st0, Nat.shiftLeft_eq])
          (by funext p; simp)
      let st2 := st1.setReg 5 (2 ^ (lvl + 1))
      have hE2 : Eval .crew w (.setReg 5 (.shl (.const 1) (.add (.reg 3) (.const 1)))) st1 st2 5 5
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_shl (WExpr.fits_const (by omega))
            (WExpr.fits_add (WExpr.fits_reg (by simp [st1, st0, hlvlLt]))
              (WExpr.fits_const (by omega))
              (by simp [st1, st0]; omega))
            (by simpa [st1, st0, Nat.shiftLeft_eq] using hstepLt))
          (by simp [st1, st0, Nat.shiftLeft_eq])
          (by funext p; simp)
      let st3 := st2.setReg 6 (2 ^ (L - 1 - lvl))
      have hE3 : Eval .crew w (.setReg 6 (.shr (.reg 2) (.add (.reg 3) (.const 1)))) st2 st3 5 5
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_shr (WExpr.fits_reg (by simp [st2, st1, st0, he2, hPlt]))
            (WExpr.fits_add (WExpr.fits_reg (by simp [st2, st1, st0, hlvlLt]))
              (WExpr.fits_const (by omega))
              (by simp [st2, st1, st0]; omega)))
          (by simp [st2, st1, st0, he2, hcntEq])
          (by funext p; simp)
      let rIdxE : WExpr := .sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1)
      let lIdxE : WExpr := .sub (.add (.mul (.reg 7) (.reg 5)) (.reg 4)) (.const 1)
      let cmpE : WExpr := .lt (.load 1 lIdxE) (.load 1 rIdxE)
      let newIdxE : WExpr := .ite cmpE (.load 2 rIdxE) (.load 2 lIdxE)
      let newValE : WExpr := .ite cmpE (.load 1 rIdxE) (.load 1 lIdxE)
      have hst3_4 : st3.env 4 = 2 ^ lvl := by simp [st3, st2, st1, st0]
      have hst3_5 : st3.env 5 = 2 ^ (lvl + 1) := by simp [st3, st2, st1, st0]
      have hst3_6 : st3.env 6 = 2 ^ (L - 1 - lvl) := by simp [st3]
      have hst3_a1 : st3.arrEnv 1 = valArr := ha1
      have hst3_a2 : st3.arrEnv 2 = idxArr := ha2
      have hmulB : ∀ t < 2 ^ (L - 1 - lvl), (t + 1) * 2 ^ (lvl + 1) ≤ P := fun t ht ↦ by
        have hPeq : 2 ^ (L - 1 - lvl) * 2 ^ (lvl + 1) = P := by
          rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
        calc (t + 1) * 2 ^ (lvl + 1) ≤ 2 ^ (L - 1 - lvl) * 2 ^ (lvl + 1) :=
              Nat.mul_le_mul_right _ ht
          _ = P := hPeq
      have hLchild : ∀ t < 2 ^ (L - 1 - lvl), 2 * t < 2 ^ (L - lvl) := fun t ht ↦ by
        have hpow : 2 ^ (L - lvl) = 2 * 2 ^ (L - 1 - lvl) := by
          rw [show L - lvl = (L - 1 - lvl) + 1 by omega, pow_succ, mul_comm]
        omega
      have hRchild : ∀ t < 2 ^ (L - 1 - lvl), 2 * t + 1 < 2 ^ (L - lvl) := fun t ht ↦ by
        have hpow : 2 ^ (L - lvl) = 2 * 2 ^ (L - 1 - lvl) := by
          rw [show L - lvl = (L - 1 - lvl) + 1 by omega, pow_succ, mul_comm]
        omega
      have hLposEq : ∀ t, (2 * t + 1) * 2 ^ lvl - 1 = t * 2 ^ (lvl + 1) + 2 ^ lvl - 1 := fun t ↦ by
        rw [hstepEq]; congr 1; ring
      have hRposEq : ∀ t, (2 * t + 1 + 1) * 2 ^ lvl - 1 = (t + 1) * 2 ^ (lvl + 1) - 1 := fun t ↦ by
        rw [hstepEq]; congr 1; ring
      have hValLt : ∀ t < 2 ^ (L - 1 - lvl),
          st.mem valArr (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) < 2 ^ w ∧
          st.mem valArr ((t + 1) * 2 ^ (lvl + 1) - 1) < 2 ^ w ∧
          st.mem idxArr (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) < k ∧
          st.mem idxArr ((t + 1) * 2 ^ (lvl + 1) - 1) < k := fun t ht ↦ by
        have hL := hInv (2 * t) (hLchild t ht)
        have hR := hInv (2 * t + 1) (hRchild t ht)
        dsimp only at hL hR
        rw [hLposEq] at hL; rw [hRposEq] at hR
        refine ⟨?_, ?_, hL.1, hR.1⟩
        · by_cases hc : 2 * t * 2 ^ lvl < k
          · rw [hL.2.1 hc]; exact ha0Lt _
          · rw [hL.2.2.1 (by omega)]; omega
        · by_cases hc : (2 * t + 1) * 2 ^ lvl < k
          · rw [hR.2.1 hc]; exact ha0Lt _
          · rw [hR.2.2.1 (by omega)]; omega
      -- Step 4a: parWrite idxArr
      rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 7) (arrReg := 2)
          (countExpr := .reg 6) (condExpr := .const 1) (idxExpr := rIdxE) (valExpr := newIdxE)
          (s := st3) (WExpr.fits_reg (by rw [hst3_6]; exact hcntLt))
          (by
            intro t ht
            have htD : t < 2 ^ (L - 1 - lvl) := by simpa [hst3_6] using ht
            have htLt : t < 2 ^ w := lt_trans htD hcntLt
            have hmb := hmulB t htD
            have hmulEx : (t + 1) * 2 ^ (lvl + 1) = t * 2 ^ (lvl + 1) + 2 ^ (lvl + 1) := by
              rw [add_mul, one_mul]
            have hvl := hValLt t htD
            have hrF : rIdxE.Fits w st3.mem st3.arrEnv (Function.update st3.env 7 t) :=
              WExpr.fits_sub (WExpr.fits_mul
                (WExpr.fits_add (WExpr.fits_reg (by simp [htLt])) (WExpr.fits_const (by omega))
                  (by simp; omega))
                (WExpr.fits_reg (by simp [hst3_5, hstepLt]))
                (by simp [hst3_5]; omega))
                (WExpr.fits_const (by omega))
            have hlF : lIdxE.Fits w st3.mem st3.arrEnv (Function.update st3.env 7 t) :=
              WExpr.fits_sub (WExpr.fits_add
                (WExpr.fits_mul (WExpr.fits_reg (by simp [htLt]))
                  (WExpr.fits_reg (by simp [hst3_5, hstepLt]))
                  (by simp [hst3_5]; omega))
                (WExpr.fits_reg (by simp [hst3_4, hhalfLt]))
                (by simp [hst3_4, hst3_5]; omega))
                (WExpr.fits_const (by omega))
            have hcmpF : cmpE.Fits w st3.mem st3.arrEnv (Function.update st3.env 7 t) :=
              WExpr.fits_lt (by omega)
                (WExpr.fits_load hlF (by
                  simp only [lIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                      WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                      Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
                      Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst3_4, hst3_5, hst3_a1]
                  exact hvl.1))
                (WExpr.fits_load hrF (by
                  simp only [rIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                      WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                      Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst3_5,
                      hst3_a1]
                  exact hvl.2.1))
            refine ⟨htLt, WExpr.fits_const (by omega), fun _ ↦ ⟨hrF, WExpr.fits_ite hcmpF
              (fun _ ↦ WExpr.fits_load hrF (by
                simp only [rIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                    WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                    Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst3_5,
                    hst3_a2]
                change st.mem idxArr _ < 2 ^ w
                have := hvl.2.2.2; omega))
              (fun _ ↦ WExpr.fits_load hlF (by
                simp only [lIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                    WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                    Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
                    Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst3_4, hst3_5, hst3_a2]
                change st.mem idxArr _ < 2 ^ w
                have := hvl.2.2.1; omega))⟩⟩)
          (by
            intro t₁ _ t₂ _ _ _ hEq
            simp only [rIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self,
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst3_5] at hEq
            have hpos : 0 < 2 ^ (lvl + 1) := Nat.pow_pos (by omega : 0 < 2)
            have h1pos : 1 ≤ (t₁ + 1) * 2 ^ (lvl + 1) := Nat.mul_pos (Nat.succ_pos t₁) hpos
            have h2pos : 1 ≤ (t₂ + 1) * 2 ^ (lvl + 1) := Nat.mul_pos (Nat.succ_pos t₂) hpos
            have := Nat.eq_of_mul_eq_mul_right hpos (by omega : (t₁ + 1) * 2 ^ (lvl + 1) =
              (t₂ + 1) * 2 ^ (lvl + 1))
            omega) with
        ⟨mem4, hE4, hw4, ho4⟩
      let st4 : PRAMState := { st3 with mem := mem4 }
      have hst4_val : ∀ i, st4.mem valArr i = st.mem valArr i := fun i ↦
        ho4 valArr i (Or.inl (by rw [hst3_a2]; exact hIdxNeVal.symm))
      -- Step 4b: parWrite valArr
      rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 7) (arrReg := 1)
          (countExpr := .reg 6) (condExpr := .const 1) (idxExpr := rIdxE) (valExpr := newValE)
          (s := st4) (WExpr.fits_reg (by rw [show st4.env 6 =
            2 ^ (L - 1 - lvl) from hst3_6]; exact hcntLt))
          (by
            intro t ht
            have htD : t < 2 ^ (L - 1 - lvl) := by simpa [st4, hst3_6] using ht
            have htLt : t < 2 ^ w := lt_trans htD hcntLt
            have hmb := hmulB t htD
            have hmulEx : (t + 1) * 2 ^ (lvl + 1) = t * 2 ^ (lvl + 1) + 2 ^ (lvl + 1) := by
              rw [add_mul, one_mul]
            have hvl := hValLt t htD
            have hst4_4 : st4.env 4 = 2 ^ lvl := hst3_4
            have hst4_5 : st4.env 5 = 2 ^ (lvl + 1) := hst3_5
            have hst4_a1 : st4.arrEnv 1 = valArr := hst3_a1
            have hrF : rIdxE.Fits w st4.mem st4.arrEnv (Function.update st4.env 7 t) :=
              WExpr.fits_sub (WExpr.fits_mul
                (WExpr.fits_add (WExpr.fits_reg (by simp [htLt])) (WExpr.fits_const (by omega))
                  (by simp; omega))
                (WExpr.fits_reg (by simp [hst4_5, hstepLt]))
                (by simp [hst4_5]; omega))
                (WExpr.fits_const (by omega))
            have hlF : lIdxE.Fits w st4.mem st4.arrEnv (Function.update st4.env 7 t) :=
              WExpr.fits_sub (WExpr.fits_add
                (WExpr.fits_mul (WExpr.fits_reg (by simp [htLt]))
                  (WExpr.fits_reg (by simp [hst4_5, hstepLt]))
                  (by simp [hst4_5]; omega))
                (WExpr.fits_reg (by simp [hst4_4, hhalfLt]))
                (by simp [hst4_4, hst4_5]; omega))
                (WExpr.fits_const (by omega))
            have hlLoad : (WExpr.load 1 lIdxE).Fits w st4.mem st4.arrEnv
                (Function.update st4.env 7 t) :=
              WExpr.fits_load hlF (by
                simp only [lIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                    WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                    Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
                    Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst4_4, hst4_5, hst4_a1,
                    hst4_val]
                exact hvl.1)
            have hrLoad : (WExpr.load 1 rIdxE).Fits w st4.mem st4.arrEnv
                (Function.update st4.env 7 t) :=
              WExpr.fits_load hrF (by
                simp only [rIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                    WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                    Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst4_5,
                    hst4_a1, hst4_val]
                exact hvl.2.1)
            exact ⟨htLt, WExpr.fits_const (by omega), fun _ ↦
              ⟨hrF, WExpr.fits_ite (WExpr.fits_lt (by omega) hlLoad hrLoad)
                (fun _ ↦ hrLoad) (fun _ ↦ hlLoad)⟩⟩)
          (by
            intro t₁ _ t₂ _ _ _ hEq
            have hst4_5 : st4.env 5 = 2 ^ (lvl + 1) := hst3_5
            simp only [rIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self,
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst4_5] at hEq
            have hpos : 0 < 2 ^ (lvl + 1) := Nat.pow_pos (by omega : 0 < 2)
            have h1pos : 1 ≤ (t₁ + 1) * 2 ^ (lvl + 1) := Nat.mul_pos (Nat.succ_pos t₁) hpos
            have h2pos : 1 ≤ (t₂ + 1) * 2 ^ (lvl + 1) := Nat.mul_pos (Nat.succ_pos t₂) hpos
            have := Nat.eq_of_mul_eq_mul_right hpos (by omega : (t₁ + 1) * 2 ^ (lvl + 1) =
              (t₂ + 1) * 2 ^ (lvl + 1))
            omega) with
        ⟨mem5, hE5, hw5, ho5⟩
      let st5 : PRAMState := { st4 with mem := mem5 }
      have hInvNext : Inv (lvl + 1) st5 := by
        refine ⟨hlvlL, hsc, hnx, ha1, ha2,
          by simp [st5, st4, st3, st2, st1, st0, he1],
          by simp [st5, st4, st3, st2, st1, st0, he2], ?_⟩
        intro t ht
        have htD : t < 2 ^ (L - 1 - lvl) := by
          simpa [show L - (lvl + 1) = L - 1 - lvl by omega] using ht
        have hL := hInv (2 * t) (hLchild t htD)
        have hR := hInv (2 * t + 1) (hRchild t htD)
        dsimp only at hL hR
        rw [hLposEq] at hL; rw [hRposEq] at hR
        set li := t * 2 ^ (lvl + 1) + 2 ^ lvl - 1
        set ri := (t + 1) * 2 ^ (lvl + 1) - 1
        have hwIdx := hw4 t (by simpa [hst3_6] using htD) (by simp)
        have hwVal := hw5 t (by simpa [st4, hst3_6] using htD) (by simp)
        have hst4_4 : st4.env 4 = 2 ^ lvl := hst3_4
        have hst4_5 : st4.env 5 = 2 ^ (lvl + 1) := hst3_5
        have hst4_a1 : st4.arrEnv 1 = valArr := hst3_a1
        simp only [rIdxE, lIdxE, newIdxE, cmpE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
            WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_sub, WordBinOp.eval_add,
            WordBinOp.eval_mul, WordBinOp.eval_lt, Function.update_self,
            Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
            Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst3_4, hst3_5, hst3_a1,
            hst3_a2] at hwIdx
        simp only [rIdxE, lIdxE, newValE, cmpE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
            WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_sub, WordBinOp.eval_add,
            WordBinOp.eval_mul, WordBinOp.eval_lt, Function.update_self,
            Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
            Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst4_4, hst4_5, hst4_a1,
            hst4_val] at hwVal
        have hidx5 : st5.mem idxArr ri =
            if st.mem valArr li < st.mem valArr ri then
              st.mem idxArr ri else st.mem idxArr li := by
          change mem5 idxArr ri = _
          rw [ho5 idxArr ri (Or.inl (by rw [hst4_a1]; exact hIdxNeVal))]
          change mem4 idxArr ri = _
          rw [hwIdx]
          change (if (if st.mem valArr _ < st.mem valArr _ then 1 else 0) ≠ 0 then
            st.mem idxArr _ else st.mem idxArr _) = _
          by_cases hlt : st.mem valArr li < st.mem valArr ri <;> simp [hlt, li, ri]
        have hval5 : st5.mem valArr ri =
            if st.mem valArr li < st.mem valArr ri then
              st.mem valArr ri else st.mem valArr li := by
          change mem5 valArr ri = _
          rw [hwVal]
          by_cases hlt : st.mem valArr li < st.mem valArr ri <;> simp [hlt, li, ri]
        have hRangeL : 2 * t * 2 ^ lvl = t * 2 ^ (lvl + 1) := by rw [hstepEq]; ring
        have hRangeM : (2 * t + 1) * 2 ^ lvl = t * 2 ^ (lvl + 1) + 2 ^ lvl := by
          rw [hstepEq]; ring
        have hRangeR : (2 * t + 1 + 1) * 2 ^ lvl = (t + 1) * 2 ^ (lvl + 1) := by
          rw [hstepEq]; ring
        dsimp only
        rw [hidx5, hval5]
        refine ⟨by
          split_ifs
          · exact hR.1
          · exact hL.1, ?_, ?_, ?_⟩
        · intro htk
          split_ifs with hlt
          · have hRk : (2 * t + 1) * 2 ^ lvl < k := by
              by_contra hge
              have hr0 := hR.2.2.1 (by omega)
              omega
            exact hR.2.1 hRk
          · exact hL.2.1 (by omega)
        · intro hkt
          have hl0 := hL.2.2.1 (by omega)
          have hr0 := hR.2.2.1 (by omega)
          simp [hl0, hr0]
        · intro j hj
          rw [Finset.mem_Ico] at hj
          by_cases hjm : j < (2 * t + 1) * 2 ^ lvl
          · have hjL := hL.2.2.2 j (Finset.mem_Ico.mpr ⟨by omega, hjm⟩)
            split_ifs with hlt <;> omega
          · have hjR := hR.2.2.2 j (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            split_ifs with hlt <;> omega
      have hcnt3 : (WExpr.reg 6).eval w st3.mem st3.arrEnv st3.env = 2 ^ (L - 1 - lvl) := hst3_6
      have hcnt4 : (WExpr.reg 6).eval w st4.mem st4.arrEnv st4.env = 2 ^ (L - 1 - lvl) := hst3_6
      refine ⟨st5, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 hE5))),
        hInvNext,
        by
          rw [hcnt3, hcnt4]
          simp only [newIdxE, newValE, cmpE, rIdxE, lIdxE, WExpr.cost_const, WExpr.cost_reg,
              WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite]
          omega,
        by
          simp only [newIdxE, newValE, cmpE, rIdxE, lIdxE, WExpr.cost_const, WExpr.cost_reg,
              WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite]
          omega, ?_, ?_⟩
      · intro p hp
        rcases hp with h | h | h | h | h
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · rcases h with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩
          · simp at hr
          · simp at hc
          · simp [rIdxE] at hi
          · rcases hv with hcmp | hite
            · simp only [cmpE, lIdxE, rIdxE, WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load,
                WExpr.reads_binop, hst3_a1] at hcmp
              rcases hcmp with (hf | hEq) | (hf | hEq)
              · simp at hf
              · left; rw [hEq]
              · simp at hf
              · left; rw [hEq]
            · split_ifs at hite
              · simp only [rIdxE, WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load,
                  WExpr.reads_binop, hst3_a2] at hite
                rcases hite with hf | hEq
                · simp at hf
                · right; rw [hEq]
              · simp only [lIdxE, WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load,
                  WExpr.reads_binop, hst3_a2] at hite
                rcases hite with hf | hEq
                · simp at hf
                · right; rw [hEq]
        · rcases h with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩
          · simp at hr
          · simp at hc
          · simp [rIdxE] at hi
          · have hst4_a1 : st4.arrEnv 1 = valArr := hst3_a1
            rcases hv with hcmp | hite
            · simp only [cmpE, lIdxE, rIdxE, WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load,
                WExpr.reads_binop, hst4_a1] at hcmp
              rcases hcmp with (hf | hEq) | (hf | hEq)
              · simp at hf
              · left; rw [hEq]
              · simp at hf
              · left; rw [hEq]
            · split_ifs at hite
              · simp only [rIdxE, WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load,
                  WExpr.reads_binop, hst4_a1] at hite
                rcases hite with hf | hEq
                · simp at hf
                · left; rw [hEq]
              · simp only [lIdxE, WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load,
                  WExpr.reads_binop, hst4_a1] at hite
                rcases hite with hf | hEq
                · simp at hf
                · left; rw [hEq]
      · intro p hp
        rcases hp with h | h | h | h | h
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · right; exact h.1.trans hst3_a2
        · left; exact h.1.trans hst3_a1)
  rcases hLoop with ⟨s4, Wl, Dl, Rl, Tl, hEvalLoop,
    ⟨_, hsc4, hnx4, ha14, ha24, _, he24, hEnd⟩, hWl, hDl, hRl, hTl⟩
  have hs3_e1 : (WExpr.reg 1).eval w s3.mem s3.arrEnv s3.env = L := by
    simp [s3, s2, hs1_e1]
  simp only [hs3_e1] at hEnd hWl hDl hRl hTl
  have hRoot := hEnd 0 (by simp)
  simp only [Nat.zero_add, one_mul, zero_mul] at hRoot
  rcases hRoot with ⟨hIdxLtK, hValEq, _, hMaxGe⟩
  have hValEq' : s4.mem valArr (P - 1) = s.mem src (s4.mem idxArr (P - 1)) := by
    have := hValEq (by omega)
    simpa [a0, hIdxLtK] using this
  -- Step 5: extract reg 8 := val[P-1], reg 1 := idx[P-1], reg 0 := reg 8
  let s5 := s4.setReg 8 (s4.mem valArr (P - 1))
  have hEval5 : Eval .crew w (.setReg 8 (.load 1 (.sub (.reg 2) (.const 1)))) s4 s5 4 4
      (fun p ↦ p = (valArr, P - 1)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_sub (WExpr.fits_reg (he24 ▸ hPlt)) (WExpr.fits_const (by omega)))
        (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub, ha14,
            he24, hValEq']
            exact hsrcFit _ hIdxLtK))
      (by simp [ha14, he24])
      (by funext p; simp [ha14, he24])
  let s6 := s5.setReg 1 (s4.mem idxArr (P - 1))
  have hs5_e2 : s5.env 2 = P := by simp [s5, he24]
  have hs5_a2 : s5.arrEnv 2 = idxArr := by simp [s5, ha24]
  have hs5_mem : s5.mem = s4.mem := rfl
  have hIdxLtW : s4.mem idxArr (P - 1) < 2 ^ w := lt_trans hIdxLtK (by omega)
  have hEval6 : Eval .crew w (.setReg 1 (.load 2 (.sub (.reg 2) (.const 1)))) s5 s6 4 4
      (fun p ↦ p = (idxArr, P - 1)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load
        (WExpr.fits_sub (WExpr.fits_reg (hs5_e2 ▸ hPlt))
          (WExpr.fits_const (by omega)))
        (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub,
            hs5_a2, hs5_e2, hs5_mem]
            exact hIdxLtW))
      (by simp [hs5_a2, hs5_e2, hs5_mem])
      (by funext p; simp [hs5_a2, hs5_e2])
  let s7 := s6.setReg 0 (s4.mem valArr (P - 1))
  have hEval7 : Eval .crew w (.setReg 0 (.reg 8)) s6 s7 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_reg (by
        have h8 : s6.env 8 = s4.mem valArr (P - 1) := by simp [s6, s5]
        rw [h8, hValEq']
        exact hsrcFit _ hIdxLtK))
      (by simp [s6, s5]) (by funext p; rfl)
  have hFull := Eval.seq hCall1 (Eval.seq hEval2 (Eval.seq hEval3
    (Eval.seq hEvalLoop (Eval.seq hEval5 (Eval.seq hEval6 hEval7)))))
  have hWlBound : Wl ≤ 2 + 20 * L + 96 * P := by
    simp only [WExpr.cost_reg] at hWl
    have hsum1 : ∑ x ∈ Finset.range L, (20 + 96 * max 1 (2 ^ (L - 1 - x))) =
        20 * L + 96 * (P - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range,
        mul_comm, ← Finset.mul_sum, sum_pow_two_desc]
    rw [hsum1] at hWl; omega
  have hDlBound : Dl ≤ 2 + 120 * L := by
    rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at hDl
    simp at hDl; omega
  have hLleP : L ≤ P := Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 2))
  refine ⟨s7, _, _, _, _, hFull, hsc4,
    by have : s3.nextArr = s.nextArr + 3 := rfl; change s.nextArr < s4.nextArr; omega,
    ?_, ?_,
    by simpa [s7, s6] using hIdxLtK,
    by simpa [s7, s6] using hValEq',
    fun i hi ↦ by
      have hm := hMaxGe i (Finset.mem_Ico.mpr ⟨Nat.zero_le i, lt_of_lt_of_le hi hkLeP⟩)
      simpa [s7, a0, hi] using hm,
    ?_, ?_⟩
  · intro aid j hT
    rcases hT with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact False.elim (hTC (aid, j) h1)
    · have h2' : aid = valArr := h2.1; rw [h2']; exact hValAlloc
    · have h3' : aid = idxArr := h3.1; rw [h3']; exact hIdxAlloc
    · rcases hTl (aid, j) h4 with ⟨_, _, hEq | hEq⟩
      · have h' : aid = valArr := hEq; rw [h']; exact hValAlloc
      · have h' : aid = idxArr := hEq; rw [h']; exact hIdxAlloc
    · exact False.elim h5
    · exact False.elim h6
    · exact False.elim h7
  · intro aid j hR
    rcases hR with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · rcases h1 with ⟨e, he, hr⟩ | hrc
      · simp only [List.mem_singleton] at he; subst he; simp at hr
      · exact False.elim (hRC (aid, j) hrc)
    · rcases h2 with hr | ⟨i, _, hri⟩
      · simp at hr
      · rcases hri with hl | hite
        · simp at hl
        · simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, Function.update_self,
            Function.update_of_ne (by decide : (0 : ℕ) ≠ 7), hs1_e0] at hite
          by_cases hik : i < k
          · simp only [hik, ite_true, ne_eq, one_ne_zero, not_false_eq_true, WExpr.reads_const,
              WExpr.reads_reg, WExpr.reads_load, WExpr.eval_reg, Function.update_self,
              hs1_arr] at hite
            rcases hite with hf | hEq
            · exact False.elim hf
            · left; cases hEq; exact ⟨rfl, hik⟩
          · simp [hik] at hite
    · rcases h3 with hr | ⟨_, _, hri⟩
      · simp at hr
      · rcases hri with hl | hite
        · simp at hl
        · split_ifs at hite <;> simp at hite
    · rcases hRl (aid, j) h4 with hr | ⟨_, _, hEq | hEq⟩
      · simp at hr
      · right; have h' : aid = valArr := hEq; rw [h']; exact hValAlloc
      · right; have h' : aid = idxArr := hEq; rw [h']; exact hIdxAlloc
    · right; cases h5; exact hValAlloc
    · right; cases h6; exact hIdxAlloc
    · exact False.elim h7
  · have hL2a : (WExpr.reg 2).eval w s1.mem s1.arrEnv s1.env = P := hs1_e2
    have hL2b : (WExpr.reg 2).eval w s2.mem s2.arrEnv s2.env = P := hs1_e2
    rw [hL2a, hL2b]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
        hCal0e] at hWC ⊢
    rw [max_eq_right hPpos]
    omega
  · simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
      hCal0e] at hDC ⊢
    omega

end Papers.arxiv_2608_08296
