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

public import Papers.arxiv_2608_08296.PRAMUtil
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# CREW PRAM Parallel Prefix Sums (Blelloch Up-Sweep / Down-Sweep)

This module implements and verifies Blelloch's CREW parallel exclusive prefix sum (`main.tex`
L205–206, citing JaJa 1992) in `O(k)` work and `O(log (k + 2))` depth.

## Main definitions

- `prefixSumProg`: uniform CREW PRAM program computing exclusive prefix sums of an array of
  length `k` and its total sum.

## Main results

- `eval_prefixSumProg`: exact correctness, allocator isolation, `O(k)` work, and `O(log k)` depth.
-/

public section

namespace Papers.arxiv_2608_08296

private theorem sum_pow_two_range (L : ℕ) :
    ∑ i ∈ Finset.range L, 2 ^ (L - 1 - i) = 2 ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ']
    have hEq : ∑ k ∈ Finset.range L, 2 ^ (L + 1 - 1 - (k + 1)) =
        ∑ k ∈ Finset.range L, 2 ^ (L - 1 - k) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
    rw [hEq, ih]
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
    have hsub : L + 1 - 1 - 0 = L := by omega
    rw [hsub, pow_succ]; omega

private theorem sum_max_one_pow_two_range (L : ℕ) :
    ∑ i ∈ Finset.range L, max 1 (2 ^ (L - 1 - i)) = 2 ^ L - 1 := by
  have h : ∀ i ∈ Finset.range L, max 1 (2 ^ (L - 1 - i)) = 2 ^ (L - 1 - i) := fun i _ ↦
    max_eq_right (Nat.one_le_pow _ 2 (by omega))
  rw [Finset.sum_congr rfl h, sum_pow_two_range]

private theorem sum_pow_two_asc (L : ℕ) :
    ∑ i ∈ Finset.range L, max 1 (2 ^ i) = 2 ^ L - 1 := by
  have hmax : ∀ x ∈ Finset.range L, max 1 (2 ^ x) = 2 ^ x := fun x _ ↦
    max_eq_right (Nat.one_le_pow x 2 (by omega))
  rw [Finset.sum_congr rfl hmax]
  clear hmax
  induction L with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, ihm, pow_succ]
    have := Nat.one_le_pow m 2 (by omega); omega

/-- Up-sweep body for Blelloch prefix sum (`lvl = reg 3`, `P = reg 2`, work array = `arr 1`). -/
def prefixUpStep : PRAMProg :=
  .seq (.setReg 4 (.shl (.const 1) (.reg 3))) <|
  .seq (.setReg 5 (.shl (.const 1) (.add (.reg 3) (.const 1)))) <|
  .seq (.setReg 6 (.shr (.reg 2) (.add (.reg 3) (.const 1)))) <|
  .parWrite 7 (.reg 6) (.const 1) 1
    (.sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1))
    (.add
      (.load 1 (.sub (.add (.mul (.reg 7) (.reg 5)) (.reg 4)) (.const 1)))
      (.load 1 (.sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1))))

/-- Down-sweep body for Blelloch prefix sum (`d = reg 3`, `L = reg 1`, `P = reg 2`,
work array = `arr 1`). -/
def prefixDownStep : PRAMProg :=
  .seq (.setReg 8 (.sub (.sub (.reg 1) (.const 1)) (.reg 3))) <|
  .seq (.setReg 4 (.shl (.const 1) (.reg 8))) <|
  .seq (.setReg 5 (.shl (.const 1) (.add (.reg 8) (.const 1)))) <|
  .seq (.setReg 6 (.shr (.reg 2) (.add (.reg 8) (.const 1)))) <|
  .seq (.allocFill 2 7 (.reg 6)
    (.load 1 (.sub (.add (.mul (.reg 7) (.reg 5)) (.reg 4)) (.const 1)))) <|
  .seq (.parWrite 7 (.reg 6) (.const 1) 1
    (.sub (.add (.mul (.reg 7) (.reg 5)) (.reg 4)) (.const 1))
    (.load 1 (.sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1)))) <|
  .parWrite 7 (.reg 6) (.const 1) 1
    (.sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1))
    (.add (.load 2 (.reg 7))
      (.load 1 (.sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1))))

/-- Blelloch's CREW exclusive prefix sum program (`main.tex` L205–206, JaJa 1992).
Takes length `k = env 0` and input array `src = arrEnv 0`.
Returns `env 0 = ∑ i < k, src[i]` and fresh output array `arrEnv 0` of length `k + 1` with
`out[i] = ∑ j < i, src[j]` for every `i ≤ k`. -/
def prefixSumProg : PRAMProg :=
  .seq (.call [.reg 0] [] [1, 2] [] ceilLog2Prog) <|
  .seq (.allocFill 1 7 (.reg 2)
    (.ite (.lt (.reg 7) (.reg 0)) (.load 0 (.reg 7)) (.const 0))) <|
  .seq (.forLoop 3 (.reg 1) prefixUpStep) <|
  .seq (.setReg 9 (.load 1 (.sub (.reg 2) (.const 1)))) <|
  .seq (.parWrite 7 (.const 1) (.const 1) 1 (.sub (.reg 2) (.const 1)) (.const 0)) <|
  .seq (.forLoop 3 (.reg 1) prefixDownStep) <|
  .seq (.allocFill 0 7 (.add (.reg 0) (.const 1))
    (.ite (.lt (.reg 7) (.reg 0)) (.load 1 (.reg 7)) (.reg 9))) <|
  .setReg 0 (.reg 9)

private def upLevel (lvl i : ℕ) : ℕ :=
  match lvl with
  | 0 => 0
  | l + 1 => if 2 ^ (l + 1) ∣ i + 1 then l + 1 else upLevel l i

private theorem pow_upLevel_dvd (lvl i : ℕ) : 2 ^ upLevel lvl i ∣ i + 1 := by
  induction lvl with
  | zero => simp [upLevel]
  | succ l ih => unfold upLevel; split_ifs with h <;> assumption

private theorem upLevel_eq_of_dvd {l i : ℕ} (h : 2 ^ l ∣ i + 1) : upLevel l i = l := by
  cases l with
  | zero => rfl
  | succ l => simp [upLevel, h]

private theorem upLevel_succ_of_not_dvd {l i : ℕ} (h : ¬ 2 ^ (l + 1) ∣ i + 1) :
    upLevel (l + 1) i = upLevel l i := by
  simp [upLevel, h]

private theorem upLevel_exact {L lvl i : ℕ} (hlvl : lvl ≤ L)
    (hdvd : 2 ^ lvl ∣ i + 1) (hndvd : ¬ 2 ^ (lvl + 1) ∣ i + 1) :
    upLevel L i = lvl := by
  have hge : ∀ l ≥ lvl, lvl ≤ upLevel l i := by
    intro l hl
    induction l with
    | zero =>
      have h0 : lvl = 0 := by omega
      subst h0
      exact le_refl 0
    | succ l ih =>
      unfold upLevel
      split_ifs with hd
      · omega
      · by_cases hEq : lvl = l + 1
        · exact absurd (hEq ▸ hdvd) hd
        · exact ih (by omega)
  have hle : upLevel L i ≤ lvl := by
    by_contra hgt
    exact hndvd (dvd_trans (pow_dvd_pow 2 (by omega : lvl + 1 ≤ upLevel L i)) (pow_upLevel_dvd L i))
  have := hge L hlvl
  omega

/-- Exact specification of `prefixSumProg` on a CREW PRAM: computes all `k + 1` exclusive prefix
sums `out[i] = ∑ j < i, src[j]` (`i ≤ k`) and total sum `env 0 = ∑ j < k, src[j]`, writing ONLY
to freshly allocated arrays, with work `≤ 360 * (k + 1)` and depth `≤ 160 * (Nat.clog 2 k + 1)`. -/
theorem eval_prefixSumProg {w : ℕ} {s : PRAMState}
    (hw : 4 ≤ w)
    (hk : 4 * (s.env 0 + 1) < 2 ^ w)
    (hsum : ∑ i ∈ Finset.range (s.env 0), s.mem (s.arrEnv 0) i < 2 ^ w) :
    ∃ s' W D R T,
      Eval .crew w prefixSumProg s s' W D R T ∧
      s'.scope = s.scope ∧
      s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, T (aid, j) → AllocUnder s.scope s.nextArr aid) ∧
      (∀ aid j, R (aid, j) →
        (aid = s.arrEnv 0 ∧ j < s.env 0) ∨ AllocUnder s.scope s.nextArr aid) ∧
      s'.env 0 = ∑ i ∈ Finset.range (s.env 0), s.mem (s.arrEnv 0) i ∧
      (∀ i ≤ s.env 0,
        s'.mem (s'.arrEnv 0) i = ∑ j ∈ Finset.range i, s.mem (s.arrEnv 0) j) ∧
      W ≤ 360 * (s.env 0 + 1) ∧
      D ≤ 160 * (Nat.clog 2 (s.env 0) + 1) := by
  set k := s.env 0
  set src := s.arrEnv 0
  set L := Nat.clog 2 k
  set P := 2 ^ L
  set a0 : ℕ → ℕ := fun i ↦ if i < k then s.mem src i else 0
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hPpos : 1 ≤ P := Nat.one_le_pow L 2 (by omega)
  have hkLeP : k ≤ P := Nat.le_pow_clog (by omega : 1 < 2) k
  have hP_le : P ≤ 2 * k + 1 := pow_clog_le_two_mul_add_one k
  have hPlt : P < 2 ^ w := by omega
  have hLlt : L < 2 ^ w := lt_trans (Nat.lt_pow_self (by omega : 1 < 2)) hPlt
  have hSumP : ∑ i ∈ Finset.range P, a0 i = ∑ i ∈ Finset.range k, s.mem src i := by
    have h1 : ∑ i ∈ Finset.range P, a0 i =
        ∑ i ∈ Finset.range k, a0 i + ∑ i ∈ Finset.Ico k P, a0 i := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive a0 (Nat.zero_le k) hkLeP).symm
    have h2 : ∑ i ∈ Finset.Ico k P, a0 i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [a0, Nat.not_lt.mpr (Finset.mem_Ico.mp hi).1]
    have h3 : ∑ i ∈ Finset.range k, a0 i = ∑ i ∈ Finset.range k, s.mem src i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [a0, Finset.mem_range.mp hi]
    rw [h1, h2, add_zero, h3]
  have hSubSumLt : ∀ a b, a ≤ b → b ≤ P → ∑ j ∈ Finset.Ico a b, a0 j < 2 ^ w := by
    intro a b hab hbP
    have hsub : Finset.Ico a b ⊆ Finset.range P := fun x hx ↦ by
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    calc ∑ j ∈ Finset.Ico a b, a0 j
        ≤ ∑ j ∈ Finset.range P, a0 j := Finset.sum_le_sum_of_subset hsub
      _ = ∑ j ∈ Finset.range k, s.mem src j := hSumP
      _ < 2 ^ w := hsum
  have hElemLt : ∀ i < k, s.mem src i < 2 ^ w := fun i hi ↦
    lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)) hsum
  -- Step 1: call ceilLog2Prog
  let sCal0 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv (([] : List ℕ).getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hCal0e : sCal0.env 0 = k := by simp [sCal0, k]
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := sCal0) (by omega)
      (by rw [hCal0e]; omega) with
    ⟨sC, WC, DC, RC, TC, hEvalC, hCmem, _, _, _, hCe0, hCe1, hWC, hDC, hRC, hTC⟩
  rw [hCal0e] at hCe0 hCe1 hWC hDC
  let s1 : PRAMState :=
    { s with
      mem := sC.mem
      env := writeRegs s.env [1, 2] ((List.range 2).map sC.env)
      arrEnv := writeRegs s.arrEnv [] ((List.range 0).map sC.arrEnv)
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
  have hs1_e1 : s1.env 1 = L := by simp [s1, List.range_succ, hCe0, L]
  have hs1_e2 : s1.env 2 = P := by simp [s1, List.range_succ, hCe1, P, L]
  -- Step 2: allocFill workArr of length P
  let workArr : ArrId := (s.nextArr + 1) :: s.scope
  have hWorkAlloc : AllocUnder s.scope s.nextArr workArr :=
    AllocUnder.mono (Nat.le_succ _) (AllocUnder.self s.scope _)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 1) (var := 7)
      (lenExpr := .reg 2)
      (initExpr := .ite (.lt (.reg 7) (.reg 0)) (.load 0 (.reg 7)) (.const 0))
      (s := s1) (WExpr.fits_reg (hs1_e2 ▸ hPlt))
      (by
        intro i hi
        have hiP : i < P := by simpa [hs1_e2] using hi
        have hilt : i < 2 ^ w := lt_trans hiP hPlt
        refine ⟨hilt, WExpr.fits_ite
          (WExpr.fits_lt (by omega) (WExpr.fits_reg (by simp [hilt]))
            (WExpr.fits_reg (by simp [hs1_e0]; omega))) ?_ ?_⟩
        · intro hne
          have hik : i < k := by
            simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, Function.update_self,
                Function.update_of_ne (by decide : (0 : ℕ) ≠ 7), hs1_e0] at hne
            by_contra hn; simp [hn] at hne
          exact WExpr.fits_load (WExpr.fits_reg (by simp [hilt]))
            (by simpa [hs1_mem, hs1_arr] using hElemLt i hik)
        · intro _; exact WExpr.fits_const (by omega)) with
    ⟨mem2, hEval2, hw2, _⟩
  let s2 : PRAMState :=
    { s1 with mem := mem2, arrEnv := Function.update s1.arrEnv 1 workArr, nextArr :=
      s1.nextArr + 1 }
  have hs2_init : ∀ i < P, s2.mem workArr i = a0 i := by
    intro i hi
    have h := hw2 i (by simpa [hs1_e2] using hi)
    change mem2 workArr i = a0 i
    rw [h]
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
        WordBinOp.eval_lt, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 7),
        hs1_e0, hs1_mem, hs1_arr, a0]
    by_cases hik : i < k <;> simp [hik, src]
  -- Step 3: Up-sweep
  let UpInv (lvl : ℕ) (st : PRAMState) : Prop :=
    lvl ≤ L ∧ st.scope = s.scope ∧ s2.nextArr ≤ st.nextArr ∧
    st.arrEnv 0 = src ∧ st.arrEnv 1 = workArr ∧
    st.env 0 = k ∧ st.env 1 = L ∧ st.env 2 = P ∧
    ∀ i < P, st.mem workArr i = ∑ j ∈ Finset.Ico (i + 1 - 2 ^ upLevel lvl i) (i + 1), a0 j
  have hUp0 : UpInv 0 s2 := by
    refine ⟨Nat.zero_le L, rfl, le_refl _, by simp [s2, hs1_arr, src], by simp [s2],
      by simp [s2, hs1_e0], by simp [s2, hs1_e1], by simp [s2, hs1_e2], ?_⟩
    intro i hi
    simp only [upLevel, pow_zero, Nat.add_sub_cancel, Nat.Ico_succ_singleton,
      Finset.sum_singleton]
    exact hs2_init i hi
  have hUpLoop := Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 3)
    (countExpr := .reg 1) (body := prefixUpStep) (s := s2)
    (WExpr.fits_reg (by simpa [s2, hs1_e1] using hLlt)) UpInv
    (fun lvl ↦ 16 + 28 * max 1 (2 ^ (L - 1 - lvl))) (fun _ ↦ 40)
    (fun _ p ↦ p.1 = workArr) (fun _ p ↦ p.1 = workArr) hUp0
    (by
      intro lvl hlvl st ⟨_, hsc, hnx, ha0, ha1, he0, he1, he2, hmemInv⟩
      have hlvlL : lvl < L := by simpa [s2, hs1_e1] using hlvl
      have hlvlLt : lvl < 2 ^ w := lt_trans hlvlL hLlt
      refine ⟨hlvlLt, ?_⟩
      let st0 := st.setReg 3 lvl
      have hhalfLt : 2 ^ lvl < 2 ^ w := lt_of_le_of_lt (two_pow_le_of_le (Nat.le_of_lt hlvlL)) hPlt
      have hstepLt : 2 ^ (lvl + 1) < 2 ^ w := lt_of_le_of_lt (two_pow_le_of_le hlvlL) hPlt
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
      let idxE : WExpr := .sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1)
      let leftIdxE : WExpr := .sub (.add (.mul (.reg 7) (.reg 5)) (.reg 4)) (.const 1)
      let valE : WExpr := .add (.load 1 leftIdxE) (.load 1 idxE)
      have hst3_4 : st3.env 4 = 2 ^ lvl := by simp [st3, st2, st1, st0]
      have hst3_5 : st3.env 5 = 2 ^ (lvl + 1) := by simp [st3, st2, st1, st0]
      have hst3_a1 : st3.arrEnv 1 = workArr := ha1
      have hcntEval : (WExpr.reg 6).eval w st3.mem st3.arrEnv st3.env = 2 ^ (L - 1 - lvl) := by
        simp [st3]
      have hmulB : ∀ t < 2 ^ (L - 1 - lvl), (t + 1) * 2 ^ (lvl + 1) ≤ P := fun t ht ↦ by
        have hPeq : 2 ^ (L - 1 - lvl) * 2 ^ (lvl + 1) = P := by
          rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
        calc (t + 1) * 2 ^ (lvl + 1) ≤ 2 ^ (L - 1 - lvl) * 2 ^ (lvl + 1) :=
              Nat.mul_le_mul_right _ ht
          _ = P := hPeq
      rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 7) (arrReg := 1)
          (countExpr := .reg 6) (condExpr := .const 1) (idxExpr := idxE) (valExpr := valE)
          (s := st3) (WExpr.fits_reg (by simpa [st3] using hcntLt))
          (by
            intro t ht
            rw [hcntEval] at ht
            have htLt : t < 2 ^ w := lt_trans ht hcntLt
            have hmb := hmulB t ht
            have hstepEq : 2 ^ (lvl + 1) = 2 ^ lvl + 2 ^ lvl := by rw [pow_succ]; omega
            have hposL : 1 ≤ 2 ^ lvl := Nat.one_le_pow _ 2 (by omega)
            have hmulEx : (t + 1) * 2 ^ (lvl + 1) = t * 2 ^ (lvl + 1) + 2 ^ (lvl + 1) := by
              rw [add_mul, one_mul]
            have hrIdxLtP : (t + 1) * 2 ^ (lvl + 1) - 1 < P := by omega
            have hlIdxLtP : t * 2 ^ (lvl + 1) + 2 ^ lvl - 1 < P := by omega
            have hrDvd : 2 ^ lvl ∣ ((t + 1) * 2 ^ (lvl + 1) - 1) + 1 := by
              rw [Nat.sub_add_cancel (by omega)]
              exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.le_succ lvl)) _
            have hlDvd : 2 ^ lvl ∣ (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) + 1 := by
              rw [Nat.sub_add_cancel (by omega)]
              exact Nat.dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.le_succ lvl)) _)
                (dvd_refl _)
            have hrVal : st3.mem workArr ((t + 1) * 2 ^ (lvl + 1) - 1) =
                ∑ j ∈ Finset.Ico (t * 2 ^ (lvl + 1) + 2 ^ lvl) ((t + 1) * 2 ^ (lvl + 1)), a0 j := by
              change st.mem workArr _ = _
              rw [hmemInv _ hrIdxLtP, upLevel_eq_of_dvd hrDvd, Nat.sub_add_cancel (by omega)]
              congr 2; omega
            have hlVal : st3.mem workArr (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) =
                ∑ j ∈ Finset.Ico (t * 2 ^ (lvl + 1)) (t * 2 ^ (lvl + 1) + 2 ^ lvl), a0 j := by
              change st.mem workArr _ = _
              rw [hmemInv _ hlIdxLtP, upLevel_eq_of_dvd hlDvd, Nat.sub_add_cancel (by omega)]
              congr 2; omega
            have hsumVal : st3.mem workArr (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) +
                st3.mem workArr ((t + 1) * 2 ^ (lvl + 1) - 1) =
                ∑ j ∈ Finset.Ico (t * 2 ^ (lvl + 1)) ((t + 1) * 2 ^ (lvl + 1)), a0 j := by
              rw [hlVal, hrVal]
              exact Finset.sum_Ico_consecutive a0 (by omega) (by omega)
            have hsumLt : st3.mem workArr (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) +
                st3.mem workArr ((t + 1) * 2 ^ (lvl + 1) - 1) < 2 ^ w := by
              rw [hsumVal]; exact hSubSumLt _ _ (by omega) hmb
            have hidxF : idxE.Fits w st3.mem st3.arrEnv (Function.update st3.env 7 t) :=
              WExpr.fits_sub (WExpr.fits_mul
                (WExpr.fits_add (WExpr.fits_reg (by simp [htLt])) (WExpr.fits_const (by omega))
                  (by simp; omega))
                (WExpr.fits_reg (by simp [st3, st2, st1, st0, hstepLt]))
                (by simp [st3, st2, st1, st0]; omega))
                (WExpr.fits_const (by omega))
            have hlIdxF : leftIdxE.Fits w st3.mem st3.arrEnv (Function.update st3.env 7 t) :=
              WExpr.fits_sub (WExpr.fits_add
                (WExpr.fits_mul (WExpr.fits_reg (by simp [htLt]))
                  (WExpr.fits_reg (by simp [st3, st2, st1, st0, hstepLt]))
                  (by simp [st3, st2, st1, st0]; omega))
                (WExpr.fits_reg (by simp [st3, st2, st1, st0, hhalfLt]))
                (by simp [st3, st2, st1, st0]; omega))
                (WExpr.fits_const (by omega))
            refine ⟨htLt, WExpr.fits_const (by omega), fun _ ↦ ⟨hidxF, WExpr.fits_add
              (WExpr.fits_load hlIdxF (by
                simp only [leftIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                    WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                    Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
                    Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst3_4, hst3_5, hst3_a1]
                omega))
              (WExpr.fits_load hidxF (by
                simp only [idxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                    WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                    Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst3_5,
                    hst3_a1]
                omega))
              (by
                simp only [leftIdxE, idxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
                    WExpr.eval_binop, WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                    Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
                    Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst3_4, hst3_5, hst3_a1]
                exact hsumLt)⟩⟩)
          (by
            intro t₁ _ t₂ _ _ _ hEq
            simp only [idxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub,
                WordBinOp.eval_mul, WordBinOp.eval_add, Function.update_self,
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst3_5] at hEq
            have hpos : 0 < 2 ^ (lvl + 1) := Nat.pow_pos (by omega : 0 < 2)
            have h1pos : 1 ≤ (t₁ + 1) * 2 ^ (lvl + 1) := Nat.mul_pos (Nat.succ_pos t₁) hpos
            have h2pos : 1 ≤ (t₂ + 1) * 2 ^ (lvl + 1) := Nat.mul_pos (Nat.succ_pos t₂) hpos
            have h1 : (t₁ + 1) * 2 ^ (lvl + 1) = (t₂ + 1) * 2 ^ (lvl + 1) := by omega
            have := Nat.eq_of_mul_eq_mul_right hpos h1; omega) with
        ⟨mem4, hE4, hw4, ho4⟩
      let st4 : PRAMState := { st3 with mem := mem4 }
      have hUpNext : UpInv (lvl + 1) st4 := by
        refine ⟨hlvlL, hsc, hnx, ha0, ha1,
          by simp [st4, st3, st2, st1, st0, he0],
          by simp [st4, st3, st2, st1, st0, he1],
          by simp [st4, st3, st2, st1, st0, he2], ?_⟩
        intro i hi
        by_cases hdvd : 2 ^ (lvl + 1) ∣ i + 1
        · rcases hdvd with ⟨q, hq⟩
          have hqpos : 1 ≤ q := by
            by_contra h0; have : q = 0 := by omega
            rw [this, mul_zero] at hq; omega
          set t := q - 1
          have hiEq : i = (t + 1) * 2 ^ (lvl + 1) - 1 := by
            have : t + 1 = q := by omega
            rw [this, mul_comm]; omega
          have hle : (t + 1) * 2 ^ (lvl + 1) ≤ P := by omega
          have htLt : t < 2 ^ (L - 1 - lvl) := by
            have hPeq : 2 ^ (L - 1 - lvl) * 2 ^ (lvl + 1) = P := by
              rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
            have hqLe : t + 1 ≤ 2 ^ (L - 1 - lvl) :=
              Nat.le_of_mul_le_mul_right (hPeq.symm ▸ hle) (Nat.pow_pos (by omega : 0 < 2))
            omega
          have hmulEx : (t + 1) * 2 ^ (lvl + 1) = t * 2 ^ (lvl + 1) + 2 ^ (lvl + 1) := by
            rw [add_mul, one_mul]
          have hwT := hw4 t (by rw [hcntEval]; exact htLt) (by simp)
          have hidxT : idxE.eval w st3.mem st3.arrEnv (Function.update st3.env 7 t) = i := by
            simp [idxE, hst3_5, hiEq]
          have hlIdxT : leftIdxE.eval w st3.mem st3.arrEnv (Function.update st3.env 7 t) =
              t * 2 ^ (lvl + 1) + 2 ^ lvl - 1 := by
            simp [leftIdxE, hst3_4, hst3_5]
          have hrDvd : 2 ^ lvl ∣ i + 1 := dvd_trans (pow_dvd_pow 2 (Nat.le_succ lvl)) ⟨q, hq⟩
          have hstepEq : 2 ^ (lvl + 1) = 2 ^ lvl + 2 ^ lvl := by rw [pow_succ]; omega
          have hposL : 1 ≤ 2 ^ lvl := Nat.one_le_pow _ 2 (by omega)
          have hlIdxLtP : t * 2 ^ (lvl + 1) + 2 ^ lvl - 1 < P := by omega
          have hlDvd : 2 ^ lvl ∣ (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) + 1 := by
            rw [Nat.sub_add_cancel (by omega)]
            exact Nat.dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.le_succ lvl)) _)
              (dvd_refl _)
          have hmemEq : st4.mem workArr i =
              st.mem workArr (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) + st.mem workArr i := by
            change mem4 workArr i = st3.mem workArr _ + st3.mem workArr i
            rw [hst3_a1, hidxT] at hwT
            simpa [valE, hidxT, hlIdxT, hst3_a1] using hwT
          rw [hmemEq, hmemInv _ hlIdxLtP, hmemInv _ hi, upLevel_eq_of_dvd hlDvd,
            upLevel_eq_of_dvd hrDvd, upLevel_eq_of_dvd ⟨q, hq⟩]
          have hsubL : (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) + 1 = t * 2 ^ (lvl + 1) + 2 ^ lvl := by
            omega
          have hsubR : i + 1 - 2 ^ lvl = t * 2 ^ (lvl + 1) + 2 ^ lvl := by omega
          have hsubBig : i + 1 - 2 ^ (lvl + 1) = t * 2 ^ (lvl + 1) := by omega
          rw [hsubL, Nat.add_sub_cancel, hsubR, hsubBig]
          exact Finset.sum_Ico_consecutive a0 (by omega) (by omega)
        · change mem4 workArr i = _
          rw [ho4 workArr i (Or.inr fun t _ _ hEq ↦ by
            simp only [idxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub,
                WordBinOp.eval_mul, WordBinOp.eval_add, Function.update_self,
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst3_5] at hEq
            have hpos : 1 ≤ (t + 1) * 2 ^ (lvl + 1) :=
              Nat.mul_pos (Nat.succ_pos t) (Nat.pow_pos (by omega : 0 < 2))
            exact hdvd ⟨t + 1, by rw [← hEq, Nat.sub_add_cancel hpos, mul_comm]⟩)]
          rw [upLevel_succ_of_not_dvd hdvd]
          exact hmemInv i hi
      have hcostIdx : idxE.cost = 7 := rfl
      have hcostVal : valE.cost = 17 := rfl
      refine ⟨st4, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 hE4)), hUpNext,
        by simp only [WExpr.cost_const, WExpr.cost_reg, hcostIdx, hcostVal, hcntEval]; omega,
        by simp only [WExpr.cost_const, WExpr.cost_reg, hcostIdx, hcostVal]; omega, ?_, ?_⟩
      · intro p hp
        rcases hp with h | h | h | h
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · rcases h with hr | ⟨t, _, hc | ⟨_, hri | hrv⟩⟩
          · simp at hr
          · simp at hc
          · simp [idxE] at hri
          · simp only [valE, leftIdxE, idxE, WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load,
              WExpr.reads_binop, st3, st2, st1, st0, PRAMState.setReg_mem, PRAMState.setReg_env,
              PRAMState.setReg_arrEnv, ha1] at hrv
            rcases hrv with (h1 | h2) | (h3 | h4)
            · simp at h1
            · rw [h2]
            · simp at h3
            · rw [h4]
      · intro p hp
        rcases hp with h | h | h | h
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · exact h.1.trans ha1)
  rcases hUpLoop with ⟨s3, Wup, Dup, Rup, Tup, hEvalUp,
    ⟨_, hsc3, hnx3, ha03, ha13, he03, he13, he23, hmemUp⟩, hWup, hDup, hRup, hTup⟩
  have hs2_e1 : (WExpr.reg 1).eval w s2.mem s2.arrEnv s2.env = L := by
    simp [s2, hs1_e1]
  simp only [hs2_e1] at hmemUp hWup hDup hRup hTup
  -- Step 4: save total := workArr[P - 1] in reg 9, then set workArr[P - 1] := 0
  set total := ∑ j ∈ Finset.range k, s.mem src j
  have htotalVal : s3.mem workArr (P - 1) = total := by
    rw [hmemUp (P - 1) (by omega), upLevel_eq_of_dvd (by rw [Nat.sub_add_cancel hPpos]),
      Nat.sub_add_cancel hPpos, Nat.sub_self, Nat.Ico_zero_eq_range]
    exact hSumP
  let s4 := s3.setReg 9 total
  have hEvalSave : Eval .crew w (.setReg 9 (.load 1 (.sub (.reg 2) (.const 1)))) s3 s4 4 4
      (fun p ↦ p = (workArr, P - 1)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_sub (WExpr.fits_reg (he23 ▸ hPlt)) (WExpr.fits_const (by omega)))
        (by simpa [ha13, he23, htotalVal] using hsum))
      (by simp [ha13, he23, htotalVal])
      (by funext p; simp [ha13, he23])
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 7) (arrReg := 1)
      (countExpr := .const 1) (condExpr := .const 1)
      (idxExpr := .sub (.reg 2) (.const 1)) (valExpr := .const 0) (s := s4)
      (WExpr.fits_const (by omega))
      (by
        intro t ht; simp only [WExpr.eval_const] at ht
        exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
          ⟨WExpr.fits_sub (WExpr.fits_reg (by simp [s4, he23, hPlt]))
            (WExpr.fits_const (by omega)), WExpr.fits_const (by omega)⟩⟩)
      (by intro t₁ ht₁ t₂ ht₂ _ _ _; simp only [WExpr.eval_const] at ht₁ ht₂; omega) with
    ⟨mem5, hEvalZero, hw5, ho5⟩
  let s5 : PRAMState := { s4 with mem := mem5 }
  -- Step 5: Down-sweep
  let DownInv (d : ℕ) (st : PRAMState) : Prop :=
    d ≤ L ∧ st.scope = s.scope ∧ s2.nextArr ≤ st.nextArr ∧
    st.arrEnv 0 = src ∧ st.arrEnv 1 = workArr ∧
    st.env 0 = k ∧ st.env 1 = L ∧ st.env 2 = P ∧ st.env 9 = total ∧
    (∀ m < 2 ^ d,
      st.mem workArr ((m + 1) * 2 ^ (L - d) - 1) = ∑ j ∈ Finset.range (m * 2 ^ (L - d)), a0 j) ∧
    (∀ i < P, ¬ 2 ^ (L - d) ∣ i + 1 →
      st.mem workArr i = ∑ j ∈ Finset.Ico (i + 1 - 2 ^ upLevel L i) (i + 1), a0 j)
  have hDown0 : DownInv 0 s5 := by
    refine ⟨Nat.zero_le L, hsc3, hnx3, ha03, ha13,
      by simp [s5, s4, he03], by simp [s5, s4, he13],
      by simp [s5, s4, he23], by simp [s5, s4], ?_, ?_⟩
    · intro m hm
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      have hw := hw5 0 (by simp) (by simp)
      have hs4_e2 : s4.env 2 = P := by simp [s4, he23]
      have hs4_a1 : s4.arrEnv 1 = workArr := ha13
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub,
          Function.update_of_ne (by decide : (2 : ℕ) ≠ 7), hs4_e2, hs4_a1] at hw
      simpa [s5, P] using hw
    · intro i hi hndvd
      have hne : i ≠ P - 1 := fun hEq ↦ hndvd (by rw [Nat.sub_zero, hEq, Nat.sub_add_cancel hPpos])
      have hs4_e2 : s4.env 2 = P := by simp [s4, he23]
      change mem5 workArr i = _
      rw [ho5 workArr i (Or.inr fun t _ _ hidx ↦ by
        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub,
            Function.update_of_ne (by decide : (2 : ℕ) ≠ 7), hs4_e2] at hidx
        exact hne hidx.symm)]
      exact hmemUp i hi
  have hDownLoop := Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 3)
    (countExpr := .reg 1) (body := prefixDownStep) (s := s5)
    (WExpr.fits_reg (by simpa [s5, s4, he13] using hLlt)) DownInv
    (fun d ↦ 30 + 60 * max 1 (2 ^ d)) (fun _ ↦ 90)
    (fun _ p ↦ AllocUnder s.scope s.nextArr p.1)
    (fun _ p ↦ AllocUnder s.scope s.nextArr p.1) hDown0
    (by
      intro d hd st ⟨_, hsc, hnx, ha0, ha1, he0, he1, he2, he9, hBlock, hUnchanged⟩
      have hdL : d < L := by simpa [s5, s4, he13] using hd
      have hdLt : d < 2 ^ w := lt_trans hdL hLlt
      refine ⟨hdLt, ?_⟩
      set lvl := L - 1 - d
      have hlvl1 : lvl + 1 = L - d := by omega
      have hhalfLt : 2 ^ lvl < 2 ^ w := lt_of_le_of_lt (two_pow_le_of_le (by omega)) hPlt
      have hstepLt : 2 ^ (lvl + 1) < 2 ^ w := lt_of_le_of_lt (two_pow_le_of_le (by omega)) hPlt
      have hstepEq : 2 ^ (lvl + 1) = 2 ^ lvl + 2 ^ lvl := by rw [pow_succ]; omega
      have hposL : 1 ≤ 2 ^ lvl := Nat.one_le_pow _ 2 (by omega)
      have hcntEq : P >>> (lvl + 1) = 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        have hPeq : P = 2 ^ d * 2 ^ (lvl + 1) := by
          rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
        rw [hPeq, Nat.mul_div_cancel _ (Nat.pow_pos (by omega : 0 < 2))]
      have hcntLt : 2 ^ d < 2 ^ w := lt_of_le_of_lt (two_pow_le_of_le (by omega)) hPlt
      let st0 := st.setReg 3 d
      let st1 := st0.setReg 8 lvl
      have hE1 : Eval .crew w (.setReg 8 (.sub (.sub (.reg 1) (.const 1)) (.reg 3))) st0 st1 5 5
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_sub
            (WExpr.fits_sub (WExpr.fits_reg (by simp [st0, he1, hLlt]))
              (WExpr.fits_const (by omega)))
            (WExpr.fits_reg (by simp [st0, hdLt])))
          (by simp [st0, he1, lvl])
          (by funext p; simp)
      let st2 := st1.setReg 4 (2 ^ lvl)
      have hE2 : Eval .crew w (.setReg 4 (.shl (.const 1) (.reg 8))) st1 st2 3 3
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_shl (WExpr.fits_const (by omega))
            (WExpr.fits_reg (by simp [st1]; omega))
            (by simpa [st1, Nat.shiftLeft_eq] using hhalfLt))
          (by simp [st1, Nat.shiftLeft_eq])
          (by funext p; simp)
      let st3 := st2.setReg 5 (2 ^ (lvl + 1))
      have hE3 : Eval .crew w (.setReg 5 (.shl (.const 1) (.add (.reg 8) (.const 1)))) st2 st3 5 5
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_shl (WExpr.fits_const (by omega))
            (WExpr.fits_add (WExpr.fits_reg (by simp [st2, st1]; omega))
              (WExpr.fits_const (by omega))
              (by simp [st2, st1]; omega))
            (by simpa [st2, st1, Nat.shiftLeft_eq] using hstepLt))
          (by simp [st2, st1, Nat.shiftLeft_eq])
          (by funext p; simp)
      let st4 := st3.setReg 6 (2 ^ d)
      have hE4 : Eval .crew w (.setReg 6 (.shr (.reg 2) (.add (.reg 8) (.const 1)))) st3 st4 5 5
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_shr (WExpr.fits_reg (by simp [st3, st2, st1, st0, he2, hPlt]))
            (WExpr.fits_add (WExpr.fits_reg (by simp [st3, st2, st1]; omega))
              (WExpr.fits_const (by omega))
              (by simp [st3, st2, st1]; omega)))
          (by simp [st3, st2, st1, st0, he2, hcntEq])
          (by funext p; simp)
      let leftIdxE : WExpr := .sub (.add (.mul (.reg 7) (.reg 5)) (.reg 4)) (.const 1)
      let rightIdxE : WExpr := .sub (.mul (.add (.reg 7) (.const 1)) (.reg 5)) (.const 1)
      have hst4_4 : st4.env 4 = 2 ^ lvl := by simp [st4, st3, st2, st1, st0]
      have hst4_5 : st4.env 5 = 2 ^ (lvl + 1) := by simp [st4, st3, st2, st1, st0]
      have hst4_6 : st4.env 6 = 2 ^ d := by simp [st4]
      have hst4_a1 : st4.arrEnv 1 = workArr := ha1
      have hmulB : ∀ t < 2 ^ d, (t + 1) * 2 ^ (lvl + 1) ≤ P := fun t ht ↦ by
        have hPeq : 2 ^ d * 2 ^ (lvl + 1) = P := by
          rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
        calc (t + 1) * 2 ^ (lvl + 1) ≤ 2 ^ d * 2 ^ (lvl + 1) := Nat.mul_le_mul_right _ ht
          _ = P := hPeq
      have hlValEq : ∀ t < 2 ^ d,
          st.mem workArr (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) =
            ∑ j ∈ Finset.Ico (t * 2 ^ (lvl + 1)) (t * 2 ^ (lvl + 1) + 2 ^ lvl), a0 j := by
        intro t ht
        have hmb := hmulB t ht
        have hmulEx : (t + 1) * 2 ^ (lvl + 1) = t * 2 ^ (lvl + 1) + 2 ^ (lvl + 1) := by
          rw [add_mul, one_mul]
        have hndvd : ¬ 2 ^ (L - d) ∣ (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) + 1 := by
          rw [Nat.sub_add_cancel (by omega), ← hlvl1]
          rintro ⟨q, hq⟩
          have hm := congrArg (· % 2 ^ (lvl + 1)) hq
          rw [Nat.mul_add_mod_self_right, Nat.mul_mod_right, Nat.mod_eq_of_lt (by omega)] at hm
          omega
        have hdvd1 : 2 ^ lvl ∣ (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) + 1 := by
          rw [Nat.sub_add_cancel (by omega)]
          exact Nat.dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.le_succ lvl)) _) (dvd_refl _)
        rw [hUnchanged _ (by omega) hndvd,
          upLevel_exact (by omega) hdvd1 (hlvl1 ▸ hndvd),
          Nat.sub_add_cancel (by omega), Nat.add_sub_cancel]
      have hrValEq : ∀ t < 2 ^ d,
          st.mem workArr ((t + 1) * 2 ^ (lvl + 1) - 1) =
            ∑ j ∈ Finset.range (t * 2 ^ (lvl + 1)), a0 j := fun t ht ↦ by
        simpa [hlvl1] using hBlock t ht
      have hNotLeftEqRight : ∀ t₁ t₂,
          t₁ * 2 ^ (lvl + 1) + 2 ^ lvl - 1 ≠ (t₂ + 1) * 2 ^ (lvl + 1) - 1 := by
        intro t₁ t₂ hEq
        have hposR : 1 ≤ (t₂ + 1) * 2 ^ (lvl + 1) :=
          Nat.mul_pos (Nat.succ_pos t₂) (Nat.pow_pos (by omega : 0 < 2))
        have h1 : t₁ * 2 ^ (lvl + 1) + 2 ^ lvl = (t₂ + 1) * 2 ^ (lvl + 1) := by omega
        have hm := congrArg (· % 2 ^ (lvl + 1)) h1
        rw [Nat.mul_add_mod_self_right, Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega)] at hm
        omega
      let tmpArr : ArrId := st4.nextArr :: st4.scope
      have hTmpNeWork : tmpArr ≠ workArr := by
        intro hEq
        have hh := congrArg List.head? hEq
        have hnx2 : s2.nextArr = s.nextArr + 2 := rfl
        have hnx4 : st4.nextArr = st.nextArr := rfl
        simp [tmpArr, workArr] at hh; omega
      have hTmpAlloc : AllocUnder s.scope s.nextArr tmpArr := by
        have hnx2 : s2.nextArr = s.nextArr + 2 := rfl
        have hnx4 : st4.nextArr = st.nextArr := rfl
        have hsc4 : st4.scope = s.scope := hsc
        rw [← hsc4]; exact AllocUnder.mono (by omega) (AllocUnder.self st4.scope st4.nextArr)
      -- Step 5a: allocFill tmpArr
      rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 2) (var := 7)
          (lenExpr := .reg 6) (initExpr := .load 1 leftIdxE) (s := st4)
          (WExpr.fits_reg (by simpa [hst4_6] using hcntLt))
          (by
            intro t ht
            have htD : t < 2 ^ d := by simpa [hst4_6] using ht
            have htLt : t < 2 ^ w := lt_trans htD hcntLt
            have hmb := hmulB t htD
            have hmulEx : (t + 1) * 2 ^ (lvl + 1) = t * 2 ^ (lvl + 1) + 2 ^ (lvl + 1) := by
              rw [add_mul, one_mul]
            have hlF : leftIdxE.Fits w st4.mem st4.arrEnv (Function.update st4.env 7 t) :=
              WExpr.fits_sub (WExpr.fits_add
                (WExpr.fits_mul (WExpr.fits_reg (by simp [htLt]))
                  (WExpr.fits_reg (by simp [hst4_5, hstepLt]))
                  (by simp [hst4_5]; omega))
                (WExpr.fits_reg (by simp [hst4_4, hhalfLt]))
                (by simp [hst4_4, hst4_5]; omega))
                (WExpr.fits_const (by omega))
            refine ⟨htLt, WExpr.fits_load hlF ?_⟩
            simp only [leftIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self,
                Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst4_4, hst4_5, hst4_a1]
            change st.mem workArr _ < 2 ^ w
            rw [hlValEq t htD]
            exact hSubSumLt _ _ (by omega) (by omega)) with
        ⟨mem5a, hE5a, hw5a, ho5a⟩
      let st5 : PRAMState :=
        { st4 with
          mem := mem5a
          arrEnv := Function.update st4.arrEnv 2 tmpArr
          nextArr := st4.nextArr + 1 }
      have hst5_work : ∀ i, st5.mem workArr i = st.mem workArr i := fun i ↦
        ho5a workArr i (Or.inl hTmpNeWork.symm)
      have hst5_tmp : ∀ t < 2 ^ d,
          st5.mem tmpArr t = st.mem workArr (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) := fun t ht ↦ by
        have hw := hw5a t (by simpa [hst4_6] using ht)
        simpa [st5, tmpArr, leftIdxE, hst4_4, hst4_5, st4, st3, st2, st1, st0, ha1] using hw
      -- Step 5b: parWrite left := right
      rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 7) (arrReg := 1)
          (countExpr := .reg 6) (condExpr := .const 1)
          (idxExpr := leftIdxE) (valExpr := .load 1 rightIdxE) (s := st5)
          (WExpr.fits_reg (by simpa [st5, st4] using hcntLt))
          (by
            intro t ht
            have htD : t < 2 ^ d := by simpa [st5, st4] using ht
            have htLt : t < 2 ^ w := lt_trans htD hcntLt
            have hmb := hmulB t htD
            have hmulEx : (t + 1) * 2 ^ (lvl + 1) = t * 2 ^ (lvl + 1) + 2 ^ (lvl + 1) := by
              rw [add_mul, one_mul]
            have hlF : leftIdxE.Fits w st5.mem st5.arrEnv (Function.update st5.env 7 t) :=
              WExpr.fits_sub (WExpr.fits_add
                (WExpr.fits_mul (WExpr.fits_reg (by simp [htLt]))
                  (WExpr.fits_reg (by simp [st5, st4, st3, st2, st1, st0, hstepLt]))
                  (by simp [st5, st4, st3, st2, st1, st0]; omega))
                (WExpr.fits_reg (by simp [st5, st4, st3, st2, st1, st0, hhalfLt]))
                (by simp [st5, st4, st3, st2, st1, st0]; omega))
                (WExpr.fits_const (by omega))
            have hrF : rightIdxE.Fits w st5.mem st5.arrEnv (Function.update st5.env 7 t) :=
              WExpr.fits_sub (WExpr.fits_mul
                (WExpr.fits_add (WExpr.fits_reg (by simp [htLt])) (WExpr.fits_const (by omega))
                  (by simp; omega))
                (WExpr.fits_reg (by simp [st5, st4, st3, st2, st1, st0, hstepLt]))
                (by simp [st5, st4, st3, st2, st1, st0]; omega))
                (WExpr.fits_const (by omega))
            refine ⟨htLt, WExpr.fits_const (by omega), fun _ ↦ ⟨hlF, WExpr.fits_load hrF ?_⟩⟩
            have hst5_5 : st5.env 5 = 2 ^ (lvl + 1) := hst4_5
            have hst5_a1 : st5.arrEnv 1 = workArr := by
              simp [st5, hst4_a1]
            simp only [rightIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self,
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst5_5, hst5_a1]
            rw [hst5_work, hrValEq t htD, ← Nat.Ico_zero_eq_range]
            exact hSubSumLt _ _ (Nat.zero_le _) (by omega))
          (by
            intro t₁ _ t₂ _ _ _ hEq
            have hst5_4 : st5.env 4 = 2 ^ lvl := hst4_4
            have hst5_5 : st5.env 5 = 2 ^ (lvl + 1) := hst4_5
            simp only [leftIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self,
                Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst5_4, hst5_5] at hEq
            have hpos : 0 < 2 ^ (lvl + 1) := Nat.pow_pos (by omega : 0 < 2)
            exact Nat.eq_of_mul_eq_mul_right hpos (by omega)) with
        ⟨mem6, hE5b, hw5b, ho5b⟩
      let st6 : PRAMState := { st5 with mem := mem6 }
      have hrUnch : ∀ t < 2 ^ d,
          mem6 workArr ((t + 1) * 2 ^ (lvl + 1) - 1) =
            st.mem workArr ((t + 1) * 2 ^ (lvl + 1) - 1) := fun t _ ↦ by
        rw [ho5b workArr _ (Or.inr fun t' _ _ hidx ↦ by
          have hst5_4 : st5.env 4 = 2 ^ lvl := hst4_4
          have hst5_5 : st5.env 5 = 2 ^ (lvl + 1) := hst4_5
          simp only [leftIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
              WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self,
              Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
              Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst5_4, hst5_5] at hidx
          exact hNotLeftEqRight t' t hidx)]
        exact hst5_work _
      have htmpUnch : ∀ t, mem6 tmpArr t = st5.mem tmpArr t := fun t ↦
        ho5b tmpArr t (Or.inl (by
          simpa [st5, hst4_a1] using hTmpNeWork))
      -- Step 5c: parWrite right := tmp + right
      rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 7) (arrReg := 1)
          (countExpr := .reg 6) (condExpr := .const 1)
          (idxExpr := rightIdxE) (valExpr := .add (.load 2 (.reg 7)) (.load 1 rightIdxE))
          (s := st6) (WExpr.fits_reg (by simpa [st6, st5, st4] using hcntLt))
          (by
            intro t ht
            have htD : t < 2 ^ d := by simpa [st6, st5, st4] using ht
            have htLt : t < 2 ^ w := lt_trans htD hcntLt
            have hmb := hmulB t htD
            have hmulEx : (t + 1) * 2 ^ (lvl + 1) = t * 2 ^ (lvl + 1) + 2 ^ (lvl + 1) := by
              rw [add_mul, one_mul]
            have hsumEq : mem6 tmpArr t + mem6 workArr ((t + 1) * 2 ^ (lvl + 1) - 1) =
                ∑ j ∈ Finset.range (t * 2 ^ (lvl + 1) + 2 ^ lvl), a0 j := by
              rw [htmpUnch, hst5_tmp t htD, hrUnch t htD, hlValEq t htD, hrValEq t htD,
                add_comm, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
              exact Finset.sum_Ico_consecutive a0 (Nat.zero_le _) (by omega)
            have hsumLt : mem6 tmpArr t + mem6 workArr ((t + 1) * 2 ^ (lvl + 1) - 1) < 2 ^ w := by
              rw [hsumEq, ← Nat.Ico_zero_eq_range]
              exact hSubSumLt _ _ (Nat.zero_le _) (by omega)
            have hst6_5 : st6.env 5 = 2 ^ (lvl + 1) := hst4_5
            have hst6_a1 : st6.arrEnv 1 = workArr := by
              simp [st6, st5, hst4_a1]
            have hrF : rightIdxE.Fits w st6.mem st6.arrEnv (Function.update st6.env 7 t) :=
              WExpr.fits_sub (WExpr.fits_mul
                (WExpr.fits_add (WExpr.fits_reg (by simp [htLt])) (WExpr.fits_const (by omega))
                  (by simp; omega))
                (WExpr.fits_reg (by simp [hst6_5, hstepLt]))
                (by simp [hst6_5]; omega))
                (WExpr.fits_const (by omega))
            refine ⟨htLt, WExpr.fits_const (by omega), fun _ ↦ ⟨hrF, WExpr.fits_add
              (WExpr.fits_load (WExpr.fits_reg (by simp [htLt]))
                (by simp [st6, st5]; omega))
              (WExpr.fits_load hrF (by
                simp only [rightIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                    WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                    Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst6_5,
                    hst6_a1]
                change mem6 workArr _ < 2 ^ w; omega))
              (by
                simp only [rightIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
                    WExpr.eval_binop, WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                    Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst6_5,
                    hst6_a1]
                change mem6 (st6.arrEnv 2) t + mem6 workArr _ < 2 ^ w
                have hst6_a2 : st6.arrEnv 2 = tmpArr := by simp [st6, st5]
                rw [hst6_a2]; exact hsumLt)⟩⟩)
          (by
            intro t₁ _ t₂ _ _ _ hEq
            have hst6_5 : st6.env 5 = 2 ^ (lvl + 1) := hst4_5
            simp only [rightIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self,
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst6_5] at hEq
            have hpos : 0 < 2 ^ (lvl + 1) := Nat.pow_pos (by omega : 0 < 2)
            have h1pos : 1 ≤ (t₁ + 1) * 2 ^ (lvl + 1) := Nat.mul_pos (Nat.succ_pos t₁) hpos
            have h2pos : 1 ≤ (t₂ + 1) * 2 ^ (lvl + 1) := Nat.mul_pos (Nat.succ_pos t₂) hpos
            have := Nat.eq_of_mul_eq_mul_right hpos (by omega : (t₁ + 1) * 2 ^ (lvl + 1) =
              (t₂ + 1) * 2 ^ (lvl + 1))
            omega) with
        ⟨mem7, hE5c, hw5c, ho5c⟩
      let st7 : PRAMState := { st6 with mem := mem7 }
      have hDownNext : DownInv (d + 1) st7 := by
        have hLd1 : L - (d + 1) = lvl := by omega
        refine ⟨hdL, hsc, by change s2.nextArr ≤ st.nextArr + 1; omega,
          by simp [st7, st6, st5, st4, st3, st2, st1, st0, ha0],
          by simp [st7, st6, st5, st4, st3, st2, st1, st0, ha1],
          by simp [st7, st6, st5, st4, st3, st2, st1, st0, he0],
          by simp [st7, st6, st5, st4, st3, st2, st1, st0, he1],
          by simp [st7, st6, st5, st4, st3, st2, st1, st0, he2],
          by simp [st7, st6, st5, st4, st3, st2, st1, st0, he9], ?_, ?_⟩
        · intro m hm
          rw [hLd1]
          set t := m / 2
          have htD : t < 2 ^ d := by have := pow_succ 2 d; omega
          by_cases heven : m % 2 = 0
          · have hmEq : m = 2 * t := by omega
            have hidxEq : (m + 1) * 2 ^ lvl - 1 = t * 2 ^ (lvl + 1) + 2 ^ lvl - 1 := by
              rw [hmEq, hstepEq]; ring_nf
            change mem7 workArr ((m + 1) * 2 ^ lvl - 1) = _
            have hst6_5 : st6.env 5 = 2 ^ (lvl + 1) := hst4_5
            have hst5_4 : st5.env 4 = 2 ^ lvl := hst4_4
            have hst5_5 : st5.env 5 = 2 ^ (lvl + 1) := hst4_5
            rw [hidxEq, ho5c workArr _ (Or.inr fun t' _ _ hidx ↦ by
              simp only [rightIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                  WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self,
                  Function.update_of_ne (by decide : (5 : ℕ) ≠
                  7), hst6_5] at hidx
              exact (hNotLeftEqRight t t').symm hidx)]
            have hwb := hw5b t (by simpa [st5, hst4_6] using htD)
              (by simp)
            have hst5_a1 : st5.arrEnv 1 = workArr := by simp [st5, hst4_a1]
            simp only [leftIdxE, rightIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
                WExpr.eval_binop, WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst5_4, hst5_5, hst5_a1] at hwb
            change mem6 workArr (t * 2 ^ (lvl + 1) + 2 ^ lvl - 1) = _
            rw [hwb, hst5_work, hrValEq t htD]
            congr 2; rw [hmEq, hstepEq]; ring
          · have hmEq : m = 2 * t + 1 := by omega
            have hidxEq : (m + 1) * 2 ^ lvl - 1 = (t + 1) * 2 ^ (lvl + 1) - 1 := by
              rw [hmEq, hstepEq]; ring_nf
            have hst6_5 : st6.env 5 = 2 ^ (lvl + 1) := hst4_5
            have hst6_a1 : st6.arrEnv 1 = workArr := by simp [st6, st5, hst4_a1]
            have hst6_a2 : st6.arrEnv 2 = tmpArr := by simp [st6, st5]
            have hwc := hw5c t (by simpa [st6, st5, hst4_6] using htD)
              (by simp)
            simp only [rightIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
                WExpr.eval_binop, WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul,
                Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst6_5,
                hst6_a1, hst6_a2] at hwc
            change mem7 workArr ((m + 1) * 2 ^ lvl - 1) = _
            rw [hidxEq, hwc]
            change mem6 tmpArr t + mem6 workArr ((t + 1) * 2 ^ (lvl + 1) - 1) = _
            have hcomb := Finset.sum_Ico_consecutive a0 (Nat.zero_le (t * 2 ^ (lvl + 1)))
              (by omega : t * 2 ^ (lvl + 1) ≤ t * 2 ^ (lvl + 1) + 2 ^ lvl)
            rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at hcomb
            rw [htmpUnch, hst5_tmp t htD, hrUnch t htD, hlValEq t htD, hrValEq t htD,
              add_comm, hcomb]
            congr 2; rw [hmEq, hstepEq]; ring
        · intro i hi hndvd
          rw [hLd1] at hndvd
          have hndvd2 : ¬ 2 ^ (L - d) ∣ i + 1 := fun h ↦
            hndvd (dvd_trans (pow_dvd_pow 2 (by omega : lvl ≤ L - d)) h)
          have hst6_5 : st6.env 5 = 2 ^ (lvl + 1) := hst4_5
          have hst5_4 : st5.env 4 = 2 ^ lvl := hst4_4
          have hst5_5 : st5.env 5 = 2 ^ (lvl + 1) := hst4_5
          change mem7 workArr i = _
          rw [ho5c workArr i (Or.inr fun t _ _ hidx ↦ by
            simp only [rightIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self,
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst6_5] at hidx
            apply hndvd
            have hposT : 1 ≤ (t + 1) * 2 ^ (lvl + 1) :=
              Nat.mul_pos (Nat.succ_pos t) (Nat.pow_pos (by omega : 0 < 2))
            rw [← hidx, Nat.sub_add_cancel hposT]
            exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.le_succ lvl)) _)]
          change mem6 workArr i = _
          rw [ho5b workArr i (Or.inr fun t _ _ hidx ↦ by
            simp only [leftIdxE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                WordBinOp.eval_sub, WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self,
                Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
                Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hst5_4, hst5_5] at hidx
            apply hndvd
            rw [← hidx, Nat.sub_add_cancel (by omega)]
            exact Nat.dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.le_succ lvl)) _)
              (dvd_refl _))]
          rw [hst5_work]
          exact hUnchanged i hi hndvd2
      have hcL : leftIdxE.cost = 7 := rfl
      have hcR : rightIdxE.cost = 7 := rfl
      have hcnt5 : (WExpr.reg 6).eval w st4.mem st4.arrEnv st4.env = 2 ^ d := by
        simp [st4]
      have hcnt6 : (WExpr.reg 6).eval w st5.mem st5.arrEnv st5.env = 2 ^ d := by
        simp [st5, st4]
      have hcnt7 : (WExpr.reg 6).eval w st6.mem st6.arrEnv st6.env = 2 ^ d := by
        simp [st6, st5, st4]
      refine ⟨st7, _, _, _, _,
        Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3
          (Eval.seq hE4 (Eval.seq hE5a (Eval.seq hE5b hE5c))))),
        hDownNext,
        by simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, hcL, hcR,
            hcnt5, hcnt6, hcnt7]; omega,
        by simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, hcL,
            hcR]; omega, ?_, ?_⟩
      · intro p hp
        rcases hp with h | h | h | h | h | h | h
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · rcases h with hr | ⟨t, _, hrl⟩
          · simp at hr
          · simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
              leftIdxE, st4, st3, st2, st1, st0, PRAMState.setReg_mem, PRAMState.setReg_env,
              PRAMState.setReg_arrEnv, ha1] at hrl
            rcases hrl with h1 | h2
            · simp at h1
            · rw [h2]; exact hWorkAlloc
        · rcases h with hr | ⟨t, _, hc | ⟨_, hri | hrv⟩⟩
          · simp at hr
          · simp at hc
          · simp [leftIdxE] at hri
          · simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
              rightIdxE, st5, st4, st3, st2, st1, st0, PRAMState.setReg_env,
              PRAMState.setReg_arrEnv, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), ha1] at hrv
            rcases hrv with h1 | h2
            · simp at h1
            · rw [h2]; exact hWorkAlloc
        · rcases h with hr | ⟨t, _, hc | ⟨_, hri | hrv⟩⟩
          · simp at hr
          · simp at hc
          · simp [rightIdxE] at hri
          · simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
              rightIdxE, st6, st5, st4, st3, st2, st1, st0, PRAMState.setReg_env,
              PRAMState.setReg_arrEnv, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), ha1] at hrv
            rcases hrv with (h1 | h2) | (h3 | h4)
            · simp at h1
            · rw [h2]; exact hTmpAlloc
            · simp at h3
            · rw [h4]; exact hWorkAlloc
      · intro p hp
        rcases hp with h | h | h | h | h | h | h
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · rw [h.1]; exact hTmpAlloc
        · rw [h.1]; simpa [st5, hst4_a1] using hWorkAlloc
        · rw [h.1]; simpa [st6, st5, hst4_a1] using hWorkAlloc)
  rcases hDownLoop with ⟨s6, Wdn, Ddn, Rdn, Tdn, hEvalDn,
    ⟨_, hsc6, hnx6, _, ha16, he06, _, _, he96, hBlockEnd, _⟩, hWdn, hDdn, hRdn, hTdn⟩
  have hs5_e1 : (WExpr.reg 1).eval w s5.mem s5.arrEnv s5.env = L := by
    simp [s5, s4, he13]
  simp only [hs5_e1] at hBlockEnd hWdn hDdn hRdn hTdn
  -- Step 6: allocate output array of length `k + 1`
  let outArr : ArrId := s6.nextArr :: s6.scope
  have hOutAlloc : AllocUnder s.scope s.nextArr outArr := by
    have : s2.nextArr = s.nextArr + 2 := rfl
    rw [← hsc6]; exact AllocUnder.mono (by omega) (AllocUnder.self s6.scope s6.nextArr)
  have hk1Eval : (WExpr.add (.reg 0) (.const 1)).eval w s6.mem s6.arrEnv s6.env = k + 1 := by
    simp [he06]
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 0) (var := 7)
      (lenExpr := .add (.reg 0) (.const 1))
      (initExpr := .ite (.lt (.reg 7) (.reg 0)) (.load 1 (.reg 7)) (.reg 9)) (s := s6)
      (WExpr.fits_add (WExpr.fits_reg (by simp [he06]; omega)) (WExpr.fits_const (by omega))
        (by simp [he06]; omega))
      (by
        intro i hi; rw [hk1Eval] at hi
        refine ⟨by omega, WExpr.fits_ite
          (WExpr.fits_lt (by omega) (WExpr.fits_reg (by simp; omega))
            (WExpr.fits_reg (by simp [he06]; omega))) ?_ ?_⟩
        · intro hne
          have hik : i < k := by
            simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, Function.update_self,
                Function.update_of_ne (by decide : (0 : ℕ) ≠ 7), he06] at hne
            by_contra hn; simp [hn] at hne
          have hiP : i < P := lt_of_lt_of_le hik hkLeP
          have hbi := hBlockEnd i hiP
          simp only [Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel] at hbi
          exact WExpr.fits_load (WExpr.fits_reg (by simp; omega)) (by
            simp only [WExpr.eval_reg, Function.update_self, ha16, hbi, ← Nat.Ico_zero_eq_range]
            exact hSubSumLt 0 i (Nat.zero_le _) (le_of_lt hiP))
        · intro _
          exact WExpr.fits_reg (by simp [he96, hsum])) with
    ⟨mem7, hEvalOut, hwOut, _⟩
  let s7 : PRAMState :=
    { s6 with mem := mem7, arrEnv := Function.update s6.arrEnv 0 outArr, nextArr := s6.nextArr + 1 }
  let s8 := s7.setReg 0 total
  have hEvalRet : Eval .crew w (.setReg 0 (.reg 9)) s7 s8 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq (WExpr.fits_reg (by simpa [s7, he96] using hsum))
      (by simp [s7, he96]) (by funext p; rfl)
  have hFull := Eval.seq hCall1 (Eval.seq hEval2 (Eval.seq hEvalUp
    (Eval.seq hEvalSave (Eval.seq hEvalZero (Eval.seq hEvalDn (Eval.seq hEvalOut hEvalRet))))))
  have hWupBound : Wup ≤ 2 + 16 * L + 28 * P := by
    simp only [WExpr.cost_reg] at hWup
    have hsum1 : ∑ x ∈ Finset.range L, (16 + 28 * max 1 (2 ^ (L - 1 - x))) =
        16 * L + 28 * (P - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range,
        mul_comm, ← Finset.mul_sum, sum_max_one_pow_two_range]
    rw [hsum1] at hWup; omega
  have hDupBound : Dup ≤ 2 + 40 * L := by
    rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at hDup
    simp only [WExpr.cost_reg] at hDup
    omega
  have hWdnBound : Wdn ≤ 2 + 30 * L + 60 * P := by
    simp only [WExpr.cost_reg] at hWdn
    have hsum2 : ∑ x ∈ Finset.range L, (30 + 60 * max 1 (2 ^ x)) = 30 * L + 60 * (P - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range,
        mul_comm, ← Finset.mul_sum, sum_pow_two_asc]
    rw [hsum2] at hWdn; omega
  have hDdnBound : Ddn ≤ 2 + 90 * L := by
    rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at hDdn
    simp only [WExpr.cost_reg] at hDdn
    omega
  have hLleP : L ≤ P := Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 2))
  refine ⟨s8, _, _, _, _, hFull, hsc6,
    by have : s2.nextArr = s.nextArr + 2 := rfl; change s.nextArr < s6.nextArr + 1; omega,
    by simpa [s8, s7] using hOutAlloc, ?_, ?_,
    by simp [s8, total], ?_, ?_, ?_⟩
  · intro aid j hT
    rcases hT with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact False.elim (hTC (aid, j) h1)
    · have h2' : aid = workArr := h2.1; rw [h2']; exact hWorkAlloc
    · rcases hTup (aid, j) h3 with ⟨_, _, hEq⟩
      have hEq' : aid = workArr := hEq; rw [hEq']; exact hWorkAlloc
    · exact False.elim h4
    · have h5' : aid = s4.arrEnv 1 := h5.1
      rw [h5']; simpa [s4, ha13] using hWorkAlloc
    · rcases hTdn (aid, j) h6 with ⟨_, _, hAu⟩; exact hAu
    · have h7' : aid = outArr := h7.1; rw [h7']; exact hOutAlloc
    · exact False.elim h8
  · intro aid j hR
    rcases hR with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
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
    · rcases hRup (aid, j) h3 with hr | ⟨_, _, hEq⟩
      · simp at hr
      · right; have hEq' : aid = workArr := hEq; rw [hEq']; exact hWorkAlloc
    · right; cases h4; exact hWorkAlloc
    · rcases h5 with hr | ⟨_, _, hc | ⟨_, hri | hrv⟩⟩
      · simp at hr
      · simp at hc
      · simp at hri
      · simp at hrv
    · rcases hRdn (aid, j) h6 with hr | ⟨_, _, hAu⟩
      · simp at hr
      · right; exact hAu
    · rcases h7 with hr | ⟨i, _, hri⟩
      · simp at hr
      · rcases hri with hl | hite
        · simp at hl
        · simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, Function.update_self,
            Function.update_of_ne (by decide : (0 : ℕ) ≠ 7), he06] at hite
          by_cases hik : i < k
          · simp only [hik, ite_true, ne_eq, one_ne_zero, not_false_eq_true, WExpr.reads_reg,
              WExpr.reads_load, WExpr.eval_reg, Function.update_self, ha16] at hite
            rcases hite with hf | hEq
            · exact False.elim hf
            · right; cases hEq; exact hWorkAlloc
          · simp [hik] at hite
    · exact False.elim h8
  · intro i hi
    have hwi := hwOut i (by rw [hk1Eval]; omega)
    change mem7 outArr i = _
    simp only [outArr]; rw [hwi]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_lt,
        Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 7),
        Function.update_of_ne (by decide : (9 : ℕ) ≠ 7), he06, he96, ha16]
    by_cases hik : i < k
    · simp only [hik, ite_true, ne_eq, one_ne_zero, not_false_eq_true]
      have hbi := hBlockEnd i (lt_of_lt_of_le hik hkLeP)
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel] at hbi
      rw [hbi]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp [a0, lt_trans (Finset.mem_range.mp hj) hik]
    · have hiEq : i = k := by omega
      subst hiEq; simp [total]
  · have hL2 : (WExpr.reg 2).eval w s1.mem s1.arrEnv s1.env = P := hs1_e2
    rw [hL2, hk1Eval]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
        WExpr.eval_const]
    rw [max_eq_right hPpos, max_eq_right (by omega : 1 ≤ k + 1)]
    omega
  · simp
    omega

end Papers.arxiv_2608_08296
