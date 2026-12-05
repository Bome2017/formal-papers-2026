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

public import Papers.arxiv_2608_08296.LubyMISRuns
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Discrepancy Evaluator (`misQsq`) for Deterministic MIS

This module implements `lubyMISQsqProg`, a strict-CREW PRAM program evaluating
`misQsq H T U r p` from lexicographically sorted `(estW, estV)` and a `{0, 1}` parity array `pArr`
in `O(lenST + 1)` work and `O(log (lenST + 2))` depth using the monotone-key run decomposition
from `LubyMISRuns.lean`.

## Main definitions

- `lubyMISQsqProg`: strict-CREW PRAM program computing `misQsq H T U r p`.

## Main results

- `eval_lubyMISQsqProg`: exact strict-CREW specification of `lubyMISQsqProg`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Helper Arithmetic for `misQsq` -/

private theorem nat_abs_diff_eq (a b : ℕ) : (a - b) + (b - a) = ((a : ℤ) - (b : ℤ)).natAbs := by
  omega

private theorem misQsq_key_mono {n_r lenST r : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {T U : Finset (Fin n_r)} {mem : Mem} {estW estV : ArrId}
    (hST : MISSortedST H T U lenST mem estW estV) :
    ∀ i j, i ≤ j → j < lenST →
      mem estW i * (n_r + 1) + mem estV i / 2 ^ r ≤
      mem estW j * (n_r + 1) + mem estV j / 2 ^ r := fun i j hij hj ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · have hLex := hST.2.1 i j hlt hj
    rcases hST.1 i (lt_trans hlt hj) with ⟨wi, vi, hwi, hvi, _⟩
    rcases hST.1 j hj with ⟨wj, vj, hwj, hvj, _⟩
    rw [hwi, hvi, hwj, hvj] at hLex ⊢
    rcases lt_trichotomy wi.1 wj.1 with hwLt | hwEq | hwGt
    · have hDivI : vi.1 / 2 ^ r ≤ n_r := le_trans (Nat.div_le_self _ _) (le_of_lt vi.isLt)
      have hStep : wi.1 * (n_r + 1) + (n_r + 1) = (wi.1 + 1) * (n_r + 1) := by ring
      have hM : (wi.1 + 1) * (n_r + 1) ≤ wj.1 * (n_r + 1) := Nat.mul_le_mul_right _ hwLt
      exact le_trans (by omega : wi.1 * (n_r + 1) + vi.1 / 2 ^ r ≤ (wi.1 + 1) * (n_r + 1))
        (le_trans hM (Nat.le_add_right _ _))
    · rw [hwEq] at hLex ⊢
      have hvLt : vi.1 < vj.1 := by omega
      have hDivLe : vi.1 / 2 ^ r ≤ vj.1 / 2 ^ r := Nat.div_le_div_right (le_of_lt hvLt)
      omega
    · have hStep : wj.1 * n_r + n_r = (wj.1 + 1) * n_r := by ring
      have hM : (wj.1 + 1) * n_r ≤ wi.1 * n_r := Nat.mul_le_mul_right _ hwGt
      have := vj.isLt; omega

/-! ### Stage 1: Computing Run Starts (`lubyMISQsqRunsProg`) -/

private def lubyMISQsqRunsProg : PRAMProg :=
  .seq (.allocFill 3 15 (.reg 1)
    (.add (.mul (.load 0 (.reg 15)) (.add (.reg 0) (.const 1)))
      (.div (.load 1 (.reg 15)) (.reg 2)))) <|
  .seq (.allocFill 4 15 (.reg 1) (.reg 15)) <|
  .seq (.allocFill 5 15 (.reg 1)
    (.ite (.reg 15)
      (.sub (.const 1) (.eq (.load 3 (.sub (.reg 15) (.const 1))) (.load 3 (.reg 15))))
      (.const 1))) <|
  .call [.reg 1] [4, 5] [3] [6] filterProg

private theorem eval_lubyMISQsqRunsProg {w n_r lenST r : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {T U : Finset (Fin n_r)} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : (n_r + 1) * (n_r + 1) + 2 ^ r + 16 * (n_r + lenST + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = lenST) (he2 : s.env 2 = 2 ^ r)
    (_hFresh : ∀ q ∈ [0, 1, 2], ¬ AllocUnder s.scope s.nextArr (s.arrEnv q))
    (hST : MISSortedST H T U lenST s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let κ : ℕ → ℕ := fun i ↦ s.mem (s.arrEnv 0) i * (n_r + 1) + s.mem (s.arrEnv 1) i / 2 ^ r
    let numRuns := filterCount (runStartP κ) lenST
    ∃ s4 W D R T_set,
      Eval .crew w lubyMISQsqRunsProg s s4 W D R T_set ∧
      s4.scope = s.scope ∧ s4.nextArr = s.nextArr + 4 ∧
      s4.env 1 = lenST ∧ s4.env 3 = numRuns ∧
      (∀ q ∈ [0, 1, 2], s4.arrEnv q = s.arrEnv q) ∧
      AllocUnder s.scope s.nextArr (s4.arrEnv 6) ∧
      ¬ AllocUnder s4.scope s4.nextArr (s4.arrEnv 6) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j) ∧
      (∀ g < numRuns, s4.mem (s4.arrEnv 6) g = runLo κ lenST g) ∧
      W ≤ 500 * (lenST + 1) ∧
      D ≤ 200 * (Nat.clog 2 lenST + 1) + 60 := by
  intro κ numRuns
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hPowPos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hKeyLt : ∀ i < lenST, κ i < (n_r + 1) * (n_r + 1) := fun i hi ↦ by
    rcases hST.1 i hi with ⟨wi, vi, hwi, hvi, _⟩
    have hDiv : vi.1 / 2 ^ r < n_r + 1 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (by have := vi.isLt; omega)
    have hStep : wi.1 * (n_r + 1) + (n_r + 1) = (wi.1 + 1) * (n_r + 1) := by ring
    have hM : (wi.1 + 1) * (n_r + 1) ≤ (n_r + 1) * (n_r + 1) :=
      Nat.mul_le_mul_right _ (by have := wi.isLt; omega)
    simp only [κ, hwi, hvi]; omega
  -- Step 1: `allocFill 3` (`key[i] = κ i`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 3) (var := 15) (countExpr := .reg 1)
      (valExpr := .add (.mul (.load 0 (.reg 15)) (.add (.reg 0) (.const 1)))
        (.div (.load 1 (.reg 15)) (.reg 2)))
      (s := s) (WExpr.fits_reg (by rw [he1]; omega))
      (fun i hi ↦ by
        have hil : i < lenST := by simpa [he1] using hi
        rcases hST.1 i hil with ⟨wi, vi, hwi, hvi, _⟩
        have hF0 : (WExpr.load 0 (.reg 15)).Fits w s.mem s.arrEnv (Function.update s.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hwi]; have := wi.isLt; omega)
        have hFn1 : (WExpr.add (.reg 0) (.const 1)).Fits w s.mem s.arrEnv
            (Function.update s.env 15 i) :=
          WExpr.fits_add (WExpr.fits_reg (by simp [he0]; omega))
            (WExpr.fits_const (c := 1) (by omega)) (by simp [he0]; omega)
        have hF1 : (WExpr.load 1 (.reg 15)).Fits w s.mem s.arrEnv (Function.update s.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hvi]; have := vi.isLt; omega)
        have hKLt := hKeyLt i hil
        have hFMul : (WExpr.mul (.load 0 (.reg 15)) (.add (.reg 0) (.const 1))).Fits w s.mem
            s.arrEnv (Function.update s.env 15 i) :=
          WExpr.fits_mul hF0 hFn1 (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WordBinOp.eval_add, Function.update_self,
                Function.update_of_ne (by decide : (0 : ℕ) ≠ 15), he0]
            simp only [κ] at hKLt
            have hLe1 : s.mem (s.arrEnv 0) i * (n_r + 1) < (n_r + 1) * (n_r + 1) :=
              lt_of_le_of_lt (Nat.le_add_right _ _) hKLt
            omega)
        have hFDiv : (WExpr.div (.load 1 (.reg 15)) (.reg 2)).Fits w s.mem s.arrEnv
            (Function.update s.env 15 i) :=
          WExpr.fits_div hF1 (WExpr.fits_reg (by simp [he2]; omega))
            (by simp [he2])
        exact ⟨by omega, WExpr.fits_add hFMul hFDiv (by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
              WordBinOp.eval_mul, WordBinOp.eval_add, WordBinOp.eval_div, Function.update_self,
              Function.update_of_ne (by decide : (0 : ℕ) ≠ 15),
              Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), he0, he2]
          simp only [κ] at hKLt; omega)⟩) with
    ⟨s1, hE1, hs1Sc, hs1Nx, hs1A3, hs1AOth, hs1E, hs1W, hs1O, _, _⟩
  have hs1Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hs1O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs1Key : ∀ i < lenST, s1.mem (s1.arrEnv 3) i = κ i := fun i hi ↦ by
    rw [hs1A3, hs1W i (by rw [WExpr.eval_reg, he1]; exact hi)]
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_add, WordBinOp.eval_mul, WordBinOp.eval_div, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), he0, he2, κ]
  -- Step 2: `allocFill 4` (`idx[i] = i`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 4) (var := 15) (countExpr := .reg 1)
      (valExpr := .reg 15) (s := s1) (WExpr.fits_reg (by rw [hs1E, he1]; omega))
      (fun i hi ↦ by
        have hil : i < lenST := by simpa [hs1E, he1] using hi
        exact ⟨by omega, WExpr.fits_reg (by simp; omega)⟩) with
    ⟨s2, hE2, hs2Sc, hs2Nx, hs2A4, hs2AOth, hs2E, hs2W, hs2O, _, _⟩
  have hs2Pres1 : ∀ aid j, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid j = s1.mem aid j :=
    fun aid j hNA ↦ hs2O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs2Key : ∀ i < lenST, s2.mem (s2.arrEnv 3) i = κ i := fun i hi ↦ by
    rw [hs2AOth 3 (by omega), hs1A3,
      hs2Pres1 _ i (by rw [hs1Sc, hs1Nx]; exact not_allocUnder_cons_of_lt (by omega))]
    exact hs1A3 ▸ hs1Key i hi
  -- Step 3: `allocFill 5` (`isStart[i] = runStartP κ i`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 5) (var := 15) (countExpr := .reg 1)
      (valExpr := .ite (.reg 15)
        (.sub (.const 1) (.eq (.load 3 (.sub (.reg 15) (.const 1))) (.load 3 (.reg 15))))
        (.const 1))
      (s := s2) (WExpr.fits_reg (by rw [hs2E, hs1E, he1]; omega))
      (fun i hi ↦ by
        have hil : i < lenST := by simpa [hs2E, hs1E, he1] using hi
        refine ⟨by omega, WExpr.fits_reg (by simp; omega), ?_⟩
        split_ifs with h0
        · have hiPos : 0 < i := by
            simp only [WExpr.eval_reg, Function.update_self] at h0; omega
          have hFp : (WExpr.load 3 (.sub (.reg 15) (.const 1))).Fits w s2.mem s2.arrEnv
              (Function.update s2.env 15 i) :=
            WExpr.fits_load (WExpr.fits_sub (WExpr.fits_reg (by simp; omega))
              (WExpr.fits_const (c := 1) (by omega)))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub,
                  Function.update_self,
                  hs2Key (i - 1) (by omega)]; have := hKeyLt (i - 1) (by omega); omega)
          have hFc : (WExpr.load 3 (.reg 15)).Fits w s2.mem s2.arrEnv
              (Function.update s2.env 15 i) :=
            WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hs2Key i hil]
                  have := hKeyLt i hil; omega)
          exact WExpr.fits_sub (WExpr.fits_const (c := 1) (by omega))
            (WExpr.fits_eq (by omega) hFp hFc)
        · exact WExpr.fits_const (c := 1) (by omega)) with
    ⟨s3, hE3, hs3Sc, hs3Nx, hs3A5, hs3AOth, hs3E, hs3W, hs3O, _, _⟩
  have hs3Pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦ hs3O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs3Idx : ∀ i < lenST, s3.mem (s3.arrEnv 4) i = i := fun i hi ↦ by
    rw [hs3AOth 4 (by omega), hs2A4,
      hs3Pres2 _ i (by rw [hs2Sc, hs2Nx]; exact not_allocUnder_cons_of_lt (by omega)),
      hs2W i (by rw [WExpr.eval_reg, hs1E, he1]; exact hi)]
    simp
  have hs3Start : ∀ i < lenST, s3.mem (s3.arrEnv 5) i = if runStartP κ i = true then 1 else 0 :=
    fun i hi ↦ by
      rw [hs3A5, hs3W i (by rw [WExpr.eval_reg, hs2E, hs1E, he1]; exact hi)]
      simp only [WExpr.eval_ite, WExpr.eval_binop, WExpr.eval_load, WExpr.eval_reg,
          WExpr.eval_const, WordBinOp.eval_sub, WordBinOp.eval_eq, Function.update_self,
          runStartP_eq_true]
      by_cases h0 : i = 0
      · simp [h0]
      · rw [hs2Key (i - 1) (by omega), hs2Key i hi]
        by_cases heq : κ (i - 1) = κ i <;> simp [h0, heq]
  -- Step 4: `call filterProg`
  let sc4 : PRAMState :=
    { mem := s3.mem
      env := fun q ↦ ([WExpr.reg 1].map (WExpr.eval w s3.mem s3.arrEnv s3.env)).getD q 0
      arrEnv := fun q ↦ s3.arrEnv ([4, 5].getD q 0)
      scope := s3.nextArr :: s3.scope
      nextArr := 0 }
  have hsc4_0 : sc4.env 0 = lenST := by simp [sc4, hs3E, hs2E, hs1E, he1]
  have hPred4 : ∀ i < lenST, decide (sc4.mem (sc4.arrEnv 1) i ≠ 0) = runStartP κ i := fun i hi ↦ by
    change decide (s3.mem (s3.arrEnv 5) i ≠ 0) = _
    rw [hs3Start i hi]; cases runStartP κ i <;> simp
  have hList4 : (List.range lenST).filter (fun i ↦ decide (sc4.mem (sc4.arrEnv 1) i ≠ 0)) =
      (List.range lenST).filter (runStartP κ) :=
    List.filter_congr fun i hi ↦ hPred4 i (List.mem_range.mp hi)
  have hCnt4 : filterCount (fun i ↦ decide (sc4.mem (sc4.arrEnv 1) i ≠ 0)) lenST = numRuns := by
    change ((List.range lenST).filter _).length = ((List.range lenST).filter _).length
    rw [hList4]
  rcases eval_filterProg (w := w) (s := sc4) hw (by rw [hsc4_0]; omega)
      (fun hA ↦ by
        have h1 := AllocUnder.of_child hA
        change AllocUnder s3.scope s3.nextArr (s3.arrEnv 4) at h1
        rw [hs3AOth 4 (by omega), hs2A4, hs3Sc, hs2Sc, hs3Nx, hs2Nx] at h1
        exact not_allocUnder_cons_of_lt (by omega) h1)
      (fun hA ↦ by
        have h1 := AllocUnder.of_child hA
        change AllocUnder s3.scope s3.nextArr (s3.arrEnv 5) at h1
        rw [hs3A5, hs3Sc, hs3Nx] at h1; exact not_allocUnder_cons_of_lt (by omega) h1)
      (fun i hi ↦ by
        rw [hsc4_0] at hi; change s3.mem (s3.arrEnv 4) i < 2 ^ w; rw [hs3Idx i hi]; omega)
      (fun i hi ↦ by
        rw [hsc4_0] at hi; change s3.mem (s3.arrEnv 5) i ≤ 1
        rw [hs3Start i hi]; split_ifs <;> omega) with
    ⟨sb4, W4, D4, _, _, hEb4, _, _, hsb4A0, hTb4, _, hsb4E0, hsb4Mem, hW4, hD4⟩
  have hCall4 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [4, 5])
    (retRegs := [3]) (retArrs := [6]) (body := filterProg) (s := s3)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs3E, hs2E, hs1E, he1]; omega)) hEb4
  set s4 : PRAMState :=
    { s3 with
      mem := sb4.mem
      env := writeRegs s3.env [3] ((List.range 1).map sb4.env)
      arrEnv := writeRegs s3.arrEnv [6] ((List.range 1).map sb4.arrEnv)
      nextArr := s3.nextArr + 1 }
  have hs4Sc : s4.scope = s.scope := hs3Sc.trans (hs2Sc.trans hs1Sc)
  have hs4Nx : s4.nextArr = s.nextArr + 4 := by change s3.nextArr + 1 = _; omega
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 hCall4)),
    hs4Sc, hs4Nx,
    by simp [s4, List.range_one, hs3E, hs2E, hs1E, he1],
    by simp only [s4, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
        List.map_nil, Function.update_self]
       rw [hsb4E0, hsc4_0, hCnt4],
    fun q hq ↦ by
      have h3 : q ≠ 3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
      have h4 : q ≠ 4 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
      have h5 : q ≠ 5 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
      have h6 : q ≠ 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
      simp only [s4, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
          List.map_nil, Function.update_of_ne h6]
      rw [hs3AOth q h5, hs2AOth q h4, hs1AOth q h3],
    by have hA6 : s4.arrEnv 6 = sb4.arrEnv 0 := by simp [s4, List.range_one]
       rw [hA6]
       have h1 := AllocUnder.of_child hsb4A0
       rw [hs3Sc, hs2Sc, hs1Sc, hs3Nx, hs2Nx, hs1Nx] at h1
       exact AllocUnder.mono (by omega) h1,
    by have hA6 : s4.arrEnv 6 = sb4.arrEnv 0 := by simp [s4, List.range_one]
       rw [hA6]; exact not_allocUnder_succ_of_child hsb4A0,
    fun aid j hNA ↦
      (Eval.mem_eq_of_not_writes hEb4 fun hT ↦
        hNA (by have h1 := AllocUnder.of_child (hTb4 aid j hT)
                rw [hs3Sc, hs2Sc, hs1Sc, hs3Nx, hs2Nx, hs1Nx] at h1
                exact AllocUnder.mono (by omega) h1)).trans
      ((hs3Pres2 aid j fun hA ↦
        hNA (by rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
      ((hs2Pres1 aid j fun hA ↦
        hNA (by rw [hs1Sc, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs1Pres0 aid j hNA))),
    fun g hg ↦ by
      have hA6 : s4.arrEnv 6 = sb4.arrEnv 0 := by simp [s4, List.range_one]
      rw [hA6]; change sb4.mem (sb4.arrEnv 0) g = _
      have hg' : g < filterCount (fun i ↦ decide (sc4.mem (sc4.arrEnv 1) i ≠ 0)) (sc4.env 0) := by
        rw [hsc4_0, hCnt4]; exact hg
      rw [hsb4Mem g hg']
      have hEq : ((List.range (sc4.env 0)).filter
          (fun i ↦ decide (sc4.mem (sc4.arrEnv 1) i ≠ 0)))[g]'hg' = runLo κ lenST g := by
        rw [runLo_eq_getElem κ lenST g hg]; simp only [hsc4_0, hList4]; rfl
      rw [hEq]; exact hs3Idx _ (runLo_lt_len κ lenST g hg),
    ?_, ?_⟩
  · rw [hsc4_0] at hW4
    have hL0 : (WExpr.reg 1).eval w s.mem s.arrEnv s.env = lenST := he1
    have hL1 : (WExpr.reg 1).eval w s1.mem s1.arrEnv s1.env = lenST := by
      rw [WExpr.eval_reg, hs1E, he1]
    have hL2 : (WExpr.reg 1).eval w s2.mem s2.arrEnv s2.env = lenST := by
      rw [WExpr.eval_reg, hs2E, hs1E, he1]
    rw [hL0, hL1, hL2]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hMl : max 1 lenST ≤ lenST + 1 := max_le (by omega) (by omega)
    omega
  · rw [hsc4_0] at hD4
    simp
    omega

/-! ### Stage 2: Parity Prefix Sums (`lubyMISQsqPrefProg`) -/

private def lubyMISQsqPrefProg : PRAMProg :=
  .seq (.allocFill 7 15 (.reg 1) (.eq (.load 2 (.load 1 (.reg 15))) (.const 0))) <|
  .seq (.call [.reg 1] [7] [4] [8] prefixSumProg) <|
  .seq (.allocFill 9 15 (.reg 1) (.eq (.load 2 (.load 1 (.reg 15))) (.const 1))) <|
  .call [.reg 1] [9] [5] [10] prefixSumProg

private theorem eval_lubyMISQsqPrefProg {w n_r lenST : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {T U : Finset (Fin n_r)} {p : Fin n_r → ℕ} {s s4 : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16 * (n_r + lenST + 2) < 2 ^ w)
    (hs4Sc : s4.scope = s.scope) (hs4Nx : s.nextArr ≤ s4.nextArr)
    (hs4E1 : s4.env 1 = lenST)
    (hs4Arr : ∀ q ∈ [0, 1, 2], s4.arrEnv q = s.arrEnv q)
    (hFresh : ∀ q ∈ [0, 1, 2], ¬ AllocUnder s.scope s.nextArr (s.arrEnv q))
    (hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j)
    (hST : MISSortedST H T U lenST s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hpVal : ∀ v : Fin n_r, s.mem (s.arrEnv 2) v.1 = p v)
    (hp01 : ∀ v : Fin n_r, p v ≤ 1) :
    ∃ s8 W D R T_set,
      Eval .crew w lubyMISQsqPrefProg s4 s8 W D R T_set ∧
      s8.scope = s.scope ∧ s4.nextArr < s8.nextArr ∧
      s8.env 1 = lenST ∧ s8.env 3 = s4.env 3 ∧
      s8.arrEnv 6 = s4.arrEnv 6 ∧
      ¬ AllocUnder s8.scope s8.nextArr (s8.arrEnv 8) ∧
      ¬ AllocUnder s8.scope s8.nextArr (s8.arrEnv 10) ∧
      (∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s8.mem aid j = s4.mem aid j) ∧
      (∀ idx ≤ lenST, s8.mem (s8.arrEnv 8) idx =
        ∑ i ∈ Finset.range idx,
          if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 0 then 1 else 0) ∧
      (∀ idx ≤ lenST, s8.mem (s8.arrEnv 10) idx =
        ∑ i ∈ Finset.range idx,
          if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 1 then 1 else 0) ∧
      W ≤ 800 * (lenST + 1) ∧
      D ≤ 350 * (Nat.clog 2 lenST + 1) + 50 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hM4 : ∀ q ∈ [1, 2], ∀ j, s4.mem (s4.arrEnv q) j = s.mem (s.arrEnv q) j := fun q hq j ↦ by
    have hq' : q ∈ [0, 1, 2] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega
    rw [hs4Arr q hq']; exact hs4Pres0 _ j (hFresh q hq')
  -- Step 1: `allocFill 7` (`is0`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 7) (var := 15) (countExpr := .reg 1)
      (valExpr := .eq (.load 2 (.load 1 (.reg 15))) (.const 0)) (s := s4)
      (WExpr.fits_reg (by rw [hs4E1]; omega))
      (fun i hi ↦ by
        have hil : i < lenST := by simpa [hs4E1] using hi
        rcases hST.1 i hil with ⟨_, v, _, hv, _⟩
        have hF1 : (WExpr.load 1 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hM4 1 (by decide), hv]
                have := v.isLt; omega)
        have hF2 : (WExpr.load 2 (.load 1 (.reg 15))).Fits w s4.mem s4.arrEnv
            (Function.update s4.env 15 i) :=
          WExpr.fits_load hF1
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM4 1 (by decide),
                hM4 2 (by decide), hv, hpVal v]; have := hp01 v; omega)
        exact ⟨by omega, WExpr.fits_eq (by omega) hF2 (WExpr.fits_const (c := 0) (by omega))⟩) with
    ⟨s5, hE5, hs5Sc, hs5Nx, hs5A7, hs5AOth, hs5E, hs5W, hs5O, _, _⟩
  have hs5Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦ hs5O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  -- Step 2: `call prefixSumProg` on `is0` → `arr 8 = pref0`
  let sc6 : PRAMState :=
    { mem := s5.mem
      env := fun q ↦ ([WExpr.reg 1].map (WExpr.eval w s5.mem s5.arrEnv s5.env)).getD q 0
      arrEnv := fun q ↦ s5.arrEnv ([7].getD q 0)
      scope := s5.nextArr :: s5.scope
      nextArr := 0 }
  have hsc6_0 : sc6.env 0 = lenST := by simp [sc6, hs5E, hs4E1]
  have hIs0Val : ∀ i < lenST, sc6.mem (sc6.arrEnv 0) i =
      if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 0 then 1 else 0 := fun i hi ↦ by
    change s5.mem (s5.arrEnv 7) i = _
    rw [hs5A7, hs5W i (by rw [WExpr.eval_reg, hs4E1]; exact hi)]
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_eq, Function.update_self, hM4 1 (by decide), hM4 2 (by decide)]
  have hSum0Le : ∑ i ∈ Finset.range lenST, sc6.mem (sc6.arrEnv 0) i ≤ lenST := by
    calc ∑ i ∈ Finset.range lenST, sc6.mem (sc6.arrEnv 0) i
        ≤ ∑ _i ∈ Finset.range lenST, 1 := Finset.sum_le_sum fun i hi ↦ by
            rw [hIs0Val i (Finset.mem_range.mp hi)]; split_ifs <;> omega
      _ = lenST := by simp
  rcases eval_prefixSumProg (w := w) (s := sc6) hw (by rw [hsc6_0]; omega)
      (by rw [hsc6_0]; omega) with
    ⟨sb6, W6, D6, _, _, hEb6, _, _, hsb6A0, hTb6, _, _, hsb6Mem, hW6, hD6⟩
  have hCall6 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [7])
    (retRegs := [4]) (retArrs := [8]) (body := prefixSumProg) (s := s5)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs5E, hs4E1]; omega)) hEb6
  set s6 : PRAMState :=
    { s5 with
      mem := sb6.mem
      env := writeRegs s5.env [4] ((List.range 1).map sb6.env)
      arrEnv := writeRegs s5.arrEnv [8] ((List.range 1).map sb6.arrEnv)
      nextArr := s5.nextArr + 1 }
  have hs6E1 : s6.env 1 = lenST := by simp [s6, List.range_one, hs5E, hs4E1]
  have hs6Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s6.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦
      (Eval.mem_eq_of_not_writes hEb6 fun hT ↦
        hNA (AllocUnder.mono (by omega) (hs5Sc ▸ AllocUnder.of_child (hTb6 aid j hT)))).trans
        (hs5Pres4 aid j hNA)
  have hM6 : ∀ q ∈ [1, 2], ∀ j, s6.mem (s6.arrEnv q) j = s.mem (s.arrEnv q) j := fun q hq j ↦ by
    have hq' : q ∈ [0, 1, 2] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega
    have h7 : q ≠ 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    have h8 : q ≠ 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    have hAq : s6.arrEnv q = s.arrEnv q := by
      simp only [s6, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
          List.map_nil, Function.update_of_ne h8]
      rw [hs5AOth q h7, hs4Arr q hq']
    rw [hAq, hs6Pres4 _ j (fun hA ↦ hFresh q hq' (hs4Sc ▸ AllocUnder.mono hs4Nx hA))]
    exact hs4Pres0 _ j (hFresh q hq')
  -- Step 3: `allocFill 9` (`is1`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 9) (var := 15) (countExpr := .reg 1)
      (valExpr := .eq (.load 2 (.load 1 (.reg 15))) (.const 1)) (s := s6)
      (WExpr.fits_reg (by rw [hs6E1]; omega))
      (fun i hi ↦ by
        have hil : i < lenST := by simpa [hs6E1] using hi
        rcases hST.1 i hil with ⟨_, v, _, hv, _⟩
        have hF1 : (WExpr.load 1 (.reg 15)).Fits w s6.mem s6.arrEnv (Function.update s6.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hM6 1 (by decide), hv]
                have := v.isLt; omega)
        have hF2 : (WExpr.load 2 (.load 1 (.reg 15))).Fits w s6.mem s6.arrEnv
            (Function.update s6.env 15 i) :=
          WExpr.fits_load hF1
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM6 1 (by decide),
                hM6 2 (by decide), hv, hpVal v]; have := hp01 v; omega)
        exact ⟨by omega, WExpr.fits_eq (by omega) hF2 (WExpr.fits_const (c := 1) (by omega))⟩) with
    ⟨s7, hE7, hs7Sc, hs7Nx, hs7A9, hs7AOth, hs7E, hs7W, hs7O, _, _⟩
  have hs7Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s7.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦ hs7O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  -- Step 4: `call prefixSumProg` on `is1` → `arr 10 = pref1`
  let sc8 : PRAMState :=
    { mem := s7.mem
      env := fun q ↦ ([WExpr.reg 1].map (WExpr.eval w s7.mem s7.arrEnv s7.env)).getD q 0
      arrEnv := fun q ↦ s7.arrEnv ([9].getD q 0)
      scope := s7.nextArr :: s7.scope
      nextArr := 0 }
  have hsc8_0 : sc8.env 0 = lenST := by simp [sc8, hs7E, hs6E1]
  have hIs1Val : ∀ i < lenST, sc8.mem (sc8.arrEnv 0) i =
      if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 1 then 1 else 0 := fun i hi ↦ by
    change s7.mem (s7.arrEnv 9) i = _
    rw [hs7A9, hs7W i (by rw [WExpr.eval_reg, hs6E1]; exact hi)]
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_eq, Function.update_self, hM6 1 (by decide), hM6 2 (by decide)]
  have hSum1Le : ∑ i ∈ Finset.range lenST, sc8.mem (sc8.arrEnv 0) i ≤ lenST := by
    calc ∑ i ∈ Finset.range lenST, sc8.mem (sc8.arrEnv 0) i
        ≤ ∑ _i ∈ Finset.range lenST, 1 := Finset.sum_le_sum fun i hi ↦ by
            rw [hIs1Val i (Finset.mem_range.mp hi)]; split_ifs <;> omega
      _ = lenST := by simp
  rcases eval_prefixSumProg (w := w) (s := sc8) hw (by rw [hsc8_0]; omega)
      (by rw [hsc8_0]; omega) with
    ⟨sb8, W8, D8, _, _, hEb8, _, _, hsb8A0, hTb8, _, _, hsb8Mem, hW8, hD8⟩
  have hCall8 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [9])
    (retRegs := [5]) (retArrs := [10]) (body := prefixSumProg) (s := s7)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs7E, hs6E1]; omega)) hEb8
  set s8 : PRAMState :=
    { s7 with
      mem := sb8.mem
      env := writeRegs s7.env [5] ((List.range 1).map sb8.env)
      arrEnv := writeRegs s7.arrEnv [10] ((List.range 1).map sb8.arrEnv)
      nextArr := s7.nextArr + 1 }
  have hs8Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s8.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦
      (Eval.mem_eq_of_not_writes hEb8 fun hT ↦
        hNA (AllocUnder.mono (by omega) (hs7Sc ▸ AllocUnder.of_child (hTb8 aid j hT)))).trans
        (hs7Pres6 aid j hNA)
  have hs8Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s8.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦
      (hs8Pres6 aid j fun hA ↦ by
        change AllocUnder s5.scope (s5.nextArr + 1) aid at hA
        rw [hs5Sc, hs5Nx] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs6Pres4 aid j hNA)
  refine ⟨s8, _, _, _, _, Eval.seq hE5 (Eval.seq hCall6 (Eval.seq hE7 hCall8)),
    by change s7.scope = s.scope; rw [hs7Sc]; exact hs5Sc.trans hs4Sc,
    by change s4.nextArr < s7.nextArr + 1; rw [hs7Nx]
       change s4.nextArr < s5.nextArr + 1 + 1 + 1; omega,
    by simp [s8, List.range_one, hs7E, hs6E1],
    by simp [s8, List.range_one, hs7E, s6, hs5E],
    by simp only [s8, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
        List.map_nil, Function.update_of_ne (by decide : (6 : ℕ) ≠ 10)]
       rw [hs7AOth 6 (by omega)]
       simp only [s6, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
           List.map_nil, Function.update_of_ne (by decide : (6 : ℕ) ≠ 8)]
       exact hs5AOth 6 (by omega),
    by have hA8 : s8.arrEnv 8 = sb6.arrEnv 0 := by
         simp only [s8, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
             List.map_nil, Function.update_of_ne (by decide : (8 : ℕ) ≠ 10)]
         rw [hs7AOth 8 (by omega)]; simp [s6, List.range_one]
       rw [hA8]
       exact fun hA ↦ not_allocUnder_succ_of_child hsb6A0 (by
         change AllocUnder s7.scope (s7.nextArr + 1) _ at hA
         rw [hs7Sc, hs7Nx] at hA
         exact AllocUnder.mono (by change s5.nextArr + 1 ≤ s5.nextArr + 1 + 1 + 1; omega) hA),
    by have hA10 : s8.arrEnv 10 = sb8.arrEnv 0 := by simp [s8, List.range_one]
       rw [hA10]; exact not_allocUnder_succ_of_child hsb8A0,
    hs8Pres4,
    fun idx hidx ↦ by
      have hA8 : s8.arrEnv 8 = sb6.arrEnv 0 := by
        simp only [s8, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
            List.map_nil, Function.update_of_ne (by decide : (8 : ℕ) ≠ 10)]
        rw [hs7AOth 8 (by omega)]; simp [s6, List.range_one]
      rw [hA8, hs8Pres6 _ idx (not_allocUnder_succ_of_child hsb6A0)]
      change sb6.mem (sb6.arrEnv 0) idx = _
      rw [hsb6Mem idx (by rw [hsc6_0]; exact hidx)]
      exact Finset.sum_congr rfl fun i hi ↦
        hIs0Val i (lt_of_lt_of_le (Finset.mem_range.mp hi) hidx),
    fun idx hidx ↦ by
      have hA10 : s8.arrEnv 10 = sb8.arrEnv 0 := by simp [s8, List.range_one]
      rw [hA10]; change sb8.mem (sb8.arrEnv 0) idx = _
      rw [hsb8Mem idx (by rw [hsc8_0]; exact hidx)]
      exact Finset.sum_congr rfl fun i hi ↦
        hIs1Val i (lt_of_lt_of_le (Finset.mem_range.mp hi) hidx),
    ?_, ?_⟩
  · rw [hsc6_0] at hW6; rw [hsc8_0] at hW8
    have hL4 : (WExpr.reg 1).eval w s4.mem s4.arrEnv s4.env = lenST := hs4E1
    have hL6 : (WExpr.reg 1).eval w s6.mem s6.arrEnv s6.env = lenST := hs6E1
    rw [hL4, hL6]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
    have hMl : max 1 lenST ≤ lenST + 1 := max_le (by omega) (by omega)
    omega
  · rw [hsc6_0] at hD6; rw [hsc8_0] at hD8
    simp
    omega

/-! ### Stage 3: Summing Squared Discrepancies (`lubyMISQsqSumProg`) & Full Assembly -/

private def lubyMISQsqSumProg : PRAMProg :=
  .seq (.allocFill 11 15 (.reg 3)
    (.ite (.lt (.add (.reg 15) (.const 1)) (.reg 3))
      (.load 6 (.add (.reg 15) (.const 1))) (.reg 1))) <|
  .seq (.allocFill 12 15 (.reg 3)
    (.sub (.load 8 (.load 11 (.reg 15))) (.load 8 (.load 6 (.reg 15))))) <|
  .seq (.allocFill 13 15 (.reg 3)
    (.sub (.load 10 (.load 11 (.reg 15))) (.load 10 (.load 6 (.reg 15))))) <|
  .seq (.allocFill 14 15 (.reg 3)
    (.add (.sub (.load 12 (.reg 15)) (.load 13 (.reg 15)))
      (.sub (.load 13 (.reg 15)) (.load 12 (.reg 15))))) <|
  .seq (.allocFill 15 15 (.reg 3) (.mul (.load 14 (.reg 15)) (.load 14 (.reg 15)))) <|
  .call [.reg 3] [15] [0] [16] prefixSumProg

/-- Complete strict-CREW PRAM program evaluating `misQsq H T U r p`.
Inputs: `env 0 = n_r`, `env 1 = lenST`, `env 2 = 2 ^ r` (`≥ 1`),
`arr 0 = estW`, `arr 1 = estV`, `arr 2 = pArr`.
Output: `env 0 = misQsq H T U r p`. -/
def lubyMISQsqProg : PRAMProg :=
  .seq lubyMISQsqRunsProg <|
  .seq lubyMISQsqPrefProg lubyMISQsqSumProg

private theorem eval_lubyMISQsqSumProg {w n_r lenST r : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {T U : Finset (Fin n_r)} {p : Fin n_r → ℕ} {s s8 : PRAMState}
    (hw : 4 ≤ w)
    (hBound : lenST * lenST + 16 * (n_r + lenST + 2) < 2 ^ w)
    (hs8Sc : s8.scope = s.scope) (_hs8Nx : s.nextArr ≤ s8.nextArr)
    (hs8E1 : s8.env 1 = lenST)
    (hs8E3 : s8.env 3 = filterCount (runStartP
      (fun i ↦ s.mem (s.arrEnv 0) i * (n_r + 1) + s.mem (s.arrEnv 1) i / 2 ^ r)) lenST)
    (hs8NA : ∀ q ∈ [6, 8, 10], ¬ AllocUnder s8.scope s8.nextArr (s8.arrEnv q))
    (hST : MISSortedST H T U lenST s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hpVal : ∀ v : Fin n_r, s.mem (s.arrEnv 2) v.1 = p v)
    (hs8Rs : ∀ g < filterCount (runStartP
        (fun i ↦ s.mem (s.arrEnv 0) i * (n_r + 1) + s.mem (s.arrEnv 1) i / 2 ^ r)) lenST,
      s8.mem (s8.arrEnv 6) g =
        runLo (fun i ↦ s.mem (s.arrEnv 0) i * (n_r + 1) + s.mem (s.arrEnv 1) i / 2 ^ r) lenST g)
    (hs8P0 : ∀ idx ≤ lenST, s8.mem (s8.arrEnv 8) idx =
      ∑ i ∈ Finset.range idx,
        if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 0 then 1 else 0)
    (hs8P1 : ∀ idx ≤ lenST, s8.mem (s8.arrEnv 10) idx =
      ∑ i ∈ Finset.range idx,
        if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 1 then 1 else 0) :
    ∃ s' W D R T_set,
      Eval .crew w lubyMISQsqSumProg s8 s' W D R T_set ∧
      s'.scope = s.scope ∧ s8.nextArr < s'.nextArr ∧
      s'.env 0 = misQsq H T U r p ∧
      (∀ aid j, ¬ AllocUnder s8.scope s8.nextArr aid → s'.mem aid j = s8.mem aid j) ∧
      W ≤ 500 * (lenST + 1) ∧
      D ≤ 200 * (Nat.clog 2 lenST + 1) + 80 := by
  let κ : ℕ → ℕ := fun i ↦ s.mem (s.arrEnv 0) i * (n_r + 1) + s.mem (s.arrEnv 1) i / 2 ^ r
  set numRuns := filterCount (runStartP κ) lenST
  change s8.env 3 = numRuns at hs8E3
  change ∀ g < numRuns, s8.mem (s8.arrEnv 6) g = runLo κ lenST g at hs8Rs
  have hNumLe : numRuns ≤ lenST := filterCount_le (runStartP κ) lenST
  have hP0Le : ∀ idx ≤ lenST, s8.mem (s8.arrEnv 8) idx ≤ lenST := fun idx hidx ↦ by
    rw [hs8P0 idx hidx]
    calc ∑ i ∈ Finset.range idx, (if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 0 then 1 else 0)
        ≤ ∑ _i ∈ Finset.range idx, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = idx := by simp
      _ ≤ lenST := hidx
  have hP1Le : ∀ idx ≤ lenST, s8.mem (s8.arrEnv 10) idx ≤ lenST := fun idx hidx ↦ by
    rw [hs8P1 idx hidx]
    calc ∑ i ∈ Finset.range idx, (if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 1 then 1 else 0)
        ≤ ∑ _i ∈ Finset.range idx, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = idx := by simp
      _ ≤ lenST := hidx
  -- Step 1: `allocFill 11` (`hi[g] = runHi κ lenST g`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 11) (var := 15) (countExpr := .reg 3)
      (valExpr := .ite (.lt (.add (.reg 15) (.const 1)) (.reg 3))
        (.load 6 (.add (.reg 15) (.const 1))) (.reg 1))
      (s := s8) (WExpr.fits_reg (by rw [hs8E3]; omega))
      (fun g hg ↦ by
        have hgn : g < numRuns := by simpa [hs8E3] using hg
        have hFG1 : (WExpr.add (.reg 15) (.const 1)).Fits w s8.mem s8.arrEnv
            (Function.update s8.env 15 g) :=
          WExpr.fits_add (WExpr.fits_reg (by simp; omega)) (WExpr.fits_const (c := 1) (by omega))
            (by simp; omega)
        refine ⟨by omega, WExpr.fits_lt (by omega) hFG1
          (WExpr.fits_reg (by simp [hs8E3]; omega)), ?_⟩
        split_ifs with hc
        · have hSucc : g + 1 < numRuns := by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt,
                WordBinOp.eval_add, Function.update_self,
                Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), hs8E3] at hc
            by_contra hNot; simp [hNot] at hc
          exact WExpr.fits_load hFG1 (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                Function.update_self,
                hs8Rs (g + 1) hSucc]; have := runLo_lt_len κ lenST (g + 1) hSucc; omega)
        · exact WExpr.fits_reg (by simp [hs8E1]; omega)) with
    ⟨s9, hE9, hs9Sc, hs9Nx, hs9A11, hs9AOth, hs9E, hs9W, hs9O, _, _⟩
  have hs9Pres8 : ∀ aid j, ¬ AllocUnder s8.scope s8.nextArr aid → s9.mem aid j = s8.mem aid j :=
    fun aid j hNA ↦ hs9O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs9Hi : ∀ g < numRuns, s9.mem (s9.arrEnv 11) g = runHi κ lenST g := fun g hg ↦ by
    rw [hs9A11, hs9W g (by rw [WExpr.eval_reg, hs8E3]; exact hg)]
    simp only [WExpr.eval_ite, WExpr.eval_binop, WExpr.eval_load, WExpr.eval_reg,
        WExpr.eval_const, WordBinOp.eval_lt, WordBinOp.eval_add,
        Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs8E3, hs8E1]
    by_cases hS : g + 1 < numRuns
    · rw [runHi_eq_runLo hS]; simp [hS, hs8Rs (g + 1) hS]
    · rw [runHi_eq_len hS]; simp [hS]
  have hs9M6 : ∀ g < numRuns, s9.mem (s9.arrEnv 6) g = runLo κ lenST g := fun g hg ↦ by
    rw [hs9AOth 6 (by omega), hs9Pres8 _ g (hs8NA 6 (by decide))]; exact hs8Rs g hg
  have hs9M8 : ∀ idx ≤ lenST, s9.mem (s9.arrEnv 8) idx = s8.mem (s8.arrEnv 8) idx := fun idx _ ↦ by
    rw [hs9AOth 8 (by omega), hs9Pres8 _ idx (hs8NA 8 (by decide))]
  -- Step 2: `allocFill 12` (`c0[g]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 12) (var := 15) (countExpr := .reg 3)
      (valExpr := .sub (.load 8 (.load 11 (.reg 15))) (.load 8 (.load 6 (.reg 15)))) (s := s9)
      (WExpr.fits_reg (by rw [hs9E, hs8E3]; omega))
      (fun g hg ↦ by
        have hgn : g < numRuns := by simpa [hs9E, hs8E3] using hg
        have hBd := runLo_lt_runHi_le κ lenST g hgn
        have hF11 : (WExpr.load 11 (.reg 15)).Fits w s9.mem s9.arrEnv
            (Function.update s9.env 15 g) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs9Hi g hgn]; omega)
        have hF6 : (WExpr.load 6 (.reg 15)).Fits w s9.mem s9.arrEnv (Function.update s9.env 15 g) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs9M6 g hgn]; omega)
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_load hF11 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs9Hi g hgn,
                hs9M8 _ hBd.2]
            have := hP0Le _ hBd.2; omega))
          (WExpr.fits_load hF6 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs9M6 g hgn,
                hs9M8 _ (le_trans (le_of_lt hBd.1) hBd.2)]
            have := hP0Le _ (le_trans (le_of_lt hBd.1) hBd.2); omega))⟩) with
    ⟨s10, hE10, hs10Sc, hs10Nx, hs10A12, hs10AOth, hs10E, hs10W, hs10O, _, _⟩
  have hs10Pres9 : ∀ aid j, ¬ AllocUnder s9.scope s9.nextArr aid → s10.mem aid j = s9.mem aid j :=
    fun aid j hNA ↦ hs10O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs10Hi : ∀ g < numRuns, s10.mem (s10.arrEnv 11) g = runHi κ lenST g := fun g hg ↦ by
    rw [hs10AOth 11 (by omega), hs9A11,
      hs10Pres9 _ g (by rw [hs9Sc, hs9Nx]; exact not_allocUnder_cons_of_lt (by omega))]
    exact hs9A11 ▸ hs9Hi g hg
  have hs10M6 : ∀ g < numRuns, s10.mem (s10.arrEnv 6) g = runLo κ lenST g := fun g hg ↦ by
    rw [hs10AOth 6 (by omega),
      hs10Pres9 _ g (fun hA ↦ hs8NA 6 (by decide) (by
        rw [hs9AOth 6 (by omega), hs9Sc, hs9Nx] at hA; exact AllocUnder.mono (by omega) hA))]
    exact hs9M6 g hg
  have hs10M10 : ∀ idx ≤ lenST, s10.mem (s10.arrEnv 10) idx = s8.mem (s8.arrEnv 10) idx :=
    fun idx _ ↦ by
      rw [hs10AOth 10 (by omega), hs9AOth 10 (by omega),
        hs10Pres9 _ idx (fun hA ↦ hs8NA 10 (by decide)
          (by rw [hs9Sc, hs9Nx] at hA; exact AllocUnder.mono (by omega) hA)),
        hs9Pres8 _ idx (hs8NA 10 (by decide))]
  have hs10C0 : ∀ g < numRuns, s10.mem (s10.arrEnv 12) g =
      ∑ i ∈ Finset.Ico (runLo κ lenST g) (runHi κ lenST g),
        if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 0 then 1 else 0 := fun g hg ↦ by
    have hBd := runLo_lt_runHi_le κ lenST g hg
    rw [hs10A12, hs10W g (by rw [WExpr.eval_reg, hs9E, hs8E3]; exact hg)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub,
        Function.update_self, hs9Hi g hg, hs9M6 g hg, hs9M8 _ hBd.2,
        hs9M8 _ (le_trans (le_of_lt hBd.1) hBd.2), hs8P0 _ hBd.2,
        hs8P0 _ (le_trans (le_of_lt hBd.1) hBd.2)]
    exact sum_range_sub_eq_sum_Ico _ (le_of_lt hBd.1)
  -- Step 3: `allocFill 13` (`c1[g]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 13) (var := 15) (countExpr := .reg 3)
      (valExpr := .sub (.load 10 (.load 11 (.reg 15))) (.load 10 (.load 6 (.reg 15)))) (s := s10)
      (WExpr.fits_reg (by rw [hs10E, hs9E, hs8E3]; omega))
      (fun g hg ↦ by
        have hgn : g < numRuns := by simpa [hs10E, hs9E, hs8E3] using hg
        have hBd := runLo_lt_runHi_le κ lenST g hgn
        have hF11 : (WExpr.load 11 (.reg 15)).Fits w s10.mem s10.arrEnv
            (Function.update s10.env 15 g) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs10Hi g hgn]; omega)
        have hF6 : (WExpr.load 6 (.reg 15)).Fits w s10.mem s10.arrEnv
            (Function.update s10.env 15 g) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs10M6 g hgn]; omega)
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_load hF11 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs10Hi g hgn,
                hs10M10 _ hBd.2]
            have := hP1Le _ hBd.2; omega))
          (WExpr.fits_load hF6 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs10M6 g hgn,
                hs10M10 _ (le_trans (le_of_lt hBd.1) hBd.2)]
            have := hP1Le _ (le_trans (le_of_lt hBd.1) hBd.2); omega))⟩) with
    ⟨s11, hE11, hs11Sc, hs11Nx, hs11A13, hs11AOth, hs11E, hs11W, hs11O, _, _⟩
  have hs11Pres10 : ∀ aid j, ¬ AllocUnder s10.scope s10.nextArr aid →
      s11.mem aid j = s10.mem aid j :=
    fun aid j hNA ↦ hs11O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs11C0 : ∀ g < numRuns, s11.mem (s11.arrEnv 12) g =
      ∑ i ∈ Finset.Ico (runLo κ lenST g) (runHi κ lenST g),
        if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 0 then 1 else 0 := fun g hg ↦ by
    rw [hs11AOth 12 (by omega), hs10A12,
      hs11Pres10 _ g (by rw [hs10Sc, hs10Nx]; exact not_allocUnder_cons_of_lt (by omega))]
    exact hs10A12 ▸ hs10C0 g hg
  have hs11C1 : ∀ g < numRuns, s11.mem (s11.arrEnv 13) g =
      ∑ i ∈ Finset.Ico (runLo κ lenST g) (runHi κ lenST g),
        if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 1 then 1 else 0 := fun g hg ↦ by
    have hBd := runLo_lt_runHi_le κ lenST g hg
    rw [hs11A13, hs11W g (by rw [WExpr.eval_reg, hs10E, hs9E, hs8E3]; exact hg)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub,
        Function.update_self, hs10Hi g hg, hs10M6 g hg, hs10M10 _ hBd.2,
        hs10M10 _ (le_trans (le_of_lt hBd.1) hBd.2), hs8P1 _ hBd.2,
        hs8P1 _ (le_trans (le_of_lt hBd.1) hBd.2)]
    exact sum_range_sub_eq_sum_Ico _ (le_of_lt hBd.1)
  have hC01Le : ∀ g < numRuns,
      s11.mem (s11.arrEnv 12) g ≤ runHi κ lenST g - runLo κ lenST g ∧
      s11.mem (s11.arrEnv 13) g ≤ runHi κ lenST g - runLo κ lenST g := fun g hg ↦ by
    constructor
    · rw [hs11C0 g hg]
      calc ∑ i ∈ Finset.Ico (runLo κ lenST g) (runHi κ lenST g),
            (if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 0 then 1 else 0)
          ≤ ∑ _i ∈ Finset.Ico (runLo κ lenST g) (runHi κ lenST g), 1 :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
        _ = runHi κ lenST g - runLo κ lenST g := by simp
    · rw [hs11C1 g hg]
      calc ∑ i ∈ Finset.Ico (runLo κ lenST g) (runHi κ lenST g),
            (if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 1 then 1 else 0)
          ≤ ∑ _i ∈ Finset.Ico (runLo κ lenST g) (runHi κ lenST g), 1 :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
        _ = runHi κ lenST g - runLo κ lenST g := by simp
  -- Step 4: `allocFill 14` (`diff[g] = |c0[g] - c1[g]|`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 14) (var := 15) (countExpr := .reg 3)
      (valExpr := .add (.sub (.load 12 (.reg 15)) (.load 13 (.reg 15)))
        (.sub (.load 13 (.reg 15)) (.load 12 (.reg 15))))
      (s := s11) (WExpr.fits_reg (by rw [hs11E, hs10E, hs9E, hs8E3]; omega))
      (fun g hg ↦ by
        have hgn : g < numRuns := by simpa [hs11E, hs10E, hs9E, hs8E3] using hg
        have hBd := runLo_lt_runHi_le κ lenST g hgn
        have hLe := hC01Le g hgn
        have hF12 : (WExpr.load 12 (.reg 15)).Fits w s11.mem s11.arrEnv
            (Function.update s11.env 15 g) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]; omega)
        have hF13 : (WExpr.load 13 (.reg 15)).Fits w s11.mem s11.arrEnv
            (Function.update s11.env 15 g) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]; omega)
        exact ⟨by omega, WExpr.fits_add (WExpr.fits_sub hF12 hF13) (WExpr.fits_sub hF13 hF12)
          (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub,
              Function.update_self]; omega)⟩) with
    ⟨s12, hE12, hs12Sc, hs12Nx, hs12A14, hs12AOth, hs12E, hs12W, hs12O, _, _⟩
  have hs12Pres11 : ∀ aid j, ¬ AllocUnder s11.scope s11.nextArr aid →
      s12.mem aid j = s11.mem aid j :=
    fun aid j hNA ↦ hs12O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs12Diff : ∀ g < numRuns, s12.mem (s12.arrEnv 14) g =
      ((s11.mem (s11.arrEnv 12) g : ℤ) - (s11.mem (s11.arrEnv 13) g : ℤ)).natAbs := fun g hg ↦ by
    rw [hs12A14, hs12W g (by rw [WExpr.eval_reg, hs11E, hs10E, hs9E, hs8E3]; exact hg)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
        WordBinOp.eval_sub, Function.update_self]
    exact nat_abs_diff_eq _ _
  -- Step 5: `allocFill 15` (`sq[g] = diff[g] * diff[g]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 15) (var := 15) (countExpr := .reg 3)
      (valExpr := .mul (.load 14 (.reg 15)) (.load 14 (.reg 15))) (s := s12)
      (WExpr.fits_reg (by rw [hs12E, hs11E, hs10E, hs9E, hs8E3]; omega))
      (fun g hg ↦ by
        have hgn : g < numRuns := by simpa [hs12E, hs11E, hs10E, hs9E, hs8E3] using hg
        have hBd := runLo_lt_runHi_le κ lenST g hgn
        have hLe := hC01Le g hgn
        have hDiffLe : s12.mem (s12.arrEnv 14) g ≤ lenST := by rw [hs12Diff g hgn]; omega
        have hF14 : (WExpr.load 14 (.reg 15)).Fits w s12.mem s12.arrEnv
            (Function.update s12.env 15 g) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]; omega)
        have hSqLe : s12.mem (s12.arrEnv 14) g * s12.mem (s12.arrEnv 14) g ≤ lenST * lenST :=
          Nat.mul_le_mul hDiffLe hDiffLe
        exact ⟨by omega, WExpr.fits_mul hF14 hF14
          (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self]; omega)⟩) with
    ⟨s13, hE13, hs13Sc, hs13Nx, hs13A15, hs13AOth, hs13E, hs13W, hs13O, _, _⟩
  have hs13Pres12 : ∀ aid j, ¬ AllocUnder s12.scope s12.nextArr aid →
      s13.mem aid j = s12.mem aid j :=
    fun aid j hNA ↦ hs13O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  -- Step 6: `call prefixSumProg` on `sq[0..numRuns)` → `env 0 = misQsq H T U r p`
  let sc14 : PRAMState :=
    { mem := s13.mem
      env := fun q ↦ ([WExpr.reg 3].map (WExpr.eval w s13.mem s13.arrEnv s13.env)).getD q 0
      arrEnv := fun q ↦ s13.arrEnv ([15].getD q 0)
      scope := s13.nextArr :: s13.scope
      nextArr := 0 }
  have hsc14_0 : sc14.env 0 = numRuns := by
    simp [sc14, hs13E, hs12E, hs11E, hs10E, hs9E, hs8E3]
  have hSumQsq : ∑ g ∈ Finset.range numRuns, sc14.mem (sc14.arrEnv 0) g = misQsq H T U r p := by
    let F : Finset ℕ → ℕ := fun I ↦
      let c0 := (I.filter fun i ↦ s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 0).card
      let c1 := (I.filter fun i ↦ s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = 1).card
      ((c0 : ℤ) - (c1 : ℤ)).natAbs ^ 2
    have hTerm : ∀ g < numRuns, sc14.mem (sc14.arrEnv 0) g =
        F (Finset.Ico (runLo κ lenST g) (runHi κ lenST g)) := fun g hg ↦ by
      change s13.mem (s13.arrEnv 15) g = _
      rw [hs13A15, hs13W g (by rw [WExpr.eval_reg, hs12E, hs11E, hs10E, hs9E, hs8E3]; exact hg)]
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
          Function.update_self, hs12Diff g hg, hs11C0 g hg, hs11C1 g hg, F, Finset.card_filter, sq]
    rw [Finset.sum_congr rfl fun g hg ↦ hTerm g (Finset.mem_range.mp hg)]
    let Skeys : Finset ℕ :=
      (T ×ˢ Finset.range (n_r + 1)).image (fun q ↦ q.1.1 * (n_r + 1) + q.2)
    have hCov : ∀ i < lenST, κ i ∈ Skeys := fun i hi ↦ by
      rcases hST.1 i hi with ⟨wi, vi, hwi, hvi, hwT, _⟩
      have hDiv : vi.1 / 2 ^ r < n_r + 1 :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (by have := vi.isLt; omega)
      exact Finset.mem_image.mpr ⟨(wi, vi.1 / 2 ^ r),
        Finset.mem_product.mpr ⟨hwT, Finset.mem_range.mpr hDiv⟩, by simp [κ, hwi, hvi]⟩
    rw [sum_runs_eq_sum_keys (misQsq_key_mono hST) Skeys hCov F (by simp [F])]
    have hInj : ∀ a ∈ T ×ˢ Finset.range (n_r + 1), ∀ b ∈ T ×ˢ Finset.range (n_r + 1),
        a.1.1 * (n_r + 1) + a.2 = b.1.1 * (n_r + 1) + b.2 → a = b := fun a ha b hb hEq ↦ by
      have ha2 : a.2 < n_r + 1 := Finset.mem_range.mp (Finset.mem_product.mp ha).2
      have hb2 : b.2 < n_r + 1 := Finset.mem_range.mp (Finset.mem_product.mp hb).2
      have h1 : a.1.1 = b.1.1 := by
        have := congrArg (· / (n_r + 1)) hEq
        rw [mul_comm a.1.1, mul_comm b.1.1] at this
        rwa [Nat.mul_add_div (Nat.succ_pos n_r), Nat.mul_add_div (Nat.succ_pos n_r),
          Nat.div_eq_of_lt ha2, Nat.div_eq_of_lt hb2, add_zero, add_zero] at this
      have h2 : a.2 = b.2 := by
        have := congrArg (· % (n_r + 1)) hEq
        rw [mul_comm a.1.1, mul_comm b.1.1] at this
        rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at this
      exact Prod.ext (Fin.ext h1) h2
    rw [Finset.sum_image hInj, Finset.sum_product]
    refine Finset.sum_congr rfl fun w' hw'T ↦ Finset.sum_congr rfl fun blk hblk ↦ ?_
    have hblkLt : blk < n_r + 1 := Finset.mem_range.mp hblk
    have hFiberBit : ∀ bit : ℕ,
        (((Finset.range lenST).filter fun i ↦ κ i = w'.1 * (n_r + 1) + blk).filter
          fun i ↦ s.mem (s.arrEnv 2) (s.mem (s.arrEnv 1) i) = bit).card =
        (U.filter fun v ↦ misEdgeLt H v w' ∧ v.1 / 2 ^ r = blk ∧ p v = bit).card := fun bit ↦ by
      refine Finset.card_bij
        (fun i hi ↦
          have hEx := hST.1 i
            (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
          ⟨s.mem (s.arrEnv 1) i, by rcases hEx with ⟨_, v, _, hv, _⟩; rw [hv]; exact v.isLt⟩)
        (fun i hi ↦ by
          rcases Finset.mem_filter.mp hi with ⟨hIn, hBit⟩
          rcases Finset.mem_filter.mp hIn with ⟨hiR, hKi⟩
          rcases hST.1 i (Finset.mem_range.mp hiR) with ⟨w0, v0, hw0, hv0, _, hvU, hori⟩
          have hDivLt : v0.1 / 2 ^ r < n_r + 1 :=
            lt_of_le_of_lt (Nat.div_le_self _ _) (by have := v0.isLt; omega)
          have hW0Eq : w0 = w' := Fin.ext (by
            have hK' : w0.1 * (n_r + 1) + v0.1 / 2 ^ r = w'.1 * (n_r + 1) + blk := by
              simpa [κ, hw0, hv0] using hKi
            have := congrArg (· / (n_r + 1)) hK'
            rw [mul_comm w0.1, mul_comm w'.1] at this
            rwa [Nat.mul_add_div (Nat.succ_pos n_r), Nat.mul_add_div (Nat.succ_pos n_r),
              Nat.div_eq_of_lt hDivLt, Nat.div_eq_of_lt hblkLt, add_zero, add_zero] at this)
          have hBlkEq : v0.1 / 2 ^ r = blk := by
            have hK' : w0.1 * (n_r + 1) + v0.1 / 2 ^ r = w'.1 * (n_r + 1) + blk := by
              simpa [κ, hw0, hv0] using hKi
            have := congrArg (· % (n_r + 1)) hK'
            rw [mul_comm w0.1, mul_comm w'.1] at this
            rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hDivLt,
              Nat.mod_eq_of_lt hblkLt] at this
          subst hW0Eq
          have hVeq : (⟨s.mem (s.arrEnv 1) i, by rw [hv0]; exact v0.isLt⟩ : Fin n_r) = v0 :=
            Fin.ext hv0
          rw [hVeq]; refine Finset.mem_filter.mpr ⟨hvU, hori, hBlkEq, ?_⟩
          rw [← hpVal v0, ← hv0]; exact hBit)
        (fun i₁ h1 i₂ h2 hEq ↦ by
          have h1R := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
          have h2R := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
          have hK1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hK2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          rcases hST.1 i₁ h1R with ⟨w₁, v₁, hw₁, hv₁, _⟩
          rcases hST.1 i₂ h2R with ⟨w₂, v₂, hw₂, hv₂, _⟩
          have hvEq : s.mem (s.arrEnv 1) i₁ = s.mem (s.arrEnv 1) i₂ := by
            have := congrArg Fin.val hEq; simpa using this
          have hW1Eq : w₁.1 = w'.1 := by
            have hD1 : v₁.1 / 2 ^ r < n_r + 1 :=
              lt_of_le_of_lt (Nat.div_le_self _ _) (by have := v₁.isLt; omega)
            have hK' : w₁.1 * (n_r + 1) + v₁.1 / 2 ^ r = w'.1 * (n_r + 1) + blk := by
              simpa [κ, hw₁, hv₁] using hK1
            have := congrArg (· / (n_r + 1)) hK'
            rw [mul_comm w₁.1, mul_comm w'.1] at this
            rwa [Nat.mul_add_div (Nat.succ_pos n_r), Nat.mul_add_div (Nat.succ_pos n_r),
              Nat.div_eq_of_lt hD1, Nat.div_eq_of_lt hblkLt, add_zero, add_zero] at this
          have hW2Eq : w₂.1 = w'.1 := by
            have hD2 : v₂.1 / 2 ^ r < n_r + 1 :=
              lt_of_le_of_lt (Nat.div_le_self _ _) (by have := v₂.isLt; omega)
            have hK' : w₂.1 * (n_r + 1) + v₂.1 / 2 ^ r = w'.1 * (n_r + 1) + blk := by
              simpa [κ, hw₂, hv₂] using hK2
            have := congrArg (· / (n_r + 1)) hK'
            rw [mul_comm w₂.1, mul_comm w'.1] at this
            rwa [Nat.mul_add_div (Nat.succ_pos n_r), Nat.mul_add_div (Nat.succ_pos n_r),
              Nat.div_eq_of_lt hD2, Nat.div_eq_of_lt hblkLt, add_zero, add_zero] at this
          rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
          · have := hST.2.1 i₁ i₂ hlt h2R; rw [hw₁, hw₂, hW1Eq, hW2Eq, hvEq] at this; omega
          · rfl
          · have := hST.2.1 i₂ i₁ hgt h1R; rw [hw₁, hw₂, hW1Eq, hW2Eq, hvEq] at this; omega)
        (fun v hv ↦ by
          rcases Finset.mem_filter.mp hv with ⟨hvU, hori, hDiv, hBit⟩
          rcases hST.2.2 w' hw'T v hvU hori with ⟨i, hi, hwi, hvi⟩
          refine ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by simp [κ, hwi, hvi, hDiv]⟩,
             by rw [hvi, hpVal v]; exact hBit⟩, Fin.ext hvi⟩)
    simp only [F]
    have hF0 := hFiberBit 0; have hF1 := hFiberBit 1
    dsimp only [κ] at hF0 hF1
    rw [hF0, hF1]
  have hQsqLe : misQsq H T U r p ≤ lenST * lenST := by
    rw [← hSumQsq]
    have hLe : ∀ g ∈ Finset.range numRuns, sc14.mem (sc14.arrEnv 0) g ≤
        (runHi κ lenST g - runLo κ lenST g) * lenST := fun g hg ↦ by
      have hgn := Finset.mem_range.mp hg
      have hBd := runLo_lt_runHi_le κ lenST g hgn
      have hC := hC01Le g hgn
      change s13.mem (s13.arrEnv 15) g ≤ _
      rw [hs13A15, hs13W g (by rw [WExpr.eval_reg, hs12E, hs11E, hs10E, hs9E, hs8E3]; exact hgn)]
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
          Function.update_self, hs12Diff g hgn]
      have hD1 : ((s11.mem (s11.arrEnv 12) g : ℤ) - (s11.mem (s11.arrEnv 13) g : ℤ)).natAbs ≤
          runHi κ lenST g - runLo κ lenST g := by omega
      have hD2 : ((s11.mem (s11.arrEnv 12) g : ℤ) - (s11.mem (s11.arrEnv 13) g : ℤ)).natAbs ≤
          lenST := by omega
      exact Nat.mul_le_mul hD1 hD2
    calc ∑ g ∈ Finset.range numRuns, sc14.mem (sc14.arrEnv 0) g
        ≤ ∑ g ∈ Finset.range numRuns, (runHi κ lenST g - runLo κ lenST g) * lenST :=
          Finset.sum_le_sum hLe
      _ = (∑ g ∈ Finset.range numRuns, (Finset.Ico (runLo κ lenST g) (runHi κ lenST g)).card) *
            lenST := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ ↦ by simp [Nat.card_Ico]
      _ ≤ lenST * lenST := by
          refine Nat.mul_le_mul_right lenST ?_
          have hCov : ∀ i < lenST, κ i ∈ (Finset.range lenST).image κ := fun i hi ↦
            Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
          rw [sum_runs_eq_sum_keys (misQsq_key_mono hST) ((Finset.range lenST).image κ) hCov
            Finset.card (by simp)]
          rw [← Finset.card_biUnion (fun x _ y _ hne ↦
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
          have hSub : ((Finset.range lenST).image κ).biUnion
              (fun x ↦ (Finset.range lenST).filter fun i ↦ κ i = x) ⊆ Finset.range lenST := by
            intro i hi
            rcases Finset.mem_biUnion.mp hi with ⟨_, _, hM⟩
            exact (Finset.mem_filter.mp hM).1
          exact le_trans (Finset.card_le_card hSub) (by simp)
  rcases eval_prefixSumProg (w := w) (s := sc14) hw (by rw [hsc14_0]; omega)
      (by rw [hsc14_0, hSumQsq]; omega) with
    ⟨sb14, W14, D14, _, _, hEb14, _, _, _, hTb14, _, hsb14E0, _, hW14, hD14⟩
  have hCall14 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 3]) (arrArgs := [15])
    (retRegs := [0]) (retArrs := [16]) (body := prefixSumProg) (s := s13)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs13E, hs12E, hs11E, hs10E, hs9E, hs8E3]; omega)) hEb14
  set s14 : PRAMState :=
    { s13 with
      mem := sb14.mem
      env := writeRegs s13.env [0] ((List.range 1).map sb14.env)
      arrEnv := writeRegs s13.arrEnv [16] ((List.range 1).map sb14.arrEnv)
      nextArr := s13.nextArr + 1 }
  have hs14Pres8 : ∀ aid j, ¬ AllocUnder s8.scope s8.nextArr aid → s14.mem aid j = s8.mem aid j :=
    fun aid j hNA ↦
      (Eval.mem_eq_of_not_writes hEb14 fun hT ↦
        hNA (by have h1 := AllocUnder.of_child (hTb14 aid j hT)
                rw [hs13Sc, hs12Sc, hs11Sc, hs10Sc, hs9Sc] at h1
                exact AllocUnder.mono (by omega) h1)).trans
      ((hs13Pres12 aid j fun hA ↦
        hNA (by rw [hs12Sc, hs11Sc, hs10Sc, hs9Sc] at hA
                exact AllocUnder.mono (by omega) hA)).trans
      ((hs12Pres11 aid j fun hA ↦
        hNA (by rw [hs11Sc, hs10Sc, hs9Sc] at hA; exact AllocUnder.mono (by omega) hA)).trans
      ((hs11Pres10 aid j fun hA ↦
        hNA (by rw [hs10Sc, hs9Sc] at hA; exact AllocUnder.mono (by omega) hA)).trans
      ((hs10Pres9 aid j fun hA ↦
        hNA (by rw [hs9Sc] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs9Pres8 aid j hNA)))))
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISQsqSumProg s8 s14 _ _ R T :=
    ⟨_, _, Eval.seq hE9 (Eval.seq hE10 (Eval.seq hE11 (Eval.seq hE12 (Eval.seq hE13 hCall14))))⟩
  refine ⟨s14, _, _, Rall, Tall, hAll,
    by change s13.scope = s.scope; rw [hs13Sc, hs12Sc, hs11Sc, hs10Sc, hs9Sc]; exact hs8Sc,
    by change s8.nextArr < s13.nextArr + 1; omega,
    by simp only [s14, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
        List.map_nil, Function.update_self]
       rw [hsb14E0, hsc14_0, hSumQsq],
    hs14Pres8, ?_, ?_⟩
  · rw [hsc14_0] at hW14
    have hL8 : (WExpr.reg 3).eval w s8.mem s8.arrEnv s8.env = numRuns := hs8E3
    have hL9 : (WExpr.reg 3).eval w s9.mem s9.arrEnv s9.env = numRuns := by
      rw [WExpr.eval_reg, hs9E, hs8E3]
    have hL10 : (WExpr.reg 3).eval w s10.mem s10.arrEnv s10.env = numRuns := by
      rw [WExpr.eval_reg, hs10E, hs9E, hs8E3]
    have hL11 : (WExpr.reg 3).eval w s11.mem s11.arrEnv s11.env = numRuns := by
      rw [WExpr.eval_reg, hs11E, hs10E, hs9E, hs8E3]
    have hL12 : (WExpr.reg 3).eval w s12.mem s12.arrEnv s12.env = numRuns := by
      rw [WExpr.eval_reg, hs12E, hs11E, hs10E, hs9E, hs8E3]
    rw [hL8, hL9, hL10, hL11, hL12]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hMr : max 1 numRuns ≤ lenST + 1 := max_le (by omega) (by omega)
    omega
  · rw [hsc14_0] at hD14
    have hC : Nat.clog 2 numRuns ≤ Nat.clog 2 lenST := Nat.clog_mono_right 2 hNumLe
    simp
    omega

/-- Exact strict-CREW specification of `lubyMISQsqProg`. -/
theorem eval_lubyMISQsqProg {w n_r lenST r : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {T U : Finset (Fin n_r)} {p : Fin n_r → ℕ} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : lenST * lenST + (n_r + 1) * (n_r + 1) + 2 ^ r + 16 * (n_r + lenST + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = lenST) (he2 : s.env 2 = 2 ^ r)
    (hFresh : ∀ q ∈ [0, 1, 2], ¬ AllocUnder s.scope s.nextArr (s.arrEnv q))
    (hST : MISSortedST H T U lenST s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hpVal : ∀ v : Fin n_r, s.mem (s.arrEnv 2) v.1 = p v)
    (hp01 : ∀ v : Fin n_r, p v ≤ 1) :
    ∃ s' W D R T_set,
      Eval .crew w lubyMISQsqProg s s' W D R T_set ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = misQsq H T U r p ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      W ≤ 1800 * (lenST + 1) ∧
      D ≤ 750 * (Nat.clog 2 lenST + 1) + 200 := by
  rcases eval_lubyMISQsqRunsProg (T := T) (U := U) hw (by omega) he0 he1 he2 hFresh hST with
    ⟨s4, W1, D1, _, _, hE1, hs4Sc, hs4Nx, hs4E1, hs4E3, hs4Arr, _, hs4A6NA, hs4Pres0,
      hs4Rs, hW1, hD1⟩
  rcases eval_lubyMISQsqPrefProg (T := T) (U := U) (p := p) hw (by omega) hs4Sc (by omega) hs4E1
      hs4Arr hFresh hs4Pres0 hST hpVal hp01 with
    ⟨s8, W2, D2, _, _, hE2, hs8Sc, hs8Nx, hs8E1, hs8E3, hs8A6, hs8NA8, hs8NA10, hs8Pres4,
      hs8P0, hs8P1, hW2, hD2⟩
  have hs8Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s8.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs8Pres4 aid j fun hA ↦
        hNA (by rw [hs4Sc, hs4Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs4Pres0 aid j hNA)
  have hs8NA : ∀ q ∈ [6, 8, 10], ¬ AllocUnder s8.scope s8.nextArr (s8.arrEnv q) := fun q hq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [hs8A6, hs8Sc, ← hs4Sc]
      exact fun hA ↦ hs4A6NA (AllocUnder.mono (le_of_lt hs8Nx) hA)
    · exact hs8NA8
    · exact hs8NA10
  have hs8Rs : ∀ g < filterCount (runStartP
      (fun i ↦ s.mem (s.arrEnv 0) i * (n_r + 1) + s.mem (s.arrEnv 1) i / 2 ^ r)) lenST,
      s8.mem (s8.arrEnv 6) g =
        runLo (fun i ↦ s.mem (s.arrEnv 0) i * (n_r + 1) + s.mem (s.arrEnv 1) i / 2 ^ r) lenST g :=
    fun g hg ↦ by rw [hs8A6, hs8Pres4 _ g hs4A6NA]; exact hs4Rs g hg
  rcases eval_lubyMISQsqSumProg (T := T) (U := U) (p := p) hw (by omega) hs8Sc (by omega) hs8E1
      (hs8E3.trans hs4E3) hs8NA hST hpVal hs8Rs hs8P0 hs8P1 with
    ⟨s', W3, D3, _, _, hE3, hs'Sc, hs'Nx, hs'E0, hs'Pres8, hW3, hD3⟩
  refine ⟨s', _, _, _, _, Eval.seq hE1 (Eval.seq hE2 hE3), hs'Sc, by omega, hs'E0,
    fun aid j hNA ↦
      (hs'Pres8 aid j fun hA ↦ hNA (hs8Sc ▸ AllocUnder.mono (by omega) hA)).trans
        (hs8Pres0 aid j hNA),
    by omega, by omega⟩

end Papers.arxiv_2608_08296
