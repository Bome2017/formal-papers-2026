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

public import Papers.arxiv_2608_08296.AggregateLevel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Aggregate Sparsification Level-`0` Initialization

This module implements the level-`0` initialization subroutine `aggInitProg` (decomposed into
`aggInitGraphProg`, `aggInitSplitProg`, and `aggInitPoolProg`) for
`Theorem~\ref{cor:aggregate-sparsification}` (`main.tex` L273–306): it computes
`t = 4 * Nat.clog 2 k` and `P_final = 2 ^ t`, copies `adjData` into a fresh working buffer
(leaving all caller arrays untouched), initializes `leftDel`, `rightDel`, scratch arrays,
`isoPool`, `actData`, `actOff`, `isoStart`, and `isoLen` via `partitionProg`, and establishes
`LevelPartitionInv` and `IsoPoolInv` at level `j = 0`.

## Main definitions

- `aggInitGraphProg`, `aggInitSplitProg`, `aggInitPoolProg`, `aggInitProg`: level-`0` setup.

## Main results

- `eval_aggInitProg`: establishes `LevelPartitionInv`, `IsoPoolInv`, and persistent register
  invariants at `j = 0` in `O(n + m + 2^t * (t + 1) + 1)` work and `O(log n + log k + 1)` depth.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Level-`0` Initialization (`aggInitProg`) -/

/-- Phase 1 of initialization: computes `t = 4 * Nat.clog 2 k`, `t + 1`, `P_final = 2 ^ t`, saves
`adjOff` in `arr 10`, and copies `adjData` into fresh working buffer `arr 1`. -/
def aggInitGraphProg : PRAMProg :=
  .seq (.call [.reg 1] [] [14, 15] [] ceilLog2Prog) <|
  .seq (.setReg 4 (.mul (.const 4) (.reg 14))) <|
  .seq (.setReg 6 (.add (.reg 4) (.const 1))) <|
  .seq (.setReg 7 (.mul (.mul (.reg 15) (.reg 15)) (.mul (.reg 15) (.reg 15)))) <|
  .seq (.copyArrReg 10 0) <|
  .allocFill 1 15 (.load 10 (.reg 0)) (.load 1 (.reg 15))

/-- Phase 2 of initialization: allocates `leftDel` (`arr 2`), `rightDel` (`arr 3`), scratch arrays
(`arr 4, 5, 6`), and partitions `0..n-1` into initial isolated and active vertices via
`partitionProg` → `(env 3 = nIso0, arr 19 = partArr)`. -/
def aggInitSplitProg : PRAMProg :=
  .seq (.allocFill 2 15 (.reg 0) (.load 10 (.reg 15))) <|
  .seq (.allocFill 3 15 (.reg 0) (.load 10 (.add (.reg 15) (.const 1)))) <|
  .seq (.allocFill 4 15 (.reg 0) (.const 0)) <|
  .seq (.allocFill 5 15 (.reg 0) (.const 0)) <|
  .seq (.allocFill 6 15 (.reg 0) (.const 0)) <|
  .seq (.allocFill 17 15 (.reg 0) (.reg 15)) <|
  .seq (.allocFill 18 15 (.reg 0) (.lt (.load 2 (.reg 15)) (.load 3 (.reg 15)))) <|
  .call [.reg 0] [17, 18] [3] [19] partitionProg

/-- Phase 3 of initialization: populates `isoPool` (`arr 11`), `actData` (`arr 0`), `actOff`
(`arr 7`), `isoStart` (`arr 12`), `isoLen` (`arr 13`), and sets `env 2 := 1`. -/
def aggInitPoolProg : PRAMProg :=
  .seq (.allocFill 11 15 (.reg 0)
    (.ite (.lt (.reg 15) (.reg 3)) (.load 19 (.reg 15)) (.const 0))) <|
  .seq (.allocFill 0 15 (.sub (.reg 0) (.reg 3)) (.load 19 (.add (.reg 3) (.reg 15)))) <|
  .seq (.allocFill 7 15 (.const 2) (.ite (.reg 15) (.sub (.reg 0) (.reg 3)) (.const 0))) <|
  .seq (.allocFill 12 15 (.mul (.reg 7) (.reg 6)) (.const 0)) <|
  .seq (.allocFill 13 15 (.mul (.reg 7) (.reg 6)) (.ite (.reg 15) (.const 0) (.reg 3))) <|
  .setReg 2 (.const 1)

/-- Full level-`0` initialization routine for `aggregateSparsificationProg`. -/
def aggInitProg : PRAMProg :=
  .seq aggInitGraphProg <|
  .seq aggInitSplitProg <|
  aggInitPoolProg

/-- Specification of `aggInitGraphProg`. -/
private theorem eval_aggInitGraphProg {w n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : PRAMState} (hw : 4 ≤ w) (hk : 1 ≤ k)
    (hBound : 32 * (n + 2 * G.edgeFinset.card +
      2 ^ (4 * Nat.clog 2 k) * (4 * Nat.clog 2 k + 1) + 2) < 2 ^ w)
    (he0 : s.env 0 = n) (he1 : s.env 1 = k)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hCSR : CSRGraph G w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let c := Nat.clog 2 k
    let t := 4 * c
    ∃ s' W D R T,
      Eval .crew w aggInitGraphProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = n ∧ s'.env 4 = t ∧ s'.env 6 = t + 1 ∧ s'.env 7 = 2 ^ t ∧
      s'.arrEnv 10 = s.arrEnv 0 ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 1) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 1) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      CSRGraph G w s'.mem (s'.arrEnv 10) (s'.arrEnv 1) ∧
      W ≤ 40 * (G.edgeFinset.card + Nat.clog 2 k + 1) ∧ D ≤ 40 * (Nat.clog 2 k + 1) := by
  intro c t
  set m := G.edgeFinset.card
  have hBndT : 32 * (n + 2 * m + 2 ^ t * (t + 1) + 2) < 2 ^ w := hBound
  have hPow2c : 2 ^ c ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
  have hPow4 : (2 ^ c * 2 ^ c) * (2 ^ c * 2 ^ c) = 2 ^ t := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hPow2cSq : 2 ^ c * 2 ^ c ≤ 2 ^ t := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2tLe : 2 ^ t ≤ 2 ^ t * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hKLe : k ≤ 2 ^ c := Nat.le_pow_clog (by omega) k
  have hkLeSlots : k ≤ 2 ^ t * (t + 1) := le_trans (le_trans hKLe hPow2c) h2tLe
  have h2mEq : s.mem (s.arrEnv 0) n = 2 * m := hCSR.off_end_eq_two_mul_edges
  -- Step 1: `ceilLog2Prog` on `k`
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 1].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv (([] : List ℕ).getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hsc1_0 : sc1.env 0 = k := he1
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := sc1) (by omega)
      (by rw [hsc1_0]; omega) with
    ⟨sb1, W1, D1, R1, T1, hEb1, hMem1, _, _, _, hCe0, hCe1, hW1, hD1, _, _⟩
  rw [hsc1_0] at hCe0 hCe1 hW1 hD1
  have hCall1 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [])
    (retRegs := [14, 15]) (retArrs := []) (body := ceilLog2Prog) (s := s)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [he1]; omega))
    hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [14, 15] ((List.range 2).map sb1.env)
      arrEnv := writeRegs s.arrEnv [] ((List.range 0).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hs1Mem : s1.mem = s.mem := hMem1
  have hs1Arr : s1.arrEnv = s.arrEnv := rfl
  have hs1E0 : s1.env 0 = n := by simp [s1, List.range_succ, he0]
  have hs1E14 : s1.env 14 = c := by simp [s1, List.range_succ, hCe0, c]
  have hs1E15 : s1.env 15 = 2 ^ c := by simp [s1, List.range_succ, hCe1, c]
  have htLe : t + 1 ≤ 2 ^ t * (t + 1) :=
    Nat.le_mul_of_pos_left (t + 1) (Nat.pow_pos (by omega))
  let s2 := s1.setReg 4 t
  have hE2 : Eval .crew w (.setReg 4 (.mul (.const 4) (.reg 14))) s1 s2 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_mul (WExpr.fits_const (c := 4) (by omega))
        (WExpr.fits_reg (by rw [hs1E14]; omega)) (by simp [hs1E14]; omega))
      (by simp [hs1E14, t]) (by funext q; rfl)
  let s3 := s2.setReg 6 (t + 1)
  have hE3 : Eval .crew w (.setReg 6 (.add (.reg 4) (.const 1))) s2 s3 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_add (WExpr.fits_reg (by simp [s2]; omega))
        (WExpr.fits_const (c := 1) (by omega)) (by simp [s2]; omega))
      (by simp [s2]) (by funext q; rfl)
  let s4 := s3.setReg 7 (2 ^ t)
  have hs3E15 : s3.env 15 = 2 ^ c := by simp [s3, s2, hs1E15]
  have hSqF : (WExpr.mul (.reg 15) (.reg 15)).Fits w s3.mem s3.arrEnv s3.env :=
    WExpr.fits_mul (WExpr.fits_reg (by rw [hs3E15]; omega))
      (WExpr.fits_reg (by rw [hs3E15]; omega)) (by simp [hs3E15]; omega)
  have hE4 : Eval .crew w
      (.setReg 7 (.mul (.mul (.reg 15) (.reg 15)) (.mul (.reg 15) (.reg 15)))) s3 s4 7 7 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_mul hSqF hSqF (by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul, hs3E15, hPow4]; omega))
      (by simp [hs3E15, hPow4]) (by funext q; rfl)
  let s5 := s4.setArr 10 (s4.arrEnv 0)
  have hE5 : Eval .crew w (.copyArrReg 10 0) s4 s5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 10 0 s4
  have hs5Mem : s5.mem = s.mem := hs1Mem
  have hs5E0 : s5.env 0 = n := by simp [s5, s4, s3, s2, hs1E0]
  have hs5A10 : s5.arrEnv 10 = s.arrEnv 0 := by
    simp [s5, s4, s3, s2, hs1Arr]
  have hs5A1 : s5.arrEnv 1 = s.arrEnv 1 := by
    simp [s5, s4, s3, s2, hs1Arr]
  let a1 : ArrId := (s.nextArr + 1) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 1) (var := 15)
      (lenExpr := .load 10 (.reg 0)) (initExpr := .load 1 (.reg 15)) (s := s5)
      (WExpr.fits_load (WExpr.fits_reg (by rw [hs5E0]; omega))
        (by simp [hs5Mem, hs5A10, hs5E0, h2mEq]; omega))
      (fun j hj ↦ by
        have hj2m : j < 2 * m := by
          simpa [hs5Mem, hs5A10, hs5E0, h2mEq] using hj
        have hValLt : s.mem (s.arrEnv 1) j < n := by
          let degG : ℕ → ℕ := fun v ↦ s.mem (s.arrEnv 0) (v + 1) - s.mem (s.arrEnv 0) v
          have hSumDeg : ∀ r ≤ n, ∑ i ∈ Finset.range r, degG i = s.mem (s.arrEnv 0) r := by
            intro r hr
            induction r with
            | zero => simp [hCSR.off_zero]
            | succ k ih =>
              rw [Finset.sum_range_succ, ih (by omega)]
              dsimp only [degG]
              have := hCSR.off_mono (show k ≤ k + 1 by omega) hr; omega
          rcases exists_interval_of_prefixSum (g := degG) (K := n)
              (by rw [hSumDeg n (le_refl n), h2mEq]; exact hj2m) with ⟨v, hvn, h1, h2⟩
          rw [hSumDeg v (le_of_lt hvn)] at h1; rw [hSumDeg (v + 1) (by omega)] at h2
          exact (hCSR.adj_mem ⟨v, hvn⟩ j h1 h2).1
        exact ⟨by omega, WExpr.fits_load (WExpr.fits_reg (by simp; omega))
          (by simp [hs5Mem, hs5A1]; omega)⟩) with
    ⟨mem6, hE6, hw6, ho6⟩
  let s6 : PRAMState :=
    { s5 with mem := mem6, arrEnv := Function.update s5.arrEnv 1 a1, nextArr := s5.nextArr + 1 }
  have hLen6 : (WExpr.load 10 (.reg 0)).eval w s5.mem s5.arrEnv s5.env = 2 * m := by
    simp [hs5Mem, hs5A10, hs5E0, h2mEq]
  have hs6_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → mem6 aid j = s.mem aid j :=
    fun aid j hNA ↦
      (ho6 aid j (Or.inl (AllocUnder.ne_of_not hNA
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)))))).trans
        (by rw [hs5Mem])
  have hs6_m1 : ∀ j < 2 * m, mem6 a1 j = s.mem (s.arrEnv 1) j := fun j hj ↦ by
    have h := hw6 j (by rw [hLen6]; exact hj)
    simpa [hs5Mem, hs5A1, a1, s5, s4, s3, s2, s1, hMem1] using h
  have hs6_m10 : ∀ j, mem6 (s.arrEnv 0) j = s.mem (s.arrEnv 0) j := fun j ↦
    hs6_pres (s.arrEnv 0) j hFresh0
  have hs6A10 : s6.arrEnv 10 = s.arrEnv 0 := by simp [s6, hs5A10]
  have hs6A1 : s6.arrEnv 1 = a1 := by simp [s6]
  have hCSR6 : CSRGraph G w s6.mem (s6.arrEnv 10) (s6.arrEnv 1) := by
    change CSRGraph G w mem6 (s6.arrEnv 10) (s6.arrEnv 1)
    rw [hs6A10, hs6A1]
    refine ⟨by rw [hs6_m10]; exact hCSR.off_zero,
      fun v ↦ by rw [hs6_m10, hs6_m10]; exact hCSR.off_succ v,
      by rw [hs6_m10]; exact hCSR.total_lt, hCSR.n_lt,
      fun v j h1 h2 ↦ by
        rw [hs6_m10] at h1 h2
        have hj2m : j < 2 * m := lt_of_lt_of_le h2 (h2mEq ▸ hCSR.off_mono (by omega) (le_refl n))
        rw [hs6_m1 j hj2m]; exact hCSR.adj_mem v j h1 h2,
      fun v j₁ j₂ h1 h2 h3 h4 hEq ↦ by
        rw [hs6_m10] at h1 h2 h3 h4
        have hj1 : j₁ < 2 * m := lt_of_lt_of_le h2 (h2mEq ▸ hCSR.off_mono (by omega) (le_refl n))
        have hj2 : j₂ < 2 * m := lt_of_lt_of_le h4 (h2mEq ▸ hCSR.off_mono (by omega) (le_refl n))
        rw [hs6_m1 j₁ hj1, hs6_m1 j₂ hj2] at hEq
        exact hCSR.adj_nodup v j₁ j₂ h1 h2 h3 h4 hEq⟩
  refine ⟨s6, _, _, _, _,
    Eval.seq hCall1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 hE6)))),
    rfl, by change s.nextArr < s.nextArr + 1 + 1; omega,
    hs5E0, by simp [s6, s5, s4, s3, s2],
    by simp [s6, s5, s4, s3],
    by simp [s6, s5, s4],
    hs6A10, by rw [hs6A1]; exact AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr +
      1)),
    by
      rw [hs6A1]; change ¬ AllocUnder s.scope (s.nextArr + 1 + 1) ((s.nextArr + 1) :: s.scope)
      exact not_allocUnder_cons_of_lt (by omega),
    hs6_pres, hCSR6,
    by
      rw [hLen6]
      simp; omega,
    by
      simp; omega⟩

/-- Specification of `aggInitSplitProg`: allocates `leftDel`, `rightDel`, `pairOf`, `inSigma`,
`sideArr`, and partitions `0..n-1` into initial isolated (`deg = 0`) and active (`deg > 0`)
vertices. -/
private theorem eval_aggInitSplitProg {w n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : PRAMState} (hw : 4 ≤ w)
    (hBound : 32 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n)
    (hFresh10 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 10))
    (hCSR : CSRGraph G w s.mem (s.arrEnv 10) (s.arrEnv 1)) :
    let P0 : ℕ → Bool := fun v ↦ decide (s.mem (s.arrEnv 10) v = s.mem (s.arrEnv 10) (v + 1))
    let P1 : ℕ → Bool := fun v ↦ decide (s.mem (s.arrEnv 10) v < s.mem (s.arrEnv 10) (v + 1))
    ∃ s' W D R T,
      Eval .crew w aggInitSplitProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 3 = filterCount P0 n ∧
      (∀ r, r ≠ 3 → s'.env r = s.env r) ∧
      (∀ r ∈ [1, 10], s'.arrEnv r = s.arrEnv r) ∧
      (∀ r ∈ [2, 3, 4, 5, 6, 19],
        AllocUnder s.scope s.nextArr (s'.arrEnv r) ∧
        ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv r)) ∧
      (∀ a ∈ [2, 3, 4, 5, 6, 19], ∀ b ∈ [2, 3, 4, 5, 6, 19], a ≠ b → s'.arrEnv a ≠ s'.arrEnv b) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n, s'.mem (s'.arrEnv 2) v.1 = s.mem (s.arrEnv 10) v.1 ∧
        s'.mem (s'.arrEnv 3) v.1 = s.mem (s.arrEnv 10) (v.1 + 1)) ∧
      (∀ (i : ℕ) (hi : i < filterCount P0 n),
        s'.mem (s'.arrEnv 19) i = ((List.range n).filter P0)[i]'hi) ∧
      (∀ (q : ℕ) (hq : q < filterCount P1 n),
        s'.mem (s'.arrEnv 19) (filterCount P0 n + q) = ((List.range n).filter P1)[q]'hq) ∧
      W ≤ 600 * (n + 1) ∧ D ≤ 250 * (Nat.clog 2 n + 1) := by
  intro P0 P1
  have h2mEq : s.mem (s.arrEnv 10) n = 2 * G.edgeFinset.card := hCSR.off_end_eq_two_mul_edges
  have hOffLt : ∀ i ≤ n, s.mem (s.arrEnv 10) i ≤ 2 * G.edgeFinset.card := fun i hi ↦
    h2mEq ▸ hCSR.off_mono hi (le_refl n)
  -- Helper for 7 consecutive `allocFill`s (arrays `2, 3, 4, 5, 6, 17, 18`)
  let a2 : ArrId := s.nextArr :: s.scope
  let a3 : ArrId := (s.nextArr + 1) :: s.scope
  let a4 : ArrId := (s.nextArr + 2) :: s.scope
  let a5 : ArrId := (s.nextArr + 3) :: s.scope
  let a6 : ArrId := (s.nextArr + 4) :: s.scope
  let a17 : ArrId := (s.nextArr + 5) :: s.scope
  let a18 : ArrId := (s.nextArr + 6) :: s.scope
  -- Step 1: `leftDel` (`arr 2`)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 2) (var := 15)
      (lenExpr := .reg 0) (initExpr := .load 10 (.reg 15)) (s := s)
      (WExpr.fits_reg (by rw [he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [he0] using hi
        have := hOffLt i (le_of_lt hin)
        exact ⟨by omega, WExpr.fits_load (WExpr.fits_reg (by simp; omega))
          (by simp; omega)⟩) with ⟨m1, hE1, hw1, ho1⟩
  let s1 : PRAMState :=
    { s with mem := m1, arrEnv := Function.update s.arrEnv 2 a2, nextArr := s.nextArr + 1 }
  have hm1_10 : ∀ j, m1 (s.arrEnv 10) j = s.mem (s.arrEnv 10) j := fun j ↦
    ho1 _ j (Or.inl (AllocUnder.ne_of_not hFresh10 (AllocUnder.self s.scope s.nextArr)))
  have hm1_2 : ∀ i < n, m1 a2 i = s.mem (s.arrEnv 10) i := fun i hi ↦ by
    have h := hw1 i (by simpa [he0] using hi)
    simpa [a2] using h
  -- Step 2: `rightDel` (`arr 3`)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 3) (var := 15)
      (lenExpr := .reg 0) (initExpr := .load 10 (.add (.reg 15) (.const 1))) (s := s1)
      (WExpr.fits_reg (by simp [s1, he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [s1, he0] using hi
        have := hOffLt (i + 1) (by omega)
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_add (WExpr.fits_reg (by simp; omega)) (WExpr.fits_const (c := 1) (by omega))
            (by simp; omega))
          (by simp [s1, hm1_10]; omega)⟩) with
    ⟨m2, hE2, hw2, ho2⟩
  let s2 : PRAMState :=
    { s1 with mem := m2, arrEnv := Function.update s1.arrEnv 3 a3, nextArr := s1.nextArr + 1 }
  have hm2_3 : ∀ i < n, m2 a3 i = s.mem (s.arrEnv 10) (i + 1) := fun i hi ↦ by
    have h := hw2 i (by simpa [s1, he0] using hi)
    simpa [s1, hm1_10, a3] using h
  -- Steps 3–6: `arr 4, 5, 6` (zeros) and `arr 17` (`id`)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 4) (var := 15)
      (lenExpr := .reg 0) (initExpr := .const 0) (s := s2)
      (WExpr.fits_reg (by simp [s2, s1, he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [s2, s1, he0] using hi
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with ⟨m3, hE3, _, ho3⟩
  let s3 : PRAMState :=
    { s2 with mem := m3, arrEnv := Function.update s2.arrEnv 4 a4, nextArr := s2.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 5) (var := 15)
      (lenExpr := .reg 0) (initExpr := .const 0) (s := s3)
      (WExpr.fits_reg (by simp [s3, s2, s1, he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [s3, s2, s1, he0] using hi
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with ⟨m4, hE4, _, ho4⟩
  let s4 : PRAMState :=
    { s3 with mem := m4, arrEnv := Function.update s3.arrEnv 5 a5, nextArr := s3.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 6) (var := 15)
      (lenExpr := .reg 0) (initExpr := .const 0) (s := s4)
      (WExpr.fits_reg (by simp [s4, s3, s2, s1, he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [s4, s3, s2, s1, he0] using hi
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with ⟨m5, hE5, _, ho5⟩
  let s5 : PRAMState :=
    { s4 with mem := m5, arrEnv := Function.update s4.arrEnv 6 a6, nextArr := s4.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 17) (var := 15)
      (lenExpr := .reg 0) (initExpr := .reg 15) (s := s5)
      (WExpr.fits_reg (by simp [s5, s4, s3, s2, s1, he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [s5, s4, s3, s2, s1, he0] using hi
        exact ⟨by omega, WExpr.fits_reg (by simp; omega)⟩) with ⟨m6, hE6, hw6, ho6⟩
  let s6 : PRAMState :=
    { s5 with mem := m6, arrEnv := Function.update s5.arrEnv 17 a17, nextArr := s5.nextArr + 1 }
  have hHeadNe : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → (k₁ :: s.scope : ArrId) ≠ k₂ :: s.scope :=
    fun k₁ k₂ hne hEq ↦ hne (by simpa using congrArg List.head? hEq)
  have hm6_2 : ∀ i < n, m6 a2 i = s.mem (s.arrEnv 10) i := fun i hi ↦
    (ho6 _ i (Or.inl (hHeadNe s.nextArr (s.nextArr + 5) (by omega)))).trans
    ((ho5 _ i (Or.inl (hHeadNe s.nextArr (s.nextArr + 4) (by omega)))).trans
    ((ho4 _ i (Or.inl (hHeadNe s.nextArr (s.nextArr + 3) (by omega)))).trans
    ((ho3 _ i (Or.inl (hHeadNe s.nextArr (s.nextArr + 2) (by omega)))).trans
    ((ho2 _ i (Or.inl (hHeadNe s.nextArr (s.nextArr + 1) (by omega)))).trans (hm1_2 i hi)))))
  have hm6_3 : ∀ i < n, m6 a3 i = s.mem (s.arrEnv 10) (i + 1) := fun i hi ↦
    (ho6 _ i (Or.inl (hHeadNe (s.nextArr + 1) (s.nextArr + 5) (by omega)))).trans
    ((ho5 _ i (Or.inl (hHeadNe (s.nextArr + 1) (s.nextArr + 4) (by omega)))).trans
    ((ho4 _ i (Or.inl (hHeadNe (s.nextArr + 1) (s.nextArr + 3) (by omega)))).trans
    ((ho3 _ i (Or.inl (hHeadNe (s.nextArr + 1) (s.nextArr + 2) (by omega)))).trans (hm2_3 i hi))))
  have hm6_17 : ∀ i < n, m6 a17 i = i := fun i hi ↦ by
    have h := hw6 i (by simpa [s5, s4, s3, s2, s1, he0] using hi)
    simpa [a17] using h
  -- Step 7: `arr 18` (`flgInit[i] = (leftDel[i] < rightDel[i])`)
  have hs6A2 : s6.arrEnv 2 = a2 := by simp [s6, s5, s4, s3, s2, s1]
  have hs6A3 : s6.arrEnv 3 = a3 := by simp [s6, s5, s4, s3, s2]
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 18) (var := 15)
      (lenExpr := .reg 0) (initExpr := .lt (.load 2 (.reg 15)) (.load 3 (.reg 15))) (s := s6)
      (WExpr.fits_reg (by simp [s6, s5, s4, s3, s2, s1, he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [s6, s5, s4, s3, s2, s1, he0] using hi
        have h1 := hOffLt i (le_of_lt hin); have h2 := hOffLt (i + 1) (by omega)
        exact ⟨by omega, WExpr.fits_lt (by omega)
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by
              simp only [WExpr.eval_reg, Function.update_self]
              rw [hs6A2]; change m6 a2 i < 2 ^ w; rw [hm6_2 i hin]; omega))
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by
              simp only [WExpr.eval_reg, Function.update_self]
              rw [hs6A3]; change m6 a3 i < 2 ^ w; rw [hm6_3 i hin]; omega))⟩) with
    ⟨m7, hE7, hw7, ho7⟩
  let s7 : PRAMState :=
    { s6 with mem := m7, arrEnv := Function.update s6.arrEnv 18 a18, nextArr := s6.nextArr + 1 }
  have hm7_18 : ∀ i < n, m7 a18 i = if P1 i then 1 else 0 := fun i hi ↦ by
    have h := hw7 i (by simpa [s6, s5, s4, s3, s2, s1, he0] using hi)
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_lt,
        Function.update_self] at h
    rw [hs6A2, hs6A3] at h
    change m7 a18 i = _
    rw [show s6.mem a2 i = s.mem (s.arrEnv 10) i from hm6_2 i hi,
      show s6.mem a3 i = s.mem (s.arrEnv 10) (i + 1) from hm6_3 i hi] at h
    simpa [a18, P1] using h
  have hm7_17 : ∀ i < n, m7 a17 i = i := fun i hi ↦
    (ho7 _ i (Or.inl (hHeadNe (s.nextArr + 5) (s.nextArr + 6) (by omega)))).trans (hm6_17 i hi)
  have hm7_2 : ∀ i < n, m7 a2 i = s.mem (s.arrEnv 10) i := fun i hi ↦
    (ho7 _ i (Or.inl (hHeadNe s.nextArr (s.nextArr + 6) (by omega)))).trans (hm6_2 i hi)
  have hm7_3 : ∀ i < n, m7 a3 i = s.mem (s.arrEnv 10) (i + 1) := fun i hi ↦
    (ho7 _ i (Or.inl (hHeadNe (s.nextArr + 1) (s.nextArr + 6) (by omega)))).trans (hm6_3 i hi)
  -- Step 8: `call partitionProg`
  let sc8 : PRAMState :=
    { mem := s7.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s7.mem s7.arrEnv s7.env)).getD i 0
      arrEnv := fun i ↦ s7.arrEnv ([17, 18].getD i 0)
      scope := s7.nextArr :: s7.scope
      nextArr := 0 }
  have hsc8_0 : sc8.env 0 = n := by simp [sc8, s7, s6, s5, s4, s3, s2, s1, he0]
  have hsc8_a0 : sc8.arrEnv 0 = a17 := by simp [sc8, s7, s6]
  have hsc8_a1 : sc8.arrEnv 1 = a18 := by simp [sc8, s7]
  have hNotChild : ∀ k < 7, ¬ AllocUnder sc8.scope sc8.nextArr ((s.nextArr + k) :: s.scope) :=
    fun k _ hA ↦ by
      rcases allocUnder_iff.mp hA with ⟨pre, m, _, hEq⟩
      have hLen := congrArg List.length hEq
      simp [sc8, s7, s6, s5, s4, s3, s2, s1] at hLen
      omega
  rcases eval_partitionProg (w := w) (s := sc8) hw (by rw [hsc8_0]; omega)
      (by rw [hsc8_a0]; exact hNotChild 5 (by omega))
      (by rw [hsc8_a1]; exact hNotChild 6 (by omega))
      (fun i hi ↦ by
        rw [hsc8_0] at hi; rw [hsc8_a0]; change m7 a17 i < 2 ^ w; rw [hm7_17 i hi]; omega)
      (fun i hi ↦ by
        rw [hsc8_0] at hi; rw [hsc8_a1]; change m7 a18 i ≤
          1; rw [hm7_18 i hi]; split_ifs <;> omega) with
    ⟨sb8, W8, D8, R8, T8, hEb8, _, _, hsb8A0, hTb8, _, hCnt0, hPart0, hPart1, hW8, hD8⟩
  rw [hsc8_0] at hCnt0 hPart0 hPart1 hW8 hD8
  have hP0Eq : ∀ i < n, decide (sc8.mem (sc8.arrEnv 1) i = 0) = P0 i := fun i hi ↦ by
    rw [hsc8_a1]; change decide (m7 a18 i = 0) = P0 i; rw [hm7_18 i hi]
    have hMono := hCSR.off_mono (show i ≤ i + 1 by omega) (by omega)
    dsimp only [P0, P1]
    by_cases hLt : s.mem (s.arrEnv 10) i < s.mem (s.arrEnv 10) (i + 1)
    · simp [hLt, show s.mem (s.arrEnv 10) i ≠ s.mem (s.arrEnv 10) (i + 1) by omega]
    · simp [show s.mem (s.arrEnv 10) i = s.mem (s.arrEnv 10) (i + 1) by omega]
  have hP1Eq : ∀ i < n, decide (sc8.mem (sc8.arrEnv 1) i ≠ 0) = P1 i := fun i hi ↦ by
    rw [hsc8_a1]; change decide (m7 a18 i ≠ 0) = P1 i; rw [hm7_18 i hi]
    dsimp only [P1]
    by_cases hLt : s.mem (s.arrEnv 10) i < s.mem (s.arrEnv 10) (i + 1) <;> simp [hLt]
  have hFilt0Eq : (List.range n).filter (fun i ↦ decide (sc8.mem (sc8.arrEnv 1) i = 0)) =
      (List.range n).filter P0 :=
    List.filter_congr fun i hi ↦ hP0Eq i (List.mem_range.mp hi)
  have hFilt1Eq : (List.range n).filter (fun i ↦ decide (sc8.mem (sc8.arrEnv 1) i ≠ 0)) =
      (List.range n).filter P1 :=
    List.filter_congr fun i hi ↦ hP1Eq i (List.mem_range.mp hi)
  have hFC0Eq : filterCount (fun i ↦ decide (sc8.mem (sc8.arrEnv 1) i = 0)) n =
      filterCount P0 n := filterCount_congr hP0Eq
  have hFC1Eq : filterCount (fun i ↦ decide (sc8.mem (sc8.arrEnv 1) i ≠ 0)) n =
      filterCount P1 n := filterCount_congr hP1Eq
  have hCall8 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [17, 18])
    (retRegs := [3]) (retArrs := [19]) (body := partitionProg) (s := s7)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s7, s6, s5, s4, s3, s2, s1, he0]; omega)) hEb8
  set s8 : PRAMState :=
    { s7 with
      mem := sb8.mem
      env := writeRegs s7.env [3] ((List.range 1).map sb8.env)
      arrEnv := writeRegs s7.arrEnv [19] ((List.range 1).map sb8.arrEnv)
      nextArr := s7.nextArr + 1 }
  have hs7Nx : s7.nextArr = s.nextArr + 7 := rfl
  have hs8Nx : s8.nextArr = s.nextArr + 8 := rfl
  have hs8Pres7 : ∀ aid j, ¬ AllocUnder s.scope (s.nextArr + 7) aid → s8.mem aid j = m7 aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb8 fun hT ↦
      hNA (AllocUnder.of_child (hTb8 aid j hT))
  have hPres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s8.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs8Pres7 aid j (fun hA ↦ hNA (AllocUnder.mono (by omega) hA))).trans
        ((ho7 aid j (Or.inl (AllocUnder.ne_of_not hNA
          (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 6)))))).trans
        ((ho6 aid j (Or.inl (AllocUnder.ne_of_not hNA
          (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 5)))))).trans
        ((ho5 aid j (Or.inl (AllocUnder.ne_of_not hNA
          (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 4)))))).trans
        ((ho4 aid j (Or.inl (AllocUnder.ne_of_not hNA
          (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 3)))))).trans
        ((ho3 aid j (Or.inl (AllocUnder.ne_of_not hNA
          (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 2)))))).trans
        ((ho2 aid j (Or.inl (AllocUnder.ne_of_not hNA
          (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)))))).trans
        (ho1 aid j (Or.inl (AllocUnder.ne_of_not hNA (AllocUnder.self s.scope s.nextArr))))))))))
  have hSlotOf : ∀ r ∈ [2, 3, 4, 5, 6, 19],
      let idx := if r = 19 then s.nextArr + 7 else s.nextArr + (r - 2)
      AllocUnder s.scope idx (s8.arrEnv r) ∧ ¬ AllocUnder s.scope (idx + 1) (s8.arrEnv r) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hEq : s8.arrEnv 2 = a2 := by simp [s8, s7, s6, s5, s4, s3, s2, s1]
      rw [hEq]; change AllocUnder s.scope s.nextArr a2 ∧ ¬ AllocUnder s.scope (s.nextArr + 1) a2
      exact ⟨AllocUnder.self s.scope s.nextArr, not_allocUnder_cons_of_lt (by omega)⟩
    · have hEq : s8.arrEnv 3 = a3 := by simp [s8, s7, s6, s5, s4, s3, s2]
      rw [hEq]
      change AllocUnder s.scope (s.nextArr + 1) a3 ∧ ¬ AllocUnder s.scope (s.nextArr + 2) a3
      exact ⟨AllocUnder.self s.scope (s.nextArr + 1), not_allocUnder_cons_of_lt (by omega)⟩
    · have hEq : s8.arrEnv 4 = a4 := by simp [s8, s7, s6, s5, s4, s3]
      rw [hEq]
      change AllocUnder s.scope (s.nextArr + 2) a4 ∧ ¬ AllocUnder s.scope (s.nextArr + 3) a4
      exact ⟨AllocUnder.self s.scope (s.nextArr + 2), not_allocUnder_cons_of_lt (by omega)⟩
    · have hEq : s8.arrEnv 5 = a5 := by simp [s8, s7, s6, s5, s4]
      rw [hEq]
      change AllocUnder s.scope (s.nextArr + 3) a5 ∧ ¬ AllocUnder s.scope (s.nextArr + 4) a5
      exact ⟨AllocUnder.self s.scope (s.nextArr + 3), not_allocUnder_cons_of_lt (by omega)⟩
    · have hEq : s8.arrEnv 6 = a6 := by simp [s8, s7, s6, s5]
      rw [hEq]
      change AllocUnder s.scope (s.nextArr + 4) a6 ∧ ¬ AllocUnder s.scope (s.nextArr + 5) a6
      exact ⟨AllocUnder.self s.scope (s.nextArr + 4), not_allocUnder_cons_of_lt (by omega)⟩
    · have hEq : s8.arrEnv 19 = sb8.arrEnv 0 := by simp [s8]
      rw [hEq]
      change AllocUnder s.scope (s.nextArr + 7) (sb8.arrEnv 0) ∧
        ¬ AllocUnder s.scope (s.nextArr + 8) (sb8.arrEnv 0)
      exact ⟨AllocUnder.of_child hsb8A0, not_allocUnder_succ_of_child hsb8A0⟩
  have hLenN : ∀ (st : PRAMState), st.env 0 = n →
    (WExpr.reg 0).eval w st.mem st.arrEnv st.env = n :=
    fun _ h ↦ h
  refine ⟨s8, _, _, _, _,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4
      (Eval.seq hE5 (Eval.seq hE6 (Eval.seq hE7 hCall8)))))),
    rfl, by rw [hs8Nx]; omega,
    by simp [s8, hCnt0, hFC0Eq],
    fun r hr ↦ by simp [s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne hr],
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [s8, s7, s6, s5, s4, s3, s2, s1],
    fun r hr ↦ by
      have hSl := hSlotOf r hr
      dsimp only at hSl
      have hLe : (if r = 19 then s.nextArr + 7 else s.nextArr + (r - 2)) + 1 ≤ s8.nextArr := by
        rw [hs8Nx]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact ⟨AllocUnder.mono (by split_ifs <;> omega) hSl.1,
        fun hA ↦ hSl.2 (AllocUnder.mono hLe hA)⟩,
    fun a ha b hb hab ↦ by
      let idxOf : ℕ → ℕ := fun r ↦ if r = 19 then s.nextArr + 7 else s.nextArr + (r - 2)
      have hNeIdx : idxOf a ≠ idxOf b := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [idxOf] <;> omega
      rcases lt_or_gt_of_ne hNeIdx with hlt | hgt
      · intro hEq
        have hSa := hSlotOf a ha; have hSb := hSlotOf b hb; dsimp only [idxOf] at hlt
        exact hSa.2 (hEq ▸ AllocUnder.mono (by omega) hSb.1)
      · intro hEq
        have hSa := hSlotOf a ha; have hSb := hSlotOf b hb; dsimp only [idxOf] at hgt
        exact hSb.2 (hEq.symm ▸ AllocUnder.mono (by omega) hSa.1),
    hPres0,
    fun v ↦
      ⟨by
        have hEq : s8.arrEnv 2 = a2 := by simp [s8, s7, s6, s5, s4, s3, s2, s1]
        rw [hEq]
        exact (hs8Pres7 a2 v.1 (not_allocUnder_cons_of_lt (by omega))).trans (hm7_2 v.1 v.isLt),
       by
        have hEq : s8.arrEnv 3 = a3 := by simp [s8, s7, s6, s5, s4, s3, s2]
        rw [hEq]
        exact (hs8Pres7 a3 v.1 (not_allocUnder_cons_of_lt (by omega))).trans (hm7_3 v.1 v.isLt)⟩,
    fun i hi ↦ by
      have hEq : s8.arrEnv 19 = sb8.arrEnv 0 := by simp [s8]
      rw [hEq]
      have hListEq : (List.range n).filter (fun j ↦ decide (sc8.mem (sc8.arrEnv 1) j = 0)) =
          (List.range n).filter P0 :=
        List.filter_congr fun j hj ↦ by
          have hjLt := List.mem_range.mp hj
          change decide (m7 a18 j = 0) = P0 j
          rw [hm7_18 j hjLt]
          have hMono := hCSR.off_mono (show j ≤ j + 1 by omega) (by omega)
          dsimp only [P0, P1]
          by_cases hLt : s.mem (s.arrEnv 10) j < s.mem (s.arrEnv 10) (j + 1)
          · simp [hLt, show s.mem (s.arrEnv 10) j ≠ s.mem (s.arrEnv 10) (j + 1) by omega]
          · simp [show s.mem (s.arrEnv 10) j = s.mem (s.arrEnv 10) (j + 1) by omega]
      have hi' :
          i < ((List.range n).filter (fun j ↦ decide (sc8.mem (sc8.arrEnv 1) j = 0))).length := by
        rw [hListEq]; exact hi
      have h := hPart0 i hi'
      have hElemLt : ((List.range n).filter P0)[i]'hi < n :=
        List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1
      have hIdxEq : ((List.range n).filter (fun j ↦ decide (sc8.mem (sc8.arrEnv 1) j = 0)))[i]'hi' =
          ((List.range n).filter P0)[i]'hi := by
        have hCong : ∀ (l₁ l₂ : List ℕ) (h : l₁ = l₂) (k : ℕ) (h1 : k < l₁.length)
            (h2 : k < l₂.length), l₁[k]'h1 = l₂[k]'h2 := fun _ _ h _ _ _ ↦ by subst h; rfl
        exact hCong _ _ hListEq i hi' hi
      change sb8.mem (sb8.arrEnv 0) i = _
      rw [h, hsc8_a0, hIdxEq]; exact hm7_17 _ hElemLt,
    fun q hq ↦ by
      have hEq : s8.arrEnv 19 = sb8.arrEnv 0 := by simp [s8]
      rw [hEq]
      have hListEq : (List.range n).filter (fun j ↦ decide (sc8.mem (sc8.arrEnv 1) j ≠ 0)) =
          (List.range n).filter P1 :=
        List.filter_congr fun j hj ↦ by
          have hjLt := List.mem_range.mp hj
          change decide (m7 a18 j ≠ 0) = P1 j
          rw [hm7_18 j hjLt]; simp
      have hq' :
          q < ((List.range n).filter (fun j ↦ decide (sc8.mem (sc8.arrEnv 1) j ≠ 0))).length := by
        rw [hListEq]; exact hq
      have h := hPart1 q hq'
      have hElemLt : ((List.range n).filter P1)[q]'hq < n :=
        List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hq)).1
      have hIdxEq : ((List.range n).filter (fun j ↦ decide (sc8.mem (sc8.arrEnv 1) j ≠ 0)))[q]'hq' =
          ((List.range n).filter P1)[q]'hq := by
        have hCong : ∀ (l₁ l₂ : List ℕ) (h : l₁ = l₂) (k : ℕ) (h1 : k < l₁.length)
            (h2 : k < l₂.length), l₁[k]'h1 = l₂[k]'h2 := fun _ _ h _ _ _ ↦ by subst h; rfl
        exact hCong _ _ hListEq q hq' hq
      change sb8.mem (sb8.arrEnv 0) (filterCount P0 n + q) = _
      rw [← hFC0Eq, h, hsc8_a0, hIdxEq]; exact hm7_17 _ hElemLt,
    by
      rw [hLenN s he0, hLenN s1 he0, hLenN s2 he0, hLenN s3 he0, hLenN s4 he0, hLenN s5 he0,
        hLenN s6 he0]
      simp
      omega,
    by
      simp
      omega⟩

/-- Full specification of `aggInitProg`: establishes `LevelPartitionInv`, `IsoPoolInv`, and
persistent array freshness/disjointness at level `j = 0` (`P = 2 ^ 0 = 1`) in
`O(n + m + 2^t * (t + 1) + 1)` work and `O(log n + log k + 1)` depth on a CREW PRAM. -/
theorem eval_aggInitProg {w n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : PRAMState} (hw : 4 ≤ w) (hk : 1 ≤ k)
    (hBound : 32 * (n + 2 * G.edgeFinset.card +
      2 ^ (4 * Nat.clog 2 k) * (4 * Nat.clog 2 k + 1) + 2) < 2 ^ w)
    (he0 : s.env 0 = n) (he1 : s.env 1 = k)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hCSR : CSRGraph G w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let t := 4 * Nat.clog 2 k
    let part0 : Fin n → Fin (2 ^ 0) := fun _ ↦ ⟨0, by omega⟩
    ∃ s' W D R T, ∃ isoPoolEnd0 : ℕ,
      Eval .crew w aggInitProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 2 = 2 ^ 0 ∧ s'.env 3 = isoPoolEnd0 ∧ s'.env 4 = t ∧
      s'.env 6 = t + 1 ∧ s'.env 7 = 2 ^ t ∧
      s'.arrEnv 10 = s.arrEnv 0 ∧
      (∀ a ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
        ∀ b ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], a ≠ b → s'.arrEnv a ≠ s'.arrEnv b) ∧
      (∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
        ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv reg)) ∧
      (∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13],
        AllocUnder s.scope s.nextArr (s'.arrEnv reg)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      LevelPartitionInv G w s'.mem (s'.arrEnv 10) (s'.arrEnv 1) (s'.arrEnv 2) (s'.arrEnv 3)
        (s'.arrEnv 7) (s'.arrEnv 0) (2 ^ 0) part0 ∧
      IsoPoolInv s'.mem (s'.arrEnv 2) (s'.arrEnv 3) (s'.arrEnv 11) (s'.arrEnv 12) (s'.arrEnv 13)
        t 0 isoPoolEnd0 part0 ∧
      W ≤ 1000 * (n + G.edgeFinset.card + 2 ^ t * (t + 1) + 1) ∧
      D ≤ 350 * (Nat.clog 2 n + Nat.clog 2 k + 1) := by
  intro t part0
  set m := G.edgeFinset.card
  set slots := 2 ^ t * (t + 1)
  have hSlotsPos : 1 ≤ slots := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  -- Phase 1: `aggInitGraphProg`
  rcases eval_aggInitGraphProg (w := w) (n := n) (k := k) (G := G) (s := s) hw hk hBound
      he0 he1 hFresh0 hCSR with
    ⟨s1, W1, D1, R1, T1, hE1, hs1Sc, hs1Nx, hs1E0, hs1E4, hs1E6, hs1E7, hs1A10,
      hs1A1Au, hs1A1NA, hs1Pres, hCSR1, hW1, hD1⟩
  have hFresh1_10 : ¬ AllocUnder s1.scope s1.nextArr (s1.arrEnv 10) := fun hA ↦
    hFresh0 (hs1A10 ▸ AllocUnder.mono (le_of_lt hs1Nx) (hs1Sc ▸ hA))
  -- Phase 2: `aggInitSplitProg`
  rcases eval_aggInitSplitProg (w := w) (n := n) (G := G) (s := s1) hw (by omega) hs1E0
      hFresh1_10 hCSR1 with
    ⟨s2, W2, D2, R2, T2, hE2, hs2Sc, hs2Nx, hs2E3, hs2Env, hs2Arr110, hs2FreshNew, hs2DisjNew,
      hs2Pres, hs2Del, hs2P0, hs2P1, hW2, hD2⟩
  let P0 : ℕ → Bool := fun v ↦ decide (s1.mem (s1.arrEnv 10) v = s1.mem (s1.arrEnv 10) (v + 1))
  let P1 : ℕ → Bool := fun v ↦ decide (s1.mem (s1.arrEnv 10) v < s1.mem (s1.arrEnv 10) (v + 1))
  set nIso0 := filterCount P0 n
  have hP01Add : nIso0 + filterCount P1 n = n := by
    have hNot : ∀ i < n, P1 i = !(P0 i) := fun i hi ↦ by
      have hMono := hCSR1.off_mono (show i ≤ i + 1 by omega) (by omega)
      dsimp only [P0, P1]
      by_cases hLt : s1.mem (s1.arrEnv 10) i < s1.mem (s1.arrEnv 10) (i + 1)
      · simp [hLt, show s1.mem (s1.arrEnv 10) i ≠ s1.mem (s1.arrEnv 10) (i + 1) by omega]
      · simp [show s1.mem (s1.arrEnv 10) i = s1.mem (s1.arrEnv 10) (i + 1) by omega]
    have hFC1 : filterCount P1 n = filterCount (fun i ↦ !(P0 i)) n := filterCount_congr hNot
    rw [hFC1]; exact filterCount_add_not P0 n
  have hIso0Le : nIso0 ≤ n := by omega
  have hAct0Eq : n - nIso0 = filterCount P1 n := by omega
  have hP19Lt : ∀ i < n, s2.mem (s2.arrEnv 19) i < n := fun i hi ↦ by
    by_cases h0 : i < nIso0
    · rw [hs2P0 i h0]
      exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem h0)).1
    · have hq : i - nIso0 < filterCount P1 n := by omega
      have hEq : nIso0 + (i - nIso0) = i := by omega
      rw [← hEq, hs2P1 (i - nIso0) hq]
      exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hq)).1
  -- Phase 3: `aggInitPoolProg` (6 steps)
  have hs2E0 : s2.env 0 = n := (hs2Env 0 (by omega)).trans hs1E0
  have hs2E4 : s2.env 4 = t := (hs2Env 4 (by omega)).trans hs1E4
  have hs2E6 : s2.env 6 = t + 1 := (hs2Env 6 (by omega)).trans hs1E6
  have hs2E7 : s2.env 7 = 2 ^ t := (hs2Env 7 (by omega)).trans hs1E7
  have h2tLe : 2 ^ t ≤ slots := Nat.le_mul_of_pos_right _ (by omega)
  have ht1Le : t + 1 ≤ slots := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  let a11 : ArrId := s2.nextArr :: s2.scope
  let a0 : ArrId := (s2.nextArr + 1) :: s2.scope
  let a7 : ArrId := (s2.nextArr + 2) :: s2.scope
  let a12 : ArrId := (s2.nextArr + 3) :: s2.scope
  let a13 : ArrId := (s2.nextArr + 4) :: s2.scope
  have hHeadNe : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → (k₁ :: s2.scope : ArrId) ≠ k₂ :: s2.scope :=
    fun k₁ k₂ hne hEq ↦ hne (by simpa using congrArg List.head? hEq)
  -- Step 3.1: `isoPool` (`arr 11`)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 11) (var := 15)
      (lenExpr := .reg 0)
      (initExpr := .ite (.lt (.reg 15) (.reg 3)) (.load 19 (.reg 15)) (.const 0)) (s := s2)
      (WExpr.fits_reg (by rw [hs2E0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [hs2E0] using hi
        exact ⟨by omega, WExpr.fits_ite
          (WExpr.fits_lt (by omega) (WExpr.fits_reg (by simp; omega))
            (WExpr.fits_reg (by simp [hs2E3]; omega)))
          (fun _ ↦ WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp; have := hP19Lt i hin; omega))
          (fun _ ↦ WExpr.fits_const (c := 0) (by omega))⟩) with ⟨m3, hE3, hw3, ho3⟩
  let s3 : PRAMState :=
    { s2 with mem := m3, arrEnv := Function.update s2.arrEnv 11 a11, nextArr := s2.nextArr + 1 }
  have hm3_19 : ∀ j, m3 (s2.arrEnv 19) j = s2.mem (s2.arrEnv 19) j := fun j ↦
    ho3 _ j (Or.inl (AllocUnder.ne_of_not (hs2FreshNew 19 (by decide)).2
      (AllocUnder.self s2.scope s2.nextArr)))
  have hm3_11 : ∀ i < nIso0, m3 a11 i = s2.mem (s2.arrEnv 19) i := fun i hi ↦ by
    have h := hw3 i (by simpa [hs2E0] using lt_of_lt_of_le hi hIso0Le)
    simpa [hs2E3, hi, a11] using h
  -- Step 3.2: `actData` (`arr 0`)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 0) (var := 15)
      (lenExpr := .sub (.reg 0) (.reg 3))
      (initExpr := .load 19 (.add (.reg 3) (.reg 15))) (s := s3)
      (WExpr.fits_sub (WExpr.fits_reg (by simp [s3, hs2E0]; omega))
        (WExpr.fits_reg (by simp [s3, hs2E3]; omega)))
      (fun q hq ↦ by
        have hq' : q < n - nIso0 := by
          simpa [s3, hs2E0, hs2E3] using hq
        have hE3' : Function.update s3.env 15 q 3 = nIso0 := by
          rw [Function.update_of_ne (by decide : (3 : ℕ) ≠ 15)]; exact hs2E3
        have hE15' : Function.update s3.env 15 q 15 = q := Function.update_self 15 q s3.env
        have hAddF : (WExpr.add (.reg 3) (.reg 15)).Fits w s3.mem s3.arrEnv
            (Function.update s3.env 15 q) :=
          WExpr.fits_add (WExpr.fits_reg (by rw [hE3']; omega))
            (WExpr.fits_reg (by rw [hE15']; omega))
            (by simp only [WExpr.eval_reg, hE3', hE15']; omega)
        exact ⟨by omega, WExpr.fits_load hAddF (by
          simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
              Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), s3, hs2E3,
              Function.update_of_ne (by decide : (19 : ℕ) ≠ 11)]
          rw [hm3_19]; have := hP19Lt (nIso0 + q) (by omega); omega)⟩) with ⟨m4, hE4, hw4, ho4⟩
  let s4 : PRAMState :=
    { s3 with mem := m4, arrEnv := Function.update s3.arrEnv 0 a0, nextArr := s3.nextArr + 1 }
  have hm4_0 : ∀ q < n - nIso0, m4 a0 q = s2.mem (s2.arrEnv 19) (nIso0 + q) := fun q hq ↦ by
    have h := hw4 q (by simpa [s3, hs2E0, hs2E3] using hq)
    simpa [s3, hs2E3, hm3_19, a0] using h
  -- Step 3.3: `actOff` (`arr 7`)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 7) (var := 15)
      (lenExpr := .const 2) (initExpr := .ite (.reg 15) (.sub (.reg 0) (.reg 3)) (.const 0))
      (s := s4) (WExpr.fits_const (c := 2) (by omega))
      (fun i hi ↦ by
        have hi2 : i < 2 := by simpa using hi
        exact ⟨by omega, WExpr.fits_ite (WExpr.fits_reg (by simp; omega))
          (fun _ ↦ WExpr.fits_sub (WExpr.fits_reg (by simp [s4, s3, hs2E0]; omega))
            (WExpr.fits_reg (by simp [s4, s3, hs2E3]; omega)))
          (fun _ ↦ WExpr.fits_const (c := 0) (by omega))⟩) with ⟨m5, hE5, hw5, ho5⟩
  let s5 : PRAMState :=
    { s4 with mem := m5, arrEnv := Function.update s4.arrEnv 7 a7, nextArr := s4.nextArr + 1 }
  have hm5_7_0 : m5 a7 0 = 0 := by
    have h := hw5 0 (by simp); simpa [a7] using h
  have hm5_7_1 : m5 a7 1 = n - nIso0 := by
    have h := hw5 1 (by simp)
    simpa [s4, s3, hs2E0, hs2E3, a7] using h
  -- Step 3.4 & 3.5: `isoStart` (`arr 12`) and `isoLen` (`arr 13`)
  have hMulF : ∀ st : PRAMState, st.env 7 = 2 ^ t → st.env 6 = t + 1 →
      (WExpr.mul (.reg 7) (.reg 6)).Fits w st.mem st.arrEnv st.env ∧
      (WExpr.mul (.reg 7) (.reg 6)).eval w st.mem st.arrEnv st.env = slots := fun st h7 h6 ↦
    ⟨WExpr.fits_mul (WExpr.fits_reg (by rw [h7]; omega)) (WExpr.fits_reg (by rw [h6]; omega))
      (by simp [h7, h6]; omega),
     by simp [h7, h6, slots]⟩
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 12) (var := 15)
      (lenExpr := .mul (.reg 7) (.reg 6)) (initExpr := .const 0) (s := s5)
      (hMulF s5 hs2E7 hs2E6).1
      (fun i hi ↦ by
        rw [(hMulF s5 hs2E7 hs2E6).2] at hi
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with ⟨m6, hE6, hw6, ho6⟩
  let s6 : PRAMState :=
    { s5 with mem := m6, arrEnv := Function.update s5.arrEnv 12 a12, nextArr := s5.nextArr + 1 }
  have hm6_12 : ∀ i < slots, m6 a12 i = 0 := fun i hi ↦ by
    have h := hw6 i (by rw [(hMulF s5 hs2E7 hs2E6).2]; exact hi)
    simpa [a12] using h
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 13) (var := 15)
      (lenExpr := .mul (.reg 7) (.reg 6)) (initExpr := .ite (.reg 15) (.const 0) (.reg 3)) (s := s6)
      (hMulF s6 hs2E7 hs2E6).1
      (fun i hi ↦ by
        rw [(hMulF s6 hs2E7 hs2E6).2] at hi
        exact ⟨by omega, WExpr.fits_ite (WExpr.fits_reg (by simp; omega))
          (fun _ ↦ WExpr.fits_const (c := 0) (by omega))
          (fun _ ↦ WExpr.fits_reg (by simp [s6, s5, s4, s3, hs2E3]; omega))⟩) with
    ⟨m7, hE7, hw7, ho7⟩
  let s7 : PRAMState :=
    { s6 with mem := m7, arrEnv := Function.update s6.arrEnv 13 a13, nextArr := s6.nextArr + 1 }
  have hm7_13 : ∀ i < slots, m7 a13 i = if i = 0 then nIso0 else 0 := fun i hi ↦ by
    have h := hw7 i (by rw [(hMulF s6 hs2E7 hs2E6).2]; exact hi)
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_ite, Function.update_self,
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), s6, s5, s4, s3, hs2E3] at h
    by_cases h0 : i = 0 <;> simpa [h0, a13] using h
  -- Step 3.6: `setReg 2 := 1`
  let s8 := s7.setReg 2 1
  have hE8 : Eval .crew w (.setReg 2 (.const 1)) s7 s8 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_const (c := 1) (by omega)) (by simp) (by funext q; rfl)
  -- Memory preservation from `s2` to `s8` (`s8.mem = m7`)
  have hPres2to8 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → m7 aid j = s2.mem aid j :=
    fun aid j hNA ↦
      (ho7 aid j (Or.inl (AllocUnder.ne_of_not hNA
        (AllocUnder.mono (by omega) (AllocUnder.self s2.scope (s2.nextArr + 4)))))).trans
      ((ho6 aid j (Or.inl (AllocUnder.ne_of_not hNA
        (AllocUnder.mono (by omega) (AllocUnder.self s2.scope (s2.nextArr + 3)))))).trans
      ((ho5 aid j (Or.inl (AllocUnder.ne_of_not hNA
        (AllocUnder.mono (by omega) (AllocUnder.self s2.scope (s2.nextArr + 2)))))).trans
      ((ho4 aid j (Or.inl (AllocUnder.ne_of_not hNA
        (AllocUnder.mono (by omega) (AllocUnder.self s2.scope (s2.nextArr + 1)))))).trans
      (ho3 aid j (Or.inl (AllocUnder.ne_of_not hNA (AllocUnder.self s2.scope s2.nextArr)))))))
  have hPres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → m7 aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hPres2to8 aid j (fun hA ↦ hNA (AllocUnder.mono (le_of_lt (lt_trans hs1Nx hs2Nx))
        (hs1Sc ▸ hs2Sc ▸ hA)))).trans
      ((hs2Pres aid j (fun hA ↦ hNA (AllocUnder.mono (le_of_lt hs1Nx) (hs1Sc ▸ hA)))).trans
      (hs1Pres aid j hNA))
  have hs8Mem : s8.mem = m7 := rfl
  have hm7_11 : ∀ i < nIso0, m7 a11 i = s2.mem (s2.arrEnv 19) i := fun i hi ↦
    (ho7 _ i (Or.inl (hHeadNe s2.nextArr (s2.nextArr + 4) (by omega)))).trans
    ((ho6 _ i (Or.inl (hHeadNe s2.nextArr (s2.nextArr + 3) (by omega)))).trans
    ((ho5 _ i (Or.inl (hHeadNe s2.nextArr (s2.nextArr + 2) (by omega)))).trans
    ((ho4 _ i (Or.inl (hHeadNe s2.nextArr (s2.nextArr + 1) (by omega)))).trans (hm3_11 i hi))))
  have hm7_0 : ∀ q < n - nIso0, m7 a0 q = s2.mem (s2.arrEnv 19) (nIso0 + q) := fun q hq ↦
    (ho7 _ q (Or.inl (hHeadNe (s2.nextArr + 1) (s2.nextArr + 4) (by omega)))).trans
    ((ho6 _ q (Or.inl (hHeadNe (s2.nextArr + 1) (s2.nextArr + 3) (by omega)))).trans
    ((ho5 _ q (Or.inl (hHeadNe (s2.nextArr + 1) (s2.nextArr + 2) (by omega)))).trans (hm4_0 q hq)))
  have hm7_7_0 : m7 a7 0 = 0 :=
    (ho7 _ 0 (Or.inl (hHeadNe (s2.nextArr + 2) (s2.nextArr + 4) (by omega)))).trans
    ((ho6 _ 0 (Or.inl (hHeadNe (s2.nextArr + 2) (s2.nextArr + 3) (by omega)))).trans hm5_7_0)
  have hm7_7_1 : m7 a7 1 = n - nIso0 :=
    (ho7 _ 1 (Or.inl (hHeadNe (s2.nextArr + 2) (s2.nextArr + 4) (by omega)))).trans
    ((ho6 _ 1 (Or.inl (hHeadNe (s2.nextArr + 2) (s2.nextArr + 3) (by omega)))).trans hm5_7_1)
  have hm7_12 : ∀ i < slots, m7 a12 i = 0 := fun i hi ↦
    (ho7 _ i (Or.inl (hHeadNe (s2.nextArr + 3) (s2.nextArr + 4) (by omega)))).trans (hm6_12 i hi)
  -- Helper: array handles at `s8`
  have hs8A : s8.arrEnv 0 = a0 ∧ s8.arrEnv 1 = s1.arrEnv 1 ∧
      s8.arrEnv 2 = s2.arrEnv 2 ∧ s8.arrEnv 3 = s2.arrEnv 3 ∧
      s8.arrEnv 4 = s2.arrEnv 4 ∧ s8.arrEnv 5 = s2.arrEnv 5 ∧
      s8.arrEnv 6 = s2.arrEnv 6 ∧ s8.arrEnv 7 = a7 ∧
      s8.arrEnv 10 = s.arrEnv 0 ∧ s8.arrEnv 11 = a11 ∧
      s8.arrEnv 12 = a12 ∧ s8.arrEnv 13 = a13 := by
    refine ⟨by simp [s8, s7, s6, s5, s4],
      by simp [s8, s7, s6, s5, s4, s3, hs2Arr110 1 (by decide)],
      by simp [s8, s7, s6, s5, s4, s3],
      by simp [s8, s7, s6, s5, s4, s3],
      by simp [s8, s7, s6, s5, s4, s3],
      by simp [s8, s7, s6, s5, s4, s3],
      by simp [s8, s7, s6, s5, s4, s3],
      by simp [s8, s7, s6, s5],
      by simp [s8, s7, s6, s5, s4, s3, hs2Arr110 10 (by decide), hs1A10],
      by simp [s8, s7, s6, s5, s4, s3],
      by simp [s8, s7, s6],
      by simp [s8, s7]⟩
  -- Memory of `arr 1, 2, 3, 10` at `s8`
  have hm7_10 : ∀ j, m7 (s.arrEnv 0) j = s1.mem (s1.arrEnv 10) j := fun j ↦ by
    rw [hs1A10]
    exact (hPres2to8 _ j (fun hA ↦ hFresh0 (AllocUnder.mono (le_of_lt (lt_trans hs1Nx hs2Nx))
      (hs1Sc ▸ hs2Sc ▸ hA)))).trans (hs2Pres _ j (fun hA ↦ hFresh0 (AllocUnder.mono (le_of_lt hs1Nx)
      (hs1Sc ▸ hA))))
  have hm7_1 : ∀ j, m7 (s1.arrEnv 1) j = s1.mem (s1.arrEnv 1) j := fun j ↦
    (hPres2to8 _ j (fun hA ↦ hs1A1NA (AllocUnder.mono (le_of_lt hs2Nx) (hs2Sc ▸ hA)))).trans
      (hs2Pres _ j hs1A1NA)
  have hm7_2 : ∀ v : Fin n, m7 (s2.arrEnv 2) v.1 = s1.mem (s1.arrEnv 10) v.1 := fun v ↦
    (hPres2to8 _ v.1 (hs2FreshNew 2 (by decide)).2).trans (hs2Del v).1
  have hm7_3 : ∀ v : Fin n, m7 (s2.arrEnv 3) v.1 = s1.mem (s1.arrEnv 10) (v.1 + 1) := fun v ↦
    (hPres2to8 _ v.1 (hs2FreshNew 3 (by decide)).2).trans (hs2Del v).2
  -- Prove `LevelPartitionInv` at `j = 0`
  have hInv0 : LevelPartitionInv G w s8.mem (s8.arrEnv 10) (s8.arrEnv 1) (s8.arrEnv 2)
      (s8.arrEnv 3) (s8.arrEnv 7) (s8.arrEnv 0) (2 ^ 0) part0 := by
    rw [hs8Mem, hs8A.2.2.2.2.2.2.2.2.1, hs8A.2.1, hs8A.2.2.1, hs8A.2.2.2.1,
      hs8A.2.2.2.2.2.2.2.1, hs8A.1]
    refine ⟨
      ⟨by rw [hm7_10]; exact hCSR1.off_zero,
       fun v ↦ by rw [hm7_10, hm7_10]; exact hCSR1.off_succ v,
       by rw [hm7_10]; exact hCSR1.total_lt, hCSR1.n_lt,
       fun v j h1 h2 ↦ by rw [hm7_10] at h1 h2; rw [hm7_1]; exact hCSR1.adj_mem v j h1 h2,
       fun v j₁ j₂ h1 h2 h3 h4 hEq ↦ by
         rw [hm7_10] at h1 h2 h3 h4; rw [hm7_1, hm7_1] at hEq
         exact hCSR1.adj_nodup v j₁ j₂ h1 h2 h3 h4 hEq⟩,
      fun v ↦ by
        rw [hm7_10, hm7_10, hm7_2, hm7_3]
        exact ⟨le_refl _, hCSR1.off_mono (by omega) (by omega), le_refl _⟩,
      fun v j h1 h2 ↦ by rw [hm7_10] at h1; rw [hm7_2] at h2; omega,
      fun v j h1 h2 ↦ by
        rw [hm7_2] at h1; rw [hm7_3] at h2; rw [hm7_1]
        exact ⟨(hCSR1.adj_mem v j h1 h2).1, rfl⟩,
      fun v j h1 h2 ↦ by rw [hm7_3] at h1; rw [hm7_10] at h2; omega,
      hm7_7_0,
      fun p hp ↦ by
        have hp0 : p = 0 := by omega
        rw [hp0, hm7_7_0, hm7_7_1]; omega,
      by rw [pow_zero, hm7_7_1]; omega,
      fun p i₁ i₂ h1 h2 h3 h4 hEq ↦ by
        have hp0 : p.1 = 0 := by omega
        rw [hp0, hm7_7_0] at h1 h3; rw [hp0, zero_add, hm7_7_1] at h2 h4
        rw [hm7_0 i₁ h2, hm7_0 i₂ h4, hs2P1 i₁ (by rw [← hAct0Eq]; exact h2),
          hs2P1 i₂ (by rw [← hAct0Eq]; exact h4)] at hEq
        exact (List.Nodup.getElem_inj_iff (List.nodup_range.filter P1)).mp hEq,
      fun p v ↦ by
        have hp0 : p.1 = 0 := by omega
        rw [hp0, zero_add, hm7_7_0, hm7_7_1, hm7_2, hm7_3]
        constructor
        · rintro ⟨q, _, hq, hqv⟩
          have hq1 : q < filterCount P1 n := by rw [← hAct0Eq]; exact hq
          rw [hm7_0 q hq, hs2P1 q hq1] at hqv
          have hMem := List.mem_filter.mp (hqv ▸ List.getElem_mem hq1)
          exact ⟨Fin.ext (by change 0 = p.1; omega), by simpa [P1] using hMem.2⟩
        · rintro ⟨_, hLt⟩
          have hMem : v.1 ∈ (List.range n).filter P1 :=
            List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, by simp [P1, hLt]⟩
          rcases List.mem_iff_getElem.mp hMem with ⟨q, hq, hqv⟩
          have hqN : q < n - nIso0 := by rw [hAct0Eq]; exact hq
          exact ⟨q, Nat.zero_le _, hqN, by rw [hm7_0 q hqN, hs2P1 q hq, hqv]⟩,
      fun p i h1 h2 ↦ by
        have hp0 : p.1 = 0 := by omega
        rw [hp0, hm7_7_0] at h1; rw [hp0, zero_add, hm7_7_1] at h2
        rw [hm7_0 i h2]; exact hP19Lt (nIso0 + i) (by omega)⟩
  -- Prove `IsoPoolInv` at `j = 0`
  have hIso0 : IsoPoolInv s8.mem (s8.arrEnv 2) (s8.arrEnv 3) (s8.arrEnv 11) (s8.arrEnv 12)
      (s8.arrEnv 13) t 0 nIso0 part0 := by
    rw [hs8Mem, hs8A.2.2.1, hs8A.2.2.2.1, hs8A.2.2.2.2.2.2.2.2.2.1,
      hs8A.2.2.2.2.2.2.2.2.2.2.1, hs8A.2.2.2.2.2.2.2.2.2.2.2]
    have hSlotIdxLt : ∀ q < 2 ^ t, ∀ ℓ ≤ t, q * (t + 1) + ℓ < slots := fun q hq ℓ hℓ ↦ by
      have h1 : (q + 1) * (t + 1) ≤ 2 ^ t * (t + 1) := Nat.mul_le_mul_right (t + 1) hq
      rw [Nat.add_mul, one_mul] at h1; dsimp [slots]; omega
    refine ⟨Nat.zero_le t, hIso0Le,
      fun i hi ↦ by rw [hm7_11 i hi]; exact hP19Lt i (lt_of_lt_of_le hi hIso0Le),
      fun i₁ h1 i₂ h2 hEq ↦ by
        rw [hm7_11 i₁ h1, hm7_11 i₂ h2, hs2P0 i₁ h1, hs2P0 i₂ h2] at hEq
        exact (List.Nodup.getElem_inj_iff (List.nodup_range.filter P0)).mp hEq,
      fun i hi ↦ by
        rw [hm7_11 i hi, hs2P0 i hi]
        have hMem := List.mem_filter.mp (List.getElem_mem hi)
        have hLt : ((List.range n).filter P0)[i]'hi < n := List.mem_range.mp hMem.1
        have h2 := hm7_2 ⟨_, hLt⟩; have h3 := hm7_3 ⟨_, hLt⟩
        dsimp only at h2 h3; rw [h2, h3]; simpa [P0] using hMem.2,
      fun q hq ℓ hℓ ↦ by
        have hsLt := hSlotIdxLt q hq ℓ hℓ
        rw [hm7_12 _ hsLt, hm7_13 _ hsLt]; split_ifs <;> omega,
      fun q hq ℓ hℓ hgt ↦ by
        have hsLt := hSlotIdxLt q hq ℓ hℓ
        rw [hm7_13 _ hsLt, ite_eq_right_iff.mpr fun h ↦ by omega],
      fun q hq ℓ hℓ hPos ↦ by
        have hsLt := hSlotIdxLt q hq ℓ hℓ
        rw [hm7_13 _ hsLt] at hPos
        have hz : q * (t + 1) + ℓ = 0 := by
          by_contra hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hPos; omega
        have hq0 : q = 0 := by
          have : q * (t + 1) = 0 := by omega
          rcases Nat.mul_eq_zero.mp this with h | h
          · exact h
          · omega
        simp [hq0],
      fun q₁ hq1 ℓ₁ hℓ1 q₂ hq2 ℓ₂ hℓ2 hne idx a1 a2 b1 b2 ↦ by
        have hs1 := hSlotIdxLt q₁ hq1 ℓ₁ hℓ1; have hs2 := hSlotIdxLt q₂ hq2 ℓ₂ hℓ2
        rw [hm7_12 _ hs1] at a1 a2; rw [hm7_13 _ hs1] at a2
        rw [hm7_12 _ hs2] at b1 b2; rw [hm7_13 _ hs2] at b2
        have h1 : q₁ * (t + 1) + ℓ₁ = 0 := by
          by_contra h; rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h] at a2; omega
        have h2 : q₂ * (t + 1) + ℓ₂ = 0 := by
          by_contra h; rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h] at b2; omega
        have hq10 : q₁ = 0 := by
          rcases Nat.mul_eq_zero.mp (by omega : q₁ * (t + 1) = 0) with h | h <;> omega
        have hq20 : q₂ = 0 := by
          rcases Nat.mul_eq_zero.mp (by omega : q₂ * (t + 1) = 0) with h | h <;> omega
        omega,
      fun p v ↦ by
        have hp0 : p.1 = 0 := by omega
        simp only [hp0, zero_mul, zero_add, hm7_2, hm7_3]
        constructor
        · rintro ⟨ℓ, hℓ, r, hr, hvEq⟩
          have hℓLt : ℓ < slots := by simpa using hSlotIdxLt 0 (Nat.pow_pos (by omega)) ℓ hℓ
          rw [hm7_13 ℓ hℓLt] at hr
          have hℓ0 : ℓ = 0 := by
            by_contra h; rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h] at hr; omega
          subst hℓ0
          simp only [ite_true] at hr
          rw [hm7_12 0 hSlotsPos, zero_add, hm7_11 r hr, hs2P0 r hr] at hvEq
          have hMem := List.mem_filter.mp (hvEq ▸ List.getElem_mem hr)
          exact ⟨Fin.ext (by change 0 = p.1; omega), by simpa [P0] using hMem.2⟩
        · rintro ⟨_, hEq⟩
          have hMem : v.1 ∈ (List.range n).filter P0 :=
            List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, by simp [P0, hEq]⟩
          rcases List.mem_iff_getElem.mp hMem with ⟨r, hr, hrv⟩
          have hr' : r < nIso0 := hr
          refine ⟨0, Nat.zero_le t, r, by rw [hm7_13 0 hSlotsPos]; exact hr', ?_⟩
          rw [hm7_12 0 hSlotsPos, zero_add, hm7_11 r hr', hs2P0 r hr, hrv]⟩
  -- Freshness and pairwise distinctness of persistent handles at `s8`
  have hs8Sc : s8.scope = s.scope := by change s2.scope = s.scope; rw [hs2Sc, hs1Sc]
  have hs8Nx : s8.nextArr = s2.nextArr + 5 := rfl
  have hNewInPool : ∀ r ∈ [0, 7, 11, 12, 13],
      let off := if r = 11 then 0 else if r = 0 then 1 else if r = 7 then 2
        else if r = 12 then 3 else 4
      AllocUnder s2.scope (s2.nextArr + off) (s8.arrEnv r) ∧
      ¬ AllocUnder s2.scope (s2.nextArr + off + 1) (s8.arrEnv r) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [hs8A.1]
      change AllocUnder s2.scope (s2.nextArr + 1) a0 ∧ ¬ AllocUnder s2.scope (s2.nextArr + 2) a0
      exact ⟨AllocUnder.self _ _, not_allocUnder_cons_of_lt (by omega)⟩
    · rw [hs8A.2.2.2.2.2.2.2.1]
      change AllocUnder s2.scope (s2.nextArr + 2) a7 ∧ ¬ AllocUnder s2.scope (s2.nextArr + 3) a7
      exact ⟨AllocUnder.self _ _, not_allocUnder_cons_of_lt (by omega)⟩
    · rw [hs8A.2.2.2.2.2.2.2.2.2.1]
      change AllocUnder s2.scope (s2.nextArr + 0) a11 ∧ ¬ AllocUnder s2.scope (s2.nextArr + 1) a11
      exact ⟨AllocUnder.self _ _, not_allocUnder_cons_of_lt (by omega)⟩
    · rw [hs8A.2.2.2.2.2.2.2.2.2.2.1]
      change AllocUnder s2.scope (s2.nextArr + 3) a12 ∧ ¬ AllocUnder s2.scope (s2.nextArr + 4) a12
      exact ⟨AllocUnder.self _ _, not_allocUnder_cons_of_lt (by omega)⟩
    · rw [hs8A.2.2.2.2.2.2.2.2.2.2.2]
      change AllocUnder s2.scope (s2.nextArr + 4) a13 ∧ ¬ AllocUnder s2.scope (s2.nextArr + 5) a13
      exact ⟨AllocUnder.self _ _, not_allocUnder_cons_of_lt (by omega)⟩
  have hFresh8 : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      ¬ AllocUnder s8.scope s8.nextArr (s8.arrEnv reg) := fun reg hreg hA ↦ by
    rw [hs8Sc, hs8Nx] at hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hN : ¬ AllocUnder s2.scope (s2.nextArr + 2) (s8.arrEnv 0) := (hNewInPool 0 (by decide)).2
      exact hN (AllocUnder.mono (by omega) (hs2Sc.symm ▸ hs1Sc.symm ▸ hA))
    · rw [hs8A.2.1] at hA
      exact hs1A1NA (hs1Sc.symm ▸ AllocUnder.mono (by omega) hA)
    · rw [hs8A.2.2.1] at hA
      exact (hs2FreshNew 2 (by decide)).2 (hs2Sc.symm ▸ hs1Sc.symm ▸ AllocUnder.mono (by omega) hA)
    · rw [hs8A.2.2.2.1] at hA
      exact (hs2FreshNew 3 (by decide)).2 (hs2Sc.symm ▸ hs1Sc.symm ▸ AllocUnder.mono (by omega) hA)
    · rw [hs8A.2.2.2.2.1] at hA
      exact (hs2FreshNew 4 (by decide)).2 (hs2Sc.symm ▸ hs1Sc.symm ▸ AllocUnder.mono (by omega) hA)
    · rw [hs8A.2.2.2.2.2.1] at hA
      exact (hs2FreshNew 5 (by decide)).2 (hs2Sc.symm ▸ hs1Sc.symm ▸ AllocUnder.mono (by omega) hA)
    · rw [hs8A.2.2.2.2.2.2.1] at hA
      exact (hs2FreshNew 6 (by decide)).2 (hs2Sc.symm ▸ hs1Sc.symm ▸ AllocUnder.mono (by omega) hA)
    · have hN : ¬ AllocUnder s2.scope (s2.nextArr + 3) (s8.arrEnv 7) := (hNewInPool 7 (by decide)).2
      exact hN (AllocUnder.mono (by omega) (hs2Sc.symm ▸ hs1Sc.symm ▸ hA))
    · rw [hs8A.2.2.2.2.2.2.2.2.1] at hA
      exact hFresh0 (AllocUnder.mono (by omega) hA)
    · have hN : ¬ AllocUnder s2.scope (s2.nextArr + 1) (s8.arrEnv 11) :=
        (hNewInPool 11 (by decide)).2
      exact hN (AllocUnder.mono (by omega) (hs2Sc.symm ▸ hs1Sc.symm ▸ hA))
    · have hN : ¬ AllocUnder s2.scope (s2.nextArr + 4) (s8.arrEnv 12) :=
        (hNewInPool 12 (by decide)).2
      exact hN (AllocUnder.mono (by omega) (hs2Sc.symm ▸ hs1Sc.symm ▸ hA))
    · have hN : ¬ AllocUnder s2.scope (s2.nextArr + 5) (s8.arrEnv 13) :=
        (hNewInPool 13 (by decide)).2
      exact hN (AllocUnder.mono (by omega) (hs2Sc.symm ▸ hs1Sc.symm ▸ hA))
  have hAlloc0 : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13],
      AllocUnder s.scope s.nextArr (s8.arrEnv reg) := fun reg hreg ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hN : AllocUnder s2.scope (s2.nextArr + 1) (s8.arrEnv 0) := (hNewInPool 0 (by decide)).1
      exact AllocUnder.mono (by omega) (hs1Sc ▸ hs2Sc ▸ hN)
    · rw [hs8A.2.1]; exact hs1A1Au
    · rw [hs8A.2.2.1]
      exact AllocUnder.mono (le_of_lt hs1Nx) (hs1Sc ▸ (hs2FreshNew 2 (by decide)).1)
    · rw [hs8A.2.2.2.1]
      exact AllocUnder.mono (le_of_lt hs1Nx) (hs1Sc ▸ (hs2FreshNew 3 (by decide)).1)
    · rw [hs8A.2.2.2.2.1]
      exact AllocUnder.mono (le_of_lt hs1Nx) (hs1Sc ▸ (hs2FreshNew 4 (by decide)).1)
    · rw [hs8A.2.2.2.2.2.1]
      exact AllocUnder.mono (le_of_lt hs1Nx) (hs1Sc ▸ (hs2FreshNew 5 (by decide)).1)
    · rw [hs8A.2.2.2.2.2.2.1]
      exact AllocUnder.mono (le_of_lt hs1Nx) (hs1Sc ▸ (hs2FreshNew 6 (by decide)).1)
    · have hN : AllocUnder s2.scope (s2.nextArr + 2) (s8.arrEnv 7) := (hNewInPool 7 (by decide)).1
      exact AllocUnder.mono (by omega) (hs1Sc ▸ hs2Sc ▸ hN)
    · have hN : AllocUnder s2.scope (s2.nextArr + 0) (s8.arrEnv 11) := (hNewInPool 11 (by decide)).1
      exact AllocUnder.mono (by omega) (hs1Sc ▸ hs2Sc ▸ hN)
    · have hN : AllocUnder s2.scope (s2.nextArr + 3) (s8.arrEnv 12) := (hNewInPool 12 (by decide)).1
      exact AllocUnder.mono (by omega) (hs1Sc ▸ hs2Sc ▸ hN)
    · have hN : AllocUnder s2.scope (s2.nextArr + 4) (s8.arrEnv 13) := (hNewInPool 13 (by decide)).1
      exact AllocUnder.mono (by omega) (hs1Sc ▸ hs2Sc ▸ hN)
  have hDisj8 : ∀ a ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      ∀ b ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], a ≠ b → s8.arrEnv a ≠ s8.arrEnv b := by
    -- Partition the 12 handles into 4 strictly ordered allocation epochs:
    -- epoch 0: `{10}`; epoch 1: `{1}`; epoch 2: `{2,3,4,5,6}`; epoch 3: `{0,7,11,12,13}`
    let epoch : ℕ → ℕ := fun r ↦
      if r = 10 then 0 else if r = 1 then 1 else if r ≤ 6 ∧ 2 ≤ r then 2 else 3
    have hDiffEpoch : ∀ a ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
        ∀ b ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], epoch a < epoch b →
        s8.arrEnv a ≠ s8.arrEnv b := by
      intro a ha b hb hlt
      have hEpBound : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
          (epoch r = 0 → ¬ AllocUnder s.scope s.nextArr (s8.arrEnv r)) ∧
          (epoch r = 1 → AllocUnder s.scope s.nextArr (s8.arrEnv r) ∧
            ¬ AllocUnder s1.scope s1.nextArr (s8.arrEnv r)) ∧
          (epoch r = 2 → AllocUnder s1.scope s1.nextArr (s8.arrEnv r) ∧
            ¬ AllocUnder s2.scope s2.nextArr (s8.arrEnv r)) ∧
          (epoch r = 3 → AllocUnder s2.scope s2.nextArr (s8.arrEnv r)) := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by simp [epoch], by simp [epoch], by simp [epoch], fun _ ↦ by
            have hN : AllocUnder s2.scope (s2.nextArr + 1) (s8.arrEnv 0) :=
              (hNewInPool 0 (by decide)).1
            exact AllocUnder.mono (by omega) hN⟩
        · exact ⟨by simp [epoch], fun _ ↦ ⟨hs8A.2.1 ▸ hs1A1Au, hs8A.2.1 ▸ hs1A1NA⟩,
            by simp [epoch], by simp [epoch]⟩
        · exact ⟨by simp [epoch], by simp [epoch], fun _ ↦ hs8A.2.2.1 ▸ hs2FreshNew 2 (by decide),
            by simp [epoch]⟩
        · exact ⟨by simp [epoch], by simp [epoch], fun _ ↦ hs8A.2.2.2.1 ▸ hs2FreshNew 3 (by decide),
            by simp [epoch]⟩
        · exact ⟨by simp [epoch], by simp [epoch],
            fun _ ↦ hs8A.2.2.2.2.1 ▸ hs2FreshNew 4 (by decide), by simp [epoch]⟩
        · exact ⟨by simp [epoch], by simp [epoch],
            fun _ ↦ hs8A.2.2.2.2.2.1 ▸ hs2FreshNew 5 (by decide), by simp [epoch]⟩
        · exact ⟨by simp [epoch], by simp [epoch],
            fun _ ↦ hs8A.2.2.2.2.2.2.1 ▸ hs2FreshNew 6 (by decide), by simp [epoch]⟩
        · exact ⟨by simp [epoch], by simp [epoch], by simp [epoch], fun _ ↦ by
            have hN : AllocUnder s2.scope (s2.nextArr + 2) (s8.arrEnv 7) :=
              (hNewInPool 7 (by decide)).1
            exact AllocUnder.mono (by omega) hN⟩
        · exact ⟨fun _ ↦ hs8A.2.2.2.2.2.2.2.2.1 ▸ hFresh0, by simp [epoch], by simp [epoch],
            by simp [epoch]⟩
        · exact ⟨by simp [epoch], by simp [epoch], by simp [epoch], fun _ ↦ by
            have hN : AllocUnder s2.scope (s2.nextArr + 0) (s8.arrEnv 11) :=
              (hNewInPool 11 (by decide)).1
            exact AllocUnder.mono (by omega) hN⟩
        · exact ⟨by simp [epoch], by simp [epoch], by simp [epoch], fun _ ↦ by
            have hN : AllocUnder s2.scope (s2.nextArr + 3) (s8.arrEnv 12) :=
              (hNewInPool 12 (by decide)).1
            exact AllocUnder.mono (by omega) hN⟩
        · exact ⟨by simp [epoch], by simp [epoch], by simp [epoch], fun _ ↦ by
            have hN : AllocUnder s2.scope (s2.nextArr + 4) (s8.arrEnv 13) :=
              (hNewInPool 13 (by decide)).1
            exact AllocUnder.mono (by omega) hN⟩
      have hEA := hEpBound a ha; have hEB := hEpBound b hb
      have hEaLe : epoch a ≤ 3 := by dsimp [epoch]; split_ifs <;> omega
      have hEbLe : epoch b ≤ 3 := by dsimp [epoch]; split_ifs <;> omega
      rcases (show epoch a = 0 ∨ epoch a = 1 ∨ epoch a = 2 by omega) with h0 | h1 | h2
      · have hB0 : AllocUnder s.scope s.nextArr (s8.arrEnv b) := by
          rcases (show epoch b = 1 ∨ epoch b = 2 ∨ epoch b = 3 by omega) with hb1 | hb2 | hb3
          · exact (hEB.2.1 hb1).1
          · exact AllocUnder.mono (le_of_lt hs1Nx) (hs1Sc ▸ (hEB.2.2.1 hb2).1)
          · exact AllocUnder.mono (le_of_lt (lt_trans hs1Nx hs2Nx)) (hs1Sc ▸ hs2Sc ▸ hEB.2.2.2 hb3)
        exact AllocUnder.ne_of_not (hEA.1 h0) hB0
      · have hB1 : AllocUnder s1.scope s1.nextArr (s8.arrEnv b) := by
          rcases (show epoch b = 2 ∨ epoch b = 3 by omega) with hb2 | hb3
          · exact (hEB.2.2.1 hb2).1
          · exact AllocUnder.mono (le_of_lt hs2Nx) (hs2Sc ▸ hEB.2.2.2 hb3)
        exact AllocUnder.ne_of_not (hEA.2.1 h1).2 hB1
      · have hB2 : AllocUnder s2.scope s2.nextArr (s8.arrEnv b) := hEB.2.2.2 (by omega)
        exact AllocUnder.ne_of_not (hEA.2.2.1 h2).2 hB2
    intro a ha b hb hab
    by_cases hEqEp : epoch a = epoch b
    · have h2 : a ∈ [2, 3, 4, 5, 6] ∧ b ∈ [2, 3, 4, 5, 6] ∨
          a ∈ [0, 7, 11, 12, 13] ∧ b ∈ [0, 7, 11, 12, 13] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [epoch] at hEqEp hab ⊢
      rcases h2 with ⟨ha2, hb2⟩ | ⟨ha3, hb3⟩
      · have ha6 : a ∈ [2, 3, 4, 5, 6, 19] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2 ⊢
          rcases ha2 with rfl | rfl | rfl | rfl | rfl <;> simp
        have hb6 : b ∈ [2, 3, 4, 5, 6, 19] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb2 ⊢
          rcases hb2 with rfl | rfl | rfl | rfl | rfl <;> simp
        have hEqA : s8.arrEnv a = s2.arrEnv a := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2
          rcases ha2 with rfl | rfl | rfl | rfl | rfl
          · exact hs8A.2.2.1
          · exact hs8A.2.2.2.1
          · exact hs8A.2.2.2.2.1
          · exact hs8A.2.2.2.2.2.1
          · exact hs8A.2.2.2.2.2.2.1
        have hEqB : s8.arrEnv b = s2.arrEnv b := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb2
          rcases hb2 with rfl | rfl | rfl | rfl | rfl
          · exact hs8A.2.2.1
          · exact hs8A.2.2.2.1
          · exact hs8A.2.2.2.2.1
          · exact hs8A.2.2.2.2.2.1
          · exact hs8A.2.2.2.2.2.2.1
        rw [hEqA, hEqB]; exact hs2DisjNew a ha6 b hb6 hab
      · let off : ℕ → ℕ := fun r ↦
          if r = 11 then 0 else if r = 0 then 1 else if r = 7 then 2 else if r = 12 then 3 else 4
        have hNeOff : off a ≠ off b := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha3 hb3
          rcases ha3 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hb3 with rfl | rfl | rfl | rfl | rfl <;> dsimp [off] <;> omega
        rcases lt_or_gt_of_ne hNeOff with hlt | hgt
        · intro hEq
          have hNa := hNewInPool a ha3; have hNb := hNewInPool b hb3
          dsimp only [off] at hlt
          exact hNa.2 (hEq ▸ AllocUnder.mono (by omega) hNb.1)
        · intro hEq
          have hNa := hNewInPool a ha3; have hNb := hNewInPool b hb3
          dsimp only [off] at hgt
          exact hNb.2 (hEq.symm ▸ AllocUnder.mono (by omega) hNa.1)
    · rcases lt_or_gt_of_ne hEqEp with hlt | hgt
      · exact hDiffEpoch a ha b hb hlt
      · exact (hDiffEpoch b hb a ha hgt).symm
  -- Work & depth bounds
  have hLen3 : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n := hs2E0
  have hLen4 : (WExpr.sub (.reg 0) (.reg 3)).eval w s3.mem s3.arrEnv s3.env = n - nIso0 := by
    simp [s3, hs2E0, hs2E3]
  have hLen5 : (WExpr.const 2).eval w s4.mem s4.arrEnv s4.env = 2 := rfl
  have hLen6 : (WExpr.mul (.reg 7) (.reg 6)).eval w s5.mem s5.arrEnv s5.env = slots :=
    (hMulF s5 hs2E7 hs2E6).2
  have hLen7 : (WExpr.mul (.reg 7) (.reg 6)).eval w s6.mem s6.arrEnv s6.env = slots :=
    (hMulF s6 hs2E7 hs2E6).2
  have hE3to8 := Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 (Eval.seq hE6 (Eval.seq hE7 hE8))))
  refine ⟨s8, _, _, _, _, nIso0, Eval.seq hE1 (Eval.seq hE2 hE3to8),
    hs8Sc, by rw [hs8Nx]; omega,
    by simp [s8],
    by simp [s8, s7, s6, s5, s4, s3, hs2E3, nIso0],
    by simp [s8, s7, s6, s5, s4, s3, hs2E4],
    by simp [s8, s7, s6, s5, s4, s3, hs2E6],
    by simp [s8, s7, s6, s5, s4, s3, hs2E7],
    hs8A.2.2.2.2.2.2.2.2.1, hDisj8, hFresh8, hAlloc0, hPres0, hInv0, hIso0,
    by
      rw [hLen3, hLen4, hLen5, hLen6, hLen7]
      have hClogK : Nat.clog 2 k ≤ slots := by omega
      simp; omega,
    by
      simp; omega⟩

end Papers.arxiv_2608_08296
