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

public import Papers.arxiv_2608_08296.LubyMISPhase
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Deterministic Maximal Independent Set Subroutine (`lubyMISSubProg`)

This module implements and verifies `lubyMISSubProg`, a strict CREW PRAM deterministic Maximal
Independent Set subroutine satisfying Property (B) of Theorem 5.1
(`BootstrappingBase.ExtendableGraphProblem.subroutine_spec`) with work
`O((n' + m') * log^5 (n + 2) + 1)` and depth `O(log^6 (n + 2))`.

When `m' = 0` the subroutine skips the phase loop in `O(1)` overhead and directly commits every
isolated vertex; when `m' ≥ 1` it runs `R_max = 64 * K0^2 * (2 * K0 + 1)` contracting phases of
`lubyMISPhaseProg` (`K0 = ⌈log₂(n' + 2)⌉`), proves `m_F = 0` via `mis_phases_eliminate_edges`,
and commits the remaining isolated active vertices via a conflict-free `parWrite`.

## Main definitions

- `lubyMISSubProg`: strict CREW PRAM deterministic MIS subroutine on any CSR graph `H`.

## Main results

- `eval_lubyMISSubProg`: exact strict-CREW specification matching
  `ExtendableGraphProblem.subroutine_spec` with `a = 5, cB = 2000000000, dB = 6`.
-/

namespace Papers.arxiv_2608_08296

public section

/-! ### Program Definition -/

private def lubyMISSubLoopBlock : PRAMProg :=
  .seq (.call [.add (.reg 0) (.const 2)] [] [3, 4] [] ceilLog2Prog) <|
  .seq (.setReg 5 (.mul (.mul (.const 64) (.mul (.reg 3) (.reg 3)))
    (.add (.mul (.const 2) (.reg 3)) (.const 1)))) <|
  .forLoop 8 (.reg 5)
    (.ifNz (.reg 7)
      (.call [.reg 6, .reg 7] [6, 7, 8, 4] [6, 7] [6, 7, 8] lubyMISPhaseProg)
      .skip)

/-- Strict CREW PRAM deterministic Maximal Independent Set subroutine satisfying Property (B) of
Theorem 5.1 (`BootstrappingBase.ExtendableGraphProblem.subroutine_spec`).
Inputs: `env 0 = n'`, `env 1 = m'`, `env 2 = n` (`n' ≤ n`),
`arr 0 = hOff`, `arr 1 = hData`, `arr 2 = aux0`, `arr 3 = aux1`.
Output: fresh `arr 0 = solArr` satisfying `MISSolValid H Finset.univ`. -/
def lubyMISSubProg : PRAMProg :=
  .seq (.allocFill 4 15 (.reg 0) (.const 0)) <|
  .seq (.allocFill 5 15 (.reg 0) (.reg 15)) <|
  .seq (.setReg 6 (.reg 0)) <|
  .seq (.setReg 7 (.reg 1)) <|
  .seq (.copyArrReg 6 0) <|
  .seq (.copyArrReg 7 1) <|
  .seq (.copyArrReg 8 5) <|
  .seq (.ifNz (.reg 1) lubyMISSubLoopBlock .skip) <|
  .seq (.parWrite 15 (.reg 6) (.const 1) 4 (.load 8 (.reg 15)) (.const 1)) <|
  .copyArrReg 0 4

/-! ### Arithmetic & Edge-Monotonicity Helpers -/

private theorem mis_two_mul_edges_le_sq {n' : ℕ} (H : SimpleGraph (Fin n')) [DecidableRel H.Adj] :
    2 * H.edgeFinset.card ≤ n' * n' := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
  calc ∑ v : Fin n', H.degree v ≤ ∑ _v : Fin n', n' :=
        Finset.sum_le_sum fun v _ ↦ le_of_lt (by simpa using H.degree_lt_card_verts v)
    _ = n' * n' := by simp

private theorem hist_le_zero {mHist : ℕ → ℕ} {r : ℕ}
    (hDec : ∀ t < r, mHist (t + 1) ≤ mHist t) : mHist r ≤ mHist 0 := by
  induction r with
  | zero => exact le_refl _
  | succ k ih =>
    exact le_trans (hDec k (Nat.lt_succ_self k)) (ih fun t ht ↦ hDec t (Nat.lt_succ_of_lt ht))

private theorem sub_arith_bounds {w n' n m' : ℕ} (hn'n : n' ≤ n)
    (hWord : 16000000 * ((n + 2) ^ 14 + 2 * m' + 2) < 2 ^ w) :
    let K0 := Nat.clog 2 (n' + 2)
    let L := Nat.clog 2 (n + 2)
    1 ≤ K0 ∧ K0 ≤ L ∧ L ≤ n + 2 ∧
    2 * (n' + 2) < 2 ^ w ∧
    64 * K0 ^ 2 * (2 * K0 + 1) ≤ 192 * L ^ 3 ∧
    64 * K0 ^ 2 * (2 * K0 + 1) < 2 ^ w ∧
    ∀ n_r ≤ n', 1000 * (n' + n_r + 2) ^ 6 < 2 ^ w := by
  intro K0 L
  have hK0Pos : 1 ≤ K0 := Nat.clog_pos (by omega) (by omega)
  have hK0LeL : K0 ≤ L := Nat.clog_mono_right 2 (by omega)
  have hLLeN : L ≤ n + 2 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt Nat.lt_two_pow_self)
  have hN14 : n + 2 ≤ (n + 2) ^ 14 := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega) (show 1 ≤ 14 by omega)
  have hN3_14 : (n + 2) ^ 3 ≤ (n + 2) ^ 14 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hRLe : 64 * K0 ^ 2 * (2 * K0 + 1) ≤ 192 * L ^ 3 := by
    have hK2 : K0 ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hK0LeL 2
    have h2K1 : 2 * K0 + 1 ≤ 3 * L := by omega
    calc 64 * K0 ^ 2 * (2 * K0 + 1) ≤ 64 * L ^ 2 * (3 * L) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 64 hK2) h2K1
      _ = 192 * L ^ 3 := by ring
  have hL3 : L ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left hLLeN 3
  have hRlt : 64 * K0 ^ 2 * (2 * K0 + 1) < 2 ^ w := by
    have h1 : 192 * L ^ 3 ≤ 192 * (n + 2) ^ 14 :=
      Nat.mul_le_mul_left 192 (le_trans hL3 hN3_14)
    omega
  refine ⟨hK0Pos, hK0LeL, hLLeN, by omega, hRLe, hRlt, fun n_r hnr ↦ ?_⟩
  have hSumSq : n' + n_r + 2 ≤ (n + 2) ^ 2 := by
    have h2 : 2 * (n + 2) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul_right _ (by omega)
    rw [sq]; omega
  have hPow12 : (n' + n_r + 2) ^ 6 ≤ (n + 2) ^ 14 := by
    calc (n' + n_r + 2) ^ 6 ≤ ((n + 2) ^ 2) ^ 6 := Nat.pow_le_pow_left hSumSq 6
      _ = (n + 2) ^ 12 := by rw [← pow_mul]
      _ ≤ (n + 2) ^ 14 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1000 := Nat.mul_le_mul_left 1000 hPow12
  omega

private theorem sub_loop_step_bounds {n' m' n_r m_r L Wp Dp : ℕ}
    (hm' : 1 ≤ m') (hnr : n_r ≤ n') (hmr : m_r ≤ m')
    (hL : 1 ≤ L) (hK0L : Nat.clog 2 (n' + 2) ≤ L)
    (hWp : Wp ≤ 620000 * (n_r + 2 * m_r + 2) * (Nat.clog 2 (n_r + 2) + 1) ^ 2)
    (hDp : Dp ≤ 80000 * (Nat.clog 2 (n_r + 2) + 1) ^ 3) :
    Wp + 10 ≤ 9930000 * (n' + m') * L ^ 2 ∧
    Dp + 10 ≤ 650000 * L ^ 3 := by
  have hKrLe : Nat.clog 2 (n_r + 2) ≤ L := le_trans (Nat.clog_mono_right 2 (by omega)) hK0L
  have hKr1 : Nat.clog 2 (n_r + 2) + 1 ≤ 2 * L := by omega
  have hKr2 : (Nat.clog 2 (n_r + 2) + 1) ^ 2 ≤ 4 * L ^ 2 := by
    calc (Nat.clog 2 (n_r + 2) + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left hKr1 2
      _ = 4 * L ^ 2 := by ring
  have hKr3 : (Nat.clog 2 (n_r + 2) + 1) ^ 3 ≤ 8 * L ^ 3 := by
    calc (Nat.clog 2 (n_r + 2) + 1) ^ 3 ≤ (2 * L) ^ 3 := Nat.pow_le_pow_left hKr1 3
      _ = 8 * L ^ 3 := by ring
  have hNM : n_r + 2 * m_r + 2 ≤ 4 * (n' + m') := by omega
  have hBaseW : 1 ≤ (n' + m') * L ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos hL)
  have hBaseD : 1 ≤ L ^ 3 := Nat.pow_pos hL
  have hWp' : Wp ≤ 9920000 * ((n' + m') * L ^ 2) := by
    calc Wp ≤ 620000 * (n_r + 2 * m_r + 2) * (Nat.clog 2 (n_r + 2) + 1) ^ 2 := hWp
      _ ≤ 620000 * (4 * (n' + m')) * (4 * L ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 620000 hNM) hKr2
      _ = 9920000 * ((n' + m') * L ^ 2) := by ring
  have hDp' : Dp ≤ 640000 * L ^ 3 := by
    calc Dp ≤ 80000 * (Nat.clog 2 (n_r + 2) + 1) ^ 3 := hDp
      _ ≤ 80000 * (8 * L ^ 3) := Nat.mul_le_mul_left 80000 hKr3
      _ = 640000 * L ^ 3 := by ring
  have hEqW : 9930000 * (n' + m') * L ^ 2 = 9930000 * ((n' + m') * L ^ 2) := by ring
  omega

private theorem eval_lubyMISSubLoopBlock {w n' n : ℕ} {H : SimpleGraph (Fin n')}
    [DecidableRel H.Adj]
    {s s7 : PRAMState} {solArr : ArrId}
    (hw : 4 ≤ w) (hn'n : n' ≤ n) (hm'Pos : 1 ≤ H.edgeFinset.card)
    (hWord : 16000000 * ((n + 2) ^ 14 + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hSolAl : AllocUnder s.scope s.nextArr solArr)
    (hs7Sc : s7.scope = s.scope) (hs7Nx : s.nextArr < s7.nextArr)
    (hs7E0 : s7.env 0 = n') (hs7E6 : s7.env 6 = n') (hs7E7 : s7.env 7 = H.edgeFinset.card)
    (hs7A4 : s7.arrEnv 4 = solArr)
    (hs7NA : ∀ q ∈ [4, 6, 7, 8], ¬ AllocUnder s7.scope s7.nextArr (s7.arrEnv q))
    (hs7Disj : ∀ q ∈ [6, 7, 8], s7.arrEnv 4 ≠ s7.arrEnv q)
    (hs7Pres0 : ∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s7.mem aid idx = s.mem aid idx)
    (hs7CSR : CSRGraph (H.comap id) w s7.mem (s7.arrEnv 6) (s7.arrEnv 7))
    (hs7Orig : ∀ v : Fin n', s7.mem (s7.arrEnv 8) v.1 = (id v).1)
    (hs7Inv : MISPhaseInv H id s7.mem solArr) :
    let m' := H.edgeFinset.card
    let L := Nat.clog 2 (n + 2)
    ∃ s8 W D R T_set, ∃ (n_F : ℕ) (orig_F : Fin n_F → Fin n'),
      Eval .crew w lubyMISSubLoopBlock s7 s8 W D R T_set ∧
      s8.scope = s.scope ∧ s7.nextArr ≤ s8.nextArr ∧
      s8.env 6 = n_F ∧ n_F ≤ n' ∧
      s8.arrEnv 4 = solArr ∧ s8.arrEnv 4 ≠ s8.arrEnv 8 ∧
      (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s8.mem aid idx = s.mem aid idx) ∧
      (∀ v : Fin n_F, s8.mem (s8.arrEnv 8) v.1 = (orig_F v).1) ∧
      MISPhaseInv H orig_F s8.mem solArr ∧
      (H.comap orig_F).edgeFinset.card = 0 ∧
      W ≤ 1950000000 * ((n' + m') * L ^ 5 + 1) ∧
      D ≤ 150000000 * L ^ 6 + 1000 := by
  intro m' L
  set K0 := Nat.clog 2 (n' + 2)
  set R_max := 64 * K0 ^ 2 * (2 * K0 + 1)
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  rcases sub_arith_bounds hn'n hWord with
    ⟨hK0Pos, hK0LeL, _, hn'2Lt, hRLe, hRlt, hPhaseBnd⟩
  change 1 ≤ K0 at hK0Pos
  change K0 ≤ L at hK0LeL
  change R_max ≤ 192 * L ^ 3 at hRLe
  change R_max < 2 ^ w at hRlt
  have hRDef : R_max = 64 * K0 ^ 2 * (2 * K0 + 1) := rfl
  have hLPos : 1 ≤ L := le_trans hK0Pos hK0LeL
  -- Step 1: `call ceilLog2Prog` on `n' + 2` → `reg 3 = K0`
  let sc1 : PRAMState :=
    { mem := s7.mem
      env := fun q ↦
        ([WExpr.add (.reg 0) (.const 2)].map (WExpr.eval w s7.mem s7.arrEnv s7.env)).getD q 0
      arrEnv := fun q ↦ s7.arrEnv (([] : List ℕ).getD q 0)
      scope := s7.nextArr :: s7.scope
      nextArr := 0 }
  have hsc1_0 : sc1.env 0 = n' + 2 := by
    simp [sc1, hs7E0]
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := sc1) (by omega)
      (by rw [hsc1_0]; exact hn'2Lt) with
    ⟨sb1, W1, D1, _, _, hEb1, hM1, _, _, _, hK0Eq, _, hW1, hD1, _, _⟩
  rw [hsc1_0] at hK0Eq hW1 hD1
  have hCall1 := Eval.call (mode := .crew) (w := w) (argExprs := [.add (.reg 0) (.const 2)])
    (arrArgs := []) (retRegs := [3, 4]) (retArrs := []) (body := ceilLog2Prog) (s := s7)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_add (WExpr.fits_reg (by rw [hs7E0]; omega))
        (WExpr.fits_const (c := 2) (by omega)) (by simp [hs7E0]; omega)) hEb1
  set s1 : PRAMState :=
    { s7 with
      mem := sb1.mem
      env := writeRegs s7.env [3, 4] ((List.range 2).map sb1.env)
      arrEnv := writeRegs s7.arrEnv [] ((List.range 0).map sb1.arrEnv)
      nextArr := s7.nextArr + 1 }
  have hs1M : s1.mem = s7.mem := hM1
  have hs1A : ∀ q, s1.arrEnv q = s7.arrEnv q := fun _ ↦ rfl
  have hs1E3 : s1.env 3 = K0 := by simp [s1, List.range_succ, hK0Eq, K0]
  have hs1E6 : s1.env 6 = n' := by simp [s1, List.range_succ, hs7E6]
  have hs1E7 : s1.env 7 = m' := by simp [s1, List.range_succ, hs7E7, m']
  -- Step 2: `setReg 5` = `R_max = 64 * K0^2 * (2 * K0 + 1)`
  have hK0Lt : K0 < 2 ^ w := by
    have : K0 ≤ 64 * K0 ^ 2 * (2 * K0 + 1) := by
      have h1 : K0 ≤ K0 ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right K0 hK0Pos
      have h2 : K0 ^ 2 ≤ 64 * K0 ^ 2 * (2 * K0 + 1) := by
        calc K0 ^ 2 = 1 * K0 ^ 2 * 1 := by ring
          _ ≤ 64 * K0 ^ 2 * (2 * K0 + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
      omega
    omega
  have hK0SqLt : K0 * K0 < 2 ^ w := by
    have : K0 * K0 ≤ 64 * K0 ^ 2 * (2 * K0 + 1) := by
      rw [sq]
      calc K0 * K0 = 1 * (K0 * K0) * 1 := by ring
        _ ≤ 64 * (K0 * K0) * (2 * K0 + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    omega
  have h64K0SqLt : 64 * (K0 * K0) < 2 ^ w := by
    have : 64 * (K0 * K0) ≤ 64 * K0 ^ 2 * (2 * K0 + 1) := by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2K01Lt : 2 * K0 + 1 < 2 ^ w := by
    have : 2 * K0 + 1 ≤ 64 * K0 ^ 2 * (2 * K0 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.pow_pos hK0Pos))
    omega
  let s2 := s1.setReg 5 R_max
  have hE2 : Eval .crew w (.setReg 5 (.mul (.mul (.const 64) (.mul (.reg 3) (.reg 3)))
      (.add (.mul (.const 2) (.reg 3)) (.const 1)))) s1 s2 11 11 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_mul
        (WExpr.fits_mul (WExpr.fits_const (c := 64) (by omega))
          (WExpr.fits_mul (WExpr.fits_reg (by rw [hs1E3]; exact hK0Lt))
            (WExpr.fits_reg (by rw [hs1E3]; exact hK0Lt))
            (by simpa [hs1E3] using hK0SqLt))
          (by simpa [hs1E3] using h64K0SqLt))
        (WExpr.fits_add
          (WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
            (WExpr.fits_reg (by rw [hs1E3]; exact hK0Lt))
            (by simp [hs1E3]; omega))
          (WExpr.fits_const (c := 1) (by omega))
          (by simpa [hs1E3] using h2K01Lt))
        (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul,
            WordBinOp.eval_add, hs1E3]
            simpa only [R_max, sq] using hRlt))
      (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul,
          WordBinOp.eval_add, hs1E3, R_max, sq])
      (by funext q; rfl)
  -- Step 3: `forLoop` of `R_max` phases
  let Inv : ℕ → PRAMState → Prop := fun r st ↦
    st.scope = s.scope ∧ s7.nextArr + 1 ≤ st.nextArr ∧
    st.arrEnv 4 = solArr ∧
    (∀ q ∈ [4, 6, 7, 8], ¬ AllocUnder st.scope st.nextArr (st.arrEnv q)) ∧
    (∀ q ∈ [6, 7, 8], st.arrEnv 4 ≠ st.arrEnv q) ∧
    (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid idx = s.mem aid idx) ∧
    ∃ (n_r : ℕ) (orig : Fin n_r → Fin n') (mHist : ℕ → ℕ),
      n_r ≤ n' ∧ st.env 6 = n_r ∧ st.env 7 = (H.comap orig).edgeFinset.card ∧
      CSRGraph (H.comap orig) w st.mem (st.arrEnv 6) (st.arrEnv 7) ∧
      (∀ v : Fin n_r, st.mem (st.arrEnv 8) v.1 = (orig v).1) ∧
      MISPhaseInv H orig st.mem solArr ∧
      mHist 0 = m' ∧ mHist r = (H.comap orig).edgeFinset.card ∧
      (∀ t < r, mHist (t + 1) ≤ mHist t ∧ mHist t ≤ 64 * K0 ^ 2 * (mHist t - mHist (t + 1)))
  have hInv0 : Inv 0 s2 := by
    refine ⟨hs7Sc, le_refl _, hs7A4,
      fun q hq ↦ by
        change ¬ AllocUnder s7.scope (s7.nextArr + 1) (s7.arrEnv q)
        exact fun hA ↦ hs7NA q hq (AllocUnder.mono (by omega) hA),
      hs7Disj,
      fun aid idx hNA ↦ by change s1.mem aid idx = _; rw [hs1M]; exact hs7Pres0 aid idx hNA,
      n', id, fun _ ↦ m', le_refl _,
      by simp [s2, hs1E6],
      by simp [s2, hs1E7, m']; rfl,
      by change CSRGraph (H.comap id) w s1.mem (s7.arrEnv 6) (s7.arrEnv 7)
         rw [hs1M]; exact hs7CSR,
      fun v ↦ by change s1.mem (s7.arrEnv 8) v.1 = _; rw [hs1M]; exact hs7Orig v,
      by change MISPhaseInv H id s1.mem solArr; rw [hs1M]; exact hs7Inv,
      rfl, rfl, fun t ht ↦ absurd ht (Nat.not_lt_zero t)⟩
  let Wstep := 9930000 * (n' + m') * L ^ 2
  let Dstep := 650000 * L ^ 3
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 8) (countExpr := .reg 5)
      (body := .ifNz (.reg 7)
        (.call [.reg 6, .reg 7] [6, 7, 8, 4] [6, 7] [6, 7, 8] lubyMISPhaseProg) .skip)
      (s := s2) (WExpr.fits_reg (by simpa [s2] using hRlt))
      Inv (fun _ ↦ Wstep) (fun _ ↦ Dstep) (fun _ _ ↦ True) (fun _ _ ↦ True) hInv0
      (fun r hr st hI ↦ by
        have hrLt : r < R_max := by simpa [s2] using hr
        rcases hI with ⟨hSc, hNx, hA4, hNA, hDisj, hPres0,
          n_r, orig, mHist, hnrLe, hE6, hE7, hCSRr, hOrigr, hInvr, hM0, hMr, hDec⟩
        have hmLeM' : (H.comap orig).edgeFinset.card ≤ m' :=
          hMr ▸ hM0 ▸ hist_le_zero fun t ht ↦ (hDec t ht).1
        have hBaseW : 1 ≤ (n' + m') * L ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos hLPos)
        have hBaseD : 1 ≤ L ^ 3 := Nat.pow_pos hLPos
        let st0 := st.setReg 8 r
        have hst0E6 : st0.env 6 = n_r := by simp [st0, hE6]
        have hst0E7 : st0.env 7 = (H.comap orig).edgeFinset.card := by
          simp [st0, hE7]
        have hFit7 : (WExpr.reg 7).Fits w st0.mem st0.arrEnv st0.env :=
          WExpr.fits_reg (by rw [hst0E7]; omega)
        by_cases hm0 : (H.comap orig).edgeFinset.card = 0
        · have hIf := Eval.ifNz_false (mode := .crew)
            (pThen := .call [.reg 6, .reg 7] [6, 7, 8, 4] [6, 7] [6, 7, 8] lubyMISPhaseProg)
            hFit7 (by rw [WExpr.eval_reg, hst0E7, hm0]) (Eval.skip (mode := .crew) (w := w) st0)
          refine ⟨by omega, st0, _, _, _, _, hIf,
            ⟨hSc, hNx, hA4, hNA, hDisj, hPres0, n_r, orig,
             fun t ↦ if t ≤ r then mHist t else 0, hnrLe, hst0E6, hst0E7, hCSRr, hOrigr, hInvr,
             by simp [hM0], by simp [hm0], fun t ht ↦ ?_⟩,
            by simp only [WExpr.cost_reg, Wstep]; have hEq : 9930000 * (n' + m') * L ^ 2 =
                 9930000 * ((n' + m') * L ^ 2) := by ring
               omega,
            by simp only [WExpr.cost_reg, Dstep]; omega,
            fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
          · by_cases htr : t < r
            · have h1 : t ≤ r := le_of_lt htr
              have h2 : t + 1 ≤ r := htr
              simp only [h1, h2, ↓reduceIte]; exact hDec t htr
            · have htEq : t = r := by omega
              subst htEq
              simp [show ¬ t + 1 ≤ t by omega, hMr, hm0]
        · have hmPos : 1 ≤ (H.comap orig).edgeFinset.card := Nat.pos_of_ne_zero hm0
          let scP : PRAMState :=
            { mem := st0.mem
              env := fun q ↦
                ([WExpr.reg 6, .reg 7].map (WExpr.eval w st0.mem st0.arrEnv st0.env)).getD q 0
              arrEnv := fun q ↦ st0.arrEnv ([6, 7, 8, 4].getD q 0)
              scope := st0.nextArr :: st0.scope
              nextArr := 0 }
          rcases eval_lubyMISPhaseProg (H0 := H) (orig := orig) (s := scP) hw hmPos
              (hPhaseBnd n_r hnrLe)
              (by simp [scP, hst0E6]) (by simp [scP, hst0E7])
              (fun q hq ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl | rfl | rfl
                · exact fun hA ↦ hNA 6 (by decide) (AllocUnder.of_child hA)
                · exact fun hA ↦ hNA 7 (by decide) (AllocUnder.of_child hA)
                · exact fun hA ↦ hNA 8 (by decide) (AllocUnder.of_child hA)
                · exact fun hA ↦ hNA 4 (by decide) (AllocUnder.of_child hA))
              (fun q hq ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl | rfl
                · exact hDisj 6 (by decide)
                · exact hDisj 7 (by decide)
                · exact hDisj 8 (by decide))
              hCSRr hOrigr (hA4.symm ▸ hInvr) with
            ⟨sbP, WP, DP, _, _, n_next, orig', hEbP, _, _, hNnextLe, hsbPE0, hsbPE1,
              hsbPAl, hsbPA3, hsbPPres, hCSR', hOrig', hInv', hMnextLe, hContract, hWP, hDP⟩
          have hCallP := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 6, .reg 7])
            (arrArgs := [6, 7, 8, 4]) (retRegs := [6, 7]) (retArrs := [6, 7, 8])
            (body := lubyMISPhaseProg) (s := st0)
            (fun e he ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact WExpr.fits_reg (by rw [hst0E6]; omega)
              · exact WExpr.fits_reg (by rw [hst0E7]; omega)) hEbP
          set st1 : PRAMState :=
            { st0 with
              mem := sbP.mem
              env := writeRegs st0.env [6, 7] ((List.range 2).map sbP.env)
              arrEnv := writeRegs st0.arrEnv [6, 7, 8] ((List.range 3).map sbP.arrEnv)
              nextArr := st0.nextArr + 1 }
          have hst1Nx : st1.nextArr = st.nextArr + 1 := rfl
          have hIf := Eval.ifNz_true (mode := .crew) (pElse := .skip) hFit7
            (by rw [WExpr.eval_reg, hst0E7]; exact hm0) hCallP
          have hst1A4 : st1.arrEnv 4 = solArr := by
            simp [st1, List.range_succ, st0, hA4]
          have hst1A678 : st1.arrEnv 6 = sbP.arrEnv 0 ∧ st1.arrEnv 7 = sbP.arrEnv 1 ∧
              st1.arrEnv 8 = sbP.arrEnv 2 := by
            refine ⟨?_, ?_, ?_⟩ <;> simp [st1, List.range_succ]
          have hK0Contract : (H.comap orig).edgeFinset.card ≤
              64 * K0 ^ 2 *
                ((H.comap orig).edgeFinset.card - (H.comap orig').edgeFinset.card) := by
            have hKMono : Nat.clog 2 (n_r + 2) ≤ K0 := Nat.clog_mono_right 2 (by omega)
            exact le_trans hContract (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hKMono 2)))
          have hWD := sub_loop_step_bounds hm'Pos hnrLe hmLeM' hLPos hK0LeL hWP hDP
          change WP + 10 ≤ Wstep ∧ DP + 10 ≤ Dstep at hWD
          refine ⟨by omega, st1, _, _, _, _, hIf,
            ⟨hSc, by change s7.nextArr + 1 ≤ st.nextArr + 1; omega, hst1A4,
             fun q hq ↦ by
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
               rcases hq with rfl | rfl | rfl | rfl
               · rw [hst1A4, ← hA4]
                 exact fun hA ↦ hNA 4 (by decide) (AllocUnder.mono (by omega) hA)
               · rw [hst1A678.1]; exact not_allocUnder_succ_of_child (hsbPAl 0 (by decide))
               · rw [hst1A678.2.1]; exact not_allocUnder_succ_of_child (hsbPAl 1 (by decide))
               · rw [hst1A678.2.2]; exact not_allocUnder_succ_of_child (hsbPAl 2 (by decide)),
             fun q hq ↦ by
               rw [hst1A4, ← hA4]
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
               rcases hq with rfl | rfl | rfl
               · rw [hst1A678.1]
                 exact fun hEq ↦ hNA 4 (by decide)
                   (hEq ▸ AllocUnder.of_child (hsbPAl 0 (by decide)))
               · rw [hst1A678.2.1]
                 exact fun hEq ↦ hNA 4 (by decide)
                   (hEq ▸ AllocUnder.of_child (hsbPAl 1 (by decide)))
               · rw [hst1A678.2.2]
                 exact fun hEq ↦ hNA 4 (by decide)
                   (hEq ▸ AllocUnder.of_child (hsbPAl 2 (by decide))),
             fun aid idx hNA0 ↦
               (hsbPPres aid idx
                 (fun hEq ↦ hNA0 (by
                   have hEq' : aid = solArr := hEq.trans hA4
                   exact hEq' ▸ hSolAl))
                 (fun hA ↦ hNA0 (by
                   have h1 := AllocUnder.of_child hA
                   change AllocUnder st.scope st.nextArr aid at h1
                   rw [hSc] at h1; exact AllocUnder.mono (by omega) h1))).trans
                 (hPres0 aid idx hNA0),
             n_next, orig', fun t ↦ if t ≤ r then mHist t else (H.comap orig').edgeFinset.card,
             le_trans hNnextLe hnrLe,
             by simp [st1, List.range_succ, hsbPE0],
             by simp [st1, List.range_succ, hsbPE1],
             by change CSRGraph (H.comap orig') w sbP.mem (st1.arrEnv 6) (st1.arrEnv 7)
                rw [hst1A678.1, hst1A678.2.1]; exact hCSR',
             fun v ↦ by change sbP.mem (st1.arrEnv 8) v.1 = _; rw [hst1A678.2.2]; exact hOrig' v,
             by change MISPhaseInv H orig' sbP.mem solArr
                have hA3 : sbP.arrEnv 3 = solArr := by
                  simpa [scP, st0, hA4] using hsbPA3
                exact hA3 ▸ hInv',
             by simp [hM0], by simp, fun t ht ↦ ?_⟩,
            by simp
               omega,
            by simp
               omega,
            fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
          · by_cases htr : t < r
            · have h1 : t ≤ r := le_of_lt htr
              have h2 : t + 1 ≤ r := htr
              simp only [h1, h2, ↓reduceIte]; exact hDec t htr
            · have htEq : t = r := by omega
              subst htEq
              simp only [le_refl, ↓reduceIte, show ¬ t + 1 ≤ t by omega, hMr]
              exact ⟨hMnextLe, hK0Contract⟩) with
    ⟨s3, Wl, Dl, _, _, hLoop, hInvF, hWl, hDl, _, _⟩
  have hCntEq : (WExpr.reg 5).eval w s2.mem s2.arrEnv s2.env = R_max := by
    simp [s2]
  rw [hCntEq] at hInvF hWl hDl
  rcases hInvF with ⟨hs3Sc, hs3Nx, hs3A4, _, hs3Disj, hs3Pres0,
    n_F, orig_F, mHist, hnFLe, hs3E6, _, _, hs3Orig, hs3Inv, hM0, hMR, hDec⟩
  -- Apply `mis_phases_eliminate_edges` to conclude `m_F = 0`
  have hMFZero : (H.comap orig_F).edgeFinset.card = 0 := by
    let mFull : ℕ → ℕ := fun t ↦ if t ≤ R_max then mHist t else 0
    have hm0Sq : mFull 0 ≤ n' * n' := by
      simp only [mFull, Nat.zero_le, ↓reduceIte, hM0]
      have := mis_two_mul_edges_le_sq H; omega
    have hDecFull : ∀ t, mFull (t + 1) ≤ mFull t ∧
        mFull t ≤ 64 * K0 ^ 2 * (mFull t - mFull (t + 1)) := fun t ↦ by
      by_cases ht1 : t < R_max
      · have h1 : t ≤ R_max := le_of_lt ht1
        have h2 : t + 1 ≤ R_max := ht1
        simp only [mFull, h1, h2, ↓reduceIte]; exact hDec t ht1
      · by_cases ht2 : t = R_max
        · subst ht2
          simp only [mFull, le_refl, ↓reduceIte, show ¬ R_max + 1 ≤ R_max by omega, Nat.sub_zero]
          exact ⟨Nat.zero_le _,
            Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.pow_pos hK0Pos))⟩
        · have h1 : ¬ t ≤ R_max := by omega
          have h2 : ¬ t + 1 ≤ R_max := by omega
          simp [mFull, h1, h2]
    have hZero := mis_phases_eliminate_edges (n := n') mFull hm0Sq hDecFull
    change mFull R_max = 0 at hZero
    simp only [mFull, le_refl, ↓reduceIte, hMR] at hZero
    exact hZero
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISSubLoopBlock s7 s3 _ _ R T :=
    ⟨_, _, Eval.seq hCall1 (Eval.seq hE2 hLoop)⟩
  refine ⟨s3, _, _, Rall, Tall, n_F, orig_F, hAll, hs3Sc, by omega, hs3E6, hnFLe,
    hs3A4, hs3Disj 8 (by decide), hs3Pres0, hs3Orig, hs3Inv, hMFZero, ?_, ?_⟩
  · have hSumW : ∑ _i ∈ Finset.range R_max, Wstep = R_max * Wstep := by simp
    rw [hSumW] at hWl
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_binop, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      at hWl ⊢
    have hRW : R_max * Wstep ≤ 1906560000 * ((n' + m') * L ^ 5) := by
      calc R_max * Wstep ≤ (192 * L ^ 3) * (9930000 * (n' + m') * L ^ 2) :=
            Nat.mul_le_mul_right _ hRLe
        _ = 1906560000 * ((n' + m') * L ^ 5) := by ring
    have hR3 : R_max ≤ 192 * ((n' + m') * L ^ 5) := by
      have hL35 : L ^ 3 ≤ L ^ 5 := Nat.pow_le_pow_right hLPos (by omega)
      have h1 : L ^ 3 ≤ (n' + m') * L ^ 5 :=
        le_trans hL35 (Nat.le_mul_of_pos_left _ (by omega))
      have h2 := Nat.mul_le_mul_left 192 h1
      omega
    have hK0Base : K0 ≤ (n' + m') * L ^ 5 := by
      have hL15 : L ≤ L ^ 5 := by
        simpa using Nat.pow_le_pow_right hLPos (show 1 ≤ 5 by omega)
      exact le_trans hK0LeL (le_trans hL15 (Nat.le_mul_of_pos_left _ (by omega)))
    have hPos : 1 ≤ (n' + m') * L ^ 5 := Nat.mul_pos (by omega) (Nat.pow_pos hLPos)
    omega
  · have hSumD : ∑ _i ∈ Finset.range R_max, Dstep = R_max * Dstep := by simp
    rw [hSumD] at hDl
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_binop, List.map_cons, List.map_nil,
        List.foldr_cons, List.foldr_nil]
      at hDl ⊢
    have hRD : R_max * Dstep ≤ 124800000 * L ^ 6 := by
      calc R_max * Dstep ≤ (192 * L ^ 3) * (650000 * L ^ 3) := Nat.mul_le_mul_right _ hRLe
        _ = 124800000 * L ^ 6 := by ring
    have hL36 : L ^ 3 ≤ L ^ 6 := Nat.pow_le_pow_right hLPos (by omega)
    have hL16 : L ≤ L ^ 6 := by
      simpa using Nat.pow_le_pow_right hLPos (show 1 ≤ 6 by omega)
    omega

/-! ### Full Subroutine Specification (`eval_lubyMISSubProg`) -/

/-- Exact strict-CREW specification of `lubyMISSubProg`, matching
`ExtendableGraphProblem.subroutine_spec` with `a = 5, cB = 2000000000, dB = 6`,
`wordScale = 16000000, wordExp = 14`. -/
theorem eval_lubyMISSubProg {w n' n : ℕ} (H : SimpleGraph (Fin n')) [DecidableRel H.Adj]
    {s : PRAMState}
    (hw : 4 ≤ w) (hn'n : n' ≤ n)
    (hWord : 16000000 * ((n + 2) ^ 14 + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n') (he1 : s.env 1 = H.edgeFinset.card) (_he2 : s.env 2 = n)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hInst : MISIsInstance w H s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)) :
    ∃ s' W D R T,
      Eval .crew w lubyMISSubProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      MISInstSolValid w H s'.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
        (s'.arrEnv 0) ∧
      (∀ i < n', s'.mem (s'.arrEnv 0) i < 2 ^ w) ∧
      W ≤ 2000000000 * ((n' + H.edgeFinset.card) * (Nat.clog 2 (n + 2)) ^ 5 + 1) ∧
      D ≤ 2000000000 * (Nat.clog 2 (n + 2)) ^ 6 + 2000000000 + 1 := by
  set m' := H.edgeFinset.card
  set L := Nat.clog 2 (n + 2)
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  rcases sub_arith_bounds hn'n hWord with ⟨hK0Pos, hK0LeL, _, hn'2Lt, _, _, _⟩
  have hLPos : 1 ≤ L := le_trans hK0Pos hK0LeL
  have hCopyArr : ∀ dst src (st : PRAMState),
      ∃ st', Eval .crew w (.copyArrReg dst src) st st' 1 1 (fun _ ↦ False) (fun _ ↦ False) ∧
        st'.mem = st.mem ∧ st'.env = st.env ∧ st'.scope = st.scope ∧ st'.nextArr = st.nextArr ∧
        st'.arrEnv dst = st.arrEnv src ∧ ∀ q, q ≠ dst → st'.arrEnv q = st.arrEnv q :=
    fun dst src st ↦ ⟨st.setArr dst (st.arrEnv src), Eval.copyArrReg dst src st, rfl, rfl, rfl, rfl,
      by simp, fun q hq ↦ by simp [hq]⟩
  -- Step 1: `allocFill 4` (`solArr[0..n') = 0`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 4) (var := 15) (countExpr := .reg 0)
      (valExpr := .const 0) (s := s) (WExpr.fits_reg (by rw [he0]; omega))
      (fun v hv ↦ by
        have hvn : v < n' := by simpa [he0] using hv
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨s1, hE1, hs1Sc, hs1Nx, hs1A4, hs1AOth, hs1E, hs1W, hs1O, _, _⟩
  have hs1Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hs1O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  -- Step 2: `allocFill 5` (`origId[0..n') = v`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 5) (var := 15) (countExpr := .reg 0)
      (valExpr := .reg 15) (s := s1) (WExpr.fits_reg (by rw [hs1E, he0]; omega))
      (fun v hv ↦ by
        have hvn : v < n' := by simpa [hs1E, he0] using hv
        exact ⟨by omega, WExpr.fits_reg (by simp; omega)⟩) with
    ⟨s2, hE2, hs2Sc, hs2Nx, hs2A5, hs2AOth, hs2E, hs2W, hs2O, _, _⟩
  have hs2Pres1 : ∀ aid j, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid j = s1.mem aid j :=
    fun aid j hNA ↦ hs2O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs2Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs2Pres1 aid j fun hA ↦
        hNA (by rw [hs1Sc, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs1Pres0 aid j hNA)
  -- Steps 3–7: initialize working registers and array pointers
  let s3 := s2.setReg 6 n'
  have hE3 : Eval .crew w (.setReg 6 (.reg 0)) s2 s3 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by rw [hs2E, hs1E, he0]; omega))
      (by simp [hs2E, hs1E, he0]) (by funext q; rfl)
  let s4 := s3.setReg 7 m'
  have hE4 : Eval .crew w (.setReg 7 (.reg 1)) s3 s4 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by simp [s3, hs2E, hs1E, he1]; omega))
      (by simp [s3, hs2E, hs1E, he1, m']) (by funext q; rfl)
  rcases hCopyArr 6 0 s4 with ⟨s5, hE5, hs5M, hs5E, hs5Sc, hs5Nx, hs5A, hs5AO⟩
  rcases hCopyArr 7 1 s5 with ⟨s6, hE6, hs6M, hs6E, hs6Sc, hs6Nx, hs6A, hs6AO⟩
  rcases hCopyArr 8 5 s6 with ⟨s7, hE7, hs7M, hs7E, hs7Sc, hs7Nx, hs7A, hs7AO⟩
  set solArr : ArrId := s.nextArr :: s.scope
  have hSolAl : AllocUnder s.scope s.nextArr solArr := AllocUnder.self _ _
  have hs7M' : s7.mem = s2.mem := by rw [hs7M, hs6M, hs5M]; rfl
  have hs7E' : s7.env = s4.env := by rw [hs7E, hs6E, hs5E]
  have hs7Sc' : s7.scope = s.scope := by rw [hs7Sc, hs6Sc, hs5Sc]; exact hs2Sc.trans hs1Sc
  have hs7Nx' : s7.nextArr = s.nextArr + 2 := by
    rw [hs7Nx, hs6Nx, hs5Nx]; change s2.nextArr = _; omega
  have hs7A4 : s7.arrEnv 4 = solArr := by
    rw [hs7AO 4 (by omega), hs6AO 4 (by omega), hs5AO 4 (by omega)]
    change s2.arrEnv 4 = _; rw [hs2AOth 4 (by omega), hs1A4]
  have hs7A6 : s7.arrEnv 6 = s.arrEnv 0 := by
    rw [hs7AO 6 (by omega), hs6AO 6 (by omega), hs5A]
    change s2.arrEnv 0 = _; rw [hs2AOth 0 (by omega), hs1AOth 0 (by omega)]
  have hs7A7 : s7.arrEnv 7 = s.arrEnv 1 := by
    rw [hs7AO 7 (by omega), hs6A, hs5AO 1 (by omega)]
    change s2.arrEnv 1 = _; rw [hs2AOth 1 (by omega), hs1AOth 1 (by omega)]
  have hs7A8 : s7.arrEnv 8 = (s.nextArr + 1) :: s.scope := by
    rw [hs7A, hs6AO 5 (by omega), hs5AO 5 (by omega)]
    change s2.arrEnv 5 = _; rw [hs2A5, hs1Sc, hs1Nx]
  have hs7NA : ∀ q ∈ [4, 6, 7, 8], ¬ AllocUnder s7.scope s7.nextArr (s7.arrEnv q) := fun q hq ↦ by
    rw [hs7Sc', hs7Nx']
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [hs7A4]; exact not_allocUnder_cons_of_lt (by omega)
    · rw [hs7A6]; exact fun hA ↦ hFresh 0 (by decide) (AllocUnder.mono (by omega) hA)
    · rw [hs7A7]; exact fun hA ↦ hFresh 1 (by decide) (AllocUnder.mono (by omega) hA)
    · rw [hs7A8]; exact not_allocUnder_cons_of_lt (by omega)
  have hs7Disj : ∀ q ∈ [6, 7, 8], s7.arrEnv 4 ≠ s7.arrEnv q := fun q hq hEq ↦ by
    rw [hs7A4] at hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [hs7A6] at hEq; exact hFresh 0 (by decide) (hEq ▸ hSolAl)
    · rw [hs7A7] at hEq; exact hFresh 1 (by decide) (hEq ▸ hSolAl)
    · rw [hs7A8] at hEq; have := List.cons.inj hEq; omega
  have hs7Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s7.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hs7M'.symm ▸ hs2Pres0 aid j hNA
  have hs7CSR : CSRGraph (H.comap id) w s7.mem (s7.arrEnv 6) (s7.arrEnv 7) := by
    rw [hs7A6, hs7A7]
    have hM0 := fun j ↦ hs7Pres0 _ j (hFresh 0 (by decide))
    have hM1 := fun j ↦ hs7Pres0 _ j (hFresh 1 (by decide))
    exact ⟨by rw [hM0]; exact hInst.off_zero,
      fun v ↦ by rw [hM0, hM0]; exact hInst.off_succ v,
      by rw [hM0]; exact hInst.total_lt, hInst.n_lt,
      fun v j a b ↦ by rw [hM0] at a b; rw [hM1]; exact hInst.adj_mem v j a b,
      fun v j₁ j₂ a b c d e ↦ by
        rw [hM0] at a b c d; rw [hM1, hM1] at e; exact hInst.adj_nodup v j₁ j₂ a b c d e⟩
  have hs7Orig : ∀ v : Fin n', s7.mem (s7.arrEnv 8) v.1 = (id v).1 := fun v ↦ by
    rw [hs7M', hs7A8, ← hs1Sc, ← hs1Nx, hs2W v.1 (by rw [WExpr.eval_reg, hs1E, he0]; exact v.isLt)]
    simp
  have hs7Inv : MISPhaseInv H id s7.mem solArr :=
    misPhaseInv_init H fun u ↦ by
      rw [hs7M', hs2Pres1 _ u.1 (by rw [hs1Sc, hs1Nx]; exact not_allocUnder_cons_of_lt (by omega)),
        hs1W u.1 (by rw [WExpr.eval_reg, he0]; exact u.isLt)]
      rfl
  -- Step 8: `ifNz (.reg 1) lubyMISSubLoopBlock .skip`
  have hs7E0 : s7.env 0 = n' := by rw [hs7E']; simp [s4, s3, hs2E, hs1E, he0]
  have hs7E1 : s7.env 1 = m' := by rw [hs7E']; simp [s4, s3, hs2E, hs1E, he1, m']
  have hs7E6 : s7.env 6 = n' := by rw [hs7E']; simp [s4, s3]
  have hs7E7 : s7.env 7 = m' := by rw [hs7E']; simp [s4]
  have hStep8 : ∃ s8 W8 D8 R8 T8, ∃ (n_F : ℕ) (orig_F : Fin n_F → Fin n'),
      Eval .crew w (.ifNz (.reg 1) lubyMISSubLoopBlock .skip) s7 s8 W8 D8 R8 T8 ∧
      s8.scope = s.scope ∧ s7.nextArr ≤ s8.nextArr ∧
      s8.env 6 = n_F ∧ n_F ≤ n' ∧
      s8.arrEnv 4 = solArr ∧ s8.arrEnv 4 ≠ s8.arrEnv 8 ∧
      (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s8.mem aid idx = s.mem aid idx) ∧
      (∀ v : Fin n_F, s8.mem (s8.arrEnv 8) v.1 = (orig_F v).1) ∧
      MISPhaseInv H orig_F s8.mem solArr ∧
      (H.comap orig_F).edgeFinset.card = 0 ∧
      W8 ≤ 1950000000 * ((n' + m') * L ^ 5 + 1) + 10 ∧
      D8 ≤ 150000000 * L ^ 6 + 1010 := by
    have hFit1 : (WExpr.reg 1).Fits w s7.mem s7.arrEnv s7.env :=
      WExpr.fits_reg (by rw [hs7E1]; omega)
    by_cases hm0 : m' = 0
    · have hIf := Eval.ifNz_false (mode := .crew) (pThen := lubyMISSubLoopBlock) hFit1
        (by rw [WExpr.eval_reg, hs7E1, hm0]) (Eval.skip (mode := .crew) (w := w) s7)
      exact ⟨s7, _, _, _, _, n', id, hIf, hs7Sc', le_refl _, hs7E6, le_refl _, hs7A4,
        hs7Disj 8 (by decide), hs7Pres0, hs7Orig, hs7Inv, hm0,
        by simp, by simp⟩
    · rcases eval_lubyMISSubLoopBlock (H := H) (s := s) (s7 := s7) (solArr := solArr) hw hn'n
          (Nat.pos_of_ne_zero hm0) hWord hSolAl hs7Sc' (by omega) hs7E0 hs7E6 hs7E7 hs7A4 hs7NA
          hs7Disj hs7Pres0 hs7CSR hs7Orig hs7Inv with
        ⟨s8, W8, D8, _, _, n_F, orig_F, hE8, hs8Sc, hs8Nx, hs8E6, hnFLe, hs8A4, hs8Disj8,
          hs8Pres0, hs8Orig, hs8Inv, hMFZero, hW8, hD8⟩
      have hIf := Eval.ifNz_true (mode := .crew) (pElse := .skip) hFit1
        (by rw [WExpr.eval_reg, hs7E1]; exact hm0) hE8
      change W8 ≤ 1950000000 * ((n' + m') * L ^ 5 + 1) at hW8
      change D8 ≤ 150000000 * L ^ 6 + 1000 at hD8
      exact ⟨s8, _, _, _, _, n_F, orig_F, hIf, hs8Sc, hs8Nx, hs8E6, hnFLe, hs8A4, hs8Disj8,
        hs8Pres0, hs8Orig, hs8Inv, hMFZero,
        by simp; omega, by simp; omega⟩
  rcases hStep8 with ⟨s8, W8, D8, _, _, n_F, orig_F, hE8, hs8Sc, hs8Nx, hs8E6, hnFLe, hs8A4,
    hs8Disj8, hs8Pres0, hs8Orig, hs8Inv, hMFZero, hW8, hD8⟩
  -- Step 9: `parWrite` committing all remaining active vertices `orig_F(v)` to `1`
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (arrReg := 4)
      (countExpr := .reg 6) (condExpr := .const 1)
      (idxExpr := .load 8 (.reg 15)) (valExpr := .const 1) (s := s8)
      (WExpr.fits_reg (by rw [hs8E6]; omega))
      (fun v hv ↦ by
        have hvn : v < n_F := by simpa [hs8E6] using hv
        refine ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
          ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]
                change s8.mem (s8.arrEnv 8) (⟨v, hvn⟩ : Fin n_F).1 < 2 ^ w
                rw [hs8Orig]; have := (orig_F ⟨v, hvn⟩).isLt; omega),
           WExpr.fits_const (c := 1) (by omega)⟩⟩)
      (fun t₁ h1 t₂ h2 _ _ hEq ↦ by
        have ht1 : t₁ < n_F := by simpa [hs8E6] using h1
        have ht2 : t₂ < n_F := by simpa [hs8E6] using h2
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self] at hEq
        have hO1 := hs8Orig ⟨t₁, ht1⟩; have hO2 := hs8Orig ⟨t₂, ht2⟩
        have hFin : orig_F ⟨t₁, ht1⟩ = orig_F ⟨t₂, ht2⟩ :=
          Fin.ext (hO1.symm.trans (hEq.trans hO2))
        exact congrArg Fin.val (hs8Inv.1 hFin)) with
    ⟨mem9, hE9, hs9W, hs9O⟩
  set s9 : PRAMState := { s8 with mem := mem9 }
  have hs9SolUpd : ∀ v : Fin n_F, s9.mem solArr (orig_F v).1 = 1 := fun v ↦ by
    change mem9 solArr (orig_F v).1 = 1
    rw [← hs8A4]
    have hWr := hs9W v.1 (by rw [WExpr.eval_reg, hs8E6]; exact v.isLt) (by simp)
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, Function.update_self] at hWr
    simpa only [hs8Orig v] using hWr
  have hs9SolPres : ∀ u : Fin n', (∀ v : Fin n_F, orig_F v ≠ u) →
      s9.mem solArr u.1 = s8.mem solArr u.1 := fun u hu ↦ by
    change mem9 solArr u.1 = s8.mem solArr u.1
    refine hs9O solArr u.1 (Or.inr fun t ht _ hIdx ↦ ?_)
    have htn : t < n_F := by simpa [hs8E6] using ht
    simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self] at hIdx
    have hO := hs8Orig ⟨t, htn⟩
    exact hu ⟨t, htn⟩ (Fin.ext (hO.symm.trans hIdx))
  have hSolValid : MISSolValid H Finset.univ s9.mem solArr :=
    misPhaseInv_finish hs8Inv hMFZero hs9SolUpd hs9SolPres
  -- Step 10: `copyArrReg 0 4`
  rcases hCopyArr 0 4 s9 with ⟨s10, hE10, hs10M, _, hs10Sc, hs10Nx, hs10A0, _⟩
  have hs10A0' : s10.arrEnv 0 = solArr := by rw [hs10A0]; exact hs8A4
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISSubProg s s10 _ _ R T :=
    ⟨_, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5
      (Eval.seq hE6 (Eval.seq hE7 (Eval.seq hE8 (Eval.seq hE9 hE10))))))))⟩
  refine ⟨s10, _, _, Rall, Tall, hAll,
    by rw [hs10Sc]; exact hs8Sc,
    by rw [hs10Nx]; change s.nextArr ≤ s8.nextArr; omega,
    by rw [hs10A0']; exact hSolAl,
    fun aid j hNA ↦ by
      rw [hs10M]
      have hNe : aid ≠ solArr := fun hEq ↦ hNA (hEq ▸ hSolAl)
      have h9 : s9.mem aid j = s8.mem aid j := hs9O aid j (Or.inl (by rw [hs8A4]; exact hNe))
      exact h9.trans (hs8Pres0 aid j hNA),
    by change MISSolValid H Finset.univ s10.mem (s10.arrEnv 0)
       rw [hs10M, hs10A0']; exact hSolValid,
    fun i hi ↦ by
      rw [hs10M, hs10A0']
      have h01 := hSolValid.1 ⟨i, hi⟩
      dsimp only at h01; omega,
    ?_, ?_⟩
  · have hL0 : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = n' := he0
    have hL1 : (WExpr.reg 0).eval w s1.mem s1.arrEnv s1.env = n' := by
      rw [WExpr.eval_reg, hs1E, he0]
    have hL8 : (WExpr.reg 6).eval w s8.mem s8.arrEnv s8.env = n_F := hs8E6
    rw [hL0, hL1, hL8]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load]
    have hMn' : max 1 n' ≤ n' + 1 := max_le (by omega) (by omega)
    have hMnF : max 1 n_F ≤ n' + 1 := max_le (by omega) (by omega)
    have hN'Le : n' ≤ (n' + m') * L ^ 5 :=
      le_trans (by omega : n' ≤ n' + m') (Nat.le_mul_of_pos_right _ (Nat.pow_pos hLPos))
    change _ ≤ 2000000000 * ((n' + m') * L ^ 5 + 1)
    omega
  · simp
    omega

end

end Papers.arxiv_2608_08296
