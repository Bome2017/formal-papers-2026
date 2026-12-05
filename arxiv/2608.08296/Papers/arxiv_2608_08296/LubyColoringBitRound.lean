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


public import Papers.arxiv_2608_08296.LubyColoringBitSetup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single Color-Bit Bisection Round for Luby Coloring

This module completes `lubyColorBitRoundProg` (loop halving phase + slice update phase) and proves
`eval_lubyColorBitRoundProg` on a CREW PRAM.
-/

public section

namespace Papers.arxiv_2608_08296

private def lubyBitRoundLoopProg : PRAMProg :=
  .forLoop 10 (.reg 2)
    (.seq (.setReg 9 (.div (.reg 9) (.const 2))) <|
     .call [.reg 0, .reg 1, .reg 9, .reg 8] [0, 1, 10, 11, 9] [] [9] lubyBitSplitStepProg)

private def lubyBitRoundFinishProg : PRAMProg :=
  .seq (.allocFill 12 15 (.reg 0)
    (.ite (.load 9 (.reg 15)) (.load 3 (.reg 15)) (.load 6 (.reg 15)))) <|
  .seq (.allocFill 13 15 (.reg 0)
    (.ite (.load 9 (.reg 15)) (.load 6 (.reg 15)) (.load 4 (.reg 15)))) <|
  .seq (.allocFill 14 15 (.reg 0)
    (.ite (.load 9 (.reg 15))
      (.mul (.const 2) (.load 5 (.reg 15)))
      (.add (.mul (.const 2) (.load 5 (.reg 15))) (.const 1)))) <|
  .seq (.copyArrReg 0 12) <|
  .seq (.copyArrReg 1 13) <|
  .copyArrReg 2 14

/-- Full single color-bit bisection step (`b`) of Luby's (1993) §4 coloring algorithm.
Inputs: `env 0 = n_r`, `env 1 = m_r`, `env 2 = t` (`1 ≤ t`), `env 3 = 2 ^ t`, `env 4 = S` (`1 ≤ S`),
`env 5 = 2 ^ b`, `env 6 = bsSteps`,
`arr 0 = edgeU`, `arr 1 = edgeV`, `arr 2 = palData`, `arr 3 = lo`, `arr 4 = hi`, `arr 5 = pref`.
Outputs: fresh `arr 0 = loNew`, `arr 1 = hiNew`, `arr 2 = prefNew`. -/
def lubyColorBitRoundProg : PRAMProg :=
  .seq lubyBitRoundSetupProg (.seq lubyBitRoundLoopProg lubyBitRoundFinishProg)


private theorem eval_lubyBitRoundLoopProg {w n_r m_r t S : ℕ}
    {s s8 : PRAMState} {midF a0F a1F W0F W1F : ℕ → ℕ}
    (hw : 4 ≤ w) (hS : 1 ≤ S)
    (hBndBP : 16 * (n_r + m_r + 2) < 2 ^ w)
    (hBndW : 4 * (m_r + 1) * (2 * S + 1) < 2 ^ w)
    (hBndH : 4 * 2 ^ t * 2 ^ t * (S + 1) < 2 ^ w)
    (hBndC : 4 * (S + t + 2) < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hEdge : ∀ e < m_r,
      s.mem (s.arrEnv 0) e < n_r ∧ s.mem (s.arrEnv 1) e < n_r ∧
      s.mem (s.arrEnv 0) e ≠ s.mem (s.arrEnv 1) e)
    (hs8Sc : s8.scope = s.scope) (hs8Nx : s8.nextArr = s.nextArr + 6)
    (hs8E0 : s8.env 0 = n_r) (hs8E1 : s8.env 1 = m_r) (hs8E2 : s8.env 2 = t)
    (hs8E8 : s8.env 8 = 2 * S + 1) (hs8E9 : s8.env 9 = 2 ^ t)
    (hs8A0 : s8.arrEnv 0 = s.arrEnv 0) (hs8A1 : s8.arrEnv 1 = s.arrEnv 1)
    (hs8A3 : s8.arrEnv 3 = s.arrEnv 3) (hs8A4 : s8.arrEnv 4 = s.arrEnv 4)
    (hs8A5 : s8.arrEnv 5 = s.arrEnv 5)
    (hs8A6_child : AllocUnder (s.nextArr :: s.scope) 0 (s8.arrEnv 6))
    (hs8A9 : s8.arrEnv 9 = (s.nextArr + 3) :: s.scope)
    (hs8A10 : s8.arrEnv 10 = (s.nextArr + 4) :: s.scope)
    (hs8A11 : s8.arrEnv 11 = (s.nextArr + 5) :: s.scope)
    (hs8Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s8.mem aid j = s.mem aid j)
    (hs8Mid : ∀ v < n_r, s8.mem (s8.arrEnv 6) v = midF v)
    (hs8W01 : ∀ e < m_r, s8.mem (s8.arrEnv 10) e = W0F e ∧ s8.mem (s8.arrEnv 11) e = W1F e)
    (hW01Bnd : ∀ e < m_r, W0F e ≤ S ∧ W1F e ≤ S)
    (hs8Alpha : ∀ v < n_r, s8.mem (s8.arrEnv 9) v ≤ 2 ^ t ∧
      (a0F v = 0 → s8.mem (s8.arrEnv 9) v = 0) ∧
      (a1F v = 0 → s8.mem (s8.arrEnv 9) v = 2 ^ t))
    (hInitPot :
      (∑ e : Fin m_r,
        edgeBiPot (2 ^ t) (s8.mem (s8.arrEnv 9) (s.mem (s.arrEnv 0) e.1))
          (s8.mem (s8.arrEnv 9) (s.mem (s.arrEnv 1) e.1)) (W0F e.1 : ℝ) (W1F e.1 : ℝ)) ≤
        (S : ℝ) * (∑ e : Fin m_r,
          sliceEdgePot (s.mem (s.arrEnv 3)) (s.mem (s.arrEnv 4)) (s.mem (s.arrEnv 5))
            (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) +
          (S : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ)) + (m_r : ℝ)) :
    ∃ s9 W9 D9 R9 T9,
      Eval .crew w lubyBitRoundLoopProg s8 s9 W9 D9 R9 T9 ∧
      s9.scope = s.scope ∧ s.nextArr + 6 ≤ s9.nextArr ∧ s9.env 0 = n_r ∧
      s9.arrEnv 3 = s.arrEnv 3 ∧ s9.arrEnv 4 = s.arrEnv 4 ∧
      s9.arrEnv 5 = s.arrEnv 5 ∧ s9.arrEnv 6 = s8.arrEnv 6 ∧
      ¬ AllocUnder s9.scope s9.nextArr (s9.arrEnv 9) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s9.mem aid j = s.mem aid j) ∧
      (∀ v < n_r, s9.mem (s9.arrEnv 6) v = midF v) ∧
      (∀ v < n_r, s9.mem (s9.arrEnv 9) v ≤ 1 ∧
        (a0F v = 0 → s9.mem (s9.arrEnv 9) v = 0) ∧
        (a1F v = 0 → s9.mem (s9.arrEnv 9) v = 1)) ∧
      (∑ e : Fin m_r,
        edgeBiPot 1 (s9.mem (s9.arrEnv 9) (s.mem (s.arrEnv 0) e.1))
          (s9.mem (s9.arrEnv 9) (s.mem (s.arrEnv 1) e.1)) (W0F e.1 : ℝ) (W1F e.1 : ℝ)) ≤
        (S : ℝ) * (∑ e : Fin m_r,
          sliceEdgePot (s.mem (s.arrEnv 3)) (s.mem (s.arrEnv 4)) (s.mem (s.arrEnv 5))
            (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) +
          (S : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ)) + ((t + 1 : ℕ) : ℝ) * (m_r : ℝ) ∧
      W9 ≤ t * (3220 * (n_r + m_r + 2)) + 2 ∧
      D9 ≤ t * (2300 * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) + 220) + 2 := by
  have h2tLt : 2 ^ t < 2 ^ w := by
    have h1 : 1 ≤ 2 ^ t * (S + 1) := Nat.mul_pos (Nat.two_pow_pos t) (Nat.succ_pos S)
    have h2 : 2 ^ t ≤ 2 ^ t * (2 ^ t * (S + 1)) := Nat.le_mul_of_pos_right _ h1
    have h3 : 4 * 2 ^ t * 2 ^ t * (S + 1) = 4 * (2 ^ t * (2 ^ t * (S + 1))) := by ring
    omega
  let Inv : ℕ → PRAMState → Prop := fun j st ↦
    j ≤ t ∧ st.scope = s.scope ∧ s.nextArr + 6 ≤ st.nextArr ∧
    st.env 0 = n_r ∧ st.env 1 = m_r ∧ st.env 2 = t ∧ st.env 8 = 2 * S + 1 ∧
    st.env 9 = 2 ^ (t - j) ∧
    st.arrEnv 0 = s.arrEnv 0 ∧ st.arrEnv 1 = s.arrEnv 1 ∧
    st.arrEnv 3 = s.arrEnv 3 ∧ st.arrEnv 4 = s.arrEnv 4 ∧ st.arrEnv 5 = s.arrEnv 5 ∧
    st.arrEnv 6 = s8.arrEnv 6 ∧
    st.arrEnv 10 = (s.nextArr + 4) :: s.scope ∧ st.arrEnv 11 = (s.nextArr + 5) :: s.scope ∧
    ¬ AllocUnder st.scope st.nextArr (st.arrEnv 9) ∧
    (∀ aid j', ¬ AllocUnder s.scope s.nextArr aid → st.mem aid j' = s.mem aid j') ∧
    (∀ v < n_r, st.mem (st.arrEnv 6) v = midF v) ∧
    (∀ e < m_r, st.mem (st.arrEnv 10) e = W0F e ∧ st.mem (st.arrEnv 11) e = W1F e) ∧
    (∀ v < n_r, st.mem (st.arrEnv 9) v ≤ 2 ^ (t - j) ∧
      (a0F v = 0 → st.mem (st.arrEnv 9) v = 0) ∧
      (a1F v = 0 → st.mem (st.arrEnv 9) v = 2 ^ (t - j))) ∧
    (∑ e : Fin m_r,
      edgeBiPot (2 ^ (t - j)) (st.mem (st.arrEnv 9) (s.mem (s.arrEnv 0) e.1))
        (st.mem (st.arrEnv 9) (s.mem (s.arrEnv 1) e.1)) (W0F e.1 : ℝ) (W1F e.1 : ℝ)) ≤
      (S : ℝ) * (∑ e : Fin m_r,
        sliceEdgePot (s.mem (s.arrEnv 3)) (s.mem (s.arrEnv 4)) (s.mem (s.arrEnv 5))
          (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) +
        (S : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ)) + ((j + 1 : ℕ) : ℝ) * (m_r : ℝ)
  have hInv0 : Inv 0 s8 := by
    refine ⟨Nat.zero_le t, hs8Sc, by omega, hs8E0, hs8E1, hs8E2, hs8E8,
      by rw [Nat.sub_zero]; exact hs8E9,
      hs8A0, hs8A1, hs8A3, hs8A4, hs8A5, rfl, hs8A10, hs8A11,
      by rw [hs8A9, hs8Sc, hs8Nx]; exact not_allocUnder_cons_of_lt (by omega),
      hs8Pres0, hs8Mid, hs8W01,
      by simpa only [Nat.sub_zero] using hs8Alpha,
      by simpa only [Nat.sub_zero, Nat.zero_add, Nat.cast_one, one_mul] using hInitPot⟩
  let DbitStep : ℕ := 2300 * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) + 220
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 10) (countExpr := .reg 2)
      (body := .seq (.setReg 9 (.div (.reg 9) (.const 2))) <|
        .call [.reg 0, .reg 1, .reg 9, .reg 8] [0, 1, 10, 11, 9] [] [9] lubyBitSplitStepProg)
      (s := s8) (WExpr.fits_reg (by rw [hs8E2]; omega))
      Inv (fun _ ↦ 3220 * (n_r + m_r + 2)) (fun _ ↦ DbitStep)
      (fun _ _ ↦ True) (fun _ _ ↦ True) hInv0
      (fun j hj st hI ↦ by
        have hjt : j < t := by simpa [hs8E2] using hj
        rcases hI with ⟨_, hSc, hNx, hE0, hE1, hE2, hE8, hE9, hA0, hA1, hA3, hA4, hA5, hA6,
          hA10, hA11, hNA9, hPres0, hMidSt, hWSt, hAlphaSt, hPotSt⟩
        let H := 2 ^ (t - (j + 1))
        have hHPos : 0 < H := Nat.two_pow_pos _
        have h2HEq : 2 ^ (t - j) = 2 * H := by
          have hSub : t - j = (t - (j + 1)) + 1 := by omega
          rw [hSub, pow_succ, mul_comm]
        have hHLe2t : H ≤ 2 ^ t := two_pow_le_of_le (by omega)
        let st0 := st.setReg 10 j
        have hst0E : st0.env 0 = n_r ∧ st0.env 1 = m_r ∧ st0.env 2 = t ∧
            st0.env 8 = 2 * S + 1 ∧ st0.env 9 = 2 * H :=
          ⟨by simp [st0, hE0], by simp [st0, hE1],
           by simp [st0, hE2], by simp [st0, hE8],
           by simp [st0, hE9, h2HEq]⟩
        let st1 := st0.setReg 9 H
        have hEd1 : Eval .crew w (.setReg 9 (.div (.reg 9) (.const 2))) st0 st1 3 3 _ _ :=
          Eval.setReg_eq
            (WExpr.fits_div
              (WExpr.fits_reg (by
                rw [hst0E.2.2.2.2, ← h2HEq]
                have := two_pow_le_of_le (show t - j ≤ t by omega); omega))
              (WExpr.fits_const (c := 2) (by omega)) (by simp))
            (by simp [hst0E.2.2.2.2]) (by funext q; rfl)
        let scS : PRAMState :=
          { mem := st1.mem
            env := fun i ↦ ([WExpr.reg 0, .reg 1, .reg 9, .reg 8].map
              (WExpr.eval w st1.mem st1.arrEnv st1.env)).getD i 0
            arrEnv := fun i ↦ st1.arrEnv ([0, 1, 10, 11, 9].getD i 0)
            scope := st1.nextArr :: st1.scope
            nextArr := 0 }
        have hscS_e : scS.env 0 = n_r ∧ scS.env 1 = m_r ∧ scS.env 2 = H ∧
            scS.env 3 = 2 * S + 1 :=
          ⟨by simp [scS, st1, hst0E.1],
           by simp [scS, st1, hst0E.2.1],
           by simp [scS, st1],
           by simp [scS, st1, hst0E.2.2.2.1]⟩
        have hscS_a : scS.arrEnv 0 = s.arrEnv 0 ∧ scS.arrEnv 1 = s.arrEnv 1 ∧
            scS.arrEnv 2 = st.arrEnv 10 ∧ scS.arrEnv 3 = st.arrEnv 11 ∧
            scS.arrEnv 4 = st.arrEnv 9 :=
          ⟨by simp [scS, st1, st0, hA0],
           by simp [scS, st1, st0, hA1],
           rfl, rfl, rfl⟩
        rcases eval_lubyBitSplitStepProg (w := w) (n_r := n_r) (m_r := m_r) (H := H) (S := S)
            (s := scS) hw hHPos hBndBP hBndW
            (by
              have h1 : H * H ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul hHLe2t hHLe2t
              have h2 : 4 * H * H * (S + 1) ≤ 4 * 2 ^ t * 2 ^ t * (S + 1) := by
                calc 4 * H * H * (S + 1) = 4 * (H * H) * (S + 1) := by ring
                  _ ≤ 4 * (2 ^ t * 2 ^ t) * (S + 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h1)
                  _ = 4 * 2 ^ t * 2 ^ t * (S + 1) := by ring
              omega)
            hscS_e.1 hscS_e.2.1 hscS_e.2.2.1 hscS_e.2.2.2
            (fun r hr hA ↦ by
              have hL : AllocUnder st.scope st.nextArr (scS.arrEnv r) := AllocUnder.of_child hA
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl
              · rw [hscS_a.1] at hL
                exact hFresh 0 (by decide) (AllocUnder.mono (by omega) (hSc ▸ hL))
              · rw [hscS_a.2.1] at hL
                exact hFresh 1 (by decide) (AllocUnder.mono (by omega) (hSc ▸ hL))
              · rw [hscS_a.2.2.1, hA10] at hL
                exact not_allocUnder_cons_of_lt (by omega) (hSc ▸ hL)
              · rw [hscS_a.2.2.2.1, hA11] at hL
                exact not_allocUnder_cons_of_lt (by omega) (hSc ▸ hL)
              · rw [hscS_a.2.2.2.2] at hL; exact hNA9 hL)
            (fun e he ↦ by
              rw [hscS_a.1, hscS_a.2.1]
              change st.mem (s.arrEnv 0) e < n_r ∧ st.mem (s.arrEnv 1) e < n_r ∧
                st.mem (s.arrEnv 0) e ≠ st.mem (s.arrEnv 1) e
              rw [hPres0 _ e (hFresh 0 (by decide)), hPres0 _ e (hFresh 1 (by decide))]
              exact hEdge e he)
            (fun e he ↦ by
              rw [hscS_a.2.2.1, hscS_a.2.2.2.1]
              change st.mem (st.arrEnv 10) e ≤ S ∧ st.mem (st.arrEnv 11) e ≤ S
              rw [(hWSt e he).1, (hWSt e he).2]; exact hW01Bnd e he)
            (fun v hv ↦ by
              rw [hscS_a.2.2.2.2]
              change st.mem (st.arrEnv 9) v ≤ 2 * H
              rw [← h2HEq]; exact (hAlphaSt v hv).1) with
          ⟨sbS, WS, DS, RS, TS, hEbS, _, _, hsbSA0, hsbSPres, hAlphaNew, hPotNew, hWS, hDS⟩
        have hCallS := Eval.call (mode := .crew) (w := w)
          (argExprs := [.reg 0, .reg 1, .reg 9, .reg 8]) (arrArgs := [0, 1, 10, 11, 9])
          (retRegs := []) (retArrs := [9]) (body := lubyBitSplitStepProg) (s := st1)
          (fun e he ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl
            · exact WExpr.fits_reg (by simp [st1, hst0E.1]; omega)
            · exact WExpr.fits_reg (by simp [st1, hst0E.2.1]; omega)
            · exact WExpr.fits_reg (by
                simp only [st1, PRAMState.setReg_env, Function.update_self]
                have : H ≤ 2 ^ t := two_pow_le_of_le (by omega)
                omega)
            · exact WExpr.fits_reg (by simp [st1, hst0E.2.2.2.1]; omega)) hEbS
        set st2 : PRAMState :=
          { st1 with
            mem := sbS.mem
            env := writeRegs st1.env [] ((List.range 0).map sbS.env)
            arrEnv := writeRegs st1.arrEnv [9] ((List.range 1).map sbS.arrEnv)
            nextArr := st1.nextArr + 1 }
        have hst2Pres : ∀ aid j', ¬ AllocUnder st.scope st.nextArr aid →
            st2.mem aid j' = st.mem aid j' := fun aid j' hNA ↦
          hsbSPres aid j' fun hA ↦ hNA (AllocUnder.of_child hA)
        have hst2A9 : st2.arrEnv 9 = sbS.arrEnv 0 := by simp [st2, List.range_one]
        have hst2NA9 : ¬ AllocUnder st2.scope st2.nextArr (st2.arrEnv 9) := by
          rw [hst2A9]; exact not_allocUnder_succ_of_child hsbSA0
        have hPotStep :
            (∑ e : Fin m_r,
              edgeBiPot H (st2.mem (st2.arrEnv 9) (s.mem (s.arrEnv 0) e.1))
                (st2.mem (st2.arrEnv 9) (s.mem (s.arrEnv 1) e.1))
                (W0F e.1 : ℝ) (W1F e.1 : ℝ)) ≤
            (S : ℝ) * (∑ e : Fin m_r,
              sliceEdgePot (s.mem (s.arrEnv 3)) (s.mem (s.arrEnv 4)) (s.mem (s.arrEnv 5))
                (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) +
              (S : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ)) + ((j + 1 + 1 : ℕ) : ℝ) * (m_r : ℝ) := by
          have hL : ∀ e : Fin m_r,
              edgeBiPot H (sbS.mem (sbS.arrEnv 0) (scS.mem (scS.arrEnv 0) e.1))
                (sbS.mem (sbS.arrEnv 0) (scS.mem (scS.arrEnv 1) e.1))
                (scS.mem (scS.arrEnv 2) e.1 : ℝ) (scS.mem (scS.arrEnv 3) e.1 : ℝ) =
              edgeBiPot H (st2.mem (st2.arrEnv 9) (s.mem (s.arrEnv 0) e.1))
                (st2.mem (st2.arrEnv 9) (s.mem (s.arrEnv 1) e.1))
                (W0F e.1 : ℝ) (W1F e.1 : ℝ) := fun e ↦ by
            rw [hst2A9, hscS_a.1, hscS_a.2.1, hscS_a.2.2.1, hscS_a.2.2.2.1]
            change edgeBiPot H (sbS.mem _ (st.mem (s.arrEnv 0) e.1))
              (sbS.mem _ (st.mem (s.arrEnv 1) e.1))
              (st.mem (st.arrEnv 10) e.1 : ℝ) (st.mem (st.arrEnv 11) e.1 : ℝ) = _
            rw [hPres0 _ e.1 (hFresh 0 (by decide)), hPres0 _ e.1 (hFresh 1 (by decide)),
              (hWSt e.1 e.2).1, (hWSt e.1 e.2).2]
          have hR : ∀ e : Fin m_r,
              edgeBiPot (2 * H) (scS.mem (scS.arrEnv 4) (scS.mem (scS.arrEnv 0) e.1))
                (scS.mem (scS.arrEnv 4) (scS.mem (scS.arrEnv 1) e.1))
                (scS.mem (scS.arrEnv 2) e.1 : ℝ) (scS.mem (scS.arrEnv 3) e.1 : ℝ) =
              edgeBiPot (2 ^ (t - j)) (st.mem (st.arrEnv 9) (s.mem (s.arrEnv 0) e.1))
                (st.mem (st.arrEnv 9) (s.mem (s.arrEnv 1) e.1))
                (W0F e.1 : ℝ) (W1F e.1 : ℝ) := fun e ↦ by
            rw [← h2HEq, hscS_a.1, hscS_a.2.1, hscS_a.2.2.1, hscS_a.2.2.2.1, hscS_a.2.2.2.2]
            change edgeBiPot _ (st.mem (st.arrEnv 9) (st.mem (s.arrEnv 0) e.1))
              (st.mem (st.arrEnv 9) (st.mem (s.arrEnv 1) e.1))
              (st.mem (st.arrEnv 10) e.1 : ℝ) (st.mem (st.arrEnv 11) e.1 : ℝ) = _
            rw [hPres0 _ e.1 (hFresh 0 (by decide)), hPres0 _ e.1 (hFresh 1 (by decide)),
              (hWSt e.1 e.2).1, (hWSt e.1 e.2).2]
          simp only [hL, hR] at hPotNew
          push_cast at hPotSt ⊢
          linarith
        refine ⟨by omega, st2, _, _, _, _, Eval.seq hEd1 hCallS,
          ⟨hjt, hSc, by change s.nextArr + 6 ≤ st.nextArr + 1; omega,
            by simp [st2, st1, hst0E.1],
            by simp [st2, st1, hst0E.2.1],
            by simp [st2, st1, hst0E.2.2.1],
            by simp [st2, st1, hst0E.2.2.2.1],
            by simp [st2, st1, H],
            by simp [st2, List.range_one, st1, st0, hA0],
            by simp [st2, List.range_one, st1, st0, hA1],
            by simp [st2, List.range_one, st1, st0, hA3],
            by simp [st2, List.range_one, st1, st0, hA4],
            by simp [st2, List.range_one, st1, st0, hA5],
            by simp [st2, List.range_one, st1, st0, hA6],
            by simp [st2, List.range_one, st1, st0, hA10],
            by simp [st2, List.range_one, st1, st0, hA11],
            hst2NA9,
            fun aid j' hNA ↦
              (hst2Pres aid j' fun hA ↦ hNA (AllocUnder.mono (by omega) (hSc ▸ hA))).trans
              (hPres0 aid j' hNA),
            fun v hv ↦ by
              have ha6 : st2.arrEnv 6 = s8.arrEnv 6 := by
                simp [st2, List.range_one, st1, st0, hA6]
              rw [ha6, hst2Pres _ v (fun hA ↦ not_allocUnder_succ_of_child hs8A6_child
                (AllocUnder.mono (by omega) (hSc ▸ hA))), ← hA6]
              exact hMidSt v hv,
            fun e he ↦ by
              have ha10 : st2.arrEnv 10 = (s.nextArr + 4) :: s.scope := by
                simp [st2, List.range_one, st1, st0, hA10]
              have ha11 : st2.arrEnv 11 = (s.nextArr + 5) :: s.scope := by
                simp [st2, List.range_one, st1, st0, hA11]
              refine ⟨?_, ?_⟩
              · rw [ha10, hst2Pres _ e (by
                    rw [hSc]; exact not_allocUnder_cons_of_lt (by omega)), ← hA10]
                exact (hWSt e he).1
              · rw [ha11, hst2Pres _ e (by
                    rw [hSc]; exact not_allocUnder_cons_of_lt (by omega)), ← hA11]
                exact (hWSt e he).2,
            fun v hv ↦ by
              have ha := hAlphaNew v hv; have hp := hAlphaSt v hv
              rw [hst2A9]
              change sbS.mem (sbS.arrEnv 0) v ≤ H ∧ _
              rw [hscS_a.2.2.2.2] at ha
              exact ⟨ha.1, fun h0 ↦ ha.2.1 (hp.2.1 h0),
                fun h1 ↦ ha.2.2 (by rw [← h2HEq]; exact hp.2.2 h1)⟩,
            hPotStep⟩,
          by simp
             omega,
          by simp only [DbitStep, WExpr.cost_reg, List.map_cons, List.map_nil, List.foldr_cons,
              List.foldr_nil]; omega,
          fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩) with
    ⟨s9, W9, D9, R9, T9, hE9, hInv9, hW9, hD9, _, _⟩
  have hCnt9 : (WExpr.reg 2).eval w s8.mem s8.arrEnv s8.env = t := hs8E2
  rw [hCnt9] at hInv9 hW9 hD9
  rcases hInv9 with ⟨_, hs9Sc, hs9Nx, hs9E0, _, _, _, _, _, _, hs9A3, hs9A4, hs9A5, hs9A6,
    _, _, hs9NA9, hs9Pres0, hs9Mid, _, hs9Alpha, hs9Pot⟩
  simp only [Nat.sub_self, pow_zero] at hs9Alpha hs9Pot
  refine ⟨s9, W9, D9, R9, T9, hE9, hs9Sc, hs9Nx, hs9E0, hs9A3, hs9A4, hs9A5, hs9A6, hs9NA9,
    hs9Pres0, hs9Mid, hs9Alpha, hs9Pot, ?_, ?_⟩
  · have hSum : ∑ _i ∈ Finset.range t, (3220 * (n_r + m_r + 2)) =
        t * (3220 * (n_r + m_r + 2)) := by simp
    rw [hSum] at hW9; simp at hW9; omega
  · have hSum : ∑ _i ∈ Finset.range t, DbitStep = t * DbitStep := by simp
    rw [hSum] at hD9; simp only [DbitStep, WExpr.cost_reg] at hD9; omega

private theorem eval_lubyBitRoundFinishProg {w n_r m_r t S b totalPal colorBound : ℕ}
    {s s9 : PRAMState} {midF a0F a1F W0F W1F : ℕ → ℕ}
    (hS : 1 ≤ S)
    (hBndBP : 16 * (n_r + m_r + 2) < 2 ^ w)
    (hBndC : 4 * (colorBound + totalPal + S + t + 2) < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hEdge : ∀ e < m_r,
      s.mem (s.arrEnv 0) e < n_r ∧ s.mem (s.arrEnv 1) e < n_r ∧
      s.mem (s.arrEnv 0) e ≠ s.mem (s.arrEnv 1) e)
    (hSlice : ∀ v < n_r,
      s.mem (s.arrEnv 3) v < s.mem (s.arrEnv 4) v ∧ s.mem (s.arrEnv 4) v ≤ totalPal)
    (hPref : ∀ v < n_r, s.mem (s.arrEnv 5) v < colorBound)
    (hMidS : ∀ v < n_r,
      s.mem (s.arrEnv 3) v ≤ midF v ∧ midF v ≤ s.mem (s.arrEnv 4) v ∧
      (∀ i, s.mem (s.arrEnv 3) v ≤ i → i < midF v →
        s.mem (s.arrEnv 2) i / 2 ^ b = 2 * s.mem (s.arrEnv 5) v) ∧
      (∀ i, midF v ≤ i → i < s.mem (s.arrEnv 4) v →
        s.mem (s.arrEnv 2) i / 2 ^ b = 2 * s.mem (s.arrEnv 5) v + 1))
    (ha0Eq : ∀ v, a0F v = midF v - s.mem (s.arrEnv 3) v)
    (ha1Eq : ∀ v, a1F v = s.mem (s.arrEnv 4) v - midF v)
    (hW0Def : ∀ e < m_r,
      let u := s.mem (s.arrEnv 0) e; let v := s.mem (s.arrEnv 1) e
      s.mem (s.arrEnv 5) u = s.mem (s.arrEnv 5) v → a0F u ≠ 0 → a0F v ≠ 0 →
      W0F e = (S + max (a0F u) (a0F v) - 1) / max (a0F u) (a0F v))
    (hW1Def : ∀ e < m_r,
      let u := s.mem (s.arrEnv 0) e; let v := s.mem (s.arrEnv 1) e
      s.mem (s.arrEnv 5) u = s.mem (s.arrEnv 5) v → a1F u ≠ 0 → a1F v ≠ 0 →
      W1F e = (S + max (a1F u) (a1F v) - 1) / max (a1F u) (a1F v))
    (hs9Sc : s9.scope = s.scope) (hs9Nx : s.nextArr + 6 ≤ s9.nextArr) (hs9E0 : s9.env 0 = n_r)
    (hs9A3 : s9.arrEnv 3 = s.arrEnv 3) (hs9A4 : s9.arrEnv 4 = s.arrEnv 4)
    (hs9A5 : s9.arrEnv 5 = s.arrEnv 5)
    (hs9A6_child : AllocUnder (s.nextArr :: s.scope) 0 (s9.arrEnv 6))
    (hs9NA9 : ¬ AllocUnder s9.scope s9.nextArr (s9.arrEnv 9))
    (hs9Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s9.mem aid j = s.mem aid j)
    (hs9Mid : ∀ v < n_r, s9.mem (s9.arrEnv 6) v = midF v)
    (hs9Alpha : ∀ v < n_r, s9.mem (s9.arrEnv 9) v ≤ 1 ∧
      (a0F v = 0 → s9.mem (s9.arrEnv 9) v = 0) ∧
      (a1F v = 0 → s9.mem (s9.arrEnv 9) v = 1))
    (hs9Pot :
      (∑ e : Fin m_r,
        edgeBiPot 1 (s9.mem (s9.arrEnv 9) (s.mem (s.arrEnv 0) e.1))
          (s9.mem (s9.arrEnv 9) (s.mem (s.arrEnv 1) e.1)) (W0F e.1 : ℝ) (W1F e.1 : ℝ)) ≤
        (S : ℝ) * (∑ e : Fin m_r,
          sliceEdgePot (s.mem (s.arrEnv 3)) (s.mem (s.arrEnv 4)) (s.mem (s.arrEnv 5))
            (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) +
          (S : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ)) + ((t + 1 : ℕ) : ℝ) * (m_r : ℝ)) :
    ∃ s' Wf Df Rf Tf,
      Eval .crew w lubyBitRoundFinishProg s9 s' Wf Df Rf Tf ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      (∀ r ∈ [0, 1, 2], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v < n_r,
        s.mem (s.arrEnv 3) v ≤ s'.mem (s'.arrEnv 0) v ∧
        s'.mem (s'.arrEnv 0) v < s'.mem (s'.arrEnv 1) v ∧
        s'.mem (s'.arrEnv 1) v ≤ s.mem (s.arrEnv 4) v ∧
        (∀ i, s'.mem (s'.arrEnv 0) v ≤ i → i < s'.mem (s'.arrEnv 1) v →
          s.mem (s.arrEnv 2) i / 2 ^ b = s'.mem (s'.arrEnv 2) v)) ∧
      (∑ e : Fin m_r,
        sliceEdgePot (s'.mem (s'.arrEnv 0)) (s'.mem (s'.arrEnv 1)) (s'.mem (s'.arrEnv 2))
          (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) ≤
      (∑ e : Fin m_r,
        sliceEdgePot (s.mem (s.arrEnv 3)) (s.mem (s.arrEnv 4)) (s.mem (s.arrEnv 5))
          (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) +
        (3 : ℝ) * m_r / (2 ^ t : ℝ) + ((t + 1 : ℕ) : ℝ) * m_r / (S : ℝ) ∧
      Wf ≤ 35 * (n_r + 2) ∧ Df ≤ 50 := by
  -- Step 10–15: allocate `loNew`, `hiNew`, `prefNew` (`arr 12..14`) and copy to `arr 0..2`
  have hs9M3 : ∀ v, s9.mem (s9.arrEnv 3) v = s.mem (s.arrEnv 3) v := fun v ↦ by
    rw [hs9A3]; exact hs9Pres0 _ v (hFresh 3 (by decide))
  have hs9M4 : ∀ v, s9.mem (s9.arrEnv 4) v = s.mem (s.arrEnv 4) v := fun v ↦ by
    rw [hs9A4]; exact hs9Pres0 _ v (hFresh 4 (by decide))
  have hs9M5 : ∀ v, s9.mem (s9.arrEnv 5) v = s.mem (s.arrEnv 5) v := fun v ↦ by
    rw [hs9A5]; exact hs9Pres0 _ v (hFresh 5 (by decide))
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 12) (var := 15)
      (countExpr := .reg 0)
      (valExpr := .ite (.load 9 (.reg 15)) (.load 3 (.reg 15)) (.load 6 (.reg 15))) (s := s9)
      (WExpr.fits_reg (by rw [hs9E0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs9E0] using hv
        have ha := hs9Alpha v hvn; have hm := hMidS v hvn; have hsl := hSlice v hvn
        exact ⟨by omega, WExpr.fits_ite
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]; omega))
          (fun _ ↦ WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs9M3]; omega))
          (fun _ ↦ WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs9Mid v hvn]; omega))⟩) with
    ⟨s10, hE10, hs10Sc, hs10Nx, hs10A12, hs10AOth, hs10E, hs10W, hs10O, _, _⟩
  have hs10Pres9 : ∀ aid j, ¬ AllocUnder s9.scope s9.nextArr aid → s10.mem aid j = s9.mem aid j :=
    fun aid j hNA ↦ hs10O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs10M9 : ∀ v, s10.mem (s10.arrEnv 9) v = s9.mem (s9.arrEnv 9) v := fun v ↦ by
    rw [hs10AOth 9 (by omega)]; exact hs10Pres9 _ v hs9NA9
  have hs10M4 : ∀ v, s10.mem (s10.arrEnv 4) v = s.mem (s.arrEnv 4) v := fun v ↦ by
    rw [hs10AOth 4 (by omega), hs10Pres9 _ v (by
      rw [hs9A4]; intro hA; rw [hs9Sc] at hA
      exact hFresh 4 (by decide) (AllocUnder.mono (by omega) hA))]
    exact hs9M4 v
  have hs10M6 : ∀ v < n_r, s10.mem (s10.arrEnv 6) v = midF v := fun v hv ↦ by
    rw [hs10AOth 6 (by omega), hs10Pres9 _ v (by
      intro hA
      rw [hs9Sc] at hA
      exact not_allocUnder_succ_of_child hs9A6_child (AllocUnder.mono (by omega) hA))]
    exact hs9Mid v hv
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 13) (var := 15)
      (countExpr := .reg 0)
      (valExpr := .ite (.load 9 (.reg 15)) (.load 6 (.reg 15)) (.load 4 (.reg 15))) (s := s10)
      (WExpr.fits_reg (by rw [hs10E, hs9E0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs10E, hs9E0] using hv
        have ha := hs9Alpha v hvn; have hm := hMidS v hvn; have hsl := hSlice v hvn
        exact ⟨by omega, WExpr.fits_ite
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs10M9]; omega))
          (fun _ ↦ WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs10M6 v hvn]; omega))
          (fun _ ↦ WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs10M4]; omega))⟩) with
    ⟨s11, hE11, hs11Sc, hs11Nx, hs11A13, hs11AOth, hs11E, hs11W, hs11O, _, _⟩
  have hs11Pres10 : ∀ aid j, ¬ AllocUnder s10.scope s10.nextArr aid →
      s11.mem aid j = s10.mem aid j :=
    fun aid j hNA ↦ hs11O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs11M9 : ∀ v, s11.mem (s11.arrEnv 9) v = s9.mem (s9.arrEnv 9) v := fun v ↦ by
    rw [hs11AOth 9 (by omega), hs11Pres10 _ v (by
      rw [hs10AOth 9 (by omega)]
      intro hA
      rw [hs10Sc] at hA
      exact hs9NA9 (AllocUnder.mono (by omega) hA))]
    exact hs10M9 v
  have hs11M5 : ∀ v, s11.mem (s11.arrEnv 5) v = s.mem (s.arrEnv 5) v := fun v ↦ by
    rw [hs11AOth 5 (by omega), hs11Pres10 _ v (by
      rw [hs10AOth 5 (by omega), hs9A5]; exact fun hA ↦ by
        rw [hs10Sc, hs9Sc] at hA; exact hFresh 5 (by decide) (AllocUnder.mono (by omega) hA)),
      hs10AOth 5 (by omega), hs10Pres9 _ v (by
      rw [hs9A5]; exact fun hA ↦ by
        rw [hs9Sc] at hA; exact hFresh 5 (by decide) (AllocUnder.mono (by omega) hA))]
    exact hs9M5 v
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 14) (var := 15)
      (countExpr := .reg 0)
      (valExpr := .ite (.load 9 (.reg 15))
        (.mul (.const 2) (.load 5 (.reg 15)))
        (.add (.mul (.const 2) (.load 5 (.reg 15))) (.const 1))) (s := s11)
      (WExpr.fits_reg (by rw [hs11E, hs10E, hs9E0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs11E, hs10E, hs9E0] using hv
        have ha := hs9Alpha v hvn; have hp := hPref v hvn
        have hMulF : (WExpr.mul (.const 2) (.load 5 (.reg 15))).Fits w s11.mem s11.arrEnv
            (Function.update s11.env 15 v) :=
          WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
            (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hs11M5]; omega))
            (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                hs11M5]; omega)
        exact ⟨by omega, WExpr.fits_ite
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs11M9]; omega))
          (fun _ ↦ hMulF)
          (fun _ ↦ WExpr.fits_add hMulF (WExpr.fits_const (c := 1) (by omega))
            (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WordBinOp.eval_mul, Function.update_self, hs11M5]
                omega))⟩) with
    ⟨s12, hE12, hs12Sc, hs12Nx, hs12A14, hs12AOth, hs12E, hs12W, hs12O, _, _⟩
  let s13 := s12.setArr 0 (s12.arrEnv 12)
  have hE13 : Eval .crew w (.copyArrReg 0 12) s12 s13 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 12 s12
  let s14 := s13.setArr 1 (s13.arrEnv 13)
  have hE14 : Eval .crew w (.copyArrReg 1 13) s13 s14 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 1 13 s13
  let s15 := s14.setArr 2 (s14.arrEnv 14)
  have hE15 : Eval .crew w (.copyArrReg 2 14) s14 s15 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 2 14 s14
  have hs15A : s15.arrEnv 0 = s9.nextArr :: s.scope ∧
      s15.arrEnv 1 = (s9.nextArr + 1) :: s.scope ∧
      s15.arrEnv 2 = (s9.nextArr + 2) :: s.scope := by
    refine ⟨?_, ?_, ?_⟩
    · change s12.arrEnv 12 = _
      rw [hs12AOth 12 (by omega), hs11AOth 12 (by omega), hs10A12, hs9Sc]
    · change s12.arrEnv 13 = _; rw [hs12AOth 13 (by omega), hs11A13, hs10Sc, hs9Sc, hs10Nx]
    · change s12.arrEnv 14 = _; rw [hs12A14, hs11Sc, hs10Sc, hs9Sc, hs11Nx, hs10Nx]
  have hs15Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s15.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs12O aid j (AllocUnder.ne_of_not hNA (by
        rw [hs11Sc, hs10Sc, hs9Sc]
        exact AllocUnder.mono (by omega) (AllocUnder.self _ _)))).trans
      ((hs11Pres10 aid j fun hA ↦ by
        rw [hs10Sc, hs9Sc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
      ((hs10Pres9 aid j fun hA ↦ by
        rw [hs9Sc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs9Pres0 aid j hNA)))
  have hs15Vals : ∀ v < n_r,
      s15.mem (s15.arrEnv 0) v =
        (if s9.mem (s9.arrEnv 9) v = 1 then s.mem (s.arrEnv 3) v else midF v) ∧
      s15.mem (s15.arrEnv 1) v =
        (if s9.mem (s9.arrEnv 9) v = 1 then midF v else s.mem (s.arrEnv 4) v) ∧
      s15.mem (s15.arrEnv 2) v =
        (if s9.mem (s9.arrEnv 9) v = 1 then 2 * s.mem (s.arrEnv 5) v
         else 2 * s.mem (s.arrEnv 5) v + 1) := fun v hv ↦ by
    have ha01 := (hs9Alpha v hv).1
    have hIff : s9.mem (s9.arrEnv 9) v ≠ 0 ↔ s9.mem (s9.arrEnv 9) v = 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hs15A.1]
      change s12.mem (s9.nextArr :: s.scope) v = _
      rw [hs12O _ v (AllocUnder.ne_of_not (by
            rw [hs11Sc, hs10Sc, hs9Sc, hs11Nx, hs10Nx]
            exact not_allocUnder_cons_of_lt (by omega))
            (AllocUnder.self _ _)),
        hs11Pres10 _ v (by
          rw [hs10Sc, hs9Sc, hs10Nx]; exact not_allocUnder_cons_of_lt (by omega)),
        ← hs9Sc, hs10W v (by simpa [hs9E0] using hv)]
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_ite, Function.update_self, hs9M3,
          hs9Mid v hv, hIff]
    · rw [hs15A.2.1]
      change s12.mem ((s9.nextArr + 1) :: s.scope) v = _
      rw [hs12O _ v (AllocUnder.ne_of_not (by
            rw [hs11Sc, hs10Sc, hs9Sc, hs11Nx, hs10Nx]
            exact not_allocUnder_cons_of_lt (by omega))
            (AllocUnder.self _ _)),
        ← hs10Nx, ← hs9Sc, ← hs10Sc, hs11W v (by simpa [hs10E, hs9E0] using hv)]
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_ite, Function.update_self, hs10M9,
          hs10M6 v hv, hs10M4, hIff]
    · rw [hs15A.2.2]
      change s12.mem ((s9.nextArr + 2) :: s.scope) v = _
      have hId11 : s11.nextArr :: s11.scope = (s9.nextArr + 2) :: s.scope := by
        rw [hs11Sc, hs10Sc, hs9Sc, hs11Nx, hs10Nx]
      rw [← hId11, hs12W v (by simpa [hs11E, hs10E, hs9E0] using hv)]
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WExpr.eval_ite, WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self, hs11M9,
          hs11M5, hIff]
  -- Final potential bound: `S * ∑ sliceEdgePot_new ≤ ∑ edgeBiPot 1 ≤ S * ∑ sliceEdgePot_old + ...`
  have hFinalPot :
      (∑ e : Fin m_r,
        sliceEdgePot (s15.mem (s15.arrEnv 0)) (s15.mem (s15.arrEnv 1)) (s15.mem (s15.arrEnv 2))
          (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) ≤
      (∑ e : Fin m_r,
        sliceEdgePot (s.mem (s.arrEnv 3)) (s.mem (s.arrEnv 4)) (s.mem (s.arrEnv 5))
          (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) +
        (3 : ℝ) * m_r / (2 ^ t : ℝ) + ((t + 1 : ℕ) : ℝ) * m_r / (S : ℝ) := by
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    have hTermLe : ∀ e : Fin m_r,
        (S : ℝ) * sliceEdgePot (s15.mem (s15.arrEnv 0)) (s15.mem (s15.arrEnv 1))
          (s15.mem (s15.arrEnv 2)) (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1) ≤
        edgeBiPot 1 (s9.mem (s9.arrEnv 9) (s.mem (s.arrEnv 0) e.1))
          (s9.mem (s9.arrEnv 9) (s.mem (s.arrEnv 1) e.1))
          (W0F e.1 : ℝ) (W1F e.1 : ℝ) := fun e ↦ by
      have hEd := hEdge e.1 e.2
      set u := s.mem (s.arrEnv 0) e.1; set v := s.mem (s.arrEnv 1) e.1
      have hVu := hs15Vals u hEd.1; have hVv := hs15Vals v hEd.2.1
      have hAu := hs9Alpha u hEd.1; have hAv := hs9Alpha v hEd.2.1
      by_cases hpNew : s15.mem (s15.arrEnv 2) u = s15.mem (s15.arrEnv 2) v
      · have hpNew' := hpNew
        rw [hVu.2.2, hVv.2.2] at hpNew'
        have hSame : s.mem (s.arrEnv 5) u = s.mem (s.arrEnv 5) v ∧
            s9.mem (s9.arrEnv 9) u = s9.mem (s9.arrEnv 9) v := by
          by_cases hu1 : s9.mem (s9.arrEnv 9) u = 1 <;>
            by_cases hv1 : s9.mem (s9.arrEnv 9) v = 1 <;>
            simp [hu1, hv1] at hpNew' <;> omega
        by_cases hu1 : s9.mem (s9.arrEnv 9) u = 1
        · have hv1 : s9.mem (s9.arrEnv 9) v = 1 := hSame.2.symm.trans hu1
          have ha0u : a0F u ≠ 0 := fun h0 ↦ by have := hAu.2.1 h0; omega
          have ha0v : a0F v ≠ 0 := fun h0 ↦ by have := hAv.2.1 h0; omega
          have hM : 1 ≤ max (a0F u) (a0F v) := by omega
          have hcb := (ceilDiv_weight_bounds hS hM).2.1
          have hCast : ((max (a0F u) (a0F v) : ℕ) : ℝ) = max (a0F u : ℝ) (a0F v : ℝ) := by
            push_cast; rfl
          have hW0e : W0F e.1 = (S + max (a0F u) (a0F v) - 1) / max (a0F u) (a0F v) :=
            hW0Def e.1 e.2 hSame.1 ha0u ha0v
          have hSE : sliceEdgePot (s15.mem (s15.arrEnv 0)) (s15.mem (s15.arrEnv 1))
              (s15.mem (s15.arrEnv 2)) u v = 1 / max (a0F u : ℝ) (a0F v : ℝ) := by
            rw [sliceEdgePot_of_eq hpNew]
            simp only [hVu.1, hVu.2.1, hVv.1, hVv.2.1, hu1, hv1, ↓reduceIte, ha0Eq]
          rw [hSE, hu1, hv1, edgeBiPot_one_one, hW0e, mul_one_div, ← hCast]
          exact hcb
        · have hu0 : s9.mem (s9.arrEnv 9) u = 0 := by omega
          have hv0 : s9.mem (s9.arrEnv 9) v = 0 := hSame.2.symm.trans hu0
          have ha1u : a1F u ≠ 0 := fun h0 ↦ by have := hAu.2.2 h0; omega
          have ha1v : a1F v ≠ 0 := fun h0 ↦ by have := hAv.2.2 h0; omega
          have hM : 1 ≤ max (a1F u) (a1F v) := by omega
          have hcb := (ceilDiv_weight_bounds hS hM).2.1
          have hCast : ((max (a1F u) (a1F v) : ℕ) : ℝ) = max (a1F u : ℝ) (a1F v : ℝ) := by
            push_cast; rfl
          have hW1e : W1F e.1 = (S + max (a1F u) (a1F v) - 1) / max (a1F u) (a1F v) :=
            hW1Def e.1 e.2 hSame.1 ha1u ha1v
          have hSE : sliceEdgePot (s15.mem (s15.arrEnv 0)) (s15.mem (s15.arrEnv 1))
              (s15.mem (s15.arrEnv 2)) u v = 1 / max (a1F u : ℝ) (a1F v : ℝ) := by
            rw [sliceEdgePot_of_eq hpNew]
            simp only [hVu.1, hVu.2.1, hVv.1, hVv.2.1, hu1,
              show ¬ s9.mem (s9.arrEnv 9) v = 1 by omega, ↓reduceIte, ha1Eq]
          rw [hSE, hu0, hv0, edgeBiPot_one_zero, hW1e, mul_one_div, ← hCast]
          exact hcb
      · rw [sliceEdgePot_of_ne hpNew, mul_zero]
        exact edgeBiPot_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hSumLe : (S : ℝ) * ∑ e : Fin m_r,
        sliceEdgePot (s15.mem (s15.arrEnv 0)) (s15.mem (s15.arrEnv 1)) (s15.mem (s15.arrEnv 2))
          (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1) ≤
        (S : ℝ) * (∑ e : Fin m_r,
          sliceEdgePot (s.mem (s.arrEnv 3)) (s.mem (s.arrEnv 4)) (s.mem (s.arrEnv 5))
            (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) +
        (S : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ)) + ((t + 1 : ℕ) : ℝ) * (m_r : ℝ) := by
      rw [Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum fun e _ ↦ hTermLe e) hs9Pot
    have hDiv := div_le_div_of_nonneg_right hSumLe (le_of_lt hSpos)
    have hSNe : (S : ℝ) ≠ 0 := ne_of_gt hSpos
    rw [mul_div_cancel_left₀ _ hSNe, add_div, add_div, mul_div_cancel_left₀ _ hSNe,
      mul_div_cancel_left₀ _ hSNe] at hDiv
    exact hDiv
  refine ⟨s15, _, _, _, _,
    Eval.seq hE10 (Eval.seq hE11 (Eval.seq hE12 (Eval.seq hE13 (Eval.seq hE14 hE15)))),
    hs12Sc.trans (hs11Sc.trans (hs10Sc.trans hs9Sc)),
    by change s.nextArr < s12.nextArr; omega,
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hs15A.1]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)
      · rw [hs15A.2.1]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)
      · rw [hs15A.2.2]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
    hs15Pres,
    fun v hv ↦ by
      have hV := hs15Vals v hv; have hm := hMidS v hv; have ha := hs9Alpha v hv
      rw [hV.1, hV.2.1, hV.2.2]
      by_cases h1 : s9.mem (s9.arrEnv 9) v = 1
      · have ha0Pos : 0 < a0F v := by
          by_contra h0; have := ha.2.1 (by omega); omega
        simp only [h1, ↓reduceIte]
        have ha0E := ha0Eq v
        exact ⟨le_refl _, by omega, hm.2.1, fun i a b ↦ hm.2.2.1 i a b⟩
      · have ha1Pos : 0 < a1F v := by
          by_contra h0; have := ha.2.2 (by omega); omega
        simp only [h1, ↓reduceIte]
        have ha1E := ha1Eq v
        exact ⟨hm.1, by omega, le_refl _, fun i a b ↦ hm.2.2.2 i a b⟩,
    hFinalPot, ?_, ?_⟩
  · have hL5 : (WExpr.reg 0).eval w s9.mem s9.arrEnv s9.env = n_r := hs9E0
    have hL6 : (WExpr.reg 0).eval w s10.mem s10.arrEnv s10.env = n_r := by
      simp [hs10E, hs9E0]
    have hL7 : (WExpr.reg 0).eval w s11.mem s11.arrEnv s11.env = n_r := by
      simp [hs11E, hs10E, hs9E0]
    rw [hL5, hL6, hL7]
    simp
    omega
  · simp

/-- Exact specification of `lubyColorBitRoundProg` on a CREW PRAM: refines every vertex's sorted
palette slice by one color bit `b` while increasing the total edge collision potential by at most
`3 * m_r / 2^t + (t + 1) * m_r / S`. -/
theorem eval_lubyColorBitRoundProg {w n_r m_r t S b bsSteps totalPal colorBound : ℕ}
    {s : PRAMState}
    (hw : 4 ≤ w) (ht : 1 ≤ t) (hS : 1 ≤ S)
    (hBndBS : 8 * (n_r + totalPal + bsSteps + 2 ^ b + 2) < 2 ^ w)
    (hBndBP : 16 * (n_r + m_r + 2) < 2 ^ w)
    (hBndW : 4 * (m_r + 1) * (2 * S + 1) < 2 ^ w)
    (hBndH : 4 * 2 ^ t * 2 ^ t * (S + 1) < 2 ^ w)
    (hBndP : 2 ^ t * (totalPal + 1) < 2 ^ w)
    (hBndC : 4 * (colorBound + totalPal + S + t + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = m_r) (he2 : s.env 2 = t)
    (he3 : s.env 3 = 2 ^ t) (he4 : s.env 4 = S) (he5 : s.env 5 = 2 ^ b) (he6 : s.env 6 = bsSteps)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hEdge : ∀ e < m_r,
      s.mem (s.arrEnv 0) e < n_r ∧ s.mem (s.arrEnv 1) e < n_r ∧
      s.mem (s.arrEnv 0) e ≠ s.mem (s.arrEnv 1) e)
    (hSlice : ∀ v < n_r,
      s.mem (s.arrEnv 3) v < s.mem (s.arrEnv 4) v ∧
      s.mem (s.arrEnv 4) v ≤ totalPal ∧
      s.mem (s.arrEnv 4) v - s.mem (s.arrEnv 3) v < 2 ^ bsSteps)
    (hPalFit : ∀ i < totalPal, s.mem (s.arrEnv 2) i < colorBound)
    (hInc : ∀ v < n_r, ∀ i j,
      s.mem (s.arrEnv 3) v ≤ i → i < j → j < s.mem (s.arrEnv 4) v →
      s.mem (s.arrEnv 2) i < s.mem (s.arrEnv 2) j)
    (hPref : ∀ v < n_r,
      s.mem (s.arrEnv 5) v < colorBound ∧
      ∀ i, s.mem (s.arrEnv 3) v ≤ i → i < s.mem (s.arrEnv 4) v →
        s.mem (s.arrEnv 2) i / 2 ^ (b + 1) = s.mem (s.arrEnv 5) v) :
    ∃ s' W D R T,
      Eval .crew w lubyColorBitRoundProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      (∀ r ∈ [0, 1, 2], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v < n_r,
        s.mem (s.arrEnv 3) v ≤ s'.mem (s'.arrEnv 0) v ∧
        s'.mem (s'.arrEnv 0) v < s'.mem (s'.arrEnv 1) v ∧
        s'.mem (s'.arrEnv 1) v ≤ s.mem (s.arrEnv 4) v ∧
        (∀ i, s'.mem (s'.arrEnv 0) v ≤ i → i < s'.mem (s'.arrEnv 1) v →
          s.mem (s.arrEnv 2) i / 2 ^ b = s'.mem (s'.arrEnv 2) v)) ∧
      (∑ e : Fin m_r,
        sliceEdgePot (s'.mem (s'.arrEnv 0)) (s'.mem (s'.arrEnv 1)) (s'.mem (s'.arrEnv 2))
          (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) ≤
      (∑ e : Fin m_r,
        sliceEdgePot (s.mem (s.arrEnv 3)) (s.mem (s.arrEnv 4)) (s.mem (s.arrEnv 5))
          (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) +
        (3 : ℝ) * m_r / (2 ^ t : ℝ) + ((t + 1 : ℕ) : ℝ) * m_r / (S : ℝ) ∧
      W ≤ 3500 * (t + bsSteps + 2) * (n_r + m_r + 2) ∧
      D ≤ 2600 * (t + bsSteps + 2) * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) + 400 := by
  rcases eval_lubyBitRoundSetupProg hw ht hS hBndBS hBndBP hBndP hBndC he0 he1 he2 he3 he4
      he5 he6 hFresh hEdge hSlice hPalFit hInc hPref with
    ⟨s8, Ws, Ds, Rs, Ts, hEs, hs8Sc, hs8Nx, hs8E0, hs8E1, hs8E2, hs8E8, hs8E9,
      hs8A0, hs8A1, hs8A3, hs8A4, hs8A5, hs8A6_c, hs8A9, hs8A10, hs8A11,
      hs8Pres0, hs8Mid, hs8W01, hW01Bnd, hs8Alpha, hInitPot, hWs, hDs⟩
  rcases eval_lubyBitRoundLoopProg hw hS hBndBP hBndW hBndH (by omega) hFresh hEdge
      hs8Sc hs8Nx hs8E0 hs8E1 hs8E2 hs8E8 hs8E9 hs8A0 hs8A1 hs8A3 hs8A4 hs8A5 hs8A6_c
      hs8A9 hs8A10 hs8A11 hs8Pres0 hs8Mid hs8W01 hW01Bnd hs8Alpha hInitPot with
    ⟨s9, Wl, Dl, Rl, Tl, hEl, hs9Sc, hs9Nx, hs9E0, hs9A3, hs9A4, hs9A5, hs9A6, hs9NA9,
      hs9Pres0, hs9Mid, hs9Alpha, hs9Pot, hWl, hDl⟩
  let midF : ℕ → ℕ := fun v ↦
    paletteBitSplit (s.mem (s.arrEnv 2)) (s.mem (s.arrEnv 3) v) (s.mem (s.arrEnv 4) v) b
  let a0F : ℕ → ℕ := fun v ↦ midF v - s.mem (s.arrEnv 3) v
  let a1F : ℕ → ℕ := fun v ↦ s.mem (s.arrEnv 4) v - midF v
  let W0F : ℕ → ℕ := fun e ↦
    let u := s.mem (s.arrEnv 0) e; let v := s.mem (s.arrEnv 1) e
    if s.mem (s.arrEnv 5) u = s.mem (s.arrEnv 5) v then
      if a0F u ≠ 0 ∧ a0F v ≠ 0 then
        (S + max (a0F u) (a0F v) - 1) / max (a0F u) (a0F v) else 0 else 0
  let W1F : ℕ → ℕ := fun e ↦
    let u := s.mem (s.arrEnv 0) e; let v := s.mem (s.arrEnv 1) e
    if s.mem (s.arrEnv 5) u = s.mem (s.arrEnv 5) v then
      if a1F u ≠ 0 ∧ a1F v ≠ 0 then
        (S + max (a1F u) (a1F v) - 1) / max (a1F u) (a1F v) else 0 else 0
  have hMidS : ∀ v < n_r,
      s.mem (s.arrEnv 3) v ≤ midF v ∧ midF v ≤ s.mem (s.arrEnv 4) v ∧
      (∀ i, s.mem (s.arrEnv 3) v ≤ i → i < midF v →
        s.mem (s.arrEnv 2) i / 2 ^ b = 2 * s.mem (s.arrEnv 5) v) ∧
      (∀ i, midF v ≤ i → i < s.mem (s.arrEnv 4) v →
        s.mem (s.arrEnv 2) i / 2 ^ b = 2 * s.mem (s.arrEnv 5) v + 1) := fun v hv ↦ by
    have hsp := paletteBitSplit_spec (le_of_lt (hSlice v hv).1) (hInc v hv) (hPref v hv).2
    exact ⟨hsp.1, hsp.2.1, fun i a c ↦ (hsp.2.2.1 i a c).2, fun i a c ↦ (hsp.2.2.2 i a c).2⟩
  rcases eval_lubyBitRoundFinishProg (midF := midF) (a0F := a0F) (a1F := a1F)
      (W0F := W0F) (W1F := W1F) hS hBndBP hBndC hFresh hEdge
      (fun v hv ↦ ⟨(hSlice v hv).1, (hSlice v hv).2.1⟩) (fun v hv ↦ (hPref v hv).1) hMidS
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun e _ hp ha0u ha0v ↦ by dsimp only [W0F]; simp [hp, ha0u, ha0v])
      (fun e _ hp ha1u ha1v ↦ by dsimp only [W1F]; simp [hp, ha1u, ha1v])
      hs9Sc hs9Nx hs9E0 hs9A3 hs9A4 hs9A5 (hs9A6.symm ▸ hs8A6_c) hs9NA9
      hs9Pres0 hs9Mid hs9Alpha hs9Pot with
    ⟨s', Wf, Df, Rf, Tf, hEf, hSc', hNx', hA', hPres', hSlice', hPot', hWf, hDf⟩
  refine ⟨s', _, _, _, _, Eval.seq hEs (Eval.seq hEl hEf), hSc', hNx', hA', hPres', hSlice',
    hPot', ?_, ?_⟩
  · have hW1' : 120 * (bsSteps + 1) * (n_r + 1) ≤ 120 * (bsSteps + 1) * (n_r + m_r + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have hBig : 120 * (bsSteps + 1) * (n_r + m_r + 2) + t * (3220 * (n_r + m_r + 2)) +
        160 * (n_r + m_r + 2) ≤ 3500 * (t + bsSteps + 2) * (n_r + m_r + 2) := by
      have hC : 120 * (bsSteps + 1) + 3220 * t + 160 ≤ 3500 * (t + bsSteps + 2) := by omega
      calc _ = (120 * (bsSteps + 1) + 3220 * t + 160) * (n_r + m_r + 2) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hC
    omega
  · set F := (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1)
    have hFPos : 1 ≤ F := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hD1' : 120 * (bsSteps + 1) ≤ 120 * (bsSteps + 1) * F :=
      Nat.le_mul_of_pos_right _ hFPos
    have hTD : t * (2300 * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) + 220) ≤
        2520 * t * F := by
      have hEq1 : 2300 * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) = 2300 * F := by
        simp only [F, mul_assoc]
      have h220 : 220 ≤ 220 * F := Nat.le_mul_of_pos_right 220 hFPos
      calc t * (2300 * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) + 220)
          ≤ t * (2300 * F + 220 * F) := Nat.mul_le_mul_left t (by omega)
        _ = 2520 * t * F := by ring
    have hGoal : 2600 * (t + bsSteps + 2) * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) =
        2600 * (t + bsSteps + 2) * F := by simp only [F, mul_assoc]
    have hSumF : 120 * (bsSteps + 1) * F + 2520 * t * F ≤ 2600 * (t + bsSteps + 2) * F := by
      have hC : 120 * (bsSteps + 1) + 2520 * t ≤ 2600 * (t + bsSteps + 2) := by omega
      calc _ = (120 * (bsSteps + 1) + 2520 * t) * F := by ring
        _ ≤ _ := Nat.mul_le_mul_right F hC
    rw [hGoal]; omega

end Papers.arxiv_2608_08296
