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

public import Papers.arxiv_2608_08296.LubyColoringRoundSetup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single Coloring Round for Luby Deterministic `(deg + 1)`-List Coloring

This module implements and verifies `lubyColorRoundProg`, a complete single CREW PRAM round of
Luby's (1993) §4 deterministic sorted `(deg + 1)`-list coloring algorithm. It composes
`lubyColorRoundSetupProg` (Steps 1–10), the `B`-bit palette-bisection loop
(`lubyColorBitRoundProg`), and deterministic conflict resolution (`col`, `badFlag`, `prefixSumProg`,
`drop`), guaranteeing that at most `5 / 8` of the vertices are dropped (`8 * |dropped| ≤ 5 * n_r`).

## Main definitions

- `lubyColorRoundProg`: complete single CREW PRAM coloring round.

## Main results

- `eval_lubyColorRoundProg`: exact CREW PRAM specification of `lubyColorRoundProg` with
  `8 * |dropped| ≤ 5 * n_r`, `O((B + 1) * (t + log n_r) * (n_r + m_r + 2))` work, and
  `O((B + 1) * (t + log n_r) * log n_r * log m_r)` depth.
-/

public section

namespace Papers.arxiv_2608_08296

private def lubyColorRoundLoopProg : PRAMProg :=
  .forLoop 10 (.reg 3)
    (.seq (.setReg 9 (.div (.reg 9) (.const 2))) <|
     .call [.reg 0, .reg 2, .reg 6, .reg 7, .reg 8, .reg 9, .reg 5]
       [4, 5, 3, 7, 8, 9] [] [7, 8, 9] lubyColorBitRoundProg)

private def lubyColorRoundFinishProg : PRAMProg :=
  .seq (.allocFill 10 15 (.reg 0) (.load 3 (.load 7 (.reg 15)))) <|
  .seq (.setReg 11 (.load 0 (.reg 0))) <|
  .seq (.allocFill 11 15 (.reg 11)
    (.ite (.lt (.load 6 (.reg 15)) (.load 1 (.reg 15)))
      (.eq (.load 10 (.load 6 (.reg 15))) (.load 10 (.load 1 (.reg 15))))
      (.const 0))) <|
  .seq (.call [.reg 11] [11] [12] [12] prefixSumProg) <|
  .seq (.allocFill 13 15 (.reg 0)
    (.lt (.load 12 (.load 0 (.reg 15))) (.load 12 (.load 0 (.add (.reg 15) (.const 1)))))) <|
  .seq (.copyArrReg 0 10) <|
  .seq (.copyArrReg 1 13) <|
  .copyArrReg 2 6

/-- Complete single CREW PRAM coloring round of Luby's (1993) §4 algorithm.
Inputs: `env 0 = n_r` (`1 ≤ n_r`), `env 1 = colorBound`,
`arr 0 = adjOff`, `arr 1 = adjData`, `arr 2 = palOff`, `arr 3 = palData`.
Outputs: fresh `arr 0 = col`, `arr 1 = drop` (`0` = kept, `1` = dropped), `arr 2 = owner`. -/
def lubyColorRoundProg : PRAMProg :=
  .seq lubyColorRoundSetupProg (.seq lubyColorRoundLoopProg lubyColorRoundFinishProg)

private theorem eval_lubyColorRoundLoopProg {w n_r colorBound : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s s10 : PRAMState}
    (hw : 4 ≤ w) (hnr : 1 ≤ n_r)
    (hWord : 12000000 * (n_r + colorBound + 2) ^ 7 < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hPal : SortedPalette H w colorBound s.mem (s.arrEnv 2) (s.arrEnv 3))
    (hs10Sc : s10.scope = s.scope) (hs10Nx : s10.nextArr = s.nextArr + 7)
    (hs10E0 : s10.env 0 = n_r) (hs10E2 : s10.env 2 = H.edgeFinset.card)
    (hs10E3 : s10.env 3 = Nat.clog 2 (colorBound + 1))
    (hs10E5 : s10.env 5 = Nat.clog 2 (n_r + 2))
    (hs10E6 : s10.env 6 = Nat.clog 2 (64 * (n_r + 1) * (Nat.clog 2 (colorBound + 1) + 1)))
    (hs10E7 : s10.env 7 = 2 ^ Nat.clog 2 (64 * (n_r + 1) * (Nat.clog 2 (colorBound + 1) + 1)))
    (hs10E8 : s10.env 8 = 32 * (n_r + 1) * (Nat.clog 2 (colorBound + 1) + 1) *
      (Nat.clog 2 (64 * (n_r + 1) * (Nat.clog 2 (colorBound + 1) + 1)) + 1))
    (hs10E9 : s10.env 9 = 2 ^ Nat.clog 2 (colorBound + 1))
    (hs10A0 : s10.arrEnv 0 = s.arrEnv 0) (hs10A1 : s10.arrEnv 1 = s.arrEnv 1)
    (hs10A2 : s10.arrEnv 2 = s.arrEnv 2) (hs10A3 : s10.arrEnv 3 = s.arrEnv 3)
    (hs10Alloc46 : ∀ r ∈ [4, 5, 6], AllocUnder s.scope s.nextArr (s10.arrEnv r) ∧
      ¬ AllocUnder s10.scope s10.nextArr (s10.arrEnv r))
    (hs10NA79 : ∀ r ∈ [7, 8, 9], ¬ AllocUnder s10.scope s10.nextArr (s10.arrEnv r))
    (hs10Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s10.mem aid j = s.mem aid j)
    (hs10Edge : ∀ e < H.edgeFinset.card,
      s10.mem (s10.arrEnv 4) e < n_r ∧ s10.mem (s10.arrEnv 5) e < n_r ∧
      s10.mem (s10.arrEnv 4) e < s10.mem (s10.arrEnv 5) e)
    (hs10SumR : ∀ f : Fin n_r → Fin n_r → ℝ,
      ∑ e : Fin H.edgeFinset.card,
        (if h : s10.mem (s10.arrEnv 4) e.1 < n_r ∧ s10.mem (s10.arrEnv 5) e.1 < n_r then
          f ⟨s10.mem (s10.arrEnv 4) e.1, h.1⟩ ⟨s10.mem (s10.arrEnv 5) e.1, h.2⟩ else 0) =
      ∑ u : Fin n_r, ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v),
        f u v)
    (hs10Vals : ∀ v < n_r,
      s10.mem (s10.arrEnv 7) v = s.mem (s.arrEnv 2) v ∧
      s10.mem (s10.arrEnv 8) v = s.mem (s.arrEnv 2) (v + 1) ∧
      s10.mem (s10.arrEnv 9) v = 0) :
    let m_r := H.edgeFinset.card
    let B := Nat.clog 2 (colorBound + 1)
    let bsSteps := Nat.clog 2 (n_r + 2)
    let t := Nat.clog 2 (64 * (n_r + 1) * (B + 1))
    let S := 32 * (n_r + 1) * (B + 1) * (t + 1)
    let drift : ℝ := (3 : ℝ) * m_r / (2 ^ t : ℝ) + ((t + 1 : ℕ) : ℝ) * m_r / (S : ℝ)
    ∃ s11 W D R T,
      Eval .crew w lubyColorRoundLoopProg s10 s11 W D R T ∧
      s11.scope = s.scope ∧ s.nextArr + 7 ≤ s11.nextArr ∧
      s11.env 0 = n_r ∧
      s11.arrEnv 0 = s.arrEnv 0 ∧ s11.arrEnv 1 = s.arrEnv 1 ∧
      s11.arrEnv 2 = s.arrEnv 2 ∧ s11.arrEnv 3 = s.arrEnv 3 ∧
      s11.arrEnv 6 = s10.arrEnv 6 ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s11.mem aid j = s.mem aid j) ∧
      (∀ j, s11.mem (s10.arrEnv 6) j = s10.mem (s10.arrEnv 6) j) ∧
      (∀ v < n_r,
        s.mem (s.arrEnv 2) v ≤ s11.mem (s11.arrEnv 7) v ∧
        s11.mem (s11.arrEnv 7) v < s11.mem (s11.arrEnv 8) v ∧
        s11.mem (s11.arrEnv 8) v ≤ s.mem (s.arrEnv 2) (v + 1) ∧
        s11.mem (s11.arrEnv 8) v = s11.mem (s11.arrEnv 7) v + 1 ∧
        s.mem (s.arrEnv 3) (s11.mem (s11.arrEnv 7) v) = s11.mem (s11.arrEnv 9) v) ∧
      (∑ e : Fin m_r,
        sliceEdgePot (s11.mem (s11.arrEnv 7)) (s11.mem (s11.arrEnv 8)) (s11.mem (s11.arrEnv 9))
          (s10.mem (s10.arrEnv 4) e.1) (s10.mem (s10.arrEnv 5) e.1)) ≤
        (n_r : ℝ) / 2 + (B : ℝ) * drift ∧
      W ≤ B * (3550 * (t + bsSteps + 2) * (n_r + m_r + 2)) + 2 ∧
      D ≤ B * (2600 * (t + bsSteps + 2) * (Nat.clog 2 (n_r + 1) + 1) *
        (Nat.clog 2 m_r + 1) + 420) + 2 := by
  intro m_r B bsSteps t S drift
  set totalPal := n_r + 2 * m_r
  have h2mLe : 2 * m_r ≤ n_r * n_r := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
    calc ∑ v : Fin n_r, H.degree v ≤ ∑ _v : Fin n_r, n_r :=
          Finset.sum_le_sum fun v _ ↦ le_of_lt (by simpa using H.degree_lt_card_verts v)
      _ = n_r * n_r := by simp
  have hCBpos : 1 ≤ colorBound := by
    have h0 := hPal.off_succ ⟨0, by omega⟩; dsimp only at h0
    have hc := hPal.color_lt ⟨0, by omega⟩ (s.mem (s.arrEnv 2) 0)
      (by dsimp only; exact le_refl _) (by dsimp only; omega)
    omega
  have hPrms := lubyRound_param_bounds hCBpos h2mLe hWord
  rcases hPrms with ⟨hBpos, htpos, hSpos, hBLe, hbsLe, hBndBS0, hBndBP, hBndW, hBndH, hBndP, hBndC⟩
  have hEndPal : s.mem (s.arrEnv 2) n_r = totalPal := hPal.off_end
  have hBndBS0' : 8 * (n_r + totalPal + bsSteps + 2 ^ B + 2) < 2 ^ w := hBndBS0
  have hBndBP' : 16 * (n_r + m_r + 2) < 2 ^ w := hBndBP
  have hBndP' : 2 ^ t * (totalPal + 1) < 2 ^ w := hBndP
  have hBndC' : 4 * (colorBound + totalPal + S + t + 2) < 2 ^ w := hBndC
  have h2BLt : 2 ^ B < 2 ^ w :=
    lt_of_le_of_lt (by omega : 2 ^ B ≤ 8 * (n_r + totalPal + bsSteps + 2 ^ B + 2)) hBndBS0'
  have hBLt : B < 2 ^ w := lt_of_lt_of_le Nat.lt_two_pow_self (le_of_lt h2BLt)
  have h2tLt : 2 ^ t < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos totalPal)) hBndP'
  have hSLt : S < 2 ^ w :=
    lt_of_le_of_lt (by omega : S ≤ 4 * (colorBound + totalPal + S + t + 2)) hBndC'
  have hTLt : t < 2 ^ w :=
    lt_of_le_of_lt (by omega : t ≤ 4 * (colorBound + totalPal + S + t + 2)) hBndC'
  have hNrLt : n_r < 2 ^ w := lt_of_le_of_lt (by omega : n_r ≤ 16 * (n_r + m_r + 2)) hBndBP'
  have hMrLt : m_r < 2 ^ w := lt_of_le_of_lt (by omega : m_r ≤ 16 * (n_r + m_r + 2)) hBndBP'
  have hbsLt : bsSteps < 2 ^ w := by
    have h1 : bsSteps ≤ n_r + totalPal + bsSteps + 2 ^ B + 2 :=
      le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    exact lt_of_le_of_lt (le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))) hBndBS0'
  have hNA46 : ∀ r ∈ [4, 5, 6], ∀ stNx, s.nextArr + 7 ≤ stNx →
      ¬ AllocUnder s.scope stNx (s10.arrEnv r) := fun r hr stNx hle hA ↦
    (hs10Alloc46 r hr).2 (by rw [hs10Sc, hs10Nx]; exact AllocUnder.mono hle hA)
  let edgeU_orig : ℕ → ℕ := s10.mem (s10.arrEnv 4)
  let edgeV_orig : ℕ → ℕ := s10.mem (s10.arrEnv 5)
  let Inv : ℕ → PRAMState → Prop := fun k st ↦
    k ≤ B ∧ st.scope = s.scope ∧ s.nextArr + 7 ≤ st.nextArr ∧
    st.env 0 = n_r ∧ st.env 2 = m_r ∧ st.env 3 = B ∧ st.env 5 = bsSteps ∧
    st.env 6 = t ∧ st.env 7 = 2 ^ t ∧ st.env 8 = S ∧ st.env 9 = 2 ^ (B - k) ∧
    st.arrEnv 0 = s.arrEnv 0 ∧ st.arrEnv 1 = s.arrEnv 1 ∧
    st.arrEnv 2 = s.arrEnv 2 ∧ st.arrEnv 3 = s.arrEnv 3 ∧
    st.arrEnv 4 = s10.arrEnv 4 ∧ st.arrEnv 5 = s10.arrEnv 5 ∧ st.arrEnv 6 = s10.arrEnv 6 ∧
    (∀ r ∈ [7, 8, 9], ¬ AllocUnder st.scope st.nextArr (st.arrEnv r)) ∧
    (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid j = s.mem aid j) ∧
    (∀ r ∈ [4, 5, 6], ∀ j, st.mem (s10.arrEnv r) j = s10.mem (s10.arrEnv r) j) ∧
    (∀ v < n_r,
      s.mem (s.arrEnv 2) v ≤ st.mem (st.arrEnv 7) v ∧
      st.mem (st.arrEnv 7) v < st.mem (st.arrEnv 8) v ∧
      st.mem (st.arrEnv 8) v ≤ s.mem (s.arrEnv 2) (v + 1) ∧
      st.mem (st.arrEnv 9) v < colorBound ∧
      ∀ i, st.mem (st.arrEnv 7) v ≤ i → i < st.mem (st.arrEnv 8) v →
        s.mem (s.arrEnv 3) i / 2 ^ (B - k) = st.mem (st.arrEnv 9) v) ∧
    (∑ e : Fin m_r,
      sliceEdgePot (st.mem (st.arrEnv 7)) (st.mem (st.arrEnv 8)) (st.mem (st.arrEnv 9))
        (edgeU_orig e.1) (edgeV_orig e.1)) ≤ (n_r : ℝ) / 2 + (k : ℝ) * drift
  have hInv0 : Inv 0 s10 := by
    refine ⟨Nat.zero_le B, hs10Sc, by omega, hs10E0, hs10E2, hs10E3, hs10E5, hs10E6, hs10E7,
      hs10E8, by simpa using hs10E9, hs10A0, hs10A1, hs10A2, hs10A3, rfl, rfl, rfl,
      hs10NA79, hs10Pres0, fun _ _ _ ↦ rfl,
      fun v hv ↦ by
        have hV := hs10Vals v hv; have hS := hPal.off_succ ⟨v, hv⟩; dsimp only at hS
        rw [hV.1, hV.2.1, hV.2.2, Nat.sub_zero]
        refine ⟨le_refl _, by omega, le_refl _, by omega, fun i h1 h2 ↦ ?_⟩
        have hcLt := hPal.color_lt ⟨v, hv⟩ i h1 h2
        have h2BGe : colorBound + 1 ≤ 2 ^ B := Nat.le_pow_clog (by omega) (colorBound + 1)
        exact Nat.div_eq_of_lt (by omega),
      by
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have hEqSum : ∑ e : Fin m_r,
            sliceEdgePot (s10.mem (s10.arrEnv 7)) (s10.mem (s10.arrEnv 8)) (s10.mem (s10.arrEnv 9))
              (edgeU_orig e.1) (edgeV_orig e.1) =
            ∑ e : Fin m_r,
              (if h : s10.mem (s10.arrEnv 4) e.1 < n_r ∧ s10.mem (s10.arrEnv 5) e.1 < n_r then
                (1 : ℝ) / max ((H.degree ⟨s10.mem (s10.arrEnv 4) e.1, h.1⟩ + 1 : ℕ) : ℝ)
                  ((H.degree ⟨s10.mem (s10.arrEnv 5) e.1, h.2⟩ + 1 : ℕ) : ℝ)
               else 0) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hEd := hs10Edge e.1 e.2
          have hVu := hs10Vals _ hEd.1; have hVv := hs10Vals _ hEd.2.1
          have hSu := hPal.off_succ ⟨edgeU_orig e.1, hEd.1⟩; dsimp only at hSu
          have hSv := hPal.off_succ ⟨edgeV_orig e.1, hEd.2.1⟩; dsimp only at hSv
          rw [sliceEdgePot_of_eq (hVu.2.2.trans hVv.2.2.symm)]
          simp only [edgeU_orig, edgeV_orig, hEd.1, hEd.2.1, and_self, ↓reduceDIte,
            hVu.1, hVu.2.1, hVv.1, hVv.2.1, hSu, hSv, Nat.add_sub_cancel_left]
        rw [hEqSum, hs10SumR (fun u v ↦ (1 : ℝ) / max ((H.degree u + 1 : ℕ) : ℝ)
          ((H.degree v + 1 : ℕ) : ℝ))]
        exact luby_initial_potential H⟩
  let DroundBit : ℕ :=
    2600 * (t + bsSteps + 2) * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) + 420
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 10) (countExpr := .reg 3)
      (body := .seq (.setReg 9 (.div (.reg 9) (.const 2))) <|
        .call [.reg 0, .reg 2, .reg 6, .reg 7, .reg 8, .reg 9, .reg 5]
          [4, 5, 3, 7, 8, 9] [] [7, 8, 9] lubyColorBitRoundProg)
      (s := s10) (WExpr.fits_reg (by rw [hs10E3]; exact hBLt))
      Inv (fun _ ↦ 3550 * (t + bsSteps + 2) * (n_r + m_r + 2)) (fun _ ↦ DroundBit)
      (fun _ _ ↦ True) (fun _ _ ↦ True) hInv0
      (fun k hk st hI ↦ by
        have hkB : k < B := by simpa [hs10E3] using hk
        rcases hI with ⟨_, hSc, hNx, hE0, hE2, hE3, hE5, hE6, hE7, hE8, hE9,
          hA0, hA1, hA2, hA3, hA4, hA5, hA6, hNA79, hPres0, hPres1, hSlSt, hPotSt⟩
        let b := B - (k + 1)
        have hPowEq : 2 ^ (B - k) = 2 * 2 ^ b := by
          have : B - k = b + 1 := by omega
          rw [this, pow_succ, mul_comm]
        have h2bkLt : 2 ^ (B - k) < 2 ^ w :=
          lt_of_le_of_lt (two_pow_le_of_le (by omega : B - k ≤ B)) h2BLt
        have h2bLt : 2 ^ b < 2 ^ w :=
          lt_of_le_of_lt (two_pow_le_of_le (by omega : b ≤ B)) h2BLt
        let st0 := st.setReg 10 k
        have hst0E : st0.env 0 = n_r ∧ st0.env 2 = m_r ∧ st0.env 3 = B ∧ st0.env 5 = bsSteps ∧
            st0.env 6 = t ∧ st0.env 7 = 2 ^ t ∧ st0.env 8 = S ∧ st0.env 9 = 2 * 2 ^ b := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [st0, hE0, hE2, hE3, hE5, hE6, hE7, hE8, hE9, hPowEq]
        let st1 := st0.setReg 9 (2 ^ b)
        have hEd1 : Eval .crew w (.setReg 9 (.div (.reg 9) (.const 2))) st0 st1 3 3 _ _ :=
          Eval.setReg_eq
            (WExpr.fits_div
              (WExpr.fits_reg (by rw [hst0E.2.2.2.2.2.2.2, ← hPowEq]; exact h2bkLt))
              (WExpr.fits_const (c := 2) (by omega)) (by simp))
            (by simp [hst0E.2.2.2.2.2.2.2])
            (by funext q; rfl)
        let scB : PRAMState :=
          { mem := st1.mem
            env := fun i ↦ ([WExpr.reg 0, .reg 2, .reg 6, .reg 7, .reg 8, .reg 9, .reg 5].map
              (WExpr.eval w st1.mem st1.arrEnv st1.env)).getD i 0
            arrEnv := fun i ↦ st1.arrEnv ([4, 5, 3, 7, 8, 9].getD i 0)
            scope := st1.nextArr :: st1.scope
            nextArr := 0 }
        have hscB_e : scB.env 0 = n_r ∧ scB.env 1 = m_r ∧ scB.env 2 = t ∧ scB.env 3 = 2 ^ t ∧
            scB.env 4 = S ∧ scB.env 5 = 2 ^ b ∧ scB.env 6 = bsSteps := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [scB, st1, hst0E.1, hst0E.2.1, hst0E.2.2.2.1, hst0E.2.2.2.2.1, hst0E.2.2.2.2.2.1,
                hst0E.2.2.2.2.2.2.1]
        have hscB_a : scB.arrEnv 0 = s10.arrEnv 4 ∧ scB.arrEnv 1 = s10.arrEnv 5 ∧
            scB.arrEnv 2 = s.arrEnv 3 ∧ scB.arrEnv 3 = st.arrEnv 7 ∧
            scB.arrEnv 4 = st.arrEnv 8 ∧ scB.arrEnv 5 = st.arrEnv 9 := by
          refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩ <;>
            simp [scB, st1, st0, hA4, hA5, hA3]
        have hBndBSb : 8 * (n_r + totalPal + bsSteps + 2 ^ b + 2) < 2 ^ w := by
          have h1 : 2 ^ b ≤ 2 ^ B := two_pow_le_of_le (by omega)
          exact lt_of_le_of_lt (by omega) hBndBS0'
        rcases eval_lubyColorBitRoundProg (w := w) (n_r := n_r) (m_r := m_r) (t := t) (S := S)
            (b := b) (bsSteps := bsSteps) (totalPal := totalPal) (colorBound := colorBound)
            (s := scB) hw htpos hSpos hBndBSb hBndBP hBndW hBndH hBndP hBndC
            hscB_e.1 hscB_e.2.1 hscB_e.2.2.1 hscB_e.2.2.2.1 hscB_e.2.2.2.2.1 hscB_e.2.2.2.2.2.1
            hscB_e.2.2.2.2.2.2
            (fun r hr hA ↦ by
              have hL : AllocUnder st.scope st.nextArr (scB.arrEnv r) := AllocUnder.of_child hA
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hscB_a.1, hSc] at hL; exact hNA46 4 (by decide) _ hNx hL
              · rw [hscB_a.2.1, hSc] at hL; exact hNA46 5 (by decide) _ hNx hL
              · rw [hscB_a.2.2.1, hSc] at hL
                exact hFresh 3 (by decide) (AllocUnder.mono (by omega) hL)
              · rw [hscB_a.2.2.2.1] at hL; exact hNA79 7 (by decide) hL
              · rw [hscB_a.2.2.2.2.1] at hL; exact hNA79 8 (by decide) hL
              · rw [hscB_a.2.2.2.2.2] at hL; exact hNA79 9 (by decide) hL)
            (fun e he ↦ by
              rw [hscB_a.1, hscB_a.2.1]
              change st.mem (s10.arrEnv 4) e < n_r ∧ st.mem (s10.arrEnv 5) e < n_r ∧
                st.mem (s10.arrEnv 4) e ≠ st.mem (s10.arrEnv 5) e
              rw [hPres1 4 (by decide), hPres1 5 (by decide)]
              have hEd := hs10Edge e he; exact ⟨hEd.1, hEd.2.1, ne_of_lt hEd.2.2⟩)
            (fun v hv ↦ by
              have hs := hSlSt v hv
              have hOffLe : s.mem (s.arrEnv 2) (v + 1) ≤ totalPal :=
                hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt hv) (le_refl n_r)
              have hDegLt : H.degree ⟨v, hv⟩ + 1 < 2 ^ bsSteps := by
                have h1 : H.degree ⟨v, hv⟩ < n_r := by simpa using H.degree_lt_card_verts ⟨v, hv⟩
                have h2 : n_r + 2 ≤ 2 ^ bsSteps := Nat.le_pow_clog (by omega) (n_r + 2)
                omega
              have hOffS := hPal.off_succ ⟨v, hv⟩; dsimp only at hOffS
              rw [hscB_a.2.2.2.1, hscB_a.2.2.2.2.1]
              change st.mem (st.arrEnv 7) v < st.mem (st.arrEnv 8) v ∧
                st.mem (st.arrEnv 8) v ≤ totalPal ∧
                st.mem (st.arrEnv 8) v - st.mem (st.arrEnv 7) v < 2 ^ bsSteps
              exact ⟨hs.2.1, le_trans hs.2.2.1 hOffLe, by omega⟩)
            (fun i hi ↦ by
              rw [hscB_a.2.2.1]; change st.mem (s.arrEnv 3) i < colorBound
              rw [hPres0 _ i (hFresh 3 (by decide))]
              have hEx : ∃ v : Fin n_r,
                  s.mem (s.arrEnv 2) v.1 ≤ i ∧ i < s.mem (s.arrEnv 2) (v.1 + 1) := by
                have hInd : ∀ q ≤ n_r, i < s.mem (s.arrEnv 2) q →
                    ∃ v : Fin n_r, v.1 < q ∧ s.mem (s.arrEnv 2) v.1 ≤ i ∧
                      i < s.mem (s.arrEnv 2) (v.1 + 1) := by
                  intro q hq hiq
                  induction q with
                  | zero => rw [hPal.off_zero] at hiq; omega
                  | succ r ih =>
                    by_cases hlt : i < s.mem (s.arrEnv 2) r
                    · rcases ih (by omega) hlt with ⟨v, hvr, a, b⟩; exact ⟨v, by omega, a, b⟩
                    · exact ⟨⟨r, by omega⟩, Nat.lt_succ_self r, by dsimp only; omega, hiq⟩
                rcases hInd n_r (le_refl n_r) (hEndPal.symm ▸ hi) with ⟨v, _, a, b⟩
                exact ⟨v, a, b⟩
              rcases hEx with ⟨v, hv1, hv2⟩
              exact hPal.color_lt v i hv1 hv2)
            (fun v hv i j h1 h2 h3 ↦ by
              rw [hscB_a.2.2.1]; change st.mem (s.arrEnv 3) i < st.mem (s.arrEnv 3) j
              rw [hPres0 _ i (hFresh 3 (by decide)), hPres0 _ j (hFresh 3 (by decide))]
              have hs := hSlSt v hv
              exact hPal.strict_inc ⟨v, hv⟩ i j (le_trans hs.1 h1) h2 (lt_of_lt_of_le h3 hs.2.2.1))
            (fun v hv ↦ by
              have hs := hSlSt v hv
              refine ⟨hs.2.2.2.1, fun i h1 h2 ↦ ?_⟩
              rw [hscB_a.2.2.1]; change st.mem (s.arrEnv 3) i / 2 ^ (b + 1) = _
              rw [hPres0 _ i (hFresh 3 (by decide)), show b + 1 = B - k by omega]
              exact hs.2.2.2.2 i h1 h2) with
          ⟨sbB, WB, DB, _, _, hEbB, _, _, hsbBA, hsbBPres, hSlNew, hPotNew, hWB, hDB⟩
        have hCallB := Eval.call (mode := .crew) (w := w)
          (argExprs := [.reg 0, .reg 2, .reg 6, .reg 7, .reg 8, .reg 9, .reg 5])
          (arrArgs := [4, 5, 3, 7, 8, 9]) (retRegs := []) (retArrs := [7, 8, 9])
          (body := lubyColorBitRoundProg) (s := st1)
          (fun e he ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact WExpr.fits_reg (by
                simp only [st1, PRAMState.setReg_env,
                    Function.update_of_ne (by decide : (0 : ℕ) ≠ 9), hst0E.1]
                exact hNrLt)
            · exact WExpr.fits_reg (by
                simp only [st1, PRAMState.setReg_env,
                    Function.update_of_ne (by decide : (2 : ℕ) ≠ 9), hst0E.2.1]
                exact hMrLt)
            · exact WExpr.fits_reg (by
                simp only [st1, PRAMState.setReg_env,
                    Function.update_of_ne (by decide : (6 : ℕ) ≠ 9), hst0E.2.2.2.2.1]
                exact hTLt)
            · exact WExpr.fits_reg (by
                simp only [st1, PRAMState.setReg_env,
                    Function.update_of_ne (by decide : (7 : ℕ) ≠ 9), hst0E.2.2.2.2.2.1]
                exact h2tLt)
            · exact WExpr.fits_reg (by
                simp only [st1, PRAMState.setReg_env,
                    Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), hst0E.2.2.2.2.2.2.1]
                exact hSLt)
            · exact WExpr.fits_reg (by
                simp only [st1, PRAMState.setReg_env, Function.update_self]
                exact h2bLt)
            · exact WExpr.fits_reg (by
                simp only [st1, PRAMState.setReg_env,
                    Function.update_of_ne (by decide : (5 : ℕ) ≠ 9), hst0E.2.2.2.1]
                exact hbsLt))
          hEbB
        set st2 : PRAMState :=
          { st1 with
            mem := sbB.mem
            env := writeRegs st1.env [] ((List.range 0).map sbB.env)
            arrEnv := writeRegs st1.arrEnv [7, 8, 9] ((List.range 3).map sbB.arrEnv)
            nextArr := st1.nextArr + 1 }
        have hst2Pres : ∀ aid j, ¬ AllocUnder st.scope st.nextArr aid →
            st2.mem aid j = st.mem aid j := fun aid j hNA ↦
          hsbBPres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
        have hst2A : st2.arrEnv 7 = sbB.arrEnv 0 ∧ st2.arrEnv 8 = sbB.arrEnv 1 ∧
            st2.arrEnv 9 = sbB.arrEnv 2 := by
          refine ⟨?_, ?_, ?_⟩ <;> simp [st2, List.range_succ]
        refine ⟨lt_trans hkB hBLt, st2, _, _, _, _, Eval.seq hEd1 hCallB,
          ⟨hkB, hSc, by change s.nextArr + 7 ≤ st.nextArr + 1; omega,
            by simp [st2, st1, hst0E.1],
            by simp [st2, st1, hst0E.2.1],
            by simp [st2, st1, hst0E.2.2.1],
            by simp [st2, st1, hst0E.2.2.2.1],
            by simp [st2, st1, hst0E.2.2.2.2.1],
            by simp [st2, st1, hst0E.2.2.2.2.2.1],
            by simp [st2, st1, hst0E.2.2.2.2.2.2.1],
            by simp [st2, st1, b],
            by simp [st2, List.range_succ, st1, st0, hA0],
            by simp [st2, List.range_succ, st1, st0, hA1],
            by simp [st2, List.range_succ, st1, st0, hA2],
            by simp [st2, List.range_succ, st1, st0, hA3],
            by simp [st2, List.range_succ, st1, st0, hA4],
            by simp [st2, List.range_succ, st1, st0, hA5],
            by simp [st2, List.range_succ, st1, st0, hA6],
            fun r hr ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · rw [hst2A.1]; exact not_allocUnder_succ_of_child (hsbBA 0 (by decide))
              · rw [hst2A.2.1]; exact not_allocUnder_succ_of_child (hsbBA 1 (by decide))
              · rw [hst2A.2.2]; exact not_allocUnder_succ_of_child (hsbBA 2 (by decide)),
            fun aid j hNA ↦ (hst2Pres aid j fun hA ↦ by
              rw [hSc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans (hPres0 aid j hNA),
            fun r hr j ↦ (hst2Pres _ j (by
              rw [hSc]; exact hNA46 r hr _ hNx)).trans (hPres1 r hr j),
            fun v hv ↦ by
              have hsn := hSlNew v hv; have hso := hSlSt v hv
              rw [hst2A.1, hst2A.2.1, hst2A.2.2]
              change s.mem (s.arrEnv 2) v ≤ sbB.mem (sbB.arrEnv 0) v ∧ _
              have hLoLe : s.mem (s.arrEnv 2) v ≤ sbB.mem (sbB.arrEnv 0) v := le_trans hso.1 hsn.1
              have hHiLe : sbB.mem (sbB.arrEnv 1) v ≤ s.mem (s.arrEnv 2) (v + 1) :=
                le_trans hsn.2.2.1 hso.2.2.1
              have hPrefEq : ∀ i, sbB.mem (sbB.arrEnv 0) v ≤ i → i < sbB.mem (sbB.arrEnv 1) v →
                  s.mem (s.arrEnv 3) i / 2 ^ b = sbB.mem (sbB.arrEnv 2) v := fun i h1 h2 ↦ by
                have hEq := hsn.2.2.2 i h1 h2
                rw [hscB_a.2.2.1] at hEq
                change st.mem (s.arrEnv 3) i / 2 ^ b = _ at hEq
                rwa [hPres0 _ i (hFresh 3 (by decide))] at hEq
              have hPrefLt : sbB.mem (sbB.arrEnv 2) v < colorBound := by
                have hEq0 := hPrefEq (sbB.mem (sbB.arrEnv 0) v) (le_refl _) hsn.2.1
                have hcLt := hPal.color_lt ⟨v, hv⟩ (sbB.mem (sbB.arrEnv 0) v) hLoLe
                  (lt_of_lt_of_le hsn.2.1 hHiLe)
                rw [← hEq0]
                exact lt_of_le_of_lt (Nat.div_le_self _ _) hcLt
              exact ⟨hLoLe, hsn.2.1, hHiLe, hPrefLt, hPrefEq⟩,
            by
              rw [hst2A.1, hst2A.2.1, hst2A.2.2]
              have hEqE : ∀ e : Fin m_r,
                  scB.mem (scB.arrEnv 0) e.1 = edgeU_orig e.1 ∧
                  scB.mem (scB.arrEnv 1) e.1 = edgeV_orig e.1 := fun e ↦ by
                rw [hscB_a.1, hscB_a.2.1]
                exact ⟨hPres1 4 (by decide) e.1, hPres1 5 (by decide) e.1⟩
              simp only [fun e ↦ (hEqE e).1, fun e ↦ (hEqE e).2, hscB_a.2.2.2.1,
                hscB_a.2.2.2.2.1, hscB_a.2.2.2.2.2] at hPotNew
              have hMemScB : scB.mem = st.mem := rfl
              rw [hMemScB] at hPotNew
              have hDr : drift = (3 : ℝ) * m_r / (2 ^ t : ℝ) +
                  ((t + 1 : ℕ) : ℝ) * m_r / (S : ℝ) := rfl
              change ∑ e : Fin m_r, sliceEdgePot (sbB.mem (sbB.arrEnv 0)) (sbB.mem (sbB.arrEnv 1))
                (sbB.mem (sbB.arrEnv 2)) (edgeU_orig e.1) (edgeV_orig e.1) ≤ _
              push_cast; linarith⟩,
          by simp only [WExpr.cost_reg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
             have hPos : 1 ≤ (t + bsSteps + 2) * (n_r + m_r + 2) :=
               Nat.mul_pos (by omega) (by omega)
             have h3500 : 3500 * (t + bsSteps + 2) * (n_r + m_r + 2) =
                 3500 * ((t + bsSteps + 2) * (n_r + m_r + 2)) := by ring
             have h3550 : 3550 * (t + bsSteps + 2) * (n_r + m_r + 2) =
                 3550 * ((t + bsSteps + 2) * (n_r + m_r + 2)) := by ring
             omega,
          by simp only [DroundBit, WExpr.cost_reg, List.map_cons, List.map_nil, List.foldr_cons,
              List.foldr_nil]; omega,
          fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩) with
    ⟨s11, W11, D11, _, _, hE11, hInv11, hW11, hD11, _, _⟩
  have hCnt11 : (WExpr.reg 3).eval w s10.mem s10.arrEnv s10.env = B := hs10E3
  rw [hCnt11] at hInv11 hW11 hD11
  rcases hInv11 with ⟨_, hs11Sc, hs11Nx, hs11E0, _, _, _, _, _, _, _,
    hs11A0, hs11A1, hs11A2, hs11A3, _, _, hs11A6, _, hs11Pres0, hs11Pres1, hs11Sl, hs11Pot⟩
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at hs11Sl
  have hs11Singleton : ∀ v < n_r,
      s11.mem (s11.arrEnv 8) v = s11.mem (s11.arrEnv 7) v + 1 ∧
      s.mem (s.arrEnv 3) (s11.mem (s11.arrEnv 7) v) = s11.mem (s11.arrEnv 9) v := fun v hv ↦ by
    have hs := hs11Sl v hv
    have h0 := hs.2.2.2.2 (s11.mem (s11.arrEnv 7) v) (le_refl _) hs.2.1
    refine ⟨?_, h0⟩
    by_contra hne
    have hgt : s11.mem (s11.arrEnv 7) v + 1 < s11.mem (s11.arrEnv 8) v := by omega
    have h1 := hs.2.2.2.2 (s11.mem (s11.arrEnv 7) v + 1) (by omega) hgt
    have hInc := hPal.strict_inc ⟨v, hv⟩ (s11.mem (s11.arrEnv 7) v)
      (s11.mem (s11.arrEnv 7) v + 1) hs.1 (by omega) (lt_of_lt_of_le hgt hs.2.2.1)
    omega
  refine ⟨s11, W11, D11, _, _, hE11, hs11Sc, hs11Nx, hs11E0, hs11A0, hs11A1, hs11A2, hs11A3,
    hs11A6, hs11Pres0, hs11Pres1 6 (by decide),
    fun v hv ↦ ⟨(hs11Sl v hv).1, (hs11Sl v hv).2.1, (hs11Sl v hv).2.2.1,
      (hs11Singleton v hv).1, (hs11Singleton v hv).2⟩,
    hs11Pot, ?_, ?_⟩
  · have hSumW11 : ∑ _i ∈ Finset.range B, (3550 * (t + bsSteps + 2) * (n_r + m_r + 2)) =
        B * (3550 * (t + bsSteps + 2) * (n_r + m_r + 2)) := by simp
    rw [hSumW11] at hW11; simp at hW11; omega
  · have hSumD11 : ∑ _i ∈ Finset.range B, DroundBit = B * DroundBit := by simp
    rw [hSumD11] at hD11; simp only [DroundBit, WExpr.cost_reg] at hD11; omega

private theorem lubyRound_drift_le {n_r m_r B t S : ℕ}
    (hmLe : m_r ≤ n_r * n_r)
    (htGe : 64 * (n_r + 1) * (B + 1) ≤ 2 ^ t)
    (hSEqN : S = 32 * (n_r + 1) * (B + 1) * (t + 1)) :
    (B : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ) + ((t + 1 : ℕ) : ℝ) * m_r / (S : ℝ)) ≤
      (5 : ℝ) / 64 * (n_r : ℝ) := by
  have h2tGe : (64 * (n_r + 1) * (B + 1) : ℝ) ≤ (2 ^ t : ℝ) := by exact_mod_cast htGe
  have hmR : (m_r : ℝ) ≤ (n_r : ℝ) * (n_r : ℝ) := by exact_mod_cast hmLe
  have ht1Pos : (0 : ℝ) < (t + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have h2tPosR : (0 : ℝ) < (2 ^ t : ℝ) := by positivity
  have hSpos : 1 ≤ S := by rw [hSEqN]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega)
    (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hSPosR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hSpos
  have hBm : (B : ℝ) * m_r ≤ ((B + 1 : ℕ) : ℝ) * ((n_r : ℝ) * ((n_r + 1 : ℕ) : ℝ)) := by
    have hB1 : (B : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hn1 : (n_r : ℝ) ≤ ((n_r + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hm1 : (m_r : ℝ) ≤ (n_r : ℝ) * ((n_r + 1 : ℕ) : ℝ) :=
      le_trans hmR (mul_le_mul_of_nonneg_left hn1 (Nat.cast_nonneg _))
    exact mul_le_mul hB1 hm1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hTerm1 : (B : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ)) ≤ (3 : ℝ) / 64 * (n_r : ℝ) := by
    rw [show (B : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ)) = (3 : ℝ) * ((B : ℝ) * m_r) / (2 ^ t : ℝ) by
      ring, div_le_iff₀ h2tPosR]
    calc (3 : ℝ) * ((B : ℝ) * m_r)
        ≤ (3 : ℝ) * (((B + 1 : ℕ) : ℝ) * ((n_r : ℝ) * ((n_r + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hBm (by norm_num)
      _ = (3 : ℝ) / 64 * (n_r : ℝ) * (64 * ((n_r + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (3 : ℝ) / 64 * (n_r : ℝ) * (2 ^ t : ℝ) :=
          mul_le_mul_of_nonneg_left (by push_cast at h2tGe ⊢; exact h2tGe) (by positivity)
  have hTerm2 : (B : ℝ) * (((t + 1 : ℕ) : ℝ) * m_r / (S : ℝ)) ≤ (1 : ℝ) / 32 * (n_r : ℝ) := by
    rw [show (B : ℝ) * (((t + 1 : ℕ) : ℝ) * m_r / (S : ℝ)) =
        ((B : ℝ) * m_r) * ((t + 1 : ℕ) : ℝ) / (S : ℝ) by ring, div_le_iff₀ hSPosR]
    have hSEq : (S : ℝ) = 32 * ((n_r + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) := by
      rw [hSEqN]; push_cast; ring
    rw [hSEq]
    calc ((B : ℝ) * m_r) * ((t + 1 : ℕ) : ℝ)
        ≤ (((B + 1 : ℕ) : ℝ) * ((n_r : ℝ) * ((n_r + 1 : ℕ) : ℝ))) * ((t + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hBm (le_of_lt ht1Pos)
      _ = (1 : ℝ) / 32 * (n_r : ℝ) *
          (32 * ((n_r + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)) := by ring
  calc (B : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ) + ((t + 1 : ℕ) : ℝ) * m_r / (S : ℝ))
      = (B : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ)) +
        (B : ℝ) * (((t + 1 : ℕ) : ℝ) * m_r / (S : ℝ)) := by ring
    _ ≤ (3 : ℝ) / 64 * (n_r : ℝ) + (1 : ℝ) / 32 * (n_r : ℝ) := add_le_add hTerm1 hTerm2
    _ = (5 : ℝ) / 64 * (n_r : ℝ) := by ring

private theorem eval_lubyColorRoundFinishProg {w n_r colorBound : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s s10 s11 : PRAMState}
    (hw : 4 ≤ w) (hnr : 1 ≤ n_r)
    (hWord : 12000000 * (n_r + colorBound + 2) ^ 7 < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hPal : SortedPalette H w colorBound s.mem (s.arrEnv 2) (s.arrEnv 3))
    (hs10Alloc6 : AllocUnder s.scope s.nextArr (s10.arrEnv 6) ∧
      ¬ AllocUnder s.scope (s.nextArr + 7) (s10.arrEnv 6))
    (hs10Own : ∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s10.mem (s10.arrEnv 6) j = v.1)
    (hs10Edge : ∀ e < H.edgeFinset.card,
      s10.mem (s10.arrEnv 4) e < n_r ∧ s10.mem (s10.arrEnv 5) e < n_r ∧
      s10.mem (s10.arrEnv 4) e < s10.mem (s10.arrEnv 5) e)
    (hs10SumN : ∀ f : Fin n_r → Fin n_r → ℕ,
      ∑ e : Fin H.edgeFinset.card,
        (if h : s10.mem (s10.arrEnv 4) e.1 < n_r ∧ s10.mem (s10.arrEnv 5) e.1 < n_r then
          f ⟨s10.mem (s10.arrEnv 4) e.1, h.1⟩ ⟨s10.mem (s10.arrEnv 5) e.1, h.2⟩ else 0) =
      ∑ u : Fin n_r, ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v),
        f u v)
    (hs11Sc : s11.scope = s.scope) (hs11Nx : s.nextArr + 7 ≤ s11.nextArr)
    (hs11E0 : s11.env 0 = n_r)
    (hs11A0 : s11.arrEnv 0 = s.arrEnv 0) (hs11A1 : s11.arrEnv 1 = s.arrEnv 1)
    (hs11A3 : s11.arrEnv 3 = s.arrEnv 3) (hs11A6 : s11.arrEnv 6 = s10.arrEnv 6)
    (hs11Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s11.mem aid j = s.mem aid j)
    (hs11OwnEq : ∀ j, s11.mem (s10.arrEnv 6) j = s10.mem (s10.arrEnv 6) j)
    (hs11Sl : ∀ v < n_r,
      s.mem (s.arrEnv 2) v ≤ s11.mem (s11.arrEnv 7) v ∧
      s11.mem (s11.arrEnv 7) v < s11.mem (s11.arrEnv 8) v ∧
      s11.mem (s11.arrEnv 8) v ≤ s.mem (s.arrEnv 2) (v + 1) ∧
      s11.mem (s11.arrEnv 8) v = s11.mem (s11.arrEnv 7) v + 1 ∧
      s.mem (s.arrEnv 3) (s11.mem (s11.arrEnv 7) v) = s11.mem (s11.arrEnv 9) v)
    (hs11Pot :
      let m_r := H.edgeFinset.card
      let B := Nat.clog 2 (colorBound + 1)
      let t := Nat.clog 2 (64 * (n_r + 1) * (B + 1))
      let S := 32 * (n_r + 1) * (B + 1) * (t + 1)
      (∑ e : Fin m_r,
        sliceEdgePot (s11.mem (s11.arrEnv 7)) (s11.mem (s11.arrEnv 8)) (s11.mem (s11.arrEnv 9))
          (s10.mem (s10.arrEnv 4) e.1) (s10.mem (s10.arrEnv 5) e.1)) ≤
        (n_r : ℝ) / 2 + (B : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ) +
          ((t + 1 : ℕ) : ℝ) * m_r / (S : ℝ))) :
    let m_r := H.edgeFinset.card
    ∃ s19 W D R T,
      Eval .crew w lubyColorRoundFinishProg s11 s19 W D R T ∧
      s19.scope = s.scope ∧ s.nextArr < s19.nextArr ∧
      (∀ r ∈ [0, 1, 2], AllocUnder s.scope s.nextArr (s19.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s19.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s19.mem (s19.arrEnv 2) j = v.1) ∧
      (∀ v : Fin n_r,
        ∃ idx, s.mem (s.arrEnv 2) v.1 ≤ idx ∧ idx < s.mem (s.arrEnv 2) (v.1 + 1) ∧
          s19.mem (s19.arrEnv 0) v.1 = s.mem (s.arrEnv 3) idx) ∧
      (∀ v < n_r, s19.mem (s19.arrEnv 1) v ≤ 1) ∧
      (∀ u v : Fin n_r, H.Adj u v →
        s19.mem (s19.arrEnv 1) u.1 = 0 → s19.mem (s19.arrEnv 1) v.1 = 0 →
        s19.mem (s19.arrEnv 0) u.1 ≠ s19.mem (s19.arrEnv 0) v.1) ∧
      8 * (Finset.univ.filter fun v : Fin n_r ↦ s19.mem (s19.arrEnv 1) v.1 = 1).card ≤ 5 * n_r ∧
      W ≤ 450 * (n_r + 2 * m_r + 2) + 50 ∧
      D ≤ 160 * (Nat.clog 2 (2 * m_r) + 1) + 50 := by
  intro m_r
  set B := Nat.clog 2 (colorBound + 1)
  set t := Nat.clog 2 (64 * (n_r + 1) * (B + 1))
  set S := 32 * (n_r + 1) * (B + 1) * (t + 1)
  set totalPal := n_r + 2 * m_r
  have h2mLe : 2 * m_r ≤ n_r * n_r := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
    calc ∑ v : Fin n_r, H.degree v ≤ ∑ _v : Fin n_r, n_r :=
          Finset.sum_le_sum fun v _ ↦ le_of_lt (by simpa using H.degree_lt_card_verts v)
      _ = n_r * n_r := by simp
  have hCBpos : 1 ≤ colorBound := by
    have h0 := hPal.off_succ ⟨0, by omega⟩; dsimp only at h0
    have hc := hPal.color_lt ⟨0, by omega⟩ (s.mem (s.arrEnv 2) 0)
      (by dsimp only; exact le_refl _) (by dsimp only; omega)
    omega
  have hPrms := lubyRound_param_bounds hCBpos h2mLe hWord
  rcases hPrms with ⟨_, _, hSpos, _, _, _, hBndBP, _, _, _, hBndC⟩
  have hEndCSR : s.mem (s.arrEnv 0) n_r = 2 * m_r := hCSR.off_end_eq_two_mul_edges
  have hEndPal : s.mem (s.arrEnv 2) n_r = totalPal := hPal.off_end
  have hBndBP' : 16 * (n_r + m_r + 2) < 2 ^ w := hBndBP
  have hBndC' : 4 * (colorBound + totalPal + S + t + 2) < 2 ^ w := hBndC
  have hTotalPalLt : totalPal < 2 ^ w :=
    lt_of_le_of_lt (by omega : totalPal ≤ 4 * (colorBound + totalPal + S + t + 2)) hBndC'
  have h2mLt : 2 * m_r < 2 ^ w := lt_of_le_of_lt (by omega : 2 * m_r ≤ totalPal) hTotalPalLt
  have hColorLt : colorBound < 2 ^ w :=
    lt_of_le_of_lt (by omega : colorBound ≤ 4 * (colorBound + totalPal + S + t + 2)) hBndC'
  have hNrLt : n_r < 2 ^ w := lt_of_le_of_lt (by omega : n_r ≤ 16 * (n_r + m_r + 2)) hBndBP'
  have hBnd16_2m : 16 * (2 * m_r + 2) < 2 ^ w := by
    have h4 : n_r + 2 * m_r + 2 ≤ (n_r + colorBound + 2) ^ 2 := by
      have hSq : (n_r + colorBound + 2) ^ 2 = n_r * n_r + 2 * n_r * (colorBound + 2) +
          (colorBound + 2) ^ 2 := by ring
      have hC2 : 4 ≤ (colorBound + 2) ^ 2 :=
        le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega : 2 ≤ colorBound + 2) 2)
      have hN2 : n_r ≤ 2 * n_r * (colorBound + 2) := by
        calc n_r = n_r * 1 := (mul_one n_r).symm
          _ ≤ n_r * (2 * (colorBound + 2)) := Nat.mul_le_mul_left n_r (by omega)
          _ = 2 * n_r * (colorBound + 2) := by ring
      omega
    have h5 : (n_r + colorBound + 2) ^ 2 ≤ (n_r + colorBound + 2) ^ 7 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h6 : 16 * (2 * m_r + 2) ≤ 12000000 * (n_r + colorBound + 2) ^ 7 :=
      Nat.mul_le_mul (by omega) (le_trans (by omega) (le_trans h4 h5))
    exact lt_of_le_of_lt h6 hWord
  have hNA6 : ∀ stNx, s.nextArr + 7 ≤ stNx → ¬ AllocUnder s.scope stNx (s10.arrEnv 6) :=
    fun stNx hle hA ↦ hs10Alloc6.2 (AllocUnder.mono hle hA)
  let colF : ℕ → ℕ := fun v ↦ s.mem (s.arrEnv 3) (s11.mem (s11.arrEnv 7) v)
  have hColLt : ∀ v < n_r, colF v < colorBound := fun v hv ↦ by
    have hs := hs11Sl v hv
    exact hPal.color_lt ⟨v, hv⟩ _ hs.1 (lt_of_lt_of_le hs.2.1 hs.2.2.1)
  -- Step 12: `allocFill 10` for `col`
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 10) (var := 15)
      (countExpr := .reg 0) (valExpr := .load 3 (.load 7 (.reg 15))) (s := s11)
      (WExpr.fits_reg (by rw [hs11E0]; exact hNrLt))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs11E0] using hv
        have hs := hs11Sl v hvn
        have hOffLe : s.mem (s.arrEnv 2) (v + 1) ≤ totalPal :=
          hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt hvn) (le_refl n_r)
        have hL7 : (WExpr.load 7 (.reg 15)).Fits w s11.mem s11.arrEnv
            (Function.update s11.env 15 v) :=
          WExpr.fits_load
            (WExpr.fits_reg (by simp only [Function.update_self]; exact lt_trans hvn hNrLt))
            (by simp only [WExpr.eval_reg, Function.update_self]
                exact lt_of_le_of_lt (le_trans (le_of_lt hs.2.1) (le_trans hs.2.2.1 hOffLe))
                  hTotalPalLt)
        exact ⟨lt_trans hvn hNrLt, WExpr.fits_load hL7 (by
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs11A3,
              hs11Pres0 _ _ (hFresh 3 (by decide))]
          exact lt_trans (hColLt v hvn) hColorLt)⟩) with
    ⟨s12, hE12, hs12Sc, hs12Nx, hs12A10, hs12AOth, hs12E, hs12W, hs12O, _, _⟩
  have hs12Pres11 : ∀ aid j, ¬ AllocUnder s11.scope s11.nextArr aid →
      s12.mem aid j = s11.mem aid j :=
    fun aid j hNA ↦ hs12O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs12Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s12.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs12Pres11 aid j fun hA ↦ by
        rw [hs11Sc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs11Pres0 aid j hNA)
  have hs12Col : ∀ v < n_r, s12.mem (s12.arrEnv 10) v = colF v := fun v hv ↦ by
    rw [hs12A10, hs12W v (by simpa [hs11E0] using hv)]
    simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs11A3,
        hs11Pres0 _ _ (hFresh 3 (by decide)), colF]
  have hs12A0 : s12.arrEnv 0 = s.arrEnv 0 := (hs12AOth 0 (by omega)).trans hs11A0
  have hs12A1 : s12.arrEnv 1 = s.arrEnv 1 := (hs12AOth 1 (by omega)).trans hs11A1
  have hs12A6 : s12.arrEnv 6 = s10.arrEnv 6 := (hs12AOth 6 (by omega)).trans hs11A6
  have hs12Own : ∀ j, s12.mem (s12.arrEnv 6) j = s10.mem (s10.arrEnv 6) j := fun j ↦ by
    rw [hs12A6, hs12Pres11 _ j (by rw [hs11Sc]; exact hNA6 _ hs11Nx)]
    exact hs11OwnEq j
  -- Steps 13–14: `reg 11 := 2 * m_r`, `allocFill 11` for `badFlag`
  let s13 := s12.setReg 11 (2 * m_r)
  have hE13 : Eval .crew w (.setReg 11 (.load 0 (.reg 0))) s12 s13 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [hs12E, hs11E0]; exact hNrLt))
        (by simp only [WExpr.eval_reg, hs12E, hs11E0, hs12A0, hs12Pres0 _ _ (hFresh 0 (by decide)),
            hEndCSR]; exact h2mLt))
      (by simp [hs12E, hs11E0, hs12A0, hs12Pres0 _ _ (hFresh 0 (by decide)), hEndCSR])
      (by funext q; rfl)
  let badFlagF : ℕ → ℕ := fun j ↦
    let u := s10.mem (s10.arrEnv 6) j
    let v := s.mem (s.arrEnv 1) j
    if u < v then if colF u = colF v then 1 else 0 else 0
  have hOwnLt2m : ∀ j < 2 * m_r, s10.mem (s10.arrEnv 6) j < n_r ∧ s.mem (s.arrEnv 1) j < n_r :=
    fun j hj ↦ by
      rcases (hCSR.existsUnique_owner (hEndCSR.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
      exact ⟨by rw [hs10Own v j hv1 hv2]; exact v.isLt, (hCSR.adj_mem v j hv1 hv2).1⟩
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 11) (var := 15)
      (countExpr := .reg 11)
      (valExpr := .ite (.lt (.load 6 (.reg 15)) (.load 1 (.reg 15)))
        (.eq (.load 10 (.load 6 (.reg 15))) (.load 10 (.load 1 (.reg 15)))) (.const 0)) (s := s13)
      (WExpr.fits_reg (by
        simp only [s13, PRAMState.setReg_env, Function.update_self]; exact h2mLt))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [s13] using hj
        have hlt := hOwnLt2m j hjm
        have hL6 : (WExpr.load 6 (.reg 15)).Fits w s13.mem s13.arrEnv
            (Function.update s13.env 15 j) :=
          WExpr.fits_load
            (WExpr.fits_reg (by simp only [Function.update_self]; exact lt_trans hjm h2mLt))
            (by simp only [WExpr.eval_reg, Function.update_self]
                change s12.mem (s12.arrEnv 6) j < 2 ^ w
                rw [hs12Own]; exact lt_trans hlt.1 hNrLt)
        have hL1 : (WExpr.load 1 (.reg 15)).Fits w s13.mem s13.arrEnv
            (Function.update s13.env 15 j) :=
          WExpr.fits_load
            (WExpr.fits_reg (by simp only [Function.update_self]; exact lt_trans hjm h2mLt))
            (by simp only [WExpr.eval_reg, Function.update_self]
                change s12.mem (s12.arrEnv 1) j < 2 ^ w
                rw [hs12A1, hs12Pres0 _ j (hFresh 1 (by decide))]; exact lt_trans hlt.2 hNrLt)
        exact ⟨lt_trans hjm h2mLt, WExpr.fits_ite (WExpr.fits_lt (by omega) hL6 hL1)
          (fun _ ↦ WExpr.fits_eq (by omega)
            (WExpr.fits_load hL6 (by
              simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self]
              change s12.mem (s12.arrEnv 10) (s12.mem (s12.arrEnv 6) j) < 2 ^ w
              rw [hs12Own, hs12Col _ hlt.1]; exact lt_trans (hColLt _ hlt.1) hColorLt))
            (WExpr.fits_load hL1 (by
              simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self]
              change s12.mem (s12.arrEnv 10) (s12.mem (s12.arrEnv 1) j) < 2 ^ w
              rw [hs12A1, hs12Pres0 _ j (hFresh 1 (by decide)), hs12Col _ hlt.2]
              exact lt_trans (hColLt _ hlt.2) hColorLt)))
          (fun _ ↦ WExpr.fits_const (c := 0) (by omega))⟩) with
    ⟨s14, hE14, hs14Sc, hs14Nx, hs14A11, hs14AOth, hs14E, hs14W, hs14O, _, _⟩
  simp only [s13, PRAMState.setReg_mem, PRAMState.setReg_arrEnv, PRAMState.setReg_scope,
      PRAMState.setReg_nextArr] at hs14Sc hs14Nx hs14A11 hs14AOth hs14O
  have hs14Sc' : s14.scope = s.scope := hs14Sc.trans (hs12Sc.trans hs11Sc)
  have hs14Nx' : s14.nextArr = s11.nextArr + 2 := by omega
  have hs14Flag : ∀ j < 2 * m_r, s14.mem (s14.arrEnv 11) j = badFlagF j := fun j hj ↦ by
    have hlt := hOwnLt2m j hj
    rw [hs14A11]; change s14.mem (s13.nextArr :: s13.scope) j = _
    rw [hs14W j (by simpa [s13] using hj)]
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
        WordBinOp.eval_lt, WordBinOp.eval_eq, Function.update_self]
    change (if (if s12.mem (s12.arrEnv 6) j < s12.mem (s12.arrEnv 1) j then 1 else 0) ≠ 0 then
      if s12.mem (s12.arrEnv 10) (s12.mem (s12.arrEnv 6) j) =
          s12.mem (s12.arrEnv 10) (s12.mem (s12.arrEnv 1) j) then 1 else 0 else 0) = _
    simp only [hs12Own, hs12A1, hs12Pres0 _ j (hFresh 1 (by decide)),
      hs12Col _ hlt.1, hs12Col _ hlt.2]
    dsimp only [badFlagF]
    by_cases h1 : s10.mem (s10.arrEnv 6) j < s.mem (s.arrEnv 1) j <;> simp [h1]
  -- Step 15: `prefixSumProg` on `badFlag` → `arr 12 = badPref`
  let sc15 : PRAMState :=
    { mem := s14.mem
      env := fun i ↦ ([WExpr.reg 11].map (WExpr.eval w s14.mem s14.arrEnv s14.env)).getD i 0
      arrEnv := fun i ↦ s14.arrEnv ([11].getD i 0)
      scope := s14.nextArr :: s14.scope
      nextArr := 0 }
  have hsc15_0 : sc15.env 0 = 2 * m_r := by simp [sc15, hs14E, s13]
  have hSumBadLt : ∑ j ∈ Finset.range (2 * m_r), sc15.mem (sc15.arrEnv 0) j < 2 ^ w := by
    have hLe : ∑ j ∈ Finset.range (2 * m_r), sc15.mem (sc15.arrEnv 0) j ≤
        ∑ _j ∈ Finset.range (2 * m_r), 1 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      change s14.mem (s14.arrEnv 11) j ≤ 1
      rw [hs14Flag j (Finset.mem_range.mp hj)]
      dsimp only [badFlagF]; split_ifs <;> omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hLe
    exact lt_of_le_of_lt hLe h2mLt
  rcases eval_prefixSumProg (w := w) (s := sc15) hw
      (by rw [hsc15_0]
          exact lt_of_le_of_lt (by omega : 4 * (2 * m_r + 1) ≤ 16 * (2 * m_r + 2)) hBnd16_2m)
      (by rw [hsc15_0]; exact hSumBadLt) with
    ⟨sb15, W15, D15, _, _, hEb15, _, _, _, hTb15, _, _, hsb15Mem, hW15, hD15⟩
  have hCall15 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 11]) (arrArgs := [11])
    (retRegs := [12]) (retArrs := [12]) (body := prefixSumProg) (s := s14)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by
        simp only [hs14E, s13, PRAMState.setReg_env, Function.update_self]; exact h2mLt)) hEb15
  set s15 : PRAMState :=
    { s14 with
      mem := sb15.mem
      env := writeRegs s14.env [12] ((List.range 1).map sb15.env)
      arrEnv := writeRegs s14.arrEnv [12] ((List.range 1).map sb15.arrEnv)
      nextArr := s14.nextArr + 1 }
  have hs15Pres14 : ∀ aid j, ¬ AllocUnder s14.scope s14.nextArr aid →
      s15.mem aid j = s14.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb15 fun hT ↦
      hNA (AllocUnder.of_child (hTb15 aid j hT))
  have hs15Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s15.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs15Pres14 aid j fun hA ↦ by
        rw [hs14Sc'] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        ((hs14O aid j (AllocUnder.ne_of_not hNA (by
          rw [hs12Sc, hs11Sc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)))).trans
          (hs12Pres0 aid j hNA))
  have hs15E0 : s15.env 0 = n_r := by
    simp [s15, List.range_one, hs14E, s13, hs12E, hs11E0]
  have hs15A0 : s15.arrEnv 0 = s.arrEnv 0 := by
    simp [s15, List.range_one, hs14AOth 0 (by omega), hs12A0]
  have hs15A12 : s15.arrEnv 12 = sb15.arrEnv 0 := by simp [s15, List.range_one]
  have hs15Pref : ∀ i ≤ 2 * m_r,
      s15.mem (s15.arrEnv 12) i = ∑ j ∈ Finset.range i, badFlagF j := fun i hi ↦ by
    rw [hs15A12]; change sb15.mem (sb15.arrEnv 0) i = _
    rw [hsb15Mem i (by rw [hsc15_0]; exact hi)]
    exact Finset.sum_congr rfl fun j hj ↦ hs14Flag j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)
  have hs15PrefLt : ∀ i ≤ 2 * m_r, s15.mem (s15.arrEnv 12) i ≤ i := fun i hi ↦ by
    rw [hs15Pref i hi]
    calc _ ≤ ∑ _j ∈ Finset.range i, 1 := Finset.sum_le_sum fun j _ ↦ by
            dsimp only [badFlagF]; split_ifs <;> omega
      _ = i := by simp
  -- Step 16: `allocFill 13` for `drop`
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 13) (var := 15)
      (countExpr := .reg 0)
      (valExpr := .lt (.load 12 (.load 0 (.reg 15)))
        (.load 12 (.load 0 (.add (.reg 15) (.const 1))))) (s := s15)
      (WExpr.fits_reg (by rw [hs15E0]; exact hNrLt))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs15E0] using hv
        have ho1 : s.mem (s.arrEnv 0) v ≤ 2 * m_r :=
          hEndCSR ▸ hCSR.off_mono (le_of_lt hvn) (le_refl n_r)
        have ho2 : s.mem (s.arrEnv 0) (v + 1) ≤ 2 * m_r :=
          hEndCSR ▸ hCSR.off_mono (Nat.succ_le_of_lt hvn) (le_refl n_r)
        have hL0a : (WExpr.load 0 (.reg 15)).Fits w s15.mem s15.arrEnv
            (Function.update s15.env 15 v) :=
          WExpr.fits_load
            (WExpr.fits_reg (by simp only [Function.update_self]; exact lt_trans hvn hNrLt))
            (by simp only [WExpr.eval_reg, Function.update_self, hs15A0,
                hs15Pres0 _ v (hFresh 0 (by decide))]; exact lt_of_le_of_lt ho1 h2mLt)
        have hL0b : (WExpr.load 0 (.add (.reg 15) (.const 1))).Fits w s15.mem s15.arrEnv
            (Function.update s15.env 15 v) :=
          WExpr.fits_load
            (WExpr.fits_add
              (WExpr.fits_reg (by simp only [Function.update_self]; exact lt_trans hvn hNrLt))
              (WExpr.fits_const (c := 1) (by omega))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, Function.update_self]
                  exact lt_of_le_of_lt (by omega) hNrLt))
            (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                Function.update_self, hs15A0,
                hs15Pres0 _ _ (hFresh 0 (by decide))]; exact lt_of_le_of_lt ho2 h2mLt)
        exact ⟨lt_trans hvn hNrLt, WExpr.fits_lt (by omega)
          (WExpr.fits_load hL0a (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs15A0,
                hs15Pres0 _ _ (hFresh 0 (by decide))]
            exact lt_of_le_of_lt (le_trans (hs15PrefLt _ ho1) ho1) h2mLt))
          (WExpr.fits_load hL0b (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WordBinOp.eval_add, Function.update_self, hs15A0,
                hs15Pres0 _ _ (hFresh 0 (by decide))]
            exact lt_of_le_of_lt (le_trans (hs15PrefLt _ ho2) ho2) h2mLt))⟩) with
    ⟨s16, hE16, hs16Sc, hs16Nx, hs16A13, hs16AOth, _, hs16W, hs16O, _, _⟩
  let s17 := s16.setArr 0 (s16.arrEnv 10)
  have hE17 : Eval .crew w (.copyArrReg 0 10) s16 s17 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 10 s16
  let s18 := s17.setArr 1 (s17.arrEnv 13)
  have hE18 : Eval .crew w (.copyArrReg 1 13) s17 s18 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 1 13 s17
  let s19 := s18.setArr 2 (s18.arrEnv 6)
  have hE19 : Eval .crew w (.copyArrReg 2 6) s18 s19 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 2 6 s18
  have hs19A : s19.arrEnv 0 = s11.nextArr :: s.scope ∧
      s19.arrEnv 1 = s15.nextArr :: s.scope ∧ s19.arrEnv 2 = s10.arrEnv 6 := by
    refine ⟨?_, ?_, ?_⟩
    · change s16.arrEnv 10 = _
      rw [hs16AOth 10 (by omega)]
      simp only [s15, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
          List.map_nil, Function.update_of_ne (by decide : (10 : ℕ) ≠ 12), hs14AOth 10 (by omega),
          hs12A10, hs11Sc]
    · change s16.arrEnv 13 = _; rw [hs16A13]; exact congrArg (s15.nextArr :: ·) hs14Sc'
    · change s16.arrEnv 6 = _
      rw [hs16AOth 6 (by omega)]
      simp only [s15, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
          List.map_nil, Function.update_of_ne (by decide : (6 : ℕ) ≠ 12), hs14AOth 6 (by omega),
          hs12A6]
  have hs19Pres15 : ∀ aid j, ¬ AllocUnder s15.scope s15.nextArr aid →
      s19.mem aid j = s15.mem aid j := fun aid j hNA ↦
    hs16O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs19Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s19.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs19Pres15 aid j fun hA ↦ by
        change AllocUnder s14.scope (s14.nextArr + 1) aid at hA
        rw [hs14Sc'] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans (hs15Pres0 aid j hNA)
  have hs19Col : ∀ v < n_r, s19.mem (s19.arrEnv 0) v = colF v := fun v hv ↦ by
    rw [hs19A.1]
    rw [hs19Pres15 _ v (by
          change ¬ AllocUnder s14.scope (s14.nextArr + 1) _
          rw [hs14Sc', hs14Nx']; exact not_allocUnder_cons_of_lt (by omega)),
        hs15Pres14 _ v (by rw [hs14Sc', hs14Nx']; exact not_allocUnder_cons_of_lt (by omega)),
        hs14O _ v (AllocUnder.ne_of_not (by
          rw [hs12Sc, hs11Sc, hs12Nx]; exact not_allocUnder_cons_of_lt (by omega))
          (AllocUnder.self _ _)),
        ← hs11Sc, ← hs12A10]
    exact hs12Col v hv
  have hs19Own : ∀ v : Fin n_r, ∀ j,
      s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s19.mem (s19.arrEnv 2) j = v.1 := fun v j h1 h2 ↦ by
    rw [hs19A.2.2]
    rw [hs19Pres15 _ j (by
          change ¬ AllocUnder s14.scope (s14.nextArr + 1) _
          rw [hs14Sc']; exact hNA6 _ (by omega)),
        hs15Pres14 _ j (by rw [hs14Sc']; exact hNA6 _ (by omega)),
        hs14O _ j (AllocUnder.ne_of_not (by
          rw [hs12Sc, hs11Sc]; exact hNA6 _ (by omega))
          (AllocUnder.self _ _)),
        ← hs12A6, hs12Own]
    exact hs10Own v j h1 h2
  let dropB : Fin n_r → Bool := fun u ↦
    decide (∃ v : Fin n_r, u.1 < v.1 ∧ H.Adj u v ∧ colF u.1 = colF v.1)
  have hs19Drop : ∀ v : Fin n_r, s19.mem (s19.arrEnv 1) v.1 = if dropB v then 1 else 0 := fun v ↦ by
    rw [hs19A.2.1]; change s16.mem (s15.nextArr :: s.scope) v.1 = _
    rw [← hs14Sc', hs16W v.1 (by simp [hs15E0])]
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_lt, WordBinOp.eval_add, Function.update_self, hs15A0,
        hs15Pres0 _ _ (hFresh 0 (by decide))]
    have ho1 : s.mem (s.arrEnv 0) v.1 ≤ 2 * m_r :=
      hEndCSR ▸ hCSR.off_mono (le_of_lt v.isLt) (le_refl n_r)
    have ho2 : s.mem (s.arrEnv 0) (v.1 + 1) ≤ 2 * m_r :=
      hEndCSR ▸ hCSR.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n_r)
    rw [hs15Pref _ ho1, hs15Pref _ ho2]
    have hDiff : ∑ j ∈ Finset.range (s.mem (s.arrEnv 0) (v.1 + 1)), badFlagF j =
        ∑ j ∈ Finset.range (s.mem (s.arrEnv 0) v.1), badFlagF j +
        ∑ j ∈ Finset.Ico (s.mem (s.arrEnv 0) v.1) (s.mem (s.arrEnv 0) (v.1 + 1)), badFlagF j := by
      have hSub := hCSR.off_succ v
      have hU : Finset.range (s.mem (s.arrEnv 0) (v.1 + 1)) =
          Finset.range (s.mem (s.arrEnv 0) v.1) ∪
            Finset.Ico (s.mem (s.arrEnv 0) v.1) (s.mem (s.arrEnv 0) (v.1 + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hD : Disjoint (Finset.range (s.mem (s.arrEnv 0) v.1))
          (Finset.Ico (s.mem (s.arrEnv 0) v.1) (s.mem (s.arrEnv 0) (v.1 + 1))) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hU, Finset.sum_union hD]
    rw [hDiff]
    have hIff : (∑ j ∈ Finset.range (s.mem (s.arrEnv 0) v.1), badFlagF j <
          ∑ j ∈ Finset.range (s.mem (s.arrEnv 0) v.1), badFlagF j +
          ∑ j ∈ Finset.Ico (s.mem (s.arrEnv 0) v.1) (s.mem (s.arrEnv 0) (v.1 + 1)), badFlagF j) ↔
        dropB v = true := by
      simp only [Nat.lt_add_right_iff_pos, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _),
        dropB, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hjI, hjPos⟩
        rcases Finset.mem_Ico.mp hjI with ⟨hj1, hj2⟩
        have hOw := hs10Own v j hj1 hj2
        have hAdj := hCSR.adj_mem v j hj1 hj2
        dsimp only [badFlagF] at hjPos; rw [hOw] at hjPos
        split_ifs at hjPos with hlt hEq
        · exact ⟨⟨s.mem (s.arrEnv 1) j, hAdj.1⟩, hlt, hAdj.2, hEq⟩
        · omega
        · omega
      · rintro ⟨u, hvu, hadj, hEq⟩
        rcases hCSR.exists_pos_of_adj hadj with ⟨j, hj1, hj2, hjd⟩
        refine ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩, ?_⟩
        dsimp only [badFlagF]; rw [hs10Own v j hj1 hj2, hjd]
        simp [hvu, hEq]
    by_cases hd : dropB v = true
    · have hlt := hIff.mpr hd; simp [hd, hlt]
    · have hnl : ¬ _ := fun h ↦ hd (hIff.mp h)
      simp [Bool.eq_false_iff.mpr hd, hnl]
  -- Potential → `8 * |dropped| ≤ 5 * n_r`
  have hConf := luby_conflict_resolution_progress H (fun v : Fin n_r ↦ colF v.1)
  have hBadEdgesLe :
      8 * (∑ u : Fin n_r,
        (Finset.univ.filter fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v ∧ colF u.1 = colF v.1).card) ≤
      5 * n_r := by
    have hBadEqPot :
        ((∑ u : Fin n_r,
          (Finset.univ.filter fun v : Fin n_r ↦
            u.1 < v.1 ∧ H.Adj u v ∧ colF u.1 = colF v.1).card : ℕ) : ℝ) =
        ∑ e : Fin m_r,
          sliceEdgePot (s11.mem (s11.arrEnv 7)) (s11.mem (s11.arrEnv 8)) (s11.mem (s11.arrEnv 9))
            (s10.mem (s10.arrEnv 4) e.1) (s10.mem (s10.arrEnv 5) e.1) := by
      have hNat : ∑ u : Fin n_r,
          (Finset.univ.filter fun v : Fin n_r ↦
            u.1 < v.1 ∧ H.Adj u v ∧ colF u.1 = colF v.1).card =
          ∑ u : Fin n_r, ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v),
            if colF u.1 = colF v.1 then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.card_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h1 : u.1 < v.1 ∧ H.Adj u v <;> by_cases h2 : colF u.1 = colF v.1 <;> simp [h1, h2]
      rw [hNat, ← hs10SumN (fun u v ↦ if colF u.1 = colF v.1 then 1 else 0)]
      push_cast
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hEd := hs10Edge e.1 e.2
      have hSu := hs11Sl _ hEd.1; have hSv := hs11Sl _ hEd.2.1
      simp only [hEd.1, hEd.2.1, and_self, ↓reduceDIte]
      by_cases hc : colF (s10.mem (s10.arrEnv 4) e.1) = colF (s10.mem (s10.arrEnv 5) e.1)
      · have hpEq : s11.mem (s11.arrEnv 9) (s10.mem (s10.arrEnv 4) e.1) =
            s11.mem (s11.arrEnv 9) (s10.mem (s10.arrEnv 5) e.1) := by
          rw [← hSu.2.2.2.2, ← hSv.2.2.2.2]; exact hc
        rw [sliceEdgePot_of_eq hpEq, hSu.2.2.2.1, hSv.2.2.2.1, Nat.add_sub_cancel_left,
          Nat.add_sub_cancel_left]
        simp [hc]
      · have hpNe : s11.mem (s11.arrEnv 9) (s10.mem (s10.arrEnv 4) e.1) ≠
            s11.mem (s11.arrEnv 9) (s10.mem (s10.arrEnv 5) e.1) := by
          rw [← hSu.2.2.2.2, ← hSv.2.2.2.2]; exact hc
        rw [sliceEdgePot_of_ne hpNe]; simp [hc]
    have hDriftLe : (B : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ) +
        ((t + 1 : ℕ) : ℝ) * m_r / (S : ℝ)) ≤ (5 : ℝ) / 64 * (n_r : ℝ) :=
      lubyRound_drift_le (by omega)
        (Nat.le_pow_clog (by omega) (64 * (n_r + 1) * (B + 1))) rfl
    have hR : 8 * ((∑ u : Fin n_r,
        (Finset.univ.filter fun v : Fin n_r ↦
          u.1 < v.1 ∧ H.Adj u v ∧ colF u.1 = colF v.1).card : ℕ) : ℝ) ≤ 5 * (n_r : ℝ) := by
      have hSum : ((∑ u : Fin n_r,
          (Finset.univ.filter fun v : Fin n_r ↦
            u.1 < v.1 ∧ H.Adj u v ∧ colF u.1 = colF v.1).card : ℕ) : ℝ) ≤
          (n_r : ℝ) / 2 + (5 : ℝ) / 64 * (n_r : ℝ) := by
        rw [hBadEqPot]
        dsimp only at hs11Pot
        exact le_trans hs11Pot (add_le_add (le_refl ((n_r : ℝ) / 2)) hDriftLe)
      have h8 := mul_le_mul_of_nonneg_left hSum (by norm_num : (0 : ℝ) ≤ 8)
      have h58 : (8 : ℝ) * ((n_r : ℝ) / 2 + (5 : ℝ) / 64 * (n_r : ℝ)) =
          (37 : ℝ) / 8 * (n_r : ℝ) := by ring
      have h37 : (37 : ℝ) / 8 * (n_r : ℝ) ≤ 5 * (n_r : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
      exact le_trans h8 (h58 ▸ h37)
    exact_mod_cast hR
  obtain ⟨_, _, hE1619⟩ : ∃ R T, Eval .crew w
      (.seq (.allocFill 13 15 (.reg 0)
        (.lt (.load 12 (.load 0 (.reg 15))) (.load 12 (.load 0 (.add (.reg 15) (.const 1))))))
        (.seq (.copyArrReg 0 10) (.seq (.copyArrReg 1 13) (.copyArrReg 2 6))))
      s15 s19 _ _ R T := ⟨_, _, Eval.seq hE16 (Eval.seq hE17 (Eval.seq hE18 hE19))⟩
  obtain ⟨R1219, T1219, hE1219⟩ : ∃ R T, Eval .crew w lubyColorRoundFinishProg s11 s19 _ _ R T :=
    ⟨_, _, Eval.seq hE12 (Eval.seq hE13 (Eval.seq hE14 (Eval.seq hCall15 hE1619)))⟩
  refine ⟨s19, _, _, R1219, T1219, hE1219,
    hs16Sc.trans hs14Sc',
    by change s.nextArr < s16.nextArr; rw [hs16Nx]; change s.nextArr < s14.nextArr + 1 + 1; omega,
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hs19A.1]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)
      · rw [hs19A.2.1]; exact AllocUnder.mono (by change s.nextArr ≤ s14.nextArr + 1; omega)
          (AllocUnder.self _ _)
      · rw [hs19A.2.2]; exact hs10Alloc6.1,
    hs19Pres0, hs19Own,
    fun v ↦ ⟨s11.mem (s11.arrEnv 7) v.1, (hs11Sl v.1 v.isLt).1,
      lt_of_lt_of_le (hs11Sl v.1 v.isLt).2.1 (hs11Sl v.1 v.isLt).2.2.1, hs19Col v.1 v.isLt⟩,
    fun v hv ↦ by rw [hs19Drop ⟨v, hv⟩]; split_ifs <;> omega,
    fun u v hadj hu hv ↦ by
      rw [hs19Drop u] at hu; rw [hs19Drop v] at hv
      have huF : dropB u = false := by cases h : dropB u <;> simp [h] at hu ⊢
      have hvF : dropB v = false := by cases h : dropB v <;> simp [h] at hv ⊢
      rw [hs19Col u.1 u.isLt, hs19Col v.1 v.isLt]
      exact hConf.1 u v hadj huF hvF,
    by
      have hCardEq : (Finset.univ.filter fun v : Fin n_r ↦ s19.mem (s19.arrEnv 1) v.1 = 1).card =
          (Finset.univ.filter fun v : Fin n_r ↦ dropB v = true).card := by
        congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs19Drop v]
        cases dropB v <;> simp
      rw [hCardEq]
      have hC2 := hConf.2; dsimp only [dropB] at hC2 ⊢; omega,
    ?_, ?_⟩
  · rw [hsc15_0] at hW15
    have hL11 : (WExpr.reg 0).eval w s11.mem s11.arrEnv s11.env = n_r := hs11E0
    have hL13 : (WExpr.reg 11).eval w s13.mem s13.arrEnv s13.env = 2 * m_r := by
      simp [s13]
    have hL15 : (WExpr.reg 0).eval w s15.mem s15.arrEnv s15.env = n_r := hs15E0
    rw [hL11, hL13, hL15]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hMn : max 1 n_r ≤ n_r + 1 := max_le (by omega) (by omega)
    have hMm : max 1 (2 * m_r) ≤ 2 * m_r + 1 := max_le (by omega) (by omega)
    have hW15' : W15 ≤ 360 * (2 * m_r + 1) := hW15
    omega
  · rw [hsc15_0] at hD15
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
        List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    have hD15' : D15 ≤ 160 * (Nat.clog 2 (2 * m_r) + 1) := hD15
    omega

/-- Exact specification of `lubyColorRoundProg` on a CREW PRAM: colors every vertex from its
sorted palette, resolves all monochromatic conflicts deterministically, and drops at most
`5 / 8` of the vertices (`8 * |dropped| ≤ 5 * n_r`). -/
theorem eval_lubyColorRoundProg {w n_r colorBound : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s : PRAMState}
    (hw : 4 ≤ w) (hnr : 1 ≤ n_r)
    (hWord : 12000000 * (n_r + colorBound + 2) ^ 7 < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = colorBound)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hPal : SortedPalette H w colorBound s.mem (s.arrEnv 2) (s.arrEnv 3)) :
    let m_r := H.edgeFinset.card
    let B := Nat.clog 2 (colorBound + 1)
    let bsSteps := Nat.clog 2 (n_r + 2)
    let t := Nat.clog 2 (64 * (n_r + 1) * (B + 1))
    ∃ s' W D R T,
      Eval .crew w lubyColorRoundProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      (∀ r ∈ [0, 1, 2], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s'.mem (s'.arrEnv 2) j = v.1) ∧
      (∀ v : Fin n_r,
        ∃ idx, s.mem (s.arrEnv 2) v.1 ≤ idx ∧ idx < s.mem (s.arrEnv 2) (v.1 + 1) ∧
          s'.mem (s'.arrEnv 0) v.1 = s.mem (s.arrEnv 3) idx) ∧
      (∀ v < n_r, s'.mem (s'.arrEnv 1) v ≤ 1) ∧
      (∀ u v : Fin n_r, H.Adj u v →
        s'.mem (s'.arrEnv 1) u.1 = 0 → s'.mem (s'.arrEnv 1) v.1 = 0 →
        s'.mem (s'.arrEnv 0) u.1 ≠ s'.mem (s'.arrEnv 0) v.1) ∧
      8 * (Finset.univ.filter fun v : Fin n_r ↦ s'.mem (s'.arrEnv 1) v.1 = 1).card ≤ 5 * n_r ∧
      W ≤ 4000 * (B + 1) * (t + bsSteps + 2) * (n_r + m_r + 2) ∧
      D ≤ 3000 * (B + 1) * (t + bsSteps + 2) *
        (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 (2 * m_r + 1) + 1) + 1200 := by
  intro m_r B bsSteps t
  rcases eval_lubyColorRoundSetupProg hw hnr hWord he0 he1 hFresh hCSR hPal with
    ⟨s10, Ws, Ds, _, _, hEs, hs10Sc, hs10Nx, hs10E0, hs10E2, hs10E3, hs10E5, hs10E6, hs10E7,
      hs10E8, hs10E9, hs10A0, hs10A1, hs10A2, hs10A3, hs10Alloc46, hs10NA79, hs10Pres0, hs10Own,
      hs10Edge, hs10SumR, hs10SumN, hs10Vals, hWs, hDs⟩
  rcases eval_lubyColorRoundLoopProg hw hnr hWord hFresh hPal hs10Sc hs10Nx hs10E0 hs10E2 hs10E3
      hs10E5 hs10E6 hs10E7 hs10E8 hs10E9 hs10A0 hs10A1 hs10A2 hs10A3 hs10Alloc46 hs10NA79
      hs10Pres0 hs10Edge hs10SumR hs10Vals with
    ⟨s11, Wl, Dl, _, _, hEl, hs11Sc, hs11Nx, hs11E0, hs11A0, hs11A1, _, hs11A3, hs11A6,
      hs11Pres0, hs11OwnEq, hs11Sl, hs11Pot, hWl, hDl⟩
  rcases eval_lubyColorRoundFinishProg hw hnr hWord hFresh hCSR hPal
      (by have h := hs10Alloc46 6 (by decide); rw [hs10Sc, hs10Nx] at h; exact h)
      hs10Own hs10Edge hs10SumN hs11Sc hs11Nx hs11E0 hs11A0 hs11A1 hs11A3 hs11A6 hs11Pres0
      hs11OwnEq hs11Sl hs11Pot with
    ⟨s19, Wf, Df, _, _, hEf, hSc, hNx, hAlloc, hPres0, hOwn, hColPal, hDrop01, hProper,
      hDropCard, hWf, hDf⟩
  refine ⟨s19, _, _, _, _, Eval.seq hEs (Eval.seq hEl hEf), hSc, hNx, hAlloc, hPres0, hOwn,
    hColPal, hDrop01, hProper, hDropCard, ?_, ?_⟩
  · set U := (t + bsSteps + 2) * (n_r + m_r + 2)
    have hNmLeU : n_r + m_r + 2 ≤ U := Nat.le_mul_of_pos_left _ (by omega)
    have hTLeU : t + bsSteps + 2 ≤ U := Nat.le_mul_of_pos_right _ (by omega)
    have hBLeU : 12 * (B + 1) ≤ 12 * (B + 1) * U :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have hFinal : B * (3550 * (t + bsSteps + 2) * (n_r + m_r + 2)) +
        12 * (B + 1) * U + 3800 * U ≤ 4000 * (B + 1) * (t + bsSteps + 2) * (n_r + m_r + 2) := by
      have h1 : B * (3550 * (t + bsSteps + 2) * (n_r + m_r + 2)) = 3550 * B * U := by
        simp only [U]; ring
      have h2 : 4000 * (B + 1) * (t + bsSteps + 2) * (n_r + m_r + 2) = (4000 * B + 4000) * U := by
        simp only [U]; ring
      rw [h1, h2]
      calc 3550 * B * U + 12 * (B + 1) * U + 3800 * U = (3562 * B + 3812) * U := by ring
        _ ≤ (4000 * B + 4000) * U := Nat.mul_le_mul_right U (by omega)
    change Ws ≤ 1400 * (n_r + 2 * m_r + 2) + 12 * (B + bsSteps + t + 3) +
      30 * (n_r + 1) + 100 at hWs
    change Wl ≤ B * (3550 * (t + bsSteps + 2) * (n_r + m_r + 2)) + 2 at hWl
    change Wf ≤ 450 * (n_r + 2 * m_r + 2) + 50 at hWf
    omega
  · set lgM := Nat.clog 2 (2 * m_r + 1) + 1
    set lgN := Nat.clog 2 (n_r + 1) + 1
    set F := (t + bsSteps + 2) * lgN * lgM
    have hClogM : Nat.clog 2 m_r ≤ Nat.clog 2 (2 * m_r + 1) := Nat.clog_mono_right 2 (by omega)
    have hClog2M : Nat.clog 2 (2 * m_r) ≤ Nat.clog 2 (2 * m_r + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have hFPos : 1 ≤ F := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hLgMLeF : lgM ≤ F := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    have hTLeF : t + bsSteps + 2 ≤ F := by
      have : 1 ≤ lgN * lgM := Nat.mul_pos (by omega) (by omega)
      calc t + bsSteps + 2 = (t + bsSteps + 2) * 1 := by ring
        _ ≤ (t + bsSteps + 2) * (lgN * lgM) := Nat.mul_le_mul_left _ this
        _ = F := by simp only [F]; ring
    have hDl' : B * (2600 * (t + bsSteps + 2) * lgN * (Nat.clog 2 m_r + 1) + 420) ≤
        2900 * B * F := by
      have h1 : 2600 * (t + bsSteps + 2) * lgN * (Nat.clog 2 m_r + 1) ≤ 2600 * F := by
        have hLe := Nat.mul_le_mul_left (2600 * (t + bsSteps + 2) * lgN)
          (show Nat.clog 2 m_r + 1 ≤ lgM by omega)
        simpa only [F, mul_assoc] using hLe
      have hF2 : 2 ≤ F := by
        have hT2 : 2 ≤ t + bsSteps + 2 := by omega
        have hLM : 1 ≤ lgN * lgM := Nat.mul_pos (by omega) (by omega)
        calc 2 ≤ t + bsSteps + 2 := hT2
          _ = (t + bsSteps + 2) * 1 := (mul_one _).symm
          _ ≤ (t + bsSteps + 2) * (lgN * lgM) := Nat.mul_le_mul_left _ hLM
          _ = F := by simp only [F]; ring
      have h2 : 420 ≤ 300 * F :=
        le_trans (by decide : 420 ≤ 300 * 2) (Nat.mul_le_mul_left 300 hF2)
      calc B * (2600 * (t + bsSteps + 2) * lgN * (Nat.clog 2 m_r + 1) + 420)
          ≤ B * (2600 * F + 300 * F) := Nat.mul_le_mul_left B (Nat.add_le_add h1 h2)
        _ = 2900 * B * F := by ring
    have hGoal : 3000 * (B + 1) * (t + bsSteps + 2) * lgN * lgM = (3000 * B + 3000) * F := by
      simp only [F]; ring
    have hSumF : 2900 * B * F + 12 * (B + 1) * F + 750 * F ≤ (3000 * B + 3000) * F := by
      calc 2900 * B * F + 12 * (B + 1) * F + 750 * F = (2912 * B + 762) * F := by ring
        _ ≤ (3000 * B + 3000) * F := Nat.mul_le_mul_right F (by omega)
    have hBLeF : 12 * (B + 1) ≤ 12 * (B + 1) * F := Nat.le_mul_of_pos_right _ hFPos
    change Ds ≤ 500 * (Nat.clog 2 (2 * m_r) + 1) + 12 * (B + bsSteps + t + 3) + 200 at hDs
    change Dl ≤ B * (2600 * (t + bsSteps + 2) * lgN * (Nat.clog 2 m_r + 1) + 420) + 2 at hDl
    change Df ≤ 160 * (Nat.clog 2 (2 * m_r) + 1) + 50 at hDf
    rw [hGoal]; omega

end Papers.arxiv_2608_08296
