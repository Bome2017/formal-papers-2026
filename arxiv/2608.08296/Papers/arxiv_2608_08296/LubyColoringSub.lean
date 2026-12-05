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

public import Papers.arxiv_2608_08296.LubyColoringRound
public import Papers.arxiv_2608_08296.LubyColoringCompact
public import Papers.arxiv_2608_08296.LubyColoringCompress
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Deterministic Sorted `(deg + 1)`-List Coloring Subroutine

This module implements and verifies `lubyColoringSubProg`, a strict CREW PRAM deterministic
sorted `(deg + 1)`-list coloring subroutine satisfying Property (B) of Theorem 5.1
(`BootstrappingBase.ExtendableGraphProblem.subroutine_spec`) with work
`O((n' + m') * log^3 (n + 2) + 1)` and depth `O(log^5 (n + 2))`.

## Main definitions

- `lubyColoringSubProg`: strict CREW PRAM program solving sorted `(deg + 1)`-list coloring on any
  graph `H` with `n' ≤ n` vertices and `m'` edges.

## Main results

- `eval_lubyColoringSubProg`: exact strict-CREW PRAM specification of `lubyColoringSubProg`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Graph-embedding and arithmetic helpers -/

private theorem card_edgeFinset_comap_le {k n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {emb : Fin k → Fin n} (hInj : Function.Injective emb) :
    (H.comap emb).edgeFinset.card ≤ H.edgeFinset.card := by
  classical
  refine Finset.card_le_card_of_injOn (Sym2.map emb) ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ u v => exact he
  · intro e₁ _ e₂ _ hEq
    exact Sym2.map.injective hInj hEq

private theorem filterCount_eq_card_fin (f : ℕ → ℕ) (n : ℕ) :
    filterCount (fun v ↦ decide (f v = 1)) n =
      (Finset.univ.filter fun v : Fin n ↦ f v.1 = 1).card := by
  rw [filterCount_eq_sum, Finset.card_filter, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_range.mp hj, dite_true, decide_eq_true_eq]

private theorem five_eighths_pow_zero {n' r c : ℕ}
    (hr : 2 * Nat.clog 2 (n' + 1) + 2 ≤ r) (h : 8 ^ r * c ≤ 5 ^ r * n') : c = 0 := by
  set k := Nat.clog 2 (n' + 1)
  have h25 : 2 ^ k * 25 ^ k ≤ 64 ^ k := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) k
  have hPow64 : 8 ^ (2 * k + 2) = 64 * 64 ^ k := by
    calc 8 ^ (2 * k + 2) = 8 ^ 2 * (8 ^ 2) ^ k := by rw [pow_add, pow_mul, mul_comm]
      _ = 64 * 64 ^ k := by norm_num
  have hPow25 : 5 ^ (2 * k + 2) = 25 * 25 ^ k := by
    calc 5 ^ (2 * k + 2) = 5 ^ 2 * (5 ^ 2) ^ k := by rw [pow_add, pow_mul, mul_comm]
      _ = 25 * 25 ^ k := by norm_num
  have hNLe : n' + 1 ≤ 2 ^ k := Nat.le_pow_clog (by omega) (n' + 1)
  have hStrict0 : 5 ^ (2 * k + 2) * n' < 8 ^ (2 * k + 2) := by
    rw [hPow25, hPow64]
    have h1 : 25 * 25 ^ k * n' ≤ 25 * 25 ^ k * (n' + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 25 * 25 ^ k * (n' + 1) ≤ 25 * (2 ^ k * 25 ^ k) := by
      calc 25 * 25 ^ k * (n' + 1) ≤ 25 * 25 ^ k * 2 ^ k := Nat.mul_le_mul_left _ hNLe
        _ = 25 * (2 ^ k * 25 ^ k) := by ring
    have h3 : 25 * (2 ^ k * 25 ^ k) ≤ 25 * 64 ^ k := Nat.mul_le_mul_left 25 h25
    have h4 : 0 < 64 ^ k := Nat.pow_pos (by omega)
    omega
  have hStrict : 5 ^ r * n' < 8 ^ r := by
    clear h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction d with
    | zero => simpa using hStrict0
    | succ j ih =>
      have h1 : 5 ^ (2 * k + 2 + (j + 1)) * n' = 5 * (5 ^ (2 * k + 2 + j) * n') := by
        rw [← Nat.add_assoc, pow_succ]; ring
      have h2 : 8 ^ (2 * k + 2 + (j + 1)) = 8 * 8 ^ (2 * k + 2 + j) := by
        rw [← Nat.add_assoc, pow_succ]; ring
      rw [h1, h2]; omega
  by_contra hne
  have hge : 1 ≤ c := by omega
  have := Nat.mul_le_mul_left (8 ^ r) hge
  omega

private theorem two_mul_edges_le_sq {n' : ℕ} (H : SimpleGraph (Fin n')) [DecidableRel H.Adj] :
    2 * H.edgeFinset.card ≤ n' * n' := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
  calc ∑ v : Fin n', H.degree v ≤ ∑ _v : Fin n', n' :=
        Finset.sum_le_sum fun v _ ↦ le_of_lt (by simpa using H.degree_lt_card_verts v)
    _ = n' * n' := by simp

private theorem clog_le_two_mul {a n : ℕ} (ha : a ≤ (n + 2) ^ 2) :
    Nat.clog 2 a ≤ 2 * Nat.clog 2 (n + 2) := by
  refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
  have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by omega) (n + 2)
  calc a ≤ (n + 2) ^ 2 := ha
    _ ≤ (2 ^ Nat.clog 2 (n + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (2 * Nat.clog 2 (n + 2)) := by rw [← pow_mul, mul_comm]

private theorem sub_word_and_log_bounds {n' n m' w n_r m_r : ℕ}
    (hn' : 1 ≤ n') (hn'n : n' ≤ n) (h2m' : 2 * m' ≤ n' * n')
    (hnr : n_r ≤ n') (hmr : m_r ≤ m')
    (hWord : 16000000 * ((n + 2) ^ 14 + 2 * m' + 2) < 2 ^ w) :
    let totalPal := n' + 2 * m'
    let L := Nat.clog 2 (n + 2)
    1 ≤ L ∧
    totalPal + 2 ≤ (n + 2) ^ 2 ∧
    16 * (n' + 2 * m' + 2) < 2 ^ w ∧
    12000000 * (n_r + totalPal + 2) ^ 7 < 2 ^ w ∧
    Nat.clog 2 (totalPal + 1) ≤ 2 * L ∧
    Nat.clog 2 (n_r + 2 * m_r + 2) ≤ 2 * L ∧
    Nat.clog 2 (64 * (n_r + 1) * (Nat.clog 2 (totalPal + 1) + 1)) ≤ 2 * L + 8 := by
  intro totalPal L
  have hLpos : 1 ≤ L := Nat.clog_pos (by omega) (by omega)
  have hSq : n' * n' ≤ n * n := Nat.mul_le_mul hn'n hn'n
  have hTPsq : totalPal + 2 ≤ (n + 2) ^ 2 := by
    have : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    omega
  have hArgSq : n_r + totalPal + 2 ≤ (n + 2) ^ 2 := by
    have : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    omega
  have hPow7 : (n_r + totalPal + 2) ^ 7 ≤ (n + 2) ^ 14 := by
    calc (n_r + totalPal + 2) ^ 7 ≤ ((n + 2) ^ 2) ^ 7 := Nat.pow_le_pow_left hArgSq 7
      _ = (n + 2) ^ 14 := by rw [← pow_mul]
  have hPow2Le14 : (n + 2) ^ 2 ≤ (n + 2) ^ 14 := Nat.pow_le_pow_right (by omega) (by omega)
  have hBLe : Nat.clog 2 (totalPal + 1) ≤ 2 * L := clog_le_two_mul (by omega)
  have hPal2Le : Nat.clog 2 (n_r + 2 * m_r + 2) ≤ 2 * L := clog_le_two_mul (by omega)
  have hTLe : Nat.clog 2 (64 * (n_r + 1) * (Nat.clog 2 (totalPal + 1) + 1)) ≤ 2 * L + 8 := by
    refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
    have hN : n_r + 1 ≤ 2 ^ L := le_trans (by omega) (Nat.le_pow_clog (by omega) (n + 2))
    have hLlt : L < 2 ^ L := Nat.lt_two_pow_self
    have hB1 : Nat.clog 2 (totalPal + 1) + 1 ≤ 4 * 2 ^ L := by omega
    calc 64 * (n_r + 1) * (Nat.clog 2 (totalPal + 1) + 1)
        ≤ 64 * 2 ^ L * (4 * 2 ^ L) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 64 hN) hB1
      _ = 2 ^ 8 * (2 ^ L * 2 ^ L) := by ring
      _ = 2 ^ (2 * L + 8) := by rw [← pow_add, ← pow_add]; congr 1; omega
  refine ⟨hLpos, hTPsq, ?_, ?_, hBLe, hPal2Le, hTLe⟩
  · have : 16 * (n' + 2 * m' + 2) ≤ 16 * (n + 2) ^ 14 := Nat.mul_le_mul_left 16 (by omega)
    omega
  · have : 12000000 * (n_r + totalPal + 2) ^ 7 ≤ 12000000 * (n + 2) ^ 14 :=
      Nat.mul_le_mul_left 12000000 hPow7
    omega

private theorem sub_round_work_depth_bounds
    {n' m' n_r m_r L B bsSteps t lgN lgM lgP WA WC DA DC : ℕ}
    (hn' : 1 ≤ n') (hL : 1 ≤ L) (hnr : n_r ≤ n') (hmr : m_r ≤ m')
    (hB : B ≤ 2 * L) (hbs : bsSteps ≤ L) (ht : t ≤ 2 * L + 8)
    (hlgN : lgN ≤ L) (hlgM : lgM ≤ 2 * L) (hlgP : lgP ≤ 2 * L)
    (hWA : WA ≤ 4000 * (B + 1) * (t + bsSteps + 2) * (n_r + m_r + 2))
    (hWC : WC ≤ 210000 * (lgP + 1) * (n_r + 2 * m_r + 2))
    (hDA : DA ≤ 3000 * (B + 1) * (t + bsSteps + 2) * (lgN + 1) * (lgM + 1) + 1200)
    (hDC : DC ≤ 13000 * (lgP + 1) + 600) :
    WA + 20 * max 1 n_r + WC + 40 ≤ 3050000 * (n' + m') * L ^ 2 ∧
    DA + DC + 40 ≤ 800000 * L ^ 4 := by
  have hB1 : B + 1 ≤ 3 * L := by omega
  have hTbs : t + bsSteps + 2 ≤ 13 * L := by omega
  have hLgN1 : lgN + 1 ≤ 2 * L := by omega
  have hLgM1 : lgM + 1 ≤ 3 * L := by omega
  have hLgP1 : lgP + 1 ≤ 3 * L := by omega
  have hNm2 : n_r + m_r + 2 ≤ 3 * (n' + m') := by omega
  have hN2m2 : n_r + 2 * m_r + 2 ≤ 4 * (n' + m') := by omega
  have hMaxN : max 1 n_r ≤ n' + m' := max_le (by omega) (by omega)
  have hLsq : L ≤ L ^ 2 := by
    calc L = L * 1 := by ring
      _ ≤ L * L := Nat.mul_le_mul_left L hL
      _ = L ^ 2 := by ring
  have hPosNM : 1 ≤ n' + m' := by omega
  have hPosL2 : 1 ≤ L ^ 2 := Nat.pow_pos hL
  have hPosL4 : 1 ≤ L ^ 4 := Nat.pow_pos hL
  have hLleL4 : L ≤ L ^ 4 := by
    calc L = L * 1 := by ring
      _ ≤ L * L ^ 3 := Nat.mul_le_mul_left L (Nat.pow_pos hL)
      _ = L ^ 4 := by ring
  have hWA' : WA ≤ 468000 * ((n' + m') * L ^ 2) := by
    calc WA ≤ 4000 * (B + 1) * (t + bsSteps + 2) * (n_r + m_r + 2) := hWA
      _ ≤ 4000 * (3 * L) * (13 * L) * (3 * (n' + m')) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4000 hB1) hTbs) hNm2
      _ = 468000 * ((n' + m') * L ^ 2) := by ring
  have hWC' : WC ≤ 2520000 * ((n' + m') * L ^ 2) := by
    calc WC ≤ 210000 * (lgP + 1) * (n_r + 2 * m_r + 2) := hWC
      _ ≤ 210000 * (3 * L) * (4 * (n' + m')) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 210000 hLgP1) hN2m2
      _ = 2520000 * ((n' + m') * L) := by ring
      _ ≤ 2520000 * ((n' + m') * L ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hLsq)
  have hBaseW : 1 ≤ (n' + m') * L ^ 2 := Nat.mul_pos hPosNM hPosL2
  have hMaxW : max 1 n_r ≤ (n' + m') * L ^ 2 :=
    le_trans hMaxN (Nat.le_mul_of_pos_right _ hPosL2)
  have hDA' : DA ≤ 702000 * L ^ 4 + 1200 := by
    have hProd : 3000 * (B + 1) * (t + bsSteps + 2) * (lgN + 1) * (lgM + 1) ≤ 702000 * L ^ 4 := by
      calc 3000 * (B + 1) * (t + bsSteps + 2) * (lgN + 1) * (lgM + 1)
          ≤ 3000 * (3 * L) * (13 * L) * (2 * L) * (3 * L) :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3000 hB1) hTbs) hLgN1) hLgM1
        _ = 702000 * L ^ 4 := by ring
    linarith
  have hDC' : DC ≤ 39000 * L ^ 4 + 600 := by
    have h1 : 13000 * (lgP + 1) ≤ 39000 * L := by omega
    have h2 : 39000 * L ≤ 39000 * L ^ 4 := Nat.mul_le_mul_left 39000 hLleL4
    linarith
  constructor
  · have hEq : 3050000 * (n' + m') * L ^ 2 = 3050000 * ((n' + m') * L ^ 2) := by ring
    linarith
  · linarith

/-! ### `lubyColoringSubProg`: Strict-CREW Sorted `(deg + 1)`-List Coloring -/

private def lubyColoringSubStepProg : PRAMProg :=
  .seq (.call [.reg 4, .reg 3] [8, 9, 10, 11] [] [13, 14, 15] lubyColorRoundProg) <|
  .seq (.parWrite 15 (.reg 4) (.eq (.load 14 (.reg 15)) (.const 0)) 6
    (.load 12 (.reg 15)) (.load 13 (.reg 15))) <|
  .call [.reg 4, .reg 3] [8, 9, 10, 11, 13, 14, 12] [4] [8, 9, 10, 11, 12] lubyColorCompactProg

private def lubyColoringSubLoopProg : PRAMProg :=
  .forLoop 14 (.reg 5) (.ifNz (.reg 4) lubyColoringSubStepProg .skip)

private def lubyColoringSubPrepProg : PRAMProg :=
  .seq (.call [.reg 0] [2, 3] [3] [4, 5] lubyCompressPalProg) <|
  .seq (.allocFill 6 15 (.reg 0) (.const 0)) <|
  .seq (.allocFill 7 15 (.reg 0) (.reg 15)) <|
  .seq (.setReg 4 (.reg 0)) <|
  .seq (.copyArrReg 8 0) <|
  .seq (.copyArrReg 9 1) <|
  .seq (.copyArrReg 10 2) <|
  .seq (.copyArrReg 11 4) <|
  .seq (.copyArrReg 12 7) <|
  .seq (.call [.add (.reg 0) (.const 1)] [] [5, 6] [] ceilLog2Prog) <|
  .setReg 5 (.add (.mul (.const 2) (.reg 5)) (.const 2))

private def lubyColoringSubNonemptyProg : PRAMProg :=
  .seq lubyColoringSubPrepProg <|
  .seq lubyColoringSubLoopProg <|
  .allocFill 0 15 (.reg 0) (.load 5 (.load 6 (.reg 15)))

/-- Strict CREW PRAM deterministic sorted `(deg + 1)`-list coloring subroutine satisfying
Property (B) of Theorem 5.1 (`BootstrappingBase.ExtendableGraphProblem.subroutine_spec`).
Inputs: `env 0 = n'`, `env 1 = m'`, `env 2 = n` (`n' ≤ n`),
`arr 0 = hOff`, `arr 1 = hData`, `arr 2 = palOff`, `arr 3 = palData`.
Output: fresh `arr 0 = subSol` (`subSol[v]` lies in `v`'s palette and differs across all edges). -/
def lubyColoringSubProg : PRAMProg :=
  .ifNz (.reg 0) lubyColoringSubNonemptyProg (.allocFill 0 15 (.const 0) (.const 0))

private theorem eval_lubyColoringSubStepProg {w n' n r n_r : ℕ} {H : SimpleGraph (Fin n')}
    [DecidableRel H.Adj] {s sComp st : PRAMState} {compPal rankToOrig compSol : ArrId}
    {emb : Fin n_r → Fin n'}
    (hw : 4 ≤ w) (hn' : 1 ≤ n') (hn'n : n' ≤ n) (hnrPos : 1 ≤ n_r)
    (hWord : 16000000 * ((n + 2) ^ 14 + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hAlloc6 : AllocUnder s.scope s.nextArr compSol)
    (hNe56 : rankToOrig ≠ compSol)
    (hSc : st.scope = s.scope) (hNx : s.nextArr < st.nextArr)
    (hStE0 : st.env 0 = n') (hStE3 : st.env 3 = n' + 2 * H.edgeFinset.card)
    (hStE4 : st.env 4 = n_r) (hStA5 : st.arrEnv 5 = rankToOrig) (hStA6 : st.arrEnv 6 = compSol)
    (hStNA : ∀ idx ∈ [5, 6, 8, 9, 10, 11, 12], ¬ AllocUnder st.scope st.nextArr (st.arrEnv idx))
    (hStNe6 : ∀ idx ∈ [8, 9, 10, 11, 12], st.arrEnv idx ≠ compSol)
    (hStPres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid j = s.mem aid j)
    (hStRank : ∀ j, st.mem rankToOrig j = sComp.mem rankToOrig j)
    (hNrLe : n_r ≤ n') (hDecay : 8 ^ r * n_r ≤ 5 ^ r * n') (hInj : Function.Injective emb)
    (hCSRr : CSRGraph (H.comap emb) w st.mem (st.arrEnv 8) (st.arrEnv 9))
    (hPalr : SortedPalette (H.comap emb) w (n' + 2 * H.edgeFinset.card) st.mem (st.arrEnv 10)
      (st.arrEnv 11))
    (hOrigr : ∀ k : Fin n_r, st.mem (st.arrEnv 12) k.1 = (emb k).1)
    (hPalInv : ∀ k : Fin n_r, ∀ p,
      st.mem (st.arrEnv 10) k.1 ≤ p → p < st.mem (st.arrEnv 10) (k.1 + 1) →
      (∃ i, s.mem (s.arrEnv 2) (emb k).1 ≤ i ∧ i < s.mem (s.arrEnv 2) ((emb k).1 + 1) ∧
        st.mem (st.arrEnv 11) p = sComp.mem compPal i) ∧
      (∀ u : Fin n', H.Adj (emb k) u → (∀ k' : Fin n_r, emb k' ≠ u) →
        st.mem (st.arrEnv 11) p ≠ st.mem compSol u.1))
    (hDonePal : ∀ v : Fin n', (∀ k : Fin n_r, emb k ≠ v) →
      ∃ i, s.mem (s.arrEnv 2) v.1 ≤ i ∧ i < s.mem (s.arrEnv 2) (v.1 + 1) ∧
        st.mem compSol v.1 = sComp.mem compPal i)
    (hDoneAdj : ∀ u v : Fin n', H.Adj u v →
      (∀ k : Fin n_r, emb k ≠ u) → (∀ k : Fin n_r, emb k ≠ v) →
      st.mem compSol u.1 ≠ st.mem compSol v.1) :
    let m' := H.edgeFinset.card
    let totalPal := n' + 2 * m'
    let L := Nat.clog 2 (n + 2)
    let st0 := st.setReg 14 r
    ∃ st3 W D R T,
      Eval .crew w lubyColoringSubStepProg st0 st3 W D R T ∧
      st3.scope = s.scope ∧ st.nextArr ≤ st3.nextArr ∧
      st3.env 0 = n' ∧ st3.env 3 = totalPal ∧
      st3.arrEnv 5 = rankToOrig ∧ st3.arrEnv 6 = compSol ∧
      (∀ idx ∈ [5, 6, 8, 9, 10, 11, 12], ¬ AllocUnder st3.scope st3.nextArr (st3.arrEnv idx)) ∧
      (∀ idx ∈ [8, 9, 10, 11, 12], st3.arrEnv idx ≠ compSol) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st3.mem aid j = s.mem aid j) ∧
      (∀ j, st3.mem rankToOrig j = sComp.mem rankToOrig j) ∧
      (∃ (n_next : ℕ) (embNext : Fin n_next → Fin n'),
        st3.env 4 = n_next ∧ n_next ≤ n' ∧ 8 ^ (r + 1) * n_next ≤ 5 ^ (r + 1) * n' ∧
        Function.Injective embNext ∧
        CSRGraph (H.comap embNext) w st3.mem (st3.arrEnv 8) (st3.arrEnv 9) ∧
        SortedPalette (H.comap embNext) w totalPal st3.mem (st3.arrEnv 10) (st3.arrEnv 11) ∧
        (∀ k : Fin n_next, st3.mem (st3.arrEnv 12) k.1 = (embNext k).1) ∧
        (∀ k : Fin n_next, ∀ p,
          st3.mem (st3.arrEnv 10) k.1 ≤ p → p < st3.mem (st3.arrEnv 10) (k.1 + 1) →
          (∃ i, s.mem (s.arrEnv 2) (embNext k).1 ≤ i ∧
            i < s.mem (s.arrEnv 2) ((embNext k).1 + 1) ∧
            st3.mem (st3.arrEnv 11) p = sComp.mem compPal i) ∧
          (∀ u : Fin n', H.Adj (embNext k) u → (∀ k' : Fin n_next, embNext k' ≠ u) →
            st3.mem (st3.arrEnv 11) p ≠ st3.mem compSol u.1)) ∧
        (∀ v : Fin n', (∀ k : Fin n_next, embNext k ≠ v) →
          ∃ i, s.mem (s.arrEnv 2) v.1 ≤ i ∧ i < s.mem (s.arrEnv 2) (v.1 + 1) ∧
            st3.mem compSol v.1 = sComp.mem compPal i) ∧
        (∀ u v : Fin n', H.Adj u v →
          (∀ k : Fin n_next, embNext k ≠ u) → (∀ k : Fin n_next, embNext k ≠ v) →
          st3.mem compSol u.1 ≠ st3.mem compSol v.1)) ∧
      W + 2 ≤ 3050000 * (n' + m') * L ^ 2 ∧
      D + 2 ≤ 800000 * L ^ 4 := by
  intro m' totalPal L st0
  have h2m' : 2 * m' ≤ n' * n' := two_mul_edges_le_sq H
  set Hr := H.comap emb
  set m_r := Hr.edgeFinset.card
  have hmrLe : m_r ≤ m' := card_edgeFinset_comap_le hInj
  have hBnds := sub_word_and_log_bounds hn' hn'n h2m' hNrLe hmrLe hWord
  rcases hBnds with ⟨hLpos, _, hBnd16, hWordR, hBLe, hPal2Le, hTLe⟩
  have hst0E4 : st0.env 4 = n_r := by simp [st0, hStE4]
  have hst0E3 : st0.env 3 = totalPal := by simp [st0, hStE3]; rfl
  have hst0E0 : st0.env 0 = n' := by simp [st0, hStE0]
  -- Step (a): `call lubyColorRoundProg`
  let scA : PRAMState :=
    { mem := st0.mem
      env := fun i ↦ ([WExpr.reg 4, WExpr.reg 3].map
        (WExpr.eval w st0.mem st0.arrEnv st0.env)).getD i 0
      arrEnv := fun i ↦ st0.arrEnv ([8, 9, 10, 11].getD i 0)
      scope := st0.nextArr :: st0.scope
      nextArr := 0 }
  have hscA_0 : scA.env 0 = n_r := by simp [scA, hst0E4]
  have hscA_1 : scA.env 1 = totalPal := by simp [scA, hst0E3]
  rcases eval_lubyColorRoundProg (w := w) (n_r := n_r) (colorBound := totalPal)
      (H := Hr) (s := scA) hw hnrPos hWordR hscA_0 hscA_1
      (fun idx hidx hA ↦ by
        have hL := AllocUnder.of_child hA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
        rcases hidx with rfl | rfl | rfl | rfl
        · exact hStNA 8 (by decide) hL
        · exact hStNA 9 (by decide) hL
        · exact hStNA 10 (by decide) hL
        · exact hStNA 11 (by decide) hL)
      hCSRr hPalr with
    ⟨sbA, WA, DA, _, _, hEbA, _, _, hsbA_alloc, hsbA_pres, _, hColPal, hDrop01,
      hProper, hDropCard, hWA, hDA⟩
  have hCallA := Eval.call (mode := .crew) (w := w)
    (argExprs := [.reg 4, .reg 3]) (arrArgs := [8, 9, 10, 11])
    (retRegs := []) (retArrs := [13, 14, 15]) (body := lubyColorRoundProg) (s := st0)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by rw [hst0E4]; omega)
      · exact WExpr.fits_reg (by rw [hst0E3]; omega)) hEbA
  set st1 : PRAMState :=
    { st0 with
      mem := sbA.mem
      env := writeRegs st0.env [] ((List.range 0).map sbA.env)
      arrEnv := writeRegs st0.arrEnv [13, 14, 15] ((List.range 3).map sbA.arrEnv)
      nextArr := st0.nextArr + 1 }
  have hst1Sc : st1.scope = s.scope := hSc
  have hst1Nx : st1.nextArr = st.nextArr + 1 := rfl
  have hst1PresSt : ∀ aid j, ¬ AllocUnder st.scope st.nextArr aid →
      st1.mem aid j = st.mem aid j :=
    fun aid j hNA ↦ hsbA_pres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  have hst1Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid →
      st1.mem aid j = s.mem aid j := fun aid j hNA ↦
    (hst1PresSt aid j fun hA ↦ by
      rw [hSc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans (hStPres0 aid j hNA)
  have hst1A : st1.arrEnv 5 = rankToOrig ∧ st1.arrEnv 6 = compSol ∧
      st1.arrEnv 8 = st.arrEnv 8 ∧ st1.arrEnv 9 = st.arrEnv 9 ∧
      st1.arrEnv 10 = st.arrEnv 10 ∧ st1.arrEnv 11 = st.arrEnv 11 ∧
      st1.arrEnv 12 = st.arrEnv 12 ∧ st1.arrEnv 13 = sbA.arrEnv 0 ∧
      st1.arrEnv 14 = sbA.arrEnv 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [st1, List.range_succ, st0, hStA5, hStA6]
  have hst1E : st1.env 0 = n' ∧ st1.env 3 = totalPal ∧ st1.env 4 = n_r := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [st1, hst0E0, hst0E3, hst0E4]
  have hColFit1 : ∀ k < n_r, st1.mem (st1.arrEnv 13) k < totalPal := fun k hk ↦ by
    rw [hst1A.2.2.2.2.2.2.2.1]
    rcases hColPal ⟨k, hk⟩ with ⟨idx, hi1, hi2, hEq⟩
    rw [hEq]; exact hPalr.color_lt ⟨k, hk⟩ idx hi1 hi2
  have hOrig1 : ∀ k : Fin n_r, st1.mem (st1.arrEnv 12) k.1 = (emb k).1 := fun k ↦ by
    rw [hst1A.2.2.2.2.2.2.1, hst1PresSt _ k.1 (hStNA 12 (by decide))]
    exact hOrigr k
  -- Step (b): strict-CREW `parWrite` kept vertices into `compSol` (`arr 6`)
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 4)
      (condExpr := .eq (.load 14 (.reg 15)) (.const 0)) (arrReg := 6)
      (idxExpr := .load 12 (.reg 15)) (valExpr := .load 13 (.reg 15)) (s := st1)
      (WExpr.fits_reg (by rw [hst1E.2.2]; omega))
      (fun k hk ↦ by
        have hkn : k < n_r := by simpa [hst1E.2.2] using hk
        have hd := hDrop01 k hkn
        have hc := hColFit1 k hkn
        exact ⟨by omega,
          WExpr.fits_eq (by omega)
            (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hst1A.2.2.2.2.2.2.2.2]
                  change sbA.mem (sbA.arrEnv 1) k < 2 ^ w; omega))
            (WExpr.fits_const (c := 0) (by omega)),
          fun _ ↦
            ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hOrig1 ⟨k, hkn⟩]
                  have := (emb ⟨k, hkn⟩).isLt; omega),
             WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self]; omega)⟩⟩)
      (fun k₁ hk₁ k₂ hk₂ _ _ hEq ↦ by
        have h1 : k₁ < n_r := by simpa [hst1E.2.2] using hk₁
        have h2 : k₂ < n_r := by simpa [hst1E.2.2] using hk₂
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hOrig1 ⟨k₁, h1⟩,
            hOrig1 ⟨k₂, h2⟩] at hEq
        exact congrArg Fin.val (hInj (Fin.ext hEq))) with
    ⟨mem2, hEbB, hWrB, hOthB⟩
  set st2 : PRAMState := { st1 with mem := mem2 }
  have hst2Sc : st2.scope = s.scope := hst1Sc
  have hst2Nx : st2.nextArr = st.nextArr + 1 := hst1Nx
  have hst2PresNe6 : ∀ aid j, aid ≠ compSol → st2.mem aid j = st1.mem aid j :=
    fun aid j hne ↦ hOthB aid j (Or.inl (hst1A.2.1.symm ▸ hne))
  have hst2Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid →
      st2.mem aid j = s.mem aid j := fun aid j hNA ↦
    (hst2PresNe6 aid j (AllocUnder.ne_of_not hNA hAlloc6)).trans (hst1Pres0 aid j hNA)
  have hNe6_sbA : ∀ q ∈ [0, 1], sbA.arrEnv q ≠ compSol := fun q hq hEq ↦ by
    have hA := AllocUnder.of_child (hsbA_alloc q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl <;> simp))
    exact hStNA 6 (by decide) (hStA6.symm ▸ hEq ▸ hA)
  have hst2_stM : ∀ q ∈ [8, 9, 10, 11, 12], ∀ j,
      st2.mem (st2.arrEnv q) j = st.mem (st.arrEnv q) j := fun q hq j ↦ by
    have hEqA : st2.arrEnv q = st.arrEnv q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact hst1A.2.2.1
      · exact hst1A.2.2.2.1
      · exact hst1A.2.2.2.2.1
      · exact hst1A.2.2.2.2.2.1
      · exact hst1A.2.2.2.2.2.2.1
    rw [hEqA, hst2PresNe6 _ j (hStNe6 q hq)]
    exact hst1PresSt _ j (hStNA q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp))
  have hst2_col : ∀ j, st2.mem (st2.arrEnv 13) j = sbA.mem (sbA.arrEnv 0) j := fun j ↦ by
    change st2.mem (st1.arrEnv 13) j = _
    rw [hst1A.2.2.2.2.2.2.2.1, hst2PresNe6 _ j (hNe6_sbA 0 (by decide))]
  have hst2_drop : ∀ j, st2.mem (st2.arrEnv 14) j = sbA.mem (sbA.arrEnv 1) j := fun j ↦ by
    change st2.mem (st1.arrEnv 14) j = _
    rw [hst1A.2.2.2.2.2.2.2.2, hst2PresNe6 _ j (hNe6_sbA 1 (by decide))]
  have hCompSolWr : ∀ k : Fin n_r, sbA.mem (sbA.arrEnv 1) k.1 = 0 →
      st2.mem compSol (emb k).1 = sbA.mem (sbA.arrEnv 0) k.1 := fun k hdk ↦ by
    have hw := hWrB k.1 (by rw [WExpr.eval_reg, hst1E.2.2]; exact k.isLt)
      (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_eq, Function.update_self, hst1A.2.2.2.2.2.2.2.2]
          change (if sbA.mem (sbA.arrEnv 1) k.1 = 0 then 1 else 0) ≠ 0; simp [hdk])
    simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hOrig1 k, hst1A.2.1,
        hst1A.2.2.2.2.2.2.2.1] at hw
    exact hw
  have hCompSolKeep : ∀ v : Fin n',
      (∀ k : Fin n_r, sbA.mem (sbA.arrEnv 1) k.1 = 0 → emb k ≠ v) →
      st2.mem compSol v.1 = st.mem compSol v.1 := fun v hNo ↦ by
    have ho := hOthB compSol v.1 (Or.inr fun k hk hCond hIdx ↦ by
      have hkn : k < n_r := by simpa [hst1E.2.2] using hk
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_eq, Function.update_self, hst1A.2.2.2.2.2.2.2.2] at hCond
      have hdk : sbA.mem (sbA.arrEnv 1) k = 0 := by
        split_ifs at hCond with h
        · exact h
        · omega
      simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hOrig1 ⟨k, hkn⟩] at hIdx
      exact hNo ⟨k, hkn⟩ hdk (Fin.ext hIdx))
    exact ho.trans (hst1PresSt compSol v.1 (hStA6 ▸ hStNA 6 (by decide)))
  -- Step (c): `call lubyColorCompactProg`
  let scC : PRAMState :=
    { mem := st2.mem
      env := fun i ↦ ([WExpr.reg 4, WExpr.reg 3].map
        (WExpr.eval w st2.mem st2.arrEnv st2.env)).getD i 0
      arrEnv := fun i ↦ st2.arrEnv ([8, 9, 10, 11, 13, 14, 12].getD i 0)
      scope := st2.nextArr :: st2.scope
      nextArr := 0 }
  have hscC_0 : scC.env 0 = n_r := by simp [scC, st2, hst1E.2.2]
  have hscC_a : scC.arrEnv 0 = st2.arrEnv 8 ∧ scC.arrEnv 1 = st2.arrEnv 9 ∧
      scC.arrEnv 2 = st2.arrEnv 10 ∧ scC.arrEnv 3 = st2.arrEnv 11 ∧
      scC.arrEnv 4 = st2.arrEnv 13 ∧ scC.arrEnv 5 = st2.arrEnv 14 ∧
      scC.arrEnv 6 = st2.arrEnv 12 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCSR_scC : CSRGraph Hr w scC.mem (scC.arrEnv 0) (scC.arrEnv 1) := by
    have hM0 := hst2_stM 8 (by decide); have hM1 := hst2_stM 9 (by decide)
    exact ⟨by rw [hscC_a.1]; change st2.mem (st2.arrEnv 8) 0 = 0
              rw [hM0 0]; exact hCSRr.off_zero,
      fun v ↦ by
        rw [hscC_a.1]; change st2.mem (st2.arrEnv 8) _ = st2.mem (st2.arrEnv 8) _ + _
        rw [hM0 _, hM0 _]; exact hCSRr.off_succ v,
      by rw [hscC_a.1]; change st2.mem (st2.arrEnv 8) n_r < 2 ^ w
         rw [hM0 _]; exact hCSRr.total_lt,
      hCSRr.n_lt,
      fun v k a b ↦ by
        rw [hscC_a.1] at a b; rw [hscC_a.2.1]
        change st2.mem (st2.arrEnv 8) v.1 ≤ k at a
        change k < st2.mem (st2.arrEnv 8) (v.1 + 1) at b
        rw [hM0] at a b
        change ∃ h, Hr.Adj v ⟨st2.mem (st2.arrEnv 9) k, h⟩
        rw [hM1 k]; exact hCSRr.adj_mem v k a b,
      fun v k₁ k₂ a b c d e ↦ by
        rw [hscC_a.1] at a b c d; rw [hscC_a.2.1] at e
        change st2.mem (st2.arrEnv 8) v.1 ≤ k₁ at a
        change k₁ < st2.mem (st2.arrEnv 8) (v.1 + 1) at b
        change st2.mem (st2.arrEnv 8) v.1 ≤ k₂ at c
        change k₂ < st2.mem (st2.arrEnv 8) (v.1 + 1) at d
        change st2.mem (st2.arrEnv 9) k₁ = st2.mem (st2.arrEnv 9) k₂ at e
        rw [hM0] at a b c d; rw [hM1 k₁, hM1 k₂] at e
        exact hCSRr.adj_nodup v k₁ k₂ a b c d e⟩
  have hPal_scC : SortedPalette Hr w totalPal scC.mem (scC.arrEnv 2) (scC.arrEnv 3) := by
    have hM2 := hst2_stM 10 (by decide); have hM3 := hst2_stM 11 (by decide)
    exact ⟨by rw [hscC_a.2.2.1]; change st2.mem (st2.arrEnv 10) 0 = 0
              rw [hM2 0]; exact hPalr.off_zero,
      fun v ↦ by rw [hscC_a.2.2.1]
                 change st2.mem (st2.arrEnv 10) _ = st2.mem (st2.arrEnv 10) _ + _
                 rw [hM2 _, hM2 _]; exact hPalr.off_succ v,
      by rw [hscC_a.2.2.1]; change st2.mem (st2.arrEnv 10) n_r < 2 ^ w
         rw [hM2 _]; exact hPalr.total_lt,
      fun v i j a b c ↦ by
        rw [hscC_a.2.2.1] at a c; rw [hscC_a.2.2.2.1]
        change st2.mem (st2.arrEnv 10) v.1 ≤ i at a
        change j < st2.mem (st2.arrEnv 10) (v.1 + 1) at c
        rw [hM2] at a c
        change st2.mem (st2.arrEnv 11) i < st2.mem (st2.arrEnv 11) j
        rw [hM3 i, hM3 j]; exact hPalr.strict_inc v i j a b c,
      fun v i a b ↦ by
        rw [hscC_a.2.2.1] at a b; rw [hscC_a.2.2.2.1]
        change st2.mem (st2.arrEnv 10) v.1 ≤ i at a
        change i < st2.mem (st2.arrEnv 10) (v.1 + 1) at b
        rw [hM2] at a b
        change st2.mem (st2.arrEnv 11) i < totalPal
        rw [hM3 i]; exact hPalr.color_lt v i a b⟩
  rcases eval_lubyColorCompactProg (w := w) (n_r := n_r) (colorBound := totalPal)
      (H := Hr) (s := scC) hw (by omega) (by omega) hscC_0
      (fun idx hidx hA ↦ by
        have hL := AllocUnder.of_child hA
        have hMono : ∀ q ∈ [8, 9, 10, 11, 12],
            ¬ AllocUnder st2.scope st2.nextArr (st.arrEnv q) := fun q hq hAq ↦
          hStNA q (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
            rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp)
            (AllocUnder.mono (by rw [hst2Nx]; omega) (hst2Sc ▸ hSc.symm ▸ hAq))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
        rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hMono 8 (by decide) (hst1A.2.2.1 ▸ hscC_a.1 ▸ hL)
        · exact hMono 9 (by decide) (hst1A.2.2.2.1 ▸ hscC_a.2.1 ▸ hL)
        · exact hMono 10 (by decide) (hst1A.2.2.2.2.1 ▸ hscC_a.2.2.1 ▸ hL)
        · exact hMono 11 (by decide) (hst1A.2.2.2.2.2.1 ▸ hscC_a.2.2.2.1 ▸ hL)
        · exact not_allocUnder_succ_of_child (hsbA_alloc 0 (by decide))
            (hst1A.2.2.2.2.2.2.2.1 ▸ hscC_a.2.2.2.2.1 ▸ hL)
        · exact not_allocUnder_succ_of_child (hsbA_alloc 1 (by decide))
            (hst1A.2.2.2.2.2.2.2.2 ▸ hscC_a.2.2.2.2.2.1 ▸ hL)
        · exact hMono 12 (by decide) (hst1A.2.2.2.2.2.2.1 ▸ hscC_a.2.2.2.2.2.2 ▸ hL))
      hCSR_scC hPal_scC
      (fun v hv ↦ by
        rw [hscC_a.2.2.2.2.1]; change st2.mem (st2.arrEnv 13) v < totalPal
        rw [hst2_col v]; exact hst1A.2.2.2.2.2.2.2.1 ▸ hColFit1 v hv)
      (fun v hv ↦ by
        rw [hscC_a.2.2.2.2.2.1]; change st2.mem (st2.arrEnv 14) v ≤ 1
        rw [hst2_drop v]; exact hDrop01 v hv)
      (fun v hv ↦ by
        rw [hscC_a.2.2.2.2.2.2]; change st2.mem (st2.arrEnv 12) v < 2 ^ w
        rw [hst2_stM 12 (by decide) v, hOrigr ⟨v, hv⟩]
        have := (emb ⟨v, hv⟩).isLt; omega) with
    ⟨sbC, WC, DC, _, _, hEbC, _, _, hsbC_e0, hsbC_alloc, hsbC_pres, hCSR_next, hPal_next,
      hOrig_next, hPalSrc_next, hWC, hDC⟩
  have hCallC := Eval.call (mode := .crew) (w := w)
    (argExprs := [.reg 4, .reg 3]) (arrArgs := [8, 9, 10, 11, 13, 14, 12])
    (retRegs := [4]) (retArrs := [8, 9, 10, 11, 12])
    (body := lubyColorCompactProg) (s := st2)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by change st1.env 4 < 2 ^ w; rw [hst1E.2.2]; omega)
      · exact WExpr.fits_reg (by change st1.env 3 < 2 ^ w; rw [hst1E.2.1]; omega)) hEbC
  set st3 : PRAMState :=
    { st2 with
      mem := sbC.mem
      env := writeRegs st2.env [4] ((List.range 1).map sbC.env)
      arrEnv := writeRegs st2.arrEnv [8, 9, 10, 11, 12] ((List.range 5).map sbC.arrEnv)
      nextArr := st2.nextArr + 1 }
  have hst3Sc : st3.scope = s.scope := hst2Sc
  have hst3Nx : st3.nextArr = st.nextArr + 2 := rfl
  have hst3Pres2 : ∀ aid j, ¬ AllocUnder st2.scope st2.nextArr aid →
      st3.mem aid j = st2.mem aid j :=
    fun aid j hNA ↦ hsbC_pres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  have hst3Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid →
      st3.mem aid j = s.mem aid j := fun aid j hNA ↦
    (hst3Pres2 aid j fun hA ↦
      hNA (AllocUnder.mono (by rw [hst2Nx]; omega) (hst2Sc ▸ hA))).trans (hst2Pres0 aid j hNA)
  have hst3CompSol : ∀ j, st3.mem compSol j = st2.mem compSol j := fun j ↦
    hst3Pres2 compSol j fun hA ↦ hStNA 6 (by decide)
      (hStA6.symm ▸ AllocUnder.mono (by rw [hst2Nx]; omega) (hst2Sc ▸ hSc.symm ▸ hA))
  have hst3Rank : ∀ j, st3.mem rankToOrig j = sComp.mem rankToOrig j := fun j ↦ by
    rw [hst3Pres2 rankToOrig j fun hA ↦ hStNA 5 (by decide)
          (hStA5.symm ▸ AllocUnder.mono (by rw [hst2Nx]; omega) (hst2Sc ▸ hSc.symm ▸ hA)),
        hst2PresNe6 rankToOrig j hNe56,
        hst1PresSt rankToOrig j (hStA5 ▸ hStNA 5 (by decide))]
    exact hStRank j
  have hst3A : st3.arrEnv 5 = rankToOrig ∧ st3.arrEnv 6 = compSol ∧
      st3.arrEnv 8 = sbC.arrEnv 0 ∧ st3.arrEnv 9 = sbC.arrEnv 1 ∧
      st3.arrEnv 10 = sbC.arrEnv 2 ∧ st3.arrEnv 11 = sbC.arrEnv 3 ∧
      st3.arrEnv 12 = sbC.arrEnv 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [st3, st2, List.range_succ, hst1A.1, hst1A.2.1]
  let Pv : ℕ → Bool := fun v ↦ decide (scC.mem (scC.arrEnv 5) v = 1)
  have hPvEq : Pv = fun v ↦ decide (sbA.mem (sbA.arrEnv 1) v = 1) := by
    funext v; simp only [Pv, hscC_a.2.2.2.2.2.1]
    exact congrArg (fun x ↦ decide (x = 1)) (hst2_drop v)
  set n_next := filterCount Pv n_r
  let embNext : Fin n_next → Fin n' := fun k ↦ emb (dropEmb Pv n_r k)
  have hNnextLe : n_next ≤ n_r := by
    rw [show n_next = filterCount Pv n_r from rfl, hPvEq, filterCount_eq_card_fin]
    simpa using Finset.card_le_univ (Finset.univ.filter fun v : Fin n_r ↦
      sbA.mem (sbA.arrEnv 1) v.1 = 1)
  have hDecayNext : 8 ^ (r + 1) * n_next ≤ 5 ^ (r + 1) * n' := by
    have h8 : 8 * n_next ≤ 5 * n_r := by
      rw [show n_next = filterCount Pv n_r from rfl, hPvEq, filterCount_eq_card_fin]
      exact hDropCard
    calc 8 ^ (r + 1) * n_next = 8 ^ r * (8 * n_next) := by ring
      _ ≤ 8 ^ r * (5 * n_r) := Nat.mul_le_mul_left _ h8
      _ = 5 * (8 ^ r * n_r) := by ring
      _ ≤ 5 * (5 ^ r * n') := Nat.mul_le_mul_left _ hDecay
      _ = 5 ^ (r + 1) * n' := by ring
  have hNotInNext : ∀ k0 : Fin n_r, (∀ k' : Fin n_next, embNext k' ≠ emb k0) →
      sbA.mem (sbA.arrEnv 1) k0.1 = 0 := fun k0 hNo ↦ by
    have hd := hDrop01 k0.1 k0.isLt
    by_contra hne0
    have h1 : sbA.mem (sbA.arrEnv 1) k0.1 = 1 := by omega
    have hPk0 : Pv k0.1 = true := by rw [hPvEq]; simp [h1]
    exact hNo ⟨filterCount Pv k0.1, filterCount_lt_of_true k0.isLt hPk0⟩
      (by dsimp only [embNext]; congr 1; exact Fin.ext (dropEmb_filterCount Pv k0.isLt hPk0))
  have hPalInvNext : ∀ k : Fin n_next, ∀ p,
      st3.mem (st3.arrEnv 10) k.1 ≤ p → p < st3.mem (st3.arrEnv 10) (k.1 + 1) →
      (∃ i, s.mem (s.arrEnv 2) (embNext k).1 ≤ i ∧
        i < s.mem (s.arrEnv 2) ((embNext k).1 + 1) ∧
        st3.mem (st3.arrEnv 11) p = sComp.mem compPal i) ∧
      (∀ u : Fin n', H.Adj (embNext k) u → (∀ k' : Fin n_next, embNext k' ≠ u) →
        st3.mem (st3.arrEnv 11) p ≠ st3.mem compSol u.1) := fun k p hp1 hp2 ↦ by
    rw [hst3A.2.2.2.2.1] at hp1 hp2; rw [hst3A.2.2.2.2.2.1]
    rcases hPalSrc_next k p hp1 hp2 with ⟨⟨i, hi1, hi2, hEq⟩, hNeKeep⟩
    rw [hscC_a.2.2.1] at hi1 hi2; rw [hscC_a.2.2.2.1] at hEq
    change st2.mem (st2.arrEnv 10) (dropEmb Pv n_r k).1 ≤ i at hi1
    change i < st2.mem (st2.arrEnv 10) ((dropEmb Pv n_r k).1 + 1) at hi2
    rw [hst2_stM 10 (by decide)] at hi1 hi2
    have hEq' : sbC.mem (sbC.arrEnv 3) p = st.mem (st.arrEnv 11) i :=
      hEq.trans (hst2_stM 11 (by decide) i)
    rcases hPalInv (dropEmb Pv n_r k) i hi1 hi2 with ⟨hInit, hOldAdj⟩
    refine ⟨by rcases hInit with ⟨i0, a, b, c⟩; exact ⟨i0, a, b, hEq'.trans c⟩,
      fun u hadj hNoNext ↦ ?_⟩
    rw [hst3CompSol u.1]
    by_cases hInR : ∃ k0 : Fin n_r, emb k0 = u
    · rcases hInR with ⟨k0, rfl⟩
      have hdk0 : sbA.mem (sbA.arrEnv 1) k0.1 = 0 := hNotInNext k0 hNoNext
      rw [hCompSolWr k0 hdk0]
      have hNe := hNeKeep k0 hadj (by
        rw [hscC_a.2.2.2.2.2.1]; change st2.mem (st2.arrEnv 14) k0.1 = 0
        rw [hst2_drop k0.1]; exact hdk0)
      rw [hscC_a.2.2.2.2.1] at hNe
      change sbC.mem (sbC.arrEnv 3) p ≠ st2.mem (st2.arrEnv 13) k0.1 at hNe
      rw [hst2_col k0.1] at hNe
      exact hNe
    · push Not at hInR
      rw [hCompSolKeep u fun k0 _ ↦ hInR k0, hEq']
      exact hOldAdj u hadj hInR
  have hDonePalNext : ∀ v : Fin n', (∀ k : Fin n_next, embNext k ≠ v) →
      ∃ i, s.mem (s.arrEnv 2) v.1 ≤ i ∧ i < s.mem (s.arrEnv 2) (v.1 + 1) ∧
        st3.mem compSol v.1 = sComp.mem compPal i := fun v hNoNext ↦ by
    rw [hst3CompSol v.1]
    by_cases hInR : ∃ k0 : Fin n_r, emb k0 = v
    · rcases hInR with ⟨k0, rfl⟩
      have hdk0 := hNotInNext k0 hNoNext
      rw [hCompSolWr k0 hdk0]
      rcases hColPal k0 with ⟨p, hp1, hp2, hcolEq⟩
      rcases (hPalInv k0 p hp1 hp2).1 with ⟨i, hi1, hi2, hiEq⟩
      exact ⟨i, hi1, hi2, hcolEq.trans hiEq⟩
    · push Not at hInR
      rw [hCompSolKeep v fun k0 _ ↦ hInR k0]
      exact hDonePal v hInR
  have hDoneAdjNext : ∀ u v : Fin n', H.Adj u v →
      (∀ k : Fin n_next, embNext k ≠ u) → (∀ k : Fin n_next, embNext k ≠ v) →
      st3.mem compSol u.1 ≠ st3.mem compSol v.1 := fun u v hadj hNu hNv ↦ by
    rw [hst3CompSol u.1, hst3CompSol v.1]
    by_cases huR : ∃ ku : Fin n_r, emb ku = u <;> by_cases hvR : ∃ kv : Fin n_r, emb kv = v
    · rcases huR with ⟨ku, rfl⟩; rcases hvR with ⟨kv, rfl⟩
      have hdu := hNotInNext ku hNu; have hdv := hNotInNext kv hNv
      rw [hCompSolWr ku hdu, hCompSolWr kv hdv]
      exact hProper ku kv hadj hdu hdv
    · rcases huR with ⟨ku, rfl⟩; push Not at hvR
      have hdu := hNotInNext ku hNu
      rw [hCompSolWr ku hdu, hCompSolKeep v fun k0 _ ↦ hvR k0]
      rcases hColPal ku with ⟨p, hp1, hp2, hcolEq⟩
      rw [hcolEq]; exact (hPalInv ku p hp1 hp2).2 v hadj hvR
    · rcases hvR with ⟨kv, rfl⟩; push Not at huR
      have hdv := hNotInNext kv hNv
      rw [hCompSolKeep u fun k0 _ ↦ huR k0, hCompSolWr kv hdv]
      rcases hColPal kv with ⟨p, hp1, hp2, hcolEq⟩
      rw [hcolEq]; exact ((hPalInv kv p hp1 hp2).2 u hadj.symm huR).symm
    · push Not at huR hvR
      rw [hCompSolKeep u fun k0 _ ↦ huR k0, hCompSolKeep v fun k0 _ ↦ hvR k0]
      exact hDoneAdj u v hadj huR hvR
  have hWD := sub_round_work_depth_bounds hn' hLpos hNrLe hmrLe hBLe
    (Nat.clog_mono_right 2 (show n_r + 2 ≤ n + 2 by omega)) hTLe
    (Nat.clog_mono_right 2 (show n_r + 1 ≤ n + 2 by omega))
    (clog_le_two_mul (by
      have : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
      have : n' * n' ≤ n * n := Nat.mul_le_mul hn'n hn'n
      omega))
    hPal2Le hWA hWC hDA hDC
  have hAlC : ∀ q ∈ [0, 1, 2, 3, 4],
      AllocUnder ((st.nextArr + 1) :: s.scope) 0 (sbC.arrEnv q) := fun q hq ↦ by
    simpa [scC, hst2Sc, hst2Nx] using hsbC_alloc q hq
  refine ⟨st3, _, _, _, _, Eval.seq hCallA (Eval.seq hEbB hCallC),
    hst3Sc, by omega, by simp [st3, st2, hst1E.1],
    by simp [st3, st2, hst1E.2.1], hst3A.1, hst3A.2.1,
    fun idx hidx ↦ by
      rw [hst3Sc, hst3Nx]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
      rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hst3A.1]; exact fun hA ↦ hStNA 5 (by decide)
          (hStA5.symm ▸ AllocUnder.mono (by omega) (hSc.symm ▸ hA))
      · rw [hst3A.2.1]; exact fun hA ↦ hStNA 6 (by decide)
          (hStA6.symm ▸ AllocUnder.mono (by omega) (hSc.symm ▸ hA))
      · rw [hst3A.2.2.1]; exact not_allocUnder_succ_of_child (hAlC 0 (by decide))
      · rw [hst3A.2.2.2.1]; exact not_allocUnder_succ_of_child (hAlC 1 (by decide))
      · rw [hst3A.2.2.2.2.1]; exact not_allocUnder_succ_of_child (hAlC 2 (by decide))
      · rw [hst3A.2.2.2.2.2.1]; exact not_allocUnder_succ_of_child (hAlC 3 (by decide))
      · rw [hst3A.2.2.2.2.2.2]; exact not_allocUnder_succ_of_child (hAlC 4 (by decide)),
    fun idx hidx hEq ↦ by
      have hAl : AllocUnder st.scope st.nextArr (st3.arrEnv idx) := by
        have hCh : AllocUnder st2.scope st2.nextArr (st3.arrEnv idx) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
          rcases hidx with rfl | rfl | rfl | rfl | rfl
          · rw [hst3A.2.2.1]; exact AllocUnder.of_child (hsbC_alloc 0 (by decide))
          · rw [hst3A.2.2.2.1]; exact AllocUnder.of_child (hsbC_alloc 1 (by decide))
          · rw [hst3A.2.2.2.2.1]; exact AllocUnder.of_child (hsbC_alloc 2 (by decide))
          · rw [hst3A.2.2.2.2.2.1]; exact AllocUnder.of_child (hsbC_alloc 3 (by decide))
          · rw [hst3A.2.2.2.2.2.2]; exact AllocUnder.of_child (hsbC_alloc 4 (by decide))
        exact AllocUnder.mono (by rw [hst2Nx]; omega) (hst2Sc ▸ hSc.symm ▸ hCh)
      exact hStNA 6 (by decide) (hStA6.symm ▸ hEq ▸ hAl),
    hst3Pres0, hst3Rank,
    ⟨n_next, embNext,
      by simp [st3, List.range_one, hsbC_e0, n_next, Pv],
      le_trans hNnextLe hNrLe, hDecayNext, hInj.comp (dropEmb_injective Pv n_r),
      by rw [hst3A.2.2.1, hst3A.2.2.2.1]; exact hCSR_next,
      by rw [hst3A.2.2.2.2.1, hst3A.2.2.2.2.2.1]; exact hPal_next,
      fun k ↦ by
        rw [hst3A.2.2.2.2.2.2]
        change sbC.mem (sbC.arrEnv 4) k.1 = _
        rw [hOrig_next k, hscC_a.2.2.2.2.2.2]
        change st2.mem (st2.arrEnv 12) (dropEmb Pv n_r k).1 = _
        rw [hst2_stM 12 (by decide) _, hOrigr (dropEmb Pv n_r k)],
      hPalInvNext, hDonePalNext, hDoneAdjNext⟩,
    by have hL1 : (WExpr.reg 4).eval w st1.mem st1.arrEnv st1.env = n_r := hst1E.2.2
       rw [hL1]
       simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop,
           List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
       have hWD1 : WA + 20 * max 1 n_r + WC + 40 ≤ 3050000 * (n' + m') * L ^ 2 := hWD.1
       omega,
    by simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop,
           List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
       have hWD2 : DA + DC + 40 ≤ 800000 * L ^ 4 := hWD.2
       omega⟩

private theorem eval_lubyColoringSubLoopProg {w n' n : ℕ} {H : SimpleGraph (Fin n')}
    [DecidableRel H.Adj] {s sComp s0 : PRAMState} {compPal rankToOrig compSol : ArrId}
    (hw : 4 ≤ w) (hn' : 1 ≤ n') (hn'n : n' ≤ n)
    (hWord : 16000000 * ((n + 2) ^ 14 + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hSc0 : s0.scope = s.scope) (hNx0 : s.nextArr < s0.nextArr)
    (hE0 : s0.env 0 = n') (hE3 : s0.env 3 = n' + 2 * H.edgeFinset.card)
    (hE4 : s0.env 4 = n') (hE5 : s0.env 5 = 2 * Nat.clog 2 (n' + 1) + 2)
    (hA5 : s0.arrEnv 5 = rankToOrig) (hA6 : s0.arrEnv 6 = compSol)
    (hAlloc6 : AllocUnder s.scope s.nextArr compSol)
    (hNA0 : ∀ r ∈ [5, 6, 8, 9, 10, 11, 12], ¬ AllocUnder s0.scope s0.nextArr (s0.arrEnv r))
    (hNe56 : rankToOrig ≠ compSol)
    (hNe6_0 : ∀ r ∈ [8, 9, 10, 11, 12], s0.arrEnv r ≠ compSol)
    (hPres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s0.mem aid j = s.mem aid j)
    (hRank0 : ∀ j, s0.mem rankToOrig j = sComp.mem rankToOrig j)
    (hCSR0 : CSRGraph H w s0.mem (s0.arrEnv 8) (s0.arrEnv 9))
    (hPalS0 : SortedPalette H w (n' + 2 * H.edgeFinset.card) s0.mem (s0.arrEnv 10) (s0.arrEnv 11))
    (hOrig0 : ∀ k : Fin n', s0.mem (s0.arrEnv 12) k.1 = k.1)
    (hPalMatch0 : ∀ k : Fin n', ∀ p,
      s0.mem (s0.arrEnv 10) k.1 ≤ p → p < s0.mem (s0.arrEnv 10) (k.1 + 1) →
      ∃ i, s.mem (s.arrEnv 2) k.1 ≤ i ∧ i < s.mem (s.arrEnv 2) (k.1 + 1) ∧
        s0.mem (s0.arrEnv 11) p = sComp.mem compPal i) :
    let m' := H.edgeFinset.card
    let L := Nat.clog 2 (n + 2)
    ∃ sF W D R T,
      Eval .crew w lubyColoringSubLoopProg s0 sF W D R T ∧
      sF.scope = s.scope ∧ s.nextArr < sF.nextArr ∧
      sF.env 0 = n' ∧ sF.arrEnv 5 = rankToOrig ∧ sF.arrEnv 6 = compSol ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → sF.mem aid j = s.mem aid j) ∧
      (∀ j, sF.mem rankToOrig j = sComp.mem rankToOrig j) ∧
      (∀ v : Fin n', ∃ i, s.mem (s.arrEnv 2) v.1 ≤ i ∧ i < s.mem (s.arrEnv 2) (v.1 + 1) ∧
        sF.mem compSol v.1 = sComp.mem compPal i) ∧
      (∀ u v : Fin n', H.Adj u v → sF.mem compSol u.1 ≠ sF.mem compSol v.1) ∧
      W ≤ 12500000 * (n' + m') * L ^ 3 ∧
      D ≤ 3500000 * L ^ 5 := by
  intro m' L
  set totalPal := n' + 2 * m'
  have h2m' : 2 * m' ≤ n' * n' := two_mul_edges_le_sq H
  have hB0 := sub_word_and_log_bounds hn' hn'n h2m' (le_refl n') (le_refl m') hWord
  rcases hB0 with ⟨hLpos, _, hBnd16, _, hBLe, _, _⟩
  let Rrounds := 2 * Nat.clog 2 (n' + 1) + 2
  have hRLe : Rrounds ≤ 4 * L := by
    have h1 : Nat.clog 2 (n' + 1) ≤ L := Nat.clog_mono_right 2 (by omega)
    omega
  have hRLtW : Rrounds < 2 ^ w := by
    have : Rrounds ≤ 4 * (n + 2) := by
      have : L ≤ n + 2 := (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt Nat.lt_two_pow_self)
      omega
    have : (n + 2) ≤ (n + 2) ^ 14 := by
      simpa using Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega) (show 1 ≤ 14 by omega)
    omega
  let Inv : ℕ → PRAMState → Prop := fun r st ↦
    st.scope = s.scope ∧ s0.nextArr ≤ st.nextArr ∧
    st.env 0 = n' ∧ st.env 3 = totalPal ∧
    st.arrEnv 5 = rankToOrig ∧ st.arrEnv 6 = compSol ∧
    (∀ idx ∈ [5, 6, 8, 9, 10, 11, 12], ¬ AllocUnder st.scope st.nextArr (st.arrEnv idx)) ∧
    (∀ idx ∈ [8, 9, 10, 11, 12], st.arrEnv idx ≠ compSol) ∧
    (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid j = s.mem aid j) ∧
    (∀ j, st.mem rankToOrig j = sComp.mem rankToOrig j) ∧
    ∃ (n_r : ℕ) (emb : Fin n_r → Fin n'),
      st.env 4 = n_r ∧ n_r ≤ n' ∧ 8 ^ r * n_r ≤ 5 ^ r * n' ∧ Function.Injective emb ∧
      CSRGraph (H.comap emb) w st.mem (st.arrEnv 8) (st.arrEnv 9) ∧
      SortedPalette (H.comap emb) w totalPal st.mem (st.arrEnv 10) (st.arrEnv 11) ∧
      (∀ k : Fin n_r, st.mem (st.arrEnv 12) k.1 = (emb k).1) ∧
      (∀ k : Fin n_r, ∀ p,
        st.mem (st.arrEnv 10) k.1 ≤ p → p < st.mem (st.arrEnv 10) (k.1 + 1) →
        (∃ i, s.mem (s.arrEnv 2) (emb k).1 ≤ i ∧ i < s.mem (s.arrEnv 2) ((emb k).1 + 1) ∧
          st.mem (st.arrEnv 11) p = sComp.mem compPal i) ∧
        (∀ u : Fin n', H.Adj (emb k) u → (∀ k' : Fin n_r, emb k' ≠ u) →
          st.mem (st.arrEnv 11) p ≠ st.mem compSol u.1)) ∧
      (∀ v : Fin n', (∀ k : Fin n_r, emb k ≠ v) →
        ∃ i, s.mem (s.arrEnv 2) v.1 ≤ i ∧ i < s.mem (s.arrEnv 2) (v.1 + 1) ∧
          st.mem compSol v.1 = sComp.mem compPal i) ∧
      (∀ u v : Fin n', H.Adj u v →
        (∀ k : Fin n_r, emb k ≠ u) → (∀ k : Fin n_r, emb k ≠ v) →
        st.mem compSol u.1 ≠ st.mem compSol v.1)
  have hInv0 : Inv 0 s0 := by
    refine ⟨hSc0, le_refl _, hE0, hE3, hA5, hA6, hNA0, hNe6_0, hPres0, hRank0, n', id, hE4,
      le_refl _, by simp, Function.injective_id, hCSR0, hPalS0, hOrig0,
      fun k p h1 h2 ↦ ⟨hPalMatch0 k p h1 h2, fun u _ hNo ↦ False.elim (hNo u rfl)⟩,
      fun v hNo ↦ False.elim (hNo v rfl), fun u _ _ hNo _ ↦ False.elim (hNo u rfl)⟩
  let Wstep : ℕ := 3050000 * (n' + m') * L ^ 2
  let Dstep : ℕ := 800000 * L ^ 4
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 14) (countExpr := .reg 5)
      (body := .ifNz (.reg 4) lubyColoringSubStepProg .skip)
      (s := s0) (WExpr.fits_reg (by rw [hE5]; exact hRLtW)) Inv (fun _ ↦ Wstep) (fun _ ↦ Dstep)
      (fun _ _ ↦ True) (fun _ _ ↦ True) hInv0
      (fun r hr st hI ↦ by
        have hrR : r < Rrounds := by simpa [hE5] using hr
        rcases hI with ⟨hSc, hNx, hStE0, hStE3, hStA5, hStA6, hStNA, hStNe6, hStPres0, hStRank,
          n_r, emb, hStE4, hNrLe, hDecay, hInj, hCSRr, hPalr, hOrigr, hPalInv, hDonePal, hDoneAdj⟩
        let st0 := st.setReg 14 r
        have hst0E4 : st0.env 4 = n_r := by simp [st0, hStE4]
        have hst0E3 : st0.env 3 = totalPal := by simp [st0, hStE3]
        have hst0E0 : st0.env 0 = n' := by simp [st0, hStE0]
        have hFit4 : (WExpr.reg 4).Fits w st0.mem st0.arrEnv st0.env :=
          WExpr.fits_reg (by rw [hst0E4]; omega)
        by_cases hnr0 : n_r = 0
        · have hSkip : Eval .crew w .skip st0 st0 0 0 (fun _ ↦ False) (fun _ ↦ False) :=
            Eval.skip st0
          have hIf := Eval.ifNz_false (pThen := lubyColoringSubStepProg) (pElse := .skip) hFit4
            (by rw [WExpr.eval_reg, hst0E4, hnr0]) hSkip
          refine ⟨by omega, st0, _, _, _, _, hIf,
            ⟨hSc, hNx, hst0E0, hst0E3, hStA5, hStA6, hStNA, hStNe6, hStPres0, hStRank,
             n_r, emb, hst0E4, hNrLe, by simp [hnr0], hInj, hCSRr, hPalr, hOrigr,
             hPalInv, hDonePal, hDoneAdj⟩,
            by simp only [WExpr.cost_reg, Wstep]
               have h1 : 1 ≤ (n' + m') * L ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos hLpos)
               have h2 : 3050000 * (n' + m') * L ^ 2 = 3050000 * ((n' + m') * L ^ 2) := by ring
               omega,
            by simp only [WExpr.cost_reg, Dstep]; have : 1 ≤ L ^ 4 := Nat.pow_pos hLpos; omega,
            fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
        · rcases eval_lubyColoringSubStepProg (r := r) (s := s) (sComp := sComp) (st := st)
              (compPal := compPal) (rankToOrig := rankToOrig) (compSol := compSol) (emb := emb)
              hw hn' hn'n (by omega) hWord hAlloc6 hNe56 hSc (by omega) hStE0 hStE3 hStE4
              hStA5 hStA6 hStNA hStNe6 hStPres0 hStRank hNrLe hDecay hInj hCSRr hPalr hOrigr
              hPalInv hDonePal hDoneAdj with
            ⟨st3, Wb, Db, _, _, hBody, hst3Sc, hst3Nx, hst3E0, hst3E3, hst3A5, hst3A6, hst3NA,
              hst3Ne6, hst3Pres0, hst3Rank, hExNext, hWb, hDb⟩
          have hIf := Eval.ifNz_true (pElse := .skip) hFit4
            (by rw [WExpr.eval_reg, hst0E4]; omega) hBody
          refine ⟨by omega, st3, _, _, _, _, hIf,
            ⟨hst3Sc, by omega, hst3E0, hst3E3, hst3A5, hst3A6, hst3NA, hst3Ne6, hst3Pres0,
             hst3Rank, hExNext⟩,
            by simp only [WExpr.cost_reg, Wstep]
               change Wb + 2 ≤ 3050000 * (n' + m') * L ^ 2 at hWb; omega,
            by simp only [WExpr.cost_reg, Dstep]
               change Db + 2 ≤ 800000 * L ^ 4 at hDb; omega,
            fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩) with
    ⟨sF, Wf, Df, Rf, Tf, hLoop, hInvF, hWf, hDf, _, _⟩
  rcases hInvF with ⟨hFSc, hFNx, hFE0, _, hFA5, hFA6, _, _, hFPres0, hFRank,
    n_F, embF, _, _, hDecayF, _, _, _, _, _, hDonePalF, hDoneAdjF⟩
  have hCount : WExpr.eval w s0.mem s0.arrEnv s0.env (.reg 5) = Rrounds := by
    simp [hE5, Rrounds]
  rw [hCount] at hDecayF hWf hDf
  have hnF0 : n_F = 0 := five_eighths_pow_zero (le_refl Rrounds) hDecayF
  have hNoF : ∀ v : Fin n', ∀ k : Fin n_F, embF k ≠ v := fun _ k ↦ absurd k.isLt (by omega)
  refine ⟨sF, Wf, Df, Rf, Tf, hLoop, hFSc, by omega, hFE0, hFA5, hFA6, hFPres0, hFRank,
    fun v ↦ hDonePalF v (hNoF v), fun u v hadj ↦ hDoneAdjF u v hadj (hNoF u) (hNoF v), ?_, ?_⟩
  · have hSum : ∑ _i ∈ Finset.range Rrounds, Wstep = Rrounds * Wstep := by simp
    rw [hSum] at hWf
    have h1 : Rrounds * Wstep ≤ 4 * L * Wstep := Nat.mul_le_mul_right Wstep hRLe
    have h2 : 4 * L * Wstep = 12200000 * ((n' + m') * L ^ 3) := by simp only [Wstep]; ring
    have h3 : Rrounds ≤ 4 * ((n' + m') * L ^ 3) := by
      have : L ≤ (n' + m') * L ^ 3 := by
        calc L = 1 * L * 1 := by ring
          _ ≤ (n' + m') * L * L ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right L (by omega)) (Nat.pow_pos hLpos)
          _ = (n' + m') * L ^ 3 := by ring
      omega
    have h4 : 1 ≤ (n' + m') * L ^ 3 := Nat.mul_pos (by omega) (Nat.pow_pos hLpos)
    have h5 : 12500000 * (n' + m') * L ^ 3 = 12500000 * ((n' + m') * L ^ 3) := by ring
    simp at hWf
    omega
  · have hSum : ∑ _i ∈ Finset.range Rrounds, Dstep = Rrounds * Dstep := by simp
    rw [hSum] at hDf
    have h1 : Rrounds * Dstep ≤ 4 * L * Dstep := Nat.mul_le_mul_right Dstep hRLe
    have h2 : 4 * L * Dstep = 3200000 * L ^ 5 := by simp only [Dstep]; ring
    have h3 : 1 ≤ L ^ 5 := Nat.pow_pos hLpos
    have h4 : L ≤ L ^ 5 := by
      calc L = L * 1 := by ring
        _ ≤ L * L ^ 4 := Nat.mul_le_mul_left L (Nat.pow_pos hLpos)
        _ = L ^ 5 := by ring
    simp at hDf
    omega

private theorem eval_lubyColoringSubPrepProg {w n' n : ℕ} {H : SimpleGraph (Fin n')}
    [DecidableRel H.Adj] {s : PRAMState}
    (hw : 4 ≤ w) (hn' : 1 ≤ n') (hn'n : n' ≤ n)
    (hWord : 16000000 * ((n + 2) ^ 14 + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n')
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hPal : SortedPalette H w (2 ^ w) s.mem (s.arrEnv 2) (s.arrEnv 3)) :
    let m' := H.edgeFinset.card
    let totalPal := n' + 2 * m'
    let L := Nat.clog 2 (n + 2)
    ∃ (sComp s0 : PRAMState), ∃ W D R T,
      Eval .crew w lubyColoringSubPrepProg s s0 W D R T ∧
      s0.scope = s.scope ∧ s.nextArr < s0.nextArr ∧
      s0.env 0 = n' ∧ s0.env 3 = totalPal ∧ s0.env 4 = n' ∧
      s0.env 5 = 2 * Nat.clog 2 (n' + 1) + 2 ∧
      AllocUnder s.scope s.nextArr (s0.arrEnv 6) ∧
      (∀ r ∈ [5, 6, 8, 9, 10, 11, 12], ¬ AllocUnder s0.scope s0.nextArr (s0.arrEnv r)) ∧
      s0.arrEnv 5 ≠ s0.arrEnv 6 ∧
      (∀ r ∈ [8, 9, 10, 11, 12], s0.arrEnv r ≠ s0.arrEnv 6) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s0.mem aid j = s.mem aid j) ∧
      (∀ j, s0.mem (s0.arrEnv 5) j = sComp.mem (s0.arrEnv 5) j) ∧
      (∀ i < totalPal,
        sComp.mem (s0.arrEnv 11) i < totalPal ∧
        sComp.mem (s0.arrEnv 5) (sComp.mem (s0.arrEnv 11) i) = s.mem (s.arrEnv 3) i) ∧
      (∀ i₁ < totalPal, ∀ i₂ < totalPal,
        sComp.mem (s0.arrEnv 11) i₁ = sComp.mem (s0.arrEnv 11) i₂ ↔
          s.mem (s.arrEnv 3) i₁ = s.mem (s.arrEnv 3) i₂) ∧
      CSRGraph H w s0.mem (s0.arrEnv 8) (s0.arrEnv 9) ∧
      SortedPalette H w totalPal s0.mem (s0.arrEnv 10) (s0.arrEnv 11) ∧
      (∀ k : Fin n', s0.mem (s0.arrEnv 12) k.1 = k.1) ∧
      (∀ k : Fin n', ∀ p,
        s0.mem (s0.arrEnv 10) k.1 ≤ p → p < s0.mem (s0.arrEnv 10) (k.1 + 1) →
        ∃ i, s.mem (s.arrEnv 2) k.1 ≤ i ∧ i < s.mem (s.arrEnv 2) (k.1 + 1) ∧
          s0.mem (s0.arrEnv 11) p = sComp.mem (s0.arrEnv 11) i) ∧
      W ≤ 2400000 * (n' + m') * L ^ 3 ∧
      D ≤ 40000 * L ^ 5 := by
  intro m' totalPal L
  have h2m' : 2 * m' ≤ n' * n' := two_mul_edges_le_sq H
  rcases sub_word_and_log_bounds hn' hn'n h2m' (le_refl n') (le_refl m') hWord with
    ⟨hLpos, _, hBnd16, _, hBLe, _, _⟩
  -- Step 1: `call lubyCompressPalProg`
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([2, 3].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  rcases eval_lubyCompressPalProg (w := w) (n' := n') (H := H) (s := sc1) hw hBnd16
      (by simp [sc1, he0])
      (fun hA ↦ hFresh 2 (by decide) (AllocUnder.of_child hA))
      (fun hA ↦ hFresh 3 (by decide) (AllocUnder.of_child hA)) hPal with
    ⟨sb1, W1, D1, _, _, hEb1, _, _, hsb1E0, hsb1A0, hsb1A1, hsb1Pres, hPalC1, hComp1, hEq1,
      hW1, hD1⟩
  have hCall1 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [2, 3])
    (retRegs := [3]) (retArrs := [4, 5]) (body := lubyCompressPalProg) (s := s)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [he0]; omega)) hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [3] ((List.range 1).map sb1.env)
      arrEnv := writeRegs s.arrEnv [4, 5] ((List.range 2).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hs1Sc : s1.scope = s.scope := rfl
  have hs1Nx : s1.nextArr = s.nextArr + 1 := rfl
  have hs1Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hsb1Pres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs1E0 : s1.env 0 = n' := by simp [s1, List.range_one, he0]
  have hs1E3 : s1.env 3 = totalPal := by simp [s1, List.range_one, hsb1E0]; rfl
  have hs1A : s1.arrEnv 0 = s.arrEnv 0 ∧ s1.arrEnv 1 = s.arrEnv 1 ∧
      s1.arrEnv 2 = s.arrEnv 2 ∧ s1.arrEnv 4 = sb1.arrEnv 0 ∧ s1.arrEnv 5 = sb1.arrEnv 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [s1, List.range_succ]
  -- Steps 2–3: allocate `compSol` (`arr 6`) and `origId` (`arr 7`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 6) (var := 15)
      (countExpr := .reg 0) (valExpr := .const 0) (s := s1)
      (WExpr.fits_reg (by rw [hs1E0]; omega))
      (fun i hi ↦ by
        have hin : i < n' := by simpa [hs1E0] using hi
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨s2, hE2, hs2Sc, hs2Nx, hs2A6, hs2AOth, hs2E, _, hs2O, _, _⟩
  have hs2Pres1 : ∀ aid j, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid j = s1.mem aid j :=
    fun aid j hNA ↦ hs2O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 7) (var := 15)
      (countExpr := .reg 0) (valExpr := .reg 15) (s := s2)
      (WExpr.fits_reg (by rw [hs2E, hs1E0]; omega))
      (fun i hi ↦ by
        have hin : i < n' := by simpa [hs2E, hs1E0] using hi
        exact ⟨by omega, WExpr.fits_reg (by simp; omega)⟩) with
    ⟨s3, hE3, hs3Sc, hs3Nx, hs3A7, hs3AOth, hs3E, hs3W, hs3O, _, _⟩
  have hs3Sc' : s3.scope = s.scope := hs3Sc.trans (hs2Sc.trans hs1Sc)
  have hs3Nx' : s3.nextArr = s.nextArr + 3 := by omega
  have hs3Pres1 : ∀ aid j, ¬ AllocUnder s1.scope s1.nextArr aid → s3.mem aid j = s1.mem aid j :=
    fun aid j hNA ↦
      (hs3O aid j (AllocUnder.ne_of_not (fun hA ↦
        hNA (AllocUnder.mono (by omega) (hs2Sc ▸ hA))) (AllocUnder.self _ _))).trans
        (hs2Pres1 aid j hNA)
  have hs3Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs3Pres1 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) (hs1Sc ▸ hA))).trans
        (hs1Pres0 aid j hNA)
  -- Steps 4–9: set `reg 4 := n'`, copy `arr 8..12`
  let s4 := s3.setReg 4 n'
  have hE4 : Eval .crew w (.setReg 4 (.reg 0)) s3 s4 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by rw [hs3E, hs2E, hs1E0]; omega))
      (by simp only [WExpr.eval_reg, hs3E, hs2E, hs1E0]) (by funext q; rfl)
  let s5 := s4.setArr 8 (s4.arrEnv 0)
  have hE5 : Eval .crew w (.copyArrReg 8 0) s4 s5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 8 0 s4
  let s6 := s5.setArr 9 (s5.arrEnv 1)
  have hE6 : Eval .crew w (.copyArrReg 9 1) s5 s6 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 9 1 s5
  let s7 := s6.setArr 10 (s6.arrEnv 2)
  have hE7 : Eval .crew w (.copyArrReg 10 2) s6 s7 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 10 2 s6
  let s8 := s7.setArr 11 (s7.arrEnv 4)
  have hE8 : Eval .crew w (.copyArrReg 11 4) s7 s8 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 11 4 s7
  let s9 := s8.setArr 12 (s8.arrEnv 7)
  have hE9 : Eval .crew w (.copyArrReg 12 7) s8 s9 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 12 7 s8
  -- Step 10: `call ceilLog2Prog` on `n' + 1` → `reg 5 = Nat.clog 2 (n' + 1)`
  let sc10 : PRAMState :=
    { mem := s9.mem
      env := fun i ↦ ([WExpr.add (.reg 0) (.const 1)].map
        (WExpr.eval w s9.mem s9.arrEnv s9.env)).getD i 0
      arrEnv := fun i ↦ s9.arrEnv (([] : List ℕ).getD i 0)
      scope := s9.nextArr :: s9.scope
      nextArr := 0 }
  have hsc10_0 : sc10.env 0 = n' + 1 := by
    simp [sc10, s9, s8, s7, s6, s5, s4, hs3E, hs2E, hs1E0]
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := sc10) (by omega)
      (by rw [hsc10_0]; omega) with
    ⟨sb10, W10, D10, _, _, hEb10, hM10, _, _, _, hClogEq, _, hW10, hD10, _, _⟩
  rw [hsc10_0] at hClogEq hW10 hD10
  have hCall10 := Eval.call (mode := .crew) (w := w) (argExprs := [.add (.reg 0) (.const 1)])
    (arrArgs := []) (retRegs := [5, 6]) (retArrs := []) (body := ceilLog2Prog) (s := s9)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_add
        (WExpr.fits_reg (by
          simp [s9, s8, s7, s6, s5, s4, hs3E, hs2E, hs1E0]
          omega))
        (WExpr.fits_const (c := 1) (by omega))
        (by simp [s9, s8, s7, s6, s5, s4, hs3E, hs2E, hs1E0]; omega)) hEb10
  set s10 : PRAMState :=
    { s9 with
      mem := sb10.mem
      env := writeRegs s9.env [5, 6] ((List.range 2).map sb10.env)
      arrEnv := writeRegs s9.arrEnv [] ((List.range 0).map sb10.arrEnv)
      nextArr := s9.nextArr + 1 }
  have hs10Mem : s10.mem = s3.mem := hM10
  have hs10E5 : s10.env 5 = Nat.clog 2 (n' + 1) := by
    simp [s10, List.range_succ, hClogEq]
  have hClogLeL : Nat.clog 2 (n' + 1) ≤ L := Nat.clog_mono_right 2 (by omega)
  have hLLtW : 2 * L + 2 < 2 ^ w := by
    have : L ≤ n + 2 := (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt Nat.lt_two_pow_self)
    have : n + 2 ≤ (n + 2) ^ 14 := by
      simpa using Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega) (show 1 ≤ 14 by omega)
    omega
  -- Step 11: `reg 5 := 2 * reg 5 + 2`
  let s11 := s10.setReg 5 (2 * Nat.clog 2 (n' + 1) + 2)
  have hE11 : Eval .crew w (.setReg 5 (.add (.mul (.const 2) (.reg 5)) (.const 2))) s10 s11 5 5
      _ _ :=
    Eval.setReg_eq
      (WExpr.fits_add
        (WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
          (WExpr.fits_reg (by rw [hs10E5]; omega)) (by simp [hs10E5]; omega))
        (WExpr.fits_const (c := 2) (by omega))
        (by simp [hs10E5]; omega))
      (by simp [hs10E5])
      (by funext q; rfl)
  have hs11Sc : s11.scope = s.scope := hs3Sc'
  have hs11Nx : s11.nextArr = s.nextArr + 4 := by
    change s3.nextArr + 1 = _; omega
  have hs11A : s11.arrEnv 5 = sb1.arrEnv 1 ∧ s11.arrEnv 6 = (s.nextArr + 1) :: s.scope ∧
      s11.arrEnv 8 = s.arrEnv 0 ∧ s11.arrEnv 9 = s.arrEnv 1 ∧ s11.arrEnv 10 = s.arrEnv 2 ∧
      s11.arrEnv 11 = sb1.arrEnv 0 ∧ s11.arrEnv 12 = (s.nextArr + 2) :: s.scope := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s3.arrEnv 5 = _; rw [hs3AOth 5 (by omega), hs2AOth 5 (by omega), hs1A.2.2.2.2]
    · change s3.arrEnv 6 = _; rw [hs3AOth 6 (by omega), hs2A6, hs1Sc, hs1Nx]
    · change s3.arrEnv 0 = _; rw [hs3AOth 0 (by omega), hs2AOth 0 (by omega), hs1A.1]
    · change s3.arrEnv 1 = _; rw [hs3AOth 1 (by omega), hs2AOth 1 (by omega), hs1A.2.1]
    · change s3.arrEnv 2 = _; rw [hs3AOth 2 (by omega), hs2AOth 2 (by omega), hs1A.2.2.1]
    · change s3.arrEnv 4 = _; rw [hs3AOth 4 (by omega), hs2AOth 4 (by omega), hs1A.2.2.2.1]
    · change s3.arrEnv 7 = _; rw [hs3A7, hs2Sc, hs1Sc, hs2Nx, hs1Nx]
  have hs11Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s11.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hs10Mem.symm ▸ hs3Pres0 aid j hNA
  have hs11_sb1 : ∀ q ∈ [0, 1], ∀ j, s11.mem (sb1.arrEnv q) j = sb1.mem (sb1.arrEnv q) j := by
    intro q hq j
    change s10.mem (sb1.arrEnv q) j = _; rw [hs10Mem]
    have hCh : AllocUnder (s.nextArr :: s.scope) 0 (sb1.arrEnv q) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hsb1A0
      · exact hsb1A1
    exact hs3Pres1 _ j (not_allocUnder_succ_of_child hCh)
  obtain ⟨_, _, hE811⟩ : ∃ R T, Eval .crew w
      (.seq (.copyArrReg 11 4)
        (.seq (.copyArrReg 12 7)
          (.seq (.call [.add (.reg 0) (.const 1)] [] [5, 6] [] ceilLog2Prog)
            (.setReg 5 (.add (.mul (.const 2) (.reg 5)) (.const 2))))))
      s7 s11 _ _ R T := ⟨_, _, Eval.seq hE8 (Eval.seq hE9 (Eval.seq hCall10 hE11))⟩
  obtain ⟨_, _, hE411⟩ : ∃ R T, Eval .crew w
      (.seq (.setReg 4 (.reg 0))
        (.seq (.copyArrReg 8 0)
          (.seq (.copyArrReg 9 1)
            (.seq (.copyArrReg 10 2)
              (.seq (.copyArrReg 11 4)
                (.seq (.copyArrReg 12 7)
                  (.seq (.call [.add (.reg 0) (.const 1)] [] [5, 6] [] ceilLog2Prog)
                    (.setReg 5 (.add (.mul (.const 2) (.reg 5)) (.const 2))))))))))
      s3 s11 _ _ R T := ⟨_, _, Eval.seq hE4 (Eval.seq hE5 (Eval.seq hE6 (Eval.seq hE7 hE811)))⟩
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyColoringSubPrepProg s s11 _ _ R T :=
    ⟨_, _, Eval.seq hCall1 (Eval.seq hE2 (Eval.seq hE3 hE411))⟩
  refine ⟨sb1, s11, _, _, Rall, Tall, hAll, hs11Sc, by omega,
    by simp [s11, s10, s9, s8, s7, s6, s5, s4, List.range_succ, hs3E, hs2E, hs1E0],
    by simp [s11, s10, s9, s8, s7, s6, s5, s4, List.range_succ, hs3E, hs2E, hs1E3],
    by simp [s11, s10, s9, s8, s7, s6, s5, s4, List.range_succ],
    by simp [s11],
    by rw [hs11A.2.1]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
    fun r hr ↦ by
      rw [hs11Sc, hs11Nx]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs11A.1]; exact fun hA ↦ not_allocUnder_succ_of_child hsb1A1
          (AllocUnder.mono (by omega) hA)
      · rw [hs11A.2.1]; exact not_allocUnder_cons_of_lt (by omega)
      · rw [hs11A.2.2.1]; exact fun hA ↦ hFresh 0 (by decide) (AllocUnder.mono (by omega) hA)
      · rw [hs11A.2.2.2.1]; exact fun hA ↦ hFresh 1 (by decide) (AllocUnder.mono (by omega) hA)
      · rw [hs11A.2.2.2.2.1]; exact fun hA ↦ hFresh 2 (by decide) (AllocUnder.mono (by omega) hA)
      · rw [hs11A.2.2.2.2.2.1]; exact fun hA ↦ not_allocUnder_succ_of_child hsb1A0
          (AllocUnder.mono (by omega) hA)
      · rw [hs11A.2.2.2.2.2.2]; exact not_allocUnder_cons_of_lt (by omega),
    by rw [hs11A.1, hs11A.2.1]
       exact AllocUnder.ne_of_not (not_allocUnder_succ_of_child hsb1A1) (AllocUnder.self _ _),
    fun r hr hEq ↦ by
      rw [hs11A.2.1] at hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hs11A.2.2.1] at hEq
        exact hFresh 0 (by decide) (hEq ▸ AllocUnder.mono (by omega) (AllocUnder.self _ _))
      · rw [hs11A.2.2.2.1] at hEq
        exact hFresh 1 (by decide) (hEq ▸ AllocUnder.mono (by omega) (AllocUnder.self _ _))
      · rw [hs11A.2.2.2.2.1] at hEq
        exact hFresh 2 (by decide) (hEq ▸ AllocUnder.mono (by omega) (AllocUnder.self _ _))
      · rw [hs11A.2.2.2.2.2.1] at hEq
        exact not_allocUnder_succ_of_child hsb1A0 (hEq ▸ AllocUnder.self _ _)
      · rw [hs11A.2.2.2.2.2.2] at hEq
        have := List.cons.inj hEq; omega,
    hs11Pres0,
    fun j ↦ by rw [hs11A.1]; exact hs11_sb1 1 (by decide) j,
    fun i hi ↦ by rw [hs11A.1, hs11A.2.2.2.2.2.1]; exact hComp1 i hi,
    fun i₁ h1 i₂ h2 ↦ by rw [hs11A.2.2.2.2.2.1]; exact hEq1 i₁ h1 i₂ h2,
    by rw [hs11A.2.2.1, hs11A.2.2.2.1]
       have hM0 := fun i ↦ hs11Pres0 _ i (hFresh 0 (by decide))
       have hM1 := fun j ↦ hs11Pres0 _ j (hFresh 1 (by decide))
       exact ⟨by rw [hM0 0]; exact hCSR.off_zero,
         fun v ↦ by rw [hM0 _, hM0 _]; exact hCSR.off_succ v,
         by rw [hM0 _]; exact hCSR.total_lt, hCSR.n_lt,
         fun v k a b ↦ by rw [hM0] at a b; rw [hM1 k]; exact hCSR.adj_mem v k a b,
         fun v k₁ k₂ a b c d e ↦ by
           rw [hM0] at a b c d; rw [hM1 k₁, hM1 k₂] at e
           exact hCSR.adj_nodup v k₁ k₂ a b c d e⟩,
    by rw [hs11A.2.2.2.2.1, hs11A.2.2.2.2.2.1]
       have hM2 := fun i ↦ (hs11Pres0 _ i (hFresh 2 (by decide))).trans
         (hsb1Pres _ i (fun hA ↦ hFresh 2 (by decide) (AllocUnder.of_child hA))).symm
       have hM3 := hs11_sb1 0 (by decide)
       exact ⟨by rw [hM2 0]; exact hPalC1.off_zero,
         fun v ↦ by rw [hM2 _, hM2 _]; exact hPalC1.off_succ v,
         by rw [hM2 _]; exact hPalC1.total_lt,
         fun v i j a b c ↦ by
           rw [hM2] at a c; rw [hM3 i, hM3 j]; exact hPalC1.strict_inc v i j a b c,
         fun v i a b ↦ by rw [hM2] at a b; rw [hM3 i]; exact hPalC1.color_lt v i a b⟩,
    fun k ↦ by
      rw [hs11A.2.2.2.2.2.2]; change s10.mem _ k.1 = _; rw [hs10Mem]
      have hId : (s.nextArr + 2) :: s.scope = s2.nextArr :: s2.scope := by
        rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx]
      rw [hId, hs3W k.1 (by rw [WExpr.eval_reg, hs2E, hs1E0]; exact k.isLt)]
      simp,
    fun k p hp1 hp2 ↦ by
      rw [hs11A.2.2.2.2.1] at hp1 hp2
      have hM2 := fun i ↦ hs11Pres0 _ i (hFresh 2 (by decide))
      rw [hM2] at hp1 hp2
      rw [hs11A.2.2.2.2.2.1, hs11_sb1 0 (by decide) p]
      exact ⟨p, hp1, hp2, rfl⟩,
    ?_, ?_⟩
  · have hL1 : (WExpr.reg 0).eval w s1.mem s1.arrEnv s1.env = n' := hs1E0
    have hL2 : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n' := by
      rw [WExpr.eval_reg, hs2E, hs1E0]
    rw [hL1, hL2]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_binop, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
    change W1 ≤ 185000 * (totalPal + 1) * (Nat.clog 2 totalPal + 1) + 500 at hW1
    have hClogT : Nat.clog 2 totalPal ≤ 2 * L :=
      le_trans (Nat.clog_mono_right 2 (Nat.le_succ totalPal)) hBLe
    have hTP1 : totalPal + 1 ≤ 4 * (n' + m') := by omega
    have hCT1 : Nat.clog 2 totalPal + 1 ≤ 3 * L := by omega
    have hLleL3 : L ≤ L ^ 3 := by
      calc L = L * 1 := by ring
        _ ≤ L * L ^ 2 := Nat.mul_le_mul_left L (Nat.pow_pos hLpos)
        _ = L ^ 3 := by ring
    have hW1' : W1 ≤ 2220000 * ((n' + m') * L ^ 3) + 500 := by
      have h1 : 185000 * (totalPal + 1) * (Nat.clog 2 totalPal + 1) ≤
          185000 * (4 * (n' + m')) * (3 * L) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 185000 hTP1) hCT1
      have h2 : 185000 * (4 * (n' + m')) * (3 * L) = 2220000 * ((n' + m') * L) := by ring
      have h3 : 2220000 * ((n' + m') * L) ≤ 2220000 * ((n' + m') * L ^ 3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hLleL3)
      linarith
    have hBase : 1 ≤ (n' + m') * L ^ 3 := Nat.mul_pos (by omega) (Nat.pow_pos hLpos)
    have hMax : max 1 n' ≤ (n' + m') * L ^ 3 :=
      le_trans (max_le (by omega) (by omega)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hLpos))
    have hW10' : W10 ≤ 12 * ((n' + m') * L ^ 3 + 1) := by
      have : Nat.clog 2 (n' + 1) ≤ (n' + m') * L ^ 3 :=
        le_trans hClogLeL (le_trans hLleL3 (Nat.le_mul_of_pos_left _ (by omega)))
      linarith
    have hEq : 2400000 * (n' + m') * L ^ 3 = 2400000 * ((n' + m') * L ^ 3) := by ring
    linarith
  · simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_binop, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil]
    change D1 ≤ 9500 * (Nat.clog 2 totalPal + 1) + 100 at hD1
    have hClogT : Nat.clog 2 totalPal ≤ 2 * L :=
      le_trans (Nat.clog_mono_right 2 (Nat.le_succ totalPal)) hBLe
    have hLleL5 : L ≤ L ^ 5 := by
      calc L = L * 1 := by ring
        _ ≤ L * L ^ 4 := Nat.mul_le_mul_left L (Nat.pow_pos hLpos)
        _ = L ^ 5 := by ring
    have h1 : 1 ≤ L ^ 5 := Nat.pow_pos hLpos
    omega

/-- Exact strict-CREW PRAM specification of `lubyColoringSubProg`, satisfying Property (B) of
Theorem 5.1 (`BootstrappingBase.ExtendableGraphProblem.subroutine_spec`) with work
`O((n' + m') * (Nat.clog 2 (n + 2)) ^ 3 + 1)` and depth `O((Nat.clog 2 (n + 2)) ^ 5)`. -/
theorem eval_lubyColoringSubProg {w n' n : ℕ} (H : SimpleGraph (Fin n')) [DecidableRel H.Adj]
    {s : PRAMState}
    (hw : 4 ≤ w) (hn'n : n' ≤ n)
    (hWord : 16000000 * ((n + 2) ^ 14 + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n')
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hPal : SortedPalette H w (2 ^ w) s.mem (s.arrEnv 2) (s.arrEnv 3)) :
    let m' := H.edgeFinset.card
    let L := Nat.clog 2 (n + 2)
    ∃ s' W D R T,
      Eval .crew w lubyColoringSubProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n',
        ∃ i, s'.mem (s.arrEnv 2) v.1 ≤ i ∧ i < s'.mem (s.arrEnv 2) (v.1 + 1) ∧
          s'.mem (s'.arrEnv 0) v.1 = s'.mem (s.arrEnv 3) i) ∧
      (∀ u v : Fin n', H.Adj u v → s'.mem (s'.arrEnv 0) u.1 ≠ s'.mem (s'.arrEnv 0) v.1) ∧
      (∀ i < n', s'.mem (s'.arrEnv 0) i < 2 ^ w) ∧
      W ≤ 15000000 * ((n' + m') * L ^ 3 + 1) ∧
      D ≤ 15000000 * L ^ 5 + 15000000 + 1 := by
  intro m' L
  have hLpos : 1 ≤ L := Nat.clog_pos (by omega) (by omega)
  have hFit0 : (WExpr.reg 0).Fits w s.mem s.arrEnv s.env := WExpr.fits_reg (by
    rw [he0]
    have : n + 2 ≤ (n + 2) ^ 14 := by
      simpa using Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega) (show 1 ≤ 14 by omega)
    omega)
  by_cases hn0 : n' = 0
  · rcases allocFill_step (mode := .crew) (w := w) (arrReg := 0) (var := 15)
        (countExpr := .const 0) (valExpr := .const 0) (s := s)
        (WExpr.fits_const (c := 0) (by omega)) (fun i hi ↦ by simp at hi) with
      ⟨s', hE, hSc, hNx, hA0, _, _, _, hO, _, _⟩
    have hIf := Eval.ifNz_false (pThen := lubyColoringSubNonemptyProg)
      (pElse := .allocFill 0 15 (.const 0) (.const 0)) hFit0 (by rw [WExpr.eval_reg, he0, hn0]) hE
    refine ⟨s', _, _, _, _, hIf, hSc, by omega,
      by rw [hA0]; exact AllocUnder.self _ _,
      fun aid j hNA ↦ hO aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _)),
      fun v ↦ absurd v.isLt (by omega), fun u ↦ absurd u.isLt (by omega),
      fun i hi ↦ absurd hi (by omega),
      by simp; omega,
      by simp⟩
  · have hn' : 1 ≤ n' := by omega
    have h2m' : 2 * m' ≤ n' * n' := two_mul_edges_le_sq H
    rcases sub_word_and_log_bounds hn' hn'n h2m' (le_refl n') (le_refl m') hWord with
      ⟨_, _, hBnd16, _, _, _, _⟩
    rcases eval_lubyColoringSubPrepProg hw hn' hn'n hWord he0 hFresh hCSR hPal with
      ⟨sComp, s0, Wp, Dp, _, _, hEp, hSc0, hNx0, hE0, hE3, hE4, hE5, hAlloc6, hNA0, hNe56,
        hNe6_0, hPres0, hRank0, hCompProps, hCompEq, hCSR0, hPalS0, hOrig0, hPalMatch0,
        hWp, hDp⟩
    rcases eval_lubyColoringSubLoopProg (sComp := sComp) (compPal := s0.arrEnv 11)
        (rankToOrig := s0.arrEnv 5) (compSol := s0.arrEnv 6)
        hw hn' hn'n hWord hSc0 hNx0 hE0 hE3 hE4 hE5 rfl rfl hAlloc6 hNA0 hNe56 hNe6_0
        hPres0 hRank0 hCSR0 hPalS0 hOrig0 hPalMatch0 with
      ⟨sF, Wl, Dl, _, _, hEl, hFSc, hFNx, hFE0, hFA5, hFA6, hFPres0, hFRank, hDonePal, hDoneAdj,
        hWl, hDl⟩
    have hEndPal : s.mem (s.arrEnv 2) n' = n' + 2 * m' := hPal.off_end
    have hDecVal : ∀ v : Fin n',
        ∃ i, s.mem (s.arrEnv 2) v.1 ≤ i ∧ i < s.mem (s.arrEnv 2) (v.1 + 1) ∧
          sF.mem (sF.arrEnv 6) v.1 < n' + 2 * m' ∧
          sF.mem (sF.arrEnv 5) (sF.mem (sF.arrEnv 6) v.1) = s.mem (s.arrEnv 3) i := fun v ↦ by
      rcases hDonePal v with ⟨i, hi1, hi2, hEq⟩
      have hiLt : i < n' + 2 * m' :=
        lt_of_lt_of_le hi2 (hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n'))
      have hCP := hCompProps i hiLt
      refine ⟨i, hi1, hi2, ?_, ?_⟩
      · rw [hFA6, hEq]; exact hCP.1
      · rw [hFA5, hFA6, hFRank _, hEq]; exact hCP.2
    rcases allocFill_step (mode := .crew) (w := w) (arrReg := 0) (var := 15)
        (countExpr := .reg 0) (valExpr := .load 5 (.load 6 (.reg 15))) (s := sF)
        (WExpr.fits_reg (by rw [hFE0]; omega))
        (fun v hv ↦ by
          have hvn : v < n' := by simpa [hFE0] using hv
          rcases hDecVal ⟨v, hvn⟩ with ⟨i, hi1, hi2, hLtC, hEqD⟩
          dsimp only at hLtC
          exact ⟨by omega,
            WExpr.fits_load
              (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                (by simp only [WExpr.eval_reg, Function.update_self]; omega))
              (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hEqD]
                  exact hPal.color_lt ⟨v, hvn⟩ i hi1 hi2)⟩) with
      ⟨s', hEdec, hSc', hNx', hA0', _, _, hW', hO', _, _⟩
    have hPres' : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j :=
      fun aid j hNA ↦
        (hO' aid j (AllocUnder.ne_of_not
          (fun hA ↦ hNA (AllocUnder.mono (by omega) (hFSc ▸ hA)))
          (AllocUnder.self _ _))).trans (hFPres0 aid j hNA)
    have hSolVal : ∀ v : Fin n',
        ∃ i, s.mem (s.arrEnv 2) v.1 ≤ i ∧ i < s.mem (s.arrEnv 2) (v.1 + 1) ∧
          s'.mem (s'.arrEnv 0) v.1 = s.mem (s.arrEnv 3) i := fun v ↦ by
      rcases hDecVal v with ⟨i, hi1, hi2, _, hEqD⟩
      refine ⟨i, hi1, hi2, ?_⟩
      rw [hA0', hW' v.1 (by rw [WExpr.eval_reg, hFE0]; exact v.isLt)]
      simpa using hEqD
    have hIf := Eval.ifNz_true (pElse := .allocFill 0 15 (.const 0) (.const 0)) hFit0
      (by rw [WExpr.eval_reg, he0]; omega) (Eval.seq hEp (Eval.seq hEl hEdec))
    refine ⟨s', _, _, _, _, hIf, hSc'.trans hFSc, by omega,
      by rw [hA0', hFSc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
      hPres',
      fun v ↦ by
        rcases hSolVal v with ⟨i, hi1, hi2, hEq⟩
        refine ⟨i, ?_, ?_, ?_⟩
        · rw [hPres' _ _ (hFresh 2 (by decide))]; exact hi1
        · rw [hPres' _ _ (hFresh 2 (by decide))]; exact hi2
        · rw [hPres' _ i (hFresh 3 (by decide))]; exact hEq,
      fun u v hadj hEq ↦ by
        rcases hDonePal u with ⟨iu, hiu1, hiu2, hEqu⟩
        rcases hDonePal v with ⟨iv, hiv1, hiv2, hEqv⟩
        have hiuLt : iu < n' + 2 * m' :=
          lt_of_lt_of_le hiu2 (hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt u.isLt) (le_refl n'))
        have hivLt : iv < n' + 2 * m' :=
          lt_of_lt_of_le hiv2 (hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n'))
        have hSu : s'.mem (s'.arrEnv 0) u.1 = s.mem (s.arrEnv 3) iu := by
          rw [hA0', hW' u.1 (by rw [WExpr.eval_reg, hFE0]; exact u.isLt)]
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hFA5, hFA6, hFRank _,
              hEqu]
          exact (hCompProps iu hiuLt).2
        have hSv : s'.mem (s'.arrEnv 0) v.1 = s.mem (s.arrEnv 3) iv := by
          rw [hA0', hW' v.1 (by rw [WExpr.eval_reg, hFE0]; exact v.isLt)]
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hFA5, hFA6, hFRank _,
              hEqv]
          exact (hCompProps iv hivLt).2
        rw [hSu, hSv] at hEq
        have hCompSame := (hCompEq iu hiuLt iv hivLt).mpr hEq
        exact hDoneAdj u v hadj (hEqu.trans (hCompSame.trans hEqv.symm)),
      fun i hi ↦ by
        rcases hSolVal ⟨i, hi⟩ with ⟨idx, hi1, hi2, hEq⟩
        rw [hEq]; exact hPal.color_lt ⟨i, hi⟩ idx hi1 hi2,
      ?_, ?_⟩
    · have hLF : (WExpr.reg 0).eval w sF.mem sF.arrEnv sF.env = n' := hFE0
      rw [hLF]
      simp only [WExpr.cost_reg, WExpr.cost_load]
      have hMax : max 1 n' ≤ (n' + m') * L ^ 3 :=
        le_trans (max_le (by omega) (by omega)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hLpos))
      have hBase : 1 ≤ (n' + m') * L ^ 3 := Nat.mul_pos (by omega) (Nat.pow_pos hLpos)
      have hEq1 : 2400000 * (n' + m') * L ^ 3 = 2400000 * ((n' + m') * L ^ 3) := by ring
      have hEq2 : 12500000 * (n' + m') * L ^ 3 = 12500000 * ((n' + m') * L ^ 3) := by ring
      linarith
    · simp only [WExpr.cost_reg, WExpr.cost_load]
      linarith

end Papers.arxiv_2608_08296
