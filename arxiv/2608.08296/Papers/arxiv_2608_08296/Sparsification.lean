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

public import Papers.arxiv_2608_08296.SparsificationSolve
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2608_08296.ColeLayout

/-!
# Edge-Balanced Vertex Partition (`Lemma~\ref{lem:two-graph-sparsification}`, Section 4)

This module completes the formalization of `Lemma~\ref{lem:two-graph-sparsification}` (`main.tex`
L264–269, L363–419):

1. `twoGraphSparsificationSubgraphProg`: CREW PRAM subroutine dividing any induced subgraph `G[A]`
   (stored via `SubgraphSlice`) into two parts each inducing at most `5/12` of the edges of `G[A]`,
   in `O(n' + m')` work and `O(log (n' + 1) * log (2 m'))` depth, touching caller scratch
   arrays `pairOf`/`inSigma` strictly at indices `v ∈ A`.
2. `twoGraphSparsificationProg` & `two_graph_sparsification`: full-graph
   `Lemma~\ref{lem:two-graph-sparsification}` on a `CSRGraph` in `O(n + m)` work and
   `O(log (n + 1) * log (2 m))` depth on a CREW PRAM.

## Main definitions

- `twoGraphSparsificationSubgraphProg`: induced-subgraph edge-balanced bisection subroutine.
- `twoGraphSparsificationProg`: full-graph edge-balanced bisection program.

## Main results

- `eval_twoGraphSparsificationSubgraphProg`: exact `5 m' / 12` guarantee, strict CREW isolation,
  `O(n' + m')` work, and `O(log (n' + 1) * log (2 m'))` depth.
- `two_graph_sparsification`: `Lemma~\ref{lem:two-graph-sparsification}` (`main.tex` L264–269).
-/

public section

namespace Papers.arxiv_2608_08296

/-- High-degree branch (`twoM < 3 * Δ`): assigns side `0` to `iMax` and side `1` to all others. -/
private def twoGraphHiDegProg : PRAMProg :=
  .allocFill 0 15 (.reg 0) (.ite (.eq (.reg 15) (.reg 4)) (.const 0) (.const 1))


/-- Balanced branch (`3 * Δ ≤ twoM`): degree-sort pairing → XOR constraint build → Han solver. -/
private def twoGraphBalancedProg : PRAMProg :=
  .seq twoGraphPairProg <|
  .seq twoGraphBuildXorProg twoGraphSolveProg

/-- Complete CREW PRAM edge-balanced vertex partition on any induced subgraph slice `G[A]`.
Inputs: `env 0 = n'`, `env 1 = actStart`, `arrEnv 0 = actData`, `arrEnv 1 = adjData`,
`arrEnv 2 = leftDel`, `arrEnv 3 = rightDel`, `arrEnv 4 = pairOf` (scratch),
`arrEnv 5 = inSigma` (scratch).
Output: fresh array `arrEnv 0 = sideOut` of length `n'` (`sideOut[i] ∈ {0, 1}`) achieving
`12 * m₀ ≤ 5 * m' ∧ 12 * m₁ ≤ 5 * m'`. -/
def twoGraphSparsificationSubgraphProg : PRAMProg :=
  .ifNz (.reg 0)
    (.seq twoGraphPrepProg
      (.ifNz (.lt (.reg 2) (.mul (.const 3) (.reg 3)))
        twoGraphHiDegProg
        twoGraphBalancedProg))
    (.allocFill 0 15 (.const 0) (.const 0))

/-- Full-graph `Lemma~\ref{lem:two-graph-sparsification}` CREW PRAM program (`main.tex` L264–269).
Inputs: `env 0 = n`, `arrEnv 0 = adjOff`, `arrEnv 1 = adjData`.
Output: fresh array `arrEnv 0 = sideOut` of length `n` (`sideOut[v] ∈ {0, 1}`). -/
def twoGraphSparsificationProg : PRAMProg :=
  .seq (.allocFill 2 15 (.reg 0) (.reg 15)) <|
  .seq (.allocFill 3 15 (.reg 0) (.load 0 (.reg 15))) <|
  .seq (.allocFill 4 15 (.reg 0) (.load 0 (.add (.reg 15) (.const 1)))) <|
  .seq (.allocFill 5 15 (.reg 0) (.const 0)) <|
  .seq (.allocFill 6 15 (.reg 0) (.const 0)) <|
  .call [.reg 0, .const 0] [2, 1, 3, 4, 5, 6] [] [0] twoGraphSparsificationSubgraphProg


/-- Specification of `twoGraphSparsificationSubgraphProg` on any induced subgraph `G[A]`. -/
theorem eval_twoGraphSparsificationSubgraphProg {w n n' actStart : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {A : Finset (Fin n)}
    {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hBound : 16 * (n + 2 * inducedEdgeCount G A + actStart + 2) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he0 : s.env 0 = n') (he1 : s.env 1 = actStart)
    (hNe45 : s.arrEnv 4 ≠ s.arrEnv 5)
    (hDisj45 : ∀ reg ∈ [0, 1, 2, 3], s.arrEnv reg ≠ s.arrEnv 4 ∧ s.arrEnv reg ≠ s.arrEnv 5)
    (hFresh : ∀ reg ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hSlice : SubgraphSlice G A w s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
      actStart n') :
    ∃ s' W D R T,
      Eval .crew w twoGraphSparsificationSubgraphProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr < s'.nextArr ∧
      AllocUnder sc baseNext (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → aid ≠ s.arrEnv 4 → aid ≠ s.arrEnv 5 →
        s'.mem aid j = s.mem aid j) ∧
      (∀ aid j, (aid = s.arrEnv 4 ∨ aid = s.arrEnv 5) →
        (∀ v ∈ A, v.1 ≠ j) → s'.mem aid j = s.mem aid j) ∧
      (∀ i < n', s'.mem (s'.arrEnv 0) i ≤ 1) ∧
      (∀ side : Fin n → Bool,
        (∀ (i : ℕ) (hi : i < n'),
          side ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ =
            decide (s'.mem (s'.arrEnv 0) i = 1)) →
        12 * inducedEdgeCount G (A.filter (fun v ↦ side v = false)) ≤ 5 * inducedEdgeCount G A ∧
        12 * inducedEdgeCount G (A.filter (fun v ↦ side v = true)) ≤ 5 * inducedEdgeCount G A) ∧
      (∀ p, T p →
        (p.1 = s.arrEnv 4 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        (p.1 = s.arrEnv 5 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        AllocUnder sc baseNext p.1) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ actStart ≤ p.2 ∧ p.2 < actStart + n') ∨
        (p.1 = s.arrEnv 1 ∧ ∃ v ∈ A, s.mem (s.arrEnv 2) v.1 ≤ p.2 ∧ p.2 < s.mem (s.arrEnv 3) v.1) ∨
        (p.1 = s.arrEnv 2 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        (p.1 = s.arrEnv 3 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        (p.1 = s.arrEnv 4 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        (p.1 = s.arrEnv 5 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        AllocUnder sc baseNext p.1) ∧
      W ≤ 380000 * (n' + inducedEdgeCount G A + 2) ∧
      D ≤ 13500 * (Nat.clog 2 (n' + 1) + 1) * (Nat.clog 2 (2 * inducedEdgeCount G A) + 1) := by
  have hn'Le : n' ≤ n := by
    rw [← hSlice.card_eq]; exact le_trans (Finset.card_le_univ A) (by simp)
  set m' := inducedEdgeCount G A
  by_cases hn'0 : n' = 0
  · subst hn'0
    have hAEmpty : A = ∅ := Finset.card_eq_zero.mp hSlice.card_eq
    let outArr : ArrId := s.nextArr :: s.scope
    rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 0) (var := 15)
        (lenExpr := .const 0) (initExpr := .const 0) (s := s) (WExpr.fits_const (by omega))
        (fun i hi ↦ by simp at hi) with ⟨mem1, hE1, _, ho1⟩
    let s1 : PRAMState :=
      { s with mem := mem1, arrEnv := Function.update s.arrEnv 0 outArr, nextArr := s.nextArr + 1 }
    have hIf := Eval.ifNz_false
      (pThen := .seq twoGraphPrepProg
        (.ifNz (.lt (.reg 2) (.mul (.const 3) (.reg 3))) twoGraphHiDegProg twoGraphBalancedProg))
      (WExpr.fits_reg (by rw [he0]; omega)) he0 hE1
    have hDPos : 1 ≤ (Nat.clog 2 1 + 1) * (Nat.clog 2 (2 * m') + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    refine ⟨s1, _, _, _, _, hIf, hsc, by change s.nextArr < s.nextArr + 1; omega,
      by simpa [s1] using hsc ▸ AllocUnder.mono hnx (AllocUnder.self s.scope s.nextArr),
      fun aid j hAu _ _ ↦
        ho1 aid j (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.self s.scope s.nextArr))),
      fun aid j h45 _ ↦ ho1 aid j (Or.inl (by
        rcases h45 with rfl | rfl
        · exact AllocUnder.ne_of_not (hFresh 4 (by decide)) (AllocUnder.self s.scope s.nextArr)
        · exact AllocUnder.ne_of_not (hFresh 5 (by decide)) (AllocUnder.self s.scope s.nextArr))),
      fun i hi ↦ by omega,
      fun side _ ↦ by
        rw [hAEmpty]; simp only [Finset.filter_empty]
        have h0 : inducedEdgeCount G ∅ = 0 := by
          have := two_mul_inducedEdgeCount G ∅; simp at this; omega
        rw [h0]; omega,
      fun p hp ↦ Or.inr (Or.inr (by
        rw [hp.1]; exact hsc ▸ AllocUnder.mono hnx (AllocUnder.self s.scope _))),
      fun p hp ↦ by
        rcases hp with hr | (hr | ⟨i, hi, _⟩)
        · exact False.elim hr
        · exact False.elim hr
        · simp at hi,
      by simp; omega,
      by simp only [WExpr.cost_const, WExpr.cost_reg, Nat.zero_add]; rw [Nat.mul_assoc]; omega⟩
  · have hn'Pos : 1 ≤ n' := Nat.pos_of_ne_zero hn'0
    rcases eval_twoGraphPrepProg (w := w) (n := n) (n' := n') (actStart := actStart) (G := G)
        (A := A) (s := s) (sc := s.scope) (baseNext := s.nextArr) hw hn'Pos (by omega) rfl
        (le_refl _) he0 he1 hSlice with
      ⟨s1, W1, D1, R1, T1, hE1, hs1Sc, hs1Nx, hs1_0, hs1_1, hs1_2, hs1_3, ⟨hs1_4lt, hs1_4deg⟩,
        hs1_a5, hs1_A6, hs1_A7, hs1_F6, hs1_F7, hs1_pres, hs1_deg, hs1_off, hT1, hR1, hW1, hD1⟩
    have hLift : ∀ aid, AllocUnder s.scope s.nextArr aid → AllocUnder sc baseNext aid :=
      fun _ hA ↦ hsc ▸ AllocUnder.mono hnx hA
    have hDeltaLe : inducedMaxDeg G A ≤ n :=
      inducedMaxDeg_le fun v _ ↦ inducedDeg_le_n G A v
    have hCondFit : (WExpr.lt (.reg 2) (.mul (.const 3) (.reg 3))).Fits w s1.mem s1.arrEnv s1.env :=
      WExpr.fits_lt (by omega)
        (WExpr.fits_reg (by rw [hs1_2]; omega))
        (WExpr.fits_mul (WExpr.fits_const (by omega))
          (WExpr.fits_reg (by rw [hs1_3]; omega)) (by simp [hs1_3]; omega))
    have hCondEv : (WExpr.lt (.reg 2) (.mul (.const 3) (.reg 3))).eval w s1.mem s1.arrEnv s1.env =
        if 2 * m' < 3 * inducedMaxDeg G A then 1 else 0 := by
      simp [hs1_2, hs1_3, m']
    have hClogN : Nat.clog 2 n' ≤ Nat.clog 2 (n' + 1) := Nat.clog_mono_right 2 (by omega)
    by_cases hHi : 2 * m' < 3 * inducedMaxDeg G A
    · -- High-degree branch
      let outArr : ArrId := s1.nextArr :: s1.scope
      have hOutA : AllocUnder sc baseNext outArr :=
        hLift outArr (hs1Sc ▸ AllocUnder.mono (by omega) (AllocUnder.self s1.scope s1.nextArr))
      let hiE : WExpr := .ite (.eq (.reg 15) (.reg 4)) (.const 0) (.const 1)
      rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 0) (var := 15)
          (lenExpr := .reg 0) (initExpr := hiE) (s := s1)
          (WExpr.fits_reg (by rw [hs1_0]; omega))
          (fun i hi ↦ by
            have hin : i < n' := by simpa [hs1_0] using hi
            exact ⟨by omega, WExpr.fits_ite
              (WExpr.fits_eq (by omega) (WExpr.fits_reg (by simp; omega))
                (WExpr.fits_reg (by simp; omega)))
              (fun _ ↦ WExpr.fits_const (by omega)) (fun _ ↦ WExpr.fits_const (by omega))⟩) with
        ⟨mem2, hE2, hw2, ho2⟩
      let s2 : PRAMState :=
        { s1 with
          mem := mem2
          arrEnv := Function.update s1.arrEnv 0 outArr
          nextArr := s1.nextArr + 1 }
      have hIf2 := Eval.ifNz_true (pElse := twoGraphBalancedProg)
        hCondFit (by rw [hCondEv]; simp [hHi]) hE2
      have hOutEv : ∀ i < n', s2.mem (s2.arrEnv 0) i = if i = s1.env 4 then 0 else 1 :=
        fun i hi ↦ by
        change mem2 outArr i = _
        rw [hw2 i (by simpa [hs1_0] using hi)]
        simp only [hiE, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WExpr.eval_ite,
            WordBinOp.eval_eq, Function.update_self,
            Function.update_of_ne (by decide : (4 : ℕ) ≠ 15)]
        split_ifs <;> simp_all
      have hCostHi : hiE.cost = 6 := by decide
      have hL2 : (WExpr.reg 0).eval w s1.mem s1.arrEnv s1.env = n' := hs1_0
      have hDHi : 1 + (D1 + ((WExpr.lt (.reg 2) (.mul (.const 3) (.reg 3))).cost +
          ((WExpr.reg 0).cost + hiE.cost + 1))) ≤
          13500 * (Nat.clog 2 (n' + 1) + 1) * (Nat.clog 2 (2 * m') + 1) := by
        have hC : (WExpr.lt (.reg 2) (.mul (.const 3) (.reg 3))).cost = 5 := by decide
        have h1 : 1 + (D1 + (5 + (1 + 6 + 1))) ≤ 13500 * (Nat.clog 2 (n' + 1) + 1) := by omega
        have h2 : 1 ≤ Nat.clog 2 (2 * m') + 1 := Nat.succ_pos _
        rw [hC, hCostHi]
        exact le_trans h1 (Nat.le_mul_of_pos_right _ h2)
      refine ⟨s2, _, _, _, _,
        Eval.ifNz_true (WExpr.fits_reg (by rw [he0]; omega))
          (by simpa [he0] using hn'0) (Eval.seq hE1 hIf2),
        hs1Sc.trans hsc, by change s.nextArr < s1.nextArr + 1; omega, by simpa [s2] using hOutA,
        fun aid j hAu _ _ ↦
          (ho2 aid j (Or.inl (AllocUnder.ne_of_not
            (fun hA ↦ hAu (AllocUnder.mono (by omega) (hs1Sc ▸ hA)))
            (AllocUnder.self s1.scope s1.nextArr)))).trans (hs1_pres aid j hAu),
        fun aid j h45 _ ↦ by
          have hFreshA : ¬ AllocUnder s.scope s.nextArr aid := by
            rcases h45 with rfl | rfl
            · exact hFresh 4 (by decide)
            · exact hFresh 5 (by decide)
          exact (ho2 aid j (Or.inl (AllocUnder.ne_of_not
            (fun hA ↦ hFreshA (AllocUnder.mono (by omega) (hs1Sc ▸ hA)))
            (AllocUnder.self s1.scope s1.nextArr)))).trans (hs1_pres aid j hFreshA),
        fun i hi ↦ by rw [hOutEv i hi]; split_ifs <;> omega,
        ?_,
        fun p hp ↦ by
          rcases hp with h | h
          · exact Or.inr (Or.inr (hLift _ (hT1 p h)))
          · exact Or.inr (Or.inr (by rw [h.1]; exact hOutA)),
        fun p hp ↦ by
          rcases hp with hr | (h1 | (hc | (h2 | ⟨_, _, hr2⟩)))
          · exact False.elim hr
          · rcases hR1 p h1 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLift _ h))))))
          · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hc)
          · exact False.elim h2
          · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr2),
        by
          have hC : (WExpr.lt (.reg 2) (.mul (.const 3) (.reg 3))).cost = 5 := by decide
          rw [hL2, hCostHi, hC]; simp; omega,
        by
          simp at hDHi ⊢; omega⟩
      intro side hSide
      set vMax : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + s1.env 4), hSlice.act_lt _ hs1_4lt⟩
      have hvMaxA : vMax ∈ A := (hSlice.act_mem vMax).mpr ⟨s1.env 4, hs1_4lt, rfl⟩
      have hFiltF : A.filter (fun v ↦ side v = false) = {vMax} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hvA, hsf⟩
          rcases (hSlice.act_mem v).mp hvA with ⟨i, hi, hvi⟩
          have h1 := hSide i hi
          have hveq : (⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ : Fin n) = v :=
            Fin.ext hvi
          rw [hveq, hsf, hOutEv i hi] at h1
          by_cases hEq : i = s1.env 4
          · subst hEq; exact Fin.ext hvi.symm
          · simp [hEq] at h1
        · rintro rfl
          have h1 := hSide (s1.env 4) hs1_4lt
          rw [hOutEv _ hs1_4lt] at h1
          simp only [ite_true, zero_ne_one, decide_false] at h1
          exact ⟨hvMaxA, h1⟩
      have hFiltT : A.filter (fun v ↦ side v = true) = A.erase vMax := by
        ext v; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hvA, hst⟩
          refine ⟨fun hEq ↦ ?_, hvA⟩
          subst hEq
          have h1 := hSide (s1.env 4) hs1_4lt
          rw [hOutEv _ hs1_4lt] at h1
          change side vMax = _ at h1
          rw [hst] at h1
          simp at h1
        · rintro ⟨hne, hvA⟩
          refine ⟨hvA, ?_⟩
          rcases (hSlice.act_mem v).mp hvA with ⟨i, hi, hvi⟩
          have h1 := hSide i hi
          have hveq : (⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ : Fin n) = v :=
            Fin.ext hvi
          have hiNe : i ≠ s1.env 4 := fun hEq ↦ hne (Fin.ext (by rw [← hvi, hEq]))
          rw [hveq, hOutEv i hi] at h1
          simpa [hiNe] using h1
      rw [hFiltF, hFiltT, inducedEdgeCount_singleton]
      have hErase := inducedEdgeCount_erase G A hvMaxA
      rw [hs1_4deg] at hErase
      exact high_deg_split_five_twelfths hHi hErase
    · -- Balanced branch: `3 * Δ ≤ 2 * m'`
      have hLowDeg : 3 * inducedMaxDeg G A ≤ 2 * m' := by omega
      have hs1_fresh : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7],
          ¬ AllocUnder s1.scope s1.nextArr (s1.arrEnv reg) := fun reg hreg ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hs1_a5 0 (by omega)]
          exact fun hA ↦ hFresh 0 (by decide) (AllocUnder.mono (by omega) (hs1Sc ▸ hA))
        · rw [hs1_a5 1 (by omega)]
          exact fun hA ↦ hFresh 1 (by decide) (AllocUnder.mono (by omega) (hs1Sc ▸ hA))
        · rw [hs1_a5 2 (by omega)]
          exact fun hA ↦ hFresh 2 (by decide) (AllocUnder.mono (by omega) (hs1Sc ▸ hA))
        · rw [hs1_a5 3 (by omega)]
          exact fun hA ↦ hFresh 3 (by decide) (AllocUnder.mono (by omega) (hs1Sc ▸ hA))
        · rw [hs1_a5 4 (by omega)]
          exact fun hA ↦ hFresh 4 (by decide) (AllocUnder.mono (by omega) (hs1Sc ▸ hA))
        · rw [hs1_a5 5 (by omega)]
          exact fun hA ↦ hFresh 5 (by decide) (AllocUnder.mono (by omega) (hs1Sc ▸ hA))
        · exact hs1_F6
        · exact hs1_F7
      have hs1_disj45 : ∀ reg ∈ [0, 1, 2, 3, 6, 7],
          s1.arrEnv reg ≠ s1.arrEnv 4 ∧ s1.arrEnv reg ≠ s1.arrEnv 5 := fun reg hreg ↦ by
        rw [hs1_a5 4 (by omega), hs1_a5 5 (by omega)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hs1_a5 0 (by omega)]; exact hDisj45 0 (by decide)
        · rw [hs1_a5 1 (by omega)]; exact hDisj45 1 (by decide)
        · rw [hs1_a5 2 (by omega)]; exact hDisj45 2 (by decide)
        · rw [hs1_a5 3 (by omega)]; exact hDisj45 3 (by decide)
        · exact ⟨(AllocUnder.ne_of_not (hFresh 4 (by decide)) hs1_A6).symm,
            (AllocUnder.ne_of_not (hFresh 5 (by decide)) hs1_A6).symm⟩
        · exact ⟨(AllocUnder.ne_of_not (hFresh 4 (by decide)) hs1_A7).symm,
            (AllocUnder.ne_of_not (hFresh 5 (by decide)) hs1_A7).symm⟩
      have hs1_mem03 : ∀ reg ≤ 3, ∀ j, s1.mem (s1.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
        fun reg hreg j ↦ by
          rw [hs1_a5 reg (by omega)]
          exact hs1_pres _ j (by interval_cases reg <;> exact hFresh _ (by decide))
      have hs1_slice : SubgraphSlice G A w s1.mem (s1.arrEnv 0) (s1.arrEnv 1) (s1.arrEnv 2)
          (s1.arrEnv 3) actStart n' := by
        refine ⟨fun i hi ↦ by rw [hs1_mem03 0 (by omega)]; exact hSlice.act_lt i hi,
          fun i₁ h₁ i₂ h₂ hEq ↦ by
            rw [hs1_mem03 0 (by omega), hs1_mem03 0 (by omega)] at hEq
            exact hSlice.act_inj i₁ h₁ i₂ h₂ hEq,
          fun v ↦ by simp only [hs1_mem03 0 (by omega)]; exact hSlice.act_mem v,
          fun v hv ↦ by
            rw [hs1_mem03 2 (by omega), hs1_mem03 3 (by omega)]; exact hSlice.del_le v hv,
          fun v hv j h1 h2 ↦ by
            rw [hs1_mem03 2 (by omega)] at h1; rw [hs1_mem03 3 (by omega)] at h2
            rw [hs1_mem03 1 (by omega)]; exact hSlice.adj_lt v hv j h1 h2,
          fun v hv j₁ j₂ h1 h2 h3 h4 hEq ↦ by
            rw [hs1_mem03 2 (by omega)] at h1 h3; rw [hs1_mem03 3 (by omega)] at h2 h4
            rw [hs1_mem03 1 (by omega), hs1_mem03 1 (by omega)] at hEq
            exact hSlice.adj_nodup v hv j₁ j₂ h1 h2 h3 h4 hEq,
          fun v hv u ↦ by
            simp only [hs1_mem03 1 (by omega), hs1_mem03 2 (by omega), hs1_mem03 3 (by omega)]
            exact hSlice.adj_mem v hv u⟩
      -- Phase 2: `twoGraphPairProg`
      rcases eval_twoGraphPairProg (w := w) (n := n) (n' := n') (actStart := actStart) (G := G)
          (A := A) (s := s1) (sc := sc) (baseNext := baseNext) hw (by omega)
          (hs1Sc.trans hsc) (by omega) hs1_0 hs1_1 hs1_2
          (by rw [hs1_a5 4 (by omega), hs1_a5 5 (by omega)]; exact hNe45)
          hs1_disj45 hs1_fresh ⟨hLift _ hs1_A6, hLift _ hs1_A7⟩ hs1_slice
          (fun i hi ↦ by
            rw [hs1_deg i hi]
            congr 1; exact Fin.ext (hs1_mem03 0 (by omega) _).symm) with
        ⟨s2, W2, D2, R2, T2, perm, hE2, hs2Sc, hs2Nx, hs2_0, hs2_1, hs2_2, _, hs2_6,
          hs2_a7, hs2_pres, hs2_pres45, hPerm2, hPairPos2, hT2, hR2, hW2, hD2⟩
      have hs2_mem03 : ∀ reg ≤ 3, ∀ j, s2.mem (s2.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
        fun reg hreg j ↦ by
          rw [hs2_a7 reg (by omega)]
          have hD := hs1_disj45 reg (by interval_cases reg <;> decide)
          have hF := hs1_fresh reg (by interval_cases reg <;> decide)
          exact (hs2_pres _ j hF hD.1 hD.2).trans (hs1_mem03 reg hreg j)
      have hs2_mem6 : ∀ j, s2.mem (s2.arrEnv 6) j = s1.mem (s1.arrEnv 6) j := fun j ↦ by
        rw [hs2_a7 6 (by omega)]
        exact hs2_pres _ j hs1_F6 (hs1_disj45 6 (by decide)).1 (hs1_disj45 6 (by decide)).2
      have hs2_mem7 : ∀ j, s2.mem (s2.arrEnv 7) j = s1.mem (s1.arrEnv 7) j := fun j ↦ by
        rw [hs2_a7 7 (by omega)]
        exact hs2_pres _ j hs1_F7 (hs1_disj45 7 (by decide)).1 (hs1_disj45 7 (by decide)).2
      have hs2_fresh : ∀ reg ≤ 7, ¬ AllocUnder s2.scope s2.nextArr (s2.arrEnv reg) :=
        fun reg hreg hA ↦ by
          rw [hs2_a7 reg hreg] at hA
          have hF := hs1_fresh reg (by interval_cases reg <;> decide)
          exact hF (AllocUnder.mono (by omega) ((hs1Sc.trans hsc).symm ▸ hs2Sc ▸ hA))
      have hs2_slice : SubgraphSlice G A w s2.mem (s2.arrEnv 0) (s2.arrEnv 1) (s2.arrEnv 2)
          (s2.arrEnv 3) actStart n' := by
        refine ⟨fun i hi ↦ by rw [hs2_mem03 0 (by omega)]; exact hSlice.act_lt i hi,
          fun i₁ h₁ i₂ h₂ hEq ↦ by
            rw [hs2_mem03 0 (by omega), hs2_mem03 0 (by omega)] at hEq
            exact hSlice.act_inj i₁ h₁ i₂ h₂ hEq,
          fun v ↦ by simp only [hs2_mem03 0 (by omega)]; exact hSlice.act_mem v,
          fun v hv ↦ by
            rw [hs2_mem03 2 (by omega), hs2_mem03 3 (by omega)]; exact hSlice.del_le v hv,
          fun v hv j h1 h2 ↦ by
            rw [hs2_mem03 2 (by omega)] at h1; rw [hs2_mem03 3 (by omega)] at h2
            rw [hs2_mem03 1 (by omega)]; exact hSlice.adj_lt v hv j h1 h2,
          fun v hv j₁ j₂ h1 h2 h3 h4 hEq ↦ by
            rw [hs2_mem03 2 (by omega)] at h1 h3; rw [hs2_mem03 3 (by omega)] at h2 h4
            rw [hs2_mem03 1 (by omega), hs2_mem03 1 (by omega)] at hEq
            exact hSlice.adj_nodup v hv j₁ j₂ h1 h2 h3 h4 hEq,
          fun v hv u ↦ by
            simp only [hs2_mem03 1 (by omega), hs2_mem03 2 (by omega), hs2_mem03 3 (by omega)]
            exact hSlice.adj_mem v hv u⟩
      have hs2_pair : ∀ v ∈ A,
          s2.mem (s2.arrEnv 4) v.1 < (n' + 1) / 2 ∧ s2.mem (s2.arrEnv 5) v.1 ≤ 1 := by
        intro v hv
        rcases (hSlice.act_mem v).mp hv with ⟨i, hi, hvi⟩
        rcases hPerm2.2.1 i hi with ⟨pos, hpos, hpi⟩
        have hp := hPairPos2 pos hpos
        rw [hpi, hs1_mem03 0 (by omega), hvi] at hp
        exact ⟨by rw [hp.1]; omega, by rw [hp.2]; omega⟩
      have hs2_deg : ∀ (i : ℕ) (hi : i < n'),
          s2.mem (s2.arrEnv 6) i =
            inducedDeg G A ⟨s2.mem (s2.arrEnv 0) (actStart + i), hs2_slice.act_lt i hi⟩ := by
        intro i hi
        rw [hs2_mem6 i, hs1_deg i hi]
        congr 1; exact Fin.ext (hs2_mem03 0 (by omega) _).symm
      have hs2_off : ∀ i ≤ n',
          s2.mem (s2.arrEnv 7) i =
            ∑ j ∈ Finset.range i,
              if hj : j < n' then
                inducedDeg G A ⟨s2.mem (s2.arrEnv 0) (actStart + j), hs2_slice.act_lt j hj⟩
              else 0 := by
        intro i hi
        rw [hs2_mem7 i, hs1_off i hi]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · congr 1; exact Fin.ext (hs2_mem03 0 (by omega) _).symm
        · rfl
      -- Phase 3: `twoGraphBuildXorProg`
      rcases eval_twoGraphBuildXorProg (w := w) (n := n) (n' := n') (actStart := actStart)
          (pCount := (n' + 1) / 2) (G := G) (A := A) (s := s2) (sc := sc) (baseNext := baseNext)
          hw (by omega) (by omega) hs2Sc (by omega) hs2_0 hs2_1 hs2_2 hs2_6 hs2_fresh
          ⟨by rw [hs2_a7 6 (by omega)]; exact hLift _ hs1_A6,
           by rw [hs2_a7 7 (by omega)]; exact hLift _ hs1_A7⟩
          hs2_slice hs2_pair hs2_deg hs2_off with
        ⟨s3, W3, D3, R3, T3, hE3, hs3Sc, hs3Nx, hs3_0, hs3_1, hs3_2, hs3_6, hs3_a7,
          hs3_A10, hs3_F10, hs3_pres, hs3_xor, hT3, hR3, hW3, hD3⟩
      have hs3_mem7 : ∀ reg ≤ 7, ∀ j, s3.mem (s3.arrEnv reg) j = s2.mem (s2.arrEnv reg) j :=
        fun reg hreg j ↦ by
          rw [hs3_a7 reg hreg]; exact hs3_pres _ j (hs2_fresh reg hreg)
      have hs3_mem03 : ∀ reg ≤ 3, ∀ j, s3.mem (s3.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
        fun reg hreg j ↦ (hs3_mem7 reg (by omega) j).trans (hs2_mem03 reg hreg j)
      have hs3_fresh : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
          ¬ AllocUnder s3.scope s3.nextArr (s3.arrEnv reg) := fun reg hreg ↦ by
        have hLift2 : ∀ r ≤ 7, ¬ AllocUnder s3.scope s3.nextArr (s3.arrEnv r) := fun r hr hA ↦
          hs2_fresh r hr (by
            rw [← hs3_a7 r hr]
            exact AllocUnder.mono (by omega) (hs2Sc.symm ▸ hs3Sc ▸ hA))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hLift2 0 (by omega)
        · exact hLift2 1 (by omega)
        · exact hLift2 2 (by omega)
        · exact hLift2 3 (by omega)
        · exact hLift2 4 (by omega)
        · exact hLift2 5 (by omega)
        · exact hLift2 6 (by omega)
        · exact hLift2 7 (by omega)
        · exact hs3_F10 10 (by decide)
        · exact hs3_F10 11 (by decide)
        · exact hs3_F10 12 (by decide)
        · exact hs3_F10 13 (by decide)
      have hs3_slice : SubgraphSlice G A w s3.mem (s3.arrEnv 0) (s3.arrEnv 1) (s3.arrEnv 2)
          (s3.arrEnv 3) actStart n' := by
        refine ⟨fun i hi ↦ by rw [hs3_mem03 0 (by omega)]; exact hSlice.act_lt i hi,
          fun i₁ h₁ i₂ h₂ hEq ↦ by
            rw [hs3_mem03 0 (by omega), hs3_mem03 0 (by omega)] at hEq
            exact hSlice.act_inj i₁ h₁ i₂ h₂ hEq,
          fun v ↦ by simp only [hs3_mem03 0 (by omega)]; exact hSlice.act_mem v,
          fun v hv ↦ by
            rw [hs3_mem03 2 (by omega), hs3_mem03 3 (by omega)]; exact hSlice.del_le v hv,
          fun v hv j h1 h2 ↦ by
            rw [hs3_mem03 2 (by omega)] at h1; rw [hs3_mem03 3 (by omega)] at h2
            rw [hs3_mem03 1 (by omega)]; exact hSlice.adj_lt v hv j h1 h2,
          fun v hv j₁ j₂ h1 h2 h3 h4 hEq ↦ by
            rw [hs3_mem03 2 (by omega)] at h1 h3; rw [hs3_mem03 3 (by omega)] at h2 h4
            rw [hs3_mem03 1 (by omega), hs3_mem03 1 (by omega)] at hEq
            exact hSlice.adj_nodup v hv j₁ j₂ h1 h2 h3 h4 hEq,
          fun v hv u ↦ by
            simp only [hs3_mem03 1 (by omega), hs3_mem03 2 (by omega), hs3_mem03 3 (by omega)]
            exact hSlice.adj_mem v hv u⟩
      -- Phase 4: `twoGraphSolveProg`
      rcases eval_twoGraphSolveProg (w := w) (n := n) (n' := n') (actStart := actStart)
          (G := G) (A := A) (perm := perm) (s := s3) (sc := sc) (baseNext := baseNext)
          hw hn'Pos hBound hLowDeg hs3Sc (by omega) hs3_0 hs3_1 hs3_2 hs3_6
          hs3_fresh hs3_A10 hs3_slice
          (by
            refine ⟨hPerm2.1, hPerm2.2.1, ?_, ?_⟩
            · intro p₁ p₂ hle hp₂
              have h := hPerm2.2.2.1 p₁ p₂ hle hp₂
              have hp1 : perm p₁ < n' := hPerm2.1 p₁ (by omega)
              have hp2 : perm p₂ < n' := hPerm2.1 p₂ hp₂
              have hE1 : s3.mem (s3.arrEnv 0) (actStart + perm p₁) =
                  s1.mem (s1.arrEnv 0) (actStart + perm p₁) :=
                (hs3_mem03 0 (by omega) _).trans (hs1_mem03 0 (by omega) _).symm
              have hE2 : s3.mem (s3.arrEnv 0) (actStart + perm p₂) =
                  s1.mem (s1.arrEnv 0) (actStart + perm p₂) :=
                (hs3_mem03 0 (by omega) _).trans (hs1_mem03 0 (by omega) _).symm
              simpa [hp1, hp2, hE1, hE2] using h
            · intro p₁ p₂ hlt hp₂ heq
              have hp1 : perm p₁ < n' := hPerm2.1 p₁ (by omega)
              have hp2 : perm p₂ < n' := hPerm2.1 p₂ hp₂
              have hE1 : s3.mem (s3.arrEnv 0) (actStart + perm p₁) =
                  s1.mem (s1.arrEnv 0) (actStart + perm p₁) :=
                (hs3_mem03 0 (by omega) _).trans (hs1_mem03 0 (by omega) _).symm
              have hE2 : s3.mem (s3.arrEnv 0) (actStart + perm p₂) =
                  s1.mem (s1.arrEnv 0) (actStart + perm p₂) :=
                (hs3_mem03 0 (by omega) _).trans (hs1_mem03 0 (by omega) _).symm
              exact hPerm2.2.2.2 p₁ p₂ hlt hp₂ (by simpa [hp1, hp2, hE1, hE2] using heq))
          (fun pos hpos ↦ by
            have hp := hPairPos2 pos hpos
            have hV : s3.mem (s3.arrEnv 0) (actStart + perm pos) =
                s1.mem (s1.arrEnv 0) (actStart + perm pos) :=
              (hs3_mem03 0 (by omega) _).trans (hs1_mem03 0 (by omega) _).symm
            dsimp only
            rw [hV, hs3_mem7 4 (by omega), hs3_mem7 5 (by omega)]
            exact hp)
          (fun i hi ↦ by
            rw [hs3_mem7 7 (by omega), hs2_off i hi]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hj
            · congr 1
              exact Fin.ext ((hs3_mem03 0 (by omega) _).trans (hs2_mem03 0 (by omega) _).symm).symm
            · rfl)
          (fun i hi q hq ↦ by
            have hX := hs3_xor i hi
            have hUVal : s3.mem (s3.arrEnv 0) (actStart + i) =
                s2.mem (s2.arrEnv 0) (actStart + i) :=
              (hs3_mem03 0 (by omega) _).trans (hs2_mem03 0 (by omega) _).symm
            have hU : (⟨s3.mem (s3.arrEnv 0) (actStart + i), hs3_slice.act_lt i hi⟩ : Fin n) =
                ⟨s2.mem (s2.arrEnv 0) (actStart + i), hs2_slice.act_lt i hi⟩ :=
              Fin.ext hUVal
            rw [hU] at hq
            have hXq := hX q hq
            have hLd : s3.mem (s3.arrEnv 2) (s3.mem (s3.arrEnv 0) (actStart + i)) =
                s2.mem (s2.arrEnv 2) (s2.mem (s2.arrEnv 0) (actStart + i)) := by
              rw [hs3_mem7 2 (by omega), hUVal]
            have hOffi : s3.mem (s3.arrEnv 7) i = s2.mem (s2.arrEnv 7) i := hs3_mem7 7 (by omega) i
            have hNbr : s3.mem (s3.arrEnv 1)
                (s3.mem (s3.arrEnv 2) (s3.mem (s3.arrEnv 0) (actStart + i)) + q) =
                s2.mem (s2.arrEnv 1)
                  (s2.mem (s2.arrEnv 2) (s2.mem (s2.arrEnv 0) (actStart + i)) + q) := by
              rw [hs3_mem7 1 (by omega), hLd]
            dsimp only at hXq ⊢
            rw [hOffi, hNbr, hs3_mem7 4 (by omega), hs3_mem7 4 (by omega),
              hs3_mem7 5 (by omega), hs3_mem7 5 (by omega), hUVal]
            exact hXq) with
        ⟨s4, W4, D4, R4, T4, hE4, hs4Sc, hs4Nx, hs4_A0, hs4_pres, hs4_01, hs4_bal, hT4, hR4,
          hW4, hD4⟩
      have hIf2 := Eval.ifNz_false (pThen := twoGraphHiDegProg)
        hCondFit (by rw [hCondEv]; simp [hHi]) (Eval.seq hE2 (Eval.seq hE3 hE4))
      have hCondC : (WExpr.lt (.reg 2) (.mul (.const 3) (.reg 3))).cost = 5 := by decide
      have hDBal : 1 + (D1 + ((WExpr.lt (.reg 2) (.mul (.const 3) (.reg 3))).cost +
          (D2 + (D3 + D4)))) ≤
          13500 * (Nat.clog 2 (n' + 1) + 1) * (Nat.clog 2 (2 * m') + 1) := by
        have hD123 : 1 + D1 + 5 + D2 + D3 ≤ 11600 * (Nat.clog 2 (n' + 1) + 1) := by omega
        have hPos2 : 1 ≤ Nat.clog 2 (2 * m') + 1 := Nat.succ_pos _
        have hMul : 1 + D1 + 5 + D2 + D3 ≤
            11600 * ((Nat.clog 2 (n' + 1) + 1) * (Nat.clog 2 (2 * m') + 1)) := by
          rw [← Nat.mul_assoc]; exact le_trans hD123 (Nat.le_mul_of_pos_right _ hPos2)
        have hD4' : D4 ≤ 1750 * ((Nat.clog 2 (n' + 1) + 1) * (Nat.clog 2 (2 * m') + 1)) := by
          rw [← Nat.mul_assoc]; exact hD4
        rw [hCondC, Nat.mul_assoc]; omega
      have hPresAux : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → aid ≠ s.arrEnv 4 →
          aid ≠ s.arrEnv 5 → s4.mem aid j = s.mem aid j := fun aid j hAu h4 h5 ↦ by
        have hF1 : ¬ AllocUnder s1.scope s1.nextArr aid := fun hA ↦
          hAu (AllocUnder.mono (by omega) (hs1Sc ▸ hA))
        have hF2 : ¬ AllocUnder s2.scope s2.nextArr aid := fun hA ↦
          hAu (AllocUnder.mono (by omega) (hsc ▸ hs2Sc ▸ hA))
        have hF3 : ¬ AllocUnder s3.scope s3.nextArr aid := fun hA ↦
          hAu (AllocUnder.mono (by omega) (hsc ▸ hs3Sc ▸ hA))
        rw [hs4_pres aid j hF3, hs3_pres aid j hF2,
          hs2_pres aid j hF1 (by rw [hs1_a5 4 (by omega)]; exact h4)
            (by rw [hs1_a5 5 (by omega)]; exact h5),
          hs1_pres aid j hAu]
      refine ⟨s4, _, _, _, _,
        Eval.ifNz_true (WExpr.fits_reg (by rw [he0]; omega))
          (by simpa [he0] using hn'0) (Eval.seq hE1 hIf2),
        hs4Sc, by omega, hs4_A0, hPresAux,
        fun aid j h45 hNotA ↦ by
          have hAu : ¬ AllocUnder s.scope s.nextArr aid := by
            rcases h45 with rfl | rfl
            · exact hFresh 4 (by decide)
            · exact hFresh 5 (by decide)
          have hF2 : ¬ AllocUnder s2.scope s2.nextArr aid := fun hA ↦
            hAu (AllocUnder.mono (by omega) (hsc ▸ hs2Sc ▸ hA))
          have hF3 : ¬ AllocUnder s3.scope s3.nextArr aid := fun hA ↦
            hAu (AllocUnder.mono (by omega) (hsc ▸ hs3Sc ▸ hA))
          have h45' : aid = s1.arrEnv 4 ∨ aid = s1.arrEnv 5 := by
            rw [hs1_a5 4 (by omega), hs1_a5 5 (by omega)]; exact h45
          rw [hs4_pres aid j hF3, hs3_pres aid j hF2, hs2_pres45 aid j h45' hNotA,
            hs1_pres aid j hAu],
        hs4_01,
        fun side hSide ↦ hs4_bal side fun i hi ↦ by
          have hE := hSide i hi
          have hV : (⟨s3.mem (s3.arrEnv 0) (actStart + i), hs3_slice.act_lt i hi⟩ : Fin n) =
              ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ :=
            Fin.ext (hs3_mem03 0 (by omega) _)
          rw [hV]; exact hE,
        fun p hp ↦ by
          rcases hp with h1 | (h2 | (h3 | h4))
          · exact Or.inr (Or.inr (hLift _ (hT1 p h1)))
          · rcases hT2 p h2 with ⟨ha, v, hv, hp2⟩ | ⟨ha, v, hv, hp2⟩ | hA
            · exact Or.inl ⟨ha.trans (hs1_a5 4 (by omega)), v, hv, hp2⟩
            · exact Or.inr (Or.inl ⟨ha.trans (hs1_a5 5 (by omega)), v, hv, hp2⟩)
            · exact Or.inr (Or.inr hA)
          · exact Or.inr (Or.inr (hT3 p h3))
          · exact Or.inr (Or.inr (hT4 p h4)),
        fun p hp ↦ by
          rcases hp with hr | (h1 | (hc | (h2 | (h3 | h4))))
          · exact False.elim hr
          · rcases hR1 p h1 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLift _ h))))))
          · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hc)
          · rcases hR2 p h2 with ⟨ha, h1', h2'⟩ | hA
            · exact Or.inl ⟨ha.trans (hs1_a5 0 (by omega)), h1', h2'⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hA)))))
          · rcases hR3 p h3 with ⟨ha, h1', h2'⟩ | ⟨ha, v, hv, h1', h2'⟩ | ⟨ha, v, hv, hp2⟩ |
              ⟨ha, v, hv, hp2⟩ | ⟨ha, v, hv, hp2⟩ | hA
            · exact Or.inl ⟨ha.trans ((hs2_a7 0 (by omega)).trans (hs1_a5 0 (by omega))), h1', h2'⟩
            · exact Or.inr (Or.inl ⟨ha.trans ((hs2_a7 1 (by omega)).trans (hs1_a5 1 (by omega))),
                v, hv, by rw [← hs2_mem03 2 (by omega)]; exact h1',
                by rw [← hs2_mem03 3 (by omega)]; exact h2'⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨ha.trans ((hs2_a7 2 (by omega)).trans
                (hs1_a5 2 (by omega))), v, hv, hp2⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha.trans ((hs2_a7 4 (by omega)).trans
                (hs1_a5 4 (by omega))), v, hv, hp2⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha.trans
                ((hs2_a7 5 (by omega)).trans (hs1_a5 5 (by omega))), v, hv, hp2⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hA)))))
          · rcases hR4 p h4 with ⟨ha, h1', h2'⟩ | ⟨ha, v, hv, hp2⟩ | ⟨ha, v, hv, hp2⟩ | hA
            · exact Or.inl ⟨ha.trans ((hs3_a7 0 (by omega)).trans
                ((hs2_a7 0 (by omega)).trans (hs1_a5 0 (by omega)))), h1', h2'⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha.trans ((hs3_a7 4 (by omega)).trans
                ((hs2_a7 4 (by omega)).trans (hs1_a5 4 (by omega)))), v, hv, hp2⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha.trans
                ((hs3_a7 5 (by omega)).trans ((hs2_a7 5 (by omega)).trans (hs1_a5 5 (by omega)))),
                v, hv, hp2⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hA))))),
        by rw [hCondC]; simp; omega,
        by simp at hDBal ⊢; omega⟩

/-- **`Lemma~\ref{lem:two-graph-sparsification}`** (`main.tex` L264–269): the vertices of any
graph `G` with `n` vertices and `m` edges can be deterministically partitioned into two parts
`H₁` and `H₂`, each inducing at most `5 m / 12` edges, in `O(n + m)` work and
`O(log (n + 1) * log (2 m))` depth on a CREW PRAM. -/
theorem two_graph_sparsification {w n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : PRAMState}
    (hw : 4 ≤ w) (hBound : 16 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hFresh1 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hCSR : CSRGraph G w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    ∃ s' W D R T, ∃ side : Fin n → Bool,
      Eval .crew w twoGraphSparsificationProg s s' W D R T ∧
      (∀ v : Fin n, side v = decide (s'.mem (s'.arrEnv 0) v.1 = 1)) ∧
      (∀ v : Fin n, s'.mem (s'.arrEnv 0) v.1 ≤ 1) ∧
      12 * inducedEdgeCount G (Finset.univ.filter (fun v ↦ side v = false)) ≤
        5 * G.edgeFinset.card ∧
      12 * inducedEdgeCount G (Finset.univ.filter (fun v ↦ side v = true)) ≤
        5 * G.edgeFinset.card ∧
      W ≤ 381000 * (n + G.edgeFinset.card + 2) ∧
      D ≤ 13600 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * G.edgeFinset.card) + 1) := by
  set m := G.edgeFinset.card
  have hOffLt : ∀ i ≤ n, s.mem (s.arrEnv 0) i < 2 ^ w := fun _ hi ↦ hCSR.off_lt hi
  let a2 : ArrId := s.nextArr :: s.scope
  let a3 : ArrId := (s.nextArr + 1) :: s.scope
  let a4 : ArrId := (s.nextArr + 2) :: s.scope
  let a5 : ArrId := (s.nextArr + 3) :: s.scope
  let a6 : ArrId := (s.nextArr + 4) :: s.scope
  have hConsNe : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → (k₁ :: s.scope) ≠ (k₂ :: s.scope) :=
    fun _ _ h hEq ↦ h (List.cons.inj hEq).1
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 2) (var := 15)
      (lenExpr := .reg 0) (initExpr := .reg 15) (s := s) (WExpr.fits_reg (by rw [he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [he0] using hi
        exact ⟨by omega, WExpr.fits_reg (by simp; omega)⟩) with ⟨mem1, hE1, hw1, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 2 a2, nextArr := s.nextArr + 1 }
  have hs1_m0 : ∀ j, mem1 (s.arrEnv 0) j = s.mem (s.arrEnv 0) j := fun j ↦
    ho1 _ j (Or.inl (AllocUnder.ne_of_not hFresh0 (AllocUnder.self s.scope _)))
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 3) (var := 15)
      (lenExpr := .reg 0) (initExpr := .load 0 (.reg 15)) (s := s1)
      (WExpr.fits_reg (by simp [s1, he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [s1, he0] using hi
        exact ⟨by omega, WExpr.fits_load (WExpr.fits_reg (by simp; omega))
          (by simpa [s1, hs1_m0] using hOffLt i (by omega))⟩) with
    ⟨mem2, hE2, hw2, ho2⟩
  let s2 : PRAMState :=
    { s1 with mem := mem2, arrEnv := Function.update s1.arrEnv 3 a3, nextArr := s1.nextArr + 1 }
  have hs2_m0 : ∀ j, mem2 (s.arrEnv 0) j = s.mem (s.arrEnv 0) j := fun j ↦
    (ho2 _ j (Or.inl (AllocUnder.ne_of_not hFresh0
      (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)))))).trans (hs1_m0 j)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 4) (var := 15)
      (lenExpr := .reg 0) (initExpr := .load 0 (.add (.reg 15) (.const 1))) (s := s2)
      (WExpr.fits_reg (by simp [s2, s1, he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [s2, s1, he0] using hi
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_add (WExpr.fits_reg (by simp; omega)) (WExpr.fits_const (by omega))
            (by simp; omega))
          (by
            simpa [s2, s1, hs2_m0] using
              hOffLt (i + 1) (by omega))⟩) with
    ⟨mem3, hE3, hw3, ho3⟩
  let s3 : PRAMState :=
    { s2 with mem := mem3, arrEnv := Function.update s2.arrEnv 4 a4, nextArr := s2.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 5) (var := 15)
      (lenExpr := .reg 0) (initExpr := .const 0) (s := s3)
      (WExpr.fits_reg (by simp [s3, s2, s1, he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [s3, s2, s1, he0] using hi
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with ⟨mem4, hE4, _, ho4⟩
  let s4 : PRAMState :=
    { s3 with mem := mem4, arrEnv := Function.update s3.arrEnv 5 a5, nextArr := s3.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 6) (var := 15)
      (lenExpr := .reg 0) (initExpr := .const 0) (s := s4)
      (WExpr.fits_reg (by simp [s4, s3, s2, s1, he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [s4, s3, s2, s1, he0] using hi
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with ⟨mem5, hE5, _, ho5⟩
  let s5 : PRAMState :=
    { s4 with mem := mem5, arrEnv := Function.update s4.arrEnv 6 a6, nextArr := s4.nextArr + 1 }
  have hs1Nx : s1.nextArr = s.nextArr + 1 := rfl
  have hs2Nx : s2.nextArr = s.nextArr + 2 := rfl
  have hs3Nx : s3.nextArr = s.nextArr + 3 := rfl
  have hs4Nx : s4.nextArr = s.nextArr + 4 := rfl
  have hNe1 : ∀ k, s.arrEnv 1 ≠ (s.nextArr + k) :: s.scope := fun k ↦
    AllocUnder.ne_of_not hFresh1 (AllocUnder.mono (by omega) (AllocUnder.self s.scope _))
  have hs5_m1 : ∀ j, s5.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j := fun j ↦ by
    have h5 := ho5 _ j (Or.inl (hNe1 4))
    have h4 := ho4 _ j (Or.inl (hNe1 3))
    have h3 := ho3 _ j (Or.inl (hNe1 2))
    have h2 := ho2 _ j (Or.inl (hNe1 1))
    have h1 := ho1 _ j (Or.inl (AllocUnder.ne_of_not hFresh1 (AllocUnder.self s.scope _)))
    exact h5.trans (h4.trans (h3.trans (h2.trans h1)))
  have hs5_m2 : ∀ i < n, s5.mem a2 i = i := fun i hi ↦ by
    have h5 := ho5 a2 i (Or.inl (hConsNe _ _ (by omega)))
    have h4 := ho4 a2 i (Or.inl (hConsNe _ _ (by omega)))
    have h3 := ho3 a2 i (Or.inl (hConsNe _ _ (by omega)))
    have h2 := ho2 a2 i (Or.inl (hConsNe _ _ (by omega)))
    have h1 := hw1 i (by simpa [he0] using hi)
    exact h5.trans (h4.trans (h3.trans (h2.trans (by simpa using h1))))
  have hs5_m3 : ∀ i < n, s5.mem a3 i = s.mem (s.arrEnv 0) i := fun i hi ↦ by
    have h5 := ho5 a3 i (Or.inl (hConsNe _ _ (by omega)))
    have h4 := ho4 a3 i (Or.inl (hConsNe _ _ (by omega)))
    have h3 := ho3 a3 i (Or.inl (hConsNe _ _ (by omega)))
    have h2 := hw2 i (by simpa [s1, he0] using hi)
    exact h5.trans (h4.trans (h3.trans (by simpa [s1, hs1_m0] using h2)))
  have hs5_m4 : ∀ i < n, s5.mem a4 i = s.mem (s.arrEnv 0) (i + 1) := fun i hi ↦ by
    have h5 := ho5 a4 i (Or.inl (hConsNe _ _ (by omega)))
    have h4 := ho4 a4 i (Or.inl (hConsNe _ _ (by omega)))
    have h3 := hw3 i (by simpa [s2, s1, he0] using hi)
    exact h5.trans (h4.trans
      (by simpa [s2, s1, hs2_m0] using h3))
  let sc6 : PRAMState :=
    { mem := s5.mem
      env := fun i ↦
        ([WExpr.reg 0, WExpr.const 0].map (WExpr.eval w s5.mem s5.arrEnv s5.env)).getD i 0
      arrEnv := fun i ↦ s5.arrEnv ([2, 1, 3, 4, 5, 6].getD i 0)
      scope := s5.nextArr :: s5.scope
      nextArr := 0 }
  have hsc6_a : sc6.arrEnv 0 = a2 ∧ sc6.arrEnv 1 = s.arrEnv 1 ∧ sc6.arrEnv 2 = a3 ∧
      sc6.arrEnv 3 = a4 ∧ sc6.arrEnv 4 = a5 ∧ sc6.arrEnv 5 = a6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sc6, s5, s4, s3, s2, s1]
  have hSlice6 : SubgraphSlice G Finset.univ w sc6.mem (sc6.arrEnv 0) (sc6.arrEnv 1)
      (sc6.arrEnv 2) (sc6.arrEnv 3) 0 n := by
    rw [hsc6_a.1, hsc6_a.2.1, hsc6_a.2.2.1, hsc6_a.2.2.2.1]
    refine ⟨fun i hi ↦ by simp [sc6, hs5_m2 i hi, hi],
      fun i₁ h₁ i₂ h₂ hEq ↦ by simpa [sc6, hs5_m2 i₁ h₁, hs5_m2 i₂ h₂] using hEq,
      fun v ↦ by
        simp only [Finset.mem_univ, true_iff]
        exact ⟨v.1, v.isLt, by simp [sc6, hs5_m2 v.1 v.isLt]⟩,
      fun v _ ↦ by
        change s5.mem a3 v.1 ≤ s5.mem a4 v.1 ∧ s5.mem a4 v.1 < 2 ^ w
        rw [hs5_m3 v.1 v.isLt, hs5_m4 v.1 v.isLt]
        exact ⟨hCSR.off_mono (by omega) (by omega), hOffLt (v.1 + 1) (by omega)⟩,
      fun v _ j h1 h2 ↦ by
        change s5.mem a3 v.1 ≤ j at h1; change j < s5.mem a4 v.1 at h2
        rw [hs5_m3 v.1 v.isLt] at h1; rw [hs5_m4 v.1 v.isLt] at h2
        change s5.mem (s.arrEnv 1) j < n
        rw [hs5_m1]; exact (hCSR.adj_mem v j h1 h2).1,
      fun v _ j₁ j₂ h1 h2 h3 h4 hEq ↦ by
        change s5.mem a3 v.1 ≤ j₁ at h1; change j₁ < s5.mem a4 v.1 at h2
        change s5.mem a3 v.1 ≤ j₂ at h3; change j₂ < s5.mem a4 v.1 at h4
        rw [hs5_m3 v.1 v.isLt] at h1 h3; rw [hs5_m4 v.1 v.isLt] at h2 h4
        change s5.mem (s.arrEnv 1) j₁ = s5.mem (s.arrEnv 1) j₂ at hEq
        rw [hs5_m1, hs5_m1] at hEq
        exact hCSR.adj_nodup v j₁ j₂ h1 h2 h3 h4 hEq,
      fun v _ u ↦ by
        simp only [Finset.mem_univ, true_and]
        change G.Adj v u ↔
          ∃ j, s5.mem a3 v.1 ≤ j ∧ j < s5.mem a4 v.1 ∧ s5.mem (s.arrEnv 1) j = u.1
        simp only [hs5_m3 v.1 v.isLt, hs5_m4 v.1 v.isLt, hs5_m1]
        constructor
        · exact fun hadj ↦ hCSR.exists_pos_of_adj hadj
        · rintro ⟨j, h1, h2, hju⟩
          have hM := hCSR.adj_mem v j h1 h2
          have hEq : (⟨s.mem (s.arrEnv 1) j, hM.1⟩ : Fin n) = u := Fin.ext hju
          exact hEq ▸ hM.2⟩
  have hUnivE : inducedEdgeCount G Finset.univ = m := inducedEdgeCount_univ G
  rcases eval_twoGraphSparsificationSubgraphProg (w := w) (n := n) (n' := n) (actStart := 0)
      (G := G) (A := Finset.univ) (s := sc6) (sc := sc6.scope) (baseNext := 0)
      hw (by rw [hUnivE]; omega) rfl (le_refl _)
      (by simp [sc6, s5, s4, s3, s2, s1, he0])
      (by simp [sc6])
      (by rw [hsc6_a.2.2.2.2.1, hsc6_a.2.2.2.2.2]; simp [a5, a6])
      (fun reg hreg ↦ by
        rw [hsc6_a.2.2.2.2.1, hsc6_a.2.2.2.2.2]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl
        · rw [hsc6_a.1]; exact ⟨by simp [a2, a5], by simp [a2, a6]⟩
        · rw [hsc6_a.2.1]; exact ⟨hNe1 3, hNe1 4⟩
        · rw [hsc6_a.2.2.1]; exact ⟨by simp [a3, a5], by simp [a3, a6]⟩
        · rw [hsc6_a.2.2.2.1]; exact ⟨by simp [a4, a5], by simp [a4, a6]⟩)
      (fun reg hreg hA ↦ by
        have hAu := AllocUnder.of_child hA
        have hs5Nx : s5.nextArr = s.nextArr + 5 := rfl
        rw [hs5Nx] at hAu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hsc6_a.1] at hAu; exact not_allocUnder_cons_of_lt (by omega) hAu
        · rw [hsc6_a.2.1] at hAu; exact hFresh1 (AllocUnder.mono (by omega) hAu)
        · rw [hsc6_a.2.2.1] at hAu; exact not_allocUnder_cons_of_lt (by omega) hAu
        · rw [hsc6_a.2.2.2.1] at hAu; exact not_allocUnder_cons_of_lt (by omega) hAu
        · rw [hsc6_a.2.2.2.2.1] at hAu; exact not_allocUnder_cons_of_lt (by omega) hAu
        · rw [hsc6_a.2.2.2.2.2] at hAu; exact not_allocUnder_cons_of_lt (by omega) hAu)
      hSlice6 with
    ⟨sb6, W6, D6, R6, T6, hEb6, _, _, _, _, _, h01, hBal, _, _, hW6, hD6⟩
  rw [hUnivE] at hW6 hD6
  have hCall6 : Eval .crew w
      (.call [.reg 0, .const 0] [2, 1, 3, 4, 5, 6] [] [0] twoGraphSparsificationSubgraphProg)
      s5 _ _ _ _ _ :=
    Eval.call (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by simp [s5, s4, s3, s2, s1, he0]; omega)
      · exact WExpr.fits_const (by omega)) hEb6
  set s6 : PRAMState :=
    { s5 with
      mem := sb6.mem
      env := writeRegs s5.env [] ((List.range 0).map sb6.env)
      arrEnv := writeRegs s5.arrEnv [0] ((List.range 1).map sb6.arrEnv)
      nextArr := s5.nextArr + 1 }
  have hs6_a0 : s6.arrEnv 0 = sb6.arrEnv 0 := by simp [s6]
  let side : Fin n → Bool := fun v ↦ decide (s6.mem (s6.arrEnv 0) v.1 = 1)
  have hBal' := hBal side fun i hi ↦ by
    have hV : (⟨sc6.mem (sc6.arrEnv 0) (0 + i), hSlice6.act_lt i hi⟩ : Fin n) = ⟨i, hi⟩ :=
      Fin.ext (by dsimp only; rw [hsc6_a.1]; simpa [sc6] using hs5_m2 i hi)
    rw [hV]; simp [side, s6]
  rw [hUnivE] at hBal'
  have hL : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = n := he0
  have hL1 : (WExpr.reg 0).eval w s1.mem s1.arrEnv s1.env = n := he0
  have hL2 : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n := he0
  have hL3 : (WExpr.reg 0).eval w s3.mem s3.arrEnv s3.env = n := he0
  have hL4 : (WExpr.reg 0).eval w s4.mem s4.arrEnv s4.env = n := he0
  have hC3 : (WExpr.load 0 (.add (.reg 15) (.const 1))).cost = 4 := by decide
  have hDPos : 1 ≤ (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m) + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hD6' : D6 ≤ 13500 * ((Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m) + 1)) := by
    rw [← Nat.mul_assoc]; exact hD6
  refine ⟨s6, _, _, _, _, side,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 hCall6)))),
    fun _ ↦ rfl, fun v ↦ by rw [hs6_a0]; exact h01 v.1 v.isLt, hBal'.1, hBal'.2,
    by
      rw [hL, hL1, hL2, hL3, hL4, hC3]
      simp; omega,
    by
      rw [hC3, Nat.mul_assoc]
      simp; omega⟩

end Papers.arxiv_2608_08296
