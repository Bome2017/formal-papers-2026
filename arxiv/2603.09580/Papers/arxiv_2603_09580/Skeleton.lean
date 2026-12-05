module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.SkeletonFuse
public import Papers.arxiv_2603_09580.PauliFlowEquiv

import Papers.arxiv_2603_09580.GraphState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of ZX-Flow and Pauli Flow up to Clifford Equivalence (Theorem 4.11)

This module completes Section 4.2 (`sec:pauli-flow-equiv`) of Aleks Kissinger and John van de
Wetering, *"ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams"*
(`arXiv:2603.09580`):

- `skeletonDiagram_hasStrongZXFlow_of_hasZXFlow`: upgrades any focused ZX-flow on `skeletonDiagram`
  to a `StrongZXFlow` via a 2-tier partial order (all Clifford spiders below all non-Clifford
  spiders) and explicit local flow semiwebs for all six Clifford spider roles.
- `IsGraphLike.ulift` and `HasPauliFlowFor.ulift`: universe-lifting invariance of `IsGraphLike`
  and `HasPauliFlowFor`.
- `exists_stripIsolatedY`: strips isolated 0-legged `Z(±π/2)` spiders from any graph-like diagram
  via a single `CliffordStep.cliffordSub`, preserving `IsGraphLike` and `HasPauliFlowFor`.
- **Theorem 4.11 (`thm:zx-flow-iff-pauli-flow`)**:
  `ZXDiagram.hasZXFlow_iff_cliffordEquiv_graphLike_pauliFlow` — a ZX-diagram `D` has ZX-flow if
  and only if it is Clifford-equivalent to a graph-like ZX-diagram `D'` whose induced labelled
  open graph admits Pauli flow.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.2 (Theorem 4.11).
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

universe u v

namespace ZXDiagram

variable {n m : ℕ}

/-! ### 1. Universe pullback of `HasZXFlow` and phase helper -/

private theorem not_isCliffordPhase_add_of_left {α β : ℝ}
    (hα : IsCliffordPhase α) (hβ : ¬ IsCliffordPhase β) : ¬ IsCliffordPhase (α + β) := by
  intro hsum
  apply hβ
  rcases (isCliffordPhase_iff_exists α).mp hα with ⟨a, rfl⟩
  rcases (isCliffordPhase_iff_exists (a * (Real.pi / 2) + β)).mp hsum with ⟨c, hc⟩
  refine (isCliffordPhase_iff_exists β).mpr ⟨c - a, ?_⟩
  push_cast; linarith

/-- Pulling back `HasZXFlow` along universe lifting `ulift`. -/
theorem ulift_hasZXFlow_mp {D : ZXDiagram.{0} n m} (h : (D.ulift.{0, u}).HasZXFlow) :
    D.HasZXFlow := by
  obtain ⟨F⟩ := (D.ulift.{0, u}.hasZXFlow_iff).mp h
  have hnc_iff : ∀ ν : D.Node,
      D.IsNonCliffordSpider ν ↔ (D.ulift.{0, u}).IsNonCliffordSpider ⟨ν⟩ := fun ν ↦ by
    simp [isNonCliffordSpider_iff, isSpider_iff, ulift]
  refine (D.hasZXFlow_iff).mpr ⟨{
    le := fun a b ↦ F.le ⟨a⟩ ⟨b⟩
    le_refl := fun ν hν ↦ F.le_refl ⟨ν⟩ ((hnc_iff ν).mp hν)
    le_trans := fun a b c ha hb hc hab hbc ↦
      F.le_trans ⟨a⟩ ⟨b⟩ ⟨c⟩ ((hnc_iff a).mp ha) ((hnc_iff b).mp hb) ((hnc_iff c).mp hc) hab hbc
    le_antisymm := fun a b ha hb hab hba ↦
      congrArg ULift.down (F.le_antisymm ⟨a⟩ ⟨b⟩ ((hnc_iff a).mp ha) ((hnc_iff b).mp hb) hab hba)
    lZ := fun i ↦ pullbackUlift.{u} (F.lZ i)
    lX := fun i ↦ pullbackUlift.{u} (F.lX i)
    flow := fun ν ↦ pullbackUlift.{u} (F.flow ⟨ν⟩)
    lZ_semiweb := fun i ↦ ulift_isPauliSemiweb_pullback.{u} (F.lZ_semiweb i)
    lZ_input := fun i ↦ (D.isInputZ_iff i _).mpr fun i' ↦ by
      rw [symplecticVec_pullbackUlift]
      exact ((D.ulift.{0, u}).isInputZ_iff i (F.lZ i)).mp (F.lZ_input i) i'
    lZ_defects := fun i ν hd ↦ (hnc_iff ν).mpr
      (F.lZ_defects i ⟨ν⟩ ((ulift_hasDefect_pullback.{u} (F.lZ_semiweb i) ν).mp hd))
    lX_semiweb := fun i ↦ ulift_isPauliSemiweb_pullback.{u} (F.lX_semiweb i)
    lX_input := fun i ↦ (D.isInputX_iff i _).mpr fun i' ↦ by
      rw [symplecticVec_pullbackUlift]
      exact ((D.ulift.{0, u}).isInputX_iff i (F.lX i)).mp (F.lX_input i) i'
    lX_defects := fun i ν hd ↦ (hnc_iff ν).mpr
      (F.lX_defects i ⟨ν⟩ ((ulift_hasDefect_pullback.{u} (F.lX_semiweb i) ν).mp hd))
    flow_semiweb := fun ν hν ↦
      ulift_isPauliSemiweb_pullback.{u} (F.flow_semiweb ⟨ν⟩ ((hnc_iff ν).mp hν))
    flow_noInput := fun ν hν ↦ (D.noInputSupport_iff _).mpr fun i ↦ by
      rw [symplecticVec_pullbackUlift]
      exact ((D.ulift.{0, u}).noInputSupport_iff _).mp (F.flow_noInput ⟨ν⟩ ((hnc_iff ν).mp hν)) i
    flow_piDefect := fun ν hν ↦
      (ulift_hasPiDefect_pullback.{u} (F.flow_semiweb ⟨ν⟩ ((hnc_iff ν).mp hν))
        ((D.isNonCliffordSpider_iff ν).mp hν).1).mpr (F.flow_piDefect ⟨ν⟩ ((hnc_iff ν).mp hν))
    flow_defects := fun ν hν ν' hd ↦ by
      obtain ⟨hnc', hle⟩ := F.flow_defects ⟨ν⟩ ((hnc_iff ν).mp hν) ⟨ν'⟩
        ((ulift_hasDefect_pullback.{u} (F.flow_semiweb ⟨ν⟩ ((hnc_iff ν).mp hν)) ν').mp hd)
      exact ⟨(hnc_iff ν').mpr hnc', hle⟩ }⟩

/-! ### 2. Upgrading focused `ZXFlow` on `skeletonDiagram` to `StrongZXFlow` (Step 7) -/

/-- Any `ZXFlow` on `skeletonDiagram` (with Clifford core phases `ph` and non-Clifford leaf phases
`αs`) upgrades to a `StrongZXFlow`. -/
theorem skeletonDiagram_hasStrongZXFlow_of_hasZXFlow (k : ℕ)
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ)
    (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ)
    (hph_cl : ∀ q, IsCliffordPhase (ph q))
    (hα_nc : ∀ r, ¬ IsCliffordPhase (αs r))
    (hflow : (skeletonDiagram n m k adj ph Hbd αs c).HasZXFlow) :
    (skeletonDiagram n m k adj ph Hbd αs c).HasStrongZXFlow := by
  classical
  let S := skeletonDiagram n m k adj ph Hbd αs c
  obtain ⟨F, hFoc⟩ := (S.hasFocusedZXFlow_iff).mp ((S.hasZXFlow_iff_hasFocusedZXFlow).mp hflow)
  let nCore (q : Fin (n + (m + k))) : S.Node := SkelNode.core q
  let nEdge (e : GraphEdge (n + (m + k)) adj) : S.Node := SkelNode.edge e
  let nPort (q : {q : Fin (n + (m + k)) // Hbd q = true}) : S.Node := SkelNode.port q
  let nBuf (qb : {q : Fin (n + (m + k)) // hasBufPort n m k Hbd q = true}) : S.Node :=
    SkelNode.buf qb
  let nLeaf (rf : {r : Fin k // (!Hbd (portK n m k r)) = false}) : S.Node := SkelNode.leaf rf
  let wIn (i : Fin n) : S.Wire := SkelWire.extIn i
  let wOut (j : Fin m) : S.Wire := SkelWire.extOut j
  let wPort (q : {q : Fin (n + (m + k)) // Hbd q = true}) : S.Wire := SkelWire.port q
  let wBuf (qb : {q : Fin (n + (m + k)) // hasBufPort n m k Hbd q = true}) : S.Wire :=
    SkelWire.buf qb
  let wLeaf (rf : {r : Fin k // (!Hbd (portK n m k r)) = false}) : S.Wire := SkelWire.leaf rf
  have hH_leaf : ∀ rf : {r : Fin k // (!Hbd (portK n m k r)) = false},
      Hbd (portK n m k rf.1) = true := fun rf ↦ by
    cases hH : Hbd (portK n m k rf.1) with
    | true => rfl
    | false => have := rf.2; simp [hH] at this
  have hS_spZ : ∀ ν : S.Node, S.IsSpider ν → S.nodeType ν = .Z :=
    (skeletonDiagram_isGraphLike k adj ph Hbd αs c).spiders_Z
  -- Helper: parityBit of a Z-spider when no adjacent wire has X-support or phase is not odd half-pi
  have hpar_sum : ∀ (w : PauliOp S.Wire), S.IsPauliSemiweb w → ∀ (ν : S.Node), S.IsSpider ν →
      (¬ IsOddHalfPiMultiple (S.phase ν) ∨ ∀ e ∈ S.adjWires ν, w.xVec e = 0) →
      S.parityBit ν w = ∑ e ∈ S.adjWires ν, w.zVec e := by
    intro w hsw ν hsp hcond
    have hZ : S.nodeType ν = .Z := hS_spZ ν hsp
    have hiff : S.parityBit ν w = 0 ↔ (∑ e ∈ S.adjWires ν, w.zVec e) = 0 := by
      rw [← S.condParityAt_iff_parityBit_eq_zero hsw hsp, S.condParityAt_iff]
      have hev : Even ((S.adjWires ν).filter (S.hasSameSupport ν w)).card ↔
          (∑ e ∈ S.adjWires ν, w.zVec e) = 0 := by
        have hf : (S.adjWires ν).filter (S.hasSameSupport ν w) =
            (S.adjWires ν).filter (fun e ↦ w.zVec e ≠ 0) := by
          ext e; simp [S.hasSameSupport_Z hZ, hasZSupport_iff_ne_zero]
        rw [hf, card_filter_ne_zero_even_iff]
      rw [hev]
      rcases hcond with hnotOdd | hnoX
      · simp [hnotOdd]
      · have hnoOpp : ∀ e ∈ S.adjWires ν, ¬ S.hasOppSupport ν w e := fun e he ho ↦ by
          rw [S.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero] at ho
          exact ho (hnoX e he)
        by_cases hodd : IsOddHalfPiMultiple (S.phase ν)
        · simp only [hodd, eq_true hnoOpp, true_implies, iff_true, not_true_eq_false,
            false_implies, and_true]
        · simp [hodd]
    rcases zmod2_cases (S.parityBit ν w) with h1 | h1 <;>
      rcases zmod2_cases (∑ e ∈ S.adjWires ν, w.zVec e) with h2 | h2
    · rw [h1, h2]
    · exfalso; have := hiff.mp h1; rw [h2] at this; exact one_ne_zero this
    · exfalso; have := hiff.mpr h2; rw [h1] at this; exact one_ne_zero this
    · rw [h1, h2]
  -- Core helper for any Clifford spider flow web
  have mkCliffordFlow : ∀ (ν₀ : S.Node), S.IsSpider ν₀ → IsCliffordPhase (S.phase ν₀) →
      (S.adjWires ν₀).Nonempty →
      ∀ (w : PauliOp S.Wire), S.IsPauliSemiweb w → S.noInputSupport w →
      S.parityBit ν₀ w = 1 →
      (∀ ν', S.IsSpider ν' → ν' ≠ ν₀ → ¬ S.IsNonCliffordSpider ν' → S.parityBit ν' w = 0) →
      S.HasPiDefect w ν₀ ∧ ∀ ν', S.HasDefect w ν' → ν' = ν₀ ∨ S.IsNonCliffordSpider ν' := by
    intro ν₀ hsp₀ hcl₀ hne₀ w hsw hnoI hpb₀ hpb_other
    refine ⟨?_, ?_⟩
    · rw [S.hasPiDefect_iff_of_semiweb hsw hsp₀]
      refine ⟨hne₀, ?_, .inl hcl₀⟩
      rw [S.condParityAt_iff_parityBit_eq_zero hsw hsp₀, hpb₀]; decide
    · intro ν' hd
      have hsp' : S.IsSpider ν' := by
        rcases S.isSpider_or_isHGate ν' with hsp | hh
        · exact hsp
        · exact (S.not_hasDefect_H_of_semiweb hsw hh hd).elim
      by_cases hEq : ν' = ν₀
      · exact .inl hEq
      · by_cases hnc : S.IsNonCliffordSpider ν'
        · exact .inr hnc
        · exfalso
          have hcl' : IsCliffordPhase (S.phase ν') := by
            by_contra hnotCl
            exact hnc ((S.isNonCliffordSpider_iff ν').mpr ⟨hsp', hnotCl⟩)
          have hdef := (S.hasDefect_iff_of_semiweb hsw hsp').mp hd
          rcases hdef.2 with hnotPar | ⟨_, hnotCl⟩
          · exact hnotPar ((S.condParityAt_iff_parityBit_eq_zero hsw hsp').mpr
              (hpb_other ν' hsp' hEq hnc))
          · exact hnotCl hcl'
  -- Helper: single-Z wire semiweb on external input `i`
  let eIn (i : Fin n) : PauliOp S.Wire :=
    PauliOp.ofLocalFactors 0 fun e ↦ if e = wIn i then (0, 1) else (0, 0)
  have heIn_sw : ∀ i : Fin n, S.IsPauliSemiweb (eIn i) := by
    intro i; rw [S.isPauliSemiweb_iff_conds]
    refine ⟨(S.condH_iff _).mpr fun ν w₁ w₂ hH _ hpair ↦ ?_,
      (S.condAllOrNothing_iff _).mpr fun ν hsp ↦ .inl fun e _ ↦ ?_⟩
    · have h1 : w₁ ≠ wIn i := fun hEq ↦ by
        have hadj : S.adj ν (wIn i) := (S.mem_adjWires_iff ν _).mp (by rw [hpair, ← hEq]; simp)
        rw [S.isHGate_iff] at hH
        cases ν with | core _ | buf _ | leaf _ => nomatch hH | edge _ | port _ => exact hadj
      have h2 : w₂ ≠ wIn i := fun hEq ↦ by
        have hadj : S.adj ν (wIn i) := (S.mem_adjWires_iff ν _).mp (by rw [hpair, ← hEq]; simp)
        rw [S.isHGate_iff] at hH
        cases ν with | core _ | buf _ | leaf _ => nomatch hH | edge _ | port _ => exact hadj
      dsimp only [eIn]
      rw [ofLocalFactors_xVec, ofLocalFactors_zVec, ofLocalFactors_xVec, ofLocalFactors_zVec]
      simp [h1, h2]
    · rw [S.hasOppSupport_Z (hS_spZ ν hsp), hasXSupport_iff_ne_zero, not_not]
      dsimp only [eIn]; rw [ofLocalFactors_xVec]; split_ifs <;> rfl
  have heIn_par : ∀ (i : Fin n) (ν : S.Node), S.IsSpider ν →
      S.parityBit ν (eIn i) = if S.adj ν (wIn i) then 1 else 0 := by
    intro i ν hsp
    rw [hpar_sum (eIn i) (heIn_sw i) ν hsp
      (.inr fun e _ ↦ by dsimp only [eIn]; rw [ofLocalFactors_xVec]; split_ifs <;> rfl)]
    have hterm : ∀ e ∈ S.adjWires ν, (eIn i).zVec e = if e = wIn i then 1 else 0 := fun e _ ↦ by
      dsimp only [eIn]; rw [ofLocalFactors_zVec]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [S.mem_adjWires_iff]
  -- Helper: single-Z wire semiweb on external output `j`
  let eOut (j : Fin m) : PauliOp S.Wire :=
    PauliOp.ofLocalFactors 0 fun e ↦ if e = wOut j then (0, 1) else (0, 0)
  have heOut_sw : ∀ j : Fin m, S.IsPauliSemiweb (eOut j) := by
    intro j; rw [S.isPauliSemiweb_iff_conds]
    refine ⟨(S.condH_iff _).mpr fun ν w₁ w₂ hH _ hpair ↦ ?_,
      (S.condAllOrNothing_iff _).mpr fun ν hsp ↦ .inl fun e _ ↦ ?_⟩
    · have h1 : w₁ ≠ wOut j := fun hEq ↦ by
        have hadj : S.adj ν (wOut j) := (S.mem_adjWires_iff ν _).mp (by rw [hpair, ← hEq]; simp)
        rw [S.isHGate_iff] at hH
        cases ν with | core _ | buf _ | leaf _ => nomatch hH | edge _ | port _ => exact hadj
      have h2 : w₂ ≠ wOut j := fun hEq ↦ by
        have hadj : S.adj ν (wOut j) := (S.mem_adjWires_iff ν _).mp (by rw [hpair, ← hEq]; simp)
        rw [S.isHGate_iff] at hH
        cases ν with | core _ | buf _ | leaf _ => nomatch hH | edge _ | port _ => exact hadj
      dsimp only [eOut]
      rw [ofLocalFactors_xVec, ofLocalFactors_zVec, ofLocalFactors_xVec, ofLocalFactors_zVec]
      simp [h1, h2]
    · rw [S.hasOppSupport_Z (hS_spZ ν hsp), hasXSupport_iff_ne_zero, not_not]
      dsimp only [eOut]; rw [ofLocalFactors_xVec]; split_ifs <;> rfl
  have heOut_noI : ∀ j : Fin m, S.noInputSupport (eOut j) := fun j ↦
    (S.noInputSupport_iff _).mpr fun i ↦ by
      rw [PauliOp.symplecticVec_apply]
      dsimp only [eOut]; rw [ofLocalFactors_xVec, ofLocalFactors_zVec]
      have hne : S.inputs i ≠ wOut j := fun h ↦ by cases h
      simp [hne]
  have heOut_par : ∀ (j : Fin m) (ν : S.Node), S.IsSpider ν →
      S.parityBit ν (eOut j) = if S.adj ν (wOut j) then 1 else 0 := by
    intro j ν hsp
    rw [hpar_sum (eOut j) (heOut_sw j) ν hsp
      (.inr fun e _ ↦ by dsimp only [eOut]; rw [ofLocalFactors_xVec]; split_ifs <;> rfl)]
    have hterm : ∀ e ∈ S.adjWires ν, (eOut j).zVec e = if e = wOut j then 1 else 0 := fun e _ ↦ by
      dsimp only [eOut]; rw [ofLocalFactors_zVec]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [S.mem_adjWires_iff]
  -- Helper: buffered X-semiweb on an external port `q₀` (`Hbd q₀ = true`)
  let bBuf (wExt : S.Wire) (q₀ : Fin (n + (m + k))) (hH : Hbd q₀ = true)
      (hb : hasBufPort n m k Hbd q₀ = true) : PauliOp S.Wire :=
    PauliOp.ofLocalFactors 0 fun e ↦
      if e = wExt ∨ e = wBuf ⟨q₀, hb⟩ then (1, 0)
      else if e = wPort ⟨q₀, hH⟩ then (0, 1)
      else (0, 0)
  have hbBuf_spec : ∀ (wExt : S.Wire) (q₀ : Fin (n + (m + k))) (hH : Hbd q₀ = true)
      (hb : hasBufPort n m k Hbd q₀ = true),
      S.adjWires (nBuf ⟨q₀, hb⟩) = {wExt, wBuf ⟨q₀, hb⟩} →
      (∀ ν, S.adj ν wExt ↔ ν = nBuf ⟨q₀, hb⟩) →
      wExt ≠ wBuf ⟨q₀, hb⟩ → wExt ≠ wPort ⟨q₀, hH⟩ →
      S.IsPauliSemiweb (bBuf wExt q₀ hH hb) ∧
      (∀ ν, S.IsSpider ν → S.parityBit ν (bBuf wExt q₀ hH hb) = if ν = nCore q₀ then 1 else 0) := by
    intro wExt q₀ hH hb hBufSet hwExt_adj hne1 hne2
    let w := bBuf wExt q₀ hH hb
    have hne3 : wBuf ⟨q₀, hb⟩ ≠ wPort ⟨q₀, hH⟩ := fun h ↦ by cases h
    have hx_eq : ∀ e : S.Wire, w.xVec e = if e = wExt ∨ e = wBuf ⟨q₀, hb⟩ then 1 else 0 := by
      intro e; dsimp only [w, bBuf]; rw [ofLocalFactors_xVec]; split_ifs <;> rfl
    have hz_eq : ∀ e : S.Wire, w.zVec e = if e = wPort ⟨q₀, hH⟩ then 1 else 0 := fun e ↦ by
      dsimp only [w, bBuf]; rw [ofLocalFactors_zVec]
      by_cases h1 : e = wExt ∨ e = wBuf ⟨q₀, hb⟩
      · have h2 : e ≠ wPort ⟨q₀, hH⟩ := by
          rcases h1 with rfl | rfl <;> assumption
        simp [h1, h2]
      · simp only [h1, ↓reduceIte]; split_ifs <;> rfl
    have hsw : S.IsPauliSemiweb w := by
      rw [S.isPauliSemiweb_iff_conds]
      refine ⟨(S.condH_iff w).mpr fun ν w₁ w₂ hHg hne hpair ↦ ?_,
        (S.condAllOrNothing_iff w).mpr fun ν hsp ↦ ?_⟩
      · have hnotExt : ∀ e, S.adj ν e → e ≠ wExt := fun e hadj hEq ↦ by
          rw [hEq, hwExt_adj] at hadj; rw [hadj, S.isHGate_iff] at hHg; cases hHg
        have hm1 : S.adj ν w₁ := (S.mem_adjWires_iff ν _).mp (by rw [hpair]; simp)
        have hm2 : S.adj ν w₂ := (S.mem_adjWires_iff ν _).mp (by rw [hpair]; simp)
        have h1neE : w₁ ≠ wExt := hnotExt w₁ hm1
        have h2neE : w₂ ≠ wExt := hnotExt w₂ hm2
        rw [S.isHGate_iff] at hHg
        cases ν with
        | core _ | buf _ | leaf _ => nomatch hHg
        | edge _ =>
          have h1neB : w₁ ≠ wBuf ⟨q₀, hb⟩ := fun h ↦ by rw [h] at hm1; exact hm1
          have h2neB : w₂ ≠ wBuf ⟨q₀, hb⟩ := fun h ↦ by rw [h] at hm2; exact hm2
          have h1neP : w₁ ≠ wPort ⟨q₀, hH⟩ := fun h ↦ by rw [h] at hm1; exact hm1
          have h2neP : w₂ ≠ wPort ⟨q₀, hH⟩ := fun h ↦ by rw [h] at hm2; exact hm2
          rw [hx_eq, hx_eq, hz_eq, hz_eq]; simp [h1neE, h2neE, h1neB, h2neB, h1neP, h2neP]
        | port q' =>
          by_cases hqEq : q'.1 = q₀
          · have hqSub : q' = ⟨q₀, hH⟩ := Subtype.ext hqEq; subst hqSub
            have hPset : S.adjWires (nPort ⟨q₀, hH⟩) = {wPort ⟨q₀, hH⟩, wBuf ⟨q₀, hb⟩} :=
              skeletonDiagram_adjWires_port_buf adj ph Hbd αs c q₀ hH hb
            have hp : ({wPort ⟨q₀, hH⟩, wBuf ⟨q₀, hb⟩} : Finset S.Wire) = {w₁, w₂} :=
              hPset.symm.trans hpair
            have hw1 : w₁ = wPort ⟨q₀, hH⟩ ∨ w₁ = wBuf ⟨q₀, hb⟩ := by
              have h : w₁ ∈ ({w₁, w₂} : Finset S.Wire) := Finset.mem_insert_self _ _
              rw [← hp, Finset.mem_insert, Finset.mem_singleton] at h; exact h
            have hw2 : w₂ = wPort ⟨q₀, hH⟩ ∨ w₂ = wBuf ⟨q₀, hb⟩ := by
              have h : w₂ ∈ ({w₁, w₂} : Finset S.Wire) := by simp
              rw [← hp, Finset.mem_insert, Finset.mem_singleton] at h; exact h
            rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
            · exact (hne rfl).elim
            · rw [hx_eq, hx_eq, hz_eq, hz_eq]; simp [hne2.symm, hne3.symm]
            · rw [hx_eq, hx_eq, hz_eq, hz_eq]; simp [hne2.symm, hne3.symm]
            · exact (hne rfl).elim
          · have h1neB : w₁ ≠ wBuf ⟨q₀, hb⟩ := fun h ↦ by rw [h] at hm1; exact hqEq hm1.symm
            have h2neB : w₂ ≠ wBuf ⟨q₀, hb⟩ := fun h ↦ by rw [h] at hm2; exact hqEq hm2.symm
            have h1neP : w₁ ≠ wPort ⟨q₀, hH⟩ := fun h ↦ by
              rw [h] at hm1; exact hqEq (congrArg Subtype.val hm1).symm
            have h2neP : w₂ ≠ wPort ⟨q₀, hH⟩ := fun h ↦ by
              rw [h] at hm2; exact hqEq (congrArg Subtype.val hm2).symm
            rw [hx_eq, hx_eq, hz_eq, hz_eq]; simp [h1neE, h2neE, h1neB, h2neB, h1neP, h2neP]
      · by_cases hν : ν = nBuf ⟨q₀, hb⟩
        · subst hν; right; intro e he
          rw [hBufSet, Finset.mem_insert, Finset.mem_singleton] at he
          rw [S.hasOppSupport_Z (hS_spZ _ hsp), hasXSupport_iff_ne_zero, hx_eq]
          simp [he]
        · left; intro e he
          rw [S.hasOppSupport_Z (hS_spZ _ hsp), hasXSupport_iff_ne_zero, not_not, hx_eq]
          have hnot : ¬ (e = wExt ∨ e = wBuf ⟨q₀, hb⟩) := by
            rintro (rfl | rfl)
            · exact hν ((hwExt_adj ν).mp ((S.mem_adjWires_iff ν _).mp he))
            · have hadj := (S.mem_adjWires_iff ν _).mp he
              cases ν with
              | buf qb' => exact hν (congrArg nBuf hadj.symm)
              | core _ | edge _ | leaf _ => exact hadj
              | port _ => have h := (S.isSpider_iff _).mp hsp; rcases h with h | h <;> nomatch h
          simp [hnot]
    refine ⟨hsw, fun ν hsp ↦ ?_⟩
    have hpar_cond : ¬ IsOddHalfPiMultiple (S.phase ν) ∨ ∀ e ∈ S.adjWires ν, w.xVec e = 0 := by
      by_cases hν : ν = nBuf ⟨q₀, hb⟩
      · subst hν; left
        exact fun h ↦ not_isPiMultiple_and_isOddHalfPiMultiple 0 ⟨isPiMultiple_zero, h⟩
      · right; intro e he; rw [hx_eq]
        have hnot : ¬ (e = wExt ∨ e = wBuf ⟨q₀, hb⟩) := by
          rintro (rfl | rfl)
          · exact hν ((hwExt_adj ν).mp ((S.mem_adjWires_iff ν _).mp he))
          · have hadj := (S.mem_adjWires_iff ν _).mp he
            cases ν with
            | buf qb' => exact hν (congrArg nBuf hadj.symm)
            | core _ | edge _ | leaf _ => exact hadj
            | port _ => have h := (S.isSpider_iff _).mp hsp; rcases h with h | h <;> nomatch h
        simp [hnot]
    rw [hpar_sum w hsw ν hsp hpar_cond]
    rw [Finset.sum_congr rfl fun e _ ↦ hz_eq e, Finset.sum_ite_eq']
    have hmem_iff : wPort ⟨q₀, hH⟩ ∈ S.adjWires ν ↔ ν = nCore q₀ := by
      rw [S.mem_adjWires_iff]
      cases ν with
      | core q' => exact ⟨fun h ↦ congrArg nCore h.symm, fun h ↦ (SkelNode.core.inj h).symm⟩
      | edge _ | buf _ | leaf _ => exact ⟨False.elim, fun h ↦ by cases h⟩
      | port _ => have h := (S.isSpider_iff _).mp hsp; rcases h with h | h <;> nomatch h
    simp [hmem_iff]
  -- Helper: phase-gadget flow web `bLeaf r hH`
  let bLeaf (r : Fin k) (hH : Hbd (portK n m k r) = true) : PauliOp S.Wire :=
    let rf : {r' : Fin k // (!Hbd (portK n m k r')) = false} := ⟨r, by simp [hH]⟩
    PauliOp.ofLocalFactors 0 fun e ↦
      if e = wLeaf rf then (1, 0)
      else if e = wPort ⟨portK n m k r, hH⟩ then (0, 1)
      else (0, 0)
  have hbLeaf_spec : ∀ (r : Fin k) (hH : Hbd (portK n m k r) = true),
      S.IsPauliSemiweb (bLeaf r hH) ∧ S.noInputSupport (bLeaf r hH) ∧
      (∀ ν, S.IsSpider ν →
        S.parityBit ν (bLeaf r hH) = if ν = nCore (portK n m k r) then 1 else 0) := by
    intro r hH
    let rf : {r' : Fin k // (!Hbd (portK n m k r')) = false} := ⟨r, by simp [hH]⟩
    let w := bLeaf r hH
    have hneLP : wLeaf rf ≠ wPort ⟨portK n m k r, hH⟩ := fun h ↦ by cases h
    have hx_eq : ∀ e : S.Wire, w.xVec e = if e = wLeaf rf then 1 else 0 := fun e ↦ by
      dsimp only [w, bLeaf]; rw [ofLocalFactors_xVec]; split_ifs <;> rfl
    have hz_eq : ∀ e : S.Wire, w.zVec e = if e = wPort ⟨portK n m k r, hH⟩ then 1 else 0 := by
      intro e; dsimp only [w, bLeaf]; rw [ofLocalFactors_zVec]
      split_ifs with h1 h2 h3
      · exact (hneLP (h1.symm.trans h2)).elim
      · rfl
      · rfl
      · rfl
    have hsw : S.IsPauliSemiweb w := by
      rw [S.isPauliSemiweb_iff_conds]
      refine ⟨(S.condH_iff w).mpr fun ν w₁ w₂ hHg hne hpair ↦ ?_,
        (S.condAllOrNothing_iff w).mpr fun ν hsp ↦ ?_⟩
      · have hm1 : S.adj ν w₁ := (S.mem_adjWires_iff ν _).mp (by rw [hpair]; simp)
        have hm2 : S.adj ν w₂ := (S.mem_adjWires_iff ν _).mp (by rw [hpair]; simp)
        rw [S.isHGate_iff] at hHg
        cases ν with
        | core _ | buf _ | leaf _ => nomatch hHg
        | edge _ =>
          have h1L : w₁ ≠ wLeaf rf := fun h ↦ by rw [h] at hm1; exact hm1
          have h2L : w₂ ≠ wLeaf rf := fun h ↦ by rw [h] at hm2; exact hm2
          have h1P : w₁ ≠ wPort ⟨portK n m k r, hH⟩ := fun h ↦ by rw [h] at hm1; exact hm1
          have h2P : w₂ ≠ wPort ⟨portK n m k r, hH⟩ := fun h ↦ by rw [h] at hm2; exact hm2
          rw [hx_eq, hx_eq, hz_eq, hz_eq]; simp [h1L, h2L, h1P, h2P]
        | port q' =>
          by_cases hqEq : q'.1 = portK n m k r
          · have hqSub : q' = ⟨portK n m k r, hH⟩ := Subtype.ext hqEq; subst hqSub
            have hPset : S.adjWires (nPort ⟨portK n m k r, hH⟩) =
                {wPort ⟨portK n m k r, hH⟩, wLeaf rf} :=
              skeletonDiagram_adjWires_port_leaf adj ph Hbd αs c r hH
            have hp : ({wPort ⟨portK n m k r, hH⟩, wLeaf rf} : Finset S.Wire) = {w₁, w₂} :=
              hPset.symm.trans hpair
            have hw1 : w₁ = wPort ⟨portK n m k r, hH⟩ ∨ w₁ = wLeaf rf := by
              have h : w₁ ∈ ({w₁, w₂} : Finset S.Wire) := Finset.mem_insert_self _ _
              rw [← hp, Finset.mem_insert, Finset.mem_singleton] at h; exact h
            have hw2 : w₂ = wPort ⟨portK n m k r, hH⟩ ∨ w₂ = wLeaf rf := by
              have h : w₂ ∈ ({w₁, w₂} : Finset S.Wire) := by simp
              rw [← hp, Finset.mem_insert, Finset.mem_singleton] at h; exact h
            rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
            · exact (hne rfl).elim
            · rw [hx_eq, hx_eq, hz_eq, hz_eq]; simp [hneLP.symm]
            · rw [hx_eq, hx_eq, hz_eq, hz_eq]; simp [hneLP.symm]
            · exact (hne rfl).elim
          · have h1L : w₁ ≠ wLeaf rf := fun h ↦ by rw [h] at hm1; exact hqEq hm1.symm
            have h2L : w₂ ≠ wLeaf rf := fun h ↦ by rw [h] at hm2; exact hqEq hm2.symm
            have h1P : w₁ ≠ wPort ⟨portK n m k r, hH⟩ := fun h ↦ by
              rw [h] at hm1; exact hqEq (congrArg Subtype.val hm1).symm
            have h2P : w₂ ≠ wPort ⟨portK n m k r, hH⟩ := fun h ↦ by
              rw [h] at hm2; exact hqEq (congrArg Subtype.val hm2).symm
            rw [hx_eq, hx_eq, hz_eq, hz_eq]; simp [h1L, h2L, h1P, h2P]
      · by_cases hν : ν = nLeaf rf
        · subst hν; right; intro e he
          have hadj := (S.mem_adjWires_iff _ _).mp he
          have heEq : e = wLeaf rf := by
            cases e with
            | leaf rf' => exact congrArg wLeaf hadj
            | extIn _ | extOut _ | edge _ _ | port _ | buf _ => exact hadj.elim
          rw [S.hasOppSupport_Z (hS_spZ _ hsp), hasXSupport_iff_ne_zero, hx_eq, heEq]; simp
        · left; intro e he
          rw [S.hasOppSupport_Z (hS_spZ _ hsp), hasXSupport_iff_ne_zero, not_not, hx_eq]
          have hne : e ≠ wLeaf rf := by
            rintro rfl
            have hadj := (S.mem_adjWires_iff _ _).mp he
            cases ν with
            | core q' =>
              change q' = portK n m k r ∧ Hbd q' = false at hadj
              rw [hadj.1, hH] at hadj; cases hadj.2
            | leaf rf' => exact hν (congrArg nLeaf hadj.symm)
            | edge _ | buf _ => exact hadj
            | port _ => have h := (S.isSpider_iff _).mp hsp; rcases h with h | h <;> nomatch h
          simp [hne]
    refine ⟨hsw, (S.noInputSupport_iff w).mpr fun i ↦ ?_, fun ν hsp ↦ ?_⟩
    · rw [PauliOp.symplecticVec_apply, hx_eq, hz_eq]
      have h1 : S.inputs i ≠ wLeaf rf := fun h ↦ by cases h
      have h2 : S.inputs i ≠ wPort ⟨portK n m k r, hH⟩ := fun h ↦ by cases h
      simp [h1, h2]
    · have hpar_cond : ¬ IsOddHalfPiMultiple (S.phase ν) ∨ ∀ e ∈ S.adjWires ν, w.xVec e = 0 := by
        by_cases hν : ν = nLeaf rf
        · subst hν; left; exact fun h ↦ hα_nc r ((isCliffordPhase_iff _).mpr (.inr h))
        · right; intro e he; rw [hx_eq]
          have hne : e ≠ wLeaf rf := by
            rintro rfl
            have hadj := (S.mem_adjWires_iff _ _).mp he
            cases ν with
            | core q' =>
              change q' = portK n m k r ∧ Hbd q' = false at hadj
              rw [hadj.1, hH] at hadj; cases hadj.2
            | leaf rf' => exact hν (congrArg nLeaf hadj.symm)
            | edge _ | buf _ => exact hadj
            | port _ => have h := (S.isSpider_iff _).mp hsp; rcases h with h | h <;> nomatch h
          simp [hne]
      rw [hpar_sum w hsw ν hsp hpar_cond]
      rw [Finset.sum_congr rfl fun e _ ↦ hz_eq e, Finset.sum_ite_eq']
      have hmem_iff : wPort ⟨portK n m k r, hH⟩ ∈ S.adjWires ν ↔ ν = nCore (portK n m k r) := by
        rw [S.mem_adjWires_iff]
        cases ν with
        | core _ => exact ⟨fun h ↦ congrArg nCore h.symm, fun h ↦ (SkelNode.core.inj h).symm⟩
        | edge _ | buf _ | leaf _ => exact ⟨False.elim, fun h ↦ by cases h⟩
        | port _ => have h := (S.isSpider_iff _).mp hsp; rcases h with h | h <;> nomatch h
      simp [hmem_iff]
  -- Now construct the flow semiweb for EVERY spider ν of S
  have hflow_all : ∀ ν : S.Node, S.IsSpider ν →
      ∃ w : PauliOp S.Wire,
        S.IsPauliSemiweb w ∧ S.noInputSupport w ∧ S.HasPiDefect w ν ∧
        ∀ ν', S.HasDefect w ν' →
          S.IsSpider ν' ∧ (ν' = ν ∨ (¬ S.IsNonCliffordSpider ν ∧ S.IsNonCliffordSpider ν') ∨
            (S.IsNonCliffordSpider ν ∧ S.IsNonCliffordSpider ν' ∧ F.le ν ν')) := by
    intro ν hsp
    by_cases hnc : S.IsNonCliffordSpider ν
    · refine ⟨F.flow ν, F.flow_semiweb ν hnc, F.flow_noInput ν hnc, F.flow_piDefect ν hnc,
        fun ν' hd ↦ ?_⟩
      obtain ⟨hnc', hle⟩ := F.flow_defects ν hnc ν' hd
      exact ⟨((S.isNonCliffordSpider_iff ν').mp hnc').1, .inr (.inr ⟨hnc, hnc', hle⟩)⟩
    · have hcl : IsCliffordPhase (S.phase ν) := by
        by_contra hnotCl; exact hnc ((S.isNonCliffordSpider_iff ν).mpr ⟨hsp, hnotCl⟩)
      have hfinish : ∀ (w : PauliOp S.Wire), S.IsPauliSemiweb w → S.noInputSupport w →
          (S.adjWires ν).Nonempty → S.parityBit ν w = 1 →
          (∀ ν', S.IsSpider ν' → ν' ≠ ν → ¬ S.IsNonCliffordSpider ν' → S.parityBit ν' w = 0) →
          ∃ w' : PauliOp S.Wire, S.IsPauliSemiweb w' ∧ S.noInputSupport w' ∧ S.HasPiDefect w' ν ∧
            ∀ ν', S.HasDefect w' ν' →
              S.IsSpider ν' ∧ (ν' = ν ∨ (¬ S.IsNonCliffordSpider ν ∧ S.IsNonCliffordSpider ν') ∨
                (S.IsNonCliffordSpider ν ∧ S.IsNonCliffordSpider ν' ∧ F.le ν ν')) := by
        intro w hsw hnoI hne hpb hpbO
        obtain ⟨hpi, hdef⟩ := mkCliffordFlow ν hsp hcl hne w hsw hnoI hpb hpbO
        refine ⟨w, hsw, hnoI, hpi, fun ν' hd ↦ ?_⟩
        have hsp' : S.IsSpider ν' := by
          rcases S.isSpider_or_isHGate ν' with hs | hh
          · exact hs
          · exact (S.not_hasDefect_H_of_semiweb hsw hh hd).elim
        refine ⟨hsp', ?_⟩
        rcases hdef ν' hd with rfl | hnc'
        · exact .inl rfl
        · exact .inr (.inl ⟨hnc, hnc'⟩)
      -- Focus parity bit 0 for F.lZ and F.lX
      obtain ⟨hFocZ, hFocX, _⟩ := (F.isFocused_iff).mp hFoc
      have hlZ_par : ∀ i ν', S.IsSpider ν' → S.parityBit ν' (F.lZ i) = 0 := fun i ν' hsp' ↦
        (S.condParityAt_iff_parityBit_eq_zero (F.lZ_semiweb i) hsp').mp (hFocZ i ν' hsp')
      have hlX_par : ∀ i ν', S.IsSpider ν' → S.parityBit ν' (F.lX i) = 0 := fun i ν' hsp' ↦
        (S.condParityAt_iff_parityBit_eq_zero (F.lX_semiweb i) hsp').mp (hFocX i ν' hsp')
      cases ν with
      | edge _ | port _ => have h := (S.isSpider_iff _).mp hsp; rcases h with h | h <;> nomatch h
      | leaf rf =>
        exact (hnc ((S.isNonCliffordSpider_iff (nLeaf rf)).mpr ⟨hsp, hα_nc rf.1⟩)).elim
      | core q =>
        rcases fin_port_cases n m k q with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
        · cases hH : Hbd (portIn n m k i) with
          | false =>
            -- Case 1: direct input core spider
            refine hfinish (F.lZ i * eIn i) ((F.lZ_semiweb i).mul (heIn_sw i))
              ((S.noInputSupport_iff _).mpr fun i' ↦ ?_)
              ⟨wIn i, (S.mem_adjWires_iff _ _).mpr ⟨rfl, hH⟩⟩ ?_ fun ν' hsp' hne _ ↦ ?_
            · rw [PauliOp.symplecticVec_mul, Pi.add_apply,
                (S.isInputZ_iff i _).mp (F.lZ_input i) i', PauliOp.symplecticVec_apply]
              dsimp only [eIn]; rw [ofLocalFactors_xVec, ofLocalFactors_zVec]
              by_cases hi : i' = i
              · subst hi
                have hwEq : S.inputs i' = wIn i' := rfl
                rw [hwEq]; simp only [↓reduceIte]
                exact Prod.ext rfl (zmod2_add_self 1)
              · have hneW : S.inputs i' ≠ wIn i := fun h ↦ hi (SkelWire.extIn.inj h)
                simp [hi, hneW]
            · rw [S.parityBit_mul_of_semiweb (F.lZ_semiweb i) (heIn_sw i) hsp,
                hlZ_par i _ hsp, zero_add, heIn_par i _ hsp]
              have hadj : S.adj (SkelNode.core (portIn n m k i)) (wIn i) := ⟨rfl, hH⟩
              simp [hadj]
            · rw [S.parityBit_mul_of_semiweb (F.lZ_semiweb i) (heIn_sw i) hsp',
                hlZ_par i _ hsp', zero_add, heIn_par i _ hsp']
              have hnotAdj : ¬ S.adj ν' (wIn i) := by
                intro hadj
                cases ν' with
                | core q' => exact hne (congrArg nCore hadj.1)
                | buf qb => have := qb.2; rw [← hadj, hasBufPort_portIn, hH] at this; cases this
                | edge _ | port _ | leaf _ => exact hadj
              simp [hnotAdj]
          | true =>
            -- Case 3: input core spider behind boundary H-gate
            have hb : hasBufPort n m k Hbd (portIn n m k i) = true := by rw [hasBufPort_portIn, hH]
            have hBufSet : S.adjWires (nBuf ⟨portIn n m k i, hb⟩) =
                {wIn i, wBuf ⟨portIn n m k i, hb⟩} :=
              skeletonDiagram_adjWires_buf_in adj ph Hbd αs c i hb
            have hwAdj : ∀ ν', S.adj ν' (wIn i) ↔ ν' = nBuf ⟨portIn n m k i, hb⟩ :=
              skeletonDiagram_adj_extIn_of_Hbd adj ph Hbd αs c i hH hb
            obtain ⟨hb_sw, hb_par⟩ := hbBuf_spec (wIn i) (portIn n m k i) hH hb hBufSet hwAdj
              (fun h ↦ by cases h) (fun h ↦ by cases h)
            refine hfinish (F.lX i * bBuf (wIn i) (portIn n m k i) hH hb)
              ((F.lX_semiweb i).mul hb_sw) ((S.noInputSupport_iff _).mpr fun i' ↦ ?_)
              ⟨wPort ⟨portIn n m k i, hH⟩, (S.mem_adjWires_iff _ _).mpr rfl⟩ ?_
              fun ν' hsp' hne _ ↦ ?_
            · rw [PauliOp.symplecticVec_mul, Pi.add_apply,
                (S.isInputX_iff i _).mp (F.lX_input i) i', PauliOp.symplecticVec_apply]
              dsimp only [bBuf]; rw [ofLocalFactors_xVec, ofLocalFactors_zVec]
              have hneB : S.inputs i' ≠ wBuf ⟨portIn n m k i, hb⟩ := fun h ↦ by cases h
              have hneP : S.inputs i' ≠ wPort ⟨portIn n m k i, hH⟩ := fun h ↦ by cases h
              by_cases hi : i' = i
              · subst hi
                have hwEq : S.inputs i' = wIn i' := rfl
                rw [hwEq]; simp only [true_or, ↓reduceIte]
                exact Prod.ext (zmod2_add_self 1) rfl
              · have hneI : S.inputs i' ≠ wIn i := fun h ↦ hi (SkelWire.extIn.inj h)
                simp [hi, hneI, hneB, hneP]
            · rw [S.parityBit_mul_of_semiweb (F.lX_semiweb i) hb_sw hsp,
                hlX_par i _ hsp, zero_add, hb_par _ hsp]
              exact ite_eq_left rfl
            · rw [S.parityBit_mul_of_semiweb (F.lX_semiweb i) hb_sw hsp',
                hlX_par i _ hsp', zero_add, hb_par _ hsp']
              exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
        · cases hH : Hbd (portOut n m k j) with
          | false =>
            -- Case 6a: direct output core spider
            refine hfinish (eOut j) (heOut_sw j) (heOut_noI j)
              ⟨wOut j, (S.mem_adjWires_iff _ _).mpr ⟨rfl, hH⟩⟩ ?_ fun ν' hsp' hne _ ↦ ?_
            · rw [heOut_par j _ hsp]
              have hadj : S.adj (SkelNode.core (portOut n m k j)) (wOut j) := ⟨rfl, hH⟩
              simp [hadj]
            · rw [heOut_par j _ hsp']
              have hnotAdj : ¬ S.adj ν' (wOut j) := by
                intro hadj
                cases ν' with
                | core q' => exact hne (congrArg nCore hadj.1)
                | buf qb => have := qb.2; rw [← hadj, hasBufPort_portOut, hH] at this; cases this
                | edge _ | port _ | leaf _ => exact hadj
              simp [hnotAdj]
          | true =>
            -- Case 5: output core spider behind boundary H-gate
            have hb : hasBufPort n m k Hbd (portOut n m k j) = true := by
              rw [hasBufPort_portOut, hH]
            have hBufSet : S.adjWires (nBuf ⟨portOut n m k j, hb⟩) =
                {wOut j, wBuf ⟨portOut n m k j, hb⟩} :=
              skeletonDiagram_adjWires_buf_out adj ph Hbd αs c j hb
            have hwAdj : ∀ ν', S.adj ν' (wOut j) ↔ ν' = nBuf ⟨portOut n m k j, hb⟩ :=
              skeletonDiagram_adj_extOut_of_Hbd adj ph Hbd αs c j hH hb
            obtain ⟨hb_sw, hb_par⟩ := hbBuf_spec (wOut j) (portOut n m k j) hH hb hBufSet hwAdj
              (fun h ↦ by cases h) (fun h ↦ by cases h)
            refine hfinish (bBuf (wOut j) (portOut n m k j) hH hb) hb_sw
              ((S.noInputSupport_iff _).mpr fun i' ↦ ?_)
              ⟨wPort ⟨portOut n m k j, hH⟩, (S.mem_adjWires_iff _ _).mpr rfl⟩ ?_
              fun ν' hsp' hne _ ↦ ?_
            · rw [PauliOp.symplecticVec_apply]
              dsimp only [bBuf]; rw [ofLocalFactors_xVec, ofLocalFactors_zVec]
              have h1 : S.inputs i' ≠ wOut j := fun h ↦ by cases h
              have h2 : S.inputs i' ≠ wBuf ⟨portOut n m k j, hb⟩ := fun h ↦ by cases h
              have h3 : S.inputs i' ≠ wPort ⟨portOut n m k j, hH⟩ := fun h ↦ by cases h
              simp [h1, h2, h3]
            · rw [hb_par _ hsp]; exact ite_eq_left rfl
            · rw [hb_par _ hsp']; exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
        · cases hH : Hbd (portK n m k r) with
          | false =>
            -- Core of fused non-Clifford spider: contradiction with `¬ IsNonCliffordSpider`
            exfalso; apply hnc
            refine (S.isNonCliffordSpider_iff (nCore (portK n m k r))).mpr ⟨hsp, ?_⟩
            have hph : S.phase (nCore (portK n m k r)) = ph (portK n m k r) + αs r := by
              change (match portKIdx n m k (portK n m k r) with
                | some r' => if !Hbd (portK n m k r') then ph (portK n m k r) + αs r' else ph _
                | none => ph _) = _
              simp [hH]
            rw [hph]; exact not_isCliffordPhase_add_of_left (hph_cl _) (hα_nc r)
          | true =>
            -- Case 4: phase-gadget core spider
            obtain ⟨hl_sw, hl_noI, hl_par⟩ := hbLeaf_spec r hH
            refine hfinish (bLeaf r hH) hl_sw hl_noI
              ⟨wPort ⟨portK n m k r, hH⟩, (S.mem_adjWires_iff _ _).mpr rfl⟩
              (by rw [hl_par _ hsp]; exact ite_eq_left rfl)
              fun ν' hsp' hne _ ↦ by
                rw [hl_par _ hsp']; exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
      | buf qb =>
        obtain ⟨hH, ⟨i, hqi⟩ | ⟨j, hqj⟩⟩ := (hasBufPort_eq_true_iff n m k Hbd qb.1).mp qb.2
        · -- Case 2: buffered input spider
          have hqbEq : qb = ⟨portIn n m k i, by rw [← hqi]; exact qb.2⟩ := Subtype.ext hqi
          refine hfinish (F.lZ i * eIn i) ((F.lZ_semiweb i).mul (heIn_sw i))
            ((S.noInputSupport_iff _).mpr fun i' ↦ ?_)
            ⟨wIn i, (S.mem_adjWires_iff _ _).mpr hqi.symm⟩ ?_ fun ν' hsp' hne _ ↦ ?_
          · rw [PauliOp.symplecticVec_mul, Pi.add_apply,
              (S.isInputZ_iff i _).mp (F.lZ_input i) i', PauliOp.symplecticVec_apply]
            dsimp only [eIn]; rw [ofLocalFactors_xVec, ofLocalFactors_zVec]
            by_cases hi : i' = i
            · subst hi
              have hwEq : S.inputs i' = wIn i' := rfl
              rw [hwEq]; simp only [↓reduceIte]
              exact Prod.ext rfl (zmod2_add_self 1)
            · have hneW : S.inputs i' ≠ wIn i := fun h ↦ hi (SkelWire.extIn.inj h)
              simp [hi, hneW]
          · rw [S.parityBit_mul_of_semiweb (F.lZ_semiweb i) (heIn_sw i) hsp,
              hlZ_par i _ hsp, zero_add, heIn_par i _ hsp]
            have hadj : S.adj (SkelNode.buf qb) (wIn i) := hqi.symm; simp [hadj]
          · rw [S.parityBit_mul_of_semiweb (F.lZ_semiweb i) (heIn_sw i) hsp',
              hlZ_par i _ hsp', zero_add, heIn_par i _ hsp']
            have hnotAdj : ¬ S.adj ν' (wIn i) := by
              intro hadj
              cases ν' with
              | core _ =>
                have hHi : Hbd (portIn n m k i) = true := hqi ▸ hH
                rcases hadj with ⟨hq', hf'⟩; rw [hq', hHi] at hf'; cases hf'
              | buf qb' => exact hne (congrArg nBuf (Subtype.ext (hadj.symm.trans hqi.symm)))
              | edge _ | port _ | leaf _ => exact hadj
            simp [hnotAdj]
        · -- Case 6b: buffered output spider
          refine hfinish (eOut j) (heOut_sw j) (heOut_noI j)
            ⟨wOut j, (S.mem_adjWires_iff _ _).mpr hqj.symm⟩ ?_ fun ν' hsp' hne _ ↦ ?_
          · rw [heOut_par j _ hsp]
            have hadj : S.adj (SkelNode.buf qb) (wOut j) := hqj.symm; simp [hadj]
          · rw [heOut_par j _ hsp']
            have hnotAdj : ¬ S.adj ν' (wOut j) := by
              intro hadj
              cases ν' with
              | core _ =>
                have hHj : Hbd (portOut n m k j) = true := hqj ▸ hH
                rcases hadj with ⟨hq', hf'⟩; rw [hq', hHj] at hf'; cases hf'
              | buf qb' => exact hne (congrArg nBuf (Subtype.ext (hadj.symm.trans hqj.symm)))
              | edge _ | port _ | leaf _ => exact hadj
            simp [hnotAdj]
  have hflow_ex : ∀ ν : S.Node, ∃ w : PauliOp S.Wire, S.IsSpider ν →
      S.IsPauliSemiweb w ∧ S.noInputSupport w ∧ S.HasPiDefect w ν ∧
      ∀ ν', S.HasDefect w ν' →
        S.IsSpider ν' ∧ (ν' = ν ∨ (¬ S.IsNonCliffordSpider ν ∧ S.IsNonCliffordSpider ν') ∨
          (S.IsNonCliffordSpider ν ∧ S.IsNonCliffordSpider ν' ∧ F.le ν ν')) := fun ν ↦
    if hsp : S.IsSpider ν then
      let ⟨w, hw⟩ := hflow_all ν hsp
      ⟨w, fun _ ↦ hw⟩
    else ⟨1, fun h ↦ (hsp h).elim⟩
  choose fl hfl_spec using hflow_ex
  let le' (a b : S.Node) : Prop :=
    a = b ∨
    (¬ S.IsNonCliffordSpider a ∧ S.IsNonCliffordSpider b) ∨
    (S.IsNonCliffordSpider a ∧ S.IsNonCliffordSpider b ∧ F.le a b)
  refine (S.hasStrongZXFlow_iff).mpr ⟨{
    le := le'
    le_refl := fun _ _ ↦ .inl rfl
    le_trans := fun a b c _ _ _ hab hbc ↦ by
      rcases hab with rfl | ⟨hna, hnb⟩ | ⟨ha, hb, hab⟩
      · exact hbc
      · rcases hbc with rfl | ⟨hnb', _⟩ | ⟨_, hc, _⟩
        · exact .inr (.inl ⟨hna, hnb⟩)
        · exact (hnb' hnb).elim
        · exact .inr (.inl ⟨hna, hc⟩)
      · rcases hbc with rfl | ⟨hnb', _⟩ | ⟨_, hc, hbc⟩
        · exact .inr (.inr ⟨ha, hb, hab⟩)
        · exact (hnb' hb).elim
        · exact .inr (.inr ⟨ha, hc, F.le_trans a b c ha hb hc hab hbc⟩)
    le_antisymm := fun a b _ _ hab hba ↦ by
      rcases hab with rfl | ⟨hna, hnb⟩ | ⟨ha, hb, hab⟩
      · rfl
      · rcases hba with rfl | ⟨hnb', _⟩ | ⟨_, ha, _⟩
        · rfl
        · exact (hnb' hnb).elim
        · exact (hna ha).elim
      · rcases hba with rfl | ⟨hnb', _⟩ | ⟨_, _, hba⟩
        · rfl
        · exact (hnb' hb).elim
        · exact F.le_antisymm a b ha hb hab hba
    lZ := F.lZ
    lX := F.lX
    flow := fl
    lZ_semiweb := F.lZ_semiweb
    lZ_input := F.lZ_input
    lX_semiweb := F.lX_semiweb
    lX_input := F.lX_input
    flow_semiweb := fun ν hsp ↦ (hfl_spec ν hsp).1
    flow_noInput := fun ν hsp ↦ (hfl_spec ν hsp).2.1
    flow_piDefect := fun ν hsp ↦ (hfl_spec ν hsp).2.2.1
    flow_defects := fun ν hsp ν' hd ↦ by
      obtain ⟨hsp', hord⟩ := (hfl_spec ν hsp).2.2.2 ν' hd
      exact ⟨hsp', hord.imp Eq.symm id⟩ }⟩

/-! ### 3. Universe lifting of `IsGraphLike` and `HasPauliFlowFor` -/

/-- `IsGraphLike` lifts along `ZXDiagram.ulift`. -/
theorem IsGraphLike.ulift {D : ZXDiagram.{0} n m} (hgl : D.IsGraphLike) :
    (D.ulift.{0, u}).IsGraphLike := by
  let Du := D.ulift.{0, u}
  let uN (ν : D.Node) : Du.Node := ⟨ν⟩
  let uW (w : D.Wire) : Du.Wire := ⟨w⟩
  have huN_inj : Function.Injective uN := fun _ _ h ↦ congrArg ULift.down h
  have huW_inj : Function.Injective uW := fun _ _ h ↦ congrArg ULift.down h
  have hAdjN : ∀ w : D.Wire, Du.adjNodes (uW w) = (D.adjNodes w).map ⟨uN, huN_inj⟩ := by
    intro w; ext ν; rcases ν with ⟨ν⟩
    change uN ν ∈ Du.adjNodes (uW w) ↔ uN ν ∈ (D.adjNodes w).map ⟨uN, huN_inj⟩
    rw [Du.mem_adjNodes_iff, Finset.mem_map]
    exact ⟨fun h ↦ ⟨ν, (D.mem_adjNodes_iff _ _).mpr h, rfl⟩,
      fun ⟨a, ha, hEq⟩ ↦ huN_inj hEq ▸ (D.mem_adjNodes_iff _ _).mp ha⟩
  have hIn : ∀ w : D.Wire, uW w ∈ Du.inputSet ↔ w ∈ D.inputSet := fun w ↦ by
    rw [Du.mem_inputSet_iff, D.mem_inputSet_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, huW_inj hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, congrArg uW hi⟩⟩
  have hOut : ∀ w : D.Wire, uW w ∈ Du.outputSet ↔ w ∈ D.outputSet := fun w ↦ by
    rw [Du.mem_outputSet_iff, D.mem_outputSet_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, huW_inj hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, congrArg uW hj⟩⟩
  have hpair_down : ∀ (h : D.Node) (w₁ w₂ : D.Wire),
      Du.adjWires (uN h) = {uW w₁, uW w₂} → D.adjWires h = {w₁, w₂} := fun h w₁ w₂ hpair ↦ by
    ext w; rw [D.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
    have hm : uW w ∈ Du.adjWires (uN h) ↔ uW w ∈ ({uW w₁, uW w₂} : Finset Du.Wire) := by
      rw [hpair]
    rw [Du.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.trans ⟨fun o ↦ o.imp (fun h ↦ huW_inj h) (fun h ↦ huW_inj h),
      fun o ↦ o.imp (congrArg uW) (congrArg uW)⟩
  refine {
    spiders_Z := fun ⟨ν⟩ hsp ↦
      hgl.spiders_Z ν ((D.isSpider_iff ν).mpr ((Du.isSpider_iff (uN ν)).mp hsp))
    internal_Z_H := fun ⟨w⟩ hnotI hnotO ↦ by
      obtain ⟨ν, h, hνZ, hhH, hnodes⟩ :=
        hgl.internal_Z_H w (fun hi ↦ hnotI ((hIn w).mpr hi)) (fun ho ↦ hnotO ((hOut w).mpr ho))
      refine ⟨uN ν, uN h, hνZ, hhH, ?_⟩
      change Du.adjNodes (uW w) = {uN ν, uN h}
      rw [hAdjN w, hnodes]; simp
    no_self_loop := fun ⟨h⟩ ⟨w₁⟩ ⟨w₂⟩ ⟨ν⟩ hH hsp hne hpair ha₁ ha₂ ↦
      hgl.no_self_loop h w₁ w₂ ν
        ((D.isHGate_iff h).mpr ((Du.isHGate_iff (uN h)).mp hH))
        ((D.isSpider_iff ν).mpr ((Du.isSpider_iff (uN ν)).mp hsp))
        (fun hEq ↦ hne (congrArg uW hEq)) (hpair_down h w₁ w₂ hpair) ha₁ ha₂
    no_parallel_H := fun ⟨h₁⟩ ⟨h₂⟩ ⟨w₁⟩ ⟨w₂⟩ ⟨w₁'⟩ ⟨w₂'⟩ ⟨ν₁⟩ ⟨ν₂⟩ hH₁ hH₂ hne₁ hp₁ hne₂ hp₂
        ha₁ ha₂ ha₁' ha₂' hsp₁ hsp₂ ↦
      congrArg uN (hgl.no_parallel_H h₁ h₂ w₁ w₂ w₁' w₂' ν₁ ν₂
        ((D.isHGate_iff _).mpr ((Du.isHGate_iff (uN h₁)).mp hH₁))
        ((D.isHGate_iff _).mpr ((Du.isHGate_iff (uN h₂)).mp hH₂))
        (fun h ↦ hne₁ (congrArg uW h)) (hpair_down h₁ w₁ w₂ hp₁)
        (fun h ↦ hne₂ (congrArg uW h)) (hpair_down h₂ w₁' w₂' hp₂)
        ha₁ ha₂ ha₁' ha₂'
        ((D.isSpider_iff _).mpr ((Du.isSpider_iff (uN ν₁)).mp hsp₁))
        ((D.isSpider_iff _).mpr ((Du.isSpider_iff (uN ν₂)).mp hsp₂)))
    input_plain_spider := fun i ↦ by
      obtain ⟨hno, ν, hsp, hnodes⟩ := hgl.input_plain_spider i
      refine ⟨fun ho ↦ hno ((hOut (D.inputs i)).mp ho), uN ν,
        (Du.isSpider_iff (uN ν)).mpr ((D.isSpider_iff ν).mp hsp), ?_⟩
      change Du.adjNodes (uW (D.inputs i)) = {uN ν}; rw [hAdjN, hnodes]; simp
    output_plain_spider := fun j ↦ by
      obtain ⟨hni, ν, hsp, hnodes⟩ := hgl.output_plain_spider j
      refine ⟨fun hi ↦ hni ((hIn (D.outputs j)).mp hi), uN ν,
        (Du.isSpider_iff (uN ν)).mpr ((D.isSpider_iff ν).mp hsp), ?_⟩
      change Du.adjNodes (uW (D.outputs j)) = {uN ν}; rw [hAdjN, hnodes]; simp
    spider_at_most_one_input := fun ⟨ν⟩ i₁ i₂ hsp ha₁ ha₂ ↦
      hgl.spider_at_most_one_input ν i₁ i₂
        ((D.isSpider_iff _).mpr ((Du.isSpider_iff (uN ν)).mp hsp)) ha₁ ha₂
    spider_at_most_one_output := fun ⟨ν⟩ j₁ j₂ hsp ha₁ ha₂ ↦
      hgl.spider_at_most_one_output ν j₁ j₂
        ((D.isSpider_iff _).mpr ((Du.isSpider_iff (uN ν)).mp hsp)) ha₁ ha₂ }

private theorem inducedMeasLabel_eq_of_phase_eq {D₁ : ZXDiagram.{u} n m}
    {D₂ : ZXDiagram.{v} n m} {a : D₁.SpiderNode} {b : D₂.SpiderNode}
    (hph : D₁.phase a.1 = D₂.phase b.1) :
    D₁.inducedMeasLabel a = D₂.inducedMeasLabel b := by
  by_cases h1 : IsPiMultiple (D₁.phase a.1)
  · have h1' : IsPiMultiple (D₂.phase b.1) := hph ▸ h1
    rw [(D₁.inducedMeasLabel_eq_X_iff a).mpr h1, (D₂.inducedMeasLabel_eq_X_iff b).mpr h1']
  · by_cases h2 : IsOddHalfPiMultiple (D₁.phase a.1)
    · have h2' : IsOddHalfPiMultiple (D₂.phase b.1) := hph ▸ h2
      rw [(D₁.inducedMeasLabel_eq_Y_iff a).mpr h2, (D₂.inducedMeasLabel_eq_Y_iff b).mpr h2']
    · have hnc : ¬ IsCliffordPhase (D₁.phase a.1) := fun hc ↦
        ((isCliffordPhase_iff _).mp hc).elim h1 h2
      have hnc' : ¬ IsCliffordPhase (D₂.phase b.1) := hph ▸ hnc
      rw [(D₁.inducedMeasLabel_eq_XY_iff a).mpr hnc, (D₂.inducedMeasLabel_eq_XY_iff b).mpr hnc']

/-- `HasPauliFlowFor` on the induced open graph lifts along `ZXDiagram.ulift`. -/
theorem hasPauliFlowFor_ulift {D : ZXDiagram.{0} n m}
    (hPF : ∀ [DecidableRel D.inducedOpenGraph.graph.Adj],
      D.inducedOpenGraph.HasPauliFlowFor D.inducedMeasLabel)
    [DecidableRel (D.ulift.{0, u}).inducedOpenGraph.graph.Adj] :
    (D.ulift.{0, u}).inducedOpenGraph.HasPauliFlowFor (D.ulift.{0, u}).inducedMeasLabel := by
  classical
  let Du := D.ulift.{0, u}
  let uN (ν : D.Node) : Du.Node := ⟨ν⟩
  let uW (w : D.Wire) : Du.Wire := ⟨w⟩
  have huW_inj : Function.Injective uW := fun _ _ h ↦ congrArg ULift.down h
  obtain ⟨le, c, h⟩ := (D.inducedOpenGraph.hasPauliFlowFor_iff _).mp hPF
  let eSp : D.SpiderNode ≃ Du.SpiderNode :=
    { toFun := fun v ↦ ⟨uN v.1, (Du.isSpider_iff (uN v.1)).mpr ((D.isSpider_iff v.1).mp v.2)⟩
      invFun := fun v ↦ ⟨v.1.down, (D.isSpider_iff v.1.down).mpr ((Du.isSpider_iff v.1).mp v.2)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl }
  have hadj_iff : ∀ a b : D.SpiderNode,
      Du.inducedOpenGraph.graph.Adj (eSp a) (eSp b) ↔ D.inducedOpenGraph.graph.Adj a b := by
    intro a b; rw [Du.inducedOpenGraph_adj_iff, D.inducedOpenGraph_adj_iff,
      Du.hConnected_iff, D.hConnected_iff]
    constructor
    · rintro ⟨hne, ⟨hh⟩, ⟨w₁⟩, ⟨w₂⟩, hH, hwne, hpair, ha₁, ha₂⟩
      refine ⟨fun hEq ↦ hne (congrArg eSp hEq), hh, w₁, w₂,
        (D.isHGate_iff _).mpr ((Du.isHGate_iff (uN hh)).mp hH),
        fun hEq ↦ hwne (congrArg uW hEq), ?_, ha₁, ha₂⟩
      ext w; rw [D.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
      have hm : uW w ∈ Du.adjWires (uN hh) ↔ uW w ∈ ({uW w₁, uW w₂} : Finset Du.Wire) := by
        rw [hpair]
      rw [Du.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.trans ⟨fun o ↦ o.imp (fun h ↦ huW_inj h) (fun h ↦ huW_inj h),
        fun o ↦ o.imp (congrArg uW) (congrArg uW)⟩
    · rintro ⟨hne, hh, w₁, w₂, hH, hwne, hpair, ha₁, ha₂⟩
      refine ⟨fun hEq ↦ hne (eSp.injective hEq), uN hh, uW w₁, uW w₂,
        (Du.isHGate_iff (uN hh)).mpr ((D.isHGate_iff _).mp hH),
        fun hEq ↦ hwne (huW_inj hEq), ?_, ha₁, ha₂⟩
      ext w; rcases w with ⟨w⟩
      change uW w ∈ Du.adjWires (uN hh) ↔ uW w ∈ ({uW w₁, uW w₂} : Finset Du.Wire)
      rw [Du.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]
      have hm : w ∈ D.adjWires hh ↔ w ∈ ({w₁, w₂} : Finset D.Wire) := by rw [hpair]
      rw [D.mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.trans ⟨fun o ↦ o.imp (congrArg uW) (congrArg uW),
        fun o ↦ o.imp (fun h ↦ huW_inj h) (fun h ↦ huW_inj h)⟩
  have hIn_iff : ∀ a : D.SpiderNode,
      eSp a ∈ Du.inducedOpenGraph.inputs ↔ a ∈ D.inducedOpenGraph.inputs := fun a ↦ by
    rw [Du.mem_inducedOpenGraph_inputs_iff, D.mem_inducedOpenGraph_inputs_iff]; rfl
  have hOut_iff : ∀ a : D.SpiderNode,
      eSp a ∈ Du.inducedOpenGraph.outputs ↔ a ∈ D.inducedOpenGraph.outputs := fun a ↦ by
    rw [Du.mem_inducedOpenGraph_outputs_iff, D.mem_inducedOpenGraph_outputs_iff]; rfl
  have hμ : ∀ a : D.SpiderNode, Du.inducedMeasLabel (eSp a) = D.inducedMeasLabel a := fun a ↦
    inducedMeasLabel_eq_of_phase_eq rfl
  let c' (u : Du.SpiderNode) : Finset Du.SpiderNode := (c (eSp.symm u)).map eSp.toEmbedding
  have hodd_iff : ∀ (u v : D.SpiderNode),
      eSp v ∈ OpenGraph.oddNeighborhood Du.inducedOpenGraph.graph (c' (eSp u)) ↔
        v ∈ OpenGraph.oddNeighborhood D.inducedOpenGraph.graph (c u) := by
    intro u v
    rw [OpenGraph.mem_oddNeighborhood_iff, OpenGraph.mem_oddNeighborhood_iff]
    have hcard : ((c' (eSp u)).filter (Du.inducedOpenGraph.graph.Adj (eSp v))).card =
        ((c u).filter (D.inducedOpenGraph.graph.Adj v)).card := by
      dsimp only [c']; rw [eSp.symm_apply_apply, Finset.filter_map, Finset.card_map]
      congr 1; ext x; simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding,
        and_congr_right_iff]
      intro _; exact hadj_iff v x
    rw [hcard]
  have hanti_iff : ∀ (u v : D.SpiderNode) (P : MeasPlane),
      eSp v ∈ OpenGraph.antiCommSet Du.inducedOpenGraph.graph c' P (eSp u) ↔
        v ∈ OpenGraph.antiCommSet D.inducedOpenGraph.graph c P u := by
    intro u v P
    have hmem : eSp v ∈ c' (eSp u) ↔ v ∈ c u := by simp [c']
    cases P with
    | X => rw [OpenGraph.antiCommSet_X, OpenGraph.antiCommSet_X]; exact hodd_iff u v
    | Z => rw [OpenGraph.antiCommSet_Z, OpenGraph.antiCommSet_Z]; exact hmem
    | Y =>
      rw [OpenGraph.antiCommSet_Y, OpenGraph.antiCommSet_Y,
        Finset.mem_symmDiff, Finset.mem_symmDiff, hmem, hodd_iff u v]
  refine (Du.inducedOpenGraph.hasPauliFlowFor_iff _).mpr ⟨fun a b ↦ le (eSp.symm a) (eSp.symm b),
    c', {
      le_refl := fun a ↦ h.le_refl (eSp.symm a)
      le_trans := fun a b d hab hbd ↦ h.le_trans _ _ _ hab hbd
      le_antisymm := fun a b hab hba ↦ eSp.symm.injective (h.le_antisymm _ _ hab hba)
      corr_subset := fun u hu v hv ↦ by
        rw [OpenGraph.mem_nonInputs_iff]
        rw [OpenGraph.mem_nonOutputs_iff] at hu
        obtain ⟨v0, hv0, rfl⟩ := Finset.mem_map.mp hv
        simp only [Equiv.coe_toEmbedding, hIn_iff]
        exact (OpenGraph.mem_nonInputs_iff _ _).mp
          (h.corr_subset (eSp.symm u) ((OpenGraph.mem_nonOutputs_iff _ _).mpr fun ho ↦
            hu (by simpa only [Equiv.apply_symm_apply] using (hOut_iff (eSp.symm u)).mpr ho)) hv0)
      cond_self := fun u hu P hP ↦ by
        have hu' : eSp.symm u ∈ D.inducedOpenGraph.nonOutputs :=
          (OpenGraph.mem_nonOutputs_iff _ _).mpr fun ho ↦
            (OpenGraph.mem_nonOutputs_iff _ _).mp hu (by simpa using (hOut_iff (eSp.symm u)).mpr ho)
        have hP' : P ∈ D.inducedMeasLabel (eSp.symm u) := by
          have := hμ (eSp.symm u); rw [eSp.apply_symm_apply] at this; rwa [← this]
        have h1 := h.cond_self (eSp.symm u) hu' P hP'
        simpa only [Equiv.apply_symm_apply] using (hanti_iff (eSp.symm u) (eSp.symm u) P).mpr h1
      cond_order := fun u hu v hv P hP hanti ↦ by
        have hu' : eSp.symm u ∈ D.inducedOpenGraph.nonOutputs :=
          (OpenGraph.mem_nonOutputs_iff _ _).mpr fun ho ↦
            (OpenGraph.mem_nonOutputs_iff _ _).mp hu (by simpa using (hOut_iff (eSp.symm u)).mpr ho)
        have hv' : eSp.symm v ∈ D.inducedOpenGraph.nonOutputs :=
          (OpenGraph.mem_nonOutputs_iff _ _).mpr fun ho ↦
            (OpenGraph.mem_nonOutputs_iff _ _).mp hv (by simpa using (hOut_iff (eSp.symm v)).mpr ho)
        have hP' : P ∈ D.inducedMeasLabel (eSp.symm v) := by
          have := hμ (eSp.symm v); rw [eSp.apply_symm_apply] at this; rwa [← this]
        have hanti' : eSp.symm v ∈ OpenGraph.antiCommSet D.inducedOpenGraph.graph c P
            (eSp.symm u) :=
          (hanti_iff (eSp.symm u) (eSp.symm v) P).mp
            (by simpa only [Equiv.apply_symm_apply] using hanti)
        exact h.cond_order (eSp.symm u) hu' (eSp.symm v) hv' P hP' hanti' }⟩

/-! ### 4. Stripping isolated 0-legged `Z(±π/2)` spiders (backward direction of Theorem 4.11) -/

/-- Any graph-like ZX-diagram `D` whose induced open graph admits Pauli flow is Clifford-equivalent
to a graph-like ZX-diagram `D'` with no isolated 0-legged `Z(±π/2)` spiders whose induced open
graph still admits Pauli flow. -/
theorem exists_stripIsolatedY (D : ZXDiagram.{u} n m) (hgl : D.IsGraphLike)
    (hPF : ∀ [DecidableRel D.inducedOpenGraph.graph.Adj],
      D.inducedOpenGraph.HasPauliFlowFor D.inducedMeasLabel) :
    ∃ D' : ZXDiagram.{u} n m,
      D.CliffordEquiv D' ∧ D'.IsGraphLike ∧
      (∀ ν, D'.IsSpider ν → D'.adjWires ν = ∅ → ¬ IsOddHalfPiMultiple (D'.phase ν)) ∧
      ∀ [DecidableRel D'.inducedOpenGraph.graph.Adj],
        D'.inducedOpenGraph.HasPauliFlowFor D'.inducedMeasLabel := by
  classical
  let IsoY : Finset D.Node :=
    Finset.univ.filter fun ν ↦ D.IsSpider ν ∧ D.adjWires ν = ∅ ∧ IsOddHalfPiMultiple (D.phase ν)
  have hiso_noAdj : ∀ ν ∈ IsoY, ∀ w : D.Wire, ¬ D.adj ν w := by
    intro ν hν w hadj
    have hE := (Finset.mem_filter.mp hν).2.2.1
    have hm : w ∈ D.adjWires ν := (D.mem_adjWires_iff ν w).mpr hadj
    rw [hE] at hm; exact Finset.notMem_empty w hm
  let A : ZXDiagram.{u} 0 0 :=
    { Node := {ν : D.Node // ν ∈ IsoY}
      Wire := PEmpty
      adj := fun _ w ↦ w.elim
      decAdj := fun _ w ↦ w.elim
      nodeType := fun ν ↦ D.nodeType ν.1
      phase := fun ν ↦ D.phase ν.1
      inputs := ⟨Fin.elim0, fun i ↦ i.elim0⟩
      outputs := ⟨Fin.elim0, fun j ↦ j.elim0⟩
      scalar := 1
      phase_H := fun ν h ↦ D.phase_H ν.1 h
      card_adj_H := fun ν h ↦ by
        have hsp := (Finset.mem_filter.mp ν.2).2.1
        exact (D.not_isSpider_and_isHGate ν.1 ⟨hsp, (D.isHGate_iff _).mpr h⟩).elim
      wire_endpoints := fun w ↦ w.elim }
  let scA : ℂ := A.eval Fin.elim0 Fin.elim0
  let B : ZXDiagram.{u} 0 0 := (emptyDiagram scA).ulift.{0, u}
  have hCA : A.IsClifford := by
    rw [A.isClifford_iff]; intro ν _
    exact (isCliffordPhase_iff _).mpr (.inr (Finset.mem_filter.mp ν.2).2.2.2)
  have hCB : B.IsClifford := (isClifford_ulift_iff _).mpr (isClifford_emptyDiagram scA)
  have hevalAB : A.eval = B.eval := by
    ext y x
    have hy : y = Fin.elim0 := funext fun j ↦ j.elim0
    have hx : x = Fin.elim0 := funext fun i ↦ i.elim0
    subst hy hx
    rw [eval_ulift, eval_emptyDiagram]
  have hbdAB : A.boundaryWebSubspace = B.boundaryWebSubspace := by
    ext v
    have hv : v = 0 := funext fun s ↦ s.elim Fin.elim0 Fin.elim0
    subst hv; simp
  have hcardAdj_eq : ∀ w : D.Wire,
      (Finset.univ.filter fun ν : {ν : D.Node // ν ∉ IsoY} ↦ D.adj ν.1 w).card =
      (Finset.univ.filter fun ν : D.Node ↦ D.adj ν w).card := fun w ↦
    Finset.card_bij (fun ν _ ↦ ν.1)
      (fun ν hν ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hν).2⟩)
      (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
      (fun ν hν ↦ ⟨⟨ν, fun hm ↦ hiso_noAdj ν hm w (Finset.mem_filter.mp hν).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hν).2⟩, rfl⟩)
  let C : ZXDiagram.{u} (n + 0) (m + 0) :=
    { Node := {ν : D.Node // ν ∉ IsoY}
      Wire := D.Wire
      adj := fun ν w ↦ D.adj ν.1 w
      decAdj := fun ν w ↦ D.decAdj ν.1 w
      nodeType := fun ν ↦ D.nodeType ν.1
      phase := fun ν ↦ D.phase ν.1
      inputs := ⟨fun s ↦ D.inputs (Fin.cast (Nat.add_zero n) s),
        fun _ _ h ↦ Fin.cast_injective _ (D.inputs.injective h)⟩
      outputs := ⟨fun s ↦ D.outputs (Fin.cast (Nat.add_zero m) s),
        fun _ _ h ↦ Fin.cast_injective _ (D.outputs.injective h)⟩
      scalar := D.scalar
      phase_H := fun ν h ↦ D.phase_H ν.1 h
      card_adj_H := fun ν h ↦ D.card_adj_H ν.1 h
      wire_endpoints := fun w ↦ by
        have hI : w ∈ Set.range (fun s : Fin (n + 0) ↦ D.inputs (Fin.cast (Nat.add_zero n) s)) ↔
            w ∈ Set.range D.inputs :=
          ⟨fun ⟨s, hs⟩ ↦ ⟨Fin.cast (Nat.add_zero n) s, hs⟩,
            fun ⟨i, hi⟩ ↦ ⟨Fin.cast (Nat.add_zero n).symm i, by simpa using hi⟩⟩
        have hO : w ∈ Set.range (fun s : Fin (m + 0) ↦ D.outputs (Fin.cast (Nat.add_zero m) s)) ↔
            w ∈ Set.range D.outputs :=
          ⟨fun ⟨s, hs⟩ ↦ ⟨Fin.cast (Nat.add_zero m) s, hs⟩,
            fun ⟨j, hj⟩ ↦ ⟨Fin.cast (Nat.add_zero m).symm j, by simpa using hj⟩⟩
        change (Finset.univ.filter fun ν : {ν : D.Node // ν ∉ IsoY} ↦ D.adj ν.1 w).card +
          (if w ∈ Set.range (fun s : Fin (n + 0) ↦ D.inputs (Fin.cast (Nat.add_zero n) s))
            then 1 else 0) +
          (if w ∈ Set.range (fun s : Fin (m + 0) ↦ D.outputs (Fin.cast (Nat.add_zero m) s))
            then 1 else 0) = 2
        simp only [hcardAdj_eq w, hI, hO]; exact D.wire_endpoints w }
  let D' : ZXDiagram.{u} n m :=
    { Node := {ν : D.Node // ν ∉ IsoY}
      Wire := D.Wire
      adj := fun ν w ↦ D.adj ν.1 w
      decAdj := fun ν w ↦ D.decAdj ν.1 w
      nodeType := fun ν ↦ D.nodeType ν.1
      phase := fun ν ↦ D.phase ν.1
      inputs := D.inputs
      outputs := D.outputs
      scalar := D.scalar * scA
      phase_H := fun ν h ↦ D.phase_H ν.1 h
      card_adj_H := fun ν h ↦ D.card_adj_H ν.1 h
      wire_endpoints := fun w ↦ by rw [hcardAdj_eq w]; exact D.wire_endpoints w }
  let P₁ : PlugData D C A :=
    { nodeEquiv :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun ν ↦ if h : ν ∈ IsoY then .inr ⟨ν, h⟩ else .inl ⟨ν, h⟩
          left_inv := fun z ↦ by cases z with | inl ν => simp [ν.2] | inr ν => simp [ν.2]
          right_inv := fun ν ↦ by by_cases h : ν ∈ IsoY <;> simp [h] }
      nodeType_inl := fun _ ↦ rfl
      nodeType_inr := fun _ ↦ rfl
      phase_inl := fun _ ↦ rfl
      phase_inr := fun _ ↦ rfl
      wireC := id
      wireA := PEmpty.elim
      match_in := fun i ↦ i.elim0
      match_out := fun j ↦ j.elim0
      ext_in := fun _ ↦ rfl
      ext_out := fun _ ↦ rfl
      wire_universal := fun {α} ↦ by
        refine ⟨fun f₁ f₂ hEq ↦ congrArg (fun x ↦ x.1.1) hEq, fun ⟨⟨fC, fA⟩, _, _⟩ ↦ ?_⟩
        refine ⟨fC, Subtype.ext (Prod.ext rfl (funext fun w ↦ w.elim))⟩
      adj_inl_bij := fun ν ↦ ⟨fun w hw ↦ Finset.mem_coe.mpr ((D.mem_adjWires_iff _ _).mpr
          ((C.mem_adjWires_iff ν w).mp (Finset.mem_coe.mp hw))), Set.injOn_id _,
        fun w hw ↦ ⟨w, Finset.mem_coe.mpr ((C.mem_adjWires_iff ν w).mpr
          ((D.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw))), rfl⟩⟩
      adj_inr_bij := fun ν ↦ ⟨fun w _ ↦ w.elim, fun w _ ↦ w.elim, fun w hw ↦
        (hiso_noAdj ν.1 ν.2 w ((D.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw))).elim⟩
      scalar_eq := (mul_one D.scalar).symm }
  let P₂ : PlugData D' C B :=
    { nodeEquiv :=
        { toFun := Sum.elim id (fun ⟨e⟩ ↦ Empty.elim e)
          invFun := Sum.inl
          left_inv := fun z ↦ by cases z with | inl _ => rfl | inr e => exact Empty.elim e.down
          right_inv := fun _ ↦ rfl }
      nodeType_inl := fun _ ↦ rfl
      nodeType_inr := fun ⟨e⟩ ↦ Empty.elim e
      phase_inl := fun _ ↦ rfl
      phase_inr := fun ⟨e⟩ ↦ Empty.elim e
      wireC := id
      wireA := fun ⟨e⟩ ↦ Empty.elim e
      match_in := fun i ↦ i.elim0
      match_out := fun j ↦ j.elim0
      ext_in := fun _ ↦ rfl
      ext_out := fun _ ↦ rfl
      wire_universal := fun {α} ↦ by
        refine ⟨fun f₁ f₂ hEq ↦ congrArg (fun x ↦ x.1.1) hEq, fun ⟨⟨fC, _⟩, _, _⟩ ↦ ?_⟩
        refine ⟨fC, Subtype.ext (Prod.ext rfl (funext fun ⟨e⟩ ↦ Empty.elim e))⟩
      adj_inl_bij := fun ν ↦ ⟨fun w hw ↦ Finset.mem_coe.mpr ((D'.mem_adjWires_iff _ _).mpr
          ((C.mem_adjWires_iff ν w).mp (Finset.mem_coe.mp hw))), Set.injOn_id _,
        fun w hw ↦ ⟨w, Finset.mem_coe.mpr ((C.mem_adjWires_iff ν w).mpr
          ((D'.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw))), rfl⟩⟩
      adj_inr_bij := fun ⟨e⟩ ↦ Empty.elim e
      scalar_eq := rfl }
  have hCE : D.CliffordEquiv D' :=
    CliffordEquiv.of_step (CliffordStep.cliffordSub P₁ P₂ hCA hCB hevalAB hbdAB)
  have hAdjW_eq : ∀ ν : D'.Node, D'.adjWires ν = D.adjWires ν.1 := fun ν ↦ by
    ext w; simp [mem_adjWires_iff, D']
  have hInD' : ∀ w : D.Wire, w ∈ D'.inputSet ↔ w ∈ D.inputSet := fun w ↦ by
    rw [D'.mem_inputSet_iff, D.mem_inputSet_iff]
  have hOutD' : ∀ w : D.Wire, w ∈ D'.outputSet ↔ w ∈ D.outputSet := fun w ↦ by
    rw [D'.mem_outputSet_iff, D.mem_outputSet_iff]
  have hgl' : D'.IsGraphLike :=
    { spiders_Z := fun ν hsp ↦
        hgl.spiders_Z ν.1 ((D.isSpider_iff _).mpr ((D'.isSpider_iff _).mp hsp))
      internal_Z_H := fun w hnotI hnotO ↦ by
        obtain ⟨ν, h, hνZ, hhH, hnodes⟩ :=
          hgl.internal_Z_H w (fun hi ↦ hnotI ((hInD' w).mpr hi))
            (fun ho ↦ hnotO ((hOutD' w).mpr ho))
        have hν_adj : D.adj ν w := (D.mem_adjNodes_iff _ _).mp (by rw [hnodes]; simp)
        have hh_adj : D.adj h w := (D.mem_adjNodes_iff _ _).mp (by rw [hnodes]; simp)
        refine ⟨⟨ν, fun hm ↦ hiso_noAdj ν hm w hν_adj⟩, ⟨h, fun hm ↦ hiso_noAdj h hm w hh_adj⟩,
          hνZ, hhH, ?_⟩
        ext x; rw [D'.mem_adjNodes_iff, Finset.mem_insert, Finset.mem_singleton]
        have hm : x.1 ∈ D.adjNodes w ↔ x.1 ∈ ({ν, h} : Finset D.Node) := by rw [hnodes]
        rw [D.mem_adjNodes_iff, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.trans ⟨fun o ↦ o.imp Subtype.ext Subtype.ext,
          fun o ↦ o.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
      no_self_loop := fun h w₁ w₂ ν hH hsp hne hpair ha₁ ha₂ ↦
        hgl.no_self_loop h.1 w₁ w₂ ν.1 ((D.isHGate_iff _).mpr ((D'.isHGate_iff _).mp hH))
          ((D.isSpider_iff _).mpr ((D'.isSpider_iff _).mp hsp)) hne
          ((hAdjW_eq h).symm.trans hpair) ha₁ ha₂
      no_parallel_H := fun h₁ h₂ w₁ w₂ w₁' w₂' ν₁ ν₂ hH₁ hH₂ hne₁ hp₁ hne₂ hp₂
          ha₁ ha₂ ha₁' ha₂' hsp₁ hsp₂ ↦
        Subtype.ext (hgl.no_parallel_H h₁.1 h₂.1 w₁ w₂ w₁' w₂' ν₁.1 ν₂.1
          ((D.isHGate_iff _).mpr ((D'.isHGate_iff _).mp hH₁))
          ((D.isHGate_iff _).mpr ((D'.isHGate_iff _).mp hH₂))
          hne₁ ((hAdjW_eq h₁).symm.trans hp₁) hne₂ ((hAdjW_eq h₂).symm.trans hp₂)
          ha₁ ha₂ ha₁' ha₂'
          ((D.isSpider_iff _).mpr ((D'.isSpider_iff _).mp hsp₁))
          ((D.isSpider_iff _).mpr ((D'.isSpider_iff _).mp hsp₂)))
      input_plain_spider := fun i ↦ by
        obtain ⟨hno, ν, hsp, hnodes⟩ := hgl.input_plain_spider i
        have hν_adj : D.adj ν (D.inputs i) := (D.mem_adjNodes_iff _ _).mp (by rw [hnodes]; simp)
        refine ⟨fun ho ↦ hno ((hOutD' (D.inputs i)).mp ho),
          ⟨ν, fun hm ↦ hiso_noAdj ν hm _ hν_adj⟩,
          (D'.isSpider_iff _).mpr ((D.isSpider_iff _).mp hsp), ?_⟩
        ext x; rw [D'.mem_adjNodes_iff, Finset.mem_singleton]
        have hm : x.1 ∈ D.adjNodes (D.inputs i) ↔ x.1 ∈ ({ν} : Finset D.Node) := by rw [hnodes]
        rw [D.mem_adjNodes_iff, Finset.mem_singleton] at hm
        exact hm.trans ⟨fun h ↦ Subtype.ext h, congrArg (fun z : D'.Node ↦ z.1)⟩
      output_plain_spider := fun j ↦ by
        obtain ⟨hni, ν, hsp, hnodes⟩ := hgl.output_plain_spider j
        have hν_adj : D.adj ν (D.outputs j) := (D.mem_adjNodes_iff _ _).mp (by rw [hnodes]; simp)
        refine ⟨fun hi ↦ hni ((hInD' (D.outputs j)).mp hi),
          ⟨ν, fun hm ↦ hiso_noAdj ν hm _ hν_adj⟩,
          (D'.isSpider_iff _).mpr ((D.isSpider_iff _).mp hsp), ?_⟩
        ext x; rw [D'.mem_adjNodes_iff, Finset.mem_singleton]
        have hm : x.1 ∈ D.adjNodes (D.outputs j) ↔ x.1 ∈ ({ν} : Finset D.Node) := by rw [hnodes]
        rw [D.mem_adjNodes_iff, Finset.mem_singleton] at hm
        exact hm.trans ⟨fun h ↦ Subtype.ext h, congrArg (fun z : D'.Node ↦ z.1)⟩
      spider_at_most_one_input := fun ν i₁ i₂ hsp ha₁ ha₂ ↦
        hgl.spider_at_most_one_input ν.1 i₁ i₂ ((D.isSpider_iff _).mpr ((D'.isSpider_iff _).mp hsp))
          ha₁ ha₂
      spider_at_most_one_output := fun ν j₁ j₂ hsp ha₁ ha₂ ↦
        hgl.spider_at_most_one_output ν.1 j₁ j₂
          ((D.isSpider_iff _).mpr ((D'.isSpider_iff _).mp hsp)) ha₁ ha₂ }
  have hnoIsoY' : ∀ ν : D'.Node, D'.IsSpider ν → D'.adjWires ν = ∅ →
      ¬ IsOddHalfPiMultiple (D'.phase ν) := fun ν hsp hempty hodd ↦
    ν.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.isSpider_iff _).mpr ((D'.isSpider_iff _).mp hsp), (hAdjW_eq ν).symm.trans hempty, hodd⟩)
  refine ⟨D', hCE, hgl', hnoIsoY', ?_⟩
  intro _
  obtain ⟨le, c, h⟩ := (D.inducedOpenGraph.hasPauliFlowFor_iff _).mp hPF
  let emb : D'.SpiderNode ↪ D.SpiderNode :=
    ⟨fun v ↦ ⟨v.1.1, (D.isSpider_iff _).mpr ((D'.isSpider_iff _).mp v.2)⟩,
      fun a b hEq ↦ Subtype.ext (Subtype.ext (congrArg (fun z : D.SpiderNode ↦ z.1) hEq))⟩
  have hadj_iff : ∀ a b : D'.SpiderNode,
      D'.inducedOpenGraph.graph.Adj a b ↔ D.inducedOpenGraph.graph.Adj (emb a) (emb b) := by
    intro a b; rw [D'.inducedOpenGraph_adj_iff, D.inducedOpenGraph_adj_iff,
      D'.hConnected_iff, D.hConnected_iff]
    constructor
    · rintro ⟨hne, hh, w₁, w₂, hH, hwne, hpair, ha₁, ha₂⟩
      exact ⟨fun hEq ↦ hne (emb.injective hEq), hh.1, w₁, w₂,
        (D.isHGate_iff _).mpr ((D'.isHGate_iff _).mp hH), hwne, (hAdjW_eq hh).symm.trans hpair,
        ha₁, ha₂⟩
    · rintro ⟨hne, hh, w₁, w₂, hH, hwne, hpair, ha₁, ha₂⟩
      have hhh_adj : D.adj hh w₁ := (D.mem_adjWires_iff hh w₁).mp (by rw [hpair]; simp)
      refine ⟨fun hEq ↦ hne (congrArg emb hEq), ⟨hh, fun hm ↦ hiso_noAdj hh hm w₁ hhh_adj⟩,
        w₁, w₂, (D'.isHGate_iff _).mpr ((D.isHGate_iff _).mp hH), hwne,
        (hAdjW_eq _).trans hpair, ha₁, ha₂⟩
  have hiso_noEdge : ∀ (x y : D.SpiderNode), x.1 ∈ IsoY → ¬ D.inducedOpenGraph.graph.Adj y x := by
    intro x y hx hadj
    obtain ⟨_, _, _, w₂, _, _, _, _, ha₂⟩ :=
      (D.hConnected_iff y x).mp ((D.inducedOpenGraph_adj_iff y x).mp hadj)
    exact hiso_noAdj x.1 hx w₂ ha₂
  let c' (u : D'.SpiderNode) : Finset D'.SpiderNode :=
    Finset.univ.filter fun v ↦ emb v ∈ c (emb u)
  have hodd_iff : ∀ (u v : D'.SpiderNode),
      v ∈ OpenGraph.oddNeighborhood D'.inducedOpenGraph.graph (c' u) ↔
        emb v ∈ OpenGraph.oddNeighborhood D.inducedOpenGraph.graph (c (emb u)) := by
    intro u v
    rw [OpenGraph.mem_oddNeighborhood_iff, OpenGraph.mem_oddNeighborhood_iff]
    have hcard : ((c' u).filter (D'.inducedOpenGraph.graph.Adj v)).card =
        ((c (emb u)).filter (D.inducedOpenGraph.graph.Adj (emb v))).card :=
      Finset.card_bij (fun x _ ↦ emb x)
        (fun x hx ↦ by
          obtain ⟨hxc, ha⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxc).2, (hadj_iff v x).mp ha⟩)
        (fun _ _ _ _ hEq ↦ emb.injective hEq)
        (fun y hy ↦ by
          obtain ⟨hyc, ha⟩ := Finset.mem_filter.mp hy
          have hnotIso : y.1 ∉ IsoY := fun hm ↦ hiso_noEdge y (emb v) hm ha
          let x : D'.SpiderNode :=
            ⟨⟨y.1, hnotIso⟩, (D'.isSpider_iff _).mpr ((D.isSpider_iff _).mp y.2)⟩
          have hxEq : emb x = y := Subtype.ext rfl
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxEq ▸ hyc⟩,
            (hadj_iff v x).mpr (hxEq ▸ ha)⟩, hxEq⟩)
    rw [hcard]
  have hanti_iff : ∀ (u v : D'.SpiderNode) (P : MeasPlane),
      v ∈ OpenGraph.antiCommSet D'.inducedOpenGraph.graph c' P u ↔
        emb v ∈ OpenGraph.antiCommSet D.inducedOpenGraph.graph c P (emb u) := by
    intro u v P
    have hmem : v ∈ c' u ↔ emb v ∈ c (emb u) := by simp [c']
    cases P with
    | X => rw [OpenGraph.antiCommSet_X, OpenGraph.antiCommSet_X]; exact hodd_iff u v
    | Z => rw [OpenGraph.antiCommSet_Z, OpenGraph.antiCommSet_Z]; exact hmem
    | Y =>
      rw [OpenGraph.antiCommSet_Y, OpenGraph.antiCommSet_Y,
        Finset.mem_symmDiff, Finset.mem_symmDiff, hmem, hodd_iff u v]
  have hIn_iff : ∀ v : D'.SpiderNode,
      v ∈ D'.inducedOpenGraph.inputs ↔ emb v ∈ D.inducedOpenGraph.inputs := fun v ↦ by
    rw [D'.mem_inducedOpenGraph_inputs_iff, D.mem_inducedOpenGraph_inputs_iff]; rfl
  have hOut_iff : ∀ v : D'.SpiderNode,
      v ∈ D'.inducedOpenGraph.outputs ↔ emb v ∈ D.inducedOpenGraph.outputs := fun v ↦ by
    rw [D'.mem_inducedOpenGraph_outputs_iff, D.mem_inducedOpenGraph_outputs_iff]; rfl
  have hμ : ∀ v : D'.SpiderNode, D'.inducedMeasLabel v = D.inducedMeasLabel (emb v) := fun v ↦
    inducedMeasLabel_eq_of_phase_eq rfl
  refine (D'.inducedOpenGraph.hasPauliFlowFor_iff _).mpr ⟨fun a b ↦ le (emb a) (emb b), c', {
    le_refl := fun a ↦ h.le_refl (emb a)
    le_trans := fun a b d hab hbd ↦ h.le_trans _ _ _ hab hbd
    le_antisymm := fun a b hab hba ↦ emb.injective (h.le_antisymm _ _ hab hba)
    corr_subset := fun u hu v hv ↦ by
      rw [OpenGraph.mem_nonInputs_iff, hIn_iff]
      have hu' : emb u ∈ D.inducedOpenGraph.nonOutputs :=
        (OpenGraph.mem_nonOutputs_iff _ _).mpr fun ho ↦
          (OpenGraph.mem_nonOutputs_iff _ _).mp hu ((hOut_iff u).mpr ho)
      exact (OpenGraph.mem_nonInputs_iff _ _).mp
        (h.corr_subset (emb u) hu' (Finset.mem_filter.mp hv).2)
    cond_self := fun u hu P hP ↦ by
      have hu' : emb u ∈ D.inducedOpenGraph.nonOutputs :=
        (OpenGraph.mem_nonOutputs_iff _ _).mpr fun ho ↦
          (OpenGraph.mem_nonOutputs_iff _ _).mp hu ((hOut_iff u).mpr ho)
      exact (hanti_iff u u P).mpr (h.cond_self (emb u) hu' P (hμ u ▸ hP))
    cond_order := fun u hu v hv P hP hanti ↦ by
      have hu' : emb u ∈ D.inducedOpenGraph.nonOutputs :=
        (OpenGraph.mem_nonOutputs_iff _ _).mpr fun ho ↦
          (OpenGraph.mem_nonOutputs_iff _ _).mp hu ((hOut_iff u).mpr ho)
      have hv' : emb v ∈ D.inducedOpenGraph.nonOutputs :=
        (OpenGraph.mem_nonOutputs_iff _ _).mpr fun ho ↦
          (OpenGraph.mem_nonOutputs_iff _ _).mp hv ((hOut_iff v).mpr ho)
      exact h.cond_order (emb u) hu' (emb v) hv' P (hμ v ▸ hP) ((hanti_iff u v P).mp hanti) }⟩

/-! ### 5. Theorem 4.11 (`thm:zx-flow-iff-pauli-flow`) -/

/-- **Theorem 4.11 (`thm:zx-flow-iff-pauli-flow`)**: a ZX-diagram `D` has ZX-flow if and only if
it is Clifford-equivalent to a graph-like ZX-diagram `D'` whose induced labelled open graph admits
Pauli flow. -/
theorem hasZXFlow_iff_cliffordEquiv_graphLike_pauliFlow (D : ZXDiagram.{u} n m) :
    D.HasZXFlow ↔
      ∃ D' : ZXDiagram.{u} n m,
        D.CliffordEquiv D' ∧ D'.IsGraphLike ∧
          ∀ [DecidableRel D'.inducedOpenGraph.graph.Adj],
            D'.inducedOpenGraph.HasPauliFlowFor D'.inducedMeasLabel := by
  constructor
  · intro hflow
    obtain ⟨D₁, hCE₁, hAllZ⟩ := convertAllNonCliffordXToZ D
    obtain ⟨D₂, hCE₂, hLeaf⟩ := unfuseAllNonCliffordZ D₁ hAllZ
    obtain ⟨k, αs, C_Cl, hα_nc, hC_Cl, ⟨P₁⟩⟩ := decomposeUnfusedDiagram D₂ hLeaf
    obtain ⟨adj, ph, Hbd, c, _, _, hph_cl, hevalG, hbdG⟩ :=
      exists_graphStateDiagram_eq_clifford C_Cl hC_Cl
    let B := bufferedGraphStateDiagram n m k adj ph Hbd c
    have hCB : B.ulift.{0, u}.IsClifford :=
      (isClifford_ulift_iff B).mpr (isClifford_bufferedGraphStateDiagram k adj ph Hbd c hph_cl)
    have hevalB : C_Cl.eval = B.ulift.{0, u}.eval := by
      rw [← hevalG, eval_ulift, eval_bufferedGraphStateDiagram]
    have hbdB : C_Cl.boundaryWebSubspace = B.ulift.{0, u}.boundaryWebSubspace := by
      rw [← hbdG, boundaryWebSubspace_ulift, boundaryWebSubspace_bufferedGraphStateDiagram]
    let S0 := skeletonDiagramWith n m k adj ph Hbd αs c (fun _ ↦ false) (fun _ h ↦ nomatch h)
    let P₂ := plugData_skeletonDiagramWith_false.{u} k adj ph Hbd αs c
    have hCE₃ : D₂.CliffordEquiv S0.ulift.{0, u} :=
      CliffordEquiv.of_step (CliffordStep.cliffordSub P₁ P₂ hC_Cl hCB hevalB hbdB)
    let S := skeletonDiagram n m k adj ph Hbd αs c
    have hCE₄ : S0.ulift.{0, u}.CliffordEquiv S.ulift.{0, u} :=
      skeletonDiagram_cliffordEquiv.{u} k adj ph Hbd αs c hph_cl
    have hCE : D.CliffordEquiv S.ulift.{0, u} := hCE₁.trans (hCE₂.trans (hCE₃.trans hCE₄))
    have hS_flow : S.HasZXFlow :=
      ulift_hasZXFlow_mp.{u} ((cliffordEquiv_preserves_hasZXFlow hCE).mp hflow)
    have hS_strong : S.HasStrongZXFlow :=
      skeletonDiagram_hasStrongZXFlow_of_hasZXFlow k adj ph Hbd αs c hph_cl hα_nc hS_flow
    have hS_gl : S.IsGraphLike := skeletonDiagram_isGraphLike k adj ph Hbd αs c
    have hS_pf : ∀ [DecidableRel S.inducedOpenGraph.graph.Adj],
        S.inducedOpenGraph.HasPauliFlowFor S.inducedMeasLabel := by
      intro _
      exact graphLike_hasPauliFlow_of_hasStrongZXFlow hS_gl hS_strong
    exact ⟨S.ulift.{0, u}, hCE, hS_gl.ulift, by intro _; exact hasPauliFlowFor_ulift hS_pf⟩
  · rintro ⟨D', hCE', hgl', hPF'⟩
    obtain ⟨D'', hCE'', hgl'', hnoIsoY'', hPF''⟩ := exists_stripIsolatedY D' hgl' hPF'
    classical
    have hstrong : D''.HasStrongZXFlow :=
      (graphLike_hasStrongZXFlow_iff_hasPauliFlow hgl'' hnoIsoY'').mpr hPF''
    exact (cliffordEquiv_preserves_hasZXFlow (hCE'.trans hCE'')).mpr hstrong.toHasZXFlow

end ZXDiagram

end Papers.arxiv_2603_09580
