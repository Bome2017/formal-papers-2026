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

public import Papers.arxiv_2603_09580.Extraction
public import Papers.arxiv_2603_09580.PauliFlowEquiv

/-!
# Concrete Non-Degenerate Joint Non-Vacuity Witnesses

This module constructs concrete multi-node ZX-diagrams witnessing that the joint hypotheses of the
main theorems in `arXiv:2603.09580` (Theorems 2.7, 4.6, 4.11, and 5.3, and Lemma 4.10) are
simultaneously satisfied on genuine non-degenerate objects:

## Main definitions

- `tHDiagram`: a non-Clifford 1-to-1 diagram `H ∘ Z(π/4)` on 2 nodes and 3 wires.
- `graphLikeTDiagram`: a non-Clifford graph-like 1-to-1 diagram on 3 nodes (`Z(π/4)`, `H`, `Z(0)`)
  and 4 wires.
- `copyIsometryDiagram`: a 1-to-2 Clifford isometry (`Z(0)` copying spider).

## Main results

- `witness_nonClifford_hasFocusedZXFlow`: `tHDiagram` has a focused ZX-flow, is non-Clifford, and
  has nonzero evaluation.
- `witness_graphLike_pauliFlow`: `graphLikeTDiagram` is graph-like, non-Clifford, has nonzero
  evaluation, admits Pauli flow on its induced open graph, and admits strong ZX-flow.
- `witness_clifford_isometry`: `copyIsometryDiagram` is a genuine non-unitary 1-to-2 Clifford
  isometry with nonzero evaluation and focused ZX-flow.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026).
-/

public section

namespace Papers.arxiv_2603_09580

open Complex Finset Matrix
open InformationTheory.Coding
open scoped BigOperators Matrix

section ConcreteWitnesses

/-- Concrete non-Clifford 1-to-1 diagram `H ∘ Z(π/4)`: a `Z(π/4)` spider (`false`) connected by an
internal wire (`1`) to an `H`-gate (`true`), with input wire `0` and output wire `2`. -/
noncomputable abbrev tHDiagram : ZXDiagram.{0} 1 1 where
  Node := Bool
  Wire := Fin 3
  adj b w := (b = false ∧ (w = 0 ∨ w = 1)) ∨ (b = true ∧ (w = 1 ∨ w = 2))
  nodeType b := if b then .H else .Z
  phase b := if b then 0 else Real.pi / 4
  inputs := ⟨fun _ ↦ 0, fun i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂⟩
  outputs := ⟨fun _ ↦ 2, fun j₁ j₂ _ ↦ Subsingleton.elim j₁ j₂⟩
  scalar := 1
  phase_H b h := by cases b <;> [cases h; rfl]
  card_adj_H b h := by
    cases b with
    | false => cases h
    | true => decide
  wire_endpoints w := by
    fin_cases w <;> simp only [Set.mem_range, Fin.exists_fin_one] <;> decide

/-- **Non-vacuity witness 1**: `tHDiagram` is a non-Clifford diagram with `eval ≠ 0` that admits a
focused `ZXFlow` (hence satisfies all hypotheses of Theorems 4.6, 4.11, and 5.3). -/
theorem witness_nonClifford_hasFocusedZXFlow :
    tHDiagram.HasFocusedZXFlow ∧ ¬ tHDiagram.IsClifford ∧ tHDiagram.eval ≠ 0 := by
  have hncF : tHDiagram.IsNonCliffordSpider false :=
    (tHDiagram.isNonCliffordSpider_iff false).mpr
      ⟨(tHDiagram.isSpider_iff false).mpr (.inl rfl), not_isCliffordPhase_pi_div_four⟩
  have hnotCl : ¬ tHDiagram.IsClifford := fun hc ↦
    not_isCliffordPhase_pi_div_four
      ((tHDiagram.isClifford_iff).mp hc false ((tHDiagram.isSpider_iff false).mpr (.inl rfl)))
  have hAdjF : tHDiagram.adjWires false = {0, 1} := by
    ext w; rw [tHDiagram.mem_adjWires_iff]; fin_cases w <;> decide
  have hAdjT : tHDiagram.adjWires true = {1, 2} := by
    ext w; rw [tHDiagram.mem_adjWires_iff]; fin_cases w <;> decide
  have hnotOddF : ¬ IsOddHalfPiMultiple (tHDiagram.phase false) := fun h ↦
    not_isCliffordPhase_pi_div_four ((isCliffordPhase_iff _).mpr (.inr h))
  let wZ : PauliOp (Fin 3) := PauliOp.ofLocalFactors 0 ![(0, 1), (0, 1), (1, 0)]
  let wX : PauliOp (Fin 3) := PauliOp.ofLocalFactors 0 ![(1, 0), (1, 0), (0, 1)]
  let wFl : PauliOp (Fin 3) := PauliOp.ofLocalFactors 0 ![(0, 0), (0, 1), (1, 0)]
  have hH_check : ∀ (w : PauliOp (Fin 3)),
      w.xVec 1 = w.zVec 2 ∧ w.zVec 1 = w.xVec 2 → tHDiagram.CondH w := fun w h12 ↦ by
    rw [tHDiagram.condH_iff]
    intro h w₁ w₂ hH hne hpair
    have hHt := (tHDiagram.isHGate_iff h).mp hH
    cases h with
    | false => cases hHt
    | true =>
      have hp : ({1, 2} : Finset (Fin 3)) = {w₁, w₂} := hAdjT.symm.trans hpair
      have h1 : w₁ = 1 ∨ w₁ = 2 := by
        have hm : w₁ ∈ ({w₁, w₂} : Finset (Fin 3)) := Finset.mem_insert_self _ _
        rw [← hp, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
      have h2 : w₂ = 1 ∨ w₂ = 2 := by
        have hm : w₂ ∈ ({w₁, w₂} : Finset (Fin 3)) := by simp
        rw [← hp, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (hne rfl).elim
      · exact h12
      · exact ⟨h12.2.symm, h12.1.symm⟩
      · exact (hne rfl).elim
  have hwZ_sw : tHDiagram.IsPauliSemiweb wZ := by
    rw [tHDiagram.isPauliSemiweb_iff_conds]
    refine ⟨hH_check wZ (by simp [wZ]),
      (tHDiagram.condAllOrNothing_iff wZ).mpr fun ν hsp ↦ ?_⟩
    cases ν with
    | true => rcases (tHDiagram.isSpider_iff true).mp hsp with h | h <;> cases h
    | false =>
      left; intro e he
      rw [hAdjF, Finset.mem_insert, Finset.mem_singleton] at he
      rw [tHDiagram.hasOppSupport_Z rfl, hasXSupport_iff_ne_zero, not_not]
      rcases he with rfl | rfl <;> simp [wZ]
  have hwX_sw : tHDiagram.IsPauliSemiweb wX := by
    rw [tHDiagram.isPauliSemiweb_iff_conds]
    refine ⟨hH_check wX (by simp [wX]),
      (tHDiagram.condAllOrNothing_iff wX).mpr fun ν hsp ↦ ?_⟩
    cases ν with
    | true => rcases (tHDiagram.isSpider_iff true).mp hsp with h | h <;> cases h
    | false =>
      right; intro e he
      rw [hAdjF, Finset.mem_insert, Finset.mem_singleton] at he
      rw [tHDiagram.hasOppSupport_Z rfl, hasXSupport_iff_ne_zero]
      rcases he with rfl | rfl <;> simp [wX]
  have hwFl_sw : tHDiagram.IsPauliSemiweb wFl := by
    rw [tHDiagram.isPauliSemiweb_iff_conds]
    refine ⟨hH_check wFl (by simp [wFl]),
      (tHDiagram.condAllOrNothing_iff wFl).mpr fun ν hsp ↦ ?_⟩
    cases ν with
    | true => rcases (tHDiagram.isSpider_iff true).mp hsp with h | h <;> cases h
    | false =>
      left; intro e he
      rw [hAdjF, Finset.mem_insert, Finset.mem_singleton] at he
      rw [tHDiagram.hasOppSupport_Z rfl, hasXSupport_iff_ne_zero, not_not]
      rcases he with rfl | rfl <;> simp [wFl]
  have hwZ_par : tHDiagram.CondParityAt false wZ := by
    rw [tHDiagram.condParityAt_iff]
    refine ⟨fun h ↦ (hnotOddF h).elim, fun _ ↦ ?_⟩
    have hf : (tHDiagram.adjWires false).filter (tHDiagram.hasSameSupport false wZ) = {0, 1} := by
      ext e
      simp only [Finset.mem_filter, hAdjF, tHDiagram.hasSameSupport_Z (ν := false) rfl,
        hasZSupport_iff_ne_zero, Finset.mem_insert, Finset.mem_singleton]
      fin_cases e <;> simp [wZ]
    rw [hf]; decide
  have hwX_par : tHDiagram.CondParityAt false wX := by
    rw [tHDiagram.condParityAt_iff]
    refine ⟨fun h ↦ (hnotOddF h).elim, fun _ ↦ ?_⟩
    have hf : (tHDiagram.adjWires false).filter (tHDiagram.hasSameSupport false wX) = ∅ := by
      ext e
      simp only [Finset.mem_filter, hAdjF, tHDiagram.hasSameSupport_Z (ν := false) rfl,
        hasZSupport_iff_ne_zero, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      fin_cases e <;> simp [wX]
    rw [hf]; decide
  have hwFl_notPar : ¬ tHDiagram.CondParityAt false wFl := by
    intro hp
    have hev := ((tHDiagram.condParityAt_iff false wFl).mp hp).2 hnotOddF
    have hf : (tHDiagram.adjWires false).filter (tHDiagram.hasSameSupport false wFl) = {1} := by
      ext e
      simp only [Finset.mem_filter, hAdjF, tHDiagram.hasSameSupport_Z (ν := false) rfl,
        hasZSupport_iff_ne_zero, Finset.mem_insert, Finset.mem_singleton]
      fin_cases e <;> simp [wFl]
    rw [hf, Finset.card_singleton] at hev
    exact Nat.not_even_one hev
  let F : ZXDiagram.ZXFlow tHDiagram :=
    { le := fun _ _ ↦ True
      le_refl := fun _ _ ↦ trivial
      le_trans := fun _ _ _ _ _ _ _ _ ↦ trivial
      le_antisymm := fun a b ha hb _ _ ↦ by
        cases a with
        | true =>
          rcases (tHDiagram.isSpider_iff true).mp ((tHDiagram.isNonCliffordSpider_iff true).mp ha).1
            with h | h <;> cases h
        | false =>
          cases b with
          | true =>
            rcases (tHDiagram.isSpider_iff true).mp
              ((tHDiagram.isNonCliffordSpider_iff true).mp hb).1 with h | h <;> cases h
          | false => rfl
      lZ := fun _ ↦ wZ
      lX := fun _ ↦ wX
      flow := fun _ ↦ wFl
      lZ_semiweb := fun _ ↦ hwZ_sw
      lZ_input := fun i ↦ (tHDiagram.isInputZ_iff i wZ).mpr fun i' ↦ by
        have h : i' = i := Subsingleton.elim i' i; subst h
        have hi : tHDiagram.inputs i' = 0 := rfl
        rw [hi]; simp [wZ, PauliOp.symplecticVec_apply]
      lZ_defects := fun _ ν hd ↦ by
        cases ν with
        | false => exact hncF
        | true =>
          exact (tHDiagram.not_hasDefect_H_of_semiweb hwZ_sw
            ((tHDiagram.isHGate_iff true).mpr rfl) hd).elim
      lX_semiweb := fun _ ↦ hwX_sw
      lX_input := fun i ↦ (tHDiagram.isInputX_iff i wX).mpr fun i' ↦ by
        have h : i' = i := Subsingleton.elim i' i; subst h
        have hi : tHDiagram.inputs i' = 0 := rfl
        rw [hi]; simp [wX, PauliOp.symplecticVec_apply]
      lX_defects := fun _ ν hd ↦ by
        cases ν with
        | false => exact hncF
        | true =>
          exact (tHDiagram.not_hasDefect_H_of_semiweb hwX_sw
            ((tHDiagram.isHGate_iff true).mpr rfl) hd).elim
      flow_semiweb := fun _ _ ↦ hwFl_sw
      flow_noInput := fun _ _ ↦ (tHDiagram.noInputSupport_iff wFl).mpr fun i ↦ by
        have hi : tHDiagram.inputs i = 0 := rfl
        rw [hi]; simp [wFl, PauliOp.symplecticVec_apply]
      flow_piDefect := fun ν hν ↦ by
        cases ν with
        | true =>
          rcases (tHDiagram.isSpider_iff true).mp ((tHDiagram.isNonCliffordSpider_iff true).mp hν).1
            with h | h <;> cases h
        | false =>
          rw [tHDiagram.hasPiDefect_iff_of_semiweb hwFl_sw
            ((tHDiagram.isSpider_iff false).mpr (.inl rfl))]
          refine ⟨⟨0, by rw [hAdjF]; simp⟩, hwFl_notPar, .inr fun e he ↦ ?_⟩
          rw [hAdjF, Finset.mem_insert, Finset.mem_singleton] at he
          rw [tHDiagram.hasOppSupport_Z rfl, hasXSupport_iff_ne_zero, not_not]
          rcases he with rfl | rfl <;> simp [wFl]
      flow_defects := fun _ _ ν' hd ↦ by
        cases ν' with
        | false => exact ⟨hncF, trivial⟩
        | true =>
          exact (tHDiagram.not_hasDefect_H_of_semiweb hwFl_sw
            ((tHDiagram.isHGate_iff true).mpr rfl) hd).elim }
  have hFoc : F.IsFocused := by
    rw [F.isFocused_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro _ ν hsp
      cases ν with
      | false => exact hwZ_par
      | true => rcases (tHDiagram.isSpider_iff true).mp hsp with h | h <;> cases h
    · intro _ ν hsp
      cases ν with
      | false => exact hwX_par
      | true => rcases (tHDiagram.isSpider_iff true).mp hsp with h | h <;> cases h
    · intro ν hν ν' hsp' hne
      cases ν with
      | true =>
        rcases (tHDiagram.isSpider_iff true).mp ((tHDiagram.isNonCliffordSpider_iff true).mp hν).1
          with h | h <;> cases h
      | false =>
        cases ν' with
        | false => exact (hne rfl).elim
        | true => rcases (tHDiagram.isSpider_iff true).mp hsp' with h | h <;> cases h
  have heval_ne : tHDiagram.eval ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [Matrix.zero_apply, tHDiagram.eval_apply] at h00
    have hsum : (∑ c : Fin 3 → ZMod 2,
        if (∀ i : Fin 1, c (tHDiagram.inputs i) = (0 : Fin 1 → ZMod 2) i) ∧
            (∀ j : Fin 1, c (tHDiagram.outputs j) = (0 : Fin 1 → ZMod 2) j) then
          ∏ ν : Bool, tHDiagram.localAmp ν c else 0) = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [Fintype.sum_eq_single (0 : Fin 3 → ZMod 2)]
      · have hIO : (∀ i : Fin 1, (0 : Fin 3 → ZMod 2) (tHDiagram.inputs i) =
              (0 : Fin 1 → ZMod 2) i) ∧
            (∀ j : Fin 1, (0 : Fin 3 → ZMod 2) (tHDiagram.outputs j) =
              (0 : Fin 1 → ZMod 2) j) :=
          ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [ite_eq_left hIO, Fintype.prod_bool,
          tHDiagram.localAmp_Z (ν := false) rfl 0,
          tHDiagram.localAmp_H_pair (h := true) rfl (by decide) hAdjT 0]
        have hnot1 : ¬ ∀ w ∈ tHDiagram.adjWires false, (0 : Fin 3 → ZMod 2) w = 1 := fun h ↦ by
          have := h 0 (by rw [hAdjF]; simp); cases this
        split_ifs with h1
        · simp
        · exact (h1 fun _ _ ↦ rfl).elim
      · intro c hne
        split_ifs with hIO
        · have hc0 : c 0 = 0 := hIO.1 0
          have hc2 : c 2 = 0 := hIO.2 0
          have hc1 : c 1 = 1 := by
            by_contra h1
            have hc10 : c 1 = 0 := (zmod2_cases (c 1)).resolve_right h1
            apply hne; funext w; fin_cases w <;> assumption
          rw [Fintype.prod_bool, tHDiagram.localAmp_Z (ν := false) rfl c]
          have hnot0 : ¬ ∀ w ∈ tHDiagram.adjWires false, c w = 0 := fun h ↦ by
            have := h 1 (by rw [hAdjF]; simp); rw [hc1] at this; cases this
          have hnot1 : ¬ ∀ w ∈ tHDiagram.adjWires false, c w = 1 := fun h ↦ by
            have := h 0 (by rw [hAdjF]; simp); rw [hc0] at this; cases this
          split_ifs
          simp
        · rfl
    change (1 : ℂ) * _ = 0 at h00
    rw [one_mul, hsum] at h00
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr two_pos))
    exact inv_ne_zero hsq h00
  exact ⟨(tHDiagram.hasFocusedZXFlow_iff).mpr ⟨F, hFoc⟩, hnotCl, heval_ne⟩

/-- Concrete non-Clifford graph-like 1-to-1 diagram: input `Z(π/4)` spider (`0`) connected via an
`H`-edge (`1`) to output `Z(0)` spider (`2`), on 4 wires (`0` input, `1, 2` internal, `3` output).
-/
noncomputable abbrev graphLikeTDiagram : ZXDiagram.{0} 1 1 where
  Node := Fin 3
  Wire := Fin 4
  adj ν w :=
    (ν = 0 ∧ (w = 0 ∨ w = 1)) ∨ (ν = 1 ∧ (w = 1 ∨ w = 2)) ∨ (ν = 2 ∧ (w = 2 ∨ w = 3))
  nodeType ν := if ν = 1 then .H else .Z
  phase ν := if ν = 0 then Real.pi / 4 else 0
  inputs := ⟨fun _ ↦ 0, fun i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂⟩
  outputs := ⟨fun _ ↦ 3, fun j₁ j₂ _ ↦ Subsingleton.elim j₁ j₂⟩
  scalar := 1
  phase_H ν h := by fin_cases ν <;> first | rfl | cases h
  card_adj_H ν h := by
    fin_cases ν
    · cases h
    · decide
    · cases h
  wire_endpoints w := by
    fin_cases w <;> simp only [Set.mem_range, Fin.exists_fin_one] <;> decide

/-- **Non-vacuity witness 2**: `graphLikeTDiagram` is a genuine non-Clifford graph-like diagram
with 2 `Z`-spiders, 1 `H`-edge, `eval ≠ 0`, Pauli flow on its induced open graph, and strong
ZX-flow (jointly witnessing Lemma 4.10 and Theorem 4.11). -/
theorem witness_graphLike_pauliFlow :
    graphLikeTDiagram.IsGraphLike ∧
    (∀ [DecidableRel graphLikeTDiagram.inducedOpenGraph.graph.Adj],
      graphLikeTDiagram.inducedOpenGraph.HasPauliFlowFor graphLikeTDiagram.inducedMeasLabel) ∧
    graphLikeTDiagram.HasStrongZXFlow ∧
    ¬ graphLikeTDiagram.IsClifford ∧
    graphLikeTDiagram.eval ≠ 0 := by
  have hAdj1 : graphLikeTDiagram.adjWires 1 = {1, 2} := by
    ext w; rw [graphLikeTDiagram.mem_adjWires_iff]; fin_cases w <;> decide
  have hAdj0 : graphLikeTDiagram.adjWires 0 = {0, 1} := by
    ext w; rw [graphLikeTDiagram.mem_adjWires_iff]; fin_cases w <;> decide
  have hAdj2 : graphLikeTDiagram.adjWires 2 = {2, 3} := by
    ext w; rw [graphLikeTDiagram.mem_adjWires_iff]; fin_cases w <;> decide
  have hgl : graphLikeTDiagram.IsGraphLike :=
    { spiders_Z := fun ν hsp ↦ by
        fin_cases ν
        · rfl
        · rcases (graphLikeTDiagram.isSpider_iff 1).mp hsp with h | h <;> cases h
        · rfl
      internal_Z_H := fun w hnotI hnotO ↦ by
        fin_cases w
        · exact (hnotI ((graphLikeTDiagram.mem_inputSet_iff 0).mpr ⟨0, rfl⟩)).elim
        · refine ⟨0, 1, rfl, rfl, ?_⟩
          ext ν; rw [graphLikeTDiagram.mem_adjNodes_iff]; fin_cases ν <;> decide
        · refine ⟨2, 1, rfl, rfl, ?_⟩
          ext ν; rw [graphLikeTDiagram.mem_adjNodes_iff]; fin_cases ν <;> decide
        · exact (hnotO ((graphLikeTDiagram.mem_outputSet_iff 3).mpr ⟨0, rfl⟩)).elim
      no_self_loop := fun h w₁ w₂ ν hH hspν hne hpair ha₁ ha₂ ↦ by
        have hHt := (graphLikeTDiagram.isHGate_iff h).mp hH
        fin_cases h
        · cases hHt
        · have hp : ({1, 2} : Finset (Fin 4)) = {w₁, w₂} := hAdj1.symm.trans hpair
          have h1 : w₁ = 1 ∨ w₁ = 2 := by
            have hm : w₁ ∈ ({w₁, w₂} : Finset (Fin 4)) := Finset.mem_insert_self _ _
            rw [← hp, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
          have h2 : w₂ = 1 ∨ w₂ = 2 := by
            have hm : w₂ ∈ ({w₁, w₂} : Finset (Fin 4)) := by simp
            rw [← hp, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hne rfl
          · fin_cases ν
            · simp at ha₂
            · rcases (graphLikeTDiagram.isSpider_iff _).mp hspν with h | h <;> cases h
            · simp at ha₁
          · fin_cases ν
            · simp at ha₁
            · rcases (graphLikeTDiagram.isSpider_iff _).mp hspν with h | h <;> cases h
            · simp at ha₂
          · exact hne rfl
        · cases hHt
      no_parallel_H := fun h₁ h₂ _ _ _ _ _ _ hH₁ hH₂ _ _ _ _ _ _ _ _ _ _ ↦ by
        have hHt₁ := (graphLikeTDiagram.isHGate_iff h₁).mp hH₁
        have hHt₂ := (graphLikeTDiagram.isHGate_iff h₂).mp hH₂
        fin_cases h₁ <;> fin_cases h₂ <;> simp [graphLikeTDiagram] at hHt₁ hHt₂ ⊢
      input_plain_spider := fun i ↦ by
        have hi : graphLikeTDiagram.inputs i = 0 := rfl
        rw [hi]
        refine ⟨?_, 0, (graphLikeTDiagram.isSpider_iff 0).mpr (.inl rfl), ?_⟩
        · rw [graphLikeTDiagram.mem_outputSet_iff]; rintro ⟨_, h⟩; cases h
        · ext ν; rw [graphLikeTDiagram.mem_adjNodes_iff]; fin_cases ν <;> decide
      output_plain_spider := fun j ↦ by
        have hj : graphLikeTDiagram.outputs j = 3 := rfl
        rw [hj]
        refine ⟨?_, 2, (graphLikeTDiagram.isSpider_iff 2).mpr (.inl rfl), ?_⟩
        · rw [graphLikeTDiagram.mem_inputSet_iff]; rintro ⟨_, h⟩; cases h
        · ext ν; rw [graphLikeTDiagram.mem_adjNodes_iff]; fin_cases ν <;> decide
      spider_at_most_one_input := fun _ i₁ i₂ _ _ _ ↦ Subsingleton.elim i₁ i₂
      spider_at_most_one_output := fun _ j₁ j₂ _ _ _ ↦ Subsingleton.elim j₁ j₂ }
  let u0 : graphLikeTDiagram.SpiderNode :=
    ⟨0, (graphLikeTDiagram.isSpider_iff 0).mpr (.inl rfl)⟩
  let u2 : graphLikeTDiagram.SpiderNode :=
    ⟨2, (graphLikeTDiagram.isSpider_iff 2).mpr (.inl rfl)⟩
  have hu_cases : ∀ v : graphLikeTDiagram.SpiderNode, v = u0 ∨ v = u2 := fun v ↦ by
    rcases v with ⟨ν, hν⟩
    fin_cases ν
    · exact .inl rfl
    · rcases (graphLikeTDiagram.isSpider_iff 1).mp hν with h | h <;> cases h
    · exact .inr rfl
  have hu0_ne_u2 : u0 ≠ u2 := fun h ↦ by
    have := congrArg Subtype.val h; cases this
  have hadj02 : graphLikeTDiagram.inducedOpenGraph.graph.Adj u0 u2 := by
    rw [graphLikeTDiagram.inducedOpenGraph_adj_iff, graphLikeTDiagram.hConnected_iff]
    exact ⟨hu0_ne_u2, 1, 1, 2, (graphLikeTDiagram.isHGate_iff 1).mpr rfl, by decide, hAdj1,
      Or.inl ⟨rfl, .inr rfl⟩, Or.inr (.inr ⟨rfl, .inl rfl⟩)⟩
  have hPF : ∀ [DecidableRel graphLikeTDiagram.inducedOpenGraph.graph.Adj],
      graphLikeTDiagram.inducedOpenGraph.HasPauliFlowFor graphLikeTDiagram.inducedMeasLabel := by
    intro _
    rw [graphLikeTDiagram.inducedOpenGraph.hasPauliFlowFor_iff]
    refine ⟨fun a b ↦ a = b ∨ (a = u0 ∧ b = u2), fun _ ↦ {u2}, {
      le_refl := fun _ ↦ .inl rfl
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with rfl | ⟨rfl, rfl⟩
        · exact hbc
        · rcases hbc with rfl | ⟨h, _⟩
          · exact .inr ⟨rfl, rfl⟩
          · exact (hu0_ne_u2 h.symm).elim
      le_antisymm := fun a b hab hba ↦ by
        rcases hab with rfl | ⟨rfl, rfl⟩
        · rfl
        · rcases hba with h | ⟨h, _⟩
          · exact h.symm
          · exact (hu0_ne_u2 h.symm).elim
      corr_subset := fun _ _ v hv ↦ by
        rw [Finset.mem_singleton] at hv; subst hv
        rw [OpenGraph.mem_nonInputs_iff, graphLikeTDiagram.mem_inducedOpenGraph_inputs_iff]
        rintro ⟨i, h⟩
        have hi : graphLikeTDiagram.inputs i = 0 := rfl
        rw [hi] at h
        simp [u2] at h
      cond_self := fun u hu P hP ↦ by
        have hu0 : u = u0 := by
          rcases hu_cases u with rfl | rfl
          · rfl
          · exfalso
            apply (OpenGraph.mem_nonOutputs_iff _ _).mp hu
            rw [graphLikeTDiagram.mem_inducedOpenGraph_outputs_iff]
            exact ⟨0, Or.inr (.inr ⟨rfl, .inr rfl⟩)⟩
        subst hu0
        have hμ0 : graphLikeTDiagram.inducedMeasLabel u0 = .XY :=
          (graphLikeTDiagram.inducedMeasLabel_eq_XY_iff u0).mpr not_isCliffordPhase_pi_div_four
        rw [hμ0] at hP
        have hodd :
            u0 ∈ OpenGraph.oddNeighborhood graphLikeTDiagram.inducedOpenGraph.graph {u2} := by
          rw [OpenGraph.mem_oddNeighborhood_iff]
          have hf : ({u2} : Finset graphLikeTDiagram.SpiderNode).filter
              (graphLikeTDiagram.inducedOpenGraph.graph.Adj u0) = {u2} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hadj02⟩⟩
          rw [hf, Finset.card_singleton]; exact odd_one
        cases P with
        | X => rw [OpenGraph.antiCommSet_X]; exact hodd
        | Y =>
          rw [OpenGraph.antiCommSet_Y, Finset.mem_symmDiff]
          exact .inr ⟨hodd, by simp [hu0_ne_u2]⟩
        | Z => simp [mem_Z_iff] at hP
      cond_order := fun u hu v hv _ _ _ ↦ by
        have hu0 : u = u0 := by
          rcases hu_cases u with rfl | rfl
          · rfl
          · exfalso
            apply (OpenGraph.mem_nonOutputs_iff _ _).mp hu
            rw [graphLikeTDiagram.mem_inducedOpenGraph_outputs_iff]
            exact ⟨0, Or.inr (.inr ⟨rfl, .inr rfl⟩)⟩
        have hv0 : v = u0 := by
          rcases hu_cases v with rfl | rfl
          · rfl
          · exfalso
            apply (OpenGraph.mem_nonOutputs_iff _ _).mp hv
            rw [graphLikeTDiagram.mem_inducedOpenGraph_outputs_iff]
            exact ⟨0, Or.inr (.inr ⟨rfl, .inr rfl⟩)⟩
        rw [hu0, hv0]; exact .inl rfl }⟩
  have hnoIsoY : ∀ ν : graphLikeTDiagram.Node, graphLikeTDiagram.IsSpider ν →
      graphLikeTDiagram.adjWires ν = ∅ → ¬ IsOddHalfPiMultiple (graphLikeTDiagram.phase ν) := by
    intro ν hsp hempty
    fin_cases ν <;> dsimp at hsp hempty ⊢
    · rw [hAdj0] at hempty; simp at hempty
    · rcases (graphLikeTDiagram.isSpider_iff 1).mp hsp with h | h <;> cases h
    · rw [hAdj2] at hempty; simp at hempty
  classical
  have hStrong : graphLikeTDiagram.HasStrongZXFlow :=
    (ZXDiagram.graphLike_hasStrongZXFlow_iff_hasPauliFlow hgl hnoIsoY).mpr hPF
  have hnotCl : ¬ graphLikeTDiagram.IsClifford := fun hc ↦
    not_isCliffordPhase_pi_div_four
      ((graphLikeTDiagram.isClifford_iff).mp hc 0
        ((graphLikeTDiagram.isSpider_iff 0).mpr (.inl rfl)))
  have heval_ne : graphLikeTDiagram.eval ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [Matrix.zero_apply, graphLikeTDiagram.eval_apply] at h00
    have hsum : (∑ c : Fin 4 → ZMod 2,
        if (∀ i : Fin 1, c (graphLikeTDiagram.inputs i) = (0 : Fin 1 → ZMod 2) i) ∧
            (∀ j : Fin 1, c (graphLikeTDiagram.outputs j) = (0 : Fin 1 → ZMod 2) j) then
          ∏ ν : Fin 3, graphLikeTDiagram.localAmp ν c else 0) = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [Fintype.sum_eq_single (0 : Fin 4 → ZMod 2)]
      · have hIO : (∀ i : Fin 1, (0 : Fin 4 → ZMod 2) (graphLikeTDiagram.inputs i) =
              (0 : Fin 1 → ZMod 2) i) ∧
            (∀ j : Fin 1, (0 : Fin 4 → ZMod 2) (graphLikeTDiagram.outputs j) =
              (0 : Fin 1 → ZMod 2) j) :=
          ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [ite_eq_left hIO, Fin.prod_univ_three,
          graphLikeTDiagram.localAmp_Z (ν := 0) rfl 0,
          graphLikeTDiagram.localAmp_H_pair (h := 1) rfl (by decide) hAdj1 0,
          graphLikeTDiagram.localAmp_Z (ν := 2) rfl 0]
        have hnot10 : ¬ ∀ w ∈ graphLikeTDiagram.adjWires 0, (0 : Fin 4 → ZMod 2) w = 1 := fun h ↦ by
          have := h 0 (by rw [hAdj0]; simp); cases this
        have hnot12 : ¬ ∀ w ∈ graphLikeTDiagram.adjWires 2, (0 : Fin 4 → ZMod 2) w = 1 := fun h ↦ by
          have := h 2 (by rw [hAdj2]; simp); cases this
        split_ifs with h1 h2
        · simp
        · exact (h2 fun _ _ ↦ rfl).elim
        · exact (h1 fun _ _ ↦ rfl).elim
        · exact (h1 fun _ _ ↦ rfl).elim
      · intro c hne
        split_ifs with hIO
        · have hc0 : c 0 = 0 := hIO.1 0
          have hc3 : c 3 = 0 := hIO.2 0
          by_cases hc1 : c 1 = 0
          · have hc2 : c 2 = 1 := by
              by_contra h2
              have hc20 : c 2 = 0 := (zmod2_cases (c 2)).resolve_right h2
              apply hne; funext w; fin_cases w <;> assumption
            rw [Fin.prod_univ_three, graphLikeTDiagram.localAmp_Z (ν := 2) rfl c]
            have hnot0 : ¬ ∀ w ∈ graphLikeTDiagram.adjWires 2, c w = 0 := fun h ↦ by
              have := h 2 (by rw [hAdj2]; simp); rw [hc2] at this; cases this
            have hnot1 : ¬ ∀ w ∈ graphLikeTDiagram.adjWires 2, c w = 1 := fun h ↦ by
              have := h 3 (by rw [hAdj2]; simp); rw [hc3] at this; cases this
            split_ifs
            simp
          · have hc11 : c 1 = 1 := (zmod2_cases (c 1)).resolve_left hc1
            rw [Fin.prod_univ_three, graphLikeTDiagram.localAmp_Z (ν := 0) rfl c]
            have hnot0 : ¬ ∀ w ∈ graphLikeTDiagram.adjWires 0, c w = 0 := fun h ↦ by
              have := h 1 (by rw [hAdj0]; simp); rw [hc11] at this; cases this
            have hnot1 : ¬ ∀ w ∈ graphLikeTDiagram.adjWires 0, c w = 1 := fun h ↦ by
              have := h 0 (by rw [hAdj0]; simp); rw [hc0] at this; cases this
            split_ifs
            simp
        · rfl
    change (1 : ℂ) * _ = 0 at h00
    rw [one_mul, hsum] at h00
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr two_pos))
    exact inv_ne_zero hsq h00
  exact ⟨hgl, hPF, hStrong, hnotCl, heval_ne⟩

/-- Concrete 1-to-2 Clifford isometry (`Z(0)` copying spider `|0⟩ ↦ |00⟩, |1⟩ ↦ |11⟩`). -/
abbrev copyIsometryDiagram : ZXDiagram.{0} 1 2 where
  Node := PUnit
  Wire := Fin 3
  adj _ _ := True
  nodeType _ := .Z
  phase _ := 0
  inputs := ⟨fun _ ↦ 0, fun i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂⟩
  outputs := ⟨fun j ↦ j.succ, fun _ _ h ↦ Fin.succ_injective _ h⟩
  scalar := 1
  phase_H _ h := nomatch h
  card_adj_H _ h := nomatch h
  wire_endpoints w := by
    fin_cases w <;> simp only [Set.mem_range, Fin.exists_fin_one, Fin.exists_fin_two] <;> decide

/-- **Non-vacuity witness 3**: `copyIsometryDiagram` is a genuine non-unitary `1`-to-`2` Clifford
isometry (`eval ≠ 0`, `IsProportionalIsometry`, `HasFocusedZXFlow`), witnessing Theorem 2.7. -/
theorem witness_clifford_isometry :
    copyIsometryDiagram.IsClifford ∧
    copyIsometryDiagram.IsProportionalIsometry ∧
    copyIsometryDiagram.eval ≠ 0 ∧
    copyIsometryDiagram.HasFocusedZXFlow := by
  have hcl : copyIsometryDiagram.IsClifford :=
    (copyIsometryDiagram.isClifford_iff).mpr fun _ _ ↦ isCliffordPhase_zero
  have hAdj : copyIsometryDiagram.adjWires PUnit.unit = Finset.univ := by
    ext w; rw [copyIsometryDiagram.mem_adjWires_iff]; simp [copyIsometryDiagram]
  let wZ : PauliOp (Fin 3) := PauliOp.ofLocalFactors 0 ![(0, 1), (0, 1), (0, 0)]
  let wX : PauliOp (Fin 3) := PauliOp.ofLocalFactors 0 ![(1, 0), (1, 0), (1, 0)]
  have hwZ_web : copyIsometryDiagram.IsPauliWeb wZ := by
    rw [copyIsometryDiagram.isPauliWeb_iff_conds, copyIsometryDiagram.condH_iff,
      copyIsometryDiagram.condAllOrNothing_iff, copyIsometryDiagram.condParity_iff,
      copyIsometryDiagram.condClifford_iff]
    refine ⟨?_, ?_, ?_, fun _ _ _ ↦ isCliffordPhase_zero⟩
    · intro h _ _ hH; exact nomatch ((copyIsometryDiagram.isHGate_iff h).mp hH)
    · intro _ _
      left; intro e _
      rw [copyIsometryDiagram.hasOppSupport_Z rfl, hasXSupport_iff_ne_zero, not_not]
      fin_cases e <;> simp [wZ]
    · intro _ _
      rw [copyIsometryDiagram.condParityAt_iff]
      refine ⟨fun h ↦ (not_isPiMultiple_and_isOddHalfPiMultiple 0 ⟨isPiMultiple_zero, h⟩).elim,
        fun _ ↦ ?_⟩
      have hf : (copyIsometryDiagram.adjWires PUnit.unit).filter
          (copyIsometryDiagram.hasSameSupport PUnit.unit wZ) = {0, 1} := by
        ext e; simp only [Finset.mem_filter, hAdj, Finset.mem_univ, true_and,
          copyIsometryDiagram.hasSameSupport_Z rfl, hasZSupport_iff_ne_zero,
          Finset.mem_insert, Finset.mem_singleton]
        fin_cases e <;> simp [wZ]
      rw [hf]; decide
  have hwX_web : copyIsometryDiagram.IsPauliWeb wX := by
    rw [copyIsometryDiagram.isPauliWeb_iff_conds, copyIsometryDiagram.condH_iff,
      copyIsometryDiagram.condAllOrNothing_iff, copyIsometryDiagram.condParity_iff,
      copyIsometryDiagram.condClifford_iff]
    refine ⟨?_, ?_, ?_, fun _ _ _ ↦ isCliffordPhase_zero⟩
    · intro h _ _ hH; exact nomatch ((copyIsometryDiagram.isHGate_iff h).mp hH)
    · intro _ _
      right; intro e _
      rw [copyIsometryDiagram.hasOppSupport_Z rfl, hasXSupport_iff_ne_zero]
      fin_cases e <;> simp [wX]
    · intro _ _
      rw [copyIsometryDiagram.condParityAt_iff]
      refine ⟨fun h ↦ (not_isPiMultiple_and_isOddHalfPiMultiple 0 ⟨isPiMultiple_zero, h⟩).elim,
        fun _ ↦ ?_⟩
      have hf : (copyIsometryDiagram.adjWires PUnit.unit).filter
          (copyIsometryDiagram.hasSameSupport PUnit.unit wX) = ∅ := by
        ext e; simp only [Finset.mem_filter, hAdj, Finset.mem_univ, true_and,
          copyIsometryDiagram.hasSameSupport_Z rfl, hasZSupport_iff_ne_zero,
          Finset.notMem_empty, iff_false]
        fin_cases e <;> simp [wX]
      rw [hf]; decide
  have heval_ne : copyIsometryDiagram.eval ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [Matrix.zero_apply, copyIsometryDiagram.eval_apply] at h00
    have hsum : (∑ c : Fin 3 → ZMod 2,
        if (∀ i : Fin 1, c (copyIsometryDiagram.inputs i) = (0 : Fin 1 → ZMod 2) i) ∧
            (∀ j : Fin 2, c (copyIsometryDiagram.outputs j) = (0 : Fin 2 → ZMod 2) j) then
          ∏ ν : PUnit, copyIsometryDiagram.localAmp ν c else 0) = 1 := by
      rw [Fintype.sum_eq_single (0 : Fin 3 → ZMod 2)]
      · have hIO : (∀ i : Fin 1, (0 : Fin 3 → ZMod 2) (copyIsometryDiagram.inputs i) =
              (0 : Fin 1 → ZMod 2) i) ∧
            (∀ j : Fin 2, (0 : Fin 3 → ZMod 2) (copyIsometryDiagram.outputs j) =
              (0 : Fin 2 → ZMod 2) j) :=
          ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [ite_eq_left hIO, Fintype.prod_unique,
          copyIsometryDiagram.localAmp_Z (ν := PUnit.unit) rfl 0]
        simp [hAdj]
      · intro c hne
        split_ifs with hIO
        · exfalso; apply hne; funext w; fin_cases w
          · exact hIO.1 0
          · exact hIO.2 0
          · exact hIO.2 1
        · rfl
    change (1 : ℂ) * _ = 0 at h00
    rw [one_mul, hsum] at h00
    exact one_ne_zero h00
  have hiso : copyIsometryDiagram.IsProportionalIsometry := by
    rw [copyIsometryDiagram.clifford_isProportionalIsometry_iff_logicalPauliWebs hcl heval_ne]
    refine ⟨fun _ ↦ wZ, fun _ ↦ wX, fun i ↦ ⟨hwZ_web, ?_⟩, fun i ↦ ⟨hwX_web, ?_⟩⟩
    · rw [copyIsometryDiagram.isInputZ_iff]
      intro i'; have h : i' = i := Subsingleton.elim i' i; subst h
      have hi : copyIsometryDiagram.inputs i' = 0 := rfl
      rw [hi]; simp [wZ, PauliOp.symplecticVec_apply]
    · rw [copyIsometryDiagram.isInputX_iff]
      intro i'; have h : i' = i := Subsingleton.elim i' i; subst h
      have hi : copyIsometryDiagram.inputs i' = 0 := rfl
      rw [hi]; simp [wX, PauliOp.symplecticVec_apply]
  have hFoc : copyIsometryDiagram.HasFocusedZXFlow := by
    let F : ZXDiagram.ZXFlow copyIsometryDiagram :=
      { le := fun _ _ ↦ True
        le_refl := fun _ _ ↦ trivial
        le_trans := fun _ _ _ _ _ _ _ _ ↦ trivial
        le_antisymm := fun a b _ _ _ _ ↦ Subsingleton.elim a b
        lZ := fun _ ↦ wZ
        lX := fun _ ↦ wX
        flow := fun _ ↦ 1
        lZ_semiweb := fun _ ↦ hwZ_web.isPauliSemiweb
        lZ_input := fun i ↦ (copyIsometryDiagram.isInputZ_iff i wZ).mpr fun i' ↦ by
          have h : i' = i := Subsingleton.elim i' i; subst h
          have hi : copyIsometryDiagram.inputs i' = 0 := rfl
          rw [hi]; simp [wZ, PauliOp.symplecticVec_apply]
        lZ_defects := fun _ ν hd ↦
          (((copyIsometryDiagram.isPauliWeb_iff_semiweb_and_no_defects wZ).mp hwZ_web).2 ν hd).elim
        lX_semiweb := fun _ ↦ hwX_web.isPauliSemiweb
        lX_input := fun i ↦ (copyIsometryDiagram.isInputX_iff i wX).mpr fun i' ↦ by
          have h : i' = i := Subsingleton.elim i' i; subst h
          have hi : copyIsometryDiagram.inputs i' = 0 := rfl
          rw [hi]; simp [wX, PauliOp.symplecticVec_apply]
        lX_defects := fun _ ν hd ↦
          (((copyIsometryDiagram.isPauliWeb_iff_semiweb_and_no_defects wX).mp hwX_web).2 ν hd).elim
        flow_semiweb := fun ν hν ↦
          (((copyIsometryDiagram.isNonCliffordSpider_iff ν).mp hν).2 isCliffordPhase_zero).elim
        flow_noInput := fun ν hν ↦
          (((copyIsometryDiagram.isNonCliffordSpider_iff ν).mp hν).2 isCliffordPhase_zero).elim
        flow_piDefect := fun ν hν ↦
          (((copyIsometryDiagram.isNonCliffordSpider_iff ν).mp hν).2 isCliffordPhase_zero).elim
        flow_defects := fun ν hν ↦
          (((copyIsometryDiagram.isNonCliffordSpider_iff ν).mp hν).2 isCliffordPhase_zero).elim }
    refine (copyIsometryDiagram.hasFocusedZXFlow_iff).mpr ⟨F, (F.isFocused_iff).mpr
      ⟨fun _ ν hsp ↦ ((copyIsometryDiagram.condParity_iff wZ).mp
          ((copyIsometryDiagram.isPauliWeb_iff_conds wZ).mp hwZ_web).2.2.1) ν hsp,
       fun _ ν hsp ↦ ((copyIsometryDiagram.condParity_iff wX).mp
          ((copyIsometryDiagram.isPauliWeb_iff_conds wX).mp hwX_web).2.2.1) ν hsp,
       fun ν hν ↦
         (((copyIsometryDiagram.isNonCliffordSpider_iff ν).mp hν).2 isCliffordPhase_zero).elim⟩⟩
  exact ⟨hcl, hiso, heval_ne, hFoc⟩

end ConcreteWitnesses

end Papers.arxiv_2603_09580
