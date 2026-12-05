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

public import Papers.arxiv_2603_09580.ZXFlow

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Tauto

/-!
# Equivalence of Strong ZX-Flow and Pauli Flow on Graph-Like Diagrams

This module formalizes **Lemma 4.10 (`lem:strong-zxflow-iff-pauli-flow`)** from Section 4.2 and
Appendix E (`app:pauli-flow-equiv`) of Aleks Kissinger and John van de Wetering, *"ZX-Flow: A
Flexible Criterion for Deterministic Computation with ZX-Diagrams"* (`arXiv:2603.09580`):

- **Forward direction (unconditional)**: every graph-like ZX-diagram with strong ZX-flow induces a
  labelled open graph with Pauli flow (`ZXDiagram.graphLike_hasPauliFlow_of_hasStrongZXFlow`).
- **Backward direction (sharp guard)**: every graph-like ZX-diagram with no isolated 0-legged
  `Z(±π/2)` spider whose induced labelled open graph has Pauli flow admits strong ZX-flow
  (`ZXDiagram.graphLike_hasStrongZXFlow_of_hasPauliFlow`,
  `ZXDiagram.graphLike_hasStrongZXFlow_iff_hasPauliFlow`).
- **Sharpness counterexample**: a single isolated 0-legged `Z(π/2)` spider is graph-like and its
  induced open graph admits Pauli flow (`μ(∗) = Y`, `c(∗) = {∗}`), yet it admits no strong ZX-flow
  (`graphLike_isolatedY_counterexample`).

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Lemma 4.10 and Appendix E.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

universe u

namespace ZXDiagram

variable {n m : ℕ}

/-- In a graph-like diagram, each wire is adjacent to at most one spider. -/
private theorem graphLike_spider_unique_on_wire {D : ZXDiagram.{u} n m} (hgl : D.IsGraphLike)
    {e : D.Wire} {u v : D.SpiderNode} (hu : D.adj u.1 e) (hv : D.adj v.1 e) : u = v := by
  apply Subtype.ext
  by_cases hI : e ∈ D.inputSet
  · obtain ⟨i, rfl⟩ := (D.mem_inputSet_iff e).mp hI
    obtain ⟨_, ν, _, hnodes⟩ := hgl.input_plain_spider i
    have h1 := (D.mem_adjNodes_iff _ _).mpr hu
    have h2 := (D.mem_adjNodes_iff _ _).mpr hv
    rw [hnodes, Finset.mem_singleton] at h1 h2
    exact h1.trans h2.symm
  · by_cases hO : e ∈ D.outputSet
    · obtain ⟨j, rfl⟩ := (D.mem_outputSet_iff e).mp hO
      obtain ⟨_, ν, _, hnodes⟩ := hgl.output_plain_spider j
      have h1 := (D.mem_adjNodes_iff _ _).mpr hu
      have h2 := (D.mem_adjNodes_iff _ _).mpr hv
      rw [hnodes, Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm
    · obtain ⟨ν, h, _, hh, hnodes⟩ := hgl.internal_Z_H e hI hO
      have h1 := (D.mem_adjNodes_iff _ _).mpr hu
      have h2 := (D.mem_adjNodes_iff _ _).mpr hv
      rw [hnodes, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1' | h1'
      · rcases h2 with h2' | h2'
        · exact h1'.trans h2'.symm
        · exact (D.not_isSpider_and_isHGate v.1 ⟨v.2, (D.isHGate_iff v.1).mpr (h2' ▸ hh)⟩).elim
      · exact (D.not_isSpider_and_isHGate u.1 ⟨u.2, (D.isHGate_iff u.1).mpr (h1' ▸ hh)⟩).elim

/-- In a graph-like diagram, no `H`-gate is adjacent to an input or output wire. -/
private theorem graphLike_not_adj_H_boundary {D : ZXDiagram.{u} n m} (hgl : D.IsGraphLike)
    {h : D.Node} (hh : D.IsHGate h) {e : D.Wire} (hadj : D.adj h e) :
    e ∉ D.inputSet ∧ e ∉ D.outputSet := by
  constructor
  · intro hI
    obtain ⟨i, rfl⟩ := (D.mem_inputSet_iff e).mp hI
    obtain ⟨_, ν, hsp, hnodes⟩ := hgl.input_plain_spider i
    have hm := (D.mem_adjNodes_iff _ _).mpr hadj
    rw [hnodes, Finset.mem_singleton] at hm
    subst hm
    exact D.not_isSpider_and_isHGate _ ⟨hsp, hh⟩
  · intro hO
    obtain ⟨j, rfl⟩ := (D.mem_outputSet_iff e).mp hO
    obtain ⟨_, ν, hsp, hnodes⟩ := hgl.output_plain_spider j
    have hm := (D.mem_adjNodes_iff _ _).mpr hadj
    rw [hnodes, Finset.mem_singleton] at hm
    subst hm
    exact D.not_isSpider_and_isHGate _ ⟨hsp, hh⟩

/-- Core graph-like counting identity: for a non-output spider `v` and any Pauli semiweb `w` with
no input support, the number of `Z`-coloured wires adjacent to `v` equals the number of neighbours
of `v` in `G_D` lying in `S = {x | ∃ e ∈ adjWires x, hasXSupport w e}`. -/
private theorem graphLike_card_sameSupport_eq_card_adj_filter {D : ZXDiagram.{u} n m}
    (hgl : D.IsGraphLike) [DecidableRel D.inducedOpenGraph.graph.Adj]
    {w : PauliOp D.Wire} (hsw : D.IsPauliSemiweb w) (hnoI : D.noInputSupport w)
    {v : D.SpiderNode} (hv_nonO : v ∈ D.inducedOpenGraph.nonOutputs) :
    ((D.adjWires v.1).filter (D.hasSameSupport v.1 w)).card =
      ((Finset.univ.filter fun x : D.SpiderNode ↦
          ∃ e ∈ D.adjWires x.1, hasXSupport w e).filter
        (D.inducedOpenGraph.graph.Adj v)).card := by
  classical
  have hZ : D.nodeType v.1 = .Z := hgl.spiders_Z v.1 v.2
  have hv_noO : ∀ j : Fin m, ¬ D.adj v.1 (D.outputs j) := by
    rw [OpenGraph.mem_nonOutputs_iff, D.mem_inducedOpenGraph_outputs_iff] at hv_nonO
    push Not at hv_nonO; exact hv_nonO
  have hHcond := (D.condH_iff w).mp ((D.isPauliSemiweb_iff_conds w).mp hsw).1
  have hAON := (D.condAllOrNothing_iff w).mp ((D.isPauliSemiweb_iff_conds w).mp hsw).2
  have hint : ∀ e ∈ (D.adjWires v.1).filter (D.hasSameSupport v.1 w),
      ∃ (x : D.SpiderNode) (h : D.Node) (e' : D.Wire),
        D.IsHGate h ∧ e ≠ e' ∧ D.adjWires h = {e, e'} ∧ D.adj x.1 e' ∧
        D.HConnected v x ∧ hasXSupport w e' := by
    intro e he
    obtain ⟨hev, hsame⟩ := Finset.mem_filter.mp he
    rw [D.hasSameSupport_Z hZ] at hsame
    have he_notI : e ∉ D.inputSet := by
      intro hI
      obtain ⟨i, rfl⟩ := (D.mem_inputSet_iff e).mp hI
      have hi := congrArg Prod.snd ((D.noInputSupport_iff w).mp hnoI i)
      rw [PauliOp.symplecticVec_apply] at hi
      exact (hasZSupport_iff_ne_zero w _).mp hsame hi
    have he_notO : e ∉ D.outputSet := by
      intro hO
      obtain ⟨j, rfl⟩ := (D.mem_outputSet_iff e).mp hO
      exact hv_noO j ((D.mem_adjWires_iff v.1 _).mp hev)
    obtain ⟨ν, h, _, hhH, hnodes⟩ := hgl.internal_Z_H e he_notI he_notO
    have hh : D.IsHGate h := (D.isHGate_iff h).mpr hhH
    have hhe : D.adj h e := (D.mem_adjNodes_iff e h).mp (by rw [hnodes]; simp)
    obtain ⟨w₁, w₂, hne12, hpair⟩ := D.exists_pair_adj_H hh
    have hmem : e ∈ ({w₁, w₂} : Finset D.Wire) := by
      rw [← hpair]; exact (D.mem_adjWires_iff h e).mpr hhe
    obtain ⟨e', hnee', hpair'⟩ : ∃ e', e ≠ e' ∧ D.adjWires h = {e, e'} := by
      rcases Finset.mem_insert.mp hmem with rfl | h2
      · exact ⟨w₂, hne12, hpair⟩
      · have h2' := Finset.mem_singleton.mp h2; subst h2'
        exact ⟨w₁, hne12.symm, by rw [hpair, Finset.pair_comm]⟩
    have hhe' : D.adj h e' := (D.mem_adjWires_iff h e').mp (by rw [hpair']; simp)
    have ⟨he'_notI, he'_notO⟩ := graphLike_not_adj_H_boundary hgl hh hhe'
    obtain ⟨x0, _, hx0Z, _, hnodes'⟩ := hgl.internal_Z_H e' he'_notI he'_notO
    let x : D.SpiderNode := ⟨x0, (D.isSpider_iff x0).mpr (.inl hx0Z)⟩
    have hxe' : D.adj x.1 e' := (D.mem_adjNodes_iff e' x0).mp (by rw [hnodes']; simp)
    have hne_vx : v ≠ x := fun hEq ↦ by
      have : D.adj v.1 e' := by rw [hEq]; exact hxe'
      exact hgl.no_self_loop h e e' v.1 hh v.2 hnee' hpair' ((D.mem_adjWires_iff v.1 e).mp hev) this
    have hconn : D.HConnected v x :=
      (D.hConnected_iff v x).mpr
        ⟨hne_vx, h, e, e', hh, hnee', hpair', (D.mem_adjWires_iff v.1 e).mp hev, hxe'⟩
    have hEq := hHcond h e e' hh hnee' hpair'
    have hxsup : hasXSupport w e' := by
      rw [hasXSupport_iff_ne_zero, ← hEq.2]
      exact (hasZSupport_iff_ne_zero w e).mp hsame
    exact ⟨x, h, e', hh, hnee', hpair', hxe', hconn, hxsup⟩
  refine Finset.card_bij
    (fun e (he : e ∈ (D.adjWires v.1).filter (D.hasSameSupport v.1 w)) ↦
      Classical.choose (hint e he))
    ?_ ?_ ?_
  · intro e he
    obtain ⟨h, e', _, _, _, hxe', hconn, hxsup⟩ := Classical.choose_spec (hint e he)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨e', (D.mem_adjWires_iff _ e').mpr hxe', hxsup⟩,
      (D.inducedOpenGraph_adj_iff v _).mpr hconn⟩
  · intro e₁ he₁ e₂ he₂ hEq
    obtain ⟨h₁, e₁', hh₁, hne₁, hpair₁, hx₁', _, _⟩ := Classical.choose_spec (hint e₁ he₁)
    obtain ⟨h₂, e₂', hh₂, hne₂, hpair₂, hx₂', _, _⟩ := Classical.choose_spec (hint e₂ he₂)
    rw [← hEq] at hx₂'
    have hheq : h₁ = h₂ := hgl.no_parallel_H h₁ h₂ e₁ e₁' e₂ e₂' v.1
      (Classical.choose (hint e₁ he₁)).1 hh₁ hh₂ hne₁ hpair₁ hne₂ hpair₂
      ((D.mem_adjWires_iff v.1 e₁).mp (Finset.mem_filter.mp he₁).1) hx₁'
      ((D.mem_adjWires_iff v.1 e₂).mp (Finset.mem_filter.mp he₂).1) hx₂'
      v.2 (Classical.choose (hint e₁ he₁)).2
    subst hheq
    have hmem : e₂ ∈ ({e₁, e₁'} : Finset D.Wire) := by rw [← hpair₁, hpair₂]; simp
    rcases Finset.mem_insert.mp hmem with rfl | h2'
    · rfl
    · have he2' := Finset.mem_singleton.mp h2'; subst he2'
      exact (hgl.no_self_loop h₁ e₁ e₂ v.1 hh₁ v.2 hne₁ hpair₁
        ((D.mem_adjWires_iff v.1 e₁).mp (Finset.mem_filter.mp he₁).1)
        ((D.mem_adjWires_iff v.1 e₂).mp (Finset.mem_filter.mp he₂).1)).elim
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨e₀, he₀, hx₀⟩, hadjvx⟩ := hx
    obtain ⟨_, h, e, e', hh, hnee', hpair, hve, hxe'⟩ :=
      (D.hConnected_iff v x).mp ((D.inducedOpenGraph_adj_iff v x).mp hadjvx)
    have hxZ : D.nodeType x.1 = .Z := hgl.spiders_Z x.1 x.2
    have hxe'_sup : hasXSupport w e' := by
      rcases hAON x.1 x.2 with hno | hfull
      · exact (hno e₀ he₀ ((D.hasOppSupport_Z hxZ w e₀).mpr hx₀)).elim
      · exact (D.hasOppSupport_Z hxZ w e').mp (hfull e' ((D.mem_adjWires_iff x.1 e').mpr hxe'))
    have hEq := hHcond h e e' hh hnee' hpair
    have he_mem : e ∈ (D.adjWires v.1).filter (D.hasSameSupport v.1 w) := by
      refine Finset.mem_filter.mpr ⟨(D.mem_adjWires_iff v.1 e).mpr hve, ?_⟩
      rw [D.hasSameSupport_Z hZ, hasZSupport_iff_ne_zero, hEq.2]
      exact (hasXSupport_iff_ne_zero w e').mp hxe'_sup
    refine ⟨e, he_mem, ?_⟩
    obtain ⟨h', e'', hh', hne'', hpair', hx'', _, _⟩ := Classical.choose_spec (hint e he_mem)
    have hheq : h' = h := (D.noAdjacentH_iff).mp hgl.noAdjacentH e h' h hh' hh
      ((D.mem_adjWires_iff h' e).mp (by rw [hpair']; simp))
      ((D.mem_adjWires_iff h e).mp (by rw [hpair]; simp))
    subst hheq
    have hmem : e'' ∈ ({e, e'} : Finset D.Wire) := by rw [← hpair, hpair']; simp
    rcases Finset.mem_insert.mp hmem with hEq' | h2'
    · exact (hne'' hEq'.symm).elim
    · have he'' := Finset.mem_singleton.mp h2'; subst he''
      exact graphLike_spider_unique_on_wire hgl hx'' hxe'

private theorem inducedMeasLabel_not_mem_Z {D : ZXDiagram.{u} n m} (u : D.SpiderNode) :
    MeasPlane.Z ∉ D.inducedMeasLabel u := by
  intro hZ
  rcases (mem_Z_iff _).mp hZ with hμ | hμ | hμ <;>
  · by_cases hcl : IsCliffordPhase (D.phase u.1)
    · rcases (isCliffordPhase_iff _).mp hcl with h1 | h2
      · rw [(D.inducedMeasLabel_eq_X_iff u).mpr h1] at hμ; nomatch hμ
      · rw [(D.inducedMeasLabel_eq_Y_iff u).mpr h2] at hμ; nomatch hμ
    · rw [(D.inducedMeasLabel_eq_XY_iff u).mpr hcl] at hμ; nomatch hμ

private theorem inducedMeasLabel_not_oddHalfPi_of_mem_X {D : ZXDiagram.{u} n m} (u : D.SpiderNode)
    (hX : MeasPlane.X ∈ D.inducedMeasLabel u) : ¬ IsOddHalfPiMultiple (D.phase u.1) := by
  intro ho
  rw [(D.inducedMeasLabel_eq_Y_iff u).mpr ho] at hX
  simp [mem_X_iff] at hX

private theorem inducedMeasLabel_not_pi_of_mem_Y {D : ZXDiagram.{u} n m} (u : D.SpiderNode)
    (hY : MeasPlane.Y ∈ D.inducedMeasLabel u) : ¬ IsPiMultiple (D.phase u.1) := by
  intro hp
  rw [(D.inducedMeasLabel_eq_X_iff u).mpr hp] at hY
  simp [mem_Y_iff] at hY

/-- **Lemma 4.10 (`lem:strong-zxflow-iff-pauli-flow`, forward direction, unconditional)**:
if a graph-like ZX-diagram has strong ZX-flow, then its induced labelled open graph has Pauli
flow. -/
theorem graphLike_hasPauliFlow_of_hasStrongZXFlow {D : ZXDiagram.{u} n m} (hgl : D.IsGraphLike)
    [DecidableRel D.inducedOpenGraph.graph.Adj] (hF : D.HasStrongZXFlow) :
    D.inducedOpenGraph.HasPauliFlowFor D.inducedMeasLabel := by
  classical
  rw [D.inducedOpenGraph.hasPauliFlowFor_iff]
  obtain ⟨F⟩ := (D.hasStrongZXFlow_iff).mp hF
  let le : D.SpiderNode → D.SpiderNode → Prop := fun u v ↦ F.le u.1 v.1
  let c : D.SpiderNode → Finset D.SpiderNode := fun u ↦
    Finset.univ.filter fun v : D.SpiderNode ↦ ∃ e ∈ D.adjWires v.1, hasXSupport (F.flow u.1) e
  have hodd_iff : ∀ u v : D.SpiderNode, v ∈ D.inducedOpenGraph.nonOutputs →
      (v ∈ OpenGraph.oddNeighborhood D.inducedOpenGraph.graph (c u) ↔
        Odd ((D.adjWires v.1).filter (D.hasSameSupport v.1 (F.flow u.1))).card) := by
    intro u v hv_nonO
    rw [OpenGraph.mem_oddNeighborhood_iff,
      graphLike_card_sameSupport_eq_card_adj_filter hgl (F.flow_semiweb u.1 u.2)
        (F.flow_noInput u.1 u.2) hv_nonO]
  have hmem_c_iff : ∀ u v : D.SpiderNode,
      v ∈ c u ↔ ∃ e ∈ D.adjWires v.1, D.hasOppSupport v.1 (F.flow u.1) e := by
    intro u v
    have hZ := hgl.spiders_Z v.1 v.2
    simp only [c, Finset.mem_filter, Finset.mem_univ, true_and, D.hasOppSupport_Z hZ]
  refine ⟨le, c, {
    le_refl := fun u ↦ F.le_refl u.1 u.2
    le_trans := fun a b d ↦ F.le_trans a.1 b.1 d.1 a.2 b.2 d.2
    le_antisymm := fun a b h1 h2 ↦ Subtype.ext (F.le_antisymm a.1 b.1 a.2 b.2 h1 h2)
    corr_subset := fun u _ v hv ↦ by
      rw [OpenGraph.mem_nonInputs_iff, D.mem_inducedOpenGraph_inputs_iff]
      rintro ⟨i, hadj⟩
      obtain ⟨e, he, hopp⟩ := (hmem_c_iff u v).mp hv
      have hfull := fullOpp_of_exists_opp_of_semiweb (F.flow_semiweb u.1 u.2) v.2 he hopp
      have hx := (D.hasOppSupport_Z (hgl.spiders_Z v.1 v.2) _ _).mp
        (hfull (D.inputs i) ((D.mem_adjWires_iff v.1 _).mpr hadj))
      have hi := congrArg Prod.fst ((D.noInputSupport_iff _).mp (F.flow_noInput u.1 u.2) i)
      rw [PauliOp.symplecticVec_apply] at hi
      exact (hasXSupport_iff_ne_zero _ _).mp hx hi
    cond_self := fun u hu P hP ↦ by
      have hpi := (D.hasPiDefect_iff_of_semiweb (F.flow_semiweb u.1 u.2) u.2).mp
        (F.flow_piDefect u.1 u.2)
      cases P with
      | X =>
        rw [OpenGraph.antiCommSet_X, hodd_iff u u hu]
        have hnotOdd := inducedMeasLabel_not_oddHalfPi_of_mem_X u hP
        have hnotEv : ¬ Even ((D.adjWires u.1).filter
            (D.hasSameSupport u.1 (F.flow u.1))).card := by
          intro hev; apply hpi.2.1; rw [D.condParityAt_iff]
          exact ⟨fun h ↦ (hnotOdd h).elim, fun _ ↦ hev⟩
        exact Nat.not_even_iff_odd.mp hnotEv
      | Y =>
        rw [OpenGraph.antiCommSet_Y, Finset.mem_symmDiff, hodd_iff u u hu, hmem_c_iff u u]
        by_cases hodd : IsOddHalfPiMultiple (D.phase u.1)
        · have hnotIff : ¬ (Even ((D.adjWires u.1).filter
              (D.hasSameSupport u.1 (F.flow u.1))).card ↔
              (∀ e ∈ D.adjWires u.1, ¬ D.hasOppSupport u.1 (F.flow u.1) e)) := by
            intro hiff; apply hpi.2.1; rw [D.condParityAt_iff]
            exact ⟨fun _ ↦ hiff, fun h ↦ (h hodd).elim⟩
          by_cases hev : Even ((D.adjWires u.1).filter
              (D.hasSameSupport u.1 (F.flow u.1))).card
          · left
            refine ⟨?_, Nat.not_odd_iff_even.mpr hev⟩
            by_contra hno; push Not at hno
            exact hnotIff ⟨fun _ ↦ hno, fun _ ↦ hev⟩
          · right
            refine ⟨Nat.not_even_iff_odd.mp hev, ?_⟩
            intro hex
            exact hnotIff ⟨fun h ↦ (hev h).elim, fun hno ↦ by
              obtain ⟨e, he, hopp⟩ := hex; exact (hno e he hopp).elim⟩
        · have hnotCl : ¬ IsCliffordPhase (D.phase u.1) := by
            rw [isCliffordPhase_iff, not_or]
            exact ⟨inducedMeasLabel_not_pi_of_mem_Y u hP, hodd⟩
          have hnoOpp := hpi.2.2.resolve_left hnotCl
          have hnotEv : ¬ Even ((D.adjWires u.1).filter
              (D.hasSameSupport u.1 (F.flow u.1))).card := by
            intro hev; apply hpi.2.1; rw [D.condParityAt_iff]
            exact ⟨fun h ↦ (hodd h).elim, fun _ ↦ hev⟩
          right
          exact ⟨Nat.not_even_iff_odd.mp hnotEv, fun ⟨e, he, hopp⟩ ↦ hnoOpp e he hopp⟩
      | Z => exact (inducedMeasLabel_not_mem_Z u hP).elim
    cond_order := fun u _ v hv P hP hvA ↦ by
      have hdef : D.HasDefect (F.flow u.1) v.1 := by
        cases P with
        | X =>
          rw [OpenGraph.antiCommSet_X, hodd_iff u v hv] at hvA
          have hnotOdd := inducedMeasLabel_not_oddHalfPi_of_mem_X v hP
          apply hasDefect_of_not_condParityAt (F.flow_semiweb u.1 u.2) v.2
          intro hpar
          exact Nat.not_even_iff_odd.mpr hvA (((D.condParityAt_iff _ _).mp hpar).2 hnotOdd)
        | Y =>
          rw [OpenGraph.antiCommSet_Y, Finset.mem_symmDiff, hodd_iff u v hv, hmem_c_iff u v] at hvA
          by_cases hodd : IsOddHalfPiMultiple (D.phase v.1)
          · apply hasDefect_of_not_condParityAt (F.flow_semiweb u.1 u.2) v.2
            intro hpar
            have hiff := ((D.condParityAt_iff _ _).mp hpar).1 hodd
            rcases hvA with ⟨⟨e, he, hopp⟩, hnotOdd⟩ | ⟨hOdd, hnotEx⟩
            · exact hiff.mp (Nat.not_odd_iff_even.mp hnotOdd) e he hopp
            · push Not at hnotEx
              exact Nat.not_even_iff_odd.mpr hOdd (hiff.mpr hnotEx)
          · have hnotCl : ¬ IsCliffordPhase (D.phase v.1) := by
              rw [isCliffordPhase_iff, not_or]
              exact ⟨inducedMeasLabel_not_pi_of_mem_Y v hP, hodd⟩
            rcases hvA with ⟨⟨e, he, hopp⟩, _⟩ | ⟨hOdd, _⟩
            · have hfull := fullOpp_of_exists_opp_of_semiweb (F.flow_semiweb u.1 u.2) v.2 he hopp
              exact (D.hasDefect_iff_of_semiweb (F.flow_semiweb u.1 u.2) v.2).mpr
                ⟨⟨e, he⟩, .inr ⟨hfull, hnotCl⟩⟩
            · apply hasDefect_of_not_condParityAt (F.flow_semiweb u.1 u.2) v.2
              intro hpar
              exact Nat.not_even_iff_odd.mpr hOdd (((D.condParityAt_iff _ _).mp hpar).2 hodd)
        | Z => exact (inducedMeasLabel_not_mem_Z v hP).elim
      exact (F.flow_defects u.1 u.2 v.1 hdef).2
  }⟩

/-- **Lemma 4.10 (`lem:strong-zxflow-iff-pauli-flow`, backward direction under sharp guard)**:
if a graph-like ZX-diagram has no isolated 0-legged spider with odd half-`π` phase and its induced
labelled open graph has Pauli flow, then `D` has strong ZX-flow. -/
theorem graphLike_hasStrongZXFlow_of_hasPauliFlow {D : ZXDiagram.{u} n m} (hgl : D.IsGraphLike)
    [DecidableRel D.inducedOpenGraph.graph.Adj]
    (hnoIsoY : ∀ ν, D.IsSpider ν → D.adjWires ν = ∅ → ¬ IsOddHalfPiMultiple (D.phase ν))
    (hpf : D.inducedOpenGraph.HasPauliFlowFor D.inducedMeasLabel) :
    D.HasStrongZXFlow := by
  classical
  rw [D.inducedOpenGraph.hasPauliFlowFor_iff] at hpf
  obtain ⟨le', c, hPF⟩ := hpf
  let leSp : D.SpiderNode → D.SpiderNode → Prop := fun u v ↦
    (u ∈ D.inducedOpenGraph.nonOutputs ∧ v ∈ D.inducedOpenGraph.nonOutputs ∧ le' u v) ∨
    (u ∈ D.inducedOpenGraph.nonOutputs ∧ v ∈ D.inducedOpenGraph.outputs) ∨
    (u ∈ D.inducedOpenGraph.outputs ∧ v ∈ D.inducedOpenGraph.outputs ∧ u = v)
  let le : D.Node → D.Node → Prop := fun a b ↦
    ∃ (ha : D.IsSpider a) (hb : D.IsSpider b), leSp ⟨a, ha⟩ ⟨b, hb⟩
  let prodBasic : Finset D.SpiderNode → PauliOp D.Wire := fun S ↦
    (S.toList.map fun v : D.SpiderNode ↦ D.basicSemiweb v.1).prod
  have hprodBasic_sw : ∀ S, D.IsPauliSemiweb (prodBasic S) := fun S ↦
    list_prod_isPauliSemiweb _ _ fun v _ ↦ D.basicSemiweb_isPauliSemiweb v.1
  have hprodBasic_xVec : ∀ (S : Finset D.SpiderNode) (v : D.SpiderNode) (e : D.Wire),
      e ∈ D.adjWires v.1 → (prodBasic S).xVec e = if v ∈ S then 1 else 0 := by
    intro S v e he
    have hlist : ∀ L : List D.SpiderNode, (L.map fun x ↦ D.basicSemiweb x.1).prod.xVec e =
        (L.map fun x ↦ (D.basicSemiweb x.1).xVec e).sum := by
      intro L; induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons, PauliOp.xVec_mul, Pi.add_apply, List.sum_cons,
          ih]
    rw [hlist]
    have hsum : (S.toList.map fun x : D.SpiderNode ↦ (D.basicSemiweb x.1).xVec e).sum =
        ∑ x ∈ S, (D.basicSemiweb x.1).xVec e := by
      rw [← List.sum_toFinset _ (Finset.nodup_toList S)]
      congr 1; ext x; simp
    rw [hsum]
    have hterm : ∀ x ∈ S, (D.basicSemiweb x.1).xVec e = if x = v then 1 else 0 := by
      intro x _
      have hb := D.basicSemiweb_graphLike_hasBit_iff hgl x.2 (e, true)
      rw [hasBit_true_iff] at hb
      simp only [Bool.true_eq_false, false_and, or_false, true_and] at hb
      by_cases hEq : x = v
      · subst hEq; simp [hb.mpr he]
      · simp only [hEq, ↓reduceIte]
        by_contra hne0
        have h1 : (D.basicSemiweb x.1).xVec e = 1 := (zmod2_cases _).resolve_left hne0
        have hex : e ∈ D.adjWires x.1 := hb.mp h1
        exact hEq (graphLike_spider_unique_on_wire hgl
          ((D.mem_adjWires_iff x.1 e).mp hex) ((D.mem_adjWires_iff v.1 e).mp he))
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S v (fun _ ↦ (1 : ZMod 2))]
  have hprodBasic_zVec_boundary : ∀ (S : Finset D.SpiderNode) (e : D.Wire),
      (e ∈ D.inputSet ∨ e ∈ D.outputSet) → (prodBasic S).zVec e = 0 := by
    intro S e hbd
    have hlist : ∀ L : List D.SpiderNode, (L.map fun x ↦ D.basicSemiweb x.1).prod.zVec e =
        (L.map fun x ↦ (D.basicSemiweb x.1).zVec e).sum := by
      intro L; induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons, PauliOp.zVec_mul, Pi.add_apply, List.sum_cons,
          ih]
    rw [hlist]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    by_contra hne0
    have h1 : (D.basicSemiweb x.1).zVec e = 1 := (zmod2_cases _).resolve_left hne0
    have hb := (D.basicSemiweb_graphLike_hasBit_iff hgl x.2 (e, false)).mp
      ((hasBit_false_iff _ _).mpr h1)
    simp only [Bool.false_eq_true, false_and, false_or, true_and] at hb
    obtain ⟨h, _, hh, _, _, hpair⟩ := hb
    have hhe : D.adj h e := (D.mem_adjWires_iff h e).mp (by rw [hpair]; simp)
    have ⟨hnotI, hnotO⟩ := graphLike_not_adj_H_boundary hgl hh hhe
    rcases hbd with hI | hO
    · exact hnotI hI
    · exact hnotO hO
  let lZ : Fin n → PauliOp D.Wire := fun i ↦ PauliOp.pauliZ (Function.update 0 (D.inputs i) 1)
  let lX : Fin n → PauliOp D.Wire := fun i ↦
    D.basicSemiweb (Classical.choose (hgl.input_plain_spider i).2)
  have hlZ_sw : ∀ i, D.IsPauliSemiweb (lZ i) := fun i ↦ by
    rw [D.isPauliSemiweb_iff_conds, D.condH_iff, D.condAllOrNothing_iff]
    refine ⟨fun h w₁ w₂ hh _ hpair ↦ ?_, fun ν hsp ↦ .inl fun e _ ↦ ?_⟩
    · have h1 : w₁ ≠ D.inputs i := fun hEq ↦
        (graphLike_not_adj_H_boundary hgl hh
          ((D.mem_adjWires_iff h w₁).mp (by rw [hpair]; simp))).1
          (by rw [hEq]; exact (D.mem_inputSet_iff _).mpr ⟨i, rfl⟩)
      have h2 : w₂ ≠ D.inputs i := fun hEq ↦
        (graphLike_not_adj_H_boundary hgl hh
          ((D.mem_adjWires_iff h w₂).mp (by rw [hpair]; simp))).1
          (by rw [hEq]; exact (D.mem_inputSet_iff _).mpr ⟨i, rfl⟩)
      simp [lZ, h1, h2]
    · rw [D.hasOppSupport_Z (hgl.spiders_Z ν hsp), hasXSupport_iff_ne_zero]; simp [lZ]
  have hlZ_in : ∀ i, D.isInputZ i (lZ i) := fun i ↦ (D.isInputZ_iff i _).mpr fun i' ↦ by
    rw [PauliOp.symplecticVec_apply]
    by_cases hEq : i' = i
    · subst hEq; simp [lZ]
    · have hne : D.inputs i' ≠ D.inputs i := fun h ↦ hEq (D.inputs.injective h)
      simp [lZ, hEq, hne]
  have hlX_sw : ∀ i, D.IsPauliSemiweb (lX i) := fun i ↦ D.basicSemiweb_isPauliSemiweb _
  have hlX_in : ∀ i, D.isInputX i (lX i) := fun i ↦ (D.isInputX_iff i _).mpr fun i' ↦ by
    set νi := Classical.choose (hgl.input_plain_spider i).2
    have hspec := Classical.choose_spec (hgl.input_plain_spider i).2
    have hνi_sp : D.IsSpider νi := hspec.1
    have hadj_i : D.adj νi (D.inputs i) :=
      (D.mem_adjNodes_iff _ _).mp (by rw [hspec.2]; exact Finset.mem_singleton_self νi)
    have hz0 : (lX i).zVec (D.inputs i') = 0 := by
      by_contra hne0
      have h1 : (lX i).zVec (D.inputs i') = 1 := (zmod2_cases _).resolve_left hne0
      have hb := (D.basicSemiweb_graphLike_hasBit_iff hgl hνi_sp (D.inputs i', false)).mp
        ((hasBit_false_iff _ _).mpr h1)
      simp only [Bool.false_eq_true, false_and, false_or, true_and] at hb
      obtain ⟨h, _, hh, _, _, hpair⟩ := hb
      exact (graphLike_not_adj_H_boundary hgl hh
        ((D.mem_adjWires_iff h _).mp (by rw [hpair]; simp))).1
        ((D.mem_inputSet_iff _).mpr ⟨i', rfl⟩)
    rw [PauliOp.symplecticVec_apply]
    by_cases hEq : i' = i
    · subst hEq
      have hx1 : (lX i').xVec (D.inputs i') = 1 := by
        have hb := (D.basicSemiweb_graphLike_hasBit_iff hgl hνi_sp (D.inputs i', true)).mpr
          (.inl ⟨rfl, (D.mem_adjWires_iff νi _).mpr hadj_i⟩)
        exact (hasBit_true_iff _ _).mp hb
      simp [hx1, hz0]
    · have hx0 : (lX i).xVec (D.inputs i') = 0 := by
        by_contra hne0
        have h1 : (lX i).xVec (D.inputs i') = 1 := (zmod2_cases _).resolve_left hne0
        have hb := (D.basicSemiweb_graphLike_hasBit_iff hgl hνi_sp (D.inputs i', true)).mp
          ((hasBit_true_iff _ _).mpr h1)
        simp only [Bool.true_eq_false, false_and, or_false, true_and] at hb
        exact hEq (hgl.spider_at_most_one_input νi i' i hνi_sp
          ((D.mem_adjWires_iff νi _).mp hb) hadj_i)
      simp [hEq, hx0, hz0]
  let flow : D.Node → PauliOp D.Wire := fun ν ↦
    if hsp : D.IsSpider ν then
      if hO : ∃ j : Fin m, D.adj ν (D.outputs j) then
        PauliOp.pauliZ (Function.update 0 (D.outputs (Classical.choose hO)) 1)
      else
        prodBasic (c ⟨ν, hsp⟩)
    else 1
  have hflow_noI_nonO : ∀ u : D.SpiderNode, u ∈ D.inducedOpenGraph.nonOutputs →
      D.noInputSupport (prodBasic (c u)) := fun u hu ↦ (D.noInputSupport_iff _).mpr fun i ↦ by
    obtain ⟨_, νi, hsp_i, hnodes_i⟩ := hgl.input_plain_spider i
    let vi : D.SpiderNode := ⟨νi, hsp_i⟩
    have hadj_i : D.inputs i ∈ D.adjWires vi.1 :=
      (D.mem_adjWires_iff νi _).mpr ((D.mem_adjNodes_iff _ _).mp (by rw [hnodes_i]; simp))
    have hvi_in : vi ∈ D.inducedOpenGraph.inputs :=
      (D.mem_inducedOpenGraph_inputs_iff vi).mpr ⟨i, (D.mem_adjWires_iff νi _).mp hadj_i⟩
    have hvi_notc : vi ∉ c u := fun hmem ↦
      (OpenGraph.mem_nonInputs_iff _ _).mp (hPF.corr_subset u hu hmem) hvi_in
    rw [PauliOp.symplecticVec_apply, hprodBasic_xVec (c u) vi (D.inputs i) hadj_i,
      ite_eq_right_iff.mpr (fun h ↦ (hvi_notc h).elim),
      hprodBasic_zVec_boundary (c u) (D.inputs i) (.inl ((D.mem_inputSet_iff _).mpr ⟨i, rfl⟩))]
    rfl
  have hcard_nonO : ∀ (u v : D.SpiderNode), u ∈ D.inducedOpenGraph.nonOutputs →
      v ∈ D.inducedOpenGraph.nonOutputs →
      (Odd ((D.adjWires v.1).filter (D.hasSameSupport v.1 (prodBasic (c u)))).card ↔
        v ∈ OpenGraph.oddNeighborhood D.inducedOpenGraph.graph (c u)) := by
    intro u v hu hv
    rw [graphLike_card_sameSupport_eq_card_adj_filter hgl (hprodBasic_sw (c u))
        (hflow_noI_nonO u hu) hv, OpenGraph.mem_oddNeighborhood_iff]
    have hset : (Finset.univ.filter fun x : D.SpiderNode ↦
          ∃ e ∈ D.adjWires x.1, hasXSupport (prodBasic (c u)) e).filter
        (D.inducedOpenGraph.graph.Adj v) = (c u).filter (D.inducedOpenGraph.graph.Adj v) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e, he, hx⟩, hadj⟩
        rw [hasXSupport_iff_ne_zero, hprodBasic_xVec (c u) x e he] at hx
        exact ⟨by by_contra hnot; simp [hnot] at hx, hadj⟩
      · rintro ⟨hxc, hadj⟩
        obtain ⟨_, _, _, e', _, _, _, _, hxe'⟩ :=
          (D.hConnected_iff v x).mp ((D.inducedOpenGraph_adj_iff v x).mp hadj)
        have he' : e' ∈ D.adjWires x.1 := (D.mem_adjWires_iff x.1 e').mpr hxe'
        refine ⟨⟨e', he', ?_⟩, hadj⟩
        rw [hasXSupport_iff_ne_zero, hprodBasic_xVec (c u) x e' he', ite_eq_left hxc]; decide
    rw [hset]
  have hflow_sw : ∀ ν, D.IsSpider ν → D.IsPauliSemiweb (flow ν) := by
    intro ν hsp
    simp only [flow, hsp, ↓reduceDIte]
    split_ifs with hO
    · set j := Classical.choose hO
      rw [D.isPauliSemiweb_iff_conds, D.condH_iff, D.condAllOrNothing_iff]
      refine ⟨fun h w₁ w₂ hh _ hpair ↦ ?_, fun μ hμsp ↦ .inl fun e _ ↦ ?_⟩
      · have h1 : w₁ ≠ D.outputs j := fun hEq ↦
          (graphLike_not_adj_H_boundary hgl hh
            ((D.mem_adjWires_iff h w₁).mp (by rw [hpair]; simp))).2
            (by rw [hEq]; exact (D.mem_outputSet_iff _).mpr ⟨j, rfl⟩)
        have h2 : w₂ ≠ D.outputs j := fun hEq ↦
          (graphLike_not_adj_H_boundary hgl hh
            ((D.mem_adjWires_iff h w₂).mp (by rw [hpair]; simp))).2
            (by rw [hEq]; exact (D.mem_outputSet_iff _).mpr ⟨j, rfl⟩)
        simp [h1, h2]
      · rw [D.hasOppSupport_Z (hgl.spiders_Z μ hμsp), hasXSupport_iff_ne_zero]; simp
    · exact hprodBasic_sw (c ⟨ν, hsp⟩)
  have hflow_noI : ∀ ν, D.IsSpider ν → D.noInputSupport (flow ν) := by
    intro ν hsp
    simp only [flow, hsp, ↓reduceDIte]
    split_ifs with hO
    · set j := Classical.choose hO
      rw [D.noInputSupport_iff]
      intro i
      have hne : D.inputs i ≠ D.outputs j := fun hEq ↦
        (hgl.output_plain_spider j).1 (by rw [← hEq]; exact (D.mem_inputSet_iff _).mpr ⟨i, rfl⟩)
      rw [PauliOp.symplecticVec_apply]; simp [hne]
    · exact hflow_noI_nonO ⟨ν, hsp⟩ ((OpenGraph.mem_nonOutputs_iff _ _).mpr
        (by rw [D.mem_inducedOpenGraph_outputs_iff]; exact hO))
  rw [D.hasStrongZXFlow_iff]
  refine ⟨{
    le := le
    le_refl := fun ν hsp ↦ ⟨hsp, hsp, by
      by_cases hO : (⟨ν, hsp⟩ : D.SpiderNode) ∈ D.inducedOpenGraph.outputs
      · exact .inr (.inr ⟨hO, hO, rfl⟩)
      · have hnonO := (OpenGraph.mem_nonOutputs_iff _ _).mpr hO
        exact .inl ⟨hnonO, hnonO, hPF.le_refl ⟨ν, hsp⟩⟩⟩
    le_trans := fun a b d ha hb hd h1 h2 ↦ by
      obtain ⟨_, _, h1'⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
      refine ⟨ha, hd, ?_⟩
      rcases h1' with ⟨haN, hbN, h1le⟩ | ⟨haN, hbO⟩ | ⟨haO, hbO, hab⟩
      · rcases h2' with ⟨_, hdN, h2le⟩ | ⟨_, hdO⟩ | ⟨hbO, _, _⟩
        · exact .inl ⟨haN, hdN, hPF.le_trans _ _ _ h1le h2le⟩
        · exact .inr (.inl ⟨haN, hdO⟩)
        · exact ((OpenGraph.mem_nonOutputs_iff _ _).mp hbN hbO).elim
      · rcases h2' with ⟨hbN, _, _⟩ | ⟨hbN, _⟩ | ⟨_, hdO, _⟩
        · exact ((OpenGraph.mem_nonOutputs_iff _ _).mp hbN hbO).elim
        · exact ((OpenGraph.mem_nonOutputs_iff _ _).mp hbN hbO).elim
        · exact .inr (.inl ⟨haN, hdO⟩)
      · rcases h2' with ⟨hbN, _, _⟩ | ⟨hbN, _⟩ | ⟨_, hdO, hbd⟩
        · exact ((OpenGraph.mem_nonOutputs_iff _ _).mp hbN hbO).elim
        · exact ((OpenGraph.mem_nonOutputs_iff _ _).mp hbN hbO).elim
        · exact .inr (.inr ⟨haO, hdO, hab.trans hbd⟩)
    le_antisymm := fun a b ha hb h1 h2 ↦ by
      obtain ⟨_, _, h1'⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
      rcases h1' with ⟨haN, hbN, h1le⟩ | ⟨haN, hbO⟩ | ⟨_, _, hab⟩
      · rcases h2' with ⟨_, _, h2le⟩ | ⟨_, haO⟩ | ⟨hbO, _, _⟩
        · exact congrArg Subtype.val (hPF.le_antisymm ⟨a, ha⟩ ⟨b, hb⟩ h1le h2le)
        · exact ((OpenGraph.mem_nonOutputs_iff _ _).mp haN haO).elim
        · exact ((OpenGraph.mem_nonOutputs_iff _ _).mp hbN hbO).elim
      · rcases h2' with ⟨hbN, _, _⟩ | ⟨hbN, _⟩ | ⟨_, haO, _⟩
        · exact ((OpenGraph.mem_nonOutputs_iff _ _).mp hbN hbO).elim
        · exact ((OpenGraph.mem_nonOutputs_iff _ _).mp hbN hbO).elim
        · exact ((OpenGraph.mem_nonOutputs_iff _ _).mp haN haO).elim
      · exact congrArg Subtype.val hab
    lZ := lZ
    lX := lX
    flow := flow
    lZ_semiweb := hlZ_sw
    lZ_input := hlZ_in
    lX_semiweb := hlX_sw
    lX_input := hlX_in
    flow_semiweb := hflow_sw
    flow_noInput := hflow_noI
    flow_piDefect := fun ν hsp ↦ by
      rw [D.hasPiDefect_iff_of_semiweb (hflow_sw ν hsp) hsp]
      have hZ := hgl.spiders_Z ν hsp
      by_cases hO : ∃ j : Fin m, D.adj ν (D.outputs j)
      · let j := Classical.choose hO
        have hadj_j : D.outputs j ∈ D.adjWires ν :=
          (D.mem_adjWires_iff ν _).mpr (Classical.choose_spec hO)
        have hflow_eq : flow ν = PauliOp.pauliZ (Function.update 0 (D.outputs j) 1) := by
          simp [flow, hsp, hO, j]
        have hnoOpp : ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν (flow ν) e := by
          intro e _; rw [hflow_eq, D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero]; simp
        have hfilt : (D.adjWires ν).filter (D.hasSameSupport ν (flow ν)) = {D.outputs j} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton, hflow_eq, D.hasSameSupport_Z hZ,
            hasZSupport_iff_ne_zero, PauliOp.zVec_pauliZ]
          constructor
          · rintro ⟨_, hne⟩; by_contra hne'; simp [hne'] at hne
          · rintro rfl; exact ⟨hadj_j, by simp⟩
        refine ⟨⟨D.outputs j, hadj_j⟩, fun hpar ↦ ?_, .inr hnoOpp⟩
        have hev : Even ((D.adjWires ν).filter (D.hasSameSupport ν (flow ν))).card := by
          by_cases hodd : IsOddHalfPiMultiple (D.phase ν)
          · exact (((D.condParityAt_iff _ _).mp hpar).1 hodd).mpr hnoOpp
          · exact ((D.condParityAt_iff _ _).mp hpar).2 hodd
        rw [hfilt, Finset.card_singleton] at hev
        exact (by decide : ¬ Even (1 : ℕ)) hev
      · let u : D.SpiderNode := ⟨ν, hsp⟩
        have hu_nonO : u ∈ D.inducedOpenGraph.nonOutputs :=
          (OpenGraph.mem_nonOutputs_iff _ _).mpr
            (by rw [D.mem_inducedOpenGraph_outputs_iff]; exact hO)
        have hflow_eq : flow ν = prodBasic (c u) := by simp [flow, hsp, hO, u]
        rw [hflow_eq]
        by_cases hpi : IsPiMultiple (D.phase ν)
        · have hX := hPF.cond_self u hu_nonO .X (by
            rw [mem_X_iff]; left; exact (D.inducedMeasLabel_eq_X_iff u).mpr hpi)
          rw [OpenGraph.antiCommSet_X, ← hcard_nonO u u hu_nonO hu_nonO] at hX
          have hne : (D.adjWires ν).Nonempty := by
            obtain ⟨k, hk⟩ := hX
            have hpos : 0 < ((D.adjWires ν).filter
                (D.hasSameSupport ν (prodBasic (c u)))).card := by rw [hk]; omega
            obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
            exact ⟨e, (Finset.mem_filter.mp he).1⟩
          have hnotOdd : ¬ IsOddHalfPiMultiple (D.phase ν) :=
            fun h ↦ not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨hpi, h⟩
          refine ⟨hne, fun hpar ↦ Nat.not_even_iff_odd.mpr hX
            (((D.condParityAt_iff _ _).mp hpar).2 hnotOdd),
            .inl ((isCliffordPhase_iff _).mpr (.inl hpi))⟩
        · by_cases hodd : IsOddHalfPiMultiple (D.phase ν)
          · have hY := hPF.cond_self u hu_nonO .Y (by
              rw [mem_Y_iff]; left; exact (D.inducedMeasLabel_eq_Y_iff u).mpr hodd)
            rw [OpenGraph.antiCommSet_Y, Finset.mem_symmDiff,
              ← hcard_nonO u u hu_nonO hu_nonO] at hY
            have hne : (D.adjWires ν).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hempty; exact hnoIsoY ν hsp hempty hodd
            refine ⟨hne, fun hpar ↦ ?_, .inl ((isCliffordPhase_iff _).mpr (.inr hodd))⟩
            have hiff := ((D.condParityAt_iff _ _).mp hpar).1 hodd
            rcases hY with ⟨huc, hnotOdd⟩ | ⟨hOdd, hnotc⟩
            · obtain ⟨e₀, he₀⟩ := hne
              have hno := hiff.mp (Nat.not_odd_iff_even.mp hnotOdd) e₀ he₀
              rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero,
                hprodBasic_xVec (c u) u e₀ he₀, ite_eq_left huc] at hno
              exact hno (by decide)
            · have hno : ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν (prodBasic (c u)) e := by
                intro e he
                rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero,
                  hprodBasic_xVec (c u) u e he, ite_eq_right_iff.mpr (fun h ↦ (hnotc h).elim)]
                simp
              exact Nat.not_even_iff_odd.mpr hOdd (hiff.mpr hno)
          · have hnotCl : ¬ IsCliffordPhase (D.phase ν) := by rw [isCliffordPhase_iff]; tauto
            have hXY := (D.inducedMeasLabel_eq_XY_iff u).mpr hnotCl
            have hX := hPF.cond_self u hu_nonO .X (by rw [mem_X_iff]; exact .inr (.inl hXY))
            have hY := hPF.cond_self u hu_nonO .Y (by rw [mem_Y_iff]; exact .inr (.inl hXY))
            rw [OpenGraph.antiCommSet_X, ← hcard_nonO u u hu_nonO hu_nonO] at hX
            rw [OpenGraph.antiCommSet_Y, Finset.mem_symmDiff,
              ← hcard_nonO u u hu_nonO hu_nonO] at hY
            have hnotc : u ∉ c u := by
              rcases hY with ⟨_, hno⟩ | ⟨_, hnotc⟩
              · exact (hno hX).elim
              · exact hnotc
            have hne : (D.adjWires ν).Nonempty := by
              obtain ⟨k, hk⟩ := hX
              have hpos : 0 < ((D.adjWires ν).filter
                  (D.hasSameSupport ν (prodBasic (c u)))).card := by rw [hk]; omega
              obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
              exact ⟨e, (Finset.mem_filter.mp he).1⟩
            refine ⟨hne, fun hpar ↦ Nat.not_even_iff_odd.mpr hX
              (((D.condParityAt_iff _ _).mp hpar).2 hodd), .inr fun e he ↦ ?_⟩
            rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero,
              hprodBasic_xVec (c u) u e he, ite_eq_right_iff.mpr (fun h ↦ (hnotc h).elim)]
            simp
    flow_defects := fun ν hsp ν' hdef ↦ by
      have hsp' : D.IsSpider ν' := by
        rcases D.isSpider_or_isHGate ν' with h | hh
        · exact h
        · exact (D.not_hasDefect_H_of_semiweb (hflow_sw ν hsp) hh hdef).elim
      refine ⟨hsp', hsp, hsp', ?_⟩
      let u : D.SpiderNode := ⟨ν, hsp⟩
      let v : D.SpiderNode := ⟨ν', hsp'⟩
      by_cases hO : ∃ j : Fin m, D.adj ν (D.outputs j)
      · let j := Classical.choose hO
        have hflow_eq : flow ν = PauliOp.pauliZ (Function.update 0 (D.outputs j) 1) := by
          simp [flow, hsp, hO, j]
        have huO : u ∈ D.inducedOpenGraph.outputs :=
          (D.mem_inducedOpenGraph_outputs_iff u).mpr hO
        have hEq : u = v := by
          by_contra hne
          obtain ⟨_, hcond⟩ := (D.hasDefect_iff_of_semiweb (hflow_sw ν hsp) hsp').mp hdef
          have hZ' := hgl.spiders_Z ν' hsp'
          have hnoOpp : ∀ e ∈ D.adjWires ν', ¬ D.hasOppSupport ν' (flow ν) e := by
            intro e _; rw [hflow_eq, D.hasOppSupport_Z hZ', hasXSupport_iff_ne_zero]; simp
          have hnotMem : D.outputs j ∉ D.adjWires ν' := fun hmem ↦ by
            have := graphLike_spider_unique_on_wire hgl (u := u) (v := v) (Classical.choose_spec hO)
              ((D.mem_adjWires_iff ν' _).mp hmem)
            exact hne this
          have hfilt : (D.adjWires ν').filter (D.hasSameSupport ν' (flow ν)) = ∅ := by
            ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
              hflow_eq, D.hasSameSupport_Z hZ', hasZSupport_iff_ne_zero, PauliOp.zVec_pauliZ]
            intro he
            have hne' : e ≠ D.outputs j := fun hEq' ↦ hnotMem (hEq' ▸ he)
            simp [hne']
          rcases hcond with hnotPar | ⟨hfull, _⟩
          · apply hnotPar; rw [D.condParityAt_iff]
            exact ⟨fun _ ↦ ⟨fun _ ↦ hnoOpp, fun _ ↦ by simp [hfilt]⟩, fun _ ↦ by simp [hfilt]⟩
          · obtain ⟨hne', _⟩ := (D.hasDefect_iff_of_semiweb (hflow_sw ν hsp) hsp').mp hdef
            obtain ⟨e, he⟩ := hne'
            exact hnoOpp e he (hfull e he)
        have hvO : v ∈ D.inducedOpenGraph.outputs := hEq ▸ huO
        exact .inr (.inr ⟨huO, hvO, hEq⟩)
      · have hu_nonO : u ∈ D.inducedOpenGraph.nonOutputs :=
          (OpenGraph.mem_nonOutputs_iff _ _).mpr
            (by rw [D.mem_inducedOpenGraph_outputs_iff]; exact hO)
        by_cases hvO : v ∈ D.inducedOpenGraph.outputs
        · exact .inr (.inl ⟨hu_nonO, hvO⟩)
        · have hv_nonO : v ∈ D.inducedOpenGraph.nonOutputs :=
            (OpenGraph.mem_nonOutputs_iff _ _).mpr hvO
          refine .inl ⟨hu_nonO, hv_nonO, ?_⟩
          have hflow_eq : flow ν = prodBasic (c u) := by simp [flow, hsp, hO, u]
          rw [hflow_eq] at hdef
          obtain ⟨hne', hcond⟩ :=
            (D.hasDefect_iff_of_semiweb (hprodBasic_sw (c u)) hsp').mp hdef
          have hZ' := hgl.spiders_Z ν' hsp'
          by_cases hpi : IsPiMultiple (D.phase ν')
          · have hnotOdd : ¬ IsOddHalfPiMultiple (D.phase ν') :=
              fun h ↦ not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨hpi, h⟩
            have hnotPar := hcond.resolve_right
              (fun h ↦ h.2 ((isCliffordPhase_iff _).mpr (.inl hpi)))
            have hOdd : Odd ((D.adjWires ν').filter
                (D.hasSameSupport ν' (prodBasic (c u)))).card := by
              rw [← Nat.not_even_iff_odd]; intro hev
              apply hnotPar; rw [D.condParityAt_iff]
              exact ⟨fun h ↦ (hnotOdd h).elim, fun _ ↦ hev⟩
            exact hPF.cond_order u hu_nonO v hv_nonO .X
              (by rw [mem_X_iff]; left; exact (D.inducedMeasLabel_eq_X_iff v).mpr hpi)
              (by rw [OpenGraph.antiCommSet_X, ← hcard_nonO u v hu_nonO hv_nonO]; exact hOdd)
          · by_cases hodd : IsOddHalfPiMultiple (D.phase ν')
            · have hnotPar := hcond.resolve_right
                (fun h ↦ h.2 ((isCliffordPhase_iff _).mpr (.inr hodd)))
              have hsym : v ∈ symmDiff (c u) (OpenGraph.oddNeighborhood D.inducedOpenGraph.graph
                  (c u)) := by
                rw [Finset.mem_symmDiff, ← hcard_nonO u v hu_nonO hv_nonO]
                by_cases hev : Even ((D.adjWires ν').filter
                    (D.hasSameSupport ν' (prodBasic (c u)))).card
                · left
                  refine ⟨?_, Nat.not_odd_iff_even.mpr hev⟩
                  by_contra hnotc
                  apply hnotPar; rw [D.condParityAt_iff]
                  exact ⟨fun _ ↦ ⟨fun _ e he ↦ by
                    rw [D.hasOppSupport_Z hZ', hasXSupport_iff_ne_zero,
                      hprodBasic_xVec (c u) v e he,
                      ite_eq_right_iff.mpr (fun h ↦ (hnotc h).elim)]
                    simp, fun _ ↦ hev⟩, fun h ↦ (h hodd).elim⟩
                · right
                  refine ⟨Nat.not_even_iff_odd.mp hev, ?_⟩
                  intro hvc
                  apply hnotPar; rw [D.condParityAt_iff]
                  refine ⟨fun _ ↦ ⟨fun h ↦ (hev h).elim, fun hno ↦ ?_⟩, fun h ↦ (h hodd).elim⟩
                  obtain ⟨e₀, he₀⟩ := hne'
                  have h1 := hno e₀ he₀
                  rw [D.hasOppSupport_Z hZ', hasXSupport_iff_ne_zero,
                    hprodBasic_xVec (c u) v e₀ he₀, ite_eq_left hvc] at h1
                  exact (h1 (by decide)).elim
              exact hPF.cond_order u hu_nonO v hv_nonO .Y
                (by rw [mem_Y_iff]; left; exact (D.inducedMeasLabel_eq_Y_iff v).mpr hodd)
                (by rw [OpenGraph.antiCommSet_Y]; exact hsym)
            · have hnotCl : ¬ IsCliffordPhase (D.phase ν') := by rw [isCliffordPhase_iff]; tauto
              have hXY := (D.inducedMeasLabel_eq_XY_iff v).mpr hnotCl
              by_cases hOdd : Odd ((D.adjWires ν').filter
                  (D.hasSameSupport ν' (prodBasic (c u)))).card
              · exact hPF.cond_order u hu_nonO v hv_nonO .X
                  (by rw [mem_X_iff]; exact .inr (.inl hXY))
                  (by rw [OpenGraph.antiCommSet_X, ← hcard_nonO u v hu_nonO hv_nonO]; exact hOdd)
              · have hev : Even ((D.adjWires ν').filter
                    (D.hasSameSupport ν' (prodBasic (c u)))).card :=
                  Nat.not_odd_iff_even.mp hOdd
                have hpar : D.CondParityAt ν' (prodBasic (c u)) := by
                  rw [D.condParityAt_iff]
                  exact ⟨fun h ↦ (hodd h).elim, fun _ ↦ hev⟩
                obtain ⟨hfull, _⟩ := hcond.resolve_left (not_not.mpr hpar)
                obtain ⟨e, he⟩ := hne'
                have hopp := hfull e he
                have hvc : v ∈ c u := by
                  by_contra hnotc
                  rw [D.hasOppSupport_Z hZ', hasXSupport_iff_ne_zero,
                    hprodBasic_xVec (c u) v e he,
                    ite_eq_right_iff.mpr (fun h ↦ (hnotc h).elim)] at hopp
                  exact hopp rfl
                exact hPF.cond_order u hu_nonO v hv_nonO .Y
                  (by rw [mem_Y_iff]; exact .inr (.inl hXY))
                  (by
                    rw [OpenGraph.antiCommSet_Y, Finset.mem_symmDiff,
                      ← hcard_nonO u v hu_nonO hv_nonO]
                    exact .inl ⟨hvc, hOdd⟩)
  }⟩

/-- **Lemma 4.10 (`lem:strong-zxflow-iff-pauli-flow`, biconditional under sharp guard)**:
for any graph-like ZX-diagram with no isolated 0-legged `Z(±π/2)` spider, `D` has strong ZX-flow
if and only if its induced labelled open graph has Pauli flow. -/
theorem graphLike_hasStrongZXFlow_iff_hasPauliFlow {D : ZXDiagram.{u} n m} (hgl : D.IsGraphLike)
    [DecidableRel D.inducedOpenGraph.graph.Adj]
    (hnoIsoY : ∀ ν, D.IsSpider ν → D.adjWires ν = ∅ → ¬ IsOddHalfPiMultiple (D.phase ν)) :
    D.HasStrongZXFlow ↔ D.inducedOpenGraph.HasPauliFlowFor D.inducedMeasLabel :=
  ⟨graphLike_hasPauliFlow_of_hasStrongZXFlow hgl,
    graphLike_hasStrongZXFlow_of_hasPauliFlow hgl hnoIsoY⟩

/-- Corollary of Lemma 4.10 when every spider has at least one adjacent wire (no isolated 0-legged
spiders). -/
theorem graphLike_hasStrongZXFlow_iff_hasPauliFlow_of_nonempty {D : ZXDiagram.{u} n m}
    (hgl : D.IsGraphLike) [DecidableRel D.inducedOpenGraph.graph.Adj]
    (hne : ∀ ν, D.IsSpider ν → (D.adjWires ν).Nonempty) :
    D.HasStrongZXFlow ↔ D.inducedOpenGraph.HasPauliFlowFor D.inducedMeasLabel :=
  graphLike_hasStrongZXFlow_iff_hasPauliFlow hgl fun ν hsp hempty _ ↦
    Finset.not_nonempty_empty (hempty ▸ hne ν hsp)

end ZXDiagram

/-! ### Compiling counterexample to Lemma 4.10 for an isolated 0-legged `Z(π/2)` spider -/

/-- A `0 → 0` graph-like ZX-diagram consisting of a single isolated 0-legged `Z(π/2)` spider. -/
noncomputable def isolatedYDiagram : ZXDiagram.{0} 0 0 where
  Node := PUnit
  Wire := Empty
  adj _ _ := False
  nodeType _ := .Z
  phase _ := Real.pi / 2
  inputs := ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  outputs := ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  scalar := 1
  phase_H _ h := nomatch h
  card_adj_H _ h := nomatch h
  wire_endpoints e := e.elim

/-- **Counterexample to Lemma 4.10 without the isolated-`Z(±π/2)` guard**: `isolatedYDiagram` is
graph-like and its induced labelled open graph admits Pauli flow (`μ(∗) = Y`, `c(∗) = {∗}`), yet
`isolatedYDiagram` admits no strong ZX-flow because a 0-legged spider cannot have a `π`-defect. -/
theorem graphLike_isolatedY_counterexample :
    isolatedYDiagram.IsGraphLike ∧
    (∀ [DecidableRel isolatedYDiagram.inducedOpenGraph.graph.Adj],
      isolatedYDiagram.inducedOpenGraph.HasPauliFlowFor isolatedYDiagram.inducedMeasLabel) ∧
    ¬ isolatedYDiagram.HasStrongZXFlow := by
  let u0 : isolatedYDiagram.Node := PUnit.unit
  have hgl : isolatedYDiagram.IsGraphLike :=
    { spiders_Z := fun _ _ ↦ rfl
      internal_Z_H := fun e ↦ Empty.elim e
      no_self_loop := fun _ e ↦ Empty.elim e
      no_parallel_H := fun _ _ e ↦ Empty.elim e
      input_plain_spider := fun i ↦ i.elim0
      output_plain_spider := fun j ↦ j.elim0
      spider_at_most_one_input := fun _ i ↦ i.elim0
      spider_at_most_one_output := fun _ j ↦ j.elim0 }
  refine ⟨hgl, ?_, ?_⟩
  · intro _
    rw [isolatedYDiagram.inducedOpenGraph.hasPauliFlowFor_iff]
    let u : isolatedYDiagram.SpiderNode := ⟨u0, (isolatedYDiagram.isSpider_iff u0).mpr (.inl rfl)⟩
    have hsub : ∀ v : isolatedYDiagram.SpiderNode, v = u := fun v ↦
      Subtype.ext (by rcases v with ⟨⟨⟩, _⟩; rfl)
    refine ⟨fun _ _ ↦ True, fun _ ↦ {u}, {
      le_refl := fun _ ↦ trivial
      le_trans := fun _ _ _ _ _ ↦ trivial
      le_antisymm := fun a b _ _ ↦ (hsub a).trans (hsub b).symm
      corr_subset := fun _ _ v _ ↦ by
        rw [OpenGraph.mem_nonInputs_iff, isolatedYDiagram.mem_inducedOpenGraph_inputs_iff]
        rintro ⟨i, _⟩; exact i.elim0
      cond_self := fun v _ P hP ↦ by
        have hv : v = u := hsub v
        subst hv
        have hμY : isolatedYDiagram.inducedMeasLabel u = .Y :=
          (isolatedYDiagram.inducedMeasLabel_eq_Y_iff u).mpr isOddHalfPiMultiple_pi_div_two
        rw [hμY] at hP
        cases P with
        | X => simp [mem_X_iff] at hP
        | Z => simp [mem_Z_iff] at hP
        | Y =>
          rw [OpenGraph.antiCommSet_Y, Finset.mem_symmDiff]
          left
          refine ⟨Finset.mem_singleton_self u, ?_⟩
          rw [OpenGraph.mem_oddNeighborhood_iff]
          have hfilt : ({u} : Finset isolatedYDiagram.SpiderNode).filter
              (isolatedYDiagram.inducedOpenGraph.graph.Adj u) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
              not_and]
            rintro rfl hadj
            exact isolatedYDiagram.inducedOpenGraph.graph.loopless.irrefl u hadj
          rw [hfilt, Finset.card_empty]
          decide
      cond_order := fun _ _ _ _ _ _ _ ↦ trivial
    }⟩
  · intro hF
    obtain ⟨F⟩ := (isolatedYDiagram.hasStrongZXFlow_iff).mp hF
    have hsp : isolatedYDiagram.IsSpider u0 := (isolatedYDiagram.isSpider_iff u0).mpr (.inl rfl)
    have hpi := (isolatedYDiagram.hasPiDefect_iff (F.flow u0) u0).mp (F.flow_piDefect u0 hsp)
    obtain ⟨e, _⟩ := hpi.2.1
    exact Empty.elim e

end Papers.arxiv_2603_09580
