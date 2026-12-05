module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Valentin Clarisse,
   "Kruskal-style algorithm for Boltzmann equation molecule reduction", arXiv:2609.38061,
   https://arxiv.org/abs/2609.38061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38061.ChainBuilder
public import Papers.arxiv_2609_38061.MainTheorems

import Mathlib.Tactic.FinCases

/-!
# Worked 6-Atom `UP` Algorithm Witness (`arXiv:2609.38061`, Section 3.3)

This module formalizes the 6-atom `UP` execution witness (`main.tex` lines 4655–5196).

## Main declarations

* `upSixAtomMolecule`, `upSixAtomMolecule_connected`, `upSixAtomMolecule_noTopFixedEnd`,
  `upSixAtomMolecule_bottomFixedEnd_n4`: the 6-atom molecule (`n₁..n₆` indexed `0..5`) with one
  bottom fixed end `(3, 0)` on `n₄` (`3`).
* `upSixAtomSpanningTree`, `upSixAtomSpanningTree_edgeSet`, `upSixAtomMolecule_isSpanningTree`:
  certification that the 5-edge subgraph `{(0, 3), (0, 2), (1, 2), (0, 1), (2, 1)}` is a spanning
  tree (`IsSpanningTree`) of `upSixAtomMolecule.bondGraph`.
* `upSixAtomMolecule_upTrace`: explicit 5-step `UpTrace` execution `[{3}, {2}, {1}, {4, 5}, {0}]`.
* `upSix_step4_cycle_refute`: proof that adding edge `(1, 1)` (`n₆–n₅`) at step 4 creates the
  4-cycle `5–1–2–4–5`.

## Source correspondence

* Section 3.3, worked 6-atom `UP` example (`main.tex` lines 4655–5196): `upSixAtomMolecule`,
  `upSixAtomSpanningTree`, `upSixAtomMolecule_isSpanningTree`, `upSixAtomMolecule_upTrace`.

## Formalization Notes

* `upSix_step4_cycle_refute` proves on `upSixAtomMolecule` that adding bond `(1, 1)` (`n₅–n₆`,
  drawn in `rededge` in `main.tex` lines 5082, 5158) closes the 4-cycle `n₆–n₂–n₃–n₅–n₆` and
  violates `IsForest`, so the step-4 `UP` Kruskal extension keeps `K₄ = ∅` and produces the 5-edge
  spanning tree `upSixAtomSpanningTree` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2609_38061

open Set Relation
open scoped Graph

section UpSixAtomWitness

private lemma isForest_restrict_mono {α β : Type*} {H : Graph α β}
    {E₁ E₂ : Set β} (hF : (H.restrict E₂).IsForest) (hE : E₁ ⊆ E₂) :
    (H.restrict E₁).IsForest :=
  hF.anti (H.restrict_mono_right hE)

private lemma reach_in_restrict_of_link {α β : Type*} {H : Graph α β} {E₀ : Set β}
    {e : β} {x y : α} (he : e ∈ E₀) (hl : H.IsLink e x y) :
    (H.restrict E₀).Reachable x y :=
  ((Graph.restrict_isLink ..).mpr ⟨he, hl⟩).reachable

private def upSixChains : List ParticleChain :=
  [ ⟨[0, 1, 2, 3], 0, 0, false, false⟩,
    ⟨[5, 4, 2], 0, 0, false, false⟩,
    ⟨[5, 1], 0, 0, false, false⟩,
    ⟨[3], 0, 0, true, false⟩,
    ⟨[0], 0, 0, false, false⟩,
    ⟨[4], 0, 0, false, false⟩ ]

private def upSixRank (a : ℕ) : ℕ :=
  match a with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 1
  | 5 => 0
  | _ => 0

private lemma upSixChains_valid :
    isParticleChainListValid 6 0 0 (fun _ ↦ 0) upSixRank upSixChains = true := by
  decide

/-- Worked 6-atom `UP` molecule (`n₁..n₆` indexed `0..5`) with one bottom fixed end `(3, 0)` on
`n₄` (`3`). -/
def upSixAtomMolecule : Molecule ℕ (ℕ × ℕ) :=
  buildMoleculeOfChains 6 0 0 (fun _ ↦ 0) upSixRank upSixChains upSixChains_valid

private lemma upSixAtomMolecule_atoms : upSixAtomMolecule.atoms = Finset.range 6 := rfl

private lemma upSixAtomMolecule_edges :
    upSixAtomMolecule.edges = (chainEdgesList upSixChains).toFinset := rfl

private lemma upSixAtomMolecule_edgeChild :
    upSixAtomMolecule.edgeChild = chainChild upSixChains := rfl

private lemma upSixAtomMolecule_edgeParent :
    upSixAtomMolecule.edgeParent = chainParent upSixChains := rfl

private lemma upSixAtomMolecule_edgeFixed :
    upSixAtomMolecule.edgeFixed = chainFixed upSixChains := rfl

/-- The bond graph of `upSixAtomMolecule` is connected. -/
theorem upSixAtomMolecule_connected : upSixAtomMolecule.bondGraph.Connected := by
  refine bondGraph_connected_of_cert upSixAtomMolecule (root := 3)
    (step := fun a ↦ match a with
      | 3 => (3, (0, 0))
      | 2 => (3, (0, 3))
      | 1 => (2, (0, 2))
      | 4 => (2, (1, 2))
      | 0 => (1, (0, 1))
      | 5 => (1, (2, 1))
      | _ => (3, (0, 0)))
    (depth := fun a ↦ match a with | 3 => 0 | 2 => 1 | 1 => 2 | 4 => 2 | _ => 3) ?_
  decide

/-- `upSixAtomMolecule` has no top fixed ends. -/
theorem upSixAtomMolecule_noTopFixedEnd : upSixAtomMolecule.noTopFixedEnd := by
  rw [Molecule.noTopFixedEnd_def]
  intro e _ ⟨he, _, hp, hfix⟩
  rw [upSixAtomMolecule_edges, List.mem_toFinset] at he
  rw [upSixAtomMolecule_edgeParent] at hp
  rw [upSixAtomMolecule_edgeFixed] at hfix
  have h : ∀ e ∈ chainEdgesList upSixChains,
      chainFixed upSixChains e = true → chainParent upSixChains e ≠ none := by
    decide
  exact h e he hfix hp

/-- Edge `(3, 0)` is a bottom fixed end at atom `3` (`n₄`) in `upSixAtomMolecule`. -/
theorem upSixAtomMolecule_bottomFixedEnd_n4 :
    upSixAtomMolecule.isBottomFixedEnd (3, 0) 3 := by
  rw [Molecule.isBottomFixedEnd_def, upSixAtomMolecule_edges, List.mem_toFinset,
    upSixAtomMolecule_edgeChild, upSixAtomMolecule_edgeParent, upSixAtomMolecule_edgeFixed]
  decide

private def upSixTreeEdges : Finset (ℕ × ℕ) :=
  {(0, 3), (0, 2), (1, 2), (0, 1), (2, 1)}

/-- The 5-edge Kruskal spanning tree built by `UP` on `upSixAtomMolecule`. -/
def upSixAtomSpanningTree : Graph ℕ (ℕ × ℕ) :=
  upSixAtomMolecule.bondGraph.restrict (upSixTreeEdges : Set (ℕ × ℕ))

private lemma upSixAtomSpanningTree_eq :
    upSixAtomSpanningTree = upSixAtomMolecule.bondGraph.restrict (upSixTreeEdges : Set (ℕ × ℕ)) :=
  rfl

private lemma upSix_bonds_eq :
    upSixAtomMolecule.bonds = {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)} := by
  ext e
  rw [Molecule.mem_bonds_iff, Molecule.isBond_def, upSixAtomMolecule_edges, List.mem_toFinset,
    upSixAtomMolecule_edgeChild, upSixAtomMolecule_edgeParent]
  constructor
  · rintro ⟨he, hc, hp⟩
    have hdec : ∀ x ∈ chainEdgesList upSixChains,
        (chainChild upSixChains x).isSome = true →
        (chainParent upSixChains x).isSome = true →
        x ∈ ({(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)} : Finset (ℕ × ℕ)) := by
      decide
    exact hdec e he hc hp
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Edge set of `upSixAtomSpanningTree`. -/
theorem upSixAtomSpanningTree_edgeSet :
    E(upSixAtomSpanningTree) =
      (({(0, 3), (0, 2), (1, 2), (0, 1), (2, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rw [upSixAtomSpanningTree_eq, Graph.edgeSet_restrict, Molecule.edgeSet_bondGraph, upSix_bonds_eq]
  refine Set.inter_eq_right.mpr fun e he ↦ ?_
  have hdec : ∀ x ∈ upSixTreeEdges,
      x ∈ ({(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)} : Finset (ℕ × ℕ)) := by
    decide
  exact hdec e he

private lemma upSixAtomSpanningTree_connected : upSixAtomSpanningTree.Connected := by
  have hlink : ∀ e x y, e ∈ upSixAtomMolecule.edges →
      upSixAtomMolecule.edgeChild e = some x → upSixAtomMolecule.edgeParent e = some y →
      upSixAtomMolecule.bondGraph.IsLink e x y := fun e x y he hc hp ↦
    (upSixAtomMolecule.bondGraph_isLink_iff).mpr ⟨he, Or.inl ⟨hc, hp⟩⟩
  have hl03 := hlink (0, 3) 2 3 (by rw [upSixAtomMolecule_edges]; decide)
    (by rw [upSixAtomMolecule_edgeChild]; decide) (by rw [upSixAtomMolecule_edgeParent]; decide)
  have hl02 := hlink (0, 2) 1 2 (by rw [upSixAtomMolecule_edges]; decide)
    (by rw [upSixAtomMolecule_edgeChild]; decide) (by rw [upSixAtomMolecule_edgeParent]; decide)
  have hl12 := hlink (1, 2) 4 2 (by rw [upSixAtomMolecule_edges]; decide)
    (by rw [upSixAtomMolecule_edgeChild]; decide) (by rw [upSixAtomMolecule_edgeParent]; decide)
  have hl01 := hlink (0, 1) 0 1 (by rw [upSixAtomMolecule_edges]; decide)
    (by rw [upSixAtomMolecule_edgeChild]; decide) (by rw [upSixAtomMolecule_edgeParent]; decide)
  have hl21 := hlink (2, 1) 5 1 (by rw [upSixAtomMolecule_edges]; decide)
    (by rw [upSixAtomMolecule_edgeChild]; decide) (by rw [upSixAtomMolecule_edgeParent]; decide)
  have hr23 := reach_in_restrict_of_link (by decide : (0, 3) ∈ (upSixTreeEdges : Set (ℕ × ℕ))) hl03
  have hr12 := reach_in_restrict_of_link (by decide : (0, 2) ∈ (upSixTreeEdges : Set (ℕ × ℕ))) hl02
  have hr42 := reach_in_restrict_of_link (by decide : (1, 2) ∈ (upSixTreeEdges : Set (ℕ × ℕ))) hl12
  have hr01 := reach_in_restrict_of_link (by decide : (0, 1) ∈ (upSixTreeEdges : Set (ℕ × ℕ))) hl01
  have hr51 := reach_in_restrict_of_link (by decide : (2, 1) ∈ (upSixTreeEdges : Set (ℕ × ℕ))) hl21
  have h3V : 3 ∈ V(upSixAtomSpanningTree) := by
    rw [upSixAtomSpanningTree_eq, Graph.vertexSet_restrict, Molecule.vertexSet_bondGraph,
      upSixAtomMolecule_atoms]
    decide
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨3, h3V⟩, fun x y hx hy ↦ ?_⟩
  rw [upSixAtomSpanningTree_eq, Graph.vertexSet_restrict, Molecule.vertexSet_bondGraph,
    upSixAtomMolecule_atoms, Finset.mem_coe, Finset.mem_range] at hx hy
  have hto3 : ∀ z < 6, upSixAtomSpanningTree.Reachable z 3 := fun z hz ↦ by
    interval_cases z
    · exact hr01.trans (hr12.trans hr23)
    · exact hr12.trans hr23
    · exact hr23
    · exact Graph.Reachable.refl h3V
    · exact hr42.trans hr23
    · exact hr51.trans (hr12.trans hr23)
  exact (hto3 x hx).trans (hto3 y hy).symm

private lemma upSixAtomSpanningTree_isTree : upSixAtomSpanningTree.IsTree := by
  have hfinV : Finite V(upSixAtomSpanningTree) := by
    rw [upSixAtomSpanningTree_eq, Graph.vertexSet_restrict, Molecule.vertexSet_bondGraph,
      upSixAtomMolecule_atoms]
    exact (Finset.range 6).finite_toSet
  have hEeq := upSixAtomSpanningTree_edgeSet
  have hfinE : Finite E(upSixAtomSpanningTree) := by
    rw [hEeq]; exact upSixTreeEdges.finite_toSet
  have hVcard : V(upSixAtomSpanningTree).ncard = 6 := by
    rw [upSixAtomSpanningTree_eq, Graph.vertexSet_restrict, Molecule.vertexSet_bondGraph,
      upSixAtomMolecule_atoms, Set.ncard_coe_finset, Finset.card_range]
  have hEcard : E(upSixAtomSpanningTree).ncard = 5 := by
    rw [hEeq, Set.ncard_coe_finset]; decide
  exact (Graph.isTree_iff_connected_and_ncard_vertexSet_eq).mpr
    ⟨upSixAtomSpanningTree_connected, by omega⟩

/-- `upSixAtomSpanningTree` is a spanning tree of `upSixAtomMolecule.bondGraph`. -/
theorem upSixAtomMolecule_isSpanningTree :
    upSixAtomSpanningTree.IsSpanningTree upSixAtomMolecule.bondGraph :=
  (Graph.isSpanningTree_def _ _).mpr
    ⟨upSixAtomMolecule.bondGraph.restrict_isSpanningSubgraph _, upSixAtomSpanningTree_isTree⟩

private lemma upSix_base_degree (a : ℕ) (ha : a ∈ upSixAtomMolecule.atoms) :
    upSixAtomMolecule.degree a = if a = 3 then 3 else 4 := by
  have hsum := upSixAtomMolecule.degree_add_card_fixedEndsAt ha
  have hfix : (upSixAtomMolecule.fixedEndsAt a).card = if a = 3 then 1 else 0 := by
    have hcongr : upSixAtomMolecule.fixedEndsAt a =
        upSixAtomMolecule.edges.filter (fun e ↦
          (upSixAtomMolecule.edgeChild e = some a ∨
            upSixAtomMolecule.edgeParent e = some a) ∧
          upSixAtomMolecule.edgeFixed e = true) := by
      ext e; simp
    rw [hcongr, upSixAtomMolecule_edges, upSixAtomMolecule_edgeChild,
      upSixAtomMolecule_edgeParent, upSixAtomMolecule_edgeFixed]
    rw [upSixAtomMolecule_atoms, Finset.mem_range] at ha
    interval_cases a <;> decide
  rw [hfix] at hsum
  split_ifs at hsum ⊢ <;> omega

private lemma upSix_res_degree (S : Finset ℕ) (a : ℕ)
    (ha : a ∈ (upSixAtomMolecule.cutAtoms S).atoms) :
    (upSixAtomMolecule.cutAtoms S).degree a +
      (upSixAtomMolecule.edges.filter (fun e ↦
        (upSixAtomMolecule.edgeChild e = some a ∧ ∃ b ∈ S,
          upSixAtomMolecule.edgeParent e = some b) ∨
        (upSixAtomMolecule.edgeParent e = some a ∧ ∃ b ∈ S,
          upSixAtomMolecule.edgeChild e = some b))).card =
      upSixAtomMolecule.degree a := by
  have ha' : a ∈ upSixAtomMolecule.atoms \ S := by simpa [Molecule.cutAtoms_atoms] using ha
  have h := upSixAtomMolecule.cutAtoms_degree_add_card_crossBonds (S := S) (a := a) ha'
  have hcongr : (upSixAtomMolecule.incidentEdges a).filter (fun e ↦
      (upSixAtomMolecule.edgeChild e = some a ∧ ∃ b ∈ S,
        upSixAtomMolecule.edgeParent e = some b) ∨
      (upSixAtomMolecule.edgeParent e = some a ∧ ∃ b ∈ S,
        upSixAtomMolecule.edgeChild e = some b)) =
      upSixAtomMolecule.edges.filter (fun e ↦
        (upSixAtomMolecule.edgeChild e = some a ∧ ∃ b ∈ S,
          upSixAtomMolecule.edgeParent e = some b) ∨
        (upSixAtomMolecule.edgeParent e = some a ∧ ∃ b ∈ S,
          upSixAtomMolecule.edgeChild e = some b)) := by
    ext e
    simp only [Finset.mem_filter, Molecule.mem_incidentEdges_iff]
    constructor
    · rintro ⟨⟨he, _⟩, hcr⟩; exact ⟨he, hcr⟩
    · rintro ⟨he, hcr⟩
      rcases hcr with ⟨hc, _⟩ | ⟨hp, _⟩
      · exact ⟨⟨he, Or.inl hc⟩, Or.inl ⟨hc, ‹_›⟩⟩
      · exact ⟨⟨he, Or.inr hp⟩, Or.inr ⟨hp, ‹_›⟩⟩
  rwa [← hcongr]

/-- Adding bond `(1, 1)` (`n₆–n₅`) to `upSixAtomSpanningTree` at step 4 creates a 4-cycle
`5–1–2–4–5`, so it cannot preserve `IsForest`. -/
theorem upSix_step4_cycle_refute :
    ¬ (augmentGraph upSixAtomSpanningTree
      (((upSixAtomMolecule.cutAtoms {3}).cutAtoms {2}).cutAtoms {1})
      ((({(1, 1)} : Finset (ℕ × ℕ))) : Set (ℕ × ℕ)) (by
        rw [upSixAtomSpanningTree_eq, Graph.edgeSet_restrict, Finset.coe_singleton,
          Set.disjoint_singleton_right]
        rintro ⟨_, h1⟩
        exact (by decide : (1, 1) ∉ upSixTreeEdges) h1)).IsForest := by
  intro hF
  set Gc := augmentGraph upSixAtomSpanningTree
    (((upSixAtomMolecule.cutAtoms {3}).cutAtoms {2}).cutAtoms {1})
    ((({(1, 1)} : Finset (ℕ × ℕ))) : Set (ℕ × ℕ)) (by
      rw [upSixAtomSpanningTree_eq, Graph.edgeSet_restrict, Finset.coe_singleton,
        Set.disjoint_singleton_right]
      rintro ⟨_, h1⟩
      exact (by decide : (1, 1) ∉ upSixTreeEdges) h1)
  have h5_1 : (5 : ℕ) ∈ upSixAtomMolecule.atoms \ {3} := by
    rw [upSixAtomMolecule_atoms]; decide
  have h5_2 : (5 : ℕ) ∈ (upSixAtomMolecule.cutAtoms {3}).atoms \ {2} := by
    rw [Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  have h5_3 : (5 : ℕ) ∈ ((upSixAtomMolecule.cutAtoms {3}).cutAtoms {2}).atoms \ {1} := by
    rw [Molecule.cutAtoms_atoms, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  have hl_11 : Gc.IsLink (1, 1) 4 5 := by
    rw [augmentGraph_isLink_iff]
    right
    refine ⟨by simp, ?_⟩
    have he_mem :
        (1, 1) ∈ (((upSixAtomMolecule.cutAtoms {3}).cutAtoms {2}).cutAtoms {1}).edges := by
      have hinc : (1, 1) ∈
          (((upSixAtomMolecule.cutAtoms {3}).cutAtoms {2}).cutAtoms {1}).incidentEdges 5 := by
        rw [Molecule.cutAtoms_incidentEdges _ h5_3, Molecule.cutAtoms_incidentEdges _ h5_2,
          Molecule.cutAtoms_incidentEdges _ h5_1, Molecule.mem_incidentEdges_iff,
          upSixAtomMolecule_edges, upSixAtomMolecule_edgeChild]
        exact ⟨by decide, Or.inl rfl⟩
      exact (Molecule.mem_incidentEdges_iff.mp hinc).1
    rw [Molecule.bondGraph_isLink_iff]
    refine ⟨he_mem, Or.inr ⟨?_, ?_⟩⟩
    · simp only [Molecule.cutAtoms_edgeChild_eq_some_iff, Molecule.cutAtoms_atoms,
        upSixAtomMolecule_atoms, upSixAtomMolecule_edgeChild]
      decide
    · simp only [Molecule.cutAtoms_edgeParent_eq_some_iff, Molecule.cutAtoms_atoms,
        upSixAtomMolecule_atoms, upSixAtomMolecule_edgeParent]
      decide
  have hl_21 : Gc.IsLink (2, 1) 5 1 := by
    rw [augmentGraph_isLink_iff]; left; rw [upSixAtomSpanningTree_eq]
    refine (Graph.restrict_isLink ..).mpr ⟨by decide, ?_⟩
    rw [Molecule.bondGraph_isLink_iff, upSixAtomMolecule_edges, upSixAtomMolecule_edgeChild,
      upSixAtomMolecule_edgeParent]
    exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
  have hl_02 : Gc.IsLink (0, 2) 1 2 := by
    rw [augmentGraph_isLink_iff]; left; rw [upSixAtomSpanningTree_eq]
    refine (Graph.restrict_isLink ..).mpr ⟨by decide, ?_⟩
    rw [Molecule.bondGraph_isLink_iff, upSixAtomMolecule_edges, upSixAtomMolecule_edgeChild,
      upSixAtomMolecule_edgeParent]
    exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
  have hl_12 : Gc.IsLink (1, 2) 2 4 := by
    rw [augmentGraph_isLink_iff]; left; rw [upSixAtomSpanningTree_eq]
    refine (Graph.restrict_isLink ..).mpr ⟨by decide, ?_⟩
    rw [Molecule.bondGraph_isLink_iff, upSixAtomMolecule_edges, upSixAtomMolecule_edgeChild,
      upSixAtomMolecule_edgeParent]
    exact ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩
  let r : Gc.Walk 5 4 := Graph.Walk.cons (2, 1) hl_21 (Graph.Walk.cons (0, 2) hl_02
    (Graph.Walk.cons (1, 2) hl_12 Graph.Walk.nil))
  have hr : r.IsPath := by
    rw [Graph.Walk.isPath_def]
    simp only [r, Graph.Walk.support_cons, Graph.Walk.support_nil]
    decide
  have hnotin : (1, 1) ∉ r.edges := by
    simp only [r, Graph.Walk.edges_cons, Graph.Walk.edges_nil]
    decide
  exact Graph.isForest_def.mp hF (Graph.Walk.cons (1, 1) hl_11 r)
    ((Graph.Walk.cons_isCycle_iff (1, 1) hl_11 r).mpr ⟨hr, hnotin⟩)

private lemma upSix_removed_3 :
    upSixAtomMolecule.removedBonds {3} = {(0, 3)} := by
  ext e
  rw [Molecule.mem_removedBonds_iff, ← Molecule.mem_bonds_iff, upSix_bonds_eq,
    upSixAtomMolecule_edgeChild, upSixAtomMolecule_edgeParent]
  constructor
  · rintro ⟨heB, hinc⟩
    have hdec : ∀ x ∈ ({(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)} : Finset (ℕ × ℕ)),
        ((∃ a ∈ ({3} : Finset ℕ), chainChild upSixChains x = some a) ∨
         (∃ a ∈ ({3} : Finset ℕ), chainParent upSixChains x = some a)) →
        x ∈ ({(0, 3)} : Finset (ℕ × ℕ)) := by
      decide
    exact hdec e heB hinc
  · intro he
    rw [Finset.mem_singleton] at he
    subst he
    decide

private lemma upSix_M1_bonds :
    (upSixAtomMolecule.cutAtoms {3}).bonds = {(0, 1), (0, 2), (1, 1), (1, 2), (2, 1)} := by
  rw [Molecule.cutAtoms_bonds, upSix_bonds_eq, upSix_removed_3]
  decide

private lemma upSix_M1_removed_2 :
    (upSixAtomMolecule.cutAtoms {3}).removedBonds {2} = {(0, 2), (1, 2)} := by
  ext e
  rw [Molecule.mem_removedBonds_iff, ← Molecule.mem_bonds_iff, upSix_M1_bonds]
  simp only [Molecule.cutAtoms_edgeChild_eq_some_iff, Molecule.cutAtoms_edgeParent_eq_some_iff,
    upSixAtomMolecule_atoms, upSixAtomMolecule_edgeChild, upSixAtomMolecule_edgeParent]
  constructor
  · rintro ⟨heB, hinc⟩
    have hdec : ∀ x ∈ ({(0, 1), (0, 2), (1, 1), (1, 2), (2, 1)} : Finset (ℕ × ℕ)),
        ((∃ a ∈ ({2} : Finset ℕ), chainChild upSixChains x = some a ∧
            a ∈ Finset.range 6 \ {3}) ∨
         (∃ a ∈ ({2} : Finset ℕ), chainParent upSixChains x = some a ∧
            a ∈ Finset.range 6 \ {3})) →
        x ∈ ({(0, 2), (1, 2)} : Finset (ℕ × ℕ)) := by
      decide
    exact hdec e heB hinc
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide

private lemma upSix_M2_bonds :
    ((upSixAtomMolecule.cutAtoms {3}).cutAtoms {2}).bonds = {(0, 1), (1, 1), (2, 1)} := by
  rw [Molecule.cutAtoms_bonds, upSix_M1_bonds, upSix_M1_removed_2]
  decide

private lemma upSix_M2_removed_1 :
    ((upSixAtomMolecule.cutAtoms {3}).cutAtoms {2}).removedBonds {1} = {(0, 1), (2, 1)} := by
  ext e
  rw [Molecule.mem_removedBonds_iff, ← Molecule.mem_bonds_iff, upSix_M2_bonds]
  simp only [Molecule.cutAtoms_edgeChild_eq_some_iff, Molecule.cutAtoms_edgeParent_eq_some_iff,
    Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms, upSixAtomMolecule_edgeChild,
    upSixAtomMolecule_edgeParent]
  constructor
  · rintro ⟨heB, hinc⟩
    have hdec : ∀ x ∈ ({(0, 1), (1, 1), (2, 1)} : Finset (ℕ × ℕ)),
        ((∃ a ∈ ({1} : Finset ℕ), (chainChild upSixChains x = some a ∧
            a ∈ Finset.range 6 \ {3}) ∧ a ∈ (Finset.range 6 \ {3}) \ {2}) ∨
         (∃ a ∈ ({1} : Finset ℕ), (chainParent upSixChains x = some a ∧
            a ∈ Finset.range 6 \ {3}) ∧ a ∈ (Finset.range 6 \ {3}) \ {2})) →
        x ∈ ({(0, 1), (2, 1)} : Finset (ℕ × ℕ)) := by
      decide
    exact hdec e heB hinc
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide

private lemma upSix_M3_bonds :
    (((upSixAtomMolecule.cutAtoms {3}).cutAtoms {2}).cutAtoms {1}).bonds = {(1, 1)} := by
  rw [Molecule.cutAtoms_bonds, upSix_M2_bonds, upSix_M2_removed_1]
  decide

theorem upSix_M3_removed_45 :
    (((upSixAtomMolecule.cutAtoms {3}).cutAtoms {2}).cutAtoms {1}).removedBonds {4, 5} =
      {(1, 1)} := by
  ext e
  rw [Molecule.mem_removedBonds_iff, ← Molecule.mem_bonds_iff, upSix_M3_bonds]
  simp only [Molecule.cutAtoms_edgeChild_eq_some_iff, Molecule.cutAtoms_edgeParent_eq_some_iff,
    Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms, upSixAtomMolecule_edgeChild,
    upSixAtomMolecule_edgeParent]
  constructor
  · rintro ⟨heB, _⟩
    exact heB
  · intro he
    rw [Finset.mem_singleton] at he
    subst he
    decide

private lemma upSix_M4_bonds :
    ((((upSixAtomMolecule.cutAtoms {3}).cutAtoms {2}).cutAtoms {1}).cutAtoms {4, 5}).bonds =
      ∅ := by
  rw [Molecule.cutAtoms_bonds, upSix_M3_bonds, upSix_M3_removed_45]
  decide

private lemma upSix_M4_removed_0 :
    ((((upSixAtomMolecule.cutAtoms {3}).cutAtoms {2}).cutAtoms {1}).cutAtoms
      {4, 5}).removedBonds {0} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  have hb := ((((upSixAtomMolecule.cutAtoms {3}).cutAtoms {2}).cutAtoms {1}).cutAtoms
    {4, 5}).removedBonds_subset_bonds {0} he
  rw [upSix_M4_bonds] at hb
  exact Finset.notMem_empty e hb

private noncomputable abbrev upSixM1 : Molecule ℕ (ℕ × ℕ) := upSixAtomMolecule.cutAtoms {3}
private noncomputable abbrev upSixM2 : Molecule ℕ (ℕ × ℕ) := upSixM1.cutAtoms {2}
private noncomputable abbrev upSixM3 : Molecule ℕ (ℕ × ℕ) := upSixM2.cutAtoms {1}
private noncomputable abbrev upSixM4 : Molecule ℕ (ℕ × ℕ) := upSixM3.cutAtoms {4, 5}
private noncomputable abbrev upSixM5 : Molecule ℕ (ℕ × ℕ) := upSixM4.cutAtoms {0}

private lemma upSix_descendants_3 :
    upSixAtomMolecule.descendants 3 = {0, 1, 2, 3, 4, 5} := by
  ext a
  rw [Molecule.mem_descendants_iff, upSixAtomMolecule_atoms, Finset.mem_range]
  have hadj_of : ∀ x y e, x < 6 → y < 6 → e ∈ chainEdgesList upSixChains →
      chainChild upSixChains e = some x → chainParent upSixChains e = some y →
      upSixAtomMolecule.parentDigraph.Adj x y := fun x y e hx hy he hc hp ↦ by
    rw [Molecule.parentDigraph_adj_iff, upSixAtomMolecule_atoms, upSixAtomMolecule_edges,
      upSixAtomMolecule_edgeChild, upSixAtomMolecule_edgeParent]
    exact ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr hy, e, List.mem_toFinset.mpr he, hc, hp⟩
  have hl01 := hadj_of 0 1 (0, 1) (by decide) (by decide) (by decide) rfl rfl
  have hl12 := hadj_of 1 2 (0, 2) (by decide) (by decide) (by decide) rfl rfl
  have hl23 := hadj_of 2 3 (0, 3) (by decide) (by decide) (by decide) rfl rfl
  have hl42 := hadj_of 4 2 (1, 2) (by decide) (by decide) (by decide) rfl rfl
  have hl54 := hadj_of 5 4 (1, 1) (by decide) (by decide) (by decide) rfl rfl
  constructor
  · rintro ⟨ha, _⟩
    interval_cases a <;> decide
  · intro ha
    have ha6 : a < 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha; omega
    refine ⟨ha6, ?_⟩
    interval_cases a
    · exact .head hl01 (.head hl12 (.single hl23))
    · exact .head hl12 (.single hl23)
    · exact .single hl23
    · exact .refl
    · exact .head hl42 (.single hl23)
    · exact .head hl54 (.head hl42 (.single hl23))

private lemma upSix_M1_degree (a : ℕ) (ha : a ∈ upSixM1.atoms) :
    upSixM1.degree a = if a = 2 then 3 else 4 := by
  have h := upSix_res_degree {3} a ha
  have ha_sdiff : a ∈ upSixAtomMolecule.atoms \ {3} := by
    simpa [upSixM1, Molecule.cutAtoms_atoms] using ha
  have hbase := upSix_base_degree a (Finset.mem_sdiff.mp ha_sdiff).1
  have hc : (upSixAtomMolecule.edges.filter (fun e ↦
      (upSixAtomMolecule.edgeChild e = some a ∧ ∃ b ∈ ({3} : Finset ℕ),
        upSixAtomMolecule.edgeParent e = some b) ∨
      (upSixAtomMolecule.edgeParent e = some a ∧ ∃ b ∈ ({3} : Finset ℕ),
        upSixAtomMolecule.edgeChild e = some b))).card = if a = 2 then 1 else 0 := by
    rw [upSixAtomMolecule_edges, upSixAtomMolecule_edgeChild, upSixAtomMolecule_edgeParent]
    rw [upSixAtomMolecule_atoms, Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
      at ha_sdiff
    rcases ha_sdiff with ⟨ha6, hne3⟩
    interval_cases a <;> first | exact absurd rfl hne3 | decide
  have ha3 : a ≠ 3 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp ha_sdiff).2
  change upSixM1.degree a + _ = _ at h
  rw [hbase, hc] at h
  split_ifs at h ⊢ <;> omega

private lemma upSix_M2_degree (a : ℕ) (ha : a ∈ upSixM2.atoms) :
    upSixM2.degree a = if a = 1 ∨ a = 4 then 3 else 4 := by
  have ha1_sdiff : a ∈ upSixM1.atoms \ {2} := by simpa [upSixM2, Molecule.cutAtoms_atoms] using ha
  have ha1 : a ∈ upSixM1.atoms := (Finset.mem_sdiff.mp ha1_sdiff).1
  have ha1' : a ∈ upSixAtomMolecule.atoms \ {3} := by
    simpa [upSixM1, Molecule.cutAtoms_atoms] using ha1
  have h1 := upSix_M1_degree a ha1
  have hc := upSixM1.cutAtoms_degree_add_card_crossBonds (S := {2}) (a := a) ha1_sdiff
  have hcongr : (upSixM1.incidentEdges a).filter (fun e ↦
      (upSixM1.edgeChild e = some a ∧ ∃ b ∈ ({2} : Finset ℕ), upSixM1.edgeParent e = some b) ∨
      (upSixM1.edgeParent e = some a ∧ ∃ b ∈ ({2} : Finset ℕ), upSixM1.edgeChild e = some b)) =
      upSixAtomMolecule.edges.filter (fun e ↦
        (upSixAtomMolecule.edgeChild e = some a ∧ ∃ b ∈ ({2} : Finset ℕ),
          upSixAtomMolecule.edgeParent e = some b) ∨
        (upSixAtomMolecule.edgeParent e = some a ∧ ∃ b ∈ ({2} : Finset ℕ),
          upSixAtomMolecule.edgeChild e = some b)) := by
    ext e
    dsimp only [upSixM1]
    rw [Finset.mem_filter, Finset.mem_filter, Molecule.cutAtoms_incidentEdges _ ha1',
      Molecule.mem_incidentEdges_iff]
    simp only [Molecule.cutAtoms_edgeChild_eq_some_iff, Molecule.cutAtoms_edgeParent_eq_some_iff]
    have h2in : (2 : ℕ) ∈ upSixAtomMolecule.atoms \ {3} := by
      rw [upSixAtomMolecule_atoms]; decide
    constructor
    · rintro ⟨⟨he, _⟩, ⟨⟨hc1, _⟩, b, hb, hp1, _⟩ | ⟨⟨hp1, _⟩, b, hb, hc1, _⟩⟩
      · exact ⟨he, Or.inl ⟨hc1, b, hb, hp1⟩⟩
      · exact ⟨he, Or.inr ⟨hp1, b, hb, hc1⟩⟩
    · rintro ⟨he, ⟨hc1, b, hb, hp1⟩ | ⟨hp1, b, hb, hc1⟩⟩
      · obtain rfl := Finset.mem_singleton.mp hb
        exact ⟨⟨he, Or.inl hc1⟩,
          Or.inl ⟨⟨hc1, ha1'⟩, 2, Finset.mem_singleton_self 2, hp1, h2in⟩⟩
      · obtain rfl := Finset.mem_singleton.mp hb
        exact ⟨⟨he, Or.inr hp1⟩,
          Or.inr ⟨⟨hp1, ha1'⟩, 2, Finset.mem_singleton_self 2, hc1, h2in⟩⟩
  have hcard : (upSixAtomMolecule.edges.filter (fun e ↦
      (upSixAtomMolecule.edgeChild e = some a ∧ ∃ b ∈ ({2} : Finset ℕ),
        upSixAtomMolecule.edgeParent e = some b) ∨
      (upSixAtomMolecule.edgeParent e = some a ∧ ∃ b ∈ ({2} : Finset ℕ),
        upSixAtomMolecule.edgeChild e = some b))).card = if a = 1 ∨ a = 4 then 1 else 0 := by
    rw [upSixAtomMolecule_edges, upSixAtomMolecule_edgeChild, upSixAtomMolecule_edgeParent]
    simp only [upSixM2, upSixM1, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms,
      Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at ha
    rcases ha with ⟨⟨ha6, hne3⟩, hne2⟩
    interval_cases a <;> first | exact absurd rfl hne2 | exact absurd rfl hne3 | decide
  have ha_ne2 : a ≠ 2 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp ha1_sdiff).2
  change upSixM2.degree a + _ = _ at hc
  rw [hcongr, hcard, h1] at hc
  split_ifs at hc ⊢ <;> omega

private lemma upSix_M3_cross_degree (a : ℕ) (ha_in : a ∈ upSixM2.atoms \ {1})
    (ha_1 : a ∈ upSixAtomMolecule.atoms \ {3}) (ha_2 : a ∈ upSixM1.atoms \ {2}) (k : ℕ)
    (hk : (upSixAtomMolecule.edges.filter (fun e ↦
      (upSixAtomMolecule.edgeChild e = some a ∧ ∃ b ∈ ({1} : Finset ℕ),
        upSixAtomMolecule.edgeParent e = some b ∧ b ∈ upSixAtomMolecule.atoms \ {3} ∧
          b ∈ upSixM1.atoms \ {2}) ∨
      (upSixAtomMolecule.edgeParent e = some a ∧ ∃ b ∈ ({1} : Finset ℕ),
        upSixAtomMolecule.edgeChild e = some b ∧ b ∈ upSixAtomMolecule.atoms \ {3} ∧
          b ∈ upSixM1.atoms \ {2}))).card = k) :
    upSixM3.degree a + k = upSixM2.degree a := by
  have hc := upSixM2.cutAtoms_degree_add_card_crossBonds (S := {1}) (a := a) ha_in
  have hcongr : (upSixM2.incidentEdges a).filter (fun e ↦
      (upSixM2.edgeChild e = some a ∧ ∃ b ∈ ({1} : Finset ℕ), upSixM2.edgeParent e = some b) ∨
      (upSixM2.edgeParent e = some a ∧ ∃ b ∈ ({1} : Finset ℕ), upSixM2.edgeChild e = some b)) =
      upSixAtomMolecule.edges.filter (fun e ↦
        (upSixAtomMolecule.edgeChild e = some a ∧ ∃ b ∈ ({1} : Finset ℕ),
          upSixAtomMolecule.edgeParent e = some b ∧ b ∈ upSixAtomMolecule.atoms \ {3} ∧
            b ∈ upSixM1.atoms \ {2}) ∨
        (upSixAtomMolecule.edgeParent e = some a ∧ ∃ b ∈ ({1} : Finset ℕ),
          upSixAtomMolecule.edgeChild e = some b ∧ b ∈ upSixAtomMolecule.atoms \ {3} ∧
            b ∈ upSixM1.atoms \ {2})) := by
    ext e
    dsimp only [upSixM2]
    rw [Finset.mem_filter, Finset.mem_filter, Molecule.cutAtoms_incidentEdges _ ha_2]
    dsimp only [upSixM1]
    rw [Molecule.cutAtoms_incidentEdges _ ha_1, Molecule.mem_incidentEdges_iff]
    simp only [Molecule.cutAtoms_edgeChild_eq_some_iff, Molecule.cutAtoms_edgeParent_eq_some_iff]
    have ha2' : a ∈ (upSixAtomMolecule.cutAtoms {3}).atoms \ {2} := ha_2
    constructor
    · rintro ⟨⟨he, _⟩, ⟨⟨⟨hc, _⟩, _⟩, b, hb, ⟨hp, hb1⟩, hb2⟩ |
          ⟨⟨⟨hp, _⟩, _⟩, b, hb, ⟨hc, hb1⟩, hb2⟩⟩
      · exact ⟨he, Or.inl ⟨hc, b, hb, hp, hb1, hb2⟩⟩
      · exact ⟨he, Or.inr ⟨hp, b, hb, hc, hb1, hb2⟩⟩
    · rintro ⟨he, ⟨hc, b, hb, hp, hb1, hb2⟩ | ⟨hp, b, hb, hc, hb1, hb2⟩⟩
      · exact ⟨⟨he, Or.inl hc⟩, Or.inl ⟨⟨⟨hc, ha_1⟩, ha2'⟩, b, hb, ⟨hp, hb1⟩, hb2⟩⟩
      · exact ⟨⟨he, Or.inr hp⟩, Or.inr ⟨⟨⟨hp, ha_1⟩, ha2'⟩, b, hb, ⟨hc, hb1⟩, hb2⟩⟩
  change upSixM3.degree a + _ = _ at hc
  rwa [hcongr, hk] at hc

private lemma upSix_M3_degree_4 : upSixM3.degree 4 = 3 := by
  have h4_1 : (4 : ℕ) ∈ upSixAtomMolecule.atoms \ {3} := by rw [upSixAtomMolecule_atoms]; decide
  have h4_2 : (4 : ℕ) ∈ upSixM1.atoms \ {2} := by
    dsimp only [upSixM1]; rw [Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  have h4_3 : (4 : ℕ) ∈ upSixM2.atoms \ {1} := by
    dsimp only [upSixM2, upSixM1]
    rw [Molecule.cutAtoms_atoms, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  have h4_2' : (4 : ℕ) ∈ upSixM2.atoms := (Finset.mem_sdiff.mp h4_3).1
  have h2 := upSix_M2_degree 4 h4_2'
  have hk := upSix_M3_cross_degree 4 h4_3 h4_1 h4_2 0 (by
    have hcongr : upSixAtomMolecule.edges.filter (fun e ↦
        (upSixAtomMolecule.edgeChild e = some 4 ∧ ∃ b ∈ ({1} : Finset ℕ),
          upSixAtomMolecule.edgeParent e = some b ∧ b ∈ upSixAtomMolecule.atoms \ {3} ∧
            b ∈ upSixM1.atoms \ {2}) ∨
        (upSixAtomMolecule.edgeParent e = some 4 ∧ ∃ b ∈ ({1} : Finset ℕ),
          upSixAtomMolecule.edgeChild e = some b ∧ b ∈ upSixAtomMolecule.atoms \ {3} ∧
            b ∈ upSixM1.atoms \ {2})) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro he
      dsimp only [upSixM1]
      rw [upSixAtomMolecule_edges, List.mem_toFinset] at he
      rw [Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms, upSixAtomMolecule_edgeChild,
        upSixAtomMolecule_edgeParent]
      have hdec : ∀ x ∈ chainEdgesList upSixChains,
          ¬ ((chainChild upSixChains x = some 4 ∧ ∃ b ∈ ({1} : Finset ℕ),
              chainParent upSixChains x = some b ∧ b ∈ Finset.range 6 \ {3} ∧
                b ∈ (Finset.range 6 \ {3}) \ {2}) ∨
            (chainParent upSixChains x = some 4 ∧ ∃ b ∈ ({1} : Finset ℕ),
              chainChild upSixChains x = some b ∧ b ∈ Finset.range 6 \ {3} ∧
                b ∈ (Finset.range 6 \ {3}) \ {2})) := by
        decide
      exact hdec e he
    rw [hcongr]; rfl)
  simp at h2; omega

private lemma upSix_M3_degree_5 : upSixM3.degree 5 = 3 := by
  have h5_1 : (5 : ℕ) ∈ upSixAtomMolecule.atoms \ {3} := by rw [upSixAtomMolecule_atoms]; decide
  have h5_2 : (5 : ℕ) ∈ upSixM1.atoms \ {2} := by
    dsimp only [upSixM1]; rw [Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  have h5_3 : (5 : ℕ) ∈ upSixM2.atoms \ {1} := by
    dsimp only [upSixM2, upSixM1]
    rw [Molecule.cutAtoms_atoms, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  have h5_2' : (5 : ℕ) ∈ upSixM2.atoms := (Finset.mem_sdiff.mp h5_3).1
  have h2 := upSix_M2_degree 5 h5_2'
  have hk := upSix_M3_cross_degree 5 h5_3 h5_1 h5_2 1 (by
    have hcongr : upSixAtomMolecule.edges.filter (fun e ↦
        (upSixAtomMolecule.edgeChild e = some 5 ∧ ∃ b ∈ ({1} : Finset ℕ),
          upSixAtomMolecule.edgeParent e = some b ∧ b ∈ upSixAtomMolecule.atoms \ {3} ∧
            b ∈ upSixM1.atoms \ {2}) ∨
        (upSixAtomMolecule.edgeParent e = some 5 ∧ ∃ b ∈ ({1} : Finset ℕ),
          upSixAtomMolecule.edgeChild e = some b ∧ b ∈ upSixAtomMolecule.atoms \ {3} ∧
            b ∈ upSixM1.atoms \ {2})) = {(2, 1)} := by
      ext e
      dsimp only [upSixM1]
      rw [Finset.mem_filter, Finset.mem_singleton, upSixAtomMolecule_edges, List.mem_toFinset,
        Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms, upSixAtomMolecule_edgeChild,
        upSixAtomMolecule_edgeParent]
      constructor
      · rintro ⟨he, hcr⟩
        have hdec : ∀ x ∈ chainEdgesList upSixChains,
            ((chainChild upSixChains x = some 5 ∧ ∃ b ∈ ({1} : Finset ℕ),
                chainParent upSixChains x = some b ∧ b ∈ Finset.range 6 \ {3} ∧
                  b ∈ (Finset.range 6 \ {3}) \ {2}) ∨
              (chainParent upSixChains x = some 5 ∧ ∃ b ∈ ({1} : Finset ℕ),
                chainChild upSixChains x = some b ∧ b ∈ Finset.range 6 \ {3} ∧
                  b ∈ (Finset.range 6 \ {3}) \ {2})) → x = (2, 1) := by
          decide
        exact hdec e he hcr
      · rintro rfl; decide
    rw [hcongr]; rfl)
  simp at h2; omega

private lemma upSix_M3_highest_4 {x : ℕ}
    (hx : x ∈ upSixM3.atoms ∩ upSixAtomMolecule.descendants 3)
    (hadj : upSixM3.parentDigraph.Adj 4 x) : False := by
  have h4_1 : (4 : ℕ) ∈ upSixAtomMolecule.atoms \ {3} := by rw [upSixAtomMolecule_atoms]; decide
  have h4_2 : (4 : ℕ) ∈ upSixM1.atoms \ {2} := by
    dsimp only [upSixM1]; rw [Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  have h4_3 : (4 : ℕ) ∈ upSixM2.atoms \ {1} := by
    dsimp only [upSixM2, upSixM1]
    rw [Molecule.cutAtoms_atoms, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  rw [Molecule.parentDigraph_adj_iff] at hadj
  obtain ⟨_, _, e, he, hc, hp⟩ := hadj
  have he' : e ∈ upSixM3.incidentEdges 4 := Molecule.mem_incidentEdges_iff.mpr ⟨he, Or.inl hc⟩
  dsimp only [upSixM3, upSixM2, upSixM1] at he' hc hp
  rw [Molecule.cutAtoms_incidentEdges _ h4_3, Molecule.cutAtoms_incidentEdges _ h4_2,
    Molecule.cutAtoms_incidentEdges _ h4_1, Molecule.mem_incidentEdges_iff] at he'
  simp only [Molecule.cutAtoms_edgeChild_eq_some_iff,
    Molecule.cutAtoms_edgeParent_eq_some_iff] at hc hp
  have hex : e ∈ upSixAtomMolecule.edges := he'.1
  have hcx : upSixAtomMolecule.edgeChild e = some 4 := hc.1.1.1
  have hpx : upSixAtomMolecule.edgeParent e = some x := hp.1.1.1
  rw [upSixAtomMolecule_edges, List.mem_toFinset] at hex
  rw [upSixAtomMolecule_edgeChild] at hcx
  rw [upSixAtomMolecule_edgeParent] at hpx
  have hdec : ∀ e ∈ chainEdgesList upSixChains,
      chainChild upSixChains e = some 4 → (chainParent upSixChains e).isSome = true →
        chainParent upSixChains e = some 2 := by decide
  have hx2 : x = 2 :=
    Option.some.inj (hpx.symm.trans (hdec e hex hcx (by simp [hpx])))
  subst hx2
  simp [upSixM3, upSixM2, Molecule.cutAtoms_atoms] at hx

private lemma upSix_M3_adj_5_4 : upSixM3.parentDigraph.Adj 5 4 := by
  have h5_1 : (5 : ℕ) ∈ upSixAtomMolecule.atoms \ {3} := by rw [upSixAtomMolecule_atoms]; decide
  have h5_2 : (5 : ℕ) ∈ upSixM1.atoms \ {2} := by
    dsimp only [upSixM1]; rw [Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  have h5_3 : (5 : ℕ) ∈ upSixM2.atoms \ {1} := by
    dsimp only [upSixM2, upSixM1]
    rw [Molecule.cutAtoms_atoms, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  rw [Molecule.parentDigraph_adj_iff]
  refine ⟨by simp [upSixM3, upSixM2, upSixM1, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms],
    by simp [upSixM3, upSixM2, upSixM1, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms],
    (1, 1), ?_, ?_, ?_⟩
  · have hinc : (1, 1) ∈ upSixM3.incidentEdges 5 := by
      dsimp only [upSixM3, upSixM2, upSixM1]
      rw [Molecule.cutAtoms_incidentEdges _ h5_3, Molecule.cutAtoms_incidentEdges _ h5_2,
        Molecule.cutAtoms_incidentEdges _ h5_1, Molecule.mem_incidentEdges_iff,
        upSixAtomMolecule_edges, upSixAtomMolecule_edgeChild]
      exact ⟨by decide, Or.inl rfl⟩
    exact (Molecule.mem_incidentEdges_iff.mp hinc).1
  · dsimp only [upSixM3, upSixM2, upSixM1]
    simp only [Molecule.cutAtoms_edgeChild_eq_some_iff, Molecule.cutAtoms_atoms,
      upSixAtomMolecule_atoms, upSixAtomMolecule_edgeChild]; decide
  · dsimp only [upSixM3, upSixM2, upSixM1]
    simp only [Molecule.cutAtoms_edgeParent_eq_some_iff, Molecule.cutAtoms_atoms,
      upSixAtomMolecule_atoms, upSixAtomMolecule_edgeParent]; decide

private lemma upSix_M2_highest_1 {x : ℕ}
    (hx : x ∈ upSixM2.atoms ∩ upSixAtomMolecule.descendants 3)
    (hadj : upSixM2.parentDigraph.Adj 1 x) : False := by
  have h1_1 : (1 : ℕ) ∈ upSixAtomMolecule.atoms \ {3} := by rw [upSixAtomMolecule_atoms]; decide
  have h1_2 : (1 : ℕ) ∈ upSixM1.atoms \ {2} := by
    dsimp only [upSixM1]; rw [Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  rw [Molecule.parentDigraph_adj_iff] at hadj
  obtain ⟨_, _, e, he, hc, hp⟩ := hadj
  have he' : e ∈ upSixM2.incidentEdges 1 := Molecule.mem_incidentEdges_iff.mpr ⟨he, Or.inl hc⟩
  dsimp only [upSixM2, upSixM1] at he' hc hp
  rw [Molecule.cutAtoms_incidentEdges _ h1_2, Molecule.cutAtoms_incidentEdges _ h1_1,
    Molecule.mem_incidentEdges_iff] at he'
  simp only [Molecule.cutAtoms_edgeChild_eq_some_iff,
    Molecule.cutAtoms_edgeParent_eq_some_iff] at hc hp
  have hex : e ∈ upSixAtomMolecule.edges := he'.1
  have hcx : upSixAtomMolecule.edgeChild e = some 1 := hc.1.1
  have hpx : upSixAtomMolecule.edgeParent e = some x := hp.1.1
  rw [upSixAtomMolecule_edges, List.mem_toFinset] at hex
  rw [upSixAtomMolecule_edgeChild] at hcx
  rw [upSixAtomMolecule_edgeParent] at hpx
  have hdec : ∀ e ∈ chainEdgesList upSixChains,
      chainChild upSixChains e = some 1 → (chainParent upSixChains e).isSome = true →
        chainParent upSixChains e = some 2 := by decide
  have hx2 : x = 2 :=
    Option.some.inj (hpx.symm.trans (hdec e hex hcx (by simp [hpx])))
  subst hx2
  simp [upSixM2, Molecule.cutAtoms_atoms] at hx

private lemma upSix_M2_not_pair_1 :
    ¬ (upSixM2.degree 1 = 3 ∧ ∃ m' ∈ upSixM2.atoms, upSixM2.degree m' = 3 ∧
      (upSixM2.parentDigraph.Adj m' 1 ∨ upSixM2.parentDigraph.Adj 1 m')) := by
  have h1_1 : (1 : ℕ) ∈ upSixAtomMolecule.atoms \ {3} := by rw [upSixAtomMolecule_atoms]; decide
  have h1_2 : (1 : ℕ) ∈ upSixM1.atoms \ {2} := by
    dsimp only [upSixM1]; rw [Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  have h4_1 : (4 : ℕ) ∈ upSixAtomMolecule.atoms \ {3} := by rw [upSixAtomMolecule_atoms]; decide
  have h4_2 : (4 : ℕ) ∈ upSixM1.atoms \ {2} := by
    dsimp only [upSixM1]; rw [Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]; decide
  rintro ⟨_, m', hm', hm'3, hadj⟩
  have hm'14 : m' = 1 ∨ m' = 4 := by
    rw [upSix_M2_degree m' hm'] at hm'3
    by_contra hnot; simp [hnot] at hm'3
  rcases hm'14 with rfl | rfl
  · rcases hadj with hadj | hadj <;> exact upSixM2.isAcyclic_parentDigraph 1 (.single hadj)
  · have hbad : upSixAtomMolecule.parentDigraph.Adj 4 1 ∨
        upSixAtomMolecule.parentDigraph.Adj 1 4 := by
      rcases hadj with h41 | h14
      · left
        rw [Molecule.parentDigraph_adj_iff] at h41
        obtain ⟨_, _, e, he, hc, hp⟩ := h41
        have he' : e ∈ upSixM2.incidentEdges 4 :=
          Molecule.mem_incidentEdges_iff.mpr ⟨he, Or.inl hc⟩
        dsimp only [upSixM2, upSixM1] at he' hc hp
        rw [Molecule.cutAtoms_incidentEdges _ h4_2, Molecule.cutAtoms_incidentEdges _ h4_1,
          Molecule.mem_incidentEdges_iff] at he'
        simp only [Molecule.cutAtoms_edgeChild_eq_some_iff,
          Molecule.cutAtoms_edgeParent_eq_some_iff] at hc hp
        exact ⟨by simp [upSixAtomMolecule_atoms], by simp [upSixAtomMolecule_atoms],
          e, he'.1, hc.1.1, hp.1.1⟩
      · right
        rw [Molecule.parentDigraph_adj_iff] at h14
        obtain ⟨_, _, e, he, hc, hp⟩ := h14
        have he' : e ∈ upSixM2.incidentEdges 1 :=
          Molecule.mem_incidentEdges_iff.mpr ⟨he, Or.inl hc⟩
        dsimp only [upSixM2, upSixM1] at he' hc hp
        rw [Molecule.cutAtoms_incidentEdges _ h1_2, Molecule.cutAtoms_incidentEdges _ h1_1,
          Molecule.mem_incidentEdges_iff] at he'
        simp only [Molecule.cutAtoms_edgeChild_eq_some_iff,
          Molecule.cutAtoms_edgeParent_eq_some_iff] at hc hp
        exact ⟨by simp [upSixAtomMolecule_atoms], by simp [upSixAtomMolecule_atoms],
          e, he'.1, hc.1.1, hp.1.1⟩
    rcases hbad with h41 | h14
    · rw [Molecule.parentDigraph_adj_iff] at h41
      obtain ⟨_, _, e, he, hc, hp⟩ := h41
      rw [upSixAtomMolecule_edges, List.mem_toFinset] at he
      rw [upSixAtomMolecule_edgeChild] at hc
      rw [upSixAtomMolecule_edgeParent] at hp
      have hdec : ∀ e ∈ chainEdgesList upSixChains,
          chainChild upSixChains e = some 4 → chainParent upSixChains e = some 1 → False := by
        decide
      exact hdec e he hc hp
    · rw [Molecule.parentDigraph_adj_iff] at h14
      obtain ⟨_, _, e, he, hc, hp⟩ := h14
      rw [upSixAtomMolecule_edges, List.mem_toFinset] at he
      rw [upSixAtomMolecule_edgeChild] at hc
      rw [upSixAtomMolecule_edgeParent] at hp
      have hdec : ∀ e ∈ chainEdgesList upSixChains,
          chainChild upSixChains e = some 1 → chainParent upSixChains e = some 4 → False := by
        decide
      exact hdec e he hc hp

/-- Explicit 5-step `UpTrace` execution of `UP` on `upSixAtomMolecule` (`[{3}, {2}, {1},
{4, 5}, {0}]`) producing `upSixAtomSpanningTree` (`main.tex` lines 4655–5196). -/
theorem upSixAtomMolecule_upTrace :
    UpTrace upSixAtomMolecule (Graph.noEdge (upSixAtomMolecule.atoms : Set ℕ) (ℕ × ℕ))
      [{3}, {2}, {1}, {4, 5}, {0}] upSixAtomSpanningTree := by
  let G₀ := Graph.noEdge (upSixAtomMolecule.atoms : Set ℕ) (ℕ × ℕ)
  have hG₀_span : G₀ ≤s upSixAtomMolecule.bondGraph :=
    ⟨Graph.noEdge_le_iff.mpr (upSixAtomMolecule.vertexSet_bondGraph ▸ Set.Subset.rfl),
      by rw [Graph.vertexSet_noEdge, upSixAtomMolecule.vertexSet_bondGraph]⟩
  have hTreeF : upSixAtomSpanningTree.IsForest := upSixAtomSpanningTree_isTree.isForest
  have hM₁_le : upSixM1.bondGraph ≤ upSixAtomMolecule.bondGraph := cutAtoms_bondGraph_le _ _
  have hM₂_le : upSixM2.bondGraph ≤ upSixAtomMolecule.bondGraph :=
    (cutAtoms_bondGraph_le _ _).trans hM₁_le
  have hM₃_le : upSixM3.bondGraph ≤ upSixAtomMolecule.bondGraph :=
    (cutAtoms_bondGraph_le _ _).trans hM₂_le
  have hM₄_le : upSixM4.bondGraph ≤ upSixAtomMolecule.bondGraph :=
    (cutAtoms_bondGraph_le _ _).trans hM₃_le
  -- Step 1: K₁ = {(0, 3)}
  have hK₁sub : ({(0, 3)} : Finset (ℕ × ℕ)) ⊆ upSixAtomMolecule.removedBonds {3} := by
    rw [upSix_removed_3]
  have hK₁disj : Disjoint E(G₀) (({(0, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rw [Graph.edgeSet_noEdge]; exact Set.empty_disjoint _
  let G₁ := augmentGraph G₀ upSixAtomMolecule (({(0, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
    hK₁disj
  have hG₁eq : G₁ = upSixAtomMolecule.bondGraph.restrict ({(0, 3)} : Set (ℕ × ℕ)) := by
    have h := augmentGraph_eq_restrict hG₀_span le_rfl
      (Finset.coe_subset.mpr (hK₁sub.trans (upSixAtomMolecule.removedBonds_subset_bonds {3})))
      hK₁disj
    dsimp only [G₁]; rw [h]; simp [G₀, Graph.edgeSet_noEdge]
  have hG₁span : G₁ ≤s upSixAtomMolecule.bondGraph := by
    rw [hG₁eq]; exact upSixAtomMolecule.bondGraph.restrict_isSpanningSubgraph _
  have hG₁F : G₁.IsForest := by
    rw [hG₁eq]
    exact isForest_restrict_mono hTreeF (fun e he ↦ by
      rw [Set.mem_singleton_iff] at he; subst he; simp [upSixTreeEdges])
  have hK₁max : ∀ e ∈ upSixAtomMolecule.removedBonds {3} \ ({(0, 3)} : Finset (ℕ × ℕ)),
      ∀ hKins : Disjoint E(G₀) ((insert e ({(0, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)),
      ¬ (augmentGraph G₀ upSixAtomMolecule _ hKins).IsForest := fun e he ↦ by
    rw [upSix_removed_3, Finset.sdiff_self] at he
    exact False.elim (Finset.notMem_empty e he)
  -- Step 2: K₂ = {(0, 2), (1, 2)}
  have hK₂sub : ({(0, 2), (1, 2)} : Finset (ℕ × ℕ)) ⊆ upSixM1.removedBonds {2} := by
    dsimp only [upSixM1]; rw [upSix_M1_removed_2]
  have hK₂disj : Disjoint E(G₁) (({(0, 2), (1, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rw [hG₁eq, Graph.edgeSet_restrict, Set.disjoint_left]
    rintro e ⟨_, heS⟩ he2
    rw [Set.mem_singleton_iff] at heS; subst heS
    exact (by decide : (0, 3) ∉ ({(0, 2), (1, 2)} : Finset (ℕ × ℕ))) he2
  let G₂ := augmentGraph G₁ upSixM1 (({(0, 2), (1, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) hK₂disj
  have hG₂eq : G₂ = upSixAtomMolecule.bondGraph.restrict
      ({(0, 3), (0, 2), (1, 2)} : Set (ℕ × ℕ)) := by
    have hKB : (({(0, 2), (1, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆
        (upSixM1.bonds : Set (ℕ × ℕ)) :=
      Finset.coe_subset.mpr (hK₂sub.trans (upSixM1.removedBonds_subset_bonds {2}))
    have h := augmentGraph_eq_restrict hG₁span hM₁_le hKB hK₂disj
    have hE₁ : E(G₁) = ({(0, 3)} : Set (ℕ × ℕ)) := by
      rw [hG₁eq, Graph.edgeSet_restrict, Molecule.edgeSet_bondGraph, upSix_bonds_eq]
      refine Set.inter_eq_right.mpr fun e he ↦ ?_
      rw [Set.mem_singleton_iff] at he; subst he; decide
    rw [hE₁] at h; dsimp only [G₂]; rw [h]; congr 1
    ext e
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have hG₂span : G₂ ≤s upSixAtomMolecule.bondGraph := by
    rw [hG₂eq]; exact upSixAtomMolecule.bondGraph.restrict_isSpanningSubgraph _
  have hG₂F : G₂.IsForest := by
    rw [hG₂eq]
    exact isForest_restrict_mono hTreeF (fun e he ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> simp [upSixTreeEdges])
  have hK₂max : ∀ e ∈ upSixM1.removedBonds {2} \ ({(0, 2), (1, 2)} : Finset (ℕ × ℕ)),
      ∀ hKins : Disjoint E(G₁) ((insert e ({(0, 2), (1, 2)} : Finset (ℕ × ℕ)) :
        Finset (ℕ × ℕ)) : Set (ℕ × ℕ)),
      ¬ (augmentGraph G₁ upSixM1 _ hKins).IsForest := fun e he ↦ by
    dsimp only [upSixM1] at he
    rw [upSix_M1_removed_2, Finset.sdiff_self] at he
    exact False.elim (Finset.notMem_empty e he)
  -- Step 3: K₃ = {(0, 1), (2, 1)}
  have hK₃sub : ({(0, 1), (2, 1)} : Finset (ℕ × ℕ)) ⊆ upSixM2.removedBonds {1} := by
    dsimp only [upSixM2, upSixM1]; rw [upSix_M2_removed_1]
  have hK₃disj : Disjoint E(G₂) (({(0, 1), (2, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rw [hG₂eq, Graph.edgeSet_restrict, Set.disjoint_left]
    rintro e ⟨_, heS⟩ he2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heS
    rcases heS with rfl | rfl | rfl <;>
      exact (by decide : _ ∉ ({(0, 1), (2, 1)} : Finset (ℕ × ℕ))) he2
  let G₃ := augmentGraph G₂ upSixM2 (({(0, 1), (2, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) hK₃disj
  have hG₃eq : G₃ = upSixAtomSpanningTree := by
    have hKB : (({(0, 1), (2, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆
        (upSixM2.bonds : Set (ℕ × ℕ)) :=
      Finset.coe_subset.mpr (hK₃sub.trans (upSixM2.removedBonds_subset_bonds {1}))
    have h := augmentGraph_eq_restrict hG₂span hM₂_le hKB hK₃disj
    have hE₂ : E(G₂) = ({(0, 3), (0, 2), (1, 2)} : Set (ℕ × ℕ)) := by
      rw [hG₂eq, Graph.edgeSet_restrict, Molecule.edgeSet_bondGraph, upSix_bonds_eq]
      refine Set.inter_eq_right.mpr fun e he ↦ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> decide
    rw [hE₂] at h; dsimp only [G₃]; rw [h, upSixAtomSpanningTree_eq]; congr 1
    ext e
    simp only [Set.mem_union, Finset.mem_coe, upSixTreeEdges, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hG₃span : G₃ ≤s upSixAtomMolecule.bondGraph := by
    rw [hG₃eq]; exact upSixAtomMolecule.bondGraph.restrict_isSpanningSubgraph _
  have hG₃F : G₃.IsForest := by rw [hG₃eq]; exact hTreeF
  have hK₃max : ∀ e ∈ upSixM2.removedBonds {1} \ ({(0, 1), (2, 1)} : Finset (ℕ × ℕ)),
      ∀ hKins : Disjoint E(G₂) ((insert e ({(0, 1), (2, 1)} : Finset (ℕ × ℕ)) :
        Finset (ℕ × ℕ)) : Set (ℕ × ℕ)),
      ¬ (augmentGraph G₂ upSixM2 _ hKins).IsForest := fun e he ↦ by
    dsimp only [upSixM2, upSixM1] at he
    rw [upSix_M2_removed_1, Finset.sdiff_self] at he
    exact False.elim (Finset.notMem_empty e he)
  -- Step 4: K₄ = ∅ on {4, 5}
  have hK₄disj : Disjoint E(G₃) ((∅ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by simp
  let G₄ := augmentGraph G₃ upSixM3 ((∅ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) hK₄disj
  have hG₄eq : G₄ = upSixAtomSpanningTree := by
    have h := augmentGraph_eq_restrict hG₃span hM₃_le
      (by rw [Finset.coe_empty]; exact Set.empty_subset _) hK₄disj
    have hE : E(G₃) ∪ ((∅ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = E(G₃) := by simp
    dsimp only [G₄]
    rw [h, hE, ← eq_restrict_of_isSpanningSubgraph hG₃span, hG₃eq]
  have hG₄span : G₄ ≤s upSixAtomMolecule.bondGraph := by
    rw [hG₄eq]; exact upSixAtomMolecule.bondGraph.restrict_isSpanningSubgraph _
  have hG₄F : G₄.IsForest := by rw [hG₄eq]; exact hTreeF
  have hK₄max : ∀ e ∈ upSixM3.removedBonds {4, 5} \ (∅ : Finset (ℕ × ℕ)),
      ∀ hKins : Disjoint E(G₃) ((insert e (∅ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)),
      ¬ (augmentGraph G₃ upSixM3 _ hKins).IsForest := fun e he hKins hF ↦ by
    have he11 : e = (1, 1) := by
      dsimp only [upSixM3, upSixM2, upSixM1] at he
      rw [Finset.sdiff_empty, upSix_M3_removed_45, Finset.mem_singleton] at he
      exact he
    subst he11
    have hF' : (augmentGraph upSixAtomSpanningTree upSixM3
        ((({(1, 1)} : Finset (ℕ × ℕ))) : Set (ℕ × ℕ))
        (by simpa [hG₃eq] using hKins)).IsForest := by
      simpa [hG₃eq] using hF
    exact upSix_step4_cycle_refute hF'
  -- Step 5: K₅ = ∅ on {0}
  have hK₅disj : Disjoint E(G₄) ((∅ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by simp
  let G₅ := augmentGraph G₄ upSixM4 ((∅ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) hK₅disj
  have hG₅eq : G₅ = upSixAtomSpanningTree := by
    have h := augmentGraph_eq_restrict hG₄span hM₄_le
      (by rw [Finset.coe_empty]; exact Set.empty_subset _) hK₅disj
    have hE : E(G₄) ∪ ((∅ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = E(G₄) := by simp
    dsimp only [G₅]
    rw [h, hE, ← eq_restrict_of_isSpanningSubgraph hG₄span, hG₄eq]
  have hG₅F : G₅.IsForest := by rw [hG₅eq]; exact hTreeF
  have hK₅max : ∀ e ∈ upSixM4.removedBonds {0} \ (∅ : Finset (ℕ × ℕ)),
      ∀ hKins : Disjoint E(G₄) ((insert e (∅ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)),
      ¬ (augmentGraph G₄ upSixM4 _ hKins).IsForest := fun e he ↦ by
    dsimp only [upSixM4, upSixM3, upSixM2, upSixM1] at he
    rw [Finset.sdiff_empty, upSix_M4_removed_0] at he
    exact False.elim (Finset.notMem_empty e he)
  -- Assemble UpBlockTrace and UpTrace
  have hM5_empty : upSixM5.atoms = ∅ := by
    simp only [upSixM5, upSixM4, upSixM3, upSixM2, upSixM1, Molecule.cutAtoms_atoms,
      upSixAtomMolecule_atoms]
    decide
  have hblock5 : UpBlockTrace upSixM4 (upSixAtomMolecule.descendants 3) G₄ [{0}] G₅ := by
    refine UpBlockTrace.stepSingle upSixM4 _ G₄ 0 ?_ ?_ ?_ ∅ (Finset.empty_subset _) hK₅disj hG₅F
      hK₅max [] G₅ (UpBlockTrace.done upSixM5 _ G₅ (by rw [hM5_empty, Finset.empty_inter]))
    · rw [upSix_descendants_3]
      simp [upSixM4, upSixM3, upSixM2, upSixM1, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]
    · intro x hx hadj
      have hx0 : x = 0 := by
        have hx' := (Finset.mem_inter.mp hx).1
        simp only [upSixM4, upSixM3, upSixM2, upSixM1, Molecule.cutAtoms_atoms,
          upSixAtomMolecule_atoms, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton] at hx'
        omega
      subst hx0
      exact upSixM4.isAcyclic_parentDigraph 0 (.single hadj)
    · rintro ⟨_, m', hm', _, hadj⟩
      have hm'0 : m' = 0 := by
        simp only [upSixM4, upSixM3, upSixM2, upSixM1, Molecule.cutAtoms_atoms,
          upSixAtomMolecule_atoms, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton] at hm'
        omega
      subst hm'0
      rcases hadj with hadj | hadj <;> exact upSixM4.isAcyclic_parentDigraph 0 (.single hadj)
  have hblock4 : UpBlockTrace upSixM3 (upSixAtomMolecule.descendants 3) G₃ [{4, 5}, {0}] G₅ := by
    refine UpBlockTrace.stepPairChild upSixM3 _ G₃ 4 5 ?_ (fun _ hx hadj ↦
      upSix_M3_highest_4 hx hadj) upSix_M3_degree_4 ?_ upSix_M3_adj_5_4 upSix_M3_degree_5 ∅
      (Finset.empty_subset _) hK₄disj hG₄F hK₄max [{0}] G₅ hblock5
    · rw [upSix_descendants_3]
      simp [upSixM3, upSixM2, upSixM1, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]
    · simp [upSixM3, upSixM2, upSixM1, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]
  have hblock3 : UpBlockTrace upSixM2 (upSixAtomMolecule.descendants 3) G₂
      [{1}, {4, 5}, {0}] G₅ := by
    refine UpBlockTrace.stepSingle upSixM2 _ G₂ 1 ?_ (fun _ hx hadj ↦ upSix_M2_highest_1 hx hadj)
      upSix_M2_not_pair_1 {(0, 1), (2, 1)} hK₃sub hK₃disj hG₃F hK₃max [{4, 5}, {0}] G₅ hblock4
    rw [upSix_descendants_3]
    simp [upSixM2, upSixM1, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]
  have h2_1 : (2 : ℕ) ∈ upSixAtomMolecule.atoms \ {3} := by rw [upSixAtomMolecule_atoms]; decide
  have hblock2 :
      UpBlockTrace upSixM1 (upSixAtomMolecule.descendants 3) G₁ [{2}, {1}, {4, 5}, {0}] G₅ := by
    refine UpBlockTrace.stepSingle upSixM1 _ G₁ 2 ?_ ?_ ?_ {(0, 2), (1, 2)} hK₂sub hK₂disj hG₂F
      hK₂max [{1}, {4, 5}, {0}] G₅ hblock3
    · rw [upSix_descendants_3]
      simp [upSixM1, Molecule.cutAtoms_atoms, upSixAtomMolecule_atoms]
    · intro x hx hadj
      rw [Molecule.parentDigraph_adj_iff] at hadj
      obtain ⟨_, _, e, he, hc, hp⟩ := hadj
      have he' : e ∈ upSixM1.incidentEdges 2 := Molecule.mem_incidentEdges_iff.mpr ⟨he, Or.inl hc⟩
      dsimp only [upSixM1] at he' hc hp
      rw [Molecule.cutAtoms_incidentEdges _ h2_1, Molecule.mem_incidentEdges_iff] at he'
      simp only [Molecule.cutAtoms_edgeChild_eq_some_iff,
        Molecule.cutAtoms_edgeParent_eq_some_iff] at hc hp
      have hex : e ∈ upSixAtomMolecule.edges := he'.1
      have hcx : upSixAtomMolecule.edgeChild e = some 2 := hc.1
      have hpx : upSixAtomMolecule.edgeParent e = some x := hp.1
      rw [upSixAtomMolecule_edges, List.mem_toFinset] at hex
      rw [upSixAtomMolecule_edgeChild] at hcx
      rw [upSixAtomMolecule_edgeParent] at hpx
      have hdec : ∀ e ∈ chainEdgesList upSixChains,
          chainChild upSixChains e = some 2 → (chainParent upSixChains e).isSome = true →
            chainParent upSixChains e = some 3 := by decide
      have hx3 : x = 3 :=
        Option.some.inj (hpx.symm.trans (hdec e hex hcx (by simp [hpx])))
      subst hx3
      simp [upSixM1, Molecule.cutAtoms_atoms] at hx
    · rintro ⟨_, m', hm', hm'3, hadj⟩
      rw [upSix_M1_degree m' hm'] at hm'3
      have hm'2 : m' = 2 := by by_contra hnot; simp [hnot] at hm'3
      subst hm'2
      rcases hadj with hadj | hadj <;> exact upSixM1.isAcyclic_parentDigraph 2 (.single hadj)
  have hblock1 :
      UpBlockTrace upSixAtomMolecule (upSixAtomMolecule.descendants 3) G₀
        [{3}, {2}, {1}, {4, 5}, {0}] G₅ := by
    refine UpBlockTrace.stepSingle upSixAtomMolecule _ G₀ 3 ?_ ?_ ?_ {(0, 3)} hK₁sub hK₁disj
      hG₁F hK₁max [{2}, {1}, {4, 5}, {0}] G₅ hblock2
    · rw [upSix_descendants_3]; simp [upSixAtomMolecule_atoms]
    · intro _ _ hadj
      rw [Molecule.parentDigraph_adj_iff] at hadj
      obtain ⟨_, _, e, he, hc, hp⟩ := hadj
      rw [upSixAtomMolecule_edges, List.mem_toFinset] at he
      rw [upSixAtomMolecule_edgeChild] at hc
      rw [upSixAtomMolecule_edgeParent] at hp
      have hdec : ∀ e ∈ chainEdgesList upSixChains,
          chainChild upSixChains e = some 3 → (chainParent upSixChains e).isSome = true →
            False := by decide
      exact hdec e he hc (by simp [hp])
    · rintro ⟨_, m', hm', hm'3, hadj⟩
      rw [upSix_base_degree m' hm'] at hm'3
      have hm'3' : m' = 3 := by by_contra hnot; simp [hnot] at hm'3
      subst hm'3'
      rcases hadj with hadj | hadj <;>
        exact upSixAtomMolecule.isAcyclic_parentDigraph 3 (.single hadj)
  have hno2 : ∀ a ∈ upSixAtomMolecule.atoms, upSixAtomMolecule.degree a ≠ 2 := fun a ha ↦ by
    rw [upSix_base_degree a ha]; split_ifs <;> omega
  have hn3 : (3 : ℕ) ∈ upSixAtomMolecule.atoms := by simp [upSixAtomMolecule_atoms]
  have hdeg3 : upSixAtomMolecule.degree 3 = 3 := by simpa using upSix_base_degree 3 hn3
  have hlow3 : ∀ a ∈ upSixAtomMolecule.atoms, upSixAtomMolecule.degree a = 3 →
      ¬ Relation.TransGen upSixAtomMolecule.parentDigraph.Adj a 3 := fun a ha hda hadj ↦ by
    rw [upSix_base_degree a ha] at hda
    have ha3 : a = 3 := by by_contra hne; simp [hne] at hda
    subst ha3
    exact upSixAtomMolecule.isAcyclic_parentDigraph 3 hadj
  have hup_tail : UpTrace (residualMolecule upSixAtomMolecule [{3}, {2}, {1}, {4, 5}, {0}]) G₅
      [] upSixAtomSpanningTree := by
    have hres_eq : residualMolecule upSixAtomMolecule [{3}, {2}, {1}, {4, 5}, {0}] = upSixM5 := rfl
    rw [hres_eq, hG₅eq]
    exact UpTrace.nil upSixM5 upSixAtomSpanningTree hM5_empty
  have hres := UpTrace.cutBlock upSixAtomMolecule G₀ 3 hno2 hn3 (Or.inl ⟨hdeg3, hlow3⟩)
    [{3}, {2}, {1}, {4, 5}, {0}] [] G₅ upSixAtomSpanningTree hblock1 hup_tail
  simpa using hres

end UpSixAtomWitness

end Papers.arxiv_2609_38061
