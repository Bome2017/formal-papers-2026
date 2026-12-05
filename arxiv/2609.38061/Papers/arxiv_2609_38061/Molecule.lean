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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.Graph.Tree

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain

/-!
# Molecules, Bond Multigraphs, Causal Digraphs, and Order Sets

This module formalizes hard-sphere collision molecules `M = (ℳ, ℰ, 𝒫, ℒ)` following
Section 2.1 (`Definition [Molecule]`) of Bruned–Clarisse (`arXiv:2609.38061`), backing each
molecule with canonical upstream `Graph α β` (`bondGraph`) and `Digraph α` (`parentDigraph`)
carriers.

## Main declarations

* `ParticleLine`, `IsParticleEdgeChain`, `Molecule`: admissible finite collision molecules with
  layers, top/bottom edge incidences, free/fixed ends, acyclic parent-child digraph, particle
  lines, and initial links.
* `Molecule.bondGraph`, `Molecule.parentDigraph`: canonical multigraph and acyclic digraph
  representations of bonds and child-to-parent causal relations.
* `Molecule.bonds`, `Molecule.fixedEndsAt`, `Molecule.degree`: bond classification and atom
  degree (`#bonds + #free ends = 4 - #fixed ends`).
* `Molecule.descendants`, `Molecule.ancestors`, `Molecule.ancestorsIn`, `Molecule.descendantsIn`,
  `Molecule.exists_lowest_in`, `Molecule.exists_highest_in`: descendant sets `S_n`, ancestor sets
  `Z_n`, and extremal-atom existence in nonempty subsets.

## Source correspondence

* Section 2.1, `Definition [Molecule]` (`main.tex` lines 1368–1414): `ParticleLine`, `Molecule`,
  `Molecule.degree`, `Molecule.descendants`, `Molecule.ancestors`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_38061

open Set Relation
open scoped Graph

/-! ### Particle lines and admissible molecules -/

/-- A particle line `p ∈ 𝒫` consisting of a list of edges traversed from bottom to top together
with its starting layer `lowerLayer` (`ℓ₁(p)`) and ending layer `upperLayer` (`ℓ₂(p)`). -/
@[ext]
structure ParticleLine (β : Type*) where
  /-- Ordered list of edges forming the particle line from bottom end to top end. -/
  edges : List β
  /-- Starting layer `ℓ₁(p)`. -/
  lowerLayer : ℕ
  /-- Terminating layer `ℓ₂(p)`. -/
  upperLayer : ℕ
  deriving DecidableEq

/-- Predicate that a list of edges `L` forms a particle-line chain: either a singleton empty end
`[e]` with both endpoints `none`, or a nonempty chain starting with a bottom end
(`edgeChild = none`), ending with a top end (`edgeParent = none`), where every edge is incident to
at least one atom and consecutive edges `(x, y)` satisfy
`∃ a, edgeParent x = some a ∧ edgeChild y = some a`. -/
def IsParticleEdgeChain {α β : Type*} (edgeChild edgeParent : β → Option α) (L : List β) :
    Prop :=
  L ≠ [] ∧
    ((∃ e, L = [e] ∧ edgeChild e = none ∧ edgeParent e = none) ∨
      ((∀ h : L ≠ [], edgeChild (L.head h) = none) ∧
        (∀ h : L ≠ [], edgeParent (L.getLast h) = none) ∧
        List.IsChain (fun x y ↦ ∃ a, edgeParent x = some a ∧ edgeChild y = some a) L ∧
        ∀ e ∈ L, (edgeChild e).isSome ∨ (edgeParent e).isSome))

/-- Admissible finite collision molecule `M = (ℳ, ℰ, 𝒫, ℒ)` (`Definition [Molecule]`). Each edge
`e ∈ edges` has an optional child endpoint `edgeChild e` (where `e` is a top edge) and optional
parent endpoint `edgeParent e` (where `e` is a bottom edge); ends have at least one `none`
endpoint and carry `edgeFixed e`. -/
structure Molecule (α β : Type*) where
  /-- Finite set of atoms `ℳ`. -/
  atoms : Finset α
  /-- Finite set of edges `ℰ`. -/
  edges : Finset β
  /-- Minimum layer bound `ℓ̲`. -/
  minLayer : ℕ
  /-- Maximum layer bound `ℓ`. -/
  maxLayer : ℕ
  /-- Minimum layer does not exceed maximum layer. -/
  minLayer_le_maxLayer : minLayer ≤ maxLayer
  /-- Layer assignment `ℓ[n]` on atoms. -/
  layer : α → ℕ
  /-- Every atom's layer lies in `[minLayer, maxLayer]`. -/
  layer_mem_Icc : ∀ a ∈ atoms, minLayer ≤ layer a ∧ layer a ≤ maxLayer
  /-- Child endpoint of an edge (the atom for which `e` is a top edge), or `none`. -/
  edgeChild : β → Option α
  /-- Parent endpoint of an edge (the atom for which `e` is a bottom edge), or `none`. -/
  edgeParent : β → Option α
  /-- Fixed-end flag on edges (`true` for fixed ends, `false` for free ends and bonds). -/
  edgeFixed : β → Bool
  /-- Any child endpoint of an actual edge belongs to `atoms`. -/
  edgeChild_mem : ∀ e ∈ edges, ∀ a, edgeChild e = some a → a ∈ atoms
  /-- Any parent endpoint of an actual edge belongs to `atoms`. -/
  edgeParent_mem : ∀ e ∈ edges, ∀ a, edgeParent e = some a → a ∈ atoms
  /-- Bonds (`isSome ∧ isSome`) are never marked fixed. -/
  bond_not_fixed : ∀ e ∈ edges, (edgeChild e).isSome → (edgeParent e).isSome →
    edgeFixed e = false
  /-- Empty ends (`none ∧ none`) are free by convention. -/
  emptyEnd_free : ∀ e ∈ edges, edgeChild e = none → edgeParent e = none → edgeFixed e = false
  /-- Admissibility (1a): every atom has exactly two top edges. -/
  ncard_topEdges : ∀ a ∈ atoms, {e ∈ (edges : Set β) | edgeChild e = some a}.ncard = 2
  /-- Admissibility (1b): every atom has exactly two bottom edges. -/
  ncard_bottomEdges : ∀ a ∈ atoms, {e ∈ (edges : Set β) | edgeParent e = some a}.ncard = 2
  /-- Admissibility (2): the parent-child relation contains no directed cycle. -/
  parentDigraph_isAcyclic :
    (⟨fun x y ↦ x ∈ atoms ∧ y ∈ atoms ∧
      ∃ e ∈ edges, edgeChild e = some x ∧ edgeParent e = some y⟩ : Digraph α).IsAcyclic
  /-- Admissibility (3): if `p` is a parent of `c`, then `layer c ≤ layer p`. -/
  layer_le_of_bond : ∀ e ∈ edges, ∀ c p,
    edgeChild e = some c → edgeParent e = some p → layer c ≤ layer p
  /-- Collection of particle lines `𝒫`. -/
  particleLines : Finset (ParticleLine β)
  /-- Every particle line uses edges of `ℰ` and forms a valid particle-line chain. -/
  particleLines_valid : ∀ p ∈ particleLines,
    (∀ e ∈ p.edges, e ∈ edges) ∧
    p.edges.Nodup ∧
    IsParticleEdgeChain edgeChild edgeParent p.edges ∧
    minLayer ≤ p.lowerLayer ∧ p.lowerLayer ≤ p.upperLayer ∧ p.upperLayer ≤ maxLayer ∧
    ∀ a, (∃ e ∈ p.edges, edgeChild e = some a ∨ edgeParent e = some a) →
      p.lowerLayer ≤ layer a ∧ layer a ≤ p.upperLayer
  /-- Every edge `e ∈ ℰ` belongs to a unique particle line `p ∈ 𝒫`. -/
  edge_mem_unique_particleLine : ∀ e ∈ edges, ∃! p, p ∈ particleLines ∧ e ∈ p.edges
  /-- Collection of initial links `ℒ`. -/
  initialLinks : Finset (β × β)
  /-- Every initial link joins two bottom ends starting at `minLayer`. -/
  initialLinks_valid : ∀ link ∈ initialLinks,
    link.1 ∈ edges ∧ link.2 ∈ edges ∧
    edgeChild link.1 = none ∧ edgeChild link.2 = none ∧
    (∃ p₁ ∈ particleLines, link.1 ∈ p₁.edges ∧ p₁.lowerLayer = minLayer) ∧
    (∃ p₂ ∈ particleLines, link.2 ∈ p₂.edges ∧ p₂.lowerLayer = minLayer)

namespace Molecule

variable {α β : Type*}

section BasicPredicates

/-- Whether edge `e` is a bond in `M` (incident to both a child atom and a parent atom). -/
def isBond (M : Molecule α β) (e : β) : Prop :=
  e ∈ M.edges ∧ (M.edgeChild e).isSome ∧ (M.edgeParent e).isSome

@[simp]
theorem isBond_def (M : Molecule α β) (e : β) :
    M.isBond e ↔ e ∈ M.edges ∧ (M.edgeChild e).isSome ∧ (M.edgeParent e).isSome := Iff.rfl

/-- The set of bonds of `M`. -/
def bonds (M : Molecule α β) : Finset β :=
  M.edges.filter (fun e ↦ (M.edgeChild e).isSome ∧ (M.edgeParent e).isSome)

@[simp]
theorem mem_bonds_iff {M : Molecule α β} {e : β} : e ∈ M.bonds ↔ M.isBond e := by
  simp [bonds, isBond]

/-- Whether edge `e` is a proper end of `M` (incident to exactly one atom). -/
def isEnd (M : Molecule α β) (e : β) : Prop :=
  e ∈ M.edges ∧
    ((M.edgeChild e = none ∧ (M.edgeParent e).isSome) ∨
      ((M.edgeChild e).isSome ∧ M.edgeParent e = none))

@[simp]
theorem isEnd_def {M : Molecule α β} {e : β} :
    M.isEnd e ↔ e ∈ M.edges ∧ ((M.edgeChild e = none ∧ (M.edgeParent e).isSome) ∨
      ((M.edgeChild e).isSome ∧ M.edgeParent e = none)) := Iff.rfl

/-- Whether edge `e` is an empty end of `M` (incident to no atom). -/
def isEmptyEnd (M : Molecule α β) (e : β) : Prop :=
  e ∈ M.edges ∧ M.edgeChild e = none ∧ M.edgeParent e = none

@[simp]
theorem isEmptyEnd_def {M : Molecule α β} {e : β} :
    M.isEmptyEnd e ↔ e ∈ M.edges ∧ M.edgeChild e = none ∧ M.edgeParent e = none := Iff.rfl

/-- Whether edge `e` is a free end (including empty ends, by convention). -/
def isFreeEnd (M : Molecule α β) (e : β) : Prop :=
  e ∈ M.edges ∧ ¬ M.isBond e ∧ M.edgeFixed e = false

theorem isFreeEnd_def {M : Molecule α β} {e : β} :
    M.isFreeEnd e ↔ e ∈ M.edges ∧ ¬ M.isBond e ∧ M.edgeFixed e = false := Iff.rfl

/-- Whether edge `e` is a fixed end. -/
def isFixedEnd (M : Molecule α β) (e : β) : Prop :=
  e ∈ M.edges ∧ ¬ M.isBond e ∧ M.edgeFixed e = true

theorem isFixedEnd_def {M : Molecule α β} {e : β} :
    M.isFixedEnd e ↔ e ∈ M.edges ∧ ¬ M.isBond e ∧ M.edgeFixed e = true := Iff.rfl

/-- Whether edge `e` is a top fixed end at atom `a`. -/
def isTopFixedEnd (M : Molecule α β) (e : β) (a : α) : Prop :=
  e ∈ M.edges ∧ M.edgeChild e = some a ∧ M.edgeParent e = none ∧ M.edgeFixed e = true

theorem isTopFixedEnd_def {M : Molecule α β} {e : β} {a : α} :
    M.isTopFixedEnd e a ↔
      e ∈ M.edges ∧ M.edgeChild e = some a ∧ M.edgeParent e = none ∧ M.edgeFixed e = true :=
  Iff.rfl

/-- Whether edge `e` is a bottom fixed end at atom `a`. -/
def isBottomFixedEnd (M : Molecule α β) (e : β) (a : α) : Prop :=
  e ∈ M.edges ∧ M.edgeChild e = none ∧ M.edgeParent e = some a ∧ M.edgeFixed e = true

theorem isBottomFixedEnd_def {M : Molecule α β} {e : β} {a : α} :
    M.isBottomFixedEnd e a ↔
      e ∈ M.edges ∧ M.edgeChild e = none ∧ M.edgeParent e = some a ∧ M.edgeFixed e = true :=
  Iff.rfl

/-- Whether `M` has no top fixed end (`Definition` of UP). -/
def noTopFixedEnd (M : Molecule α β) : Prop :=
  ∀ e a, ¬ M.isTopFixedEnd e a

theorem noTopFixedEnd_def {M : Molecule α β} :
    M.noTopFixedEnd ↔ ∀ e a, ¬ M.isTopFixedEnd e a := Iff.rfl

/-- Whether `M` has no bottom fixed end (`Definition` of DOWN). -/
def noBottomFixedEnd (M : Molecule α β) : Prop :=
  ∀ e a, ¬ M.isBottomFixedEnd e a

theorem noBottomFixedEnd_def {M : Molecule α β} :
    M.noBottomFixedEnd ↔ ∀ e a, ¬ M.isBottomFixedEnd e a := Iff.rfl

/-- Edges of `M` incident to atom `a` (either as top edge or as bottom edge). -/
def incidentEdges [DecidableEq α] (M : Molecule α β) (a : α) : Finset β :=
  M.edges.filter (fun e ↦ M.edgeChild e = some a ∨ M.edgeParent e = some a)

@[simp]
theorem mem_incidentEdges_iff [DecidableEq α] {M : Molecule α β} {a : α} {e : β} :
    e ∈ M.incidentEdges a ↔ e ∈ M.edges ∧ (M.edgeChild e = some a ∨ M.edgeParent e = some a) := by
  simp [incidentEdges]

/-- In a valid molecule, no edge has the same atom as both child and parent. -/
theorem edgeChild_ne_edgeParent (M : Molecule α β) {e : β} (he : e ∈ M.edges) {a b : α}
    (hc : M.edgeChild e = some a) (hp : M.edgeParent e = some b) : a ≠ b := by
  rintro rfl
  have ha := M.edgeChild_mem e he a hc
  exact M.parentDigraph_isAcyclic a (.single ⟨ha, ha, e, he, hc, hp⟩)

/-- Top and bottom incident edge sets at any atom `a` are disjoint. -/
theorem disjoint_top_bottom_edges [DecidableEq α] (M : Molecule α β) (a : α) :
    Disjoint (M.edges.filter (fun e ↦ M.edgeChild e = some a))
      (M.edges.filter (fun e ↦ M.edgeParent e = some a)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [Finset.mem_filter] at he1 he2
  exact M.edgeChild_ne_edgeParent he1.1 he1.2 he2.2 rfl

/-- Every atom `a ∈ M.atoms` has exact top-edge cardinality `2`. -/
theorem card_topEdges [DecidableEq α] (M : Molecule α β) {a : α} (ha : a ∈ M.atoms) :
    (M.edges.filter (fun e ↦ M.edgeChild e = some a)).card = 2 := by
  have h := M.ncard_topEdges a ha
  rw [← Set.ncard_coe_finset]
  simpa only [Finset.coe_filter, Finset.mem_coe] using h

/-- Every atom `a ∈ M.atoms` has exact bottom-edge cardinality `2`. -/
theorem card_bottomEdges [DecidableEq α] (M : Molecule α β) {a : α} (ha : a ∈ M.atoms) :
    (M.edges.filter (fun e ↦ M.edgeParent e = some a)).card = 2 := by
  have h := M.ncard_bottomEdges a ha
  rw [← Set.ncard_coe_finset]
  simpa only [Finset.coe_filter, Finset.mem_coe] using h

/-- Every atom `a ∈ M.atoms` has exact total incidence cardinality `4`. -/
theorem card_incidentEdges_eq_four [DecidableEq α] (M : Molecule α β) {a : α}
    (ha : a ∈ M.atoms) : (M.incidentEdges a).card = 4 := by
  classical
  have hunion : M.incidentEdges a =
      M.edges.filter (fun e ↦ M.edgeChild e = some a) ∪
        M.edges.filter (fun e ↦ M.edgeParent e = some a) := by
    ext e; simp [incidentEdges, and_or_left]
  rw [hunion, Finset.card_union_of_disjoint (M.disjoint_top_bottom_edges a),
    M.card_topEdges ha, M.card_bottomEdges ha]

/-- Fixed ends incident to atom `a`. -/
def fixedEndsAt [DecidableEq α] (M : Molecule α β) (a : α) : Finset β :=
  (M.incidentEdges a).filter (fun e ↦ M.edgeFixed e = true)

/-- Non-fixed (bonds and free ends) edges incident to atom `a`. -/
def nonFixedIncidentEdges [DecidableEq α] (M : Molecule α β) (a : α) : Finset β :=
  (M.incidentEdges a).filter (fun e ↦ M.edgeFixed e = false)

@[simp]
theorem mem_nonFixedIncidentEdges_iff [DecidableEq α] {M : Molecule α β} {a : α} {e : β} :
    e ∈ M.nonFixedIncidentEdges a ↔ e ∈ M.incidentEdges a ∧ M.edgeFixed e = false := by
  simp [nonFixedIncidentEdges]

/-- **Degree of an atom**: number of incident bonds plus free ends (excluding fixed ends). -/
def degree [DecidableEq α] (M : Molecule α β) (a : α) : ℕ :=
  (M.nonFixedIncidentEdges a).card

theorem degree_def [DecidableEq α] (M : Molecule α β) (a : α) :
    M.degree a = (M.nonFixedIncidentEdges a).card := rfl

/-- For every atom `a ∈ M.atoms`, `M.degree a + (M.fixedEndsAt a).card = 4`. -/
theorem degree_add_card_fixedEndsAt [DecidableEq α] (M : Molecule α β) {a : α}
    (ha : a ∈ M.atoms) : M.degree a + (M.fixedEndsAt a).card = 4 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := M.incidentEdges a)
    (p := fun e ↦ M.edgeFixed e = false)
  have hfilt : (M.incidentEdges a).filter (fun e ↦ ¬ M.edgeFixed e = false) =
      M.fixedEndsAt a := by
    ext e; simp [fixedEndsAt, Bool.not_eq_false]
  rw [hfilt] at hpart
  rw [degree_def, nonFixedIncidentEdges, hpart, M.card_incidentEdges_eq_four ha]

theorem degree_le_four [DecidableEq α] (M : Molecule α β) {a : α} (ha : a ∈ M.atoms) :
    M.degree a ≤ 4 := by
  have h := M.degree_add_card_fixedEndsAt ha; omega

/-- Every fixed end incident to `a` is indeed non-bond and has `edgeFixed = true`. -/
@[simp]
theorem mem_fixedEndsAt_iff [DecidableEq α] {M : Molecule α β} {a : α} {e : β} :
    e ∈ M.fixedEndsAt a ↔ e ∈ M.edges ∧
      (M.edgeChild e = some a ∨ M.edgeParent e = some a) ∧ M.edgeFixed e = true := by
  simp [fixedEndsAt, incidentEdges, and_assoc]

/-- Bonds incident to atom `a`. -/
def incidentBonds [DecidableEq α] (M : Molecule α β) (a : α) : Finset β :=
  (M.incidentEdges a).filter (fun e ↦ (M.edgeChild e).isSome ∧ (M.edgeParent e).isSome)

@[simp]
theorem mem_incidentBonds_iff [DecidableEq α] {M : Molecule α β} {a : α} {e : β} :
    e ∈ M.incidentBonds a ↔
      e ∈ M.incidentEdges a ∧ (M.edgeChild e).isSome ∧ (M.edgeParent e).isSome := by
  simp [incidentBonds, and_assoc]

/-- Free ends incident to atom `a`. -/
def freeEndsAt [DecidableEq α] (M : Molecule α β) (a : α) : Finset β :=
  (M.incidentEdges a).filter (fun e ↦
    ¬ ((M.edgeChild e).isSome ∧ (M.edgeParent e).isSome) ∧ M.edgeFixed e = false)

@[simp]
theorem mem_freeEndsAt_iff [DecidableEq α] {M : Molecule α β} {a : α} {e : β} :
    e ∈ M.freeEndsAt a ↔ e ∈ M.incidentEdges a ∧
      ¬ ((M.edgeChild e).isSome ∧ (M.edgeParent e).isSome) ∧ M.edgeFixed e = false := by
  simp [freeEndsAt, and_assoc]

/-- Decomposition of `degree`: `M.degree a = (M.incidentBonds a).card + (M.freeEndsAt a).card`. -/
theorem degree_eq_card_bonds_add_card_freeEnds [DecidableEq α] (M : Molecule α β) (a : α) :
    M.degree a = (M.incidentBonds a).card + (M.freeEndsAt a).card := by
  classical
  rw [degree_def, nonFixedIncidentEdges, incidentBonds, freeEndsAt]
  have hsplit : (M.incidentEdges a).filter (fun e ↦ M.edgeFixed e = false) =
      (M.incidentEdges a).filter (fun e ↦ (M.edgeChild e).isSome ∧ (M.edgeParent e).isSome) ∪
      (M.incidentEdges a).filter (fun e ↦ ¬ ((M.edgeChild e).isSome ∧ (M.edgeParent e).isSome) ∧
        M.edgeFixed e = false) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, mem_incidentEdges_iff]
    constructor
    · rintro ⟨⟨he, hinc⟩, hfix⟩
      by_cases hb : (M.edgeChild e).isSome ∧ (M.edgeParent e).isSome
      · exact Or.inl ⟨⟨he, hinc⟩, hb⟩
      · exact Or.inr ⟨⟨he, hinc⟩, hb, hfix⟩
    · rintro (⟨⟨he, hinc⟩, hc, hp⟩ | ⟨⟨he, hinc⟩, _, hfix⟩)
      · exact ⟨⟨he, hinc⟩, M.bond_not_fixed e he hc hp⟩
      · exact ⟨⟨he, hinc⟩, hfix⟩
  have hdisj : Disjoint
      ((M.incidentEdges a).filter (fun e ↦ (M.edgeChild e).isSome ∧ (M.edgeParent e).isSome))
      ((M.incidentEdges a).filter (fun e ↦ ¬ ((M.edgeChild e).isSome ∧ (M.edgeParent e).isSome) ∧
        M.edgeFixed e = false)) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

end BasicPredicates

/-! ### Canonical `Graph α β` and `Digraph α` carriers -/

section CanonicalCarriers

/-- The canonical undirected multigraph `M.bondGraph : Graph α β` on vertex set `M.atoms` and
edge set `M.bonds`. Parallel bonds between the same pair of atoms retain distinct edge identities
in `β`. -/
def bondGraph (M : Molecule α β) : Graph α β where
  vertexSet := (M.atoms : Set α)
  IsLink e x y := e ∈ M.edges ∧
    ((M.edgeChild e = some x ∧ M.edgeParent e = some y) ∨
     (M.edgeChild e = some y ∧ M.edgeParent e = some x))
  isLink_symm _ _ := { symm _ _ h := ⟨h.1, h.2.symm⟩ }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1.2 with ⟨hc1, hp1⟩ | ⟨hc1, hp1⟩ <;> rcases h2.2 with ⟨hc2, hp2⟩ | ⟨hc2, hp2⟩
    · left; exact Option.some.inj (hc1.symm.trans hc2)
    · right; exact Option.some.inj (hc1.symm.trans hc2)
    · right; exact Option.some.inj (hp1.symm.trans hp2)
    · left; exact Option.some.inj (hp1.symm.trans hp2)
  left_mem_of_isLink e x y h := by
    rcases h.2 with ⟨hc, _⟩ | ⟨_, hp⟩
    · exact M.edgeChild_mem e h.1 x hc
    · exact M.edgeParent_mem e h.1 x hp

@[simp]
theorem vertexSet_bondGraph (M : Molecule α β) : V(M.bondGraph) = (M.atoms : Set α) := rfl

@[simp]
theorem bondGraph_isLink_iff (M : Molecule α β) {e : β} {x y : α} :
    M.bondGraph.IsLink e x y ↔ e ∈ M.edges ∧
      ((M.edgeChild e = some x ∧ M.edgeParent e = some y) ∨
       (M.edgeChild e = some y ∧ M.edgeParent e = some x)) := Iff.rfl

@[simp]
theorem edgeSet_bondGraph (M : Molecule α β) : E(M.bondGraph) = (M.bonds : Set β) := by
  ext e
  simp only [Graph.edgeSet_eq_setOfPred_exists_isLink, Set.mem_ofPred_eq, bondGraph_isLink_iff,
    Finset.mem_coe, mem_bonds_iff, isBond_def]
  constructor
  · rintro ⟨x, y, he, ⟨hc, hp⟩ | ⟨hc, hp⟩⟩ <;>
      exact ⟨he, by simp [hc], by simp [hp]⟩
  · rintro ⟨he, hc, hp⟩
    obtain ⟨c, hce⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨p, hpe⟩ := Option.isSome_iff_exists.mp hp
    exact ⟨c, p, he, Or.inl ⟨hce, hpe⟩⟩

/-- Finite vertex set witness for `M.bondGraph`. -/
theorem finite_vertexSet_bondGraph (M : Molecule α β) : Finite V(M.bondGraph) := by
  rw [vertexSet_bondGraph]; exact M.atoms.finite_toSet

/-- Finite edge set witness for `M.bondGraph`. -/
theorem finite_edgeSet_bondGraph (M : Molecule α β) : Finite E(M.bondGraph) := by
  rw [edgeSet_bondGraph]; exact M.bonds.finite_toSet

/-- `M.bondGraph` is loopless since the parent-child relation is acyclic. -/
theorem loopless_bondGraph (M : Molecule α β) : M.bondGraph.Loopless where
  not_isLoopAt e x hl := by
    rw [← Graph.isLink_self_iff, bondGraph_isLink_iff] at hl
    rcases hl.2 with ⟨hc, hp⟩ | ⟨hc, hp⟩ <;>
      exact M.edgeChild_ne_edgeParent hl.1 hc hp rfl

/-- Adjacency in `M.bondGraph` characterizes adjacent atoms via bonds. -/
theorem bondGraph_adj_iff (M : Molecule α β) {x y : α} :
    M.bondGraph.Adj x y ↔ ∃ e ∈ M.edges,
      (M.edgeChild e = some x ∧ M.edgeParent e = some y) ∨
      (M.edgeChild e = some y ∧ M.edgeParent e = some x) := by
  simp [Graph.Adj, bondGraph_isLink_iff]

/-- The bond-graph incidence set at `a` equals the incident bond finset coerced to a set. -/
theorem incidenceSet_bondGraph [DecidableEq α] (M : Molecule α β) (a : α) :
    M.bondGraph.incidenceSet a = (M.incidentBonds a : Set β) := by
  ext e
  simp only [Graph.mem_incidenceSet, Graph.Inc, bondGraph_isLink_iff, incidentBonds, Finset.mem_coe,
    Finset.mem_filter, mem_incidentEdges_iff]
  constructor
  · rintro ⟨y, he, ⟨hc, hp⟩ | ⟨hc, hp⟩⟩
    · exact ⟨⟨he, Or.inl hc⟩, by simp [hc], by simp [hp]⟩
    · exact ⟨⟨he, Or.inr hp⟩, by simp [hc], by simp [hp]⟩
  · rintro ⟨⟨he, hc | hp⟩, hcs, hps⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hps
      exact ⟨y, he, Or.inl ⟨hc, hy⟩⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hcs
      exact ⟨y, he, Or.inr ⟨hy, hp⟩⟩

/-- Bond-graph degree matches the incident-bond count, so `M.degree a` splits as
`M.bondGraph.degree a + (M.freeEndsAt a).card`. -/
theorem bondGraph_degree_eq [DecidableEq α] (M : Molecule α β) (a : α) :
    M.bondGraph.degree a = (M.incidentBonds a).card := by
  have hfin : (M.bondGraph.incidenceSet a).Finite := by
    rw [M.incidenceSet_bondGraph a]; exact (M.incidentBonds a).finite_toSet
  have hloop : M.bondGraph.loopSet a = ∅ := by
    ext e; simp [(M.loopless_bondGraph).not_isLoopAt]
  rw [Graph.degree_eq_ncard_add_ncard hfin, hloop, Set.ncard_empty, add_zero,
    M.incidenceSet_bondGraph a, Set.ncard_coe_finset]

theorem degree_eq_bondGraph_degree_add_card_freeEnds [DecidableEq α] (M : Molecule α β) (a : α) :
    M.degree a = M.bondGraph.degree a + (M.freeEndsAt a).card := by
  rw [M.degree_eq_card_bonds_add_card_freeEnds, M.bondGraph_degree_eq]

/-- The canonical parent-child directed graph `M.parentDigraph : Digraph α`, where an arc `x → y`
means `y` is a parent of `x` along some bond in `M`. -/
def parentDigraph (M : Molecule α β) : Digraph α where
  Adj x y := x ∈ M.atoms ∧ y ∈ M.atoms ∧
    ∃ e ∈ M.edges, M.edgeChild e = some x ∧ M.edgeParent e = some y

@[simp]
theorem parentDigraph_adj_iff (M : Molecule α β) {x y : α} :
    M.parentDigraph.Adj x y ↔ x ∈ M.atoms ∧ y ∈ M.atoms ∧
      ∃ e ∈ M.edges, M.edgeChild e = some x ∧ M.edgeParent e = some y := Iff.rfl

/-- `M.parentDigraph` is acyclic (`Digraph.IsAcyclic`). -/
theorem isAcyclic_parentDigraph (M : Molecule α β) : M.parentDigraph.IsAcyclic :=
  M.parentDigraph_isAcyclic

/-- Every directed arc of `M.parentDigraph` gives an undirected adjacency in `M.bondGraph`. -/
theorem bondGraph_adj_of_parentDigraph {M : Molecule α β} {x y : α}
    (h : M.parentDigraph.Adj x y) : M.bondGraph.Adj x y := by
  rw [M.parentDigraph_adj_iff] at h
  rw [M.bondGraph_adj_iff]
  obtain ⟨_, _, e, he, hc, hp⟩ := h
  exact ⟨e, he, Or.inl ⟨hc, hp⟩⟩

/-- Symmetric decomposition: undirected adjacency in `M.bondGraph` equals `parentDigraph` in one
direction or the other. -/
theorem bondGraph_adj_iff_parentDigraph (M : Molecule α β) {x y : α} :
    M.bondGraph.Adj x y ↔ M.parentDigraph.Adj x y ∨ M.parentDigraph.Adj y x := by
  rw [M.bondGraph_adj_iff, M.parentDigraph_adj_iff, M.parentDigraph_adj_iff]
  constructor
  · rintro ⟨e, he, ⟨hc, hp⟩ | ⟨hc, hp⟩⟩
    · exact Or.inl ⟨M.edgeChild_mem e he x hc, M.edgeParent_mem e he y hp, e, he, hc, hp⟩
    · exact Or.inr ⟨M.edgeChild_mem e he y hc, M.edgeParent_mem e he x hp, e, he, hc, hp⟩
  · rintro (⟨_, _, e, he, hc, hp⟩ | ⟨_, _, e, he, hc, hp⟩)
    · exact ⟨e, he, Or.inl ⟨hc, hp⟩⟩
    · exact ⟨e, he, Or.inr ⟨hc, hp⟩⟩

/-- Every nonempty `S ⊆ M.atoms` possesses a lowest atom (no child in `S`, i.e., a source in
`M.parentDigraph.induce S`). -/
theorem exists_lowest_in (M : Molecule α β) {S : Finset α} (hSne : S.Nonempty) :
    ∃ n ∈ S, ∀ m ∈ S, ¬ M.parentDigraph.Adj m n := by
  obtain ⟨x₀, hx₀⟩ := hSne
  have hfin : Finite (S : Set α) := S.finite_toSet
  have hne : Nonempty (S : Set α) := ⟨⟨x₀, hx₀⟩⟩
  have hacyc : (M.parentDigraph.induce (S : Set α)).IsAcyclic :=
    M.isAcyclic_parentDigraph.induce (S : Set α)
  obtain ⟨v, hv⟩ := hacyc.exists_isSource
  refine ⟨v.1, v.2, fun m hm hadj ↦ ?_⟩
  exact hv ⟨m, hm⟩ (Digraph.induce_adj.mpr hadj)

/-- Every nonempty `S ⊆ M.atoms` possesses a highest atom (no parent in `S`, i.e., a sink in
`M.parentDigraph.induce S`). -/
theorem exists_highest_in (M : Molecule α β) {S : Finset α} (hSne : S.Nonempty) :
    ∃ n ∈ S, ∀ m ∈ S, ¬ M.parentDigraph.Adj n m := by
  obtain ⟨x₀, hx₀⟩ := hSne
  have hfin : Finite (S : Set α) := S.finite_toSet
  have hne : Nonempty (S : Set α) := ⟨⟨x₀, hx₀⟩⟩
  have hacyc : (M.parentDigraph.induce (S : Set α)).IsAcyclic :=
    M.isAcyclic_parentDigraph.induce (S : Set α)
  obtain ⟨v, hv⟩ := hacyc.exists_isSink
  refine ⟨v.1, v.2, fun m hm hadj ↦ ?_⟩
  exact hv ⟨m, hm⟩ (Digraph.induce_adj.mpr hadj)

/-- `exists_lowest_in` in strict-order (`TransGen`) form: every nonempty subset has an atom with no
proper descendant in that subset. -/
theorem exists_minimal_transGen_in (M : Molecule α β) {S : Finset α} (hSne : S.Nonempty) :
    ∃ n ∈ S, ∀ m ∈ S, ¬ TransGen M.parentDigraph.Adj m n := by
  obtain ⟨x₀, hx₀⟩ := hSne
  let R : ↥(S : Set α) → ↥(S : Set α) → Prop := fun x y ↦ TransGen M.parentDigraph.Adj x.1 y.1
  have htrans : IsTrans ↥(S : Set α) R := ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  have hirr : Std.Irrefl R := ⟨fun x hx ↦ M.isAcyclic_parentDigraph x.1 hx⟩
  have hfin : Finite (S : Set α) := S.finite_toSet
  obtain ⟨v, -, hv⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min Set.univ
    ⟨⟨x₀, hx₀⟩, trivial⟩
  exact ⟨v.1, v.2, fun m hm htr ↦ hv ⟨m, hm⟩ trivial htr⟩

/-- `exists_highest_in` in strict-order (`TransGen`) form: every nonempty subset has an atom with
no proper ancestor in that subset. -/
theorem exists_maximal_transGen_in (M : Molecule α β) {S : Finset α} (hSne : S.Nonempty) :
    ∃ n ∈ S, ∀ m ∈ S, ¬ TransGen M.parentDigraph.Adj n m := by
  obtain ⟨x₀, hx₀⟩ := hSne
  let R : ↥(S : Set α) → ↥(S : Set α) → Prop := fun x y ↦ TransGen M.parentDigraph.Adj y.1 x.1
  have htrans : IsTrans ↥(S : Set α) R := ⟨fun _ _ _ h1 h2 ↦ h2.trans h1⟩
  have hirr : Std.Irrefl R := ⟨fun x hx ↦ M.isAcyclic_parentDigraph x.1 hx⟩
  have hfin : Finite (S : Set α) := S.finite_toSet
  obtain ⟨v, -, hv⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min Set.univ
    ⟨⟨x₀, hx₀⟩, trivial⟩
  exact ⟨v.1, v.2, fun m hm htr ↦ hv ⟨m, hm⟩ trivial htr⟩

end CanonicalCarriers

/-! ### Descendants `S_n` and ancestors `Z_n` -/

section DescendantsAndAncestors

/-- Set of descendants (successors in the top-to-bottom order) `S_n ⊆ M.atoms` of atom `n`,
including `n` itself when `n ∈ M.atoms`. -/
noncomputable def descendants (M : Molecule α β) (n : α) : Finset α := by
  classical
  exact M.atoms.filter (fun m ↦ ReflTransGen M.parentDigraph.Adj m n)

@[simp]
theorem mem_descendants_iff {M : Molecule α β} {n m : α} :
    m ∈ M.descendants n ↔ m ∈ M.atoms ∧ ReflTransGen M.parentDigraph.Adj m n := by
  classical
  simp [descendants]

theorem mem_descendants_self {M : Molecule α β} {n : α} (hn : n ∈ M.atoms) :
    n ∈ M.descendants n :=
  mem_descendants_iff.mpr ⟨hn, .refl⟩

theorem descendants_subset_atoms {M : Molecule α β} {n : α} :
    M.descendants n ⊆ M.atoms := fun _ hm ↦ (mem_descendants_iff.mp hm).1

theorem mem_descendants_of_adj {M : Molecule α β} {n m k : α}
    (hm : m ∈ M.descendants n) (hkm : M.parentDigraph.Adj k m) :
    k ∈ M.descendants n := by
  rw [mem_descendants_iff] at hm ⊢
  exact ⟨(M.parentDigraph_adj_iff.mp hkm).1, ReflTransGen.head hkm hm.2⟩

/-- In `S_n`, `n` itself has no parent in `S_n` (it is a highest element of `S_n`). -/
theorem not_adj_in_descendants {M : Molecule α β} {n m : α}
    (hm : m ∈ M.descendants n) : ¬ M.parentDigraph.Adj n m := by
  intro hnm
  obtain ⟨-, hmn⟩ := mem_descendants_iff.mp hm
  exact M.isAcyclic_parentDigraph n (TransGen.head' hnm hmn)

/-- Set of ancestors `Z_n ⊆ M.atoms` of atom `n`, including `n` itself when `n ∈ M.atoms`. -/
noncomputable def ancestors (M : Molecule α β) (n : α) : Finset α := by
  classical
  exact M.atoms.filter (fun m ↦ ReflTransGen M.parentDigraph.Adj n m)

@[simp]
theorem mem_ancestors_iff {M : Molecule α β} {n m : α} :
    m ∈ M.ancestors n ↔ m ∈ M.atoms ∧ ReflTransGen M.parentDigraph.Adj n m := by
  classical
  simp [ancestors]

theorem mem_ancestors_self {M : Molecule α β} {n : α} (hn : n ∈ M.atoms) :
    n ∈ M.ancestors n :=
  mem_ancestors_iff.mpr ⟨hn, .refl⟩

theorem ancestors_subset_atoms {M : Molecule α β} {n : α} :
    M.ancestors n ⊆ M.atoms := fun _ hm ↦ (mem_ancestors_iff.mp hm).1

theorem mem_ancestors_of_adj {M : Molecule α β} {n m k : α}
    (hm : m ∈ M.ancestors n) (hmk : M.parentDigraph.Adj m k) :
    k ∈ M.ancestors n := by
  rw [mem_ancestors_iff] at hm ⊢
  exact ⟨(M.parentDigraph_adj_iff.mp hmk).2.1, hm.2.tail hmk⟩

/-- Restricted ancestors `Z_n ∩ A` inside a subset `A` (e.g. `Z_n` in `M_D`). -/
noncomputable def ancestorsIn (M : Molecule α β) (A : Finset α) (n : α) : Finset α := by
  classical
  exact A.filter (fun m ↦ ReflTransGen
    (fun x y ↦ x ∈ A ∧ y ∈ A ∧ M.parentDigraph.Adj x y) n m)

@[simp]
theorem mem_ancestorsIn_iff {M : Molecule α β} {A : Finset α} {n m : α} :
    m ∈ M.ancestorsIn A n ↔
      m ∈ A ∧ ReflTransGen (fun x y ↦ x ∈ A ∧ y ∈ A ∧ M.parentDigraph.Adj x y) n m := by
  classical
  simp [ancestorsIn]

theorem mem_ancestorsIn_self {M : Molecule α β} {A : Finset α} {n : α} (hn : n ∈ A) :
    n ∈ M.ancestorsIn A n :=
  mem_ancestorsIn_iff.mpr ⟨hn, .refl⟩

theorem ancestorsIn_subset {M : Molecule α β} {A : Finset α} {n : α} :
    M.ancestorsIn A n ⊆ A := fun _ hm ↦ (mem_ancestorsIn_iff.mp hm).1

/-- Restricted descendants `S_n ∩ A` inside a subset `A` (e.g. `S_n` in `M_U`). -/
noncomputable def descendantsIn (M : Molecule α β) (A : Finset α) (n : α) : Finset α := by
  classical
  exact A.filter (fun m ↦ ReflTransGen
    (fun x y ↦ x ∈ A ∧ y ∈ A ∧ M.parentDigraph.Adj x y) m n)

@[simp]
theorem mem_descendantsIn_iff {M : Molecule α β} {A : Finset α} {n m : α} :
    m ∈ M.descendantsIn A n ↔
      m ∈ A ∧ ReflTransGen (fun x y ↦ x ∈ A ∧ y ∈ A ∧ M.parentDigraph.Adj x y) m n := by
  classical
  simp [descendantsIn]

theorem mem_descendantsIn_self {M : Molecule α β} {A : Finset α} {n : α} (hn : n ∈ A) :
    n ∈ M.descendantsIn A n :=
  mem_descendantsIn_iff.mpr ⟨hn, .refl⟩

theorem descendantsIn_subset {M : Molecule α β} {A : Finset α} {n : α} :
    M.descendantsIn A n ⊆ A := fun _ hm ↦ (mem_descendantsIn_iff.mp hm).1

end DescendantsAndAncestors

end Molecule

end Papers.arxiv_2609_38061
