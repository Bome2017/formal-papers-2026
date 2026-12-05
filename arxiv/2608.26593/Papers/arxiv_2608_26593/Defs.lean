module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sena Das, Sagnik Sen, "On identifying
   codes on oriented graphs", arXiv:2608.26593 (v1), https://arxiv.org/abs/2608.26593v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Kernel
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.Basic
public import PaperLib.Computability.Complexity.Bipartite

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Identifying Codes on Oriented Graphs: Foundational Definitions and $\mathrm{NP}$ Membership

This module formalizes the foundational definitions, structural orientation lemmas, canonical finite
decision instances, encodings, and $\mathrm{NP}$-membership theorems for identifying codes on
undirected and oriented graphs from Soura Sena Das and Sagnik Sen, *"On identifying codes on
oriented graphs"* (`arXiv:2608.26593v1`), under standard Lean axioms.

## Main declarations

- **Undirected and oriented neighborhoods and identifying codes**:
  `SimpleGraph.identifyingSet` and `SimpleGraph.IsIdentifyingCode` (from
  `PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.Basic`), `orientedIdentifier`,
  `codeNeighborSet`, `IsDigraphIdCode`, `IsOrientedIdCode`, `IsCode`, `nonCodewords`.
- **Structural orientation and identifier lemmas**:
  `orientedIdentifier_eq_of_code_adj_iff`, `reorientNonCodewords`,
  `exists_isOrientationOf_with_nonCodeword_identifiers`,
  `isOrientedIdCode_iff_exists_code_orientation_and_assign`,
  `orientedIdentifier_ne_of_adj_of_mem`, `orientedIdentifier_ne_of_adj_of_isOrientationOf`.
- **Finite instance carrier, encoding, decision languages, and $\mathrm{NP}$ membership**:
  `IdCodeInstance`, `encodeIdCodeInstance`, `encodeIdCodeInstance_injective`, `fIdCodeLanguage`,
  `regularIdCodeLanguage`, `hasNonemptyCodeDecider`, `inP_isCode`,
  `computableInPolyTime_isCodeRegularOfDegree`, `inP_isCodeRegularOfDegree`,
  `isOrientedIdCodeLanguage_inNP`, `regularIdCodeLanguage_inNP`, `fIdCodeLanguage_inNP_of_inP`,
  `fIdCodeLanguage_inNP_of_inNP`, `exists_mem_and_not_mem_regularIdCodeLanguage_zero`,
  `exists_mem_and_not_mem_regularIdCodeLanguage_one`.

## Source correspondence

- `IsIDCode_v5__1_.tex`:
  - Section 1 (lines 133--170): undirected and oriented identifying codes, closed out-neighborhoods
    $N^+[u]$, identifiers $I(u) = N^+[u] \cap C$, and the $\mathcal{F}$-\textsc{Id-Code} problem.
  - Section 2 (lines 257--259): candidate non-codeword neighborhoods $I^*(v) = N(v) \cap C$ and
    independent orientation of edges between $V(G) \setminus C$ and $C$.
  - Section 2 (line 309): polynomial-time orientation certificate verification and $\mathrm{NP}$
    membership of $\mathcal{F}_d$-\textsc{Id-Code}.
  - Section 2 (lines 632, 651): pairwise distinctness of codeword identifiers on adjacent codewords.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_26593

open Computability Finset Function

/-! ### Section 1: Undirected and Directed Neighborhoods and Identifying Codes -/

section NeighborhoodsAndCodes
variable {V : Type*}

/-- The oriented identifier $I(u) = N^+[u] \cap C$ of a vertex `u` with respect to a vertex subset
`C` in a directed graph `D`. -/
def orientedIdentifier (D : Digraph V) (C : Set V) (u : V) : Set V :=
  D.closedOutNeighborhood u ∩ C
/-- Definitional unfolding of `orientedIdentifier`. -/
lemma orientedIdentifier_def (D : Digraph V) (C : Set V) (u : V) :
    orientedIdentifier D C u = D.closedOutNeighborhood u ∩ C := rfl
/-- Membership characterization for `orientedIdentifier`. -/
@[simp, grind =] theorem mem_orientedIdentifier_iff {D : Digraph V} {C : Set V} {u v : V} :
    v ∈ orientedIdentifier D C u ↔ (D.Adj u v ∨ v = u) ∧ v ∈ C := by
  simp [orientedIdentifier, or_comm]
/-- Every oriented identifier `orientedIdentifier D C u` is contained in `C`. -/
theorem orientedIdentifier_subset_code (D : Digraph V) (C : Set V) (u : V) :
    orientedIdentifier D C u ⊆ C := Set.inter_subset_right
/-- Every oriented identifier `orientedIdentifier D C u` is contained in
`D.closedOutNeighborhood u`. -/
theorem orientedIdentifier_subset_closedOutNeighborhood (D : Digraph V) (C : Set V) (u : V) :
    orientedIdentifier D C u ⊆ D.closedOutNeighborhood u := Set.inter_subset_left
/-- Every codeword `u ∈ C` belongs to its own oriented identifier `orientedIdentifier D C u`. -/
theorem self_mem_orientedIdentifier_of_mem (D : Digraph V) {C : Set V} {u : V} (hu : u ∈ C) :
    u ∈ orientedIdentifier D C u := ⟨D.self_mem_closedOutNeighborhood u, hu⟩
/-- The oriented identifier of any codeword `u ∈ C` is non-empty. -/
theorem orientedIdentifier_nonempty_of_mem (D : Digraph V) {C : Set V} {u : V} (hu : u ∈ C) :
    (orientedIdentifier D C u).Nonempty := ⟨u, self_mem_orientedIdentifier_of_mem D hu⟩

/-- For a codeword `u ∈ C`, `orientedIdentifier D C u` is `insert u (D.outNeighborSet u ∩ C)`. -/
theorem orientedIdentifier_of_mem (D : Digraph V) {C : Set V} {u : V} (hu : u ∈ C) :
    orientedIdentifier D C u = insert u (D.outNeighborSet u ∩ C) := by
  ext v; simp only [mem_orientedIdentifier_iff, Set.mem_insert_iff, Set.mem_inter_iff,
    Digraph.mem_outNeighborSet_iff]
  exact ⟨fun ⟨h, hv⟩ ↦ h.elim (fun hadj ↦ Or.inr ⟨hadj, hv⟩) Or.inl,
    fun h ↦ h.elim (fun hvu ↦ ⟨Or.inr hvu, hvu ▸ hu⟩) fun ⟨hadj, hv⟩ ↦ ⟨Or.inl hadj, hv⟩⟩

/-- For a non-codeword `u ∉ C`, `orientedIdentifier D C u` is `D.outNeighborSet u ∩ C`. -/
theorem orientedIdentifier_of_notMem (D : Digraph V) {C : Set V} {u : V} (hu : u ∉ C) :
    orientedIdentifier D C u = D.outNeighborSet u ∩ C := by
  ext v; simp only [mem_orientedIdentifier_iff, Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff]
  exact ⟨fun ⟨h, hv⟩ ↦ ⟨h.resolve_right fun hvu ↦ hu (hvu ▸ hv), hv⟩,
    fun ⟨hadj, hv⟩ ↦ ⟨Or.inl hadj, hv⟩⟩

/-- The set $I^*(v) = N(v) \cap C$ of neighbors of a vertex `v` that lie in `C` in an undirected
simple graph `G`. -/
def codeNeighborSet (G : SimpleGraph V) (C : Set V) (v : V) : Set V := G.neighborSet v ∩ C
/-- Definitional unfolding of `codeNeighborSet`. -/
lemma codeNeighborSet_def (G : SimpleGraph V) (C : Set V) (v : V) :
    codeNeighborSet G C v = G.neighborSet v ∩ C := rfl
/-- Membership characterization for `codeNeighborSet`. -/
@[simp, grind =] theorem mem_codeNeighborSet_iff {G : SimpleGraph V} {C : Set V} {v w : V} :
    w ∈ codeNeighborSet G C v ↔ G.Adj v w ∧ w ∈ C := Iff.rfl
/-- `codeNeighborSet G C v` is contained in `C`. -/
theorem codeNeighborSet_subset_code (G : SimpleGraph V) (C : Set V) (v : V) :
    codeNeighborSet G C v ⊆ C := Set.inter_subset_right
/-- `codeNeighborSet G C v` is contained in `G.neighborSet v`. -/
theorem codeNeighborSet_subset_neighborSet (G : SimpleGraph V) (C : Set V) (v : V) :
    codeNeighborSet G C v ⊆ G.neighborSet v := Set.inter_subset_left
/-- No vertex belongs to its own `codeNeighborSet`. -/
theorem notMem_codeNeighborSet_self (G : SimpleGraph V) (C : Set V) (v : V) :
    v ∉ codeNeighborSet G C v := fun h ↦ G.loopless.irrefl v h.1
/-- In any orientation `D` of `G`, the oriented identifier of a non-codeword `v ∉ C` is a subset
of `codeNeighborSet G C v`. -/
theorem orientedIdentifier_subset_codeNeighborSet_of_notMem {D : Digraph V} {G : SimpleGraph V}
    {C : Set V} {v : V} (hD : D.IsOrientationOf G) (hv : v ∉ C) :
    orientedIdentifier D C v ⊆ codeNeighborSet G C v := by
  rw [orientedIdentifier_of_notMem D hv]; exact fun _ ⟨hadj, hw⟩ ↦ ⟨hD.adj_of_adj hadj, hw⟩

/-- A vertex subset `C` is an identifying code of a digraph `D` if `orientedIdentifier D C u` is
non-empty for every vertex `u` and distinct for distinct vertices. -/
def IsDigraphIdCode (D : Digraph V) (C : Set V) : Prop :=
  (∀ u : V, (orientedIdentifier D C u).Nonempty) ∧
    Function.Injective (orientedIdentifier D C)
/-- Definitional unfolding of `IsDigraphIdCode`. -/
lemma isDigraphIdCode_def (D : Digraph V) (C : Set V) :
    IsDigraphIdCode D C =
      ((∀ u : V, (orientedIdentifier D C u).Nonempty) ∧
        Function.Injective (orientedIdentifier D C)) := rfl
/-- Equivalence characterization of `IsDigraphIdCode`. -/
@[simp, grind =] theorem isDigraphIdCode_iff {D : Digraph V} {C : Set V} :
    IsDigraphIdCode D C ↔
      (∀ u : V, (orientedIdentifier D C u).Nonempty) ∧
        Function.Injective (orientedIdentifier D C) := Iff.rfl
/-- Every vertex has a non-empty oriented identifier under a digraph identifying code. -/
theorem IsDigraphIdCode.nonempty_orientedIdentifier {D : Digraph V} {C : Set V}
    (h : IsDigraphIdCode D C) (u : V) : (orientedIdentifier D C u).Nonempty := h.1 u
/-- The oriented identifier map is injective under a digraph identifying code. -/
theorem IsDigraphIdCode.injective_orientedIdentifier {D : Digraph V} {C : Set V}
    (h : IsDigraphIdCode D C) : Function.Injective (orientedIdentifier D C) := h.2
/-- Distinct vertices have distinct oriented identifiers under a digraph identifying code. -/
theorem IsDigraphIdCode.orientedIdentifier_ne {D : Digraph V} {C : Set V}
    (h : IsDigraphIdCode D C) {u v : V} (huv : u ≠ v) :
    orientedIdentifier D C u ≠ orientedIdentifier D C v := h.2.ne huv

/-- A vertex subset `C` is an oriented identifying code of an undirected simple graph `G` if there
exists an orientation `D` of `G` such that `C` is an identifying code of `D`. -/
def IsOrientedIdCode (G : SimpleGraph V) (C : Set V) : Prop :=
  ∃ D : Digraph V, D.IsOrientationOf G ∧ IsDigraphIdCode D C
/-- Definitional unfolding of `IsOrientedIdCode`. -/
lemma isOrientedIdCode_def (G : SimpleGraph V) (C : Set V) :
    IsOrientedIdCode G C = (∃ D : Digraph V, D.IsOrientationOf G ∧ IsDigraphIdCode D C) := rfl
/-- Equivalence characterization of `IsOrientedIdCode`. -/
@[simp, grind =] theorem isOrientedIdCode_iff {G : SimpleGraph V} {C : Set V} :
    IsOrientedIdCode G C ↔ ∃ D : Digraph V, D.IsOrientationOf G ∧ IsDigraphIdCode D C := Iff.rfl

/-- A vertex subset `C` is a code if it is non-empty. -/
def IsCode (C : Set V) : Prop := C.Nonempty
/-- Definitional unfolding of `IsCode`. -/
lemma isCode_def (C : Set V) : IsCode C = C.Nonempty := rfl
/-- Equivalence characterization of `IsCode`. -/
@[simp, grind =] theorem isCode_iff {C : Set V} : IsCode C ↔ C.Nonempty := Iff.rfl

/-- The set $V \setminus C$ of non-codewords with respect to a code subset `C`. -/
def nonCodewords (C : Set V) : Set V := Cᶜ
/-- Definitional unfolding of `nonCodewords`. -/
lemma nonCodewords_def (C : Set V) : nonCodewords C = Cᶜ := rfl
/-- Membership characterization for `nonCodewords`. -/
@[simp, grind =] theorem mem_nonCodewords_iff {C : Set V} {v : V} :
    v ∈ nonCodewords C ↔ v ∉ C := Iff.rfl

/-- On a non-empty vertex type, every identifying code of a digraph is non-empty (`IsCode`). -/
theorem IsDigraphIdCode.isCode [Nonempty V] {D : Digraph V} {C : Set V}
    (h : IsDigraphIdCode D C) : IsCode C := by
  rcases ‹Nonempty V› with ⟨u⟩; rcases h.1 u with ⟨c, hc⟩
  exact ⟨c, orientedIdentifier_subset_code D C u hc⟩

/-- On a non-empty vertex type, every oriented identifying code of a simple graph is non-empty
(`IsCode`). -/
theorem IsOrientedIdCode.isCode [Nonempty V] {G : SimpleGraph V} {C : Set V}
    (h : IsOrientedIdCode G C) : IsCode C := by
  rcases h with ⟨D, _, hD⟩; exact hD.isCode

end NeighborhoodsAndCodes

/-! ### Section 2: Structural Orientation and Identifier Lemmas -/

section StructuralOrientationLemmas
variable {V : Type*}

/-- Codeword identifiers depend only on the restriction of the digraph to `C`: if `D₁` and `D₂`
have the same arcs between vertices of `C`, then `orientedIdentifier D₁ C c =
orientedIdentifier D₂ C c` for every `c ∈ C`. -/
theorem orientedIdentifier_eq_of_code_adj_iff {D₁ D₂ : Digraph V} {C : Set V}
    (h : ∀ c₁ ∈ C, ∀ c₂ ∈ C, D₁.Adj c₁ c₂ ↔ D₂.Adj c₁ c₂) {c : V} (hc : c ∈ C) :
    orientedIdentifier D₁ C c = orientedIdentifier D₂ C c := by
  ext w; simp only [mem_orientedIdentifier_iff]
  exact ⟨fun ⟨hor, hw⟩ ↦ ⟨hor.imp_left fun hadj ↦ (h c hc w hw).mp hadj, hw⟩,
    fun ⟨hor, hw⟩ ↦ ⟨hor.imp_left fun hadj ↦ (h c hc w hw).mpr hadj, hw⟩⟩

/-- Reorientation of edges between non-codewords `V \ C` and codewords `C` according to a prescribed
assignment `S : V → Set V`: edges with both endpoints in `C` or both endpoints outside `C` retain
their orientation from `D₀`, whereas an edge between `v ∉ C` and `c ∈ C` is oriented `v → c` if
`c ∈ S v` and `c → v` if `c ∉ S v`. -/
def reorientNonCodewords (D₀ : Digraph V) (C : Set V) (S : V → Set V) : Digraph V where
  Adj u v :=
    ((u ∈ C ↔ v ∈ C) ∧ D₀.Adj u v) ∨
      (u ∉ C ∧ v ∈ C ∧ (D₀.Adj u v ∨ D₀.Adj v u) ∧ v ∈ S u) ∨
      (u ∈ C ∧ v ∉ C ∧ (D₀.Adj u v ∨ D₀.Adj v u) ∧ u ∉ S v)
/-- Definitional unfolding of `reorientNonCodewords`. -/
lemma reorientNonCodewords_def (D₀ : Digraph V) (C : Set V) (S : V → Set V) :
    reorientNonCodewords D₀ C S =
      ⟨fun u v ↦
        ((u ∈ C ↔ v ∈ C) ∧ D₀.Adj u v) ∨
          (u ∉ C ∧ v ∈ C ∧ (D₀.Adj u v ∨ D₀.Adj v u) ∧ v ∈ S u) ∨
          (u ∈ C ∧ v ∉ C ∧ (D₀.Adj u v ∨ D₀.Adj v u) ∧ u ∉ S v)⟩ := rfl
/-- Adjacency characterization for `reorientNonCodewords`. -/
@[simp, grind =] theorem reorientNonCodewords_adj (D₀ : Digraph V) (C : Set V) (S : V → Set V)
    (u v : V) :
    (reorientNonCodewords D₀ C S).Adj u v ↔
      ((u ∈ C ↔ v ∈ C) ∧ D₀.Adj u v) ∨
        (u ∉ C ∧ v ∈ C ∧ (D₀.Adj u v ∨ D₀.Adj v u) ∧ v ∈ S u) ∨
        (u ∈ C ∧ v ∉ C ∧ (D₀.Adj u v ∨ D₀.Adj v u) ∧ u ∉ S v) := Iff.rfl
/-- `reorientNonCodewords D₀ C S` agrees with `D₀` on pairs of vertices inside `C`. -/
theorem reorientNonCodewords_adj_of_mem_of_mem (D₀ : Digraph V) (C : Set V) (S : V → Set V)
    {c₁ c₂ : V} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) :
    (reorientNonCodewords D₀ C S).Adj c₁ c₂ ↔ D₀.Adj c₁ c₂ := by simp [hc₁, hc₂]
/-- `reorientNonCodewords D₀ C S` agrees with `D₀` on pairs of vertices outside `C`. -/
theorem reorientNonCodewords_adj_of_notMem_of_notMem (D₀ : Digraph V) (C : Set V) (S : V → Set V)
    {u v : V} (hu : u ∉ C) (hv : v ∉ C) :
    (reorientNonCodewords D₀ C S).Adj u v ↔ D₀.Adj u v := by simp [hu, hv]

/-- If `D₀` is an orientation of `G`, then `reorientNonCodewords D₀ C S` is an orientation of `G`
for every assignment `S : V → Set V`. -/
theorem isOrientationOf_reorientNonCodewords {D₀ : Digraph V} {G : SimpleGraph V}
    (hD₀ : D₀.IsOrientationOf G) (C : Set V) (S : V → Set V) :
    (reorientNonCodewords D₀ C S).IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  have hsplit := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp hD₀
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, reorientNonCodewords_adj, Digraph.bot_adj,
      iff_false, not_and]
    intro huv hvu
    rcases huv with ⟨hiff₁, hadj₁⟩ | ⟨hu₁, hv₁, _, hS₁⟩ | ⟨hu₁, hv₁, _, hnS₁⟩
    · rcases hvu with ⟨_, hadj₂⟩ | ⟨hv₂, hu₂, _, _⟩ | ⟨hv₂, hu₂, _, _⟩
      · exact hD₀.isOriented hadj₁ hadj₂
      · exact (hv₂ (hiff₁.mp hu₂)).elim
      · exact (hu₂ (hiff₁.mpr hv₂)).elim
    · rcases hvu with ⟨hiff₂, _⟩ | ⟨_, hu₂, _, _⟩ | ⟨_, _, _, hnS₂⟩
      · exact (hu₁ (hiff₂.mp hv₁)).elim
      · exact (hu₁ hu₂).elim
      · exact hnS₂ hS₁
    · rcases hvu with ⟨hiff₂, _⟩ | ⟨_, _, _, hS₂⟩ | ⟨_, hu₂, _, _⟩
      · exact (hv₁ (hiff₂.mpr hu₁)).elim
      · exact hnS₁ hS₂
      · exact (hu₂ hu₁).elim
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, reorientNonCodewords_adj,
      SimpleGraph.toDigraph_adj]
    have hadjG : D₀.Adj u v ∨ D₀.Adj v u ↔ G.Adj u v :=
      (congrArg (fun E : Digraph V ↦ E.Adj u v) hsplit.2).to_iff
    rw [← hadjG]
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
    · simp [hu, hv]
    · simp only [hu, hv, true_iff, not_false_eq_true, false_and, false_or, true_and,
        not_true_eq_false]
      by_cases hSu : u ∈ S v <;> simp [hSu, or_comm]
    · simp only [hu, hv, false_iff, not_true_eq_false, false_and, false_or, not_false_eq_true,
        true_and]
      by_cases hSv : v ∈ S u <;> simp [hSv, or_comm]
    · simp [hu, hv]

/-- `reorientNonCodewords D₀ C S` preserves the oriented identifier of every codeword `c ∈ C`. -/
@[simp] theorem orientedIdentifier_reorientNonCodewords_of_mem (D₀ : Digraph V) (C : Set V)
    (S : V → Set V) {c : V} (hc : c ∈ C) :
    orientedIdentifier (reorientNonCodewords D₀ C S) C c = orientedIdentifier D₀ C c :=
  orientedIdentifier_eq_of_code_adj_iff
    (fun _ hc₁ _ hc₂ ↦ reorientNonCodewords_adj_of_mem_of_mem D₀ C S hc₁ hc₂) hc

/-- For any non-codeword `v ∉ C` and any orientation `D₀` of `G`, the oriented identifier of `v` in
`reorientNonCodewords D₀ C S` is `S v ∩ codeNeighborSet G C v`. -/
theorem orientedIdentifier_reorientNonCodewords_of_notMem {D₀ : Digraph V} {G : SimpleGraph V}
    (hD₀ : D₀.IsOrientationOf G) (C : Set V) (S : V → Set V) {v : V} (hv : v ∉ C) :
    orientedIdentifier (reorientNonCodewords D₀ C S) C v = S v ∩ codeNeighborSet G C v := by
  rw [orientedIdentifier_of_notMem _ hv]; ext c
  simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, reorientNonCodewords_adj,
    mem_codeNeighborSet_iff, hv, false_iff, not_false_eq_true, true_and, false_and, or_false]
  constructor
  · rintro ⟨⟨hc, _⟩ | ⟨_, hadj, hS⟩, hmem⟩
    · exact (hc hmem).elim
    · exact ⟨hS, hadj.elim hD₀.adj_of_adj fun hcv ↦ (hD₀.adj_of_adj hcv).symm, hmem⟩
  · rintro ⟨hS, hadjG, hc⟩
    exact ⟨Or.inr ⟨hc, hD₀.adj_or_adj_of_adj hadjG, hS⟩, hc⟩

/-- Given an orientation `D₀` of `G` and an assignment `S : V → Set V` satisfying
`∀ v ∉ C, S v ⊆ codeNeighborSet G C v`, the explicit orientation `D = reorientNonCodewords D₀ C S`
is an orientation of `G` that agrees with `D₀` on `C`, preserves the oriented identifier of every
codeword `c ∈ C`, and realizes `orientedIdentifier D C v = S v` for every non-codeword `v ∉ C`. -/
theorem exists_isOrientationOf_with_nonCodeword_identifiers {G : SimpleGraph V} {C : Set V}
    {D₀ : Digraph V} (hD₀ : D₀.IsOrientationOf G) {S : V → Set V}
    (hS : ∀ v ∉ C, S v ⊆ codeNeighborSet G C v) :
    ∃ D : Digraph V,
      D.IsOrientationOf G ∧
        (∀ c₁ ∈ C, ∀ c₂ ∈ C, D.Adj c₁ c₂ ↔ D₀.Adj c₁ c₂) ∧
        (∀ c ∈ C, orientedIdentifier D C c = orientedIdentifier D₀ C c) ∧
        (∀ v ∉ C, orientedIdentifier D C v = S v) := by
  refine ⟨reorientNonCodewords D₀ C S, isOrientationOf_reorientNonCodewords hD₀ C S,
    fun _ hc₁ _ hc₂ ↦ reorientNonCodewords_adj_of_mem_of_mem D₀ C S hc₁ hc₂,
    fun _ hc ↦ orientedIdentifier_reorientNonCodewords_of_mem D₀ C S hc, fun v hv ↦ ?_⟩
  rw [orientedIdentifier_reorientNonCodewords_of_notMem hD₀ C S hv,
    Set.inter_eq_left.mpr (hS v hv)]

/-- Pushing `orientedIdentifier (D.induce C) Set.univ c` along `Subtype.val` recovers
`orientedIdentifier D C c.1`. -/
theorem image_val_orientedIdentifier_induce_univ (D : Digraph V) (C : Set V) (c : C) :
    Subtype.val '' orientedIdentifier (D.induce C) Set.univ c = orientedIdentifier D C c.1 := by
  ext w; simp only [Set.mem_image, mem_orientedIdentifier_iff, Set.mem_univ, and_true,
    Digraph.induce_adj, Subtype.exists, Subtype.ext_iff]
  exact ⟨fun ⟨u, hu, hor, huw⟩ ↦ ⟨huw ▸ hor, huw ▸ hu⟩, fun ⟨hor, hw⟩ ↦ ⟨w, hw, hor, rfl⟩⟩

/-- `Set.univ` is an identifying code of `D.induce C` if and only if `orientedIdentifier D C` is
injective on `C`. -/
theorem isDigraphIdCode_induce_univ_iff_injOn (D : Digraph V) (C : Set V) :
    IsDigraphIdCode (D.induce C) Set.univ ↔ Set.InjOn (orientedIdentifier D C) C := by
  rw [isDigraphIdCode_iff]
  refine ⟨fun ⟨_, hinj⟩ u hu v hv huv ↦ ?_, fun hinj ↦ ⟨fun u ↦ ⟨u, by simp⟩, fun u v huv ↦ ?_⟩⟩
  · have hval : (⟨u, hu⟩ : C) = ⟨v, hv⟩ := by
      apply hinj; apply Set.image_injective.mpr Subtype.val_injective
      rw [image_val_orientedIdentifier_induce_univ, image_val_orientedIdentifier_induce_univ, huv]
    exact congrArg Subtype.val hval
  · apply Subtype.ext; refine hinj u.2 v.2 ?_
    rw [← image_val_orientedIdentifier_induce_univ, ← image_val_orientedIdentifier_induce_univ, huv]

/-- Decomposition of `IsOrientedIdCode G C` into a codeword orientation `D₀` of `G` (injective on
`C`) and an injective assignment `S : V → Set V` of non-empty subsets `S v ⊆ codeNeighborSet G C v`
to non-codewords `v ∉ C` avoiding all codeword identifiers `orientedIdentifier D₀ C c`. -/
theorem isOrientedIdCode_iff_exists_code_orientation_and_assign (G : SimpleGraph V) (C : Set V) :
    IsOrientedIdCode G C ↔
      ∃ (D₀ : Digraph V) (S : V → Set V),
        D₀.IsOrientationOf G ∧
          IsDigraphIdCode (D₀.induce C) Set.univ ∧
          (∀ v ∉ C, (S v).Nonempty ∧ S v ⊆ codeNeighborSet G C v) ∧
          Set.InjOn S Cᶜ ∧
          (∀ v ∉ C, ∀ c ∈ C, S v ≠ orientedIdentifier D₀ C c) := by
  constructor
  · rintro ⟨D, hD_or, hD_id⟩
    refine ⟨D, orientedIdentifier D C, hD_or,
      (isDigraphIdCode_induce_univ_iff_injOn D C).mpr hD_id.2.injOn,
      fun v hv ↦ ⟨hD_id.1 v, orientedIdentifier_subset_codeNeighborSet_of_notMem hD_or hv⟩,
      hD_id.2.injOn, fun v hv c hc ↦ hD_id.2.ne fun hvc ↦ hv (hvc ▸ hc)⟩
  · rintro ⟨D₀, S, hD₀, hC, hS_sub, hS_inj, hS_ne⟩
    have hC_inj := (isDigraphIdCode_induce_univ_iff_injOn D₀ C).mp hC
    obtain ⟨D, hD_or, _, hD_C, hD_notC⟩ :=
      exists_isOrientationOf_with_nonCodeword_identifiers hD₀ fun v hv ↦ (hS_sub v hv).2
    refine ⟨D, hD_or, fun u ↦ ?_, fun u v huv ↦ ?_⟩
    · by_cases hu : u ∈ C
      · exact orientedIdentifier_nonempty_of_mem D hu
      · rw [hD_notC u hu]; exact (hS_sub u hu).1
    · by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
      · rw [hD_C u hu, hD_C v hv] at huv; exact hC_inj hu hv huv
      · rw [hD_C u hu, hD_notC v hv] at huv; exact (hS_ne v hv u hu huv.symm).elim
      · rw [hD_notC u hu, hD_C v hv] at huv; exact (hS_ne u hu v hv huv).elim
      · rw [hD_notC u hu, hD_notC v hv] at huv; exact hS_inj hu hv huv

/-- In any oriented digraph `D`, if `u, v ∈ C` are joined by an arc `D.Adj u v`, then
`u ∉ orientedIdentifier D C v`. -/
theorem notMem_orientedIdentifier_of_adj {D : Digraph V} (hD : D.IsOriented) {C : Set V}
    {u v : V} (huv : D.Adj u v) : u ∉ orientedIdentifier D C v := by
  rw [mem_orientedIdentifier_iff, not_and_or]; left; push Not
  exact ⟨hD.not_adj_symm huv, hD.isLoopless.ne_of_adj huv⟩

/-- In any oriented digraph `D`, any two adjacent codewords `u, v ∈ C` (`D.Adj u v ∨ D.Adj v u`)
automatically have distinct oriented identifiers (`orientedIdentifier D C u ≠
orientedIdentifier D C v`). -/
theorem orientedIdentifier_ne_of_adj_of_mem {D : Digraph V} {C : Set V} (hD : D.IsOriented)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hadj : D.Adj u v ∨ D.Adj v u) :
    orientedIdentifier D C u ≠ orientedIdentifier D C v := by
  intro heq
  rcases hadj with huv | hvu
  · have hu_mem : u ∈ orientedIdentifier D C u := self_mem_orientedIdentifier_of_mem D hu
    rw [heq] at hu_mem; exact notMem_orientedIdentifier_of_adj hD huv hu_mem
  · have hv_mem : v ∈ orientedIdentifier D C v := self_mem_orientedIdentifier_of_mem D hv
    rw [← heq] at hv_mem; exact notMem_orientedIdentifier_of_adj hD hvu hv_mem

/-- In any orientation `D` of a simple graph `G`, any two adjacent codewords `u, v ∈ C`
(`G.Adj u v`) have distinct oriented identifiers. -/
theorem orientedIdentifier_ne_of_adj_of_isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    {C : Set V} (hD : D.IsOrientationOf G) {u v : V} (hu : u ∈ C) (hv : v ∈ C)
    (hadj : G.Adj u v) : orientedIdentifier D C u ≠ orientedIdentifier D C v :=
  orientedIdentifier_ne_of_adj_of_mem hD.isOriented hu hv (hD.adj_or_adj_of_adj hadj)

end StructuralOrientationLemmas

/-! ### Section 3: Canonical Finite Instance Carrier, Encoding, and Decision Languages -/

/-- Canonical finite instance of the $\mathcal{F}$-\textsc{Id-Code} decision problem: a vertex count
`numVerts`, an undirected simple graph `graph` on `Fin numVerts`, and a designated vertex subset
`code : Finset (Fin numVerts)`. -/
structure IdCodeInstance where
  /-- The number of vertices of the instance graph. -/
  numVerts : ℕ
  /-- The underlying undirected simple graph on `Fin numVerts`. -/
  graph : SimpleGraph (Fin numVerts)
  /-- The designated code subset as a finite set of vertices. -/
  code : Finset (Fin numVerts)

/-- Extensionality for `IdCodeInstance`. -/
@[ext] theorem IdCodeInstance.ext {I₁ I₂ : IdCodeInstance} (hn : I₁.numVerts = I₂.numVerts)
    (hg : HEq I₁.graph I₂.graph) (hc : HEq I₁.code I₂.code) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hg hc; subst hn; cases hg; cases hc; rfl

namespace IdCodeInstance

/-- The underlying `SimpleGraph.FinGraph` pair `⟨I.numVerts, I.graph⟩` of an `IdCodeInstance`. -/
def finGraph (I : IdCodeInstance) : SimpleGraph.FinGraph := ⟨I.numVerts, I.graph⟩
/-- Definitional unfolding of `IdCodeInstance.finGraph`. -/
lemma finGraph_def (I : IdCodeInstance) : I.finGraph = ⟨I.numVerts, I.graph⟩ := rfl
/-- First projection of `I.finGraph`. -/
@[simp, grind =] theorem finGraph_fst (I : IdCodeInstance) : I.finGraph.1 = I.numVerts := rfl
/-- Second projection of `I.finGraph`. -/
@[simp, grind =] theorem finGraph_snd (I : IdCodeInstance) : I.finGraph.2 = I.graph := rfl

/-- The code vertex subset `I.code` coerced to `Set (Fin I.numVerts)`. -/
def codeSet (I : IdCodeInstance) : Set (Fin I.numVerts) := (I.code : Set (Fin I.numVerts))
/-- Definitional unfolding of `IdCodeInstance.codeSet`. -/
lemma codeSet_def (I : IdCodeInstance) : I.codeSet = (I.code : Set (Fin I.numVerts)) := rfl
/-- Membership characterization for `IdCodeInstance.codeSet`. -/
@[simp, grind =] theorem mem_codeSet_iff {I : IdCodeInstance} {v : Fin I.numVerts} :
    v ∈ I.codeSet ↔ v ∈ I.code := Finset.mem_coe
/-- `IsCode I.codeSet` holds if and only if `I.code.Nonempty`. -/
theorem isCode_codeSet_iff {I : IdCodeInstance} :
    IsCode I.codeSet ↔ I.code.Nonempty := Finset.coe_nonempty

/-- The code-induced subgraph $G[C]$ on the subtype `I.code`. -/
def codeSubgraph (I : IdCodeInstance) : SimpleGraph I.code := I.graph.induce I.codeSet
/-- Definitional unfolding of `IdCodeInstance.codeSubgraph`. -/
lemma codeSubgraph_def (I : IdCodeInstance) : I.codeSubgraph = I.graph.induce I.codeSet := rfl
/-- Adjacency in `I.codeSubgraph` is adjacency in `I.graph`. -/
@[simp, grind =] theorem codeSubgraph_adj {I : IdCodeInstance} {u v : I.code} :
    I.codeSubgraph.Adj u v ↔ I.graph.Adj u.1 v.1 := Iff.rfl

/-- An instance `I : IdCodeInstance` is a yes-instance of oriented identifying code if `I.codeSet`
is an oriented identifying code of `I.graph`. -/
def IsOrientedIdCode (I : IdCodeInstance) : Prop :=
  Papers.arxiv_2608_26593.IsOrientedIdCode I.graph I.codeSet
/-- Definitional unfolding of `IdCodeInstance.IsOrientedIdCode`. -/
lemma isOrientedIdCode_def (I : IdCodeInstance) :
    I.IsOrientedIdCode = Papers.arxiv_2608_26593.IsOrientedIdCode I.graph I.codeSet := rfl
/-- Equivalence characterization of `IdCodeInstance.IsOrientedIdCode`. -/
@[simp, grind =] theorem isOrientedIdCode_iff {I : IdCodeInstance} :
    I.IsOrientedIdCode ↔ Papers.arxiv_2608_26593.IsOrientedIdCode I.graph I.codeSet := Iff.rfl

/-- The number of neighbors of `u : Fin I.numVerts` that belong to `I.code`. -/
noncomputable def codeDegree (I : IdCodeInstance) (u : Fin I.numVerts) : ℕ :=
  (I.code.filter fun v ↦ let _ := Classical.decRel I.graph.Adj; decide (I.graph.Adj u v)).card
/-- Definitional unfolding of `IdCodeInstance.codeDegree`. -/
lemma codeDegree_def (I : IdCodeInstance) (u : Fin I.numVerts) :
    I.codeDegree u =
      (I.code.filter fun v ↦
        let _ := Classical.decRel I.graph.Adj; decide (I.graph.Adj u v)).card := rfl

/-- The code-induced subgraph $G[C]$ is $d$-regular (`I.codeSubgraph.IsRegularOfDegree d`). -/
def IsCodeRegularOfDegree (d : ℕ) (I : IdCodeInstance) : Prop :=
  let _ := Classical.decRel I.codeSubgraph.Adj
  I.codeSubgraph.IsRegularOfDegree d
/-- Definitional unfolding of `IdCodeInstance.IsCodeRegularOfDegree`. -/
lemma isCodeRegularOfDegree_def (d : ℕ) (I : IdCodeInstance) :
    I.IsCodeRegularOfDegree d =
      (let _ := Classical.decRel I.codeSubgraph.Adj; I.codeSubgraph.IsRegularOfDegree d) := rfl
/-- Equivalence characterization of `IdCodeInstance.IsCodeRegularOfDegree`. -/
@[simp, grind =] theorem isCodeRegularOfDegree_iff {d : ℕ} {I : IdCodeInstance} :
    I.IsCodeRegularOfDegree d ↔
      (let _ := Classical.decRel I.codeSubgraph.Adj; I.codeSubgraph.IsRegularOfDegree d) := Iff.rfl

end IdCodeInstance

/-- For every codeword `u : I.code`, its degree in `I.codeSubgraph` equals `I.codeDegree u.1`. -/
theorem codeSubgraph_degree_eq_codeDegree (I : IdCodeInstance) (u : I.code) :
    (let _ := Classical.decRel I.codeSubgraph.Adj; I.codeSubgraph.degree u) =
      I.codeDegree u.1 := by
  classical
  rw [SimpleGraph.degree, IdCodeInstance.codeDegree_def]
  refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hv
    exact Finset.mem_filter.mpr ⟨v.2, decide_eq_true_eq.mpr hv⟩
  · rw [Finset.mem_filter, decide_eq_true_eq] at hv
    exact ⟨⟨v, hv.1⟩, by simpa using hv.2, rfl⟩

/-- `I.IsCodeRegularOfDegree d` holds if and only if every codeword `u ∈ I.code` has
`I.codeDegree u = d`. -/
theorem isCodeRegularOfDegree_iff_forall_codeDegree (d : ℕ) (I : IdCodeInstance) :
    I.IsCodeRegularOfDegree d ↔ ∀ u ∈ I.code, I.codeDegree u = d := by
  rw [IdCodeInstance.isCodeRegularOfDegree_iff]
  change (∀ u : I.code, (let _ := Classical.decRel I.codeSubgraph.Adj;
    I.codeSubgraph.degree u) = d) ↔ _
  simp_rw [codeSubgraph_degree_eq_codeDegree]
  exact ⟨fun h u hu ↦ h ⟨u, hu⟩, fun h ⟨u, hu⟩ ↦ h u hu⟩

/-- Canonical list encoding of `I : IdCodeInstance` over `Bool ⊕ Bool`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph ⟨I.numVerts, I.graph⟩` with the
`numVerts`-bit characteristic vector of `I.code`. -/
noncomputable def encodeIdCodeInstance (I : IdCodeInstance) : List (Bool ⊕ Bool) :=
  Computability.encodeProdList SimpleGraph.encodeFinGraph id
    (⟨I.numVerts, I.graph⟩, (List.finRange I.numVerts).map fun v ↦ decide (v ∈ I.code))
/-- Definitional unfolding of `encodeIdCodeInstance`. -/
lemma encodeIdCodeInstance_def (I : IdCodeInstance) :
    encodeIdCodeInstance I =
      Computability.encodeProdList SimpleGraph.encodeFinGraph id
        (⟨I.numVerts, I.graph⟩, (List.finRange I.numVerts).map fun v ↦ decide (v ∈ I.code)) := rfl
/-- Explicit concatenation formula for `encodeIdCodeInstance`. -/
theorem encodeIdCodeInstance_apply (I : IdCodeInstance) :
    encodeIdCodeInstance I =
      (SimpleGraph.encodeFinGraph ⟨I.numVerts, I.graph⟩).map Sum.inl ++
        ((List.finRange I.numVerts).map fun v ↦ decide (v ∈ I.code)).map Sum.inr :=
  encodeProdList_apply SimpleGraph.encodeFinGraph id ⟨I.numVerts, I.graph⟩ _
/-- The encoding length of `encodeIdCodeInstance I` is `I.numVerts * I.numVerts + I.numVerts`. -/
@[simp, grind =] theorem length_encodeIdCodeInstance (I : IdCodeInstance) :
    (encodeIdCodeInstance I).length = I.numVerts * I.numVerts + I.numVerts := by
  rw [encodeIdCodeInstance_def, length_encodeProdList]; simp

/-- `encodeIdCodeInstance` is injective on `IdCodeInstance`. -/
theorem encodeIdCodeInstance_injective : Function.Injective encodeIdCodeInstance := by
  intro I₁ I₂ h
  have hG : SimpleGraph.encodeFinGraph ⟨I₁.numVerts, I₁.graph⟩ =
      SimpleGraph.encodeFinGraph ⟨I₂.numVerts, I₂.graph⟩ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeIdCodeInstance_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hC : (List.finRange I₁.numVerts).map (fun v ↦ decide (v ∈ I₁.code)) =
      (List.finRange I₂.numVerts).map (fun v ↦ decide (v ∈ I₂.code)) := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeIdCodeInstance_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hFG := SimpleGraph.encodeFinGraph_injective hG
  cases I₁ with | mk n₁ g₁ c₁ =>
  cases I₂ with | mk n₂ g₂ c₂ =>
  have hn : n₁ = n₂ := congrArg Sigma.fst hFG
  subst hn
  have hg : g₁ = g₂ := Sigma.mk.inj_iff.mp hFG |>.2 |> eq_of_heq
  subst hg
  dsimp only at hC; congr 1; ext v
  have hv := congrArg (fun L : List Bool ↦ L.getD v.1 false) hC
  simpa [List.getD_eq_getElem?_getD, v.2] using hv

/-- The $\mathcal{F}$-\textsc{Id-Code} decision language associated to an instance property
`P : IdCodeInstance → Prop`: instances `I` having a non-empty code (`IsCode I.codeSet`) and
satisfying both `P I` and `I.IsOrientedIdCode`. -/
def fIdCodeLanguage (P : IdCodeInstance → Prop) : Set IdCodeInstance :=
  {I | IsCode I.codeSet ∧ P I ∧ I.IsOrientedIdCode}
/-- Definitional unfolding of `fIdCodeLanguage`. -/
lemma fIdCodeLanguage_def (P : IdCodeInstance → Prop) :
    fIdCodeLanguage P = {I : IdCodeInstance | IsCode I.codeSet ∧ P I ∧ I.IsOrientedIdCode} := rfl
/-- Membership characterization for `fIdCodeLanguage`. -/
@[simp, grind =] theorem mem_fIdCodeLanguage_iff {P : IdCodeInstance → Prop} {I : IdCodeInstance} :
    I ∈ fIdCodeLanguage P ↔ IsCode I.codeSet ∧ P I ∧ I.IsOrientedIdCode := Iff.rfl

/-- The $\mathcal{F}_d$-\textsc{Id-Code} decision language of instances `(G, C)` with non-empty
code `C` whose code-induced subgraph $G[C]$ is $d$-regular and for which `C` is an oriented
identifying code of `G`. -/
def regularIdCodeLanguage (d : ℕ) : Set IdCodeInstance :=
  fIdCodeLanguage (IdCodeInstance.IsCodeRegularOfDegree d)
/-- Definitional unfolding of `regularIdCodeLanguage`. -/
lemma regularIdCodeLanguage_def (d : ℕ) :
    regularIdCodeLanguage d = fIdCodeLanguage (IdCodeInstance.IsCodeRegularOfDegree d) := rfl
/-- Membership characterization for `regularIdCodeLanguage`. -/
@[simp, grind =] theorem mem_regularIdCodeLanguage_iff {d : ℕ} {I : IdCodeInstance} :
    I ∈ regularIdCodeLanguage d ↔
      IsCode I.codeSet ∧ I.IsCodeRegularOfDegree d ∧ I.IsOrientedIdCode := Iff.rfl

/-! ### Section 4: Polynomial-Time Extractors, $d$-Regularity in $\mathrm{P}$, and $\mathrm{NP}$ -/

section ComplexityAndNPMembership

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      (let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j)) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]; congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]; congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

private lemma computableInPolyTime_toProd :
    ComputableInPolyTime encodeIdCodeInstance
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      (fun I ↦ (⟨I.numVerts, I.graph⟩,
        (List.finRange I.numVerts).map fun v ↦ decide (v ∈ I.code))) :=
  (computableInPolyTime_id (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))).reencode fun _ ↦ rfl

/-- Extracting the underlying `SimpleGraph.FinGraph` from `encodeIdCodeInstance` is computable in
polynomial time. -/
theorem computableInPolyTime_finGraph :
    ComputableInPolyTime encodeIdCodeInstance SimpleGraph.encodeFinGraph
      (fun I ↦ ⟨I.numVerts, I.graph⟩) :=
  computableInPolyTime_toProd.comp
    (computableInPolyTime_fst SimpleGraph.encodeFinGraph (id : List Bool → List Bool))

/-- Extracting the characteristic bit-vector of `I.code` from `encodeIdCodeInstance` is computable
in polynomial time. -/
theorem computableInPolyTime_codeMask :
    ComputableInPolyTime encodeIdCodeInstance (id : List Bool → List Bool)
      (fun I ↦ (List.finRange I.numVerts).map fun v ↦ decide (v ∈ I.code)) :=
  computableInPolyTime_toProd.comp
    (computableInPolyTime_snd SimpleGraph.encodeFinGraph (id : List Bool → List Bool))

/-- Extracting the vertex count `I.numVerts` in unary from `encodeIdCodeInstance` is computable in
polynomial time. -/
theorem computableInPolyTime_numVerts :
    ComputableInPolyTime encodeIdCodeInstance unaryUnit IdCodeInstance.numVerts :=
  (computableInPolyTime_codeMask.comp
    (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun I ↦ by simp

/-- The `(u, v)`-entry bit of the adjacency matrix of `I.graph` (defaulting to `false` out of
bounds). -/
noncomputable def instanceAdjBit (I : IdCodeInstance) (u v : ℕ) : Bool :=
  (SimpleGraph.encodeFinGraph ⟨I.numVerts, I.graph⟩).getD (u * I.numVerts + v) false
/-- Definitional unfolding of `instanceAdjBit`. -/
lemma instanceAdjBit_def (I : IdCodeInstance) (u v : ℕ) :
    instanceAdjBit I u v =
      (SimpleGraph.encodeFinGraph ⟨I.numVerts, I.graph⟩).getD (u * I.numVerts + v) false := rfl
/-- For `u, v < I.numVerts`, `instanceAdjBit I u v` decides `I.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩`. -/
theorem instanceAdjBit_eq_decide (I : IdCodeInstance) {u v : ℕ} (hu : u < I.numVerts)
    (hv : v < I.numVerts) :
    instanceAdjBit I u v =
      (let _ := Classical.decRel I.graph.Adj; decide (I.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩)) :=
  encodeFinGraph_getD_entry ⟨I.numVerts, I.graph⟩ ⟨u, hu⟩ ⟨v, hv⟩
/-- For `u, v < I.numVerts`, `instanceAdjBit I u v = true` iff `I.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩`. -/
@[simp, grind =] theorem instanceAdjBit_eq_true_iff (I : IdCodeInstance) {u v : ℕ}
    (hu : u < I.numVerts) (hv : v < I.numVerts) :
    instanceAdjBit I u v = true ↔ I.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical rw [instanceAdjBit_eq_decide I hu hv, decide_eq_true_eq]

/-- The `u`-th bit of the code characteristic vector of `I` (defaulting to `false` out of
bounds). -/
def instanceCodeBit (I : IdCodeInstance) (u : ℕ) : Bool :=
  ((List.finRange I.numVerts).map fun v ↦ decide (v ∈ I.code)).getD u false
/-- Definitional unfolding of `instanceCodeBit`. -/
lemma instanceCodeBit_def (I : IdCodeInstance) (u : ℕ) :
    instanceCodeBit I u =
      ((List.finRange I.numVerts).map fun v ↦ decide (v ∈ I.code)).getD u false := rfl
/-- For `u < I.numVerts`, `instanceCodeBit I u` equals `decide (⟨u, hu⟩ ∈ I.code)`. -/
theorem instanceCodeBit_eq_decide (I : IdCodeInstance) {u : ℕ} (hu : u < I.numVerts) :
    instanceCodeBit I u = decide (⟨u, hu⟩ ∈ I.code) := by
  simp [instanceCodeBit, List.getD_eq_getElem?_getD, hu]
/-- For `u < I.numVerts`, `instanceCodeBit I u = true` iff `⟨u, hu⟩ ∈ I.code`. -/
@[simp, grind =] theorem instanceCodeBit_eq_true_iff (I : IdCodeInstance) {u : ℕ}
    (hu : u < I.numVerts) :
    instanceCodeBit I u = true ↔ (⟨u, hu⟩ : Fin I.numVerts) ∈ I.code := by
  rw [instanceCodeBit_eq_decide I hu, decide_eq_true_eq]

/-- Evaluating `instanceAdjBit p.1.1 p.1.2 p.2` on `((I, u), v)` is computable in polynomial
time. -/
theorem computableInPolyTime_adjBit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit)
      encodeBool (fun p ↦ instanceAdjBit p.1.1 p.1.2 p.2) := by
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hG : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit)
      (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph ⟨p.1.1.numVerts, p.1.1.graph⟩) :=
    ((pfst.comp pfst).comp computableInPolyTime_finGraph).comp hbits0
  have hn : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit)
      unaryUnit (fun p ↦ p.1.1.numVerts) :=
    (pfst.comp pfst).comp computableInPolyTime_numVerts
  exact pgetD hG (padd (pmul (pfst.comp psnd) hn) psnd)

/-- Evaluating `instanceCodeBit p.1 p.2` on `(I, u)` is computable in polynomial time. -/
theorem computableInPolyTime_codeBit :
    ComputableInPolyTime (encodeProdList encodeIdCodeInstance unaryUnit) encodeBool
      (fun p ↦ instanceCodeBit p.1 p.2) :=
  pgetD (pfst.comp computableInPolyTime_codeMask) psnd

/-- Boolean decider checking whether `I.code` is non-empty (`IsCode I.codeSet`). -/
noncomputable def hasNonemptyCodeDecider (I : IdCodeInstance) : Bool :=
  (List.range I.numVerts).any fun u ↦ instanceCodeBit I u
/-- Definitional unfolding of `hasNonemptyCodeDecider`. -/
lemma hasNonemptyCodeDecider_def (I : IdCodeInstance) :
    hasNonemptyCodeDecider I = (List.range I.numVerts).any (fun u ↦ instanceCodeBit I u) := rfl
/-- `hasNonemptyCodeDecider I` returns `true` if and only if `IsCode I.codeSet`. -/
@[simp, grind =] theorem hasNonemptyCodeDecider_eq_true_iff (I : IdCodeInstance) :
    hasNonemptyCodeDecider I = true ↔ IsCode I.codeSet := by
  rw [hasNonemptyCodeDecider_def, IdCodeInstance.isCode_codeSet_iff, List.any_eq_true]
  constructor
  · rintro ⟨u, hu, hbit⟩
    have hlt := List.mem_range.mp hu
    exact ⟨⟨u, hlt⟩, (instanceCodeBit_eq_true_iff I hlt).mp hbit⟩
  · rintro ⟨u, hu⟩
    exact ⟨u.1, List.mem_range.mpr u.2, (instanceCodeBit_eq_true_iff I u.2).mpr hu⟩
/-- `hasNonemptyCodeDecider` is computable in polynomial time. -/
theorem computableInPolyTime_hasNonemptyCodeDecider :
    ComputableInPolyTime encodeIdCodeInstance encodeBool hasNonemptyCodeDecider :=
  computableInPolyTime_numVerts.exists_lt computableInPolyTime_codeBit
/-- The non-empty code property `{I : IdCodeInstance | IsCode I.codeSet}` belongs to
`Computability.InP encodeIdCodeInstance`. -/
theorem inP_isCode : InP encodeIdCodeInstance {I : IdCodeInstance | IsCode I.codeSet} :=
  inP_iff.mpr ⟨hasNonemptyCodeDecider,
    fun I ↦ (hasNonemptyCodeDecider_eq_true_iff I).symm,
    computableInPolyTime_hasNonemptyCodeDecider⟩

/-- Boolean decider for `I.IsCodeRegularOfDegree d`, checking that every vertex `u < I.numVerts` in
`I.code` has exactly `d` neighbors in `I.code`. -/
noncomputable def isCodeRegularOfDegreeDecider (d : ℕ) (I : IdCodeInstance) : Bool :=
  (List.range I.numVerts).all fun u ↦
    !(instanceCodeBit I u) ||
      decide (((List.range I.numVerts).filter
        (fun v ↦ instanceCodeBit I v && instanceAdjBit I u v)).length = d)
/-- Definitional unfolding of `isCodeRegularOfDegreeDecider`. -/
lemma isCodeRegularOfDegreeDecider_def (d : ℕ) (I : IdCodeInstance) :
    isCodeRegularOfDegreeDecider d I =
      ((List.range I.numVerts).all fun u ↦
        !(instanceCodeBit I u) ||
          decide (((List.range I.numVerts).filter
            (fun v ↦ instanceCodeBit I v && instanceAdjBit I u v)).length = d)) := rfl

private lemma length_filter_code_adj_eq_codeDegree (I : IdCodeInstance) {u : ℕ}
    (hu : u < I.numVerts) :
    ((List.range I.numVerts).filter
      (fun v ↦ instanceCodeBit I v && instanceAdjBit I u v)).length =
      I.codeDegree ⟨u, hu⟩ := by
  classical
  have hflt : (List.range I.numVerts).filter
      (fun v ↦ instanceCodeBit I v && instanceAdjBit I u v) =
      (List.range I.numVerts).filter
        (fun v ↦ if hv : v < I.numVerts then
          decide ((⟨v, hv⟩ : Fin I.numVerts) ∈ I.code) &&
            decide (I.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩)
        else false) := by
    refine List.filter_congr fun v hv ↦ ?_
    have hlt : v < I.numVerts := List.mem_range.mp hv
    simp [hlt, instanceCodeBit_eq_decide I hlt, instanceAdjBit_eq_decide I hu hlt]
  rw [hflt, count_range_finset_filter I.numVerts
    (fun v ↦ decide (v ∈ I.code) && decide (I.graph.Adj ⟨u, hu⟩ v)),
    IdCodeInstance.codeDegree_def]
  congr 1; ext v; simp [Finset.mem_filter, Bool.and_eq_true]

/-- `isCodeRegularOfDegreeDecider d I` returns `true` if and only if `I.IsCodeRegularOfDegree d`. -/
@[simp, grind =] theorem isCodeRegularOfDegreeDecider_eq_true_iff (d : ℕ) (I : IdCodeInstance) :
    isCodeRegularOfDegreeDecider d I = true ↔ I.IsCodeRegularOfDegree d := by
  rw [isCodeRegularOfDegree_iff_forall_codeDegree, isCodeRegularOfDegreeDecider_def]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · intro h u hu
    rcases h u.1 u.2 with hnot | hdeg
    · exact Bool.noConfusion (hnot.symm.trans ((instanceCodeBit_eq_true_iff I u.2).mpr hu))
    · rwa [length_filter_code_adj_eq_codeDegree I u.2] at hdeg
  · intro h u hu
    by_cases hmem : (⟨u, hu⟩ : Fin I.numVerts) ∈ I.code
    · right; rw [length_filter_code_adj_eq_codeDegree I hu]; exact h ⟨u, hu⟩ hmem
    · left; exact Bool.eq_false_iff.mpr fun ht ↦ hmem ((instanceCodeBit_eq_true_iff I hu).mp ht)

/-- `isCodeRegularOfDegreeDecider d` is computable in polynomial time. -/
theorem computableInPolyTime_isCodeRegularOfDegree (d : ℕ) :
    ComputableInPolyTime encodeIdCodeInstance encodeBool (isCodeRegularOfDegreeDecider d) := by
  let encU := encodeProdList encodeIdCodeInstance unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hnU : ComputableInPolyTime encU unaryUnit (fun p ↦ p.1.numVerts) :=
    pfst.comp computableInPolyTime_numVerts
  have hcodeV : ComputableInPolyTime encUV encodeBool (fun q ↦ instanceCodeBit q.1.1 q.2) :=
    ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_codeBit
  have hcnt : ComputableInPolyTime encU unaryUnit
      (fun p ↦ ((List.range p.1.numVerts).filter
        (fun v ↦ instanceCodeBit p.1 v && instanceAdjBit p.1 p.2 v)).length) :=
    hnU.count_lt (hcodeV.and computableInPolyTime_adjBit)
  have hbody : ComputableInPolyTime encU encodeBool
      (fun p ↦ !(instanceCodeBit p.1 p.2) ||
        decide (((List.range p.1.numVerts).filter
          (fun v ↦ instanceCodeBit p.1 v && instanceAdjBit p.1 p.2 v)).length = d)) :=
    computableInPolyTime_codeBit.not.or (peq hcnt (computableInPolyTime_const encU unaryUnit d))
  exact computableInPolyTime_numVerts.forall_lt hbody

/-- For every degree `d : ℕ`, the set `{I : IdCodeInstance | I.IsCodeRegularOfDegree d}` belongs to
`Computability.InP encodeIdCodeInstance`. -/
theorem inP_isCodeRegularOfDegree (d : ℕ) :
    InP encodeIdCodeInstance {I : IdCodeInstance | I.IsCodeRegularOfDegree d} :=
  inP_iff.mpr ⟨isCodeRegularOfDegreeDecider d,
    fun I ↦ (isCodeRegularOfDegreeDecider_eq_true_iff d I).symm,
    computableInPolyTime_isCodeRegularOfDegree d⟩

/-- The orientation of `I.graph` decoded from an orientation certificate bit-list `w : List Bool`:
each edge `{u, v}` (`u < v`) is oriented `u → v` if `w.getD (u * n + v) false = true` and `v → u`
otherwise. -/
def certOrientation (I : IdCodeInstance) (w : List Bool) : Digraph (Fin I.numVerts) where
  Adj u v :=
    I.graph.Adj u v ∧
      if u.1 < v.1 then w.getD (u.1 * I.numVerts + v.1) false = true
      else w.getD (v.1 * I.numVerts + u.1) false = false

/-- For every certificate `w : List Bool`, `certOrientation I w` is a valid orientation of
`I.graph`. -/
theorem isOrientationOf_certOrientation (I : IdCodeInstance) (w : List Bool) :
    (certOrientation I w).IsOrientationOf I.graph := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, certOrientation, Digraph.bot_adj, iff_false]
    rintro ⟨⟨hadj, h₁⟩, ⟨_, h₂⟩⟩
    have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne (I.graph.ne_of_adj hadj)
    by_cases hlt : u.1 < v.1
    · have hnlt : ¬ v.1 < u.1 := Nat.not_lt.mpr (le_of_lt hlt)
      simp only [hlt, hnlt, ↓reduceIte] at h₁ h₂
      exact Bool.noConfusion (h₁.symm.trans h₂)
    · have hgt : v.1 < u.1 := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm
      simp only [hlt, hgt, ↓reduceIte] at h₁ h₂
      exact Bool.noConfusion (h₁.symm.trans h₂)
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, certOrientation, SimpleGraph.toDigraph_adj]
    refine ⟨fun h ↦ h.elim And.left fun h' ↦ h'.1.symm, fun hadj ↦ ?_⟩
    have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne (I.graph.ne_of_adj hadj)
    by_cases hlt : u.1 < v.1
    · have hnlt : ¬ v.1 < u.1 := Nat.not_lt.mpr (le_of_lt hlt)
      cases hbit : w.getD (u.1 * I.numVerts + v.1) false
      · exact Or.inr ⟨hadj.symm, by simp [hnlt]⟩
      · exact Or.inl ⟨hadj, by simp [hlt]⟩
    · have hgt : v.1 < u.1 := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm
      cases hbit : w.getD (v.1 * I.numVerts + u.1) false
      · exact Or.inl ⟨hadj, by simp [hlt]⟩
      · exact Or.inr ⟨hadj.symm, by simp [hgt]⟩

/-- Boolean arc indicator for `certOrientation I w` on raw vertex indices `u, v : ℕ`. -/
noncomputable def certArcBit (I : IdCodeInstance) (w : List Bool) (u v : ℕ) : Bool :=
  instanceAdjBit I u v &&
    if decide (u < v) then w.getD (u * I.numVerts + v) false
    else !(w.getD (v * I.numVerts + u) false)

/-- Boolean identifier indicator `c ∈ orientedIdentifier (certOrientation I w) I.codeSet u` on raw
vertex indices `u, c : ℕ`. -/
noncomputable def certIdBit (I : IdCodeInstance) (w : List Bool) (u c : ℕ) : Bool :=
  instanceCodeBit I c && (certArcBit I w u c || decide (c = u))

private lemma certIdBit_eq_true_iff (I : IdCodeInstance) (w : List Bool) (u c : Fin I.numVerts) :
    certIdBit I w u.1 c.1 = true ↔
      c ∈ orientedIdentifier (certOrientation I w) I.codeSet u := by
  by_cases hlt : u < c <;>
    simp [certIdBit, certArcBit, mem_orientedIdentifier_iff, IdCodeInstance.mem_codeSet_iff,
      certOrientation, hlt, Fin.val_fin_lt, instanceCodeBit_eq_true_iff I c.2,
      instanceAdjBit_eq_true_iff I u.2 c.2, Fin.ext_iff, and_comm]

/-- Polynomial-time Boolean verifier for `IdCodeInstance.IsOrientedIdCode`: given `(I, w)`, verifies
that in `certOrientation I w` every vertex `u < I.numVerts` has a non-empty identifier in `I.code`
and any two distinct vertices `u ≠ v` are separated by some codeword `c ∈ I.code`. -/
noncomputable def orientedIdCodeVerifier (p : IdCodeInstance × List Bool) : Bool :=
  let I := p.1
  let w := p.2
  let n := I.numVerts
  ((List.range n).all fun u ↦ (List.range n).any fun c ↦ certIdBit I w u c) &&
    ((List.range n).all fun u ↦
      (List.range n).all fun v ↦
        decide (u = v) ||
          (List.range n).any fun c ↦ !(certIdBit I w u c == certIdBit I w v c))

/-- `orientedIdCodeVerifier (I, w) = true` if and only if `I.codeSet` is an identifying code of
`certOrientation I w`. -/
theorem orientedIdCodeVerifier_eq_true_iff (I : IdCodeInstance) (w : List Bool) :
    orientedIdCodeVerifier (I, w) = true ↔
      IsDigraphIdCode (certOrientation I w) I.codeSet := by
  rw [orientedIdCodeVerifier, isDigraphIdCode_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  refine and_congr ?_ ?_
  · exact ⟨fun h u ↦ let ⟨c, hc, hb⟩ := h u.1 u.2; ⟨⟨c, hc⟩, (certIdBit_eq_true_iff I w u _).mp hb⟩,
      fun h u hu ↦ let ⟨c, hc⟩ := h ⟨u, hu⟩; ⟨c.1, c.2, (certIdBit_eq_true_iff I w _ c).mpr hc⟩⟩
  · constructor
    · intro h u v huv
      apply Fin.ext
      rcases h u.1 u.2 v.1 v.2 with heq | ⟨c, hc, hne⟩
      · exact heq
      · exfalso; apply hne
        rw [Bool.eq_iff_iff, certIdBit_eq_true_iff I w u ⟨c, hc⟩,
          certIdBit_eq_true_iff I w v ⟨c, hc⟩, huv]
    · intro hinj u hu v hv
      by_cases heq : u = v
      · exact Or.inl heq
      · right
        have hne_set :
            orientedIdentifier (certOrientation I w) I.codeSet ⟨u, hu⟩ ≠
              orientedIdentifier (certOrientation I w) I.codeSet ⟨v, hv⟩ :=
          fun h ↦ heq (congrArg Fin.val (hinj h))
        obtain ⟨c, hc⟩ := not_forall.mp (mt Set.ext hne_set)
        refine ⟨c.1, c.2, fun hbit ↦ hc ?_⟩
        rw [← certIdBit_eq_true_iff I w ⟨u, hu⟩ c, ← certIdBit_eq_true_iff I w ⟨v, hv⟩ c, hbit]

/-- `orientedIdCodeVerifier` is computable in polynomial time. -/
theorem computableInPolyTime_orientedIdCodeVerifier :
    ComputableInPolyTime (encodeProdList encodeIdCodeInstance (id : List Bool → List Bool))
      encodeBool orientedIdCodeVerifier := by
  let enc := encodeProdList encodeIdCodeInstance (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.numVerts) :=
    pfst.comp computableInPolyTime_numVerts
  have hId2 : ComputableInPolyTime enc2 encodeBool
      (fun q : ((IdCodeInstance × List Bool) × ℕ) × ℕ ↦
        certIdBit q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    have hI : ComputableInPolyTime enc2 encodeIdCodeInstance (fun q ↦ q.1.1.1) :=
      (pfst.comp pfst).comp pfst
    have hw : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
      (pfst.comp pfst).comp psnd
    have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.numVerts) :=
      hI.comp computableInPolyTime_numVerts
    have hu : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
    have hc : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
    have hcodeC := (hI.prodMk hc).comp computableInPolyTime_codeBit
    have hadjUC := ((hI.prodMk hu).prodMk hc).comp computableInPolyTime_adjBit
    have hbr := ComputableInPolyTime.ite (plt hu hc)
      (pgetD hw (padd (pmul hu hn2) hc))
      (pgetD hw (padd (pmul hc hn2) hu)).not
    exact hcodeC.and ((hadjUC.and hbr).or (peq hc hu))
  have hpart1 : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range p.1.numVerts).all fun u ↦
        (List.range p.1.numVerts).any fun c ↦ certIdBit p.1 p.2 u c) :=
    hn.forall_lt ((pfst.comp hn).exists_lt hId2)
  have hId3U : ComputableInPolyTime enc3 encodeBool
      (fun r : (((IdCodeInstance × List Bool) × ℕ) × ℕ) × ℕ ↦
        certIdBit r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.2) :=
    (((pfst.comp pfst).comp pfst).prodMk ((pfst.comp pfst).comp psnd) |>.prodMk psnd).comp hId2
  have hId3V : ComputableInPolyTime enc3 encodeBool
      (fun r : (((IdCodeInstance × List Bool) × ℕ) × ℕ) × ℕ ↦
        certIdBit r.1.1.1.1 r.1.1.1.2 r.1.2 r.2) :=
    (((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd) |>.prodMk psnd).comp hId2
  have hdiff3 := (hId3U.beq_bool hId3V).not
  have hex3 := ((pfst.comp pfst).comp hn).exists_lt hdiff3
  have hpair2 := (peq (pfst.comp psnd) psnd).or hex3
  have hpart2 := hn.forall_lt ((pfst.comp hn).forall_lt hpair2)
  exact hpart1.and hpart2

private lemma exists_cert_of_isOrientationOf (I : IdCodeInstance) {D : Digraph (Fin I.numVerts)}
    (hD : D.IsOrientationOf I.graph) :
    ∃ w : List Bool, w.length = I.numVerts * I.numVerts ∧ certOrientation I w = D := by
  classical
  let w : List Bool :=
    (List.finRange I.numVerts).flatMap fun u ↦
      (List.finRange I.numVerts).map fun v ↦ decide (D.Adj u v)
  have hw_len : w.length = I.numVerts * I.numVerts := by
    simp [w, List.length_flatMap, List.map_const', List.sum_replicate]
  have hw_getD : ∀ u v : Fin I.numVerts,
      w.getD (u.1 * I.numVerts + v.1) false = decide (D.Adj u v) := fun u v ↦ by
    rw [List.getD_eq_getElem?_getD]; dsimp only [w]
    rw [getElem?_flatMap_const (m := I.numVerts) (fun _ ↦ by simp) _ u.1 v.1 v.2]
    simp [u.2, v.2]
  refine ⟨w, hw_len, ?_⟩
  ext u v
  simp only [certOrientation, hw_getD, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hadjG, hbit⟩
    by_cases hlt : u.1 < v.1
    · simpa [hlt] using hbit
    · simp only [hlt, ↓reduceIte] at hbit
      exact (hD.adj_or_adj_of_adj hadjG).resolve_right hbit
  · intro hadjD
    refine ⟨hD.adj_of_adj hadjD, ?_⟩
    by_cases hlt : u.1 < v.1
    · simp [hlt, hadjD]
    · simp [hlt, hD.isOriented.not_adj_symm hadjD]

/-- The unconditional oriented identifying code language
`{I : IdCodeInstance | I.IsOrientedIdCode}` belongs to
`Computability.InNP encodeIdCodeInstance`. -/
theorem isOrientedIdCodeLanguage_inNP :
    InNP encodeIdCodeInstance {I : IdCodeInstance | I.IsOrientedIdCode} := by
  refine inNP_iff.mpr ⟨Polynomial.X, orientedIdCodeVerifier,
    computableInPolyTime_orientedIdCodeVerifier, fun I ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, IdCodeInstance.isOrientedIdCode_iff, IsOrientedIdCode,
    Polynomial.eval_X, orientedIdCodeVerifier_eq_true_iff]
  constructor
  · rintro ⟨D, hD_or, hD_id⟩
    obtain ⟨w, hw_len, hw_eq⟩ := exists_cert_of_isOrientationOf I hD_or
    refine ⟨w, ?_, hw_eq.symm ▸ hD_id⟩
    rw [hw_len, length_encodeIdCodeInstance]; omega
  · rintro ⟨w, _, hV⟩
    exact ⟨certOrientation I w, isOrientationOf_certOrientation I w, hV⟩

/-- If an instance family property `P : IdCodeInstance → Prop` is decidable in polynomial time
(`InP encodeIdCodeInstance {I | P I}`), then `fIdCodeLanguage P` belongs to
`InNP encodeIdCodeInstance`. -/
theorem fIdCodeLanguage_inNP_of_inP {P : IdCodeInstance → Prop}
    (hP : InP encodeIdCodeInstance {I | P I}) :
    InNP encodeIdCodeInstance (fIdCodeLanguage P) := by
  have heq : fIdCodeLanguage P =
      ({I : IdCodeInstance | I.IsOrientedIdCode} ∩ {I | IsCode I.codeSet}) ∩
        {I | P I} := by
    ext I; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_fIdCodeLanguage_iff]; tauto
  rw [heq]; exact (isOrientedIdCodeLanguage_inNP.inter_inP inP_isCode).inter_inP hP

/-- For every fixed degree `d : ℕ`, the $d$-regular oriented identifying code language
`regularIdCodeLanguage d` belongs to `Computability.InNP encodeIdCodeInstance`. -/
theorem regularIdCodeLanguage_inNP (d : ℕ) :
    InNP encodeIdCodeInstance (regularIdCodeLanguage d) :=
  fIdCodeLanguage_inNP_of_inP (inP_isCodeRegularOfDegree d)

private lemma computableInPolyTime_drop_sq :
    ComputableInPolyTime (encodeProdList encodeIdCodeInstance (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p ↦ p.2.drop (p.1.numVerts * p.1.numVerts)) := by
  let enc := encodeProdList encodeIdCodeInstance (id : List Bool → List Bool)
  let step : ((IdCodeInstance × List Bool) × ℕ) × List Bool → List Bool := List.tail ∘ Prod.snd
  have htail_drop : ∀ (k : ℕ) (L : List Bool), (L.drop k).tail = L.drop (k + 1) := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hinv : ∀ p k, iterUnary step Prod.snd p k = p.2.drop k := fun ⟨_, L⟩ k ↦ by
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih => rw [iterUnary_succ, ih]; exact htail_drop k L
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.numVerts) :=
    pfst.comp computableInPolyTime_numVerts
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun p ↦ p.1.numVerts * p.1.numVerts) := pmul hn hn
  exact (hbound.iterate_unary psnd (psnd.comp computableInPolyTime_list_tail) Polynomial.X
    fun ⟨I, w⟩ j _ ↦ by
      change (iterUnary step Prod.snd (I, w) j).length ≤ _
      rw [hinv (I, w) j]
      simp only [enc, List.length_drop, Polynomial.eval_X, length_encodeProdList, id_eq]
      omega).of_eq fun p ↦ hinv p (p.1.numVerts * p.1.numVerts)

private lemma orientedIdCodeVerifier_append (I : IdCodeInstance) (w₂ w₁ : List Bool)
    (hw₂ : w₂.length = I.numVerts * I.numVerts) :
    orientedIdCodeVerifier (I, w₂ ++ w₁) = orientedIdCodeVerifier (I, w₂) := by
  rw [Bool.eq_iff_iff, orientedIdCodeVerifier_eq_true_iff, orientedIdCodeVerifier_eq_true_iff]
  have hcert : certOrientation I (w₂ ++ w₁) = certOrientation I w₂ := by
    ext u v
    have h1 : u.1 * I.numVerts + v.1 < w₂.length := by
      rw [hw₂]
      calc u.1 * I.numVerts + v.1
        _ < u.1 * I.numVerts + I.numVerts := Nat.add_lt_add_left v.2 _
        _ = (u.1 + 1) * I.numVerts := by rw [Nat.add_one_mul]
        _ ≤ I.numVerts * I.numVerts := Nat.mul_le_mul_right _ u.2
    have h2 : v.1 * I.numVerts + u.1 < w₂.length := by
      rw [hw₂]
      calc v.1 * I.numVerts + u.1
        _ < v.1 * I.numVerts + I.numVerts := Nat.add_lt_add_left u.2 _
        _ = (v.1 + 1) * I.numVerts := by rw [Nat.add_one_mul]
        _ ≤ I.numVerts * I.numVerts := Nat.mul_le_mul_right _ v.2
    simp [certOrientation, List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
      List.getElem?_append_left h2]
  rw [hcert]

/-- If an instance family property `P : IdCodeInstance → Prop` belongs to
`InNP encodeIdCodeInstance {I | P I}`, then `fIdCodeLanguage P` also belongs to
`InNP encodeIdCodeInstance`. -/
theorem fIdCodeLanguage_inNP_of_inNP {P : IdCodeInstance → Prop}
    (hP : InNP encodeIdCodeInstance {I | P I}) :
    InNP encodeIdCodeInstance (fIdCodeLanguage P) := by
  rcases inNP_iff.mp hP with ⟨q, V, hVP, hVL⟩
  let enc := encodeProdList encodeIdCodeInstance (id : List Bool → List Bool)
  have hdrop : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ p.2.drop (p.1.numVerts * p.1.numVerts)) := computableInPolyTime_drop_sq
  have hlenDrop : ComputableInPolyTime enc unaryUnit
      (fun p ↦ (p.2.drop (p.1.numVerts * p.1.numVerts)).length) :=
    hdrop.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hqBound : ComputableInPolyTime enc unaryUnit
      (fun p ↦ q.eval (encodeIdCodeInstance p.1).length) :=
    pfst.comp (computableInPolyTime_evalPoly_unary encodeIdCodeInstance q)
  have hVdrop : ComputableInPolyTime enc encodeBool
      (fun p ↦ V (p.1, p.2.drop (p.1.numVerts * p.1.numVerts))) :=
    (pfst.prodMk hdrop).comp hVP
  have hcode : ComputableInPolyTime enc encodeBool (fun p ↦ hasNonemptyCodeDecider p.1) :=
    pfst.comp computableInPolyTime_hasNonemptyCodeDecider
  have hcomb :=
    (hcode.and ((ple hlenDrop hqBound).and hVdrop)).and computableInPolyTime_orientedIdCodeVerifier
  refine inNP_iff.mpr ⟨Polynomial.X + q, _, hcomb, fun I ↦ ?_⟩
  simp only [mem_fIdCodeLanguage_iff, Polynomial.eval_add, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq, hasNonemptyCodeDecider_eq_true_iff]
  constructor
  · rintro ⟨hcodeI, hPI, D, hD_or, hD_id⟩
    obtain ⟨w₁, hw₁_len, hw₁_V⟩ := (hVL I).mp hPI
    obtain ⟨w₂, hw₂_len, hw₂_eq⟩ := exists_cert_of_isOrientationOf I hD_or
    refine ⟨w₂ ++ w₁, ?_, ?_⟩
    · have hlen := length_encodeIdCodeInstance I
      rw [List.length_append, hw₂_len]; omega
    · rw [List.drop_left' hw₂_len, orientedIdCodeVerifier_append I w₂ w₁ hw₂_len,
        orientedIdCodeVerifier_eq_true_iff, hw₂_eq]
      exact ⟨⟨hcodeI, hw₁_len, hw₁_V⟩, hD_id⟩
  · rintro ⟨w, _, ⟨hcodeI, hw₁_len, hw₁_V⟩, hV₂⟩
    exact ⟨hcodeI, (hVL I).mpr ⟨w.drop (I.numVerts * I.numVerts), hw₁_len, hw₁_V⟩,
      certOrientation I w, isOrientationOf_certOrientation I w,
      (orientedIdCodeVerifier_eq_true_iff I w).mp hV₂⟩

end ComplexityAndNPMembership

/-! ### Section 5: Concrete Non-Vacuity Witnesses for $d = 0$ and $d = 1$ -/

section NonVacuityWitnesses

/-- Concrete positive witness for `regularIdCodeLanguage 0`: the single-vertex edgeless graph with
`code = {0}`. -/
def yesWitnessRegularZero : IdCodeInstance where
  numVerts := 1
  graph := ⊥
  code := {0}

/-- Concrete negative witness for `regularIdCodeLanguage 0`: two isolated vertices with non-empty
`code = {0}`. -/
def noWitnessRegularZero : IdCodeInstance where
  numVerts := 2
  graph := ⊥
  code := {0}

/-- `yesWitnessRegularZero` has a non-empty code (`IsCode`). -/
theorem yesWitnessRegularZero_isCode : IsCode yesWitnessRegularZero.codeSet := by
  dsimp only [yesWitnessRegularZero, IdCodeInstance.codeSet]; exact ⟨0, by simp⟩

/-- `noWitnessRegularZero` has a non-empty code (`IsCode`). -/
theorem noWitnessRegularZero_isCode : IsCode noWitnessRegularZero.codeSet := by
  dsimp only [noWitnessRegularZero, IdCodeInstance.codeSet]; exact ⟨0, by simp⟩

/-- `noWitnessRegularZero` has $0$-regular code-induced subgraph. -/
theorem noWitnessRegularZero_isCodeRegularOfDegree :
    noWitnessRegularZero.IsCodeRegularOfDegree 0 := by
  rw [isCodeRegularOfDegree_iff_forall_codeDegree]
  dsimp only [noWitnessRegularZero, IdCodeInstance.codeDegree]
  intro u _
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _; simp

/-- `yesWitnessRegularZero` belongs to `regularIdCodeLanguage 0`. -/
theorem yesWitnessRegularZero_mem : yesWitnessRegularZero ∈ regularIdCodeLanguage 0 := by
  rw [mem_regularIdCodeLanguage_iff, isCodeRegularOfDegree_iff_forall_codeDegree]
  refine ⟨yesWitnessRegularZero_isCode, ?_, ?_⟩
  · dsimp only [yesWitnessRegularZero, IdCodeInstance.codeDegree]
    intro u _
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _; simp
  · dsimp only [yesWitnessRegularZero, IdCodeInstance.IsOrientedIdCode, IdCodeInstance.codeSet]
    refine ⟨⊥, Digraph.isOrientationOf_bot_iff.mpr rfl, fun u ↦ ?_, fun u v _ ↦ ?_⟩
    · exact ⟨u, self_mem_orientedIdentifier_of_mem ⊥ (by fin_cases u; simp)⟩
    · exact Subsingleton.elim u v

/-- `noWitnessRegularZero` does not belong to `regularIdCodeLanguage 0`. -/
theorem noWitnessRegularZero_notMem : noWitnessRegularZero ∉ regularIdCodeLanguage 0 := by
  rw [mem_regularIdCodeLanguage_iff]
  dsimp only [noWitnessRegularZero, IdCodeInstance.IsOrientedIdCode, IdCodeInstance.codeSet]
  rintro ⟨_, _, D, hD_or, hD⟩
  rcases hD.1 (1 : Fin 2) with ⟨c, hc⟩
  have h1 : (1 : Fin 2) ∉ (({0} : Finset (Fin 2)) : Set (Fin 2)) := by simp
  have hsub := orientedIdentifier_subset_codeNeighborSet_of_notMem hD_or h1 hc
  simp at hsub

/-- Non-vacuity of `regularIdCodeLanguage 0`: both a member and a non-member with non-empty
$0$-regular code-induced subgraphs exist. -/
theorem exists_mem_and_not_mem_regularIdCodeLanguage_zero :
    ∃ I₁ I₂ : IdCodeInstance,
      IsCode I₁.codeSet ∧ IsCode I₂.codeSet ∧
        I₁.IsCodeRegularOfDegree 0 ∧ I₂.IsCodeRegularOfDegree 0 ∧
        I₁ ∈ regularIdCodeLanguage 0 ∧ I₂ ∉ regularIdCodeLanguage 0 :=
  ⟨yesWitnessRegularZero, noWitnessRegularZero,
    yesWitnessRegularZero_isCode, noWitnessRegularZero_isCode,
    yesWitnessRegularZero_mem.2.1, noWitnessRegularZero_isCodeRegularOfDegree,
    yesWitnessRegularZero_mem, noWitnessRegularZero_notMem⟩

/-- Concrete positive witness for `regularIdCodeLanguage 1`: the complete graph $K_2$ on `Fin 2`
with `code = Finset.univ`. -/
def yesWitnessRegularOne : IdCodeInstance where
  numVerts := 2
  graph := ⊤
  code := Finset.univ

/-- Concrete negative witness for `regularIdCodeLanguage 1`: the 2-vertex edgeless graph with
`code = Finset.univ`. -/
def noWitnessRegularOne : IdCodeInstance where
  numVerts := 2
  graph := ⊥
  code := Finset.univ

/-- `yesWitnessRegularOne` belongs to `regularIdCodeLanguage 1`. -/
theorem yesWitnessRegularOne_mem : yesWitnessRegularOne ∈ regularIdCodeLanguage 1 := by
  rw [mem_regularIdCodeLanguage_iff, isCodeRegularOfDegree_iff_forall_codeDegree]
  refine ⟨by dsimp only [yesWitnessRegularOne, IdCodeInstance.codeSet]; exact ⟨0, by simp⟩,
    ?_, ?_⟩
  · dsimp only [yesWitnessRegularOne, IdCodeInstance.codeDegree]
    intro u _
    have htop : ∀ v : Fin 2,
        (let _ := Classical.decRel (⊤ : SimpleGraph (Fin 2)).Adj;
          decide ((⊤ : SimpleGraph (Fin 2)).Adj u v)) = decide (u ≠ v) := fun v ↦ by
      classical simp
    simp_rw [htop]; fin_cases u <;> rfl
  · dsimp only [yesWitnessRegularOne, IdCodeInstance.IsOrientedIdCode, IdCodeInstance.codeSet]
    obtain ⟨D, hD⟩ := (⊤ : SimpleGraph (Fin 2)).exists_isOrientationOf
    have hmem : ∀ x : Fin 2, x ∈ ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) :=
      fun x ↦ Finset.mem_coe.mpr (Finset.mem_univ x)
    refine ⟨D, hD, fun u ↦ orientedIdentifier_nonempty_of_mem D (hmem u), fun u v huv ↦ ?_⟩
    by_contra hne
    exact orientedIdentifier_ne_of_adj_of_isOrientationOf hD (hmem u) (hmem v) hne huv

/-- `noWitnessRegularOne` does not belong to `regularIdCodeLanguage 1`. -/
theorem noWitnessRegularOne_notMem : noWitnessRegularOne ∉ regularIdCodeLanguage 1 := by
  rw [mem_regularIdCodeLanguage_iff, isCodeRegularOfDegree_iff_forall_codeDegree]
  dsimp only [noWitnessRegularOne, IdCodeInstance.codeDegree]
  rintro ⟨_, hreg, _⟩
  have h0 := hreg (0 : Fin 2) (Finset.mem_univ (0 : Fin 2))
  have hempty : (Finset.univ.filter fun v : Fin 2 ↦
      let _ := Classical.decRel (⊥ : SimpleGraph (Fin 2)).Adj;
      decide ((⊥ : SimpleGraph (Fin 2)).Adj 0 v)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro x _; simp
  rw [hempty] at h0; simp at h0

/-- Non-vacuity of `regularIdCodeLanguage 1`: both a member and a non-member with non-empty code
exist. -/
theorem exists_mem_and_not_mem_regularIdCodeLanguage_one :
    ∃ I₁ I₂ : IdCodeInstance,
      IsCode I₁.codeSet ∧ IsCode I₂.codeSet ∧
        I₁ ∈ regularIdCodeLanguage 1 ∧ I₂ ∉ regularIdCodeLanguage 1 :=
  ⟨yesWitnessRegularOne, noWitnessRegularOne,
    yesWitnessRegularOne_mem.1,
    by dsimp only [noWitnessRegularOne, IdCodeInstance.codeSet]; exact ⟨0, by simp⟩,
    yesWitnessRegularOne_mem, noWitnessRegularOne_notMem⟩

end NonVacuityWitnesses

end Papers.arxiv_2608_26593
