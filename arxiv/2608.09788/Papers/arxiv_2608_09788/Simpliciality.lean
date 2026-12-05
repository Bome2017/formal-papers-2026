module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason LaRuez, Brendan Rooney, "Preferential
   Attachment as a Simpliciality-Enforcing Mechanism in Hypergraphs", arXiv:2608.09788,
   https://arxiv.org/abs/2608.09788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.Hypergraph.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Hypergraph Simpliciality and Dynamic Programming Downward Closure

This module formalizes the hypergraph simpliciality concepts and dynamic programming downward
closure characterization from Sections 1–2 of LaRuez and Rooney (`arXiv:2608.09788`) in Lean with
standard axioms.

Specifically, for a set-based undirected hypergraph `H : Hypergraph V`:
1. The *induced simplicial complex* `inducedSimplicialComplex H : PreAbstractSimplicialComplex V`
   (and its singleton-closure `inducedAbstractSimplicialComplex H : AbstractSimplicialComplex V`)
   collects all nonempty finite subsets of hyperedges of `H`.
2. Full *downward closure* `IsDownwardlyClosed H e` requires every nonempty proper subset of `e` to
   be a hyperedge of `H`, yielding the downwardly closed edge set `downwardlyClosedEdges H` and
   the *simplicial fraction* `simplicialFraction H`, which equals `1` if and only if `H` is
   already a simplicial complex.
3. Size-restricted downward closure `IsDownwardlyClosedAbove k H e` restricts subset checks to
   finite subsets of cardinality at least `k`, giving `restrictedEdges m H`,
   `restrictedDownwardlyClosedEdges k m H`, `restrictedSimplicialFraction k m H`, and the Landry et
   al. *simplicial fraction* `landrySimplicialFraction H = restrictedSimplicialFraction 2 3 H`.
4. Inductive one-vertex-deletion characterizations (`isDownwardlyClosedAbove_iff_erase` and
   `isDownwardlyClosed_iff_erase`), together with the `(ncard - 1)`-subset characterization and a
   verified computable dynamic-programming predicate `dpDownwardClosed` on
   `hypergraphOfFinsets V E`.
5. Concrete non-vacuity and benchmark witnesses on `Fin 3` and `Fin 4` realizing simplicial
   fractions `1`, `0`, and `1 / 2`, as well as illustrating why size-`2` edges are excluded from the
   denominator of `landrySimplicialFraction`.

## Main declarations

- `Papers.arxiv_2608_09788.hypergraphOfFinsets`: bridge from `Finset (Finset V)` to
  `Hypergraph V`.
- `Papers.arxiv_2608_09788.inducedSimplicialComplex`,
  `Papers.arxiv_2608_09788.inducedAbstractSimplicialComplex`: induced precomplex and abstract
  simplicial complex of a hypergraph.
- `Papers.arxiv_2608_09788.IsDownwardlyClosed`,
  `Papers.arxiv_2608_09788.downwardlyClosedEdges`,
  `Papers.arxiv_2608_09788.simplicialFraction`,
  `Papers.arxiv_2608_09788.simplicialFraction_eq_one_iff`,
  `Papers.arxiv_2608_09788.simplicialFraction_eq_one_iff_edgeSet_eq_inducedSimplicialComplex`:
  full downward closure and characterization of simpliciality at `simplicialFraction H = 1`.
- `Papers.arxiv_2608_09788.IsDownwardlyClosedAbove`,
  `Papers.arxiv_2608_09788.restrictedEdges`,
  `Papers.arxiv_2608_09788.restrictedDownwardlyClosedEdges`,
  `Papers.arxiv_2608_09788.restrictedSimplicialFraction`,
  `Papers.arxiv_2608_09788.landrySimplicialFraction`: size-restricted downward closure and the
  Landry et al. simplicial fraction.
- `Papers.arxiv_2608_09788.isDownwardlyClosed_iff_erase`,
  `Papers.arxiv_2608_09788.isDownwardlyClosedAbove_iff_erase`,
  `Papers.arxiv_2608_09788.dpDownwardClosed`,
  `Papers.arxiv_2608_09788.dpDownwardClosed_eq_true_iff`: dynamic programming characterizations
  and computable verification.

## Source correspondence

- `\label{s:intro}` (`Simpliciality_Hypergraphs.tex`):
  `inducedSimplicialComplex`, `inducedAbstractSimplicialComplex`, `inducedSimplicialComplex_le_iff`.
- `\label{s:simpliciality}` (`Simpliciality_Hypergraphs.tex`):
  `IsDownwardlyClosed`, `downwardlyClosedEdges`, `simplicialFraction`,
  `simplicialFraction_eq_one_iff`, `IsDownwardlyClosedAbove`, `restrictedEdges`,
  `restrictedDownwardlyClosedEdges`, `restrictedSimplicialFraction`, `landrySimplicialFraction`,
  `isDownwardlyClosed_iff_erase`, `isDownwardlyClosedAbove_iff_erase`, `dpDownwardClosed`,
  `dpDownwardClosed_eq_true_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09788

open scoped Hypergraph

/-! ### Finite-Set Hypergraph Carrier -/

section FiniteSetHypergraphs

/-- Hypergraph on ground type `V` with vertex set `Set.univ` and edge set given by coercing each
finite hyperedge in `E : Finset (Finset V)` to `Set V`. -/
def hypergraphOfFinsets (V : Type*) (E : Finset (Finset V)) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := (fun s : Finset V ↦ (s : Set V)) '' (E : Set (Finset V))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `hypergraphOfFinsets`. -/
lemma hypergraphOfFinsets_def (V : Type*) (E : Finset (Finset V)) :
    hypergraphOfFinsets V E =
      { vertexSet := Set.univ
        edgeSet := (fun s : Finset V ↦ (s : Set V)) '' (E : Set (Finset V))
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } :=
  rfl

/-- The vertex set of `hypergraphOfFinsets V E` is `Set.univ`. -/
@[simp]
theorem hypergraphOfFinsets_vertexSet (V : Type*) (E : Finset (Finset V)) :
    V(hypergraphOfFinsets V E) = Set.univ :=
  rfl

/-- The edge set of `hypergraphOfFinsets V E` is the image of `E` under coercion to `Set V`. -/
theorem hypergraphOfFinsets_edgeSet (V : Type*) (E : Finset (Finset V)) :
    E(hypergraphOfFinsets V E) = (fun s : Finset V ↦ (s : Set V)) '' (E : Set (Finset V)) :=
  rfl

/-- Membership characterization for `E(hypergraphOfFinsets V E)`. -/
@[simp, grind =]
theorem mem_edgeSet_hypergraphOfFinsets_iff {V : Type*} {E : Finset (Finset V)} {e : Set V} :
    e ∈ E(hypergraphOfFinsets V E) ↔ ∃ s ∈ E, (s : Set V) = e :=
  Iff.rfl

/-- A coerced finset belongs to `E(hypergraphOfFinsets V E)` if and only if it belongs to `E`. -/
@[grind =]
theorem coe_mem_hypergraphOfFinsets_iff {V : Type*} {E : Finset (Finset V)} {s : Finset V} :
    (s : Set V) ∈ E(hypergraphOfFinsets V E) ↔ s ∈ E := by
  simp only [mem_edgeSet_hypergraphOfFinsets_iff]
  exact ⟨fun ⟨t, ht, hte⟩ ↦ Finset.coe_injective hte ▸ ht, fun hs ↦ ⟨s, hs, rfl⟩⟩

/-- Every `hypergraphOfFinsets V E` has a finite edge set. -/
theorem finite_edgeSet_hypergraphOfFinsets (V : Type*) (E : Finset (Finset V)) :
    E(hypergraphOfFinsets V E).Finite :=
  E.finite_toSet.image _

/-- Every hyperedge of `hypergraphOfFinsets V E` is finite. -/
theorem finite_of_mem_hypergraphOfFinsets {V : Type*} {E : Finset (Finset V)} {e : Set V}
    (he : e ∈ E(hypergraphOfFinsets V E)) : e.Finite := by
  obtain ⟨s, _, rfl⟩ := he
  exact s.finite_toSet

/-- The size of `hypergraphOfFinsets V E` equals `E.card`. -/
@[simp]
theorem size_hypergraphOfFinsets (V : Type*) (E : Finset (Finset V)) :
    (hypergraphOfFinsets V E).size = E.card := by
  rw [Hypergraph.size_def, hypergraphOfFinsets_edgeSet,
    Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

/-- `hypergraphOfFinsets V E` has nonempty edges if and only if `∅ ∉ E`. -/
theorem hasNonemptyEdges_hypergraphOfFinsets_iff (V : Type*) (E : Finset (Finset V)) :
    (hypergraphOfFinsets V E).HasNonemptyEdges ↔ ∅ ∉ E := by
  rw [Hypergraph.hasNonemptyEdges_iff_empty_notMem, ← Finset.coe_empty,
    coe_mem_hypergraphOfFinsets_iff]

end FiniteSetHypergraphs

/-! ### Induced Simplicial Complex -/

section InducedSimplicialComplex

variable {V : Type*}

/-- The *induced simplicial complex* of a hypergraph `H`: the `PreAbstractSimplicialComplex V`
whose faces are all nonempty finite subsets `s : Finset V` contained in some hyperedge `e ∈ E(H)`.
-/
def inducedSimplicialComplex (H : Hypergraph V) : PreAbstractSimplicialComplex V where
  faces := {s : Finset V | s.Nonempty ∧ ∃ e ∈ E(H), (s : Set V) ⊆ e}
  isRelLowerSet_faces := fun {_} hs ↦
    ⟨hs.1, fun {_} hts ht ↦
      let ⟨e, he, hse⟩ := hs.2
      ⟨ht, e, he, (Finset.coe_subset.mpr hts).trans hse⟩⟩

/-- Definitional unfolding of the face set of `inducedSimplicialComplex H`. -/
lemma inducedSimplicialComplex_def (H : Hypergraph V) :
    (inducedSimplicialComplex H).faces =
      {s : Finset V | s.Nonempty ∧ ∃ e ∈ E(H), (s : Set V) ⊆ e} :=
  rfl

/-- Membership characterization for `inducedSimplicialComplex H`. -/
@[simp, grind =]
theorem mem_inducedSimplicialComplex_iff {H : Hypergraph V} {s : Finset V} :
    s ∈ inducedSimplicialComplex H ↔ s.Nonempty ∧ ∃ e ∈ E(H), (s : Set V) ⊆ e :=
  Iff.rfl

/-- Face-set membership characterization for `inducedSimplicialComplex H`. -/
theorem mem_inducedSimplicialComplex_faces_iff {H : Hypergraph V} {s : Finset V} :
    s ∈ (inducedSimplicialComplex H).faces ↔ s.Nonempty ∧ ∃ e ∈ E(H), (s : Set V) ⊆ e :=
  Iff.rfl

/-- The *induced abstract simplicial complex* obtained by adjoining all vertex singletons to
`inducedSimplicialComplex H`. -/
def inducedAbstractSimplicialComplex (H : Hypergraph V) : AbstractSimplicialComplex V :=
  (inducedSimplicialComplex H).addSingletons

/-- Definitional unfolding of `inducedAbstractSimplicialComplex`. -/
lemma inducedAbstractSimplicialComplex_def (H : Hypergraph V) :
    inducedAbstractSimplicialComplex H = (inducedSimplicialComplex H).addSingletons :=
  rfl

/-- Membership characterization for `inducedAbstractSimplicialComplex H`. -/
@[simp, grind =]
theorem mem_inducedAbstractSimplicialComplex_iff {H : Hypergraph V} {s : Finset V} :
    s ∈ inducedAbstractSimplicialComplex H ↔
      (s.Nonempty ∧ ∃ e ∈ E(H), (s : Set V) ⊆ e) ∨ ∃ v : V, s = {v} :=
  Iff.rfl

/-- Every nonempty finite hyperedge of `H` is a face of `inducedSimplicialComplex H`. -/
theorem coe_mem_inducedSimplicialComplex_of_mem_edgeSet {H : Hypergraph V} {s : Finset V}
    (hs : s.Nonempty) (he : (s : Set V) ∈ E(H)) : s ∈ inducedSimplicialComplex H :=
  ⟨hs, (s : Set V), he, Set.Subset.rfl⟩

/-- `inducedSimplicialComplex H` is contained in `inducedAbstractSimplicialComplex H`. -/
theorem inducedSimplicialComplex_le_inducedAbstractSimplicialComplex (H : Hypergraph V) :
    inducedSimplicialComplex H ≤
      (inducedAbstractSimplicialComplex H).toPreAbstractSimplicialComplex :=
  fun _ hs ↦ Or.inl hs

/-- Universal property of `inducedSimplicialComplex H`: it is the smallest precomplex containing
every nonempty finite subset of every hyperedge of `H`. -/
theorem inducedSimplicialComplex_le_iff {H : Hypergraph V}
    {K : PreAbstractSimplicialComplex V} :
    inducedSimplicialComplex H ≤ K ↔
      ∀ e ∈ E(H), ∀ s : Finset V, s.Nonempty → (s : Set V) ⊆ e → s ∈ K := by
  constructor
  · intro hle e he s hs hse
    exact hle ⟨hs, e, he, hse⟩
  · rintro h s ⟨hs, e, he, hse⟩
    exact h e he s hs hse

/-- `inducedSimplicialComplex` is monotone in the hyperedge set. -/
theorem inducedSimplicialComplex_mono {H₁ H₂ : Hypergraph V} (hE : E(H₁) ⊆ E(H₂)) :
    inducedSimplicialComplex H₁ ≤ inducedSimplicialComplex H₂ := by
  rintro s ⟨hs, e, he, hse⟩
  exact ⟨hs, e, hE he, hse⟩

/-- The induced simplicial complex of the empty hypergraph `⊥` is `⊥`. -/
@[simp]
theorem inducedSimplicialComplex_bot :
    inducedSimplicialComplex (⊥ : Hypergraph V) = ⊥ := by
  ext s
  change (s.Nonempty ∧ ∃ e ∈ E((⊥ : Hypergraph V)), (s : Set V) ⊆ e) ↔ False
  simp

/-- The induced simplicial complex of the edgeless hypergraph `trivialOn u` is `⊥`. -/
@[simp]
theorem inducedSimplicialComplex_trivialOn (u : Set V) :
    inducedSimplicialComplex (Hypergraph.trivialOn u) = ⊥ := by
  ext s
  change (s.Nonempty ∧ ∃ e ∈ E(Hypergraph.trivialOn u), (s : Set V) ⊆ e) ↔ False
  simp

end InducedSimplicialComplex

/-! ### Full Downward Closure and Simplicial Fraction -/

section FullDownwardClosure

variable {V : Type*}

/-- A hyperedge `e` of `H` is *downwardly closed* if `e ∈ E(H)` and every nonempty proper subset
`s ⊂ e` also belongs to `E(H)`. -/
def IsDownwardlyClosed (H : Hypergraph V) (e : Set V) : Prop :=
  e ∈ E(H) ∧ ∀ s : Set V, s.Nonempty → s ⊂ e → s ∈ E(H)

/-- Definitional unfolding of `IsDownwardlyClosed`. -/
lemma isDownwardlyClosed_def (H : Hypergraph V) (e : Set V) :
    IsDownwardlyClosed H e ↔ e ∈ E(H) ∧ ∀ s : Set V, s.Nonempty → s ⊂ e → s ∈ E(H) :=
  Iff.rfl

/-- Every downwardly closed set in `H` belongs to `E(H)`. -/
theorem IsDownwardlyClosed.mem_edgeSet {H : Hypergraph V} {e : Set V}
    (hc : IsDownwardlyClosed H e) : e ∈ E(H) :=
  hc.1

/-- Characterization of `IsDownwardlyClosed H e` using non-strict subsets `s ⊆ e`. -/
theorem isDownwardlyClosed_iff_subset {H : Hypergraph V} {e : Set V} :
    IsDownwardlyClosed H e ↔ e ∈ E(H) ∧ ∀ s : Set V, s.Nonempty → s ⊆ e → s ∈ E(H) := by
  refine ⟨fun ⟨he, hss⟩ ↦ ⟨he, fun s hs hsub ↦ ?_⟩,
    fun ⟨he, hsub⟩ ↦ ⟨he, fun s hs hss ↦ hsub s hs hss.subset⟩⟩
  rcases eq_or_ssubset_of_subset hsub with rfl | hlt
  · exact he
  · exact hss s hs hlt

/-- Characterization of `IsDownwardlyClosed H e` via powerset inclusion `𝒫 e \ {∅} ⊆ E(H)`. -/
theorem isDownwardlyClosed_iff_powerset_sdiff {H : Hypergraph V} {e : Set V} :
    IsDownwardlyClosed H e ↔ e ∈ E(H) ∧ Set.powerset e \ {∅} ⊆ E(H) := by
  rw [isDownwardlyClosed_iff_subset]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h s hs
    exact h s (Set.nonempty_iff_ne_empty.mpr hs.2) hs.1
  · intro h s hs hsub
    exact h ⟨hsub, hs.ne_empty⟩

/-- Any subsingleton hyperedge `e ∈ E(H)` (in particular any loop or `∅`) is vacuously downwardly
closed. -/
theorem IsDownwardlyClosed.of_subsingleton {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) (hs : e.Subsingleton) : IsDownwardlyClosed H e := by
  refine ⟨he, fun s hne hlt ↦ ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hynot⟩ := Set.exists_of_ssubset hlt
  exact absurd (hs (hlt.subset hx) hy) fun hxy ↦ hynot (hxy ▸ hx)

/-- Downward closure passes down to nonempty subsets. -/
theorem IsDownwardlyClosed.subset {H : Hypergraph V} {e s : Set V}
    (hc : IsDownwardlyClosed H e) (hs : s.Nonempty) (hse : s ⊆ e) :
    IsDownwardlyClosed H s := by
  rw [isDownwardlyClosed_iff_subset] at hc ⊢
  exact ⟨hc.2 s hs hse, fun t ht hts ↦ hc.2 t ht (hts.trans hse)⟩

/-- The set `Ê` of downwardly closed hyperedges of `H`. -/
def downwardlyClosedEdges (H : Hypergraph V) : Set (Set V) :=
  {e ∈ E(H) | IsDownwardlyClosed H e}

/-- Definitional unfolding of `downwardlyClosedEdges`. -/
lemma downwardlyClosedEdges_def (H : Hypergraph V) :
    downwardlyClosedEdges H = {e ∈ E(H) | IsDownwardlyClosed H e} :=
  rfl

/-- Membership characterization for `downwardlyClosedEdges H`. -/
@[simp, grind =]
theorem mem_downwardlyClosedEdges_iff {H : Hypergraph V} {e : Set V} :
    e ∈ downwardlyClosedEdges H ↔ IsDownwardlyClosed H e :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every downwardly closed hyperedge belongs to `E(H)`. -/
theorem downwardlyClosedEdges_subset (H : Hypergraph V) :
    downwardlyClosedEdges H ⊆ E(H) :=
  fun _ h ↦ h.1

/-- When `E(H)` is finite, `downwardlyClosedEdges H` is finite. -/
theorem finite_downwardlyClosedEdges {H : Hypergraph V} (hE : E(H).Finite) :
    (downwardlyClosedEdges H).Finite :=
  hE.subset (downwardlyClosedEdges_subset H)

/-- When `E(H)` is finite, `(downwardlyClosedEdges H).ncard ≤ H.size`. -/
theorem ncard_downwardlyClosedEdges_le {H : Hypergraph V} (hE : E(H).Finite) :
    (downwardlyClosedEdges H).ncard ≤ H.size :=
  Set.ncard_le_ncard (downwardlyClosedEdges_subset H) hE

/-- The *simplicial fraction* `σ_SF = |Ê| / |E|` of a hypergraph `H` (equal to `0` when `E(H)` is
empty or infinite). -/
noncomputable def simplicialFraction (H : Hypergraph V) : ℝ :=
  ((downwardlyClosedEdges H).ncard : ℝ) / (H.size : ℝ)

/-- Definitional unfolding of `simplicialFraction`. -/
lemma simplicialFraction_def (H : Hypergraph V) :
    simplicialFraction H = ((downwardlyClosedEdges H).ncard : ℝ) / (H.size : ℝ) :=
  rfl

/-- A hypergraph with no edges has simplicial fraction `0`. -/
theorem simplicialFraction_eq_zero_of_edgeSet_empty {H : Hypergraph V} (hE : E(H) = ∅) :
    simplicialFraction H = 0 := by
  simp [simplicialFraction_def, Hypergraph.size_def, hE]

/-- The empty hypergraph `⊥` has simplicial fraction `0`. -/
@[simp]
theorem simplicialFraction_bot : simplicialFraction (⊥ : Hypergraph V) = 0 :=
  simplicialFraction_eq_zero_of_edgeSet_empty rfl

/-- The edgeless hypergraph `trivialOn u` has simplicial fraction `0`. -/
@[simp]
theorem simplicialFraction_trivialOn (u : Set V) :
    simplicialFraction (Hypergraph.trivialOn u) = 0 :=
  simplicialFraction_eq_zero_of_edgeSet_empty rfl

/-- The simplicial fraction of any hypergraph is nonnegative. -/
theorem simplicialFraction_nonneg (H : Hypergraph V) : 0 ≤ simplicialFraction H := by
  rw [simplicialFraction_def]
  positivity

/-- When `E(H)` is finite, the simplicial fraction of `H` is at most `1`. -/
theorem simplicialFraction_le_one {H : Hypergraph V} (hE : E(H).Finite) :
    simplicialFraction H ≤ 1 := by
  rw [simplicialFraction_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (ncard_downwardlyClosedEdges_le hE))
    (Nat.cast_nonneg _)

/-- For a hypergraph with finite nonempty edge set, `simplicialFraction H = 1` if and only if
every hyperedge of `H` is downwardly closed. -/
theorem simplicialFraction_eq_one_iff {H : Hypergraph V} (hE : E(H).Finite)
    (hne : E(H).Nonempty) :
    simplicialFraction H = 1 ↔ ∀ e ∈ E(H), IsDownwardlyClosed H e := by
  have hpos : 0 < H.size := (Set.ncard_pos hE).mpr hne
  have hne0 : (H.size : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [simplicialFraction_def, div_eq_one_iff_eq hne0, Nat.cast_inj, Hypergraph.size_def]
  constructor
  · intro heq e he
    have hset : downwardlyClosedEdges H = E(H) :=
      Set.eq_of_subset_of_ncard_le (downwardlyClosedEdges_subset H) heq.symm.le hE
    exact (mem_downwardlyClosedEdges_iff).mp (hset ▸ he)
  · intro h
    have hset : downwardlyClosedEdges H = E(H) :=
      Set.Subset.antisymm (downwardlyClosedEdges_subset H) fun e he ↦
        (mem_downwardlyClosedEdges_iff).mpr (h e he)
    rw [hset]

/-- Every hyperedge of `H` is downwardly closed if and only if `E(H)` coincides with the coerced
face set of `inducedSimplicialComplex H`, provided `H` has nonempty finite hyperedges. -/
theorem forall_isDownwardlyClosed_iff_edgeSet_eq_inducedSimplicialComplex {H : Hypergraph V}
    (hneEdges : H.HasNonemptyEdges) (hfin : ∀ e ∈ E(H), e.Finite) :
    (∀ e ∈ E(H), IsDownwardlyClosed H e) ↔
      E(H) = (fun s : Finset V ↦ (s : Set V)) '' (inducedSimplicialComplex H).faces := by
  constructor
  · intro h
    ext e
    simp only [Set.mem_image, mem_inducedSimplicialComplex_faces_iff]
    constructor
    · intro he
      have hef := hfin e he
      refine ⟨hef.toFinset, ⟨?_, e, he, ?_⟩, hef.coe_toFinset⟩
      · exact Finset.coe_nonempty.mp (hef.coe_toFinset.symm ▸ hneEdges e he)
      · rw [hef.coe_toFinset]
    · rintro ⟨s, ⟨hs, f, hf, hsf⟩, rfl⟩
      exact (isDownwardlyClosed_iff_subset.mp (h f hf)).2 (s : Set V) (Finset.coe_nonempty.mpr hs)
        hsf
  · intro heq e he
    rw [isDownwardlyClosed_def]
    refine ⟨he, fun s hs hlt ↦ ?_⟩
    have hsf : s.Finite := (hfin e he).subset hlt.subset
    have hmem : hsf.toFinset ∈ (inducedSimplicialComplex H).faces := by
      refine ⟨Finset.coe_nonempty.mp ?_, e, he, ?_⟩
      · rwa [hsf.coe_toFinset]
      · rw [hsf.coe_toFinset]
        exact hlt.subset
    rw [heq]
    exact ⟨hsf.toFinset, hmem, hsf.coe_toFinset⟩

/-- For a hypergraph with finite nonempty edge set and nonempty finite hyperedges,
`simplicialFraction H = 1` if and only if `E(H)` equals the coerced faces of
`inducedSimplicialComplex H`. -/
theorem simplicialFraction_eq_one_iff_edgeSet_eq_inducedSimplicialComplex {H : Hypergraph V}
    (hE : E(H).Finite) (hne : E(H).Nonempty) (hneEdges : H.HasNonemptyEdges)
    (hfin : ∀ e ∈ E(H), e.Finite) :
    simplicialFraction H = 1 ↔
      E(H) = (fun s : Finset V ↦ (s : Set V)) '' (inducedSimplicialComplex H).faces :=
  (simplicialFraction_eq_one_iff hE hne).trans
    (forall_isDownwardlyClosed_iff_edgeSet_eq_inducedSimplicialComplex hneEdges hfin)

end FullDownwardClosure

/-! ### Size-Restricted Downward Closure and Landry et al. Simplicial Fraction -/

section RestrictedDownwardClosure

variable {V : Type*}

/-- A hyperedge `e` of `H` is *downwardly closed above `k`* if `e ∈ E(H)` and every finite subset
`s ⊆ e` with `k ≤ s.ncard` belongs to `E(H)`. -/
def IsDownwardlyClosedAbove (k : ℕ) (H : Hypergraph V) (e : Set V) : Prop :=
  e ∈ E(H) ∧ ∀ s : Set V, s.Finite → k ≤ s.ncard → s ⊆ e → s ∈ E(H)

/-- Definitional unfolding of `IsDownwardlyClosedAbove`. -/
lemma isDownwardlyClosedAbove_def (k : ℕ) (H : Hypergraph V) (e : Set V) :
    IsDownwardlyClosedAbove k H e ↔
      e ∈ E(H) ∧ ∀ s : Set V, s.Finite → k ≤ s.ncard → s ⊆ e → s ∈ E(H) :=
  Iff.rfl

/-- Every set satisfying `IsDownwardlyClosedAbove k H e` belongs to `E(H)`. -/
theorem IsDownwardlyClosedAbove.mem_edgeSet {k : ℕ} {H : Hypergraph V} {e : Set V}
    (hc : IsDownwardlyClosedAbove k H e) : e ∈ E(H) :=
  hc.1

/-- Characterization of `IsDownwardlyClosedAbove k H e` using proper subsets `s ⊂ e`. -/
theorem isDownwardlyClosedAbove_iff_ssubset {k : ℕ} {H : Hypergraph V} {e : Set V} :
    IsDownwardlyClosedAbove k H e ↔
      e ∈ E(H) ∧ ∀ s : Set V, s.Finite → k ≤ s.ncard → s ⊂ e → s ∈ E(H) := by
  refine ⟨fun ⟨he, hsub⟩ ↦ ⟨he, fun s hsf hsk hlt ↦ hsub s hsf hsk hlt.subset⟩,
    fun ⟨he, hlt⟩ ↦ ⟨he, fun s hsf hsk hsub ↦ ?_⟩⟩
  rcases eq_or_ssubset_of_subset hsub with rfl | hss
  · exact he
  · exact hlt s hsf hsk hss

/-- Minimal-size edges are downwardly closed by default: if `e ∈ E(H)` is finite with
`e.ncard ≤ k`, then `IsDownwardlyClosedAbove k H e`. -/
theorem IsDownwardlyClosedAbove.of_ncard_le {k : ℕ} {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) (hef : e.Finite) (hle : e.ncard ≤ k) :
    IsDownwardlyClosedAbove k H e := by
  refine ⟨he, fun s _ hsk hse ↦ ?_⟩
  have heq : s = e := Set.eq_of_subset_of_ncard_le hse (hle.trans hsk) hef
  exact heq ▸ he

/-- `IsDownwardlyClosedAbove k` is monotone in the threshold `k`. -/
theorem IsDownwardlyClosedAbove.mono {k₁ k₂ : ℕ} {H : Hypergraph V} {e : Set V}
    (hk : k₁ ≤ k₂) (hc : IsDownwardlyClosedAbove k₁ H e) :
    IsDownwardlyClosedAbove k₂ H e :=
  ⟨hc.1, fun s hsf hsk hse ↦ hc.2 s hsf (hk.trans hsk) hse⟩

/-- Size-restricted downward closure passes down to finite subsets of size at least `k`. -/
theorem IsDownwardlyClosedAbove.subset {k : ℕ} {H : Hypergraph V} {e s : Set V}
    (hc : IsDownwardlyClosedAbove k H e) (hsf : s.Finite) (hsk : k ≤ s.ncard) (hse : s ⊆ e) :
    IsDownwardlyClosedAbove k H s :=
  ⟨hc.2 s hsf hsk hse, fun t htf htk hts ↦ hc.2 t htf htk (hts.trans hse)⟩

/-- For finite `e`, `IsDownwardlyClosedAbove 1 H e` coincides with `IsDownwardlyClosed H e`. -/
theorem isDownwardlyClosedAbove_one_iff {H : Hypergraph V} {e : Set V} (hef : e.Finite) :
    IsDownwardlyClosedAbove 1 H e ↔ IsDownwardlyClosed H e := by
  rw [isDownwardlyClosedAbove_def, isDownwardlyClosed_iff_subset]
  refine and_congr_right fun _ ↦ ⟨fun h s hs hse ↦ ?_, fun h s hsf hsk hse ↦ ?_⟩
  · have hsf := hef.subset hse
    exact h s hsf ((Set.ncard_pos hsf).mpr hs) hse
  · exact h s ((Set.ncard_pos hsf).mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hsk)) hse

/-- Hyperedges of `H` of cardinality at least `m`. -/
def restrictedEdges (m : ℕ) (H : Hypergraph V) : Set (Set V) :=
  {e ∈ E(H) | m ≤ e.ncard}

/-- Definitional unfolding of `restrictedEdges`. -/
lemma restrictedEdges_def (m : ℕ) (H : Hypergraph V) :
    restrictedEdges m H = {e ∈ E(H) | m ≤ e.ncard} :=
  rfl

/-- Membership characterization for `restrictedEdges m H`. -/
@[simp, grind =]
theorem mem_restrictedEdges_iff {m : ℕ} {H : Hypergraph V} {e : Set V} :
    e ∈ restrictedEdges m H ↔ e ∈ E(H) ∧ m ≤ e.ncard :=
  Iff.rfl

/-- Every restricted edge belongs to `E(H)`. -/
theorem restrictedEdges_subset (m : ℕ) (H : Hypergraph V) :
    restrictedEdges m H ⊆ E(H) :=
  fun _ h ↦ h.1

/-- `restrictedEdges 0 H` equals `E(H)`. -/
@[simp]
theorem restrictedEdges_zero (H : Hypergraph V) : restrictedEdges 0 H = E(H) := by
  ext e
  simp

/-- Hyperedges of `H` of cardinality at least `m` that are downwardly closed above `k`. -/
def restrictedDownwardlyClosedEdges (k m : ℕ) (H : Hypergraph V) : Set (Set V) :=
  {e ∈ E(H) | m ≤ e.ncard ∧ IsDownwardlyClosedAbove k H e}

/-- Definitional unfolding of `restrictedDownwardlyClosedEdges`. -/
lemma restrictedDownwardlyClosedEdges_def (k m : ℕ) (H : Hypergraph V) :
    restrictedDownwardlyClosedEdges k m H =
      {e ∈ E(H) | m ≤ e.ncard ∧ IsDownwardlyClosedAbove k H e} :=
  rfl

/-- Membership characterization for `restrictedDownwardlyClosedEdges k m H`. -/
@[simp, grind =]
theorem mem_restrictedDownwardlyClosedEdges_iff {k m : ℕ} {H : Hypergraph V} {e : Set V} :
    e ∈ restrictedDownwardlyClosedEdges k m H ↔
      e ∈ E(H) ∧ m ≤ e.ncard ∧ IsDownwardlyClosedAbove k H e :=
  Iff.rfl

/-- Every restricted downwardly closed edge belongs to `restrictedEdges m H`. -/
theorem restrictedDownwardlyClosedEdges_subset (k m : ℕ) (H : Hypergraph V) :
    restrictedDownwardlyClosedEdges k m H ⊆ restrictedEdges m H :=
  fun _ h ↦ ⟨h.1, h.2.1⟩

/-- If `E(H)` is finite, then `restrictedEdges m H` is finite. -/
theorem finite_restrictedEdges_of_finite {m : ℕ} {H : Hypergraph V} (hE : E(H).Finite) :
    (restrictedEdges m H).Finite :=
  hE.subset (restrictedEdges_subset m H)

/-- If `restrictedEdges m H` is finite, then `restrictedDownwardlyClosedEdges k m H` is finite. -/
theorem finite_restrictedDownwardlyClosedEdges {k m : ℕ} {H : Hypergraph V}
    (hm : (restrictedEdges m H).Finite) :
    (restrictedDownwardlyClosedEdges k m H).Finite :=
  hm.subset (restrictedDownwardlyClosedEdges_subset k m H)

/-- When `restrictedEdges m H` is finite,
`(restrictedDownwardlyClosedEdges k m H).ncard ≤ (restrictedEdges m H).ncard`. -/
theorem ncard_restrictedDownwardlyClosedEdges_le {k m : ℕ} {H : Hypergraph V}
    (hm : (restrictedEdges m H).Finite) :
    (restrictedDownwardlyClosedEdges k m H).ncard ≤ (restrictedEdges m H).ncard :=
  Set.ncard_le_ncard (restrictedDownwardlyClosedEdges_subset k m H) hm

/-- Every finite hyperedge of minimum size `m ≤ k` automatically belongs to
`restrictedDownwardlyClosedEdges k m H`. -/
theorem mem_restrictedDownwardlyClosedEdges_of_ncard_eq {k m : ℕ} {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) (hef : e.Finite) (hcard : e.ncard = m) (hmk : m ≤ k) :
    e ∈ restrictedDownwardlyClosedEdges k m H :=
  ⟨he, hcard.ge, IsDownwardlyClosedAbove.of_ncard_le he hef (hcard.le.trans hmk)⟩

/-- Size-restricted simplicial fraction `|Ê_{k,m}| / |E_m|` comparing hyperedges of size `≥ m`
whose subsets of size `≥ k` all lie in `E(H)` against all hyperedges of size `≥ m`. -/
noncomputable def restrictedSimplicialFraction (k m : ℕ) (H : Hypergraph V) : ℝ :=
  ((restrictedDownwardlyClosedEdges k m H).ncard : ℝ) / ((restrictedEdges m H).ncard : ℝ)

/-- Definitional unfolding of `restrictedSimplicialFraction`. -/
lemma restrictedSimplicialFraction_def (k m : ℕ) (H : Hypergraph V) :
    restrictedSimplicialFraction k m H =
      ((restrictedDownwardlyClosedEdges k m H).ncard : ℝ) / ((restrictedEdges m H).ncard : ℝ) :=
  rfl

/-- If `restrictedEdges m H = ∅`, then `restrictedSimplicialFraction k m H = 0`. -/
theorem restrictedSimplicialFraction_eq_zero_of_empty {k m : ℕ} {H : Hypergraph V}
    (hm : restrictedEdges m H = ∅) :
    restrictedSimplicialFraction k m H = 0 := by
  simp [restrictedSimplicialFraction_def, hm]

/-- The size-restricted simplicial fraction is nonnegative. -/
theorem restrictedSimplicialFraction_nonneg (k m : ℕ) (H : Hypergraph V) :
    0 ≤ restrictedSimplicialFraction k m H := by
  rw [restrictedSimplicialFraction_def]
  positivity

/-- When `restrictedEdges m H` is finite, `restrictedSimplicialFraction k m H ≤ 1`. -/
theorem restrictedSimplicialFraction_le_one {k m : ℕ} {H : Hypergraph V}
    (hm : (restrictedEdges m H).Finite) :
    restrictedSimplicialFraction k m H ≤ 1 := by
  rw [restrictedSimplicialFraction_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (ncard_restrictedDownwardlyClosedEdges_le hm))
    (Nat.cast_nonneg _)

/-- When `restrictedEdges m H` is finite and nonempty, `restrictedSimplicialFraction k m H = 1` if
and only if every hyperedge of `H` of size at least `m` is downwardly closed above `k`. -/
theorem restrictedSimplicialFraction_eq_one_iff {k m : ℕ} {H : Hypergraph V}
    (hm : (restrictedEdges m H).Finite) (hne : (restrictedEdges m H).Nonempty) :
    restrictedSimplicialFraction k m H = 1 ↔
      ∀ e ∈ E(H), m ≤ e.ncard → IsDownwardlyClosedAbove k H e := by
  have hpos : 0 < (restrictedEdges m H).ncard := (Set.ncard_pos hm).mpr hne
  have hne0 : ((restrictedEdges m H).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [restrictedSimplicialFraction_def, div_eq_one_iff_eq hne0, Nat.cast_inj]
  constructor
  · intro heq e he hcard
    have hset : restrictedDownwardlyClosedEdges k m H = restrictedEdges m H :=
      Set.eq_of_subset_of_ncard_le (restrictedDownwardlyClosedEdges_subset k m H) heq.symm.le hm
    have hmem : e ∈ restrictedEdges m H := ⟨he, hcard⟩
    rw [← hset] at hmem
    exact hmem.2.2
  · intro h
    have hset : restrictedDownwardlyClosedEdges k m H = restrictedEdges m H :=
      Set.Subset.antisymm (restrictedDownwardlyClosedEdges_subset k m H) fun e he ↦
        ⟨he.1, he.2, h e he.1 he.2⟩
    rw [hset]

/-- Any nonempty `m`-uniform hypergraph with finite edge set satisfies
`restrictedSimplicialFraction k m H = 1` whenever `m ≤ k`, illustrating why minimum-size edges are
closed by default. -/
theorem restrictedSimplicialFraction_eq_one_of_isUniform {k m : ℕ} {H : Hypergraph V}
    (hu : H.IsUniform m) (hmk : m ≤ k) (hE : E(H).Finite) (hne : E(H).Nonempty) :
    restrictedSimplicialFraction k m H = 1 := by
  have hm_eq : restrictedEdges m H = E(H) := by
    ext e
    refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, (hu.ncard_eq he).ge⟩⟩
  rw [restrictedSimplicialFraction_eq_one_iff (hm_eq ▸ hE) (hm_eq ▸ hne)]
  intro e he _
  exact IsDownwardlyClosedAbove.of_ncard_le he (hu.finite_of_mem he) ((hu.ncard_eq he).le.trans hmk)

/-- Adding sub-hyperedges without introducing new edges of size at least `m` does not decrease
`restrictedSimplicialFraction k m`. -/
theorem restrictedSimplicialFraction_mono_edgeSet {k m : ℕ} {H₁ H₂ : Hypergraph V}
    (hsub : E(H₁) ⊆ E(H₂)) (hrest : restrictedEdges m H₁ = restrictedEdges m H₂)
    (hm : (restrictedEdges m H₁).Finite) :
    restrictedSimplicialFraction k m H₁ ≤ restrictedSimplicialFraction k m H₂ := by
  rw [restrictedSimplicialFraction_def, restrictedSimplicialFraction_def, ← hrest]
  have hdc : restrictedDownwardlyClosedEdges k m H₁ ⊆ restrictedDownwardlyClosedEdges k m H₂ := by
    rintro e ⟨he, hcard, hc⟩
    refine ⟨hsub he, hcard, hsub he, fun s hsf hsk hse ↦ hsub (hc.2 s hsf hsk hse)⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr
    (Set.ncard_le_ncard hdc (hm.subset (hrest ▸ restrictedDownwardlyClosedEdges_subset k m H₂)))

/-- The Landry et al. *simplicial fraction*: hyperedges of cardinality at least `3` are checked
for downward closure with respect to subsets of cardinality at least `2`. -/
noncomputable def landrySimplicialFraction (H : Hypergraph V) : ℝ :=
  restrictedSimplicialFraction 2 3 H

/-- Definitional unfolding of `landrySimplicialFraction`. -/
lemma landrySimplicialFraction_def (H : Hypergraph V) :
    landrySimplicialFraction H = restrictedSimplicialFraction 2 3 H :=
  rfl

/-- The Landry et al. simplicial fraction is nonnegative. -/
theorem landrySimplicialFraction_nonneg (H : Hypergraph V) :
    0 ≤ landrySimplicialFraction H :=
  restrictedSimplicialFraction_nonneg 2 3 H

/-- When `restrictedEdges 3 H` is finite, `landrySimplicialFraction H ≤ 1`. -/
theorem landrySimplicialFraction_le_one {H : Hypergraph V} (h3 : (restrictedEdges 3 H).Finite) :
    landrySimplicialFraction H ≤ 1 :=
  restrictedSimplicialFraction_le_one h3

/-- When `restrictedEdges 3 H` is finite and nonempty, `landrySimplicialFraction H = 1` if and
only if every hyperedge of cardinality at least `3` has all subsets of size at least `2` in `E(H)`.
-/
theorem landrySimplicialFraction_eq_one_iff {H : Hypergraph V}
    (h3 : (restrictedEdges 3 H).Finite) (hne : (restrictedEdges 3 H).Nonempty) :
    landrySimplicialFraction H = 1 ↔
      ∀ e ∈ E(H), 3 ≤ e.ncard → IsDownwardlyClosedAbove 2 H e :=
  restrictedSimplicialFraction_eq_one_iff h3 hne

/-- A `2`-uniform hypergraph has `landrySimplicialFraction H = 0` (no edges of size `≥ 3`),
whereas `restrictedSimplicialFraction 2 2 H = 1` when nonempty and finite. -/
theorem landrySimplicialFraction_eq_zero_of_isUniform_two {H : Hypergraph V}
    (hu : H.IsUniform 2) :
    landrySimplicialFraction H = 0 := by
  apply restrictedSimplicialFraction_eq_zero_of_empty
  ext e
  simp only [mem_restrictedEdges_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro he
  rw [hu.ncard_eq he]
  omega

end RestrictedDownwardClosure

/-! ### Dynamic Programming Characterization and Computable Verification -/

section DynamicProgramming

variable {V : Type*}

/-- **Dynamic programming step (size-restricted).** For a finite hyperedge `e ∈ E(H)` with
`k < e.ncard`, `e` is downwardly closed above `k` if and only if each codimension-one deletion
`e \ {x}` (`x ∈ e`) is downwardly closed above `k`. -/
theorem isDownwardlyClosedAbove_iff_erase {k : ℕ} {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) (hef : e.Finite) (hlt : k < e.ncard) :
    IsDownwardlyClosedAbove k H e ↔ ∀ x ∈ e, IsDownwardlyClosedAbove k H (e \ {x}) := by
  constructor
  · intro hc x hx
    have hcard : (e \ {x}).ncard + 1 = e.ncard := Set.ncard_sdiff_singleton_add_one hx hef
    exact hc.subset hef.sdiff (by omega) Set.sdiff_subset
  · intro hall
    refine ⟨he, fun s hsf hsk hse ↦ ?_⟩
    rcases eq_or_ssubset_of_subset hse with rfl | hss
    · exact he
    · obtain ⟨x, hxe, hxs⟩ := Set.exists_of_ssubset hss
      have hs_sub : s ⊆ e \ {x} := fun y hy ↦ ⟨hse hy, fun hyx ↦ hxs (hyx ▸ hy)⟩
      exact (hall x hxe).2 s hsf hsk hs_sub

/-- **Dynamic programming step (full downward closure).** For a finite hyperedge `e ∈ E(H)` with
`2 ≤ e.ncard`, `e` is downwardly closed if and only if each `e \ {x}` (`x ∈ e`) is downwardly
closed. -/
theorem isDownwardlyClosed_iff_erase {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) (hef : e.Finite) (hcard : 2 ≤ e.ncard) :
    IsDownwardlyClosed H e ↔ ∀ x ∈ e, IsDownwardlyClosed H (e \ {x}) := by
  rw [← isDownwardlyClosedAbove_one_iff hef, isDownwardlyClosedAbove_iff_erase he hef (by omega)]
  refine forall₂_congr fun x _ ↦ isDownwardlyClosedAbove_one_iff hef.sdiff

/-- Size-`(|e| - 1)` subset formulation of `isDownwardlyClosedAbove_iff_erase`: a finite hyperedge
`e ∈ E(H)` with `k < e.ncard` is downwardly closed above `k` iff every subset `s ⊆ e` with
`s.ncard = e.ncard - 1` is downwardly closed above `k`. -/
theorem isDownwardlyClosedAbove_iff_ncard_sub_one {k : ℕ} {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) (hef : e.Finite) (hlt : k < e.ncard) :
    IsDownwardlyClosedAbove k H e ↔
      ∀ s : Set V, s ⊆ e → s.ncard = e.ncard - 1 → IsDownwardlyClosedAbove k H s := by
  rw [isDownwardlyClosedAbove_iff_erase he hef hlt]
  constructor
  · intro hall s hse hcard
    have hdiff_add : (e \ s).ncard + s.ncard = e.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hse hef
    have hdiff_one : (e \ s).ncard = 1 := by omega
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hdiff_one
    have hxe : x ∈ e := by
      have hx_mem : x ∈ e \ s := by rw [hx]; exact rfl
      exact hx_mem.1
    have hs_sub : s ⊆ e \ {x} := by
      intro y hy
      refine ⟨hse hy, fun hyx ↦ ?_⟩
      have hx_mem : x ∈ e \ s := by rw [hx]; exact rfl
      exact hx_mem.2 (hyx ▸ hy)
    have h_erase_card : (e \ {x}).ncard + 1 = e.ncard :=
      Set.ncard_sdiff_singleton_add_one hxe hef
    have hs_eq : s = e \ {x} :=
      Set.eq_of_subset_of_ncard_le hs_sub (by omega) hef.sdiff
    exact hs_eq ▸ hall x hxe
  · intro hall x hx
    have h_erase_card : (e \ {x}).ncard + 1 = e.ncard :=
      Set.ncard_sdiff_singleton_add_one hx hef
    exact hall (e \ {x}) Set.sdiff_subset (by omega)

/-- Size-`(|e| - 1)` subset formulation of `isDownwardlyClosed_iff_erase`. -/
theorem isDownwardlyClosed_iff_ncard_sub_one {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) (hef : e.Finite) (hcard : 2 ≤ e.ncard) :
    IsDownwardlyClosed H e ↔
      ∀ s : Set V, s ⊆ e → s.ncard = e.ncard - 1 → IsDownwardlyClosed H s := by
  rw [← isDownwardlyClosedAbove_one_iff hef,
    isDownwardlyClosedAbove_iff_ncard_sub_one he hef (by omega)]
  refine forall₃_congr fun s hse _ ↦ isDownwardlyClosedAbove_one_iff (hef.subset hse)

/-- Fuel-indexed auxiliary recursion for `dpDownwardClosed`, verifying membership in `E` and
recursively checking all `(e.card - 1)`-subsets while `k < e.card`. -/
def dpDownwardClosedAux [DecidableEq V] (k : ℕ) (E : Finset (Finset V)) :
    ℕ → Finset V → Bool
  | 0, e => decide (e ∈ E)
  | n + 1, e =>
    decide (e ∈ E) &&
      if k < e.card then
        decide (∀ x ∈ e, dpDownwardClosedAux k E n (e.erase x) = true)
      else true

/-- Computable dynamic programming check for `IsDownwardlyClosedAbove k` on finite-set hypergraphs
`hypergraphOfFinsets V E`. -/
def dpDownwardClosed [DecidableEq V] (k : ℕ) (E : Finset (Finset V)) (e : Finset V) : Bool :=
  dpDownwardClosedAux k E e.card e

/-- Fuel invariance of `dpDownwardClosedAux`: any fuel `n ≥ e.card` produces the same result. -/
theorem dpDownwardClosedAux_eq_of_le [DecidableEq V] (k : ℕ) (E : Finset (Finset V)) :
    ∀ (n : ℕ) (e : Finset V), e.card ≤ n →
      dpDownwardClosedAux k E n e = dpDownwardClosedAux k E e.card e
  | 0, e, hle => by
    have hc : e.card = 0 := Nat.eq_zero_of_le_zero hle
    rw [hc]
  | n + 1, e, hle => by
    rcases Nat.eq_zero_or_pos e.card with hc | hpos
    · rw [hc]
      simp only [dpDownwardClosedAux]
      split_ifs with hlt
      · omega
      · simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hm]
      simp only [dpDownwardClosedAux]
      split_ifs with hlt
      · congr 1
        simp only [decide_eq_decide]
        refine forall₂_congr fun x hx ↦ ?_
        have hcard_erase : (e.erase x).card = m := by
          have := Finset.card_erase_add_one hx
          omega
        rw [dpDownwardClosedAux_eq_of_le k E n (e.erase x) (by omega),
          dpDownwardClosedAux_eq_of_le k E m (e.erase x) (by omega)]
      · rfl

/-- Recursive unfolding equation for `dpDownwardClosed`. -/
theorem dpDownwardClosed_eq [DecidableEq V] (k : ℕ) (E : Finset (Finset V)) (e : Finset V) :
    dpDownwardClosed k E e =
      (decide (e ∈ E) &&
        if k < e.card then
          decide (∀ x ∈ e, dpDownwardClosed k E (e.erase x) = true)
        else true) := by
  rcases Nat.eq_zero_or_pos e.card with hc | hpos
  · simp [dpDownwardClosed, dpDownwardClosedAux, hc]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    change dpDownwardClosedAux k E e.card e = _
    rw [hm, dpDownwardClosedAux]
    simp_rw [← hm]
    split_ifs with hlt
    · congr 1
      simp only [decide_eq_decide]
      refine forall₂_congr fun x hx ↦ ?_
      have hcard_erase : (e.erase x).card = m := by
        have := Finset.card_erase_add_one hx
        omega
      simp [dpDownwardClosed, hcard_erase]
    · rfl

private theorem dpDownwardClosedAux_eq_true_iff [DecidableEq V] (k : ℕ) (E : Finset (Finset V)) :
    ∀ (n : ℕ) (e : Finset V), e.card ≤ n →
      (dpDownwardClosedAux k E n e = true ↔
        IsDownwardlyClosedAbove k (hypergraphOfFinsets V E) (e : Set V))
  | 0, e, hle => by
    have hc : e.card = 0 := Nat.eq_zero_of_le_zero hle
    simp only [dpDownwardClosedAux, decide_eq_true_eq]
    constructor
    · intro he
      exact IsDownwardlyClosedAbove.of_ncard_le (coe_mem_hypergraphOfFinsets_iff.mpr he)
        e.finite_toSet (by rw [Set.ncard_coe_finset, hc]; exact Nat.zero_le k)
    · intro hc_above
      exact coe_mem_hypergraphOfFinsets_iff.mp hc_above.mem_edgeSet
  | n + 1, e, hle => by
    simp only [dpDownwardClosedAux, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs with hlt
    · rw [decide_eq_true_eq]
      constructor
      · rintro ⟨he, hall⟩
        have heH : (e : Set V) ∈ E(hypergraphOfFinsets V E) :=
          coe_mem_hypergraphOfFinsets_iff.mpr he
        rw [isDownwardlyClosedAbove_iff_erase heH e.finite_toSet (by rwa [Set.ncard_coe_finset])]
        intro x hx
        have hxe : x ∈ e := Finset.mem_coe.mp hx
        have hcard_erase : (e.erase x).card ≤ n := by
          have := Finset.card_erase_add_one hxe
          omega
        have hrec := (dpDownwardClosedAux_eq_true_iff k E n (e.erase x) hcard_erase).mp (hall x hxe)
        simpa [Finset.coe_erase] using hrec
      · intro hc_above
        have he : e ∈ E := coe_mem_hypergraphOfFinsets_iff.mp hc_above.mem_edgeSet
        refine ⟨he, fun x hx ↦ ?_⟩
        have hcard_erase : (e.erase x).card ≤ n := by
          have := Finset.card_erase_add_one hx
          omega
        rw [dpDownwardClosedAux_eq_true_iff k E n (e.erase x) hcard_erase]
        have h_erase := (isDownwardlyClosedAbove_iff_erase hc_above.mem_edgeSet e.finite_toSet
          (by rwa [Set.ncard_coe_finset])).mp hc_above x (Finset.mem_coe.mpr hx)
        simpa [Finset.coe_erase] using h_erase
    · simp only [and_true]
      constructor
      · intro he
        exact IsDownwardlyClosedAbove.of_ncard_le (coe_mem_hypergraphOfFinsets_iff.mpr he)
          e.finite_toSet (by rw [Set.ncard_coe_finset]; omega)
      · intro hc_above
        exact coe_mem_hypergraphOfFinsets_iff.mp hc_above.mem_edgeSet

/-- **Correctness of `dpDownwardClosed`.** For any finite edge family `E` and candidate finset `e`,
`dpDownwardClosed k E e = true` if and only if `(e : Set V)` satisfies
`IsDownwardlyClosedAbove k (hypergraphOfFinsets V E) (e : Set V)`. -/
theorem dpDownwardClosed_eq_true_iff [DecidableEq V] (k : ℕ) (E : Finset (Finset V))
    (e : Finset V) :
    dpDownwardClosed k E e = true ↔
      IsDownwardlyClosedAbove k (hypergraphOfFinsets V E) (e : Set V) :=
  dpDownwardClosedAux_eq_true_iff k E e.card e le_rfl

/-- Bridge expressing `restrictedEdges m (hypergraphOfFinsets V E)` via `Finset.filter`. -/
theorem restrictedEdges_hypergraphOfFinsets (V : Type*) (m : ℕ) (E : Finset (Finset V)) :
    restrictedEdges m (hypergraphOfFinsets V E) =
      (fun s : Finset V ↦ (s : Set V)) ''
        ((E.filter fun s ↦ m ≤ s.card) : Set (Finset V)) := by
  ext e
  simp only [mem_restrictedEdges_iff, mem_edgeSet_hypergraphOfFinsets_iff, Set.mem_image,
    Finset.mem_coe, Finset.mem_filter]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hcard⟩
    exact ⟨s, ⟨hs, by simpa [Set.ncard_coe_finset] using hcard⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hcard⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, by simpa [Set.ncard_coe_finset] using hcard⟩

/-- Bridge expressing `restrictedDownwardlyClosedEdges k m (hypergraphOfFinsets V E)` via
`Finset.filter` and `dpDownwardClosed`. -/
theorem restrictedDownwardlyClosedEdges_hypergraphOfFinsets [DecidableEq V] (k m : ℕ)
    (E : Finset (Finset V)) :
    restrictedDownwardlyClosedEdges k m (hypergraphOfFinsets V E) =
      (fun s : Finset V ↦ (s : Set V)) ''
        ((E.filter fun s ↦ m ≤ s.card ∧ dpDownwardClosed k E s = true) : Set (Finset V)) := by
  ext e
  simp only [mem_restrictedDownwardlyClosedEdges_iff, mem_edgeSet_hypergraphOfFinsets_iff,
    Set.mem_image, Finset.mem_coe, Finset.mem_filter]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hcard, hc⟩
    refine ⟨s, ⟨hs, ?_, (dpDownwardClosed_eq_true_iff k E s).mpr hc⟩, rfl⟩
    simpa [Set.ncard_coe_finset] using hcard
  · rintro ⟨s, ⟨hs, hcard, hdp⟩, rfl⟩
    refine ⟨⟨s, hs, rfl⟩, ?_, (dpDownwardClosed_eq_true_iff k E s).mp hdp⟩
    simpa [Set.ncard_coe_finset] using hcard

/-- Bridge expressing `downwardlyClosedEdges (hypergraphOfFinsets V E)` via `Finset.filter` and
`dpDownwardClosed 1`. -/
theorem downwardlyClosedEdges_hypergraphOfFinsets [DecidableEq V] (E : Finset (Finset V)) :
    downwardlyClosedEdges (hypergraphOfFinsets V E) =
      (fun s : Finset V ↦ (s : Set V)) ''
        ((E.filter fun s ↦ dpDownwardClosed 1 E s = true) : Set (Finset V)) := by
  ext e
  simp only [mem_downwardlyClosedEdges_iff, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
  constructor
  · intro hc
    obtain ⟨s, hs, rfl⟩ := hc.mem_edgeSet
    have hc1 := (isDownwardlyClosedAbove_one_iff s.finite_toSet).mpr hc
    exact ⟨s, ⟨hs, (dpDownwardClosed_eq_true_iff 1 E s).mpr hc1⟩, rfl⟩
  · rintro ⟨s, ⟨_, hdp⟩, rfl⟩
    exact (isDownwardlyClosedAbove_one_iff s.finite_toSet).mp
      ((dpDownwardClosed_eq_true_iff 1 E s).mp hdp)

/-- Computable formula for `restrictedSimplicialFraction k m (hypergraphOfFinsets V E)`. -/
theorem restrictedSimplicialFraction_hypergraphOfFinsets [DecidableEq V] (k m : ℕ)
    (E : Finset (Finset V)) :
    restrictedSimplicialFraction k m (hypergraphOfFinsets V E) =
      ((E.filter fun s ↦ m ≤ s.card ∧ dpDownwardClosed k E s = true).card : ℝ) /
        ((E.filter fun s ↦ m ≤ s.card).card : ℝ) := by
  rw [restrictedSimplicialFraction_def, restrictedDownwardlyClosedEdges_hypergraphOfFinsets,
    restrictedEdges_hypergraphOfFinsets,
    Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset, Set.ncard_coe_finset]

/-- Computable formula for `landrySimplicialFraction (hypergraphOfFinsets V E)`. -/
theorem landrySimplicialFraction_hypergraphOfFinsets [DecidableEq V] (E : Finset (Finset V)) :
    landrySimplicialFraction (hypergraphOfFinsets V E) =
      ((E.filter fun s ↦ 3 ≤ s.card ∧ dpDownwardClosed 2 E s = true).card : ℝ) /
        ((E.filter fun s ↦ 3 ≤ s.card).card : ℝ) :=
  restrictedSimplicialFraction_hypergraphOfFinsets 2 3 E

/-- Computable formula for `simplicialFraction (hypergraphOfFinsets V E)`. -/
theorem simplicialFraction_hypergraphOfFinsets [DecidableEq V] (E : Finset (Finset V)) :
    simplicialFraction (hypergraphOfFinsets V E) =
      ((E.filter fun s ↦ dpDownwardClosed 1 E s = true).card : ℝ) / (E.card : ℝ) := by
  rw [simplicialFraction_def, downwardlyClosedEdges_hypergraphOfFinsets,
    size_hypergraphOfFinsets, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

end DynamicProgramming

/-! ### Concrete Non-Vacuity Witnesses and Benchmarks -/

section BenchmarksAndNonVacuity

/-- Filled triangle on `Fin 3` including vertex singletons. -/
def filledTriangleEdges : Finset (Finset (Fin 3)) :=
  (Finset.univ : Finset (Fin 3)).powerset.filter Finset.Nonempty

/-- Hypergraph on `Fin 3` corresponding to `filledTriangleEdges`. -/
def filledTriangleHypergraph : Hypergraph (Fin 3) :=
  hypergraphOfFinsets (Fin 3) filledTriangleEdges

/-- The filled triangle with singletons has `landrySimplicialFraction = 1`. -/
theorem landrySimplicialFraction_filledTriangle :
    landrySimplicialFraction filledTriangleHypergraph = 1 := by
  rw [filledTriangleHypergraph, landrySimplicialFraction_hypergraphOfFinsets]
  have hnum : (filledTriangleEdges.filter fun s ↦
      3 ≤ s.card ∧ dpDownwardClosed 2 filledTriangleEdges s = true).card = 1 := by
    decide
  have hden : (filledTriangleEdges.filter fun s ↦ 3 ≤ s.card).card = 1 := by
    decide
  rw [hnum, hden]
  norm_num

/-- The filled triangle with singletons has `simplicialFraction = 1`. -/
theorem simplicialFraction_filledTriangle :
    simplicialFraction filledTriangleHypergraph = 1 := by
  rw [filledTriangleHypergraph, simplicialFraction_hypergraphOfFinsets]
  have hnum : (filledTriangleEdges.filter fun s ↦
      dpDownwardClosed 1 filledTriangleEdges s = true).card = 7 := by
    decide
  have hden : filledTriangleEdges.card = 7 := by
    decide
  rw [hnum, hden]
  norm_num

/-- The edge set of `filledTriangleHypergraph` equals the coerced faces of its induced
simplicial complex. -/
theorem filledTriangle_edgeSet_eq_inducedSimplicialComplex :
    E(filledTriangleHypergraph) =
      (fun s : Finset (Fin 3) ↦ (s : Set (Fin 3))) ''
        (inducedSimplicialComplex filledTriangleHypergraph).faces := by
  rw [← simplicialFraction_eq_one_iff_edgeSet_eq_inducedSimplicialComplex]
  · exact simplicialFraction_filledTriangle
  · exact finite_edgeSet_hypergraphOfFinsets (Fin 3) filledTriangleEdges
  · exact ⟨({0, 1, 2} : Finset (Fin 3)), coe_mem_hypergraphOfFinsets_iff.mpr (by decide)⟩
  · rw [filledTriangleHypergraph, hasNonemptyEdges_hypergraphOfFinsets_iff]
    decide
  · intro e he
    exact finite_of_mem_hypergraphOfFinsets he

/-- Filled triangle on `Fin 3` without singletons (`{{0, 1, 2}, {0, 1}, {0, 2}, {1, 2}}`). -/
def triangleNoSingletonsEdges : Finset (Finset (Fin 3)) :=
  {{0, 1, 2}, {0, 1}, {0, 2}, {1, 2}}

/-- Hypergraph on `Fin 3` corresponding to `triangleNoSingletonsEdges`. -/
def triangleNoSingletonsHypergraph : Hypergraph (Fin 3) :=
  hypergraphOfFinsets (Fin 3) triangleNoSingletonsEdges

/-- Without singletons, the filled triangle still has `landrySimplicialFraction = 1` while its full
`simplicialFraction` is `0`. -/
theorem landrySimplicialFraction_triangleNoSingletons :
    landrySimplicialFraction triangleNoSingletonsHypergraph = 1 := by
  rw [triangleNoSingletonsHypergraph, landrySimplicialFraction_hypergraphOfFinsets]
  have hnum : (triangleNoSingletonsEdges.filter fun s ↦
      3 ≤ s.card ∧ dpDownwardClosed 2 triangleNoSingletonsEdges s = true).card = 1 := by
    decide
  have hden : (triangleNoSingletonsEdges.filter fun s ↦ 3 ≤ s.card).card = 1 := by
    decide
  rw [hnum, hden]
  norm_num

/-- Without singletons, every hyperedge of `triangleNoSingletonsHypergraph` lacks its singleton
subsets, so `simplicialFraction = 0`. -/
theorem simplicialFraction_triangleNoSingletons :
    simplicialFraction triangleNoSingletonsHypergraph = 0 := by
  rw [triangleNoSingletonsHypergraph, simplicialFraction_hypergraphOfFinsets]
  have hnum : (triangleNoSingletonsEdges.filter fun s ↦
      dpDownwardClosed 1 triangleNoSingletonsEdges s = true).card = 0 := by
    decide
  rw [hnum]
  norm_num

/-- Filled tetrahedron on `Fin 4` including vertex singletons. -/
def filledTetrahedronEdges : Finset (Finset (Fin 4)) :=
  (Finset.univ : Finset (Fin 4)).powerset.filter Finset.Nonempty

/-- Hypergraph on `Fin 4` corresponding to `filledTetrahedronEdges`. -/
def filledTetrahedronHypergraph : Hypergraph (Fin 4) :=
  hypergraphOfFinsets (Fin 4) filledTetrahedronEdges

/-- The filled tetrahedron has `landrySimplicialFraction = 1`. -/
theorem landrySimplicialFraction_filledTetrahedron :
    landrySimplicialFraction filledTetrahedronHypergraph = 1 := by
  rw [filledTetrahedronHypergraph, landrySimplicialFraction_hypergraphOfFinsets]
  have hnum : (filledTetrahedronEdges.filter fun s ↦
      3 ≤ s.card ∧ dpDownwardClosed 2 filledTetrahedronEdges s = true).card = 5 := by
    decide
  have hden : (filledTetrahedronEdges.filter fun s ↦ 3 ≤ s.card).card = 5 := by
    decide
  rw [hnum, hden]
  norm_num

/-- The filled tetrahedron with singletons has `simplicialFraction = 1`. -/
theorem simplicialFraction_filledTetrahedron :
    simplicialFraction filledTetrahedronHypergraph = 1 := by
  rw [filledTetrahedronHypergraph, simplicialFraction_hypergraphOfFinsets]
  have hnum : (filledTetrahedronEdges.filter fun s ↦
      dpDownwardClosed 1 filledTetrahedronEdges s = true).card = 15 := by
    decide
  have hden : filledTetrahedronEdges.card = 15 := by
    decide
  rw [hnum, hden]
  norm_num

/-- Triangle on `Fin 3` missing one `2`-edge (`{{0, 1, 2}, {0, 1}, {0, 2}}`). -/
def triangleMissingEdgeEdges : Finset (Finset (Fin 3)) :=
  {{0, 1, 2}, {0, 1}, {0, 2}}

/-- Hypergraph on `Fin 3` corresponding to `triangleMissingEdgeEdges`. -/
def triangleMissingEdgeHypergraph : Hypergraph (Fin 3) :=
  hypergraphOfFinsets (Fin 3) triangleMissingEdgeEdges

/-- A triangle missing one `2`-edge has `landrySimplicialFraction = 0`. -/
theorem landrySimplicialFraction_triangleMissingEdge :
    landrySimplicialFraction triangleMissingEdgeHypergraph = 0 := by
  rw [triangleMissingEdgeHypergraph, landrySimplicialFraction_hypergraphOfFinsets]
  have hnum : (triangleMissingEdgeEdges.filter fun s ↦
      3 ≤ s.card ∧ dpDownwardClosed 2 triangleMissingEdgeEdges s = true).card = 0 := by
    decide
  rw [hnum]
  norm_num

/-- Hypergraph on `Fin 4` with two `3`-edges (`{0, 1, 2}` closed and `{0, 1, 3}` missing `{1, 3}`).
-/
def twoThreeEdgesHalfClosedEdges : Finset (Finset (Fin 4)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1}, {0, 2}, {1, 2}, {0, 3}}

/-- Hypergraph on `Fin 4` corresponding to `twoThreeEdgesHalfClosedEdges`. -/
def twoThreeEdgesHalfClosedHypergraph : Hypergraph (Fin 4) :=
  hypergraphOfFinsets (Fin 4) twoThreeEdgesHalfClosedEdges

/-- The two-`3`-edge witness on `Fin 4` with one closed `3`-edge and one non-closed `3`-edge has
`landrySimplicialFraction = 1 / 2`. -/
theorem landrySimplicialFraction_twoThreeEdgesHalfClosed :
    landrySimplicialFraction twoThreeEdgesHalfClosedHypergraph = 1 / 2 := by
  rw [twoThreeEdgesHalfClosedHypergraph, landrySimplicialFraction_hypergraphOfFinsets]
  have hnum : (twoThreeEdgesHalfClosedEdges.filter fun s ↦
      3 ≤ s.card ∧ dpDownwardClosed 2 twoThreeEdgesHalfClosedEdges s = true).card = 1 := by
    decide
  have hden : (twoThreeEdgesHalfClosedEdges.filter fun s ↦ 3 ≤ s.card).card = 2 := by
    decide
  rw [hnum, hden]
  norm_num

/-- Nontrivial existential witness on `Fin 4` attaining `landrySimplicialFraction = 1` and
`simplicialFraction = 1`. -/
theorem exists_hypergraph_simplicialFractions_eq_one_fin_four :
    ∃ H : Hypergraph (Fin 4),
      E(H).Nonempty ∧ H.HasNonemptyEdges ∧
        landrySimplicialFraction H = 1 ∧ simplicialFraction H = 1 :=
  ⟨filledTetrahedronHypergraph,
    ⟨({0, 1, 2, 3} : Finset (Fin 4)), coe_mem_hypergraphOfFinsets_iff.mpr (by decide)⟩,
    (hasNonemptyEdges_hypergraphOfFinsets_iff (Fin 4) filledTetrahedronEdges).mpr (by decide),
    landrySimplicialFraction_filledTetrahedron, simplicialFraction_filledTetrahedron⟩

/-- Nontrivial existential witness on `Fin 3` separating `landrySimplicialFraction = 1` from
`simplicialFraction = 0`, and realizing `landrySimplicialFraction = 0` on a triangle missing one
`2`-edge. -/
theorem exists_hypergraph_landry_separation_fin_three :
    ∃ H₁ H₂ : Hypergraph (Fin 3),
      (restrictedEdges 3 H₁).Nonempty ∧ (restrictedEdges 3 H₂).Nonempty ∧
        landrySimplicialFraction H₁ = 1 ∧ simplicialFraction H₁ = 0 ∧
        landrySimplicialFraction H₂ = 0 := by
  refine ⟨triangleNoSingletonsHypergraph, triangleMissingEdgeHypergraph, ?_, ?_,
    landrySimplicialFraction_triangleNoSingletons, simplicialFraction_triangleNoSingletons,
    landrySimplicialFraction_triangleMissingEdge⟩
  · exact ⟨({0, 1, 2} : Finset (Fin 3)),
      coe_mem_hypergraphOfFinsets_iff.mpr (by decide), by simp⟩
  · exact ⟨({0, 1, 2} : Finset (Fin 3)),
      coe_mem_hypergraphOfFinsets_iff.mpr (by decide), by simp⟩

/-- Nontrivial existential witness on `Fin 4` realizing `landrySimplicialFraction = 1 / 2`. -/
theorem exists_hypergraph_landrySimplicialFraction_eq_half_fin_four :
    ∃ H : Hypergraph (Fin 4),
      (restrictedEdges 3 H).Nonempty ∧ landrySimplicialFraction H = 1 / 2 :=
  ⟨twoThreeEdgesHalfClosedHypergraph,
    ⟨({0, 1, 2} : Finset (Fin 4)),
      coe_mem_hypergraphOfFinsets_iff.mpr (by decide), by simp⟩,
    landrySimplicialFraction_twoThreeEdgesHalfClosed⟩

end BenchmarksAndNonVacuity

end Papers.arxiv_2608_09788
