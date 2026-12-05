module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minhui Li, Shumin Zhang, Fengming Dong,
   "Vertex Removal and Vertex-Edge Domination", arXiv:2610.26912 (v1),
   https://arxiv.org/abs/2610.26912. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.VertexEdgeDomination
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Vertex Removal Classes, Minimum $ve$-Dominating Vertex Types, and Basic Bounds

Section 1 definitions and Section 2 bounds from Minhui Li, Shumin Zhang, and Fengming Dong,
*Vertex Removal and Vertex-Edge Domination* (`arXiv:2610.26912v1`).

## Main declarations

- **Vertex removal partition and criticality**: `veRemoveMinus`, `veRemoveZero`, `veRemovePlus`,
  `veRemove_pairwiseDisjoint`, `veRemove_union_eq_univ`, `IsVeVertexCritical`,
  `isVeVertexCritical_iff_veRemoveZero_eq_empty`, `isIsolated_mem_veRemoveZero`.
- **Vertex classification by $\gamma_{ve}(G)$-sets**: `minVeDomSetsContaining`,
  `veGoodVertices`, `veBadVertices`, `veFixedVertices`, `veFreeVertices`,
  `veGoodVertices_eq_veFixed_union_veFree`, `veFixed_veFree_veBad_pairwiseDisjoint`,
  `veFixed_union_veFree_union_veBad_eq_univ`, `veFreeZero`, `veFreeMinus`, `veFixedShift`,
  `veFixedZero`, `veFixedZero_eq_veFixedShift_zero`.
- **Vertex-deletion embedding helpers**: `mem_deleteVertex_closedNeighborSet`,
  `embedFinsetFromDeleteVertex`, `restrictFinsetToDeleteVertex`,
  `isVertexEdgeDominatingSet_insert_self_of_deleteVertex`.
- **Sharp bounds on $\gamma_{ve}(G - v)$**:
  `vertexEdgeDominationNumber_le_deleteVertex_add_one` (Theorem 2.1 lower bound),
  `deleteVertex_vertexEdgeDominationNumber_add_one_le` (Theorem 2.1 upper bound),
  `sharpness_lower_starGraph`, `subdividedStarGraph`, `sharpness_upper_subdividedStarGraph`,
  `deleteVertex_vertexEdgeDominationNumber_eq_sub_one` (Corollary 2.2(1)),
  `exists_r_deleteVertex_vertexEdgeDominationNumber_of_mem_veRemovePlus`
  (Corollary 2.2(2)).

## Source correspondence

Corresponds to `VE-domination-LMH-2026-9-15.tex`:
- Section 1 (`lines 201–238`): vertex partitions $V^-(G), V^0(G), V^+(G)$, $\mathcal{CVR}_{ve}$,
  $V_{\mathrm{good}}(G), V_{\mathrm{bad}}(G), V_{\mathrm{fix}}(G), V_{\mathrm{free}}(G)$,
  $V_{\mathrm{free}}^0(G), V_{\mathrm{free}}^-(G), V_{\mathrm{fix}}^k(G)$.
- Theorem 2.1, Corollary 2.2.
-/

@[expose] public section

namespace Papers.arxiv_2610_26912

open SimpleGraph

/-! ### 1. Vertex Removal Partition and Vertex-Edge Critical Graphs -/

section VertexRemovalPartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set $V^-(G) = \{v \in V(G) : \gamma_{ve}(G - v) < \gamma_{ve}(G)\}$ of vertices whose
removal decreases the $ve$-domination number. -/
noncomputable def veRemoveMinus (G : SimpleGraph V) : Set V :=
  {v : V | (G.deleteVertex v).vertexEdgeDominationNumber < G.vertexEdgeDominationNumber}

/-- The set $V^0(G) = \{v \in V(G) : \gamma_{ve}(G - v) = \gamma_{ve}(G)\}$ of vertices whose
removal preserves the $ve$-domination number. -/
noncomputable def veRemoveZero (G : SimpleGraph V) : Set V :=
  {v : V | (G.deleteVertex v).vertexEdgeDominationNumber = G.vertexEdgeDominationNumber}

/-- The set $V^+(G) = \{v \in V(G) : \gamma_{ve}(G - v) > \gamma_{ve}(G)\}$ of vertices whose
removal increases the $ve$-domination number. -/
noncomputable def veRemovePlus (G : SimpleGraph V) : Set V :=
  {v : V | G.vertexEdgeDominationNumber < (G.deleteVertex v).vertexEdgeDominationNumber}

@[simp, grind =]
lemma mem_veRemoveMinus {G : SimpleGraph V} {v : V} :
    v ∈ veRemoveMinus G ↔
      (G.deleteVertex v).vertexEdgeDominationNumber < G.vertexEdgeDominationNumber :=
  Iff.rfl

@[simp, grind =]
lemma mem_veRemoveZero {G : SimpleGraph V} {v : V} :
    v ∈ veRemoveZero G ↔
      (G.deleteVertex v).vertexEdgeDominationNumber = G.vertexEdgeDominationNumber :=
  Iff.rfl

@[simp, grind =]
lemma mem_veRemovePlus {G : SimpleGraph V} {v : V} :
    v ∈ veRemovePlus G ↔
      G.vertexEdgeDominationNumber < (G.deleteVertex v).vertexEdgeDominationNumber :=
  Iff.rfl

/-- `V⁻(G)`, `V⁰(G)`, and `V⁺(G)` are pairwise disjoint. -/
lemma veRemove_pairwiseDisjoint (G : SimpleGraph V) :
    Disjoint (veRemoveMinus G) (veRemoveZero G) ∧
      Disjoint (veRemoveMinus G) (veRemovePlus G) ∧
      Disjoint (veRemoveZero G) (veRemovePlus G) := by
  refine ⟨Set.disjoint_left.mpr fun v h1 h2 ↦ ?_, Set.disjoint_left.mpr fun v h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun v h1 h2 ↦ ?_⟩
  · exact Nat.ne_of_lt h1 h2
  · exact Nat.lt_asymm h1 h2
  · exact Nat.ne_of_lt h2 h1.symm

/-- `V⁻(G) ∪ V⁰(G) ∪ V⁺(G) = V(G)`. -/
lemma veRemove_union_eq_univ (G : SimpleGraph V) :
    veRemoveMinus G ∪ veRemoveZero G ∪ veRemovePlus G = Set.univ := by
  ext v
  simp only [Set.mem_union, mem_veRemoveMinus, mem_veRemoveZero, mem_veRemovePlus, Set.mem_univ,
    iff_true]
  rcases lt_trichotomy (G.deleteVertex v).vertexEdgeDominationNumber
    G.vertexEdgeDominationNumber with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · exact Or.inl (Or.inr heq)
  · exact Or.inr hgt

/-- A graph `G` belongs to the class $\mathcal{CVR}_{ve}$ of **vertex-edge domination
vertex-critical graphs** if $\gamma_{ve}(G) \ne \gamma_{ve}(G - v)$ for every $v \in V(G)$. -/
def IsVeVertexCritical (G : SimpleGraph V) : Prop :=
  ∀ v : V, G.vertexEdgeDominationNumber ≠ (G.deleteVertex v).vertexEdgeDominationNumber

/-- Characterization of $\mathcal{CVR}_{ve}$: $G \in \mathcal{CVR}_{ve}$ if and only if
$V^0(G) = \emptyset$. -/
theorem isVeVertexCritical_iff_veRemoveZero_eq_empty (G : SimpleGraph V) :
    IsVeVertexCritical G ↔ veRemoveZero G = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [IsVeVertexCritical, mem_veRemoveZero, eq_comm]

/-- Every isolated vertex belongs to $V^0(G)$. -/
lemma isIsolated_mem_veRemoveZero {G : SimpleGraph V} {v : V} (hv : G.IsIsolated v) :
    v ∈ veRemoveZero G :=
  G.vertexEdgeDominationNumber_deleteVertex_of_isIsolated hv

end VertexRemovalPartition

/-! ### 2. Classification of Vertices by Minimum $ve$-Dominating Sets -/

section VertexClassification

variable {V : Type*} [Fintype V]

/-- The family $\mathcal{S}(v, G) = \{S \in \mathcal{S}(G) : v \in S\}$ of minimum
$ve$-dominating sets containing `v`. -/
noncomputable def minVeDomSetsContaining (G : SimpleGraph V) (v : V) : Finset (Finset V) := by
  classical
  exact G.minVertexEdgeDominatingSets.filter fun S ↦ v ∈ S

@[simp, grind =]
lemma mem_minVeDomSetsContaining {G : SimpleGraph V} {v : V} {S : Finset V} :
    S ∈ minVeDomSetsContaining G v ↔ S ∈ G.minVertexEdgeDominatingSets ∧ v ∈ S := by
  classical simp [minVeDomSetsContaining]

/-- The set $V_{\mathrm{good}}(G)$ of $\gamma_{ve}(G)$-good vertices: vertices belonging to
at least one $\gamma_{ve}(G)$-set. -/
noncomputable def veGoodVertices (G : SimpleGraph V) : Set V :=
  {v : V | ∃ S ∈ G.minVertexEdgeDominatingSets, v ∈ S}

/-- The set $V_{\mathrm{bad}}(G)$ of $\gamma_{ve}(G)$-bad vertices: vertices belonging to no
$\gamma_{ve}(G)$-set. -/
noncomputable def veBadVertices (G : SimpleGraph V) : Set V :=
  {v : V | ∀ S ∈ G.minVertexEdgeDominatingSets, v ∉ S}

/-- The set $V_{\mathrm{fix}}(G)$ of $\gamma_{ve}(G)$-fixed vertices: vertices belonging to
every $\gamma_{ve}(G)$-set. -/
noncomputable def veFixedVertices (G : SimpleGraph V) : Set V :=
  {v : V | ∀ S ∈ G.minVertexEdgeDominatingSets, v ∈ S}

/-- The set $V_{\mathrm{free}}(G)$ of $\gamma_{ve}(G)$-free vertices: vertices belonging to
some $\gamma_{ve}(G)$-set, but not to all $\gamma_{ve}(G)$-sets. -/
noncomputable def veFreeVertices (G : SimpleGraph V) : Set V :=
  {v : V | (∃ S ∈ G.minVertexEdgeDominatingSets, v ∈ S) ∧
    (∃ S ∈ G.minVertexEdgeDominatingSets, v ∉ S)}

@[simp, grind =]
lemma mem_veGoodVertices {G : SimpleGraph V} {v : V} :
    v ∈ veGoodVertices G ↔ ∃ S ∈ G.minVertexEdgeDominatingSets, v ∈ S :=
  Iff.rfl

@[simp, grind =]
lemma mem_veBadVertices {G : SimpleGraph V} {v : V} :
    v ∈ veBadVertices G ↔ ∀ S ∈ G.minVertexEdgeDominatingSets, v ∉ S :=
  Iff.rfl

@[simp, grind =]
lemma mem_veFixedVertices {G : SimpleGraph V} {v : V} :
    v ∈ veFixedVertices G ↔ ∀ S ∈ G.minVertexEdgeDominatingSets, v ∈ S :=
  Iff.rfl

@[simp, grind =]
lemma mem_veFreeVertices {G : SimpleGraph V} {v : V} :
    v ∈ veFreeVertices G ↔
      (∃ S ∈ G.minVertexEdgeDominatingSets, v ∈ S) ∧
        (∃ S ∈ G.minVertexEdgeDominatingSets, v ∉ S) :=
  Iff.rfl

/-- $V_{\mathrm{good}}(G) = V_{\mathrm{fix}}(G) \cup V_{\mathrm{free}}(G)$. -/
lemma veGoodVertices_eq_veFixed_union_veFree (G : SimpleGraph V) :
    veGoodVertices G = veFixedVertices G ∪ veFreeVertices G := by
  ext v
  simp only [mem_veGoodVertices, Set.mem_union, mem_veFixedVertices, mem_veFreeVertices]
  refine ⟨fun ⟨S, hS, hvS⟩ ↦ ?_, ?_⟩
  · by_cases hfix : ∀ T ∈ G.minVertexEdgeDominatingSets, v ∈ T
    · exact Or.inl hfix
    · push Not at hfix
      exact Or.inr ⟨⟨S, hS, hvS⟩, hfix⟩
  · rintro (hfix | ⟨hgood, _⟩)
    · obtain ⟨S, hS⟩ := G.minVertexEdgeDominatingSets_nonempty
      exact ⟨S, hS, hfix S hS⟩
    · exact hgood

/-- $V_{\mathrm{fix}}(G)$, $V_{\mathrm{free}}(G)$, and $V_{\mathrm{bad}}(G)$ are pairwise
disjoint. -/
lemma veFixed_veFree_veBad_pairwiseDisjoint (G : SimpleGraph V) :
    Disjoint (veFixedVertices G) (veFreeVertices G) ∧
      Disjoint (veFixedVertices G) (veBadVertices G) ∧
      Disjoint (veFreeVertices G) (veBadVertices G) := by
  refine ⟨Set.disjoint_left.mpr fun v hfix hfree ↦ ?_, Set.disjoint_left.mpr fun v hfix hbad ↦ ?_,
    Set.disjoint_left.mpr fun v hfree hbad ↦ ?_⟩
  · obtain ⟨_, S, hS, hvS⟩ := hfree
    exact hvS (hfix S hS)
  · obtain ⟨S, hS⟩ := G.minVertexEdgeDominatingSets_nonempty
    exact hbad S hS (hfix S hS)
  · obtain ⟨⟨S, hS, hvS⟩, _⟩ := hfree
    exact hbad S hS hvS

/-- $V_{\mathrm{fix}}(G) \cup V_{\mathrm{free}}(G) \cup V_{\mathrm{bad}}(G) = V(G)$. -/
lemma veFixed_union_veFree_union_veBad_eq_univ (G : SimpleGraph V) :
    veFixedVertices G ∪ veFreeVertices G ∪ veBadVertices G = Set.univ := by
  ext v
  simp only [Set.mem_union, mem_veFixedVertices, mem_veFreeVertices, mem_veBadVertices,
    Set.mem_univ, iff_true]
  by_cases hgood : ∃ S ∈ G.minVertexEdgeDominatingSets, v ∈ S
  · by_cases hfix : ∀ S ∈ G.minVertexEdgeDominatingSets, v ∈ S
    · exact Or.inl (Or.inl hfix)
    · push Not at hfix
      exact Or.inl (Or.inr ⟨hgood, hfix⟩)
  · push Not at hgood
    exact Or.inr hgood

section ShiftedSubsets

variable [DecidableEq V]

/-- $V_{\mathrm{free}}^0(G) = V_{\mathrm{free}}(G) \cap V^0(G)$. -/
noncomputable def veFreeZero (G : SimpleGraph V) : Set V :=
  veFreeVertices G ∩ veRemoveZero G

/-- $V_{\mathrm{free}}^-(G) = V_{\mathrm{free}}(G) \cap V^-(G)$. -/
noncomputable def veFreeMinus (G : SimpleGraph V) : Set V :=
  veFreeVertices G ∩ veRemoveMinus G

/-- $V_{\mathrm{fix}}^k(G) = \{v \in V_{\mathrm{fix}}(G) :
\gamma_{ve}(G - v) = \gamma_{ve}(G) + k\}$ for $k \ge 0$. -/
noncomputable def veFixedShift (G : SimpleGraph V) (k : ℕ) : Set V :=
  {v ∈ veFixedVertices G |
    (G.deleteVertex v).vertexEdgeDominationNumber = G.vertexEdgeDominationNumber + k}

/-- $V_{\mathrm{fix}}^0(G) = V_{\mathrm{fix}}(G) \cap V^0(G)$. -/
noncomputable def veFixedZero (G : SimpleGraph V) : Set V :=
  veFixedVertices G ∩ veRemoveZero G

@[simp, grind =]
lemma mem_veFreeZero {G : SimpleGraph V} {v : V} :
    v ∈ veFreeZero G ↔ v ∈ veFreeVertices G ∧ v ∈ veRemoveZero G :=
  Iff.rfl

@[simp, grind =]
lemma mem_veFreeMinus {G : SimpleGraph V} {v : V} :
    v ∈ veFreeMinus G ↔ v ∈ veFreeVertices G ∧ v ∈ veRemoveMinus G :=
  Iff.rfl

@[simp, grind =]
lemma mem_veFixedShift {G : SimpleGraph V} {k : ℕ} {v : V} :
    v ∈ veFixedShift G k ↔
      v ∈ veFixedVertices G ∧
        (G.deleteVertex v).vertexEdgeDominationNumber = G.vertexEdgeDominationNumber + k :=
  Iff.rfl

@[simp, grind =]
lemma mem_veFixedZero {G : SimpleGraph V} {v : V} :
    v ∈ veFixedZero G ↔ v ∈ veFixedVertices G ∧ v ∈ veRemoveZero G :=
  Iff.rfl

/-- $V_{\mathrm{fix}}^0(G)$ coincides with `veFixedShift G 0`. -/
lemma veFixedZero_eq_veFixedShift_zero (G : SimpleGraph V) :
    veFixedZero G = veFixedShift G 0 := by
  ext v
  simp

end ShiftedSubsets

end VertexClassification

/-! ### 3. Embedding Helpers Between $G - v$ and $G$ -/

section DeleteVertexHelpers

variable {V : Type*}

lemma mem_deleteVertex_closedNeighborSet {G : SimpleGraph V} {v : V}
    {u w : {w : V // w ≠ v}} :
    w ∈ (G.deleteVertex v).closedNeighborSet u ↔ w.1 ∈ G.closedNeighborSet u.1 := by
  simp [mem_closedNeighborSet, Subtype.ext_iff]

/-- Embed a finset of $V(G - v)$ into $V(G)$ via `Subtype.val`. -/
def embedFinsetFromDeleteVertex (v : V) (S : Finset {w : V // w ≠ v}) : Finset V :=
  S.map ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
lemma mem_embedFinsetFromDeleteVertex {v : V} {S : Finset {w : V // w ≠ v}} {x : V} :
    x ∈ embedFinsetFromDeleteVertex v S ↔ ∃ hx : x ≠ v, ⟨x, hx⟩ ∈ S := by
  simp [embedFinsetFromDeleteVertex]

lemma notMem_embedFinsetFromDeleteVertex_self (v : V) (S : Finset {w : V // w ≠ v}) :
    v ∉ embedFinsetFromDeleteVertex v S := by
  simp [embedFinsetFromDeleteVertex]

@[simp]
lemma card_embedFinsetFromDeleteVertex (v : V) (S : Finset {w : V // w ≠ v}) :
    (embedFinsetFromDeleteVertex v S).card = S.card :=
  Finset.card_map _

/-- Restrict a finset `S : Finset V` to `{w : V // w ≠ v}`. -/
def restrictFinsetToDeleteVertex [DecidableEq V] (v : V) (S : Finset V) :
    Finset {w : V // w ≠ v} :=
  S.subtype fun w ↦ w ≠ v

@[simp]
lemma mem_restrictFinsetToDeleteVertex [DecidableEq V] {v : V} {S : Finset V}
    {w : {w : V // w ≠ v}} :
    w ∈ restrictFinsetToDeleteVertex v S ↔ w.1 ∈ S := by
  simp [restrictFinsetToDeleteVertex]

lemma card_restrictFinsetToDeleteVertex_of_mem [DecidableEq V] {v : V} {S : Finset V}
    (hv : v ∈ S) :
    (restrictFinsetToDeleteVertex v S).card + 1 = S.card := by
  have hmap : (restrictFinsetToDeleteVertex v S).map ⟨Subtype.val, Subtype.val_injective⟩ =
      S.erase v := by
    ext x
    simp only [Finset.mem_map, mem_restrictFinsetToDeleteVertex, Function.Embedding.coeFn_mk,
      Finset.mem_erase]
    refine ⟨?_, fun ⟨hxv, hxS⟩ ↦ ⟨⟨x, hxv⟩, hxS, rfl⟩⟩
    rintro ⟨⟨y, hyv⟩, hyS, rfl⟩
    exact ⟨hyv, hyS⟩
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map, Finset.card_erase_of_mem hv] at hcard
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hv⟩
  omega

lemma card_restrictFinsetToDeleteVertex_of_notMem [DecidableEq V] {v : V} {S : Finset V}
    (hv : v ∉ S) :
    (restrictFinsetToDeleteVertex v S).card = S.card := by
  have hmap : (restrictFinsetToDeleteVertex v S).map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
    ext x
    simp only [Finset.mem_map, mem_restrictFinsetToDeleteVertex, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun hxS ↦ ⟨⟨x, fun hxv ↦ hv (hxv ▸ hxS)⟩, hxS, rfl⟩⟩
    rintro ⟨⟨y, _⟩, hyS, rfl⟩
    exact hyS
  simpa using congrArg Finset.card hmap

/-- Any $ve$-dominating set `S` of $G - v$ extended by `v` is a $ve$-dominating set of `G`. -/
lemma isVertexEdgeDominatingSet_insert_self_of_deleteVertex {G : SimpleGraph V} {v : V}
    {S : Set {w : V // w ≠ v}} (hS : (G.deleteVertex v).IsVertexEdgeDominatingSet S) :
    G.IsVertexEdgeDominatingSet (insert v (Subtype.val '' S)) := by
  intro x y hadj
  by_cases hxv : x = v
  · subst hxv
    exact ⟨x, Set.mem_insert x _, G.vertexEdgeDominates_self_left x y⟩
  · by_cases hyv : y = v
    · subst hyv
      exact ⟨y, Set.mem_insert y _, G.vertexEdgeDominates_self_right x y⟩
    · obtain ⟨w, hwS, hdom⟩ := hS (x := ⟨x, hxv⟩) (y := ⟨y, hyv⟩) hadj
      refine ⟨w.1, Set.mem_insert_of_mem v ⟨w, hwS, rfl⟩, ?_⟩
      rcases hdom with hx | hy
      · exact Or.inl (mem_deleteVertex_closedNeighborSet.mp hx)
      · exact Or.inr (mem_deleteVertex_closedNeighborSet.mp hy)

end DeleteVertexHelpers

/-! ### 4. Sharp Bounds on $\gamma_{ve}(G - v)$ (Theorem 2.1 and Corollary 2.2) -/

section SharpBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 2.1 (Lower Bound)**: For every graph $G$ and every vertex
$v \in V(G)$, $\gamma_{ve}(G) - 1 \le \gamma_{ve}(G - v)$, equivalently
$\gamma_{ve}(G) \le \gamma_{ve}(G - v) + 1$. -/
theorem vertexEdgeDominationNumber_le_deleteVertex_add_one (G : SimpleGraph V) (v : V) :
    G.vertexEdgeDominationNumber ≤ (G.deleteVertex v).vertexEdgeDominationNumber + 1 := by
  obtain ⟨S, hS, hcard⟩ := (G.deleteVertex v).exists_isVertexEdgeDominatingSet_card_eq
  let S' : Finset V := insert v (embedFinsetFromDeleteVertex v S)
  have hS' : G.IsVertexEdgeDominatingSet (S' : Set V) := by
    have hcoe : (S' : Set V) = insert v (Subtype.val '' (S : Set {w : V // w ≠ v})) := by
      ext x
      simp [S', embedFinsetFromDeleteVertex]
    rw [hcoe]
    exact isVertexEdgeDominatingSet_insert_self_of_deleteVertex hS
  have hle := G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS'
  have hcard' : S'.card = S.card + 1 :=
    (Finset.card_insert_of_notMem (notMem_embedFinsetFromDeleteVertex_self v S)).trans (by simp)
  omega

/-- **Theorem 2.1 (Upper Bound)**: For every graph $G$ and every non-isolated
vertex $v \in V(G)$ (`1 ≤ G.degree v`),
$\gamma_{ve}(G - v) \le \gamma_{ve}(G) + d(v) - 1$, written without truncation as
$\gamma_{ve}(G - v) + 1 \le \gamma_{ve}(G) + d(v)$. -/
theorem deleteVertex_vertexEdgeDominationNumber_add_one_le
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : 1 ≤ G.degree v) :
    (G.deleteVertex v).vertexEdgeDominationNumber + 1 ≤
      G.vertexEdgeDominationNumber + G.degree v := by
  obtain ⟨S', hS', hcard'⟩ := G.exists_isVertexEdgeDominatingSet_card_eq
  by_cases hvS : v ∈ S'
  · let D : Finset {w : V // w ≠ v} :=
      restrictFinsetToDeleteVertex v S' ∪ restrictFinsetToDeleteVertex v (G.neighborFinset v)
    have hD : (G.deleteVertex v).IsVertexEdgeDominatingSet (D : Set {w : V // w ≠ v}) := by
      intro x y hadj
      obtain ⟨w, hwS', hdom⟩ := hS' hadj
      by_cases hwv : w = v
      · subst hwv
        rcases hdom with hx | hy
        · rcases (G.mem_closedNeighborSet w x.1).mp hx with hxw | hadjwx
          · exact False.elim (x.2 hxw)
          · refine ⟨x, Finset.mem_coe.mpr (Finset.mem_union_right _
              (mem_restrictFinsetToDeleteVertex.mpr ((G.mem_neighborFinset w x.1).mpr hadjwx))),
              (G.deleteVertex w).vertexEdgeDominates_self_left x y⟩
        · rcases (G.mem_closedNeighborSet w y.1).mp hy with hyw | hadjwy
          · exact False.elim (y.2 hyw)
          · refine ⟨y, Finset.mem_coe.mpr (Finset.mem_union_right _
              (mem_restrictFinsetToDeleteVertex.mpr ((G.mem_neighborFinset w y.1).mpr hadjwy))),
              (G.deleteVertex w).vertexEdgeDominates_self_right x y⟩
      · refine ⟨⟨w, hwv⟩, Finset.mem_coe.mpr (Finset.mem_union_left _
          (mem_restrictFinsetToDeleteVertex.mpr hwS')), ?_⟩
        rcases hdom with hx | hy
        · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr hx)
        · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hy)
    have hle := (G.deleteVertex v).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hD
    have hDcard : D.card ≤ (restrictFinsetToDeleteVertex v S').card + G.degree v := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [card_restrictFinsetToDeleteVertex_of_notMem (by simp), G.card_neighborFinset_eq_degree]
    have hrcard := card_restrictFinsetToDeleteVertex_of_mem (v := v) hvS
    rw [hcard'] at hrcard
    omega
  · let D : Finset {w : V // w ≠ v} := restrictFinsetToDeleteVertex v S'
    have hD : (G.deleteVertex v).IsVertexEdgeDominatingSet (D : Set {w : V // w ≠ v}) := by
      intro x y hadj
      obtain ⟨w, hwS', hdom⟩ := hS' hadj
      have hwv : w ≠ v := fun h ↦ hvS (h ▸ hwS')
      refine ⟨⟨w, hwv⟩, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr hwS'), ?_⟩
      rcases hdom with hx | hy
      · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr hx)
      · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hy)
    have hle := (G.deleteVertex v).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hD
    have hDcard : D.card = (restrictFinsetToDeleteVertex v S').card := rfl
    have hrcard := card_restrictFinsetToDeleteVertex_of_notMem (v := v) hvS
    rw [hcard'] at hrcard
    omega

/-- **Theorem 2.1 (Sharpness of Lower Bound)**: For any $k \ge 1$, the star graph
$K_{1,k}$ with center $0$ satisfies $\gamma_{ve}(K_{1,k}) = 1$ and
$\gamma_{ve}(K_{1,k} - 0) = 0$. -/
theorem sharpness_lower_starGraph {k : ℕ} (hk : 1 ≤ k) :
    let G := starGraph (0 : Fin (k + 1))
    G.vertexEdgeDominationNumber = 1 ∧ (G.deleteVertex 0).vertexEdgeDominationNumber = 0 := by
  have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine ⟨vertexEdgeDominationNumber_starGraph (0 : Fin (k + 1)), ?_⟩
  rw [vertexEdgeDominationNumber_eq_zero_iff]
  ext x y
  simp [starGraph_adj, x.2, y.2]

/-- The subdivided star graph $S(K_{1,r})$ on `Option (Fin r × Bool)`: `none` is the central
vertex adjacent to `some (i, false)` for each $i : \mathrm{Fin}\;r$, and each `some (i, false)`
is adjacent to `some (i, true)`. -/
def subdividedStarGraph (r : ℕ) : SimpleGraph (Option (Fin r × Bool)) where
  Adj u v :=
    (u = none ∧ ∃ i : Fin r, v = some (i, false)) ∨
    (v = none ∧ ∃ i : Fin r, u = some (i, false)) ∨
    (∃ i : Fin r, (u = some (i, false) ∧ v = some (i, true)) ∨
                  (u = some (i, true) ∧ v = some (i, false)))
  symm.symm := by
    rintro u v (⟨hu, i, hv⟩ | ⟨hv, i, hu⟩ | ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩)
    · exact Or.inr (Or.inl ⟨hu, i, hv⟩)
    · exact Or.inl ⟨hv, i, hu⟩
    · exact Or.inr (Or.inr ⟨i, Or.inr ⟨hv, hu⟩⟩)
    · exact Or.inr (Or.inr ⟨i, Or.inl ⟨hv, hu⟩⟩)
  loopless.irrefl := by
    rintro u (⟨rfl, i, h⟩ | ⟨h, i, rfl⟩ | ⟨i, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩) <;> cases h

/-- **Theorem 2.1 (Sharpness of Upper Bound)**: For any $r \ge 1$, the
subdivided star $G = S(K_{1,r})$ with center $v = \mathrm{none}$ satisfies
$\gamma_{ve}(G) = 1$, $d_G(v) = r$, and $\gamma_{ve}(G - v) = r = \gamma_{ve}(G) + d_G(v) - 1$. -/
theorem sharpness_upper_subdividedStarGraph {r : ℕ} (hr : 1 ≤ r) :
    let G := subdividedStarGraph r
    G.vertexEdgeDominationNumber = 1 ∧
      (∀ [DecidableRel G.Adj], G.degree none = r) ∧
      (G.deleteVertex none).vertexEdgeDominationNumber = r := by
  let G := subdividedStarGraph r
  have h1 : G.vertexEdgeDominationNumber = 1 := by
    refine le_antisymm ?_ ?_
    · have hS : G.IsVertexEdgeDominatingSet
          (({none} : Finset (Option (Fin r × Bool))) : Set (Option (Fin r × Bool))) := by
        rintro x y (⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact ⟨none, Finset.mem_singleton_self none, G.vertexEdgeDominates_self_left _ _⟩
        · exact ⟨none, Finset.mem_singleton_self none, G.vertexEdgeDominates_self_right _ _⟩
        · exact ⟨none, Finset.mem_singleton_self none,
            G.vertexEdgeDominates_of_adj_left (Or.inl ⟨rfl, i, rfl⟩)⟩
        · exact ⟨none, Finset.mem_singleton_self none,
            G.vertexEdgeDominates_of_adj_right (Or.inl ⟨rfl, i, rfl⟩)⟩
      exact (G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS).trans_eq
        (Finset.card_singleton none)
    · rw [one_le_vertexEdgeDominationNumber_iff]
      intro hbot
      obtain ⟨i⟩ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (by omega)
      have hadj : G.Adj none (some (i, false)) := Or.inl ⟨rfl, i, rfl⟩
      rw [hbot] at hadj
      exact hadj
  have hdeg : ∀ [DecidableRel G.Adj], G.degree none = r := by
    intro _
    have hnb : G.neighborFinset none =
        Finset.univ.map ⟨fun i : Fin r ↦ some (i, false),
          fun a b h ↦ (Prod.mk.inj (Option.some.inj h)).1⟩ := by
      ext x
      simp only [mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and]
      rcases x with _ | ⟨i, b⟩
      · simp [G, subdividedStarGraph]
      · cases b
        · refine ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ Or.inl ⟨rfl, i, rfl⟩⟩
        · refine ⟨fun h ↦ by simp [G, subdividedStarGraph] at h, fun ⟨_, ha⟩ ↦ by cases ha⟩
    rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdel : (G.deleteVertex none).vertexEdgeDominationNumber = r := by
    let f (q : Σ _ : Fin r, Bool) : {x : Option (Fin r × Bool) // x ≠ none} :=
      ⟨some (q.1, q.2), by simp⟩
    let e : sigmaGraph (fun _ : Fin r ↦ (⊤ : SimpleGraph Bool)) ≃g G.deleteVertex none :=
      { toFun := f
        invFun := fun x ↦ match hx : x.1 with
          | none => False.elim (x.2 hx)
          | some p => ⟨p.1, p.2⟩
        left_inv := fun ⟨i, b⟩ ↦ rfl
        right_inv := fun x ↦ by
          rcases x with ⟨_ | p, hx⟩
          · exact False.elim (hx rfl)
          · rfl
        map_rel_iff' := by
          rintro ⟨i, b₁⟩ ⟨j, b₂⟩
          change (G.deleteVertex none).Adj (f ⟨i, b₁⟩) (f ⟨j, b₂⟩) ↔
            (sigmaGraph fun _ : Fin r ↦ (⊤ : SimpleGraph Bool)).Adj ⟨i, b₁⟩ ⟨j, b₂⟩
          simp only [deleteVertex_adj, sigmaGraph_adj_mk, top_adj, ne_eq, f]
          refine ⟨?_, ?_⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨k, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩)
            · cases h
            · cases h
            · obtain ⟨hik, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
              obtain ⟨hjk, rfl⟩ := Prod.mk.inj (Option.some.inj h2')
              subst hik; subst hjk
              exact ⟨rfl, Bool.noConfusion⟩
            · obtain ⟨hik, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
              obtain ⟨hjk, rfl⟩ := Prod.mk.inj (Option.some.inj h2')
              subst hik; subst hjk
              exact ⟨rfl, Bool.noConfusion⟩
          · rintro ⟨rfl, hne⟩
            cases b₁ <;> cases b₂
            · exact False.elim (hne rfl)
            · exact Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
            · exact Or.inr (Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩)
            · exact False.elim (hne rfl) }
    have hk2 : (⊤ : SimpleGraph Bool).vertexEdgeDominationNumber = 1 := by
      have hst : starGraph (false : Bool) = (⊤ : SimpleGraph Bool) := by
        ext a b; cases a <;> cases b <;> simp [starGraph_adj]
      rw [← hst]
      exact vertexEdgeDominationNumber_starGraph (false : Bool)
    rw [← e.vertexEdgeDominationNumber_eq, vertexEdgeDominationNumber_sigmaGraph]
    simp [hk2]
  exact ⟨h1, hdeg, hdel⟩

/-- **Corollary 2.2(1)**: If $v \in V^-(G)$, then
$\gamma_{ve}(G - v) = \gamma_{ve}(G) - 1$ (equivalently
$\gamma_{ve}(G - v) + 1 = \gamma_{ve}(G)$). -/
theorem deleteVertex_vertexEdgeDominationNumber_eq_sub_one {G : SimpleGraph V} {v : V}
    (hv : v ∈ veRemoveMinus G) :
    (G.deleteVertex v).vertexEdgeDominationNumber + 1 = G.vertexEdgeDominationNumber := by
  have h1 := mem_veRemoveMinus.mp hv
  have h2 := vertexEdgeDominationNumber_le_deleteVertex_add_one G v
  omega

/-- **Corollary 2.2(2)**: If $v \in V^+(G)$, then there exists an integer $r$
with $1 \le r \le d(v) - 1$ such that $\gamma_{ve}(G - v) = \gamma_{ve}(G) + r$. -/
theorem exists_r_deleteVertex_vertexEdgeDominationNumber_of_mem_veRemovePlus
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : v ∈ veRemovePlus G) :
    ∃ r : ℕ, 1 ≤ r ∧ r + 1 ≤ G.degree v ∧
      (G.deleteVertex v).vertexEdgeDominationNumber = G.vertexEdgeDominationNumber + r := by
  have hgt := mem_veRemovePlus.mp hv
  have hnotiso : ¬ G.IsIsolated v := fun hiso ↦ by
    have heq := G.vertexEdgeDominationNumber_deleteVertex_of_isIsolated hiso
    omega
  have hdeg : 1 ≤ G.degree v := by
    rw [Nat.one_le_iff_ne_zero, ← G.card_neighborFinset_eq_degree, Finset.card_ne_zero]
    by_contra! hemp
    apply hnotiso
    intro w hadj
    have hw : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj
    rw [hemp] at hw
    exact Finset.notMem_empty w hw
  have hub := deleteVertex_vertexEdgeDominationNumber_add_one_le G hdeg
  refine ⟨(G.deleteVertex v).vertexEdgeDominationNumber - G.vertexEdgeDominationNumber,
    by omega, by omega, by omega⟩

end SharpBounds

end Papers.arxiv_2610_26912
