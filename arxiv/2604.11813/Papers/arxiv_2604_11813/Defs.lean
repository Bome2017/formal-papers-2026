module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, Eric O. D.
   Andriantiana, Valisoa R. M. Rakotonarivo, Zekhaya B. Shozi, "Ratio of the number of
   $\mathbf{1}$-nearly independent vertex subsets and the Merrifield-Simmons index",
   arXiv:2604.11813 (v1), https://arxiv.org/abs/2604.11813v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Set.Card

/-!
# Foundational Definitions: 1-Nearly Independent Subsets, Ratio, and Star Graphs

This module formalizes the foundational definitions, neighborhood and vertex-deletion operators,
monotonicity properties of the Merrifield–Simmons index, and model star graph closed forms from
Sections 1 and 2 of Audace A. V. Dossou-Olory, Eric O. D. Andriantiana, Valisoa R. M.
Rakotonarivo, and Zekhaya B. Shozi, *"Ratio of the number of $\mathbf{1}$-nearly independent
vertex subsets and the Merrifield-Simmons index"* (`arXiv:2604.11813v1`), in Lean with standard
axioms.

## Main declarations

- **Neighborhoods and vertex deletion**: `closedNeighborSet_eq_pair_of_unique_adj`,
  `closedNeighborSet_subset_of_unique_adj`, `openNeighborFinset`, `complFinset`, `deleteVerts`,
  `deleteVertsIsoInduceCompl`, `deleteVertsIterIso`, `deleteVertsCongr`, `card_complFinset`,
  `card_complFinset_singleton`, `card_complFinset_pair`.
- **$k$-nearly independent sets, counts $\sigma_k(G)$, and ratio $Q(G)$**: `IsNearlyIndepSet`,
  `nearlyIndepFinsets`, `nearlyIndepCount`, `card_filter_nearlyIndepFinsets_subset`,
  `card_edgeSet_le_nearlyIndepCount_one`,
  `card_eq_two_of_mem_nearlyIndepFinsets_of_card_edgeSet_eq`, `nearlyIndepRatio`, together with
  congruence under graph isomorphism, edgeless characterizations, and strict antitonicity of
  `SimpleGraph.merrifieldSimmonsIndex` with respect to edge addition.
- **Model star graph $S_n$ and closed forms**: `finStarGraph`, `finStarGraph_succ`,
  `connected_finStarGraph`, `isTree_finStarGraph`, `nonempty_iso_finStarGraph_iff`,
  `nearlyIndepCount_one_starGraph`, `merrifieldSimmonsIndex_starGraph`,
  `nearlyIndepRatio_starGraph`, `nearlyIndepCount_one_finStarGraph`,
  `merrifieldSimmonsIndex_finStarGraph`, `nearlyIndepRatio_finStarGraph`.

## Source correspondence

- `Ratio.tex`, Section 1 (lines 131–145): definitions of
  $k$-nearly independent vertex subsets (`IsNearlyIndepSet`), $\sigma_k(G)$ (`nearlyIndepCount`),
  $\sigma_0(G)$ (`SimpleGraph.merrifieldSimmonsIndex`), and $Q(G) = \sigma_1(G)/\sigma_0(G)$
  (`nearlyIndepRatio`).
- `Ratio.tex`, Section 2: neighborhoods
  $N_G(v)$ and $N_G[v]$ (`openNeighborFinset`, `SimpleGraph.closedNeighborSet`), vertex deletion
  $G - S$ (`deleteVerts`), and model star graphs $S_n$ with exact closed forms (`finStarGraph`,
  `nearlyIndepCount_one_finStarGraph`, `merrifieldSimmonsIndex_finStarGraph`,
  `nearlyIndepRatio_finStarGraph`).

## Formalization Notes

None in Sections 1–2.
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2604_11813

/-! ### 1. Closed Neighborhoods and Vertex Deletion -/

section NeighborhoodsAndDeletion

variable {V : Type*}

/-- If `u` is the unique neighbor of `v` in `G`, then $N_G[v] = \{v, u\}$. -/
theorem closedNeighborSet_eq_pair_of_unique_adj {G : SimpleGraph V} {v u : V} (hadj : G.Adj v u)
    (huniq : ∀ w, G.Adj v w → w = u) :
    G.closedNeighborSet v = {v, u} := by
  ext w; simp only [SimpleGraph.mem_closedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.imp_right (huniq w), fun h ↦ h.imp_right fun hwu : w = u ↦ hwu ▸ hadj⟩

/-- If `u` is the unique neighbor of `v` in `G`, then $N_G[v] \subseteq N_G[u]$. -/
theorem closedNeighborSet_subset_of_unique_adj {G : SimpleGraph V} {v u : V} (hadj : G.Adj v u)
    (huniq : ∀ w, G.Adj v w → w = u) :
    G.closedNeighborSet v ⊆ G.closedNeighborSet u := by
  rw [closedNeighborSet_eq_pair_of_unique_adj hadj huniq]
  rintro w (rfl | rfl) <;> [exact Or.inr hadj.symm; exact Or.inl rfl]

/-- The open neighborhood $N_G(v)$ as a `Finset V` on a finite vertex type, constructed without
requiring `DecidableEq V` or `DecidableRel G.Adj` in public signatures. -/
noncomputable def openNeighborFinset [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (G.Adj v)

@[simp, grind =]
theorem mem_openNeighborFinset [Fintype V] {G : SimpleGraph V} {v w : V} :
    w ∈ openNeighborFinset G v ↔ G.Adj v w := by classical simp [openNeighborFinset]

@[simp]
theorem coe_openNeighborFinset [Fintype V] (G : SimpleGraph V) (v : V) :
    (openNeighborFinset G v : Set V) = G.neighborSet v := by ext w; simp

/-- The cardinality of `openNeighborFinset G v` equals `(G.neighborSet v).ncard`. -/
theorem card_openNeighborFinset_eq_ncard [Fintype V] (G : SimpleGraph V) (v : V) :
    (openNeighborFinset G v).card = (G.neighborSet v).ncard := by
  rw [← coe_openNeighborFinset, Set.ncard_coe_finset]

/-- The cardinality of `openNeighborFinset G v` equals the vertex degree `G.degree v`. -/
theorem card_openNeighborFinset_eq_degree [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    (openNeighborFinset G v).card = G.degree v := by
  rw [card_openNeighborFinset_eq_ncard, Set.ncard_eq_toFinset_card', Set.toFinset_card,
    G.card_neighborSet_eq_degree]

/-- If `u` is the unique neighbor of `v` in `G`, then `openNeighborFinset G v = {u}`. -/
theorem openNeighborFinset_eq_singleton_of_unique_adj [Fintype V] {G : SimpleGraph V} {v u : V}
    (hadj : G.Adj v u) (huniq : ∀ w, G.Adj v w → w = u) :
    openNeighborFinset G v = {u} := by
  ext w; simp only [mem_openNeighborFinset, Finset.mem_singleton]
  exact ⟨huniq w, fun h ↦ h ▸ hadj⟩

/-- The `Finset V` of vertices outside a set `s : Set V` on a finite vertex type `V`, providing an
automatic `Fintype` carrier for `deleteVerts G s` without `DecidableEq V`. -/
noncomputable def complFinset [Fintype V] (s : Set V) : Finset V := by
  classical exact Finset.univ.filter (· ∉ s)

@[simp, grind =]
theorem mem_complFinset [Fintype V] {s : Set V} {x : V} :
    x ∈ complFinset s ↔ x ∉ s := by classical simp [complFinset]

@[simp]
theorem coe_complFinset [Fintype V] (s : Set V) :
    (complFinset s : Set V) = sᶜ := by ext x; simp

/-- The vertex count of `complFinset s` is `Fintype.card V - s.ncard`. -/
theorem card_complFinset [Fintype V] (s : Set V) :
    Fintype.card (complFinset s) = Fintype.card V - s.ncard := by
  classical
  have hpart : (complFinset s).card + s.toFinset.card = Fintype.card V := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (· ∉ s)
    have h1 : Finset.univ.filter (· ∉ s) = complFinset s := by ext x; simp
    have h2 : Finset.univ.filter (fun x ↦ ¬ x ∉ s) = s.toFinset := by ext x; simp
    rw [h1, h2, Finset.card_univ] at h; exact h
  rw [Fintype.card_coe, Set.ncard_eq_toFinset_card']; omega

/-- Deleting a single vertex `v` leaves `Fintype.card V - 1` vertices in `complFinset {v}`. -/
theorem card_complFinset_singleton [Fintype V] (v : V) :
    Fintype.card (complFinset ({v} : Set V)) = Fintype.card V - 1 := by
  rw [card_complFinset, Set.ncard_singleton]

/-- Deleting two distinct vertices `u ≠ v` leaves `Fintype.card V - 2` vertices in
`complFinset {u, v}`. -/
theorem card_complFinset_pair [Fintype V] {u v : V} (huv : u ≠ v) :
    Fintype.card (complFinset ({u, v} : Set V)) = Fintype.card V - 2 := by
  rw [card_complFinset, Set.ncard_pair huv]

/-- The induced subgraph $G - s$ obtained by deleting all vertices in `s` together with their
incident edges. -/
noncomputable abbrev deleteVerts [Fintype V] (G : SimpleGraph V) (s : Set V) :
    SimpleGraph (complFinset s) :=
  G.comap (Function.Embedding.subtype (· ∈ complFinset s))

/-- Two vertices in `complFinset s` are adjacent in `deleteVerts G s` if and only if they are
adjacent in `G`. -/
@[grind =]
theorem deleteVerts_adj [Fintype V] {G : SimpleGraph V} {s : Set V} {x y : complFinset s} :
    (deleteVerts G s).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Canonical graph isomorphism between `deleteVerts G s` and `G.induce sᶜ`. -/
noncomputable def deleteVertsIsoInduceCompl [Fintype V] (G : SimpleGraph V) (s : Set V) :
    deleteVerts G s ≃g G.induce sᶜ where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ mem_complFinset
  map_rel_iff' := Iff.rfl

/-- Deleting `s₁` and then `{x | x.1 ∈ s₂}` from `G` is canonically isomorphic to deleting
`s₁ ∪ s₂`. -/
noncomputable def deleteVertsIterIso [Fintype V] (G : SimpleGraph V) (s₁ s₂ : Set V) :
    deleteVerts (deleteVerts G s₁) {x : complFinset s₁ | x.1 ∈ s₂} ≃g
      deleteVerts G (s₁ ∪ s₂) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, mem_complFinset.mpr fun h ↦ h.elim (mem_complFinset.mp x.1.2)
        (@mem_complFinset _ _ {y : complFinset s₁ | y.1 ∈ s₂} x.1 |>.mp x.2)⟩
      invFun := fun y ↦ ⟨⟨y.1, mem_complFinset.mpr fun h₁ ↦ mem_complFinset.mp y.2 (Or.inl h₁)⟩,
        mem_complFinset.mpr fun h₂ ↦ mem_complFinset.mp y.2 (Or.inr h₂)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

/-- Graph isomorphism between `deleteVerts G s₁` and `deleteVerts G s₂` when `s₁ = s₂`. -/
noncomputable def deleteVertsCongr [Fintype V] (G : SimpleGraph V) {s₁ s₂ : Set V}
    (hs : s₁ = s₂) : deleteVerts G s₁ ≃g deleteVerts G s₂ where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ by rw [mem_complFinset, mem_complFinset, hs]
  map_rel_iff' := Iff.rfl

end NeighborhoodsAndDeletion

/-! ### 2. $k$-Nearly Independent Vertex Subsets, $\sigma_k(G)$, and $Q(G)$ -/

section NearlyIndepDefs

variable {V W : Type*}

/-- A subset `s` of vertices of `G` is **$k$-nearly independent** if the subgraph `G.induce s`
induced by `s` has exactly `k` edges (`encard` avoids infinite-set junk values). -/
def IsNearlyIndepSet (G : SimpleGraph V) (k : ℕ) (s : Set V) : Prop :=
  (G.induce s).edgeSet.encard = k

theorem isNearlyIndepSet_def (G : SimpleGraph V) (k : ℕ) (s : Set V) :
    IsNearlyIndepSet G k s ↔ (G.induce s).edgeSet.encard = k := Iff.rfl

@[simp, grind =]
theorem isNearlyIndepSet_zero_iff {G : SimpleGraph V} {s : Set V} :
    IsNearlyIndepSet G 0 s ↔ G.IsIndepSet s := by
  rw [isNearlyIndepSet_def, Nat.cast_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h x hx y hy _ hadj ↦ h s((⟨x, hx⟩ : s), (⟨y, hy⟩ : s)) hadj, fun h e he ↦ ?_⟩
  induction e with | h a b => exact h a.2 b.2 (fun hab ↦ G.ne_of_adj he hab) he

theorem isNearlyIndepSet_one_iff {G : SimpleGraph V} {s : Set V} :
    IsNearlyIndepSet G 1 s ↔ ∃! e, e ∈ (G.induce s).edgeSet := by
  rw [isNearlyIndepSet_def, Nat.cast_one, Set.encard_eq_one]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e, by simp [he], fun y hy ↦ by simpa [he] using hy⟩,
    fun ⟨e, he, huniq⟩ ↦ ⟨e, Set.ext fun y ↦ ⟨huniq y, fun hy ↦ hy ▸ he⟩⟩⟩

/-- Explicit vertex-level characterization of `1`-nearly independent sets. -/
theorem isNearlyIndepSet_one_iff_exists_adj {G : SimpleGraph V} {s : Set V} :
    IsNearlyIndepSet G 1 s ↔
      ∃ u ∈ s, ∃ v ∈ s, G.Adj u v ∧
        ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → (s(x, y) : Sym2 V) = s(u, v) := by
  rw [isNearlyIndepSet_one_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he, huniq⟩; induction e with | h a b =>
    refine ⟨a.1, a.2, b.1, b.2, he, fun x hx y hy hadj ↦ ?_⟩
    exact congrArg (Sym2.map Subtype.val) (huniq (s((⟨x, hx⟩ : s), (⟨y, hy⟩ : s))) hadj)
  · rintro ⟨u, hu, v, hv, hadj, huniq⟩
    refine ⟨s((⟨u, hu⟩ : s), (⟨v, hv⟩ : s)), hadj, fun e he ↦ ?_⟩
    induction e with | h a b =>
    exact Sym2.map.injective Subtype.val_injective (huniq a.1 a.2 b.1 b.2 he)

/-- Any two adjacent vertices `{u, v}` form a `1`-nearly independent vertex set. -/
theorem isNearlyIndepSet_pair_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    IsNearlyIndepSet G 1 ({u, v} : Set V) := by
  rw [isNearlyIndepSet_one_iff_exists_adj]
  refine ⟨u, Or.inl rfl, v, Or.inr rfl, h, fun x hx y hy hadj ↦ ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    [exact False.elim (G.loopless.irrefl _ hadj); rfl; exact Sym2.eq_swap;
      exact False.elim (G.loopless.irrefl _ hadj)]

/-- Graph embeddings preserve and reflect `k`-nearly independent subsets via direct image. -/
theorem isNearlyIndepSet_image_embedding_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (k : ℕ) (s : Set V) :
    IsNearlyIndepSet H k (f '' s) ↔ IsNearlyIndepSet G k s := by
  rw [isNearlyIndepSet_def, isNearlyIndepSet_def]
  let iso : G.induce s ≃g H.induce (f '' s) :=
    { toEquiv := Equiv.Set.image f s f.injective, map_rel_iff' := f.map_rel_iff }
  rw [Set.encard_congr (SimpleGraph.Iso.mapEdgeSet iso)]

/-- Graph isomorphisms preserve `k`-nearly independent subsets. -/
theorem isNearlyIndepSet_image_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (s : Set V) :
    IsNearlyIndepSet H k (e '' s) ↔ IsNearlyIndepSet G k s :=
  isNearlyIndepSet_image_embedding_iff e.toEmbedding k s

/-- The `Finset` of all `k`-nearly independent vertex subsets of a finite graph `G`. -/
noncomputable def nearlyIndepFinsets [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Finset V) := by
  classical exact Finset.univ.filter fun S : Finset V ↦ IsNearlyIndepSet G k (S : Set V)

theorem nearlyIndepFinsets_def [Fintype V] (G : SimpleGraph V) (k : ℕ)
    [DecidablePred fun S : Finset V ↦ IsNearlyIndepSet G k (S : Set V)] :
    nearlyIndepFinsets G k =
      Finset.univ.filter fun S : Finset V ↦ IsNearlyIndepSet G k (S : Set V) := by
  ext S; classical simp [nearlyIndepFinsets]

@[simp, grind =] theorem mem_nearlyIndepFinsets [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset V} : S ∈ nearlyIndepFinsets G k ↔ IsNearlyIndepSet G k (S : Set V) := by
  classical simp [nearlyIndepFinsets]

@[simp] theorem nearlyIndepFinsets_zero [Fintype V] (G : SimpleGraph V) :
    nearlyIndepFinsets G 0 = G.indepFinsets := by ext S; simp

/-- The number $\sigma_k(G)$ of `k`-nearly independent vertex subsets of a finite graph `G`. -/
noncomputable def nearlyIndepCount [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (nearlyIndepFinsets G k).card

theorem nearlyIndepCount_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    nearlyIndepCount G k = (nearlyIndepFinsets G k).card := rfl

@[simp] theorem nearlyIndepCount_zero [Fintype V] (G : SimpleGraph V) :
    nearlyIndepCount G 0 = G.merrifieldSimmonsIndex := by
  rw [nearlyIndepCount_def, nearlyIndepFinsets_zero, G.merrifieldSimmonsIndex_def]

/-- The number of `k`-nearly independent subsets of `G` contained in `U : Finset V` equals
$\sigma_k$ of the subgraph of `G` induced on `U`. -/
theorem card_filter_nearlyIndepFinsets_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (U : Finset V) :
    ((nearlyIndepFinsets G k).filter fun S ↦ S ⊆ U).card =
      nearlyIndepCount (G.comap (Function.Embedding.subtype (· ∈ U))) k := by
  rw [nearlyIndepCount_def]
  let emb : G.comap (Function.Embedding.subtype (· ∈ U)) ↪g G :=
    { toEmbedding := Function.Embedding.subtype (· ∈ U), map_rel_iff' := Iff.rfl }
  refine Finset.card_bij (fun S _ ↦ Finset.univ.filter fun x : U ↦ x.1 ∈ S)
    (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) (fun T hT ↦ ?_)
  · rcases Finset.mem_filter.mp hS with ⟨hSk, hSU⟩
    rw [mem_nearlyIndepFinsets] at hSk ⊢; rw [← isNearlyIndepSet_image_embedding_iff emb k]
    have himg : (emb '' ((Finset.univ.filter fun x : U ↦ x.1 ∈ S : Finset U) : Set U)) =
        (S : Set V) := by
      ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Subtype.exists]
      exact ⟨by rintro ⟨x, _, hxS, rfl⟩; exact hxS, fun hv ↦ ⟨v, hSU hv, hv, rfl⟩⟩
    rwa [himg]
  · rcases Finset.mem_filter.mp hS₁ with ⟨_, hS₁U⟩; rcases Finset.mem_filter.mp hS₂ with ⟨_, hS₂U⟩
    ext v; by_cases hv : v ∈ U
    · simpa using Finset.ext_iff.mp heq ⟨v, hv⟩
    · exact iff_of_false (fun h ↦ hv (hS₁U h)) (fun h ↦ hv (hS₂U h))
  · rw [mem_nearlyIndepFinsets] at hT
    refine ⟨T.map (Function.Embedding.subtype (· ∈ U)), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_nearlyIndepFinsets, Finset.coe_map]
      exact (isNearlyIndepSet_image_embedding_iff emb k (T : Set U)).mpr hT
    · rintro v hv; rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.2
    · ext x; simp

/-- Graph isomorphisms preserve $\sigma_k(G)$ for every `k : ℕ`. -/
theorem nearlyIndepCount_congr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : nearlyIndepCount G k = nearlyIndepCount H k := by
  classical
  rw [nearlyIndepCount_def, nearlyIndepCount_def]
  refine Finset.card_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding)
    (fun S hS ↦ ?_) (fun _ _ _ _ heq ↦ Finset.map_injective e.toEquiv.toEmbedding heq)
    (fun T hT ↦ ?_)
  · rw [mem_nearlyIndepFinsets, Finset.coe_map, Equiv.coe_toEmbedding]
    exact (isNearlyIndepSet_image_iso_iff e k (S : Set V)).mpr (mem_nearlyIndepFinsets.mp hS)
  · refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [mem_nearlyIndepFinsets, Finset.coe_map, Equiv.coe_toEmbedding]
      exact (isNearlyIndepSet_image_iso_iff e.symm k (T : Set W)).mpr (mem_nearlyIndepFinsets.mp hT)
    · ext w; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨by rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩; simpa [e.apply_symm_apply] using hy,
        fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩

@[simp] theorem nearlyIndepCount_one_bot [Fintype V] :
    nearlyIndepCount (⊥ : SimpleGraph V) 1 = 0 := by
  rw [nearlyIndepCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro S hS
  rcases isNearlyIndepSet_one_iff_exists_adj.mp (mem_nearlyIndepFinsets.mp hS) with
    ⟨_, _, _, _, hadj, _⟩
  exact hadj

/-- Every edge of `G` yields a `2`-element `1`-nearly independent subset:
$|E(G)| \le \sigma_1(G)$. -/
theorem card_edgeSet_le_nearlyIndepCount_one [Fintype V] (G : SimpleGraph V) :
    Nat.card G.edgeSet ≤ nearlyIndepCount G 1 := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [Nat.card_eq_fintype_card, nearlyIndepCount_def, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun e : G.edgeSet ↦ Finset.univ.filter (· ∈ e.1))
    (fun ⟨e, he⟩ _ ↦ ?_) (fun _ _ _ _ heq ↦ Subtype.ext <| Sym2.ext fun x ↦ by
      simpa using Finset.ext_iff.mp heq x)
  rw [Finset.mem_coe, mem_nearlyIndepFinsets]; induction e with | h u v =>
  have hset : ((Finset.univ.filter (· ∈ s(u, v)) : Finset V) : Set V) = {u, v} := by ext x; simp
  exact hset ▸ isNearlyIndepSet_pair_of_adj he

/-- If $|E(G)| = \sigma_1(G)$, then every `1`-nearly independent subset of `G` has cardinality
`2`. -/
theorem card_eq_two_of_mem_nearlyIndepFinsets_of_card_edgeSet_eq [Fintype V]
    {G : SimpleGraph V} (heq : Nat.card G.edgeSet = nearlyIndepCount G 1) {S : Finset V}
    (hS : S ∈ nearlyIndepFinsets G 1) : S.card = 2 := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let f : G.edgeSet → Finset V := fun e ↦ Finset.univ.filter (· ∈ e.1)
  have hsub : Finset.univ.image f ⊆ nearlyIndepFinsets G 1 := by
    intro T hT; rcases Finset.mem_image.mp hT with ⟨⟨e, he⟩, _, rfl⟩
    rw [mem_nearlyIndepFinsets]; induction e with | h u v =>
    have hset : (f ⟨s(u, v), he⟩ : Set V) = {u, v} := by ext x; simp [f]
    exact hset ▸ isNearlyIndepSet_pair_of_adj he
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext <| Sym2.ext fun x ↦ by simpa [f] using Finset.ext_iff.mp h x
  have hcard_img : (Finset.univ.image f).card = (nearlyIndepFinsets G 1).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      heq, nearlyIndepCount_def]
  rw [← Finset.eq_of_subset_of_card_le hsub hcard_img.ge, Finset.mem_image] at hS
  rcases hS with ⟨⟨e, he⟩, _, rfl⟩; induction e with | h u v =>
  have hpair : f ⟨s(u, v), he⟩ = {u, v} := by ext x; simp [f]
  rw [hpair, Finset.card_pair (G.ne_of_adj he)]

/-- $\sigma_1(G) = 0$ if and only if $G$ is edgeless (`G = ⊥`). -/
theorem nearlyIndepCount_one_eq_zero_iff [Fintype V] {G : SimpleGraph V} :
    nearlyIndepCount G 1 = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ hbot ▸ nearlyIndepCount_one_bot⟩
  ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj; classical
  have hmem : ({u, v} : Finset V) ∈ nearlyIndepFinsets G 1 := by
    rw [mem_nearlyIndepFinsets, Finset.coe_pair]; exact isNearlyIndepSet_pair_of_adj hadj
  rw [nearlyIndepCount_def, Finset.card_eq_zero] at h0; exact Finset.notMem_empty _ (h0 ▸ hmem)

@[simp] theorem nearlyIndepCount_one_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    nearlyIndepCount G 1 = 0 := by
  rw [nearlyIndepCount_one_eq_zero_iff]; ext u v; simp [Subsingleton.elim u v]

/-- On an empty vertex type, $\sigma_1(G) = 0$. -/
theorem nearlyIndepCount_one_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    nearlyIndepCount G 1 = 0 := nearlyIndepCount_one_subsingleton G

@[simp] theorem nearlyIndepCount_one_top_fin_two :
    nearlyIndepCount (⊤ : SimpleGraph (Fin 2)) 1 = 1 := by
  have heq : nearlyIndepFinsets (⊤ : SimpleGraph (Fin 2)) 1 = {Finset.univ} := by
    ext S; simp only [mem_nearlyIndepFinsets, Finset.mem_singleton]; refine ⟨fun hS ↦ ?_, ?_⟩
    · rcases isNearlyIndepSet_one_iff_exists_adj.mp hS with ⟨u, hu, v, hv, hadj, _⟩
      ext x; simp only [Finset.mem_univ, iff_true]
      fin_cases u <;> fin_cases v <;> fin_cases x <;> simp_all
    · rintro rfl
      have huniv : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) = {0, 1} := by
        ext x; fin_cases x <;> simp
      rw [huniv]; exact isNearlyIndepSet_pair_of_adj (by simp)
  rw [nearlyIndepCount_def, heq, Finset.card_singleton]

/-- The ratio $Q(G) = \sigma_1(G) / \sigma_0(G)$ on a finite graph `G`. -/
noncomputable def nearlyIndepRatio [Fintype V] (G : SimpleGraph V) : ℝ :=
  (nearlyIndepCount G 1 : ℝ) / (G.merrifieldSimmonsIndex : ℝ)

theorem nearlyIndepRatio_def [Fintype V] (G : SimpleGraph V) :
    nearlyIndepRatio G = (nearlyIndepCount G 1 : ℝ) / (G.merrifieldSimmonsIndex : ℝ) := rfl

/-- Graph isomorphisms preserve the ratio $Q(G) = \sigma_1(G) / \sigma_0(G)$. -/
theorem nearlyIndepRatio_congr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : nearlyIndepRatio G = nearlyIndepRatio H := by
  rw [nearlyIndepRatio_def, nearlyIndepRatio_def, nearlyIndepCount_congr e 1,
    e.merrifieldSimmonsIndex_eq]

/-- The ratio $Q(G)$ is nonnegative for every finite graph `G`. -/
theorem nearlyIndepRatio_nonneg [Fintype V] (G : SimpleGraph V) :
    0 ≤ nearlyIndepRatio G := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

@[simp] theorem nearlyIndepRatio_bot [Fintype V] : nearlyIndepRatio (⊥ : SimpleGraph V) = 0 := by
  rw [nearlyIndepRatio_def, nearlyIndepCount_one_bot, Nat.cast_zero, zero_div]

/-- $Q(G) = 0$ if and only if $G$ is edgeless (`G = ⊥`). -/
theorem nearlyIndepRatio_eq_zero_iff [Fintype V] {G : SimpleGraph V} :
    nearlyIndepRatio G = 0 ↔ G = ⊥ := by
  have hpos : (0 : ℝ) < (G.merrifieldSimmonsIndex : ℝ) :=
    Nat.cast_pos.mpr G.one_le_merrifieldSimmonsIndex
  rw [nearlyIndepRatio_def, div_eq_zero_iff, or_iff_left hpos.ne', Nat.cast_eq_zero,
    nearlyIndepCount_one_eq_zero_iff]

@[simp] theorem nearlyIndepRatio_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    nearlyIndepRatio G = 0 := by
  rw [nearlyIndepRatio_def, nearlyIndepCount_one_subsingleton, Nat.cast_zero, zero_div]

/-- On an empty vertex type, $Q(G) = 0$. -/
theorem nearlyIndepRatio_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    nearlyIndepRatio G = 0 := nearlyIndepRatio_subsingleton G

@[simp] theorem nearlyIndepRatio_top_fin_two :
    nearlyIndepRatio (⊤ : SimpleGraph (Fin 2)) = 1 / 3 := by
  rw [nearlyIndepRatio_def, nearlyIndepCount_one_top_fin_two,
    PaperLib.SimpleGraph.merrifieldSimmonsIndex_top, Fintype.card_fin]; norm_num

/-! #### Monotonicity and upper bounds for $\sigma_0$ -/

/-- Any graph embedding $G \hookrightarrow_g H$ induces an injection on independent vertex subsets,
yielding $\sigma_0(G) \le \sigma_0(H)$. -/
theorem merrifieldSimmonsIndex_le_of_embedding [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) :
    G.merrifieldSimmonsIndex ≤ H.merrifieldSimmonsIndex := by
  classical
  rw [G.merrifieldSimmonsIndex_def, H.merrifieldSimmonsIndex_def]
  refine Finset.card_le_card_of_injOn (fun I ↦ I.map f.toEmbedding)
    (fun I hI ↦ ?_) (fun _ _ _ _ heq ↦ Finset.map_injective f.toEmbedding heq)
  have hIG := (G.mem_indepFinsets I).mp (Finset.mem_coe.mp hI)
  rw [Finset.mem_coe, H.mem_indepFinsets, ← isNearlyIndepSet_zero_iff, Finset.coe_map]
  exact (isNearlyIndepSet_image_embedding_iff f 0 (I : Set V)).mpr
    (isNearlyIndepSet_zero_iff.mpr hIG)

/-- Induced-subgraph monotonicity of the Merrifield–Simmons index: if `s ⊆ t`, then
$\sigma_0(G[s]) \le \sigma_0(G[t])$. -/
theorem merrifieldSimmonsIndex_induce_mono (G : SimpleGraph V) {s t : Set V} [Fintype s]
    [Fintype t] (hst : s ⊆ t) :
    (G.induce s).merrifieldSimmonsIndex ≤ (G.induce t).merrifieldSimmonsIndex :=
  merrifieldSimmonsIndex_le_of_embedding
    { toEmbedding := ⟨fun x ↦ ⟨x.1, hst x.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : t → V) h)⟩, map_rel_iff' := Iff.rfl }

/-- Deleting more vertices decreases or preserves $\sigma_0$: if `s ⊆ t`, then
$\sigma_0(G - t) \le \sigma_0(G - s)$. -/
theorem merrifieldSimmonsIndex_deleteVerts_anti [Fintype V] (G : SimpleGraph V) {s t : Set V}
    (hst : s ⊆ t) :
    (deleteVerts G t).merrifieldSimmonsIndex ≤ (deleteVerts G s).merrifieldSimmonsIndex :=
  merrifieldSimmonsIndex_le_of_embedding
    { toEmbedding := ⟨fun x ↦ ⟨x.1, mem_complFinset.mpr fun hs ↦ mem_complFinset.mp x.2 (hst hs)⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : complFinset s → V) h)⟩,
      map_rel_iff' := Iff.rfl }

/-- Adding edges cannot increase the number of independent sets: if `G₁ ≤ G₂`, then
$\sigma_0(G₂) \le \sigma_0(G₁)$. -/
theorem merrifieldSimmonsIndex_anti [Fintype V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₂.merrifieldSimmonsIndex ≤ G₁.merrifieldSimmonsIndex := by
  rw [G₁.merrifieldSimmonsIndex_def, G₂.merrifieldSimmonsIndex_def]
  exact Finset.card_le_card fun I hI ↦ (G₁.mem_indepFinsets I).mpr fun _ hx _ hy hne hadj ↦
    (G₂.mem_indepFinsets I).mp hI hx hy hne (h hadj)

/-- Strictly adding at least one edge strictly decreases $\sigma_0$: if `G₁ < G₂`, then
$\sigma_0(G₂) < \sigma_0(G₁)$. -/
theorem merrifieldSimmonsIndex_strictAnti [Fintype V] {G₁ G₂ : SimpleGraph V} (h : G₁ < G₂) :
    G₂.merrifieldSimmonsIndex < G₁.merrifieldSimmonsIndex := by
  classical
  rw [G₁.merrifieldSimmonsIndex_def, G₂.merrifieldSimmonsIndex_def]
  have hsub : G₂.indepFinsets ⊆ G₁.indepFinsets := fun I hI ↦
    (G₁.mem_indepFinsets I).mpr fun _ hx _ hy hne hadj ↦
      (G₂.mem_indepFinsets I).mp hI hx hy hne (h.le hadj)
  have hex : ∃ u v : V, G₂.Adj u v ∧ ¬ G₁.Adj u v := by
    by_contra hno; push Not at hno; exact h.not_ge fun u v hadj ↦ hno u v hadj
  rcases hex with ⟨u, v, hadj₂, hnadj₁⟩
  refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
  have hmem₁ : ({u, v} : Finset V) ∈ G₁.indepFinsets := by
    rw [G₁.mem_indepFinsets, Finset.coe_pair]
    rintro x (rfl | rfl) y (rfl | rfl) hne hadj <;>
      [exact hne rfl; exact hnadj₁ hadj; exact hnadj₁ hadj.symm; exact hne rfl]
  have hmem₂ : ({u, v} : Finset V) ∉ G₂.indepFinsets := fun hind ↦
    (G₂.mem_indepFinsets _).mp hind (by simp) (by simp) (G₂.ne_of_adj hadj₂) hadj₂
  exact hmem₂ (heq ▸ hmem₁)

/-- Every graph on `V` has at most $2^{|V|}$ independent sets. -/
theorem merrifieldSimmonsIndex_le_two_pow_card [Fintype V] (G : SimpleGraph V) :
    G.merrifieldSimmonsIndex ≤ 2 ^ Fintype.card V := by
  rw [← PaperLib.SimpleGraph.merrifieldSimmonsIndex_bot (V := V)]
  exact merrifieldSimmonsIndex_anti bot_le

/-- $\sigma_0(G) = 2^{|V|}$ if and only if $G$ is edgeless (`G = ⊥`). -/
theorem merrifieldSimmonsIndex_eq_two_pow_card_iff [Fintype V] {G : SimpleGraph V} :
    G.merrifieldSimmonsIndex = 2 ^ Fintype.card V ↔ G = ⊥ := by
  refine ⟨fun heq ↦ ?_, fun hbot ↦ hbot ▸ PaperLib.SimpleGraph.merrifieldSimmonsIndex_bot⟩
  by_contra hne
  have hstrict := merrifieldSimmonsIndex_strictAnti (bot_lt_iff_ne_bot.mpr hne)
  rw [PaperLib.SimpleGraph.merrifieldSimmonsIndex_bot, heq] at hstrict; exact lt_irrefl _ hstrict

end NearlyIndepDefs

/-! ### 3. Model Star Graph $S_n$ and Closed Forms -/

section StarGraph

variable {V : Type*}

/-- The model star graph $S_n$ on `Fin n` centered at vertex `0` (empty when `n = 0`). -/
def finStarGraph (n : ℕ) : SimpleGraph (Fin n) := .fromRel fun v _ ↦ v.1 = 0

theorem finStarGraph_def (n : ℕ) :
    finStarGraph n = .fromRel fun v _ ↦ v.1 = 0 := rfl

@[simp, grind =]
theorem finStarGraph_adj {n : ℕ} {x y : Fin n} :
    (finStarGraph n).Adj x y ↔ x ≠ y ∧ (x.1 = 0 ∨ y.1 = 0) := by
  simp only [finStarGraph_def, SimpleGraph.fromRel_adj, ne_eq]

/-- On `Fin (m + 1)`, `finStarGraph (m + 1)` coincides with `SimpleGraph.starGraph 0`. -/
@[simp]
theorem finStarGraph_succ (m : ℕ) :
    finStarGraph (m + 1) = SimpleGraph.starGraph (0 : Fin (m + 1)) := by
  ext x y; simp only [finStarGraph_adj, SimpleGraph.starGraph_adj, Fin.ext_iff, Fin.val_zero]

/-- The model star graph `finStarGraph n` is connected whenever `1 ≤ n`. -/
theorem connected_finStarGraph {n : ℕ} (hn : 1 ≤ n) :
    (finStarGraph n).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [finStarGraph_succ]; exact SimpleGraph.connected_starGraph 0

/-- The model star graph `finStarGraph n` is a tree whenever `1 ≤ n`. -/
theorem isTree_finStarGraph {n : ℕ} (hn : 1 ≤ n) :
    (finStarGraph n).IsTree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [finStarGraph_succ]; exact SimpleGraph.isTree_starGraph 0

/-- A graph `G` on a nonempty finite vertex set `V` is isomorphic to $S_{|V|}$ if and only if
`G = SimpleGraph.starGraph r` for some center vertex `r : V`. -/
theorem nonempty_iso_finStarGraph_iff [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    Nonempty (G ≃g finStarGraph (Fintype.card V)) ↔ ∃ r : V, G = SimpleGraph.starGraph r := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := V))
  let isoFin : finStarGraph (Fintype.card V) ≃g SimpleGraph.starGraph (0 : Fin (m + 1)) :=
    { toEquiv := finCongr hm
      map_rel_iff' := fun {x y} ↦ by
        simp only [SimpleGraph.starGraph_adj, finStarGraph_adj, ne_eq, Fin.ext_iff, finCongr_apply,
          Fin.val_cast, Fin.val_zero] }
  refine ⟨?_, ?_⟩
  · rintro ⟨e⟩
    let e' : G ≃g SimpleGraph.starGraph (0 : Fin (m + 1)) := e.trans isoFin
    refine ⟨e'.symm 0, ?_⟩; ext x y
    rw [← e'.map_rel_iff, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨hne, hx | hy⟩
      · exact ⟨fun hxy ↦ hne (congrArg e' hxy), Or.inl (e'.symm_apply_eq.mpr hx.symm).symm⟩
      · exact ⟨fun hxy ↦ hne (congrArg e' hxy), Or.inr (e'.symm_apply_eq.mpr hy.symm).symm⟩
    · rintro ⟨hne, rfl | rfl⟩
      · exact ⟨fun hxy ↦ hne (e'.injective hxy), Or.inl (e'.apply_symm_apply 0)⟩
      · exact ⟨fun hxy ↦ hne (e'.injective hxy), Or.inr (e'.apply_symm_apply 0)⟩
  · rintro ⟨r, rfl⟩
    let e₀ : V ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
    let eqv : V ≃ Fin (m + 1) := e₀.trans (Equiv.swap (e₀ r) 0)
    have hr0 : eqv r = 0 := by simp [eqv]
    let iso₀ : SimpleGraph.starGraph r ≃g SimpleGraph.starGraph (0 : Fin (m + 1)) :=
      { toEquiv := eqv
        map_rel_iff' := fun {x y} ↦ by
          simp only [SimpleGraph.starGraph_adj, eqv.injective.ne_iff]
          rw [← hr0, eqv.injective.eq_iff, eqv.injective.eq_iff] }
    exact ⟨iso₀.trans isoFin.symm⟩

/-- Closed form $\sigma_1(\mathrm{starGraph}(r)) = |V| - 1$. -/
theorem nearlyIndepCount_one_starGraph [Fintype V] (r : V) :
    nearlyIndepCount (SimpleGraph.starGraph r) 1 = Fintype.card V - 1 := by
  classical
  rw [nearlyIndepCount_def, ← card_complFinset_singleton r, Fintype.card_coe]
  refine (Finset.card_bij (fun u _ ↦ ({r, u} : Finset V))
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ _ heq ↦ ?_) (fun S hS ↦ ?_)).symm
  · have hne : u ≠ r := by simpa using mem_complFinset.mp hu
    rw [mem_nearlyIndepFinsets, Finset.coe_pair]
    exact isNearlyIndepSet_pair_of_adj (SimpleGraph.starGraph_center_adj hne.symm)
  · have hne₁ : u₁ ≠ r := by simpa using mem_complFinset.mp hu₁
    have hmem : u₁ ∈ ({r, u₂} : Finset V) := heq ▸ Finset.mem_insert_of_mem (by simp)
    rcases Finset.mem_insert.mp hmem with rfl | h <;>
      [exact False.elim (hne₁ rfl); exact Finset.mem_singleton.mp h]
  · rcases isNearlyIndepSet_one_iff_exists_adj.mp (mem_nearlyIndepFinsets.mp hS) with
      ⟨a, ha, b, hb, hadj, huniq⟩
    rcases SimpleGraph.starGraph_adj.mp hadj with ⟨hab, ha_eq | hb_eq⟩
    · subst ha_eq; refine ⟨b, mem_complFinset.mpr (by simpa using hab.symm), ?_⟩
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨by rintro (rfl | rfl) <;> assumption, fun hw ↦ ?_⟩
      by_cases hwr : w = a
      · exact Or.inl hwr
      · rcases Sym2.eq_iff.mp (huniq a ha w hw (SimpleGraph.starGraph_center_adj (Ne.symm hwr)))
          with ⟨-, hwb⟩ | ⟨hab', -⟩ <;> [exact Or.inr hwb; exact False.elim (hab hab')]
    · subst hb_eq; refine ⟨a, mem_complFinset.mpr (by simpa using hab), ?_⟩
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨by rintro (rfl | rfl) <;> assumption, fun hw ↦ ?_⟩
      by_cases hwr : w = b
      · exact Or.inl hwr
      · rcases Sym2.eq_iff.mp (huniq b hb w hw (SimpleGraph.starGraph_center_adj (Ne.symm hwr)))
          with ⟨hba, -⟩ | ⟨-, hwa⟩ <;> [exact False.elim (hab hba.symm); exact Or.inr hwa]

/-- Closed form $\sigma_0(\mathrm{starGraph}(r)) = 2^{|V| - 1} + 1$. -/
theorem merrifieldSimmonsIndex_starGraph [Fintype V] (r : V) :
    (SimpleGraph.starGraph r).merrifieldSimmonsIndex = 2 ^ (Fintype.card V - 1) + 1 := by
  classical
  rw [(SimpleGraph.starGraph r).merrifieldSimmonsIndex_def]
  let A := (SimpleGraph.starGraph r).indepFinsets.filter (r ∈ ·)
  let B := (SimpleGraph.starGraph r).indepFinsets.filter (r ∉ ·)
  have hpart : A.card + B.card = (SimpleGraph.starGraph r).indepFinsets.card :=
    Finset.card_filter_add_card_filter_not (r ∈ ·)
  have hA : A = {{r}} := by
    ext I; simp only [A, Finset.mem_filter, SimpleGraph.mem_indepFinsets, Finset.mem_singleton]
    refine ⟨fun ⟨hI, hrI⟩ ↦ ?_, ?_⟩
    · ext w; simp only [Finset.mem_singleton]
      exact ⟨fun hwI ↦ by_contra fun hne ↦
        hI hrI hwI (Ne.symm hne) (SimpleGraph.starGraph_center_adj (Ne.symm hne)),
        fun hwr ↦ hwr ▸ hrI⟩
    · rintro rfl; refine ⟨?_, Finset.mem_singleton_self r⟩
      rw [Finset.coe_singleton]; exact fun _ hx _ hy hne _ ↦ hne (hx.trans hy.symm)
  have hB : B = (complFinset ({r} : Set V)).powerset := by
    ext I; simp only [B, Finset.mem_filter, SimpleGraph.mem_indepFinsets, Finset.mem_powerset]
    refine ⟨fun ⟨_, hrI⟩ w hwI ↦ mem_complFinset.mpr fun hwr ↦
      hrI (Set.mem_singleton_iff.mp hwr ▸ hwI), fun hsub ↦ ⟨fun x hx y hy _ hadj ↦ ?_, fun hrI ↦
      mem_complFinset.mp (hsub hrI) rfl⟩⟩
    rcases (SimpleGraph.starGraph_adj.mp hadj).2 with rfl | rfl <;>
      [exact mem_complFinset.mp (hsub hx) rfl; exact mem_complFinset.mp (hsub hy) rfl]
  rw [← hpart, hA, hB, Finset.card_singleton, Finset.card_powerset, ← Fintype.card_coe,
    card_complFinset_singleton, add_comm]

/-- Closed form $Q(\mathrm{starGraph}(r)) = (|V| - 1) / (2^{|V| - 1} + 1)$. -/
theorem nearlyIndepRatio_starGraph [Fintype V] (r : V) :
    nearlyIndepRatio (SimpleGraph.starGraph r) =
      ((Fintype.card V - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (Fintype.card V - 1) + 1) := by
  rw [nearlyIndepRatio_def, nearlyIndepCount_one_starGraph, merrifieldSimmonsIndex_starGraph]
  push_cast; rfl

/-- Closed form $\sigma_1(S_n) = n - 1$ for every `n : ℕ`. -/
@[simp]
theorem nearlyIndepCount_one_finStarGraph (n : ℕ) :
    nearlyIndepCount (finStarGraph n) 1 = n - 1 := by
  rcases n with _ | m
  · exact nearlyIndepCount_one_isEmpty (finStarGraph 0)
  · rw [finStarGraph_succ, nearlyIndepCount_one_starGraph, Fintype.card_fin]

/-- Closed form $\sigma_0(S_n) = 2^{n - 1} + 1$ for `1 ≤ n`. -/
theorem merrifieldSimmonsIndex_finStarGraph {n : ℕ} (hn : 1 ≤ n) :
    (finStarGraph n).merrifieldSimmonsIndex = 2 ^ (n - 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [finStarGraph_succ, merrifieldSimmonsIndex_starGraph, Fintype.card_fin]

/-- Closed form $Q(S_n) = (n - 1) / (2^{n - 1} + 1)$ for `1 ≤ n`. -/
theorem nearlyIndepRatio_finStarGraph {n : ℕ} (hn : 1 ≤ n) :
    nearlyIndepRatio (finStarGraph n) = ((n : ℝ) - 1) / ((2 : ℝ) ^ (n - 1) + 1) := by
  rw [nearlyIndepRatio_def, nearlyIndepCount_one_finStarGraph,
    merrifieldSimmonsIndex_finStarGraph hn, Nat.cast_sub hn]
  push_cast; rfl

end StarGraph

end Papers.arxiv_2604_11813
