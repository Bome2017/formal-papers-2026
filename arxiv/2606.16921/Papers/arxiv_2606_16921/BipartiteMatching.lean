module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching

import TauCeti.Combinatorics.Hall.Deficiency

/-!
# Matchings in Bipartite Graphs: Ore's Deficiency and Mendelsohn–Dulmage Theorems

This module formalizes Subsection 2.3 ("Matchings in bipartite graphs") of Eli Berger and Ron
Holzman, *A sharp bound on the integrality gap in the $3$-set cover problem*
(`arXiv:2606.16921v1`), on canonical `SimpleGraph` carriers (`SimpleGraph.IsBipartiteWith` and
`SimpleGraph.Subgraph.IsMatching`):

1. **Sum-bipartite graphs and vertex-subset matchability**:
   the canonical bipartite graph `Papers.arxiv_2606_16921.SimpleGraph.ofBipartiteAdj R` on
   `α ⊕ β` associated to a binary relation `R : α → β → Prop`, the matchability predicate
   `Papers.arxiv_2606_16921.SimpleGraph.IsMatchable G U` via `SimpleGraph.Subgraph.IsMatching`,
   monotonicity properties, and characterizations of matchable subsets of either side of
   `G.IsBipartiteWith X Y` via injective partner maps.
2. **Bipartite neighborhoods and Ore deficiency**:
   the neighborhood finset `Papers.arxiv_2606_16921.SimpleGraph.bipartiteNeighbors G Y S` of `S`
   inside `Y` and the deficiency
   `Papers.arxiv_2606_16921.SimpleGraph.bipartiteDeficiency G X Y = max_{S ⊆ X} (|S| - |N_Y(S)|)`.
3. **Ore's deficiency theorem and Hall's criterion**:
   existence of a matchable subset `X' ⊆ X` of size `|X| - bipartiteDeficiency G X Y` (and
   optimality of this bound), sub-side deficiency bounds for `H_sub ⊆ X`, and Hall's matchability
   criterion.
4. **Mendelsohn–Dulmage theorem**:
   for a finite graph `G` with `G.IsBipartiteWith X Y`, if `X' ⊆ X` and `Y' ⊆ Y` are each
   matchable in `G`, then `X' ∪ Y'` is matchable in `G`, together with the right-saturating
   bijection specialization on `Papers.arxiv_2606_16921.SimpleGraph.ofBipartiteAdj R`.

## Main declarations

* **Sum-bipartite constructor and matchability**:
  `Papers.arxiv_2606_16921.SimpleGraph.ofBipartiteAdj`,
  `Papers.arxiv_2606_16921.SimpleGraph.ofBipartiteAdj_adj_inl_inr`,
  `Papers.arxiv_2606_16921.SimpleGraph.ofBipartiteAdj_adj_inr_inl`,
  `Papers.arxiv_2606_16921.SimpleGraph.not_ofBipartiteAdj_adj_inl_inl`,
  `Papers.arxiv_2606_16921.SimpleGraph.not_ofBipartiteAdj_adj_inr_inr`,
  `Papers.arxiv_2606_16921.SimpleGraph.ofBipartiteAdj_adj`,
  `Papers.arxiv_2606_16921.SimpleGraph.isBipartiteWith_ofBipartiteAdj`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsMatchable`,
  `Papers.arxiv_2606_16921.SimpleGraph.isMatchable_def`,
  `Papers.arxiv_2606_16921.SimpleGraph.isMatchable_iff`,
  `Papers.arxiv_2606_16921.SimpleGraph.isMatchable_empty`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsMatchable.mono`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsMatchable.of_le`,
  `Papers.arxiv_2606_16921.SimpleGraph.isMatchable_of_injective`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsBipartiteWith.isMatchable_iff_exists_injective`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsBipartiteWith.isMatchable_iff_exists_injective_right`.
* **Bipartite neighborhood and Ore deficiency**:
  `Papers.arxiv_2606_16921.SimpleGraph.bipartiteNeighbors`,
  `Papers.arxiv_2606_16921.SimpleGraph.bipartiteNeighbors_def`,
  `Papers.arxiv_2606_16921.SimpleGraph.mem_bipartiteNeighbors`,
  `Papers.arxiv_2606_16921.SimpleGraph.bipartiteNeighbors_empty`,
  `Papers.arxiv_2606_16921.SimpleGraph.bipartiteNeighbors_subset`,
  `Papers.arxiv_2606_16921.SimpleGraph.bipartiteNeighbors_mono`,
  `Papers.arxiv_2606_16921.SimpleGraph.bipartiteNeighbors_ofBipartiteAdj`,
  `Papers.arxiv_2606_16921.SimpleGraph.bipartiteDeficiency`,
  `Papers.arxiv_2606_16921.SimpleGraph.bipartiteDeficiency_def`,
  `Papers.arxiv_2606_16921.SimpleGraph.card_sub_bipartiteNeighbors_le_bipartiteDeficiency`,
  `Papers.arxiv_2606_16921.SimpleGraph.bipartiteDeficiency_le_iff`,
  `Papers.arxiv_2606_16921.SimpleGraph.bipartiteDeficiency_le_card`,
  `Papers.arxiv_2606_16921.SimpleGraph.bipartiteDeficiency_eq_zero_iff`.
* **Ore's deficiency theorem and Hall's criterion** (in `Papers.arxiv_2606_16921.SimpleGraph`):
  `exists_isMatchable_subset_card_eq_sub_bipartiteDeficiency_of_disjoint`,
  `exists_isMatchable_subset_card_eq_sub_bipartiteDeficiency`,
  `IsBipartiteWith.card_le_sub_bipartiteDeficiency_of_isMatchable`,
  `IsBipartiteWith.exists_isMatchable_subset_of_forall_card_le_add`,
  `IsBipartiteWith.isMatchable_iff_bipartiteDeficiency_eq_zero`,
  `IsBipartiteWith.isMatchable_iff_forall_card_le_bipartiteNeighbors`.
* **Mendelsohn–Dulmage theorem and sum-bipartite specializations**
  (in `Papers.arxiv_2606_16921.SimpleGraph`):
  `isMatchable_union_of_isBipartiteWith`,
  `isMatchable_range_inr_ofBipartiteAdj_iff`,
  `isMatchable_image_inl_ofBipartiteAdj_iff`,
  `exists_isMatchable_subset_ofBipartiteAdj_of_forall_card_le_add`,
  `exists_finset_card_eq_and_equiv_of_isMatchable_ofBipartiteAdj`.

## Source correspondence

Corresponds to Subsection 2.3 of `3_cover.tex`
(`arXiv:2606.16921v1`), inside `Papers.arxiv_2606_16921.SimpleGraph`:
* Matchable vertex sets, bipartite neighborhoods $N(S)$, deficiency $\mathrm{def}_X(G)$, and Hall's
  theorem: `IsMatchable`, `bipartiteNeighbors`, `bipartiteDeficiency`,
  `IsBipartiteWith.isMatchable_iff_forall_card_le_bipartiteNeighbors`.
* `\label{thm:DEF}` (Ore's deficiency theorem):
  `exists_isMatchable_subset_card_eq_sub_bipartiteDeficiency`,
  `IsBipartiteWith.exists_isMatchable_subset_of_forall_card_le_add`,
  `exists_isMatchable_subset_ofBipartiteAdj_of_forall_card_le_add`.
* `\label{thm:MD}` (Mendelsohn–Dulmage theorem):
  `isMatchable_union_of_isBipartiteWith`,
  `exists_finset_card_eq_and_equiv_of_isMatchable_ofBipartiteAdj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16921

namespace SimpleGraph

open Finset Function _root_.SimpleGraph

/-! ### 1. Sum-Bipartite Constructor and Matchability -/

section BipartiteAndMatchable

variable {V α β : Type*}

/-- Canonical bipartite simple graph on `α ⊕ β` induced by a binary relation `R : α → β → Prop`:
`Sum.inl a` and `Sum.inr b` are adjacent if and only if `R a b`, with no edges within either
side. -/
def ofBipartiteAdj (R : α → β → Prop) : SimpleGraph (α ⊕ β) where
  Adj
    | .inl a, .inr b => R a b
    | .inr b, .inl a => R a b
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by rintro (a₁ | b₁) (a₂ | b₂) h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

@[simp, grind =] theorem ofBipartiteAdj_adj_inl_inr (R : α → β → Prop) (a : α) (b : β) :
    (ofBipartiteAdj R).Adj (.inl a) (.inr b) ↔ R a b := Iff.rfl

@[simp, grind =] theorem ofBipartiteAdj_adj_inr_inl (R : α → β → Prop) (b : β) (a : α) :
    (ofBipartiteAdj R).Adj (.inr b) (.inl a) ↔ R a b := Iff.rfl

@[simp] theorem not_ofBipartiteAdj_adj_inl_inl (R : α → β → Prop) (a₁ a₂ : α) :
    ¬ (ofBipartiteAdj R).Adj (.inl a₁) (.inl a₂) := id

@[simp] theorem not_ofBipartiteAdj_adj_inr_inr (R : α → β → Prop) (b₁ b₂ : β) :
    ¬ (ofBipartiteAdj R).Adj (.inr b₁) (.inr b₂) := id

/-- Characterization of adjacency in `ofBipartiteAdj R` for arbitrary vertices of `α ⊕ β`. -/
theorem ofBipartiteAdj_adj (R : α → β → Prop) (u v : α ⊕ β) :
    (ofBipartiteAdj R).Adj u v ↔
      (∃ a b, u = .inl a ∧ v = .inr b ∧ R a b) ∨
        (∃ a b, u = .inr b ∧ v = .inl a ∧ R a b) := by
  rcases u with a | b <;> rcases v with a' | b' <;> simp

/-- The graph `ofBipartiteAdj R` is bipartite with parts `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_ofBipartiteAdj (R : α → β → Prop) :
    (ofBipartiteAdj R).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb)
  mem_of_adj := by
    rintro (a | b) (a' | b') h
    · exact h.elim
    · exact Or.inl ⟨⟨a, rfl⟩, ⟨b', rfl⟩⟩
    · exact Or.inr ⟨⟨b, rfl⟩, ⟨a', rfl⟩⟩
    · exact h.elim

/-- A vertex set `U : Set V` is matchable in a simple graph `G` if there exists a matching
subgraph `M : G.Subgraph` whose vertex set contains `U`. -/
def IsMatchable (G : SimpleGraph V) (U : Set V) : Prop :=
  ∃ M : G.Subgraph, M.IsMatching ∧ U ⊆ M.verts

theorem isMatchable_def (G : SimpleGraph V) (U : Set V) :
    IsMatchable G U = (∃ M : G.Subgraph, M.IsMatching ∧ U ⊆ M.verts) := by rfl

@[grind =] theorem isMatchable_iff (G : SimpleGraph V) (U : Set V) :
    IsMatchable G U ↔ ∃ M : G.Subgraph, M.IsMatching ∧ U ⊆ M.verts := Iff.rfl

@[simp] theorem isMatchable_empty (G : SimpleGraph V) : IsMatchable G ∅ :=
  ⟨⊥, fun _ hv ↦ hv.elim, Set.empty_subset _⟩

/-- Any subset of a matchable vertex set is matchable in the same graph. -/
theorem IsMatchable.mono {G : SimpleGraph V} {U₁ U₂ : Set V}
    (h : IsMatchable G U₂) (hsub : U₁ ⊆ U₂) : IsMatchable G U₁ :=
  let ⟨M, hM, hU₂⟩ := h; ⟨M, hM, hsub.trans hU₂⟩

/-- Matchability is monotone with respect to subgraph inclusion `G ≤ G'`. -/
theorem IsMatchable.of_le {G G' : SimpleGraph V} {U : Set V}
    (h : IsMatchable G U) (hle : G ≤ G') : IsMatchable G' U := by
  obtain ⟨M, hM, hU⟩ := h
  exact ⟨M.map (Hom.ofLE hle), hM.map_ofLE hle, by simpa using hU⟩

/-- An injective partner map from `U` into a disjoint vertex set `Y` along edges of `G` witnesses
that `U` is matchable in `G`. -/
theorem isMatchable_of_injective {G : SimpleGraph V} {U Y : Set V} (hdisj : Disjoint U Y)
    (f : U → Y) (hf : Injective f) (hadj : ∀ u : U, G.Adj u.1 (f u).1) :
    IsMatchable G U := by
  let g : U → V := Subtype.val ∘ f
  have hg : Injective g := Subtype.val_injective.comp hf
  have hrange_sub : Set.range g ⊆ Y := by
    rintro _ ⟨u, rfl⟩
    exact (f u).2
  have hdisj' : Disjoint U (Set.range g) := hdisj.mono_right hrange_sub
  let e : U ≃ Set.range g := Equiv.ofInjective g hg
  obtain ⟨M, hverts, hM⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hdisj' e
    (fun u ↦ by simpa [e, g] using hadj u)
  exact ⟨M, hM, fun u hu ↦ hverts ▸ Or.inl hu⟩

/-- In a bipartite graph `G` with parts `X` and `Y`, a subset `U ⊆ X` is matchable if and only if
there exists an injective partner map `f : U → Y` with `G.Adj u (f u)` for every `u : U`. -/
theorem IsBipartiteWith.isMatchable_iff_exists_injective {G : SimpleGraph V} {X Y U : Set V}
    (hG : G.IsBipartiteWith X Y) (hU : U ⊆ X) :
    IsMatchable G U ↔ ∃ f : U → Y, Injective f ∧ ∀ u : U, G.Adj u.1 (f u).1 := by
  constructor
  · rintro ⟨M, hM, hUM⟩
    have hex : ∀ u : U, ∃! w, M.Adj u.1 w := fun u ↦ hM (hUM u.2)
    let f : U → Y := fun u ↦
      ⟨(hex u).choose, hG.mem_of_mem_adj (hU u.2) (hex u).choose_spec.1.adj_sub⟩
    refine ⟨f, fun u₁ u₂ hfeq ↦ Subtype.ext ?_, fun u ↦ (hex u).choose_spec.1.adj_sub⟩
    have h₁ : M.Adj u₁.1 (f u₁).1 := (hex u₁).choose_spec.1
    have h₂ : M.Adj u₂.1 (f u₁).1 := by
      have : (f u₂).1 = (f u₁).1 := congrArg Subtype.val hfeq.symm
      exact this ▸ (hex u₂).choose_spec.1
    exact hM.eq_of_adj_right h₁ h₂
  · rintro ⟨f, hf, hadj⟩
    exact isMatchable_of_injective (hG.disjoint.mono_left hU) f hf hadj

/-- Symmetric right-side partner characterization: under `G.IsBipartiteWith X Y`, a subset
`W ⊆ Y` is matchable if and only if there exists an injective map `g : W → X` with
`G.Adj (g w) w` for every `w : W`. -/
theorem IsBipartiteWith.isMatchable_iff_exists_injective_right {G : SimpleGraph V} {X Y W : Set V}
    (hG : G.IsBipartiteWith X Y) (hW : W ⊆ Y) :
    IsMatchable G W ↔ ∃ g : W → X, Injective g ∧ ∀ w : W, G.Adj (g w).1 w.1 := by
  rw [IsBipartiteWith.isMatchable_iff_exists_injective hG.symm hW]
  exact ⟨fun ⟨g, hg, hadj⟩ ↦ ⟨g, hg, fun w ↦ (hadj w).symm⟩,
    fun ⟨g, hg, hadj⟩ ↦ ⟨g, hg, fun w ↦ (hadj w).symm⟩⟩

end BipartiteAndMatchable

/-! ### 2. Bipartite Neighborhood and Ore Deficiency -/

section Deficiency

variable {V α β : Type*}

/-- The neighborhood of a vertex finset `S` inside a target finset `Y` in a simple graph `G`:
all vertices `y ∈ Y` adjacent in `G` to at least one vertex `x ∈ S`. -/
noncomputable def bipartiteNeighbors (G : SimpleGraph V) (Y S : Finset V) : Finset V := by
  classical exact Y.filter fun y ↦ ∃ x ∈ S, G.Adj x y

theorem bipartiteNeighbors_def (G : SimpleGraph V) (Y S : Finset V) :
    bipartiteNeighbors G Y S = (by classical exact Y.filter fun y ↦ ∃ x ∈ S, G.Adj x y) := by rfl

@[simp, grind =] theorem mem_bipartiteNeighbors {G : SimpleGraph V} {Y S : Finset V} {y : V} :
    y ∈ bipartiteNeighbors G Y S ↔ y ∈ Y ∧ ∃ x ∈ S, G.Adj x y := by
  classical simp [bipartiteNeighbors_def]

@[simp] theorem bipartiteNeighbors_empty (G : SimpleGraph V) (Y : Finset V) :
    bipartiteNeighbors G Y ∅ = ∅ := by ext y; simp

/-- The bipartite neighborhood `bipartiteNeighbors G Y S` is always a subset of `Y`. -/
theorem bipartiteNeighbors_subset (G : SimpleGraph V) (Y S : Finset V) :
    bipartiteNeighbors G Y S ⊆ Y :=
  fun _ hy ↦ (mem_bipartiteNeighbors.mp hy).1

/-- Monotonicity of `bipartiteNeighbors G Y S` in the source vertex set `S`. -/
theorem bipartiteNeighbors_mono {G : SimpleGraph V} {Y S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    bipartiteNeighbors G Y S₁ ⊆ bipartiteNeighbors G Y S₂ := fun _ hy ↦
  let ⟨hyY, x, hx, hadj⟩ := mem_bipartiteNeighbors.mp hy
  mem_bipartiteNeighbors.mpr ⟨hyY, x, h hx, hadj⟩

/-- Explicit evaluation of `bipartiteNeighbors` on `ofBipartiteAdj R` for mapped finsets. -/
theorem bipartiteNeighbors_ofBipartiteAdj (R : α → β → Prop) (B : Finset β) (S : Finset α) :
    bipartiteNeighbors (ofBipartiteAdj R) (B.map .inr) (S.map .inl) =
      ((by classical exact B.filter fun b ↦ ∃ a ∈ S, R a b : Finset β)).map .inr := by
  classical ext v; rcases v with a | b <;> simp [Finset.mem_filter]

/-- Ore's deficiency of a graph `G` with respect to finite vertex sets `X` and `Y`, defined as
`max_{S ⊆ X} (|S| - |bipartiteNeighbors G Y S|)`. -/
noncomputable def bipartiteDeficiency (G : SimpleGraph V) (X Y : Finset V) : ℕ :=
  X.powerset.sup fun S ↦ S.card - (bipartiteNeighbors G Y S).card

theorem bipartiteDeficiency_def (G : SimpleGraph V) (X Y : Finset V) :
    bipartiteDeficiency G X Y =
      X.powerset.sup fun S ↦ S.card - (bipartiteNeighbors G Y S).card := by rfl

/-- Every subset `S ⊆ X` has excess `|S| - |N_Y(S)|` bounded by `bipartiteDeficiency G X Y`. -/
theorem card_sub_bipartiteNeighbors_le_bipartiteDeficiency (G : SimpleGraph V) (X Y : Finset V)
    {S : Finset V} (hS : S ⊆ X) :
    S.card - (bipartiteNeighbors G Y S).card ≤ bipartiteDeficiency G X Y :=
  Finset.le_sup (f := fun T ↦ T.card - (bipartiteNeighbors G Y T).card) (mem_powerset.mpr hS)

/-- Upper-bound characterization of `bipartiteDeficiency`: the deficiency is at most `d` if and
only if `|S| ≤ |N_Y(S)| + d` for every `S ⊆ X`. -/
theorem bipartiteDeficiency_le_iff {G : SimpleGraph V} {X Y : Finset V} {d : ℕ} :
    bipartiteDeficiency G X Y ≤ d ↔
      ∀ S ⊆ X, S.card ≤ (bipartiteNeighbors G Y S).card + d := by
  simp only [bipartiteDeficiency_def, Finset.sup_le_iff, mem_powerset, Nat.sub_le_iff_le_add]
  exact ⟨fun h S hS ↦ by rw [add_comm]; exact h S hS,
    fun h S hS ↦ by rw [add_comm]; exact h S hS⟩

/-- The deficiency `bipartiteDeficiency G X Y` never exceeds `|X|`. -/
theorem bipartiteDeficiency_le_card (G : SimpleGraph V) (X Y : Finset V) :
    bipartiteDeficiency G X Y ≤ X.card := by
  rw [bipartiteDeficiency_def]
  refine Finset.sup_le fun S hS ↦ ?_
  exact (Nat.sub_le _ _).trans (card_le_card (mem_powerset.mp hS))

/-- The deficiency `bipartiteDeficiency G X Y` vanishes if and only if Hall's inequality
`|S| ≤ |N_Y(S)|` holds for all `S ⊆ X`. -/
theorem bipartiteDeficiency_eq_zero_iff (G : SimpleGraph V) (X Y : Finset V) :
    bipartiteDeficiency G X Y = 0 ↔
      ∀ S ⊆ X, S.card ≤ (bipartiteNeighbors G Y S).card := by
  simpa using (bipartiteDeficiency_le_iff (G := G) (X := X) (Y := Y) (d := 0))

/-! ### 3. Ore's Deficiency Theorem and Hall's Criterion -/

private lemma biUnion_singleton_bipartiteNeighbors [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) (T : Finset X) :
    T.biUnion (fun x : X ↦ bipartiteNeighbors G Y {x.1}) =
      bipartiteNeighbors G Y (T.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  ext y
  simp only [mem_biUnion, mem_bipartiteNeighbors, mem_map, mem_singleton,
    Function.Embedding.coeFn_mk, Subtype.exists]
  aesop

private lemma hallDeficiency_eq_bipartiteDeficiency [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) :
    Finset.hallDeficiency (fun x : X ↦ bipartiteNeighbors G Y {x.1}) =
      bipartiteDeficiency G X Y := by
  apply le_antisymm
  · rw [Finset.hallDeficiency_le_iff]
    intro T
    let S : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSX : S ⊆ X := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := mem_map.mp hv
      exact x.2
    have hle := card_sub_bipartiteNeighbors_le_bipartiteDeficiency G X Y hSX
    have hcard : S.card = T.card := card_map _
    have hnb : T.biUnion (fun x : X ↦ bipartiteNeighbors G Y {x.1}) =
        bipartiteNeighbors G Y S :=
      biUnion_singleton_bipartiteNeighbors G X Y T
    rw [hnb, ← hcard]
    omega
  · rw [bipartiteDeficiency_le_iff]
    intro S hSX
    let T : Finset X := X.attach.filter fun x ↦ x.1 ∈ S
    have hmap : T.map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
      ext v
      simp only [T, mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coeFn_mk,
        Subtype.exists]
      exact ⟨fun ⟨a, _, haS, heq⟩ ↦ heq ▸ haS, fun hvS ↦ ⟨v, hSX hvS, hvS, rfl⟩⟩
    have hcard : T.card = S.card := by rw [← hmap, card_map]
    have hnb : T.biUnion (fun x : X ↦ bipartiteNeighbors G Y {x.1}) =
        bipartiteNeighbors G Y S := by
      rw [biUnion_singleton_bipartiteNeighbors, hmap]
    have hle := Finset.card_sub_card_biUnion_le_hallDeficiency
      (fun x : X ↦ bipartiteNeighbors G Y {x.1}) T
    rw [hcard, hnb] at hle
    omega

/-- General disjoint-parts form of Ore's deficiency theorem: for any disjoint finite vertex sets
`X, Y : Finset V` in a simple graph `G`, there exists a matchable subset `X' ⊆ X` of cardinality
`|X| - bipartiteDeficiency G X Y`. -/
theorem exists_isMatchable_subset_card_eq_sub_bipartiteDeficiency_of_disjoint {G : SimpleGraph V}
    {X Y : Finset V} (hXY : Disjoint X Y) :
    ∃ X' ⊆ X, IsMatchable G (X' : Set V) ∧ X'.card = X.card - bipartiteDeficiency G X Y := by
  classical
  let t : X → Finset V := fun x ↦ bipartiteNeighbors G Y {x.1}
  obtain ⟨D, f, hf, hft, hDcard⟩ := Finset.exists_partialInjective_card_eq_card_sub_hallDeficiency t
  let emb : X ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let X' : Finset V := D.map emb
  have hX'sub : X' ⊆ X := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := mem_map.mp hv
    exact x.2
  have hcard : X'.card = X.card - bipartiteDeficiency G X Y := by
    rw [card_map, hDcard, Fintype.card_coe, hallDeficiency_eq_bipartiteDeficiency]
  have memD_of_memX' : ∀ {v : V} (hvX : v ∈ X), v ∈ X' → (⟨v, hvX⟩ : X) ∈ D := by
    intro v hvX hv
    obtain ⟨⟨w, hwX⟩, hwD, rfl⟩ := mem_map.mp hv
    exact hwD
  let partner : ↥(X' : Set V) → ↥(Y : Set V) := fun u ↦
    let huX : u.1 ∈ X := hX'sub (Finset.mem_coe.mp u.2)
    let huD : (⟨u.1, huX⟩ : X) ∈ D := memD_of_memX' huX (Finset.mem_coe.mp u.2)
    ⟨f ⟨⟨u.1, huX⟩, huD⟩,
      Finset.mem_coe.mpr (mem_bipartiteNeighbors.mp (hft ⟨⟨u.1, huX⟩, huD⟩)).1⟩
  have hpartner_inj : Injective partner := by
    intro u₁ u₂ heq
    have hf_eq : f _ = f _ := congrArg Subtype.val heq
    have hd_eq := hf hf_eq
    have hx_eq : u₁.1 = u₂.1 := congrArg (fun z : D ↦ z.1.1) hd_eq
    exact Subtype.ext hx_eq
  have hpartner_adj : ∀ u : ↥(X' : Set V), G.Adj u.1 (partner u).1 := by
    intro u
    let huX : u.1 ∈ X := hX'sub (Finset.mem_coe.mp u.2)
    let huD : (⟨u.1, huX⟩ : X) ∈ D := memD_of_memX' huX (Finset.mem_coe.mp u.2)
    obtain ⟨_, z, hz, hadj⟩ := mem_bipartiteNeighbors.mp (hft ⟨⟨u.1, huX⟩, huD⟩)
    have hzu : z = u.1 := mem_singleton.mp hz
    exact hzu ▸ hadj
  have hdisj : Disjoint (X' : Set V) (Y : Set V) :=
    (Finset.disjoint_coe.mpr hXY).mono_left (Finset.coe_subset.mpr hX'sub)
  exact ⟨X', hX'sub, isMatchable_of_injective hdisj partner hpartner_inj hpartner_adj, hcard⟩

/-- Ore's deficiency theorem for a bipartite simple graph `G` with finite parts `X` and `Y`:
`X` contains a matchable subset `X'` of cardinality `|X| - bipartiteDeficiency G X Y`. -/
theorem exists_isMatchable_subset_card_eq_sub_bipartiteDeficiency {G : SimpleGraph V}
    {X Y : Finset V} (hG : G.IsBipartiteWith (X : Set V) (Y : Set V)) :
    ∃ X' ⊆ X, IsMatchable G (X' : Set V) ∧ X'.card = X.card - bipartiteDeficiency G X Y :=
  exists_isMatchable_subset_card_eq_sub_bipartiteDeficiency_of_disjoint
    (Finset.disjoint_coe.mp hG.disjoint)

/-- Converse deficiency bound: under `G.IsBipartiteWith X Y`, every matchable subset `B ⊆ H_sub`
of any sub-side `H_sub ⊆ X` has size at most `|H_sub| - bipartiteDeficiency G H_sub Y`. -/
theorem IsBipartiteWith.card_le_sub_bipartiteDeficiency_of_isMatchable {G : SimpleGraph V}
    {X Y H_sub B : Finset V} (hG : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hH : H_sub ⊆ X) (hB : B ⊆ H_sub) (hM : IsMatchable G (B : Set V)) :
    B.card ≤ H_sub.card - bipartiteDeficiency G H_sub Y := by
  classical
  have hBX : (B : Set V) ⊆ (X : Set V) := Finset.coe_subset.mpr (hB.trans hH)
  obtain ⟨f, hf, hadj⟩ := (IsBipartiteWith.isMatchable_iff_exists_injective hG hBX).mp hM
  let t : H_sub → Finset V := fun x ↦ bipartiteNeighbors G Y {x.1}
  let D : Finset H_sub := H_sub.attach.filter fun x ↦ x.1 ∈ B
  have hDcard : D.card = B.card := by
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
    · intro x hx
      exact (mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro b hb
      exact ⟨⟨b, hB hb⟩, mem_filter.mpr ⟨mem_attach _ _, hb⟩, rfl⟩
  let g : D → V := fun z ↦ (f ⟨z.1.1, Finset.mem_coe.mpr (mem_filter.mp z.2).2⟩).1
  have hg_inj : Injective g := by
    intro z₁ z₂ heq
    have hfeq : f ⟨z₁.1.1, Finset.mem_coe.mpr (mem_filter.mp z₁.2).2⟩ =
        f ⟨z₂.1.1, Finset.mem_coe.mpr (mem_filter.mp z₂.2).2⟩ := Subtype.ext heq
    have hval : z₁.1.1 = z₂.1.1 := congrArg (fun u : ↥(B : Set V) ↦ u.1) (hf hfeq)
    exact Subtype.ext (Subtype.ext hval)
  have hgt : ∀ z : D, g z ∈ t z.1 := by
    intro z
    have hzB : z.1.1 ∈ (B : Set V) := Finset.mem_coe.mpr (mem_filter.mp z.2).2
    refine mem_bipartiteNeighbors.mpr ⟨Finset.mem_coe.mp (f ⟨z.1.1, hzB⟩).2, z.1.1,
      mem_singleton_self _, hadj ⟨z.1.1, hzB⟩⟩
  have hle := Finset.card_le_card_sub_hallDeficiency_of_partialInjective t D g hg_inj hgt
  rwa [hDcard, Fintype.card_coe, hallDeficiency_eq_bipartiteDeficiency] at hle

/-- Sub-side Ore deficiency corollary: if `G.IsBipartiteWith X Y`, `H_sub ⊆ X`, and every
`S ⊆ H_sub` satisfies `|S| ≤ |N_Y(S)| + d`, then `H_sub` has a matchable subset `B ⊆ H_sub` with
`|H_sub| - d ≤ |B|` and `|H_sub| ≤ |B| + d`. -/
theorem IsBipartiteWith.exists_isMatchable_subset_of_forall_card_le_add {G : SimpleGraph V}
    {X Y H_sub : Finset V} {d : ℕ} (hG : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hH : H_sub ⊆ X) (hd : ∀ S ⊆ H_sub, S.card ≤ (bipartiteNeighbors G Y S).card + d) :
    ∃ B ⊆ H_sub, IsMatchable G (B : Set V) ∧ H_sub.card - d ≤ B.card ∧ H_sub.card ≤ B.card + d := by
  have hdisj : Disjoint H_sub Y := (Finset.disjoint_coe.mp hG.disjoint).mono_left hH
  obtain ⟨B, hBH, hBM, hBcard⟩ :=
    exists_isMatchable_subset_card_eq_sub_bipartiteDeficiency_of_disjoint hdisj
  have hdef_le : bipartiteDeficiency G H_sub Y ≤ d := bipartiteDeficiency_le_iff.mpr hd
  have hdef_card : bipartiteDeficiency G H_sub Y ≤ H_sub.card :=
    bipartiteDeficiency_le_card G H_sub Y
  refine ⟨B, hBH, hBM, ?_, ?_⟩ <;> omega

/-- Under `G.IsBipartiteWith X Y`, a subset `H_sub ⊆ X` is matchable if and only if its Ore
deficiency `bipartiteDeficiency G H_sub Y` is zero. -/
theorem IsBipartiteWith.isMatchable_iff_bipartiteDeficiency_eq_zero {G : SimpleGraph V}
    {X Y H_sub : Finset V} (hG : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hH : H_sub ⊆ X) :
    IsMatchable G (H_sub : Set V) ↔ bipartiteDeficiency G H_sub Y = 0 := by
  constructor
  · intro hM
    have hle := IsBipartiteWith.card_le_sub_bipartiteDeficiency_of_isMatchable hG hH Subset.rfl hM
    have hdef_card := bipartiteDeficiency_le_card G H_sub Y
    omega
  · intro hzero
    have hdisj : Disjoint H_sub Y := (Finset.disjoint_coe.mp hG.disjoint).mono_left hH
    obtain ⟨B, hBH, hBM, hBcard⟩ :=
      exists_isMatchable_subset_card_eq_sub_bipartiteDeficiency_of_disjoint hdisj
    rw [hzero, Nat.sub_zero] at hBcard
    have hBeq : B = H_sub := Finset.eq_of_subset_of_card_le hBH hBcard.ge
    exact hBeq ▸ hBM

/-- Hall's marriage criterion on a sub-side `H_sub ⊆ X` of a bipartite graph
`G.IsBipartiteWith X Y`: `H_sub` is matchable iff `|S| ≤ |N_Y(S)|` for all `S ⊆ H_sub`. -/
theorem IsBipartiteWith.isMatchable_iff_forall_card_le_bipartiteNeighbors {G : SimpleGraph V}
    {X Y H_sub : Finset V} (hG : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hH : H_sub ⊆ X) :
    IsMatchable G (H_sub : Set V) ↔
      ∀ S ⊆ H_sub, S.card ≤ (bipartiteNeighbors G Y S).card := by
  rw [IsBipartiteWith.isMatchable_iff_bipartiteDeficiency_eq_zero hG hH,
    bipartiteDeficiency_eq_zero_iff]

end Deficiency

/-! ### 4. Mendelsohn–Dulmage Theorem -/

section MendelsohnDulmage

/-- Directed bipartite edge-set representation of a matching between `X` and `Y` inside `G`. -/
private def IsBipEdgeMatching {V : Type*} (G : SimpleGraph V) (X Y : Set V)
    (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, p.1 ∈ X ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
    (∀ x y₁ y₂, (x, y₁) ∈ M → (x, y₂) ∈ M → y₁ = y₂) ∧
    (∀ x₁ x₂ y, (x₁, y) ∈ M → (x₂, y) ∈ M → x₁ = x₂)

private def bipLeftVerts {V : Type*} [DecidableEq V] (M : Finset (V × V)) : Finset V :=
  M.image Prod.fst

private def bipRightVerts {V : Type*} [DecidableEq V] (M : Finset (V × V)) : Finset V :=
  M.image Prod.snd

private noncomputable def bipPartnerRight {V : Type*} [Fintype V] [DecidableEq V]
    (M : Finset (V × V)) (x : V) : Option V :=
  if h : ∃ y, (x, y) ∈ M then some h.choose else none

private noncomputable def bipPartnerLeft {V : Type*} [Fintype V] [DecidableEq V]
    (M : Finset (V × V)) (y : V) : Option V :=
  if h : ∃ x, (x, y) ∈ M then some h.choose else none

private lemma bipPartnerRight_eq_some_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Set V} {M : Finset (V × V)}
    (hM : IsBipEdgeMatching G X Y M) {x y : V} :
    bipPartnerRight M x = some y ↔ (x, y) ∈ M := by
  unfold bipPartnerRight; split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun heq ↦ heq ▸ h.choose_spec, fun hmem ↦ hM.2.1 x h.choose y h.choose_spec hmem⟩
  · simp only [false_iff]; exact fun hmem ↦ h ⟨y, hmem⟩

private lemma bipPartnerRight_eq_none_iff {V : Type*} [Fintype V] [DecidableEq V]
    (M : Finset (V × V)) (x : V) : bipPartnerRight M x = none ↔ x ∉ bipLeftVerts M := by
  unfold bipPartnerRight bipLeftVerts; split_ifs with h
  · simp only [false_iff, not_not, mem_image, Prod.exists]; exact ⟨x, h.choose, h.choose_spec, rfl⟩
  · simp only [true_iff, mem_image, Prod.exists, not_exists, not_and]
    exact fun a b hab hax ↦ h ⟨b, hax ▸ hab⟩

private lemma bipPartnerLeft_eq_some_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Set V} {M : Finset (V × V)}
    (hM : IsBipEdgeMatching G X Y M) {x y : V} :
    bipPartnerLeft M y = some x ↔ (x, y) ∈ M := by
  unfold bipPartnerLeft; split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun heq ↦ heq ▸ h.choose_spec, fun hmem ↦ hM.2.2 h.choose x y h.choose_spec hmem⟩
  · simp only [false_iff]; exact fun hmem ↦ h ⟨x, hmem⟩

private lemma bipPartnerLeft_eq_none_iff {V : Type*} [Fintype V] [DecidableEq V]
    (M : Finset (V × V)) (y : V) : bipPartnerLeft M y = none ↔ y ∉ bipRightVerts M := by
  unfold bipPartnerLeft bipRightVerts; split_ifs with h
  · simp only [false_iff, not_not, mem_image, Prod.exists]; exact ⟨h.choose, y, h.choose_spec, rfl⟩
  · simp only [true_iff, mem_image, Prod.exists, not_exists, not_and]
    exact fun a b hab hby ↦ h ⟨a, hby ▸ hab⟩

private lemma symmDiff_sdiff_union_card_lt {α : Type*} [DecidableEq α]
    {A B E₁ E₂ : Finset α} (h₁ : E₁ ⊆ A \ B) (h₂ : E₂ ⊆ B \ A) {e₀ : α} (he₀ : e₀ ∈ E₂) :
    (symmDiff ((A \ E₁) ∪ E₂) B).card < (symmDiff A B).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩)
  · rcases Finset.mem_symmDiff.mp he with ⟨heL, henB⟩ | ⟨heB, heL⟩
    · rcases Finset.mem_union.mp heL with heA | heE₂
      · exact Finset.mem_symmDiff.mpr (Or.inl ⟨(Finset.mem_sdiff.mp heA).1, henB⟩)
      · exact (henB (Finset.mem_sdiff.mp (h₂ heE₂)).1).elim
    · refine Finset.mem_symmDiff.mpr (Or.inr ⟨heB, fun heA ↦ ?_⟩)
      by_cases heE₁ : e ∈ E₁
      · exact (Finset.mem_sdiff.mp (h₁ heE₁)).2 heB
      · exact heL (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨heA, heE₁⟩)))
  · have hmem : e₀ ∈ symmDiff A B := by
      have hBA := Finset.mem_sdiff.mp (h₂ he₀)
      exact Finset.mem_symmDiff.mpr (Or.inr ⟨hBA.1, hBA.2⟩)
    have hnotmem : e₀ ∉ symmDiff ((A \ E₁) ∪ E₂) B := by
      have hB : e₀ ∈ B := (Finset.mem_sdiff.mp (h₂ he₀)).1
      have hU : e₀ ∈ (A \ E₁) ∪ E₂ := Finset.mem_union.mpr (Or.inr he₀)
      rw [Finset.mem_symmDiff]
      tauto
    exact hnotmem (heq ▸ hmem)

private lemma isBipEdgeMatching_switch {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X Y : Set V} {M₁ M₂ E₁ E₂ : Finset (V × V)}
    (hM₁ : IsBipEdgeMatching G X Y M₁) (hM₂ : IsBipEdgeMatching G X Y M₂)
    (hE₁ : E₁ ⊆ M₁) (hE₂ : E₂ ⊆ M₂)
    (hL_cov : ∀ q ∈ E₁, ∃ p ∈ E₂, p.1 = q.1)
    (hL_disj : ∀ p ∈ E₂, p.1 ∈ bipLeftVerts M₁ → ∃ q ∈ E₁, q.1 = p.1)
    (hR_disj : ∀ p ∈ E₂, p.2 ∈ bipRightVerts M₁ → ∃ q ∈ E₁, q.2 = p.2) :
    IsBipEdgeMatching G X Y ((M₁ \ E₁) ∪ E₂) ∧
      bipLeftVerts M₁ ⊆ bipLeftVerts ((M₁ \ E₁) ∪ E₂) := by
  refine ⟨⟨fun p hp ↦ ?_, fun x y₁ y₂ h₁ h₂ ↦ ?_, fun x₁ x₂ y h₁ h₂ ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · exact hM₁.1 p (Finset.mem_sdiff.mp hp₁).1
    · exact hM₂.1 p (hE₂ hp₂)
  · have no_both : ∀ {b₁ b₂}, (x, b₁) ∈ M₁ \ E₁ → (x, b₂) ∈ E₂ → False := by
      intro b₁ b₂ hb₁ hb₂
      have hxL : x ∈ bipLeftVerts M₁ :=
        Finset.mem_image.mpr ⟨(x, b₁), (Finset.mem_sdiff.mp hb₁).1, rfl⟩
      obtain ⟨⟨x', b₃⟩, hqE₁, hxeq⟩ := hL_disj (x, b₂) hb₂ hxL
      dsimp only at hxeq
      subst x'
      have hb_eq : b₁ = b₃ := hM₁.2.1 x b₁ b₃ (Finset.mem_sdiff.mp hb₁).1 (hE₁ hqE₁)
      exact (Finset.mem_sdiff.mp hb₁).2 (hb_eq ▸ hqE₁)
    rcases Finset.mem_union.mp h₁ with h₁L | h₁R <;> rcases Finset.mem_union.mp h₂ with h₂L | h₂R
    · exact hM₁.2.1 x y₁ y₂ (Finset.mem_sdiff.mp h₁L).1 (Finset.mem_sdiff.mp h₂L).1
    · exact (no_both h₁L h₂R).elim
    · exact (no_both h₂L h₁R).elim
    · exact hM₂.2.1 x y₁ y₂ (hE₂ h₁R) (hE₂ h₂R)
  · have no_both : ∀ {a₁ a₂}, (a₁, y) ∈ M₁ \ E₁ → (a₂, y) ∈ E₂ → False := by
      intro a₁ a₂ ha₁ ha₂
      have hyR : y ∈ bipRightVerts M₁ :=
        Finset.mem_image.mpr ⟨(a₁, y), (Finset.mem_sdiff.mp ha₁).1, rfl⟩
      obtain ⟨⟨a₃, y'⟩, hqE₁, hyeq⟩ := hR_disj (a₂, y) ha₂ hyR
      dsimp only at hyeq
      subst y'
      have ha_eq : a₁ = a₃ := hM₁.2.2 a₁ a₃ y (Finset.mem_sdiff.mp ha₁).1 (hE₁ hqE₁)
      exact (Finset.mem_sdiff.mp ha₁).2 (ha_eq ▸ hqE₁)
    rcases Finset.mem_union.mp h₁ with h₁L | h₁R <;> rcases Finset.mem_union.mp h₂ with h₂L | h₂R
    · exact hM₁.2.2 x₁ x₂ y (Finset.mem_sdiff.mp h₁L).1 (Finset.mem_sdiff.mp h₂L).1
    · exact (no_both h₁L h₂R).elim
    · exact (no_both h₂L h₁R).elim
    · exact hM₂.2.2 x₁ x₂ y (hE₂ h₁R) (hE₂ h₂R)
  · obtain ⟨⟨a, b⟩, habM₁, rfl⟩ := Finset.mem_image.mp hx
    by_cases habE₁ : (a, b) ∈ E₁
    · obtain ⟨p, hpE₂, hp1⟩ := hL_cov (a, b) habE₁
      exact Finset.mem_image.mpr ⟨p, Finset.mem_union.mpr (Or.inr hpE₂), hp1⟩
    · exact Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨habM₁, habE₁⟩)), rfl⟩

private noncomputable def bipAltY {V : Type*} [Fintype V] [DecidableEq V]
    (M₁ M₂ : Finset (V × V)) (y₀ : V) (n : ℕ) : Option V :=
  ((fun oy : Option V ↦ (oy.bind (bipPartnerLeft M₂)).bind (bipPartnerRight M₁))^[n]) (some y₀)

private noncomputable def bipAltX {V : Type*} [Fintype V] [DecidableEq V]
    (M₁ M₂ : Finset (V × V)) (y₀ : V) (n : ℕ) : Option V :=
  (bipAltY M₁ M₂ y₀ n).bind (bipPartnerLeft M₂)

private lemma bipAlt_props {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X Y : Set V} {M₁ M₂ : Finset (V × V)} (hM₁ : IsBipEdgeMatching G X Y M₁)
    (hM₂ : IsBipEdgeMatching G X Y M₂) {y₀ : V} (hy₀M₁ : y₀ ∉ bipRightVerts M₁) :
    (∀ n, bipAltY M₁ M₂ y₀ (n + 1) = (bipAltX M₁ M₂ y₀ n).bind (bipPartnerRight M₁)) ∧
      (∀ {n a}, bipAltX M₁ M₂ y₀ n = some a → ∃ b, bipAltY M₁ M₂ y₀ n = some b ∧ (a, b) ∈ M₂) ∧
      (∀ {n b}, bipAltY M₁ M₂ y₀ (n + 1) = some b →
        ∃ a, bipAltX M₁ M₂ y₀ n = some a ∧ (a, b) ∈ M₁) ∧
      (∀ i, ∀ j < i, ∀ b, bipAltY M₁ M₂ y₀ j = some b → bipAltY M₁ M₂ y₀ i = some b → False) ∧
      (∀ {j i a}, j < i → bipAltX M₁ M₂ y₀ j = some a → bipAltX M₁ M₂ y₀ i = some a → False) ∧
      (∃ k, bipAltY M₁ M₂ y₀ (k + 1) = none) := by
  have hy_succ : ∀ n, bipAltY M₁ M₂ y₀ (n + 1) = (bipAltX M₁ M₂ y₀ n).bind (bipPartnerRight M₁) :=
    fun n ↦ by simp only [bipAltY, bipAltX, Function.iterate_succ_apply']
  have hx_some : ∀ {n a}, bipAltX M₁ M₂ y₀ n = some a →
      ∃ b, bipAltY M₁ M₂ y₀ n = some b ∧ (a, b) ∈ M₂ := by
    intro n a hx
    rcases hy : bipAltY M₁ M₂ y₀ n with _ | b
    · simp [bipAltX, hy] at hx
    · dsimp only [bipAltX] at hx; rw [hy] at hx
      exact ⟨b, rfl, (bipPartnerLeft_eq_some_iff hM₂).mp hx⟩
  have hy_some : ∀ {n b}, bipAltY M₁ M₂ y₀ (n + 1) = some b →
      ∃ a, bipAltX M₁ M₂ y₀ n = some a ∧ (a, b) ∈ M₁ := by
    intro n b hy
    rw [hy_succ] at hy
    rcases hx : bipAltX M₁ M₂ y₀ n with _ | a
    · simp [hx] at hy
    · rw [hx] at hy; exact ⟨a, rfl, (bipPartnerRight_eq_some_iff hM₁).mp hy⟩
  have hy_inj : ∀ i, ∀ j < i, ∀ b, bipAltY M₁ M₂ y₀ j = some b →
      bipAltY M₁ M₂ y₀ i = some b → False := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro j hji b hyj hyi
      rcases j with _ | j'
      · simp only [bipAltY, Function.iterate_zero_apply, Option.some.injEq] at hyj
        subst hyj
        rcases i with _ | i'
        · omega
        · obtain ⟨a, _, hab⟩ := hy_some hyi
          exact hy₀M₁ (Finset.mem_image.mpr ⟨(a, y₀), hab, rfl⟩)
      · rcases i with _ | i'
        · omega
        · obtain ⟨a₁, hxj, ha₁⟩ := hy_some hyj
          obtain ⟨a₂, hxi, ha₂⟩ := hy_some hyi
          have ha_eq : a₁ = a₂ := hM₁.2.2 a₁ a₂ b ha₁ ha₂
          subst ha_eq
          obtain ⟨c₁, hyj', hc₁⟩ := hx_some hxj
          obtain ⟨c₂, hyi', hc₂⟩ := hx_some hxi
          have hc_eq : c₁ = c₂ := hM₂.2.1 a₁ c₁ c₂ hc₁ hc₂
          subst hc_eq
          exact ih i' (Nat.lt_succ_self i') j' (by omega) c₁ hyj' hyi'
  have hx_inj : ∀ {j i a}, j < i → bipAltX M₁ M₂ y₀ j = some a →
      bipAltX M₁ M₂ y₀ i = some a → False := by
    intro j i a hji hxj hxi
    obtain ⟨c₁, hyj, hc₁⟩ := hx_some hxj
    obtain ⟨c₂, hyi, hc₂⟩ := hx_some hxi
    have hc_eq : c₁ = c₂ := hM₂.2.1 a c₁ c₂ hc₁ hc₂
    subst hc_eq
    exact hy_inj i j hji c₁ hyj hyi
  refine ⟨hy_succ, hx_some, hy_some, hy_inj, hx_inj, ?_⟩
  by_contra hno
  push Not at hno
  have hall : ∀ n, ∃ b, bipAltY M₁ M₂ y₀ n = some b := fun n ↦ by
    rcases n with _ | k
    · exact ⟨y₀, rfl⟩
    · exact Option.ne_none_iff_exists'.mp (hno k)
  let f : Fin (Fintype.card V + 1) → V := fun i ↦ (hall i.1).choose
  have hfinj : Injective f := fun i₁ i₂ heq ↦ by
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq' | hgt
    · exact (hy_inj i₂.1 i₁.1 hlt (f i₁) (hall i₁.1).choose_spec
        (heq ▸ (hall i₂.1).choose_spec)).elim
    · exact Fin.ext heq'
    · exact (hy_inj i₁.1 i₂.1 hgt (f i₁) (heq ▸ (hall i₂.1).choose_spec)
        (hall i₁.1).choose_spec).elim
  have hcard := Fintype.card_le_of_injective f hfinj
  simp at hcard

/-- Alternating-path augmentation step: if `y₀ ∈ bipRightVerts M₂ \ bipRightVerts M₁`, we can
modify `M₁` to `M₁'` without losing any covered left vertices while strictly decreasing
`(symmDiff M₁ M₂).card`. -/
private lemma exists_bipEdgeMatching_symmDiff_lt {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Set V} {M₁ M₂ : Finset (V × V)}
    (hM₁ : IsBipEdgeMatching G X Y M₁) (hM₂ : IsBipEdgeMatching G X Y M₂)
    {y₀ : V} (hy₀M₂ : y₀ ∈ bipRightVerts M₂) (hy₀M₁ : y₀ ∉ bipRightVerts M₁) :
    ∃ M₁' : Finset (V × V), IsBipEdgeMatching G X Y M₁' ∧
      bipLeftVerts M₁ ⊆ bipLeftVerts M₁' ∧
      (symmDiff M₁' M₂).card < (symmDiff M₁ M₂).card := by
  cases nonempty_fintype V
  obtain ⟨hy_succ, hx_some_imp, hy_succ_some_imp, hy_inj, hx_inj, hex_none⟩ :=
    bipAlt_props hM₁ hM₂ hy₀M₁
  let k := Nat.find hex_none
  have hy_le_some : ∀ i ≤ k, ∃ b, bipAltY M₁ M₂ y₀ i = some b := fun i hi ↦ by
    rcases i with _ | i'
    · exact ⟨y₀, rfl⟩
    · exact Option.ne_none_iff_exists'.mp (Nat.find_min hex_none (by omega))
  let yv : ℕ → V := fun i ↦ if hi : i ≤ k then (hy_le_some i hi).choose else y₀
  have hyv_spec : ∀ {i} (hi : i ≤ k), bipAltY M₁ M₂ y₀ i = some (yv i) := fun hi ↦ by
    simp only [yv, hi, ↓reduceDIte]; exact (hy_le_some _ hi).choose_spec
  have hyv0 : yv 0 = y₀ := Option.some.inj ((hyv_spec (Nat.zero_le k)).symm.trans rfl)
  have hx_lt_some : ∀ i < k, ∃ a, bipAltX M₁ M₂ y₀ i = some a ∧
      (a, yv (i + 1)) ∈ M₁ ∧ (a, yv i) ∈ M₂ := by
    intro i hi
    obtain ⟨a, hxi, haM₁⟩ := hy_succ_some_imp (hyv_spec (by omega : i + 1 ≤ k))
    obtain ⟨b, hyi, haM₂⟩ := hx_some_imp hxi
    have hbeq : b = yv i := Option.some.inj (hyi.symm.trans (hyv_spec (by omega)))
    exact ⟨a, hxi, haM₁, hbeq ▸ haM₂⟩
  let xv : Fin k → V := fun i ↦ (hx_lt_some i.1 i.2).choose
  have hxv_opt : ∀ i : Fin k, bipAltX M₁ M₂ y₀ i.1 = some (xv i) :=
    fun i ↦ (hx_lt_some i.1 i.2).choose_spec.1
  have hxv_M₁ : ∀ i : Fin k, (xv i, yv (i.1 + 1)) ∈ M₁ :=
    fun i ↦ (hx_lt_some i.1 i.2).choose_spec.2.1
  have hxv_M₂ : ∀ i : Fin k, (xv i, yv i.1) ∈ M₂ :=
    fun i ↦ (hx_lt_some i.1 i.2).choose_spec.2.2
  let E₁ : Finset (V × V) := Finset.univ.image fun i : Fin k ↦ (xv i, yv (i.1 + 1))
  have hE₁_sub : E₁ ⊆ M₁ \ M₂ := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_sdiff.mpr ⟨hxv_M₁ i, fun hmemM₂ ↦ ?_⟩
    have hyeq : yv (i.1 + 1) = yv i.1 := hM₂.2.1 (xv i) (yv (i.1 + 1)) (yv i.1) hmemM₂ (hxv_M₂ i)
    exact hy_inj (i.1 + 1) i.1 (Nat.lt_succ_self _) (yv i.1)
      (hyv_spec (by omega)) (hyeq ▸ hyv_spec (by omega))
  have hbase_M₂_sdiff : ∀ i : Fin k, (xv i, yv i.1) ∈ M₂ \ M₁ := fun i ↦ by
    refine Finset.mem_sdiff.mpr ⟨hxv_M₂ i, fun hmemM₁ ↦ ?_⟩
    rcases hi0 : i.1 with _ | j
    · exact hy₀M₁ (Finset.mem_image.mpr ⟨(xv i, y₀), hyv0 ▸ hi0 ▸ hmemM₁, rfl⟩)
    · let jFin : Fin k := ⟨j, by omega⟩
      have hxeq : xv i = xv jFin :=
        hM₁.2.2 (xv i) (xv jFin) (yv (j + 1)) (hi0 ▸ hmemM₁) (hxv_M₁ jFin)
      exact hx_inj (by simp [jFin, hi0] : jFin.1 < i.1) (hxv_opt jFin) (hxeq ▸ hxv_opt i)
  have hbase_R : ∀ i : Fin k, yv i.1 ∈ bipRightVerts M₁ → ∃ q ∈ E₁, q.2 = yv i.1 := fun i hpR ↦ by
    rcases hi0 : i.1 with _ | j
    · exact (hy₀M₁ (hyv0 ▸ hi0 ▸ hpR)).elim
    · let jFin : Fin k := ⟨j, by omega⟩
      exact ⟨(xv jFin, yv (j + 1)), Finset.mem_image.mpr ⟨jFin, Finset.mem_univ _, rfl⟩, rfl⟩
  rcases hxk : bipAltX M₁ M₂ y₀ k with _ | x_last
  · have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      have hxk0 : bipPartnerLeft M₂ y₀ = none := by
        dsimp only [bipAltX] at hxk; rw [hk_eq] at hxk; exact hxk
      exact ((bipPartnerLeft_eq_none_iff M₂ y₀).mp hxk0) hy₀M₂
    let E₂ : Finset (V × V) := Finset.univ.image fun i : Fin k ↦ (xv i, yv i.1)
    have hE₂_sub : E₂ ⊆ M₂ \ M₁ := fun p hp ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hbase_M₂_sdiff i
    have he₀ : (xv ⟨0, hk_pos⟩, yv 0) ∈ E₂ :=
      Finset.mem_image.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _, rfl⟩
    have hsw := isBipEdgeMatching_switch hM₁ hM₂
      (hE₁_sub.trans sdiff_subset) (hE₂_sub.trans sdiff_subset)
      (fun q hq ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨(xv i, yv i.1), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun p hp _ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨(xv i, yv (i.1 + 1)), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun p hp hpR ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hbase_R i hpR)
    exact ⟨(M₁ \ E₁) ∪ E₂, hsw.1, hsw.2, symmDiff_sdiff_union_card_lt hE₁_sub hE₂_sub he₀⟩
  · have hx_last_notL : x_last ∉ bipLeftVerts M₁ := by
      have h := Nat.find_spec hex_none
      rw [hy_succ, hxk] at h
      exact (bipPartnerRight_eq_none_iff M₁ x_last).mp h
    obtain ⟨b_last, hyk_b, hx_last_M₂⟩ := hx_some_imp hxk
    have hlast_M₂ : (x_last, yv k) ∈ M₂ :=
      (Option.some.inj (hyk_b.symm.trans (hyv_spec le_rfl))) ▸ hx_last_M₂
    have hlast_sdiff : (x_last, yv k) ∈ M₂ \ M₁ :=
      Finset.mem_sdiff.mpr ⟨hlast_M₂,
        fun hmemM₁ ↦ hx_last_notL (Finset.mem_image.mpr ⟨(x_last, yv k), hmemM₁, rfl⟩)⟩
    let E₂ : Finset (V × V) :=
      insert (x_last, yv k) (Finset.univ.image fun i : Fin k ↦ (xv i, yv i.1))
    have hE₂_sub : E₂ ⊆ M₂ \ M₁ := fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hlast_sdiff
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp'; exact hbase_M₂_sdiff i
    have hsw := isBipEdgeMatching_switch hM₁ hM₂
      (hE₁_sub.trans sdiff_subset) (hE₂_sub.trans sdiff_subset)
      (fun q hq ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨(xv i, yv i.1),
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), rfl⟩)
      (fun p hp hpL ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact (hx_last_notL hpL).elim
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp'
          exact ⟨(xv i, yv (i.1 + 1)), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun p hp hpR ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · rcases hk0 : k with _ | k'
          · exact (hy₀M₁ (hyv0 ▸ hk0 ▸ hpR)).elim
          · let kFin : Fin k := ⟨k', by omega⟩
            exact ⟨(xv kFin, yv (kFin.1 + 1)),
              Finset.mem_image.mpr ⟨kFin, Finset.mem_univ _, rfl⟩, rfl⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp'; exact hbase_R i hpR)
    exact ⟨(M₁ \ E₁) ∪ E₂, hsw.1, hsw.2,
      symmDiff_sdiff_union_card_lt hE₁_sub hE₂_sub (Finset.mem_insert_self _ _)⟩

private lemma exists_bipEdgeMatching_left_of_isMatchable {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {X Y X' : Set V} (hG : G.IsBipartiteWith X Y) (hX' : X' ⊆ X)
    (hmX : IsMatchable G X') :
    ∃ M : Finset (V × V), IsBipEdgeMatching G X Y M ∧ X' ⊆ (bipLeftVerts M : Set V) := by
  classical
  cases nonempty_fintype V
  obtain ⟨f, hf, hadj_f⟩ := (IsBipartiteWith.isMatchable_iff_exists_injective hG hX').mp hmX
  let M : Finset (V × V) := X'.toFinset.attach.image fun x ↦
    (x.1, (f ⟨x.1, Set.mem_toFinset.mp x.2⟩).1)
  refine ⟨M, ⟨fun p hp ↦ ?_, fun x y₁ y₂ h₁ h₂ ↦ ?_, fun x₁ x₂ y h₁ h₂ ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
    have huX' : u.1 ∈ X' := Set.mem_toFinset.mp u.2
    exact ⟨hX' huX', (f ⟨u.1, huX'⟩).2, hadj_f ⟨u.1, huX'⟩⟩
  · obtain ⟨u₁, _, heq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨u₂, _, heq₂⟩ := Finset.mem_image.mp h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
    obtain ⟨hx, rfl⟩ := Prod.mk.inj heq₂
    have hu : u₁ = u₂ := Subtype.ext hx.symm
    subst hu; rfl
  · obtain ⟨u₁, _, heq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨u₂, _, heq₂⟩ := Finset.mem_image.mp h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
    obtain ⟨rfl, hy⟩ := Prod.mk.inj heq₂
    exact congrArg (Subtype.val : ↥X' → V) (hf (Subtype.ext hy.symm))
  · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(x, (f ⟨x, hx⟩).1),
        Finset.mem_image.mpr ⟨⟨x, Set.mem_toFinset.mpr hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩)

/-- Mendelsohn–Dulmage theorem: in a finite bipartite graph `G` with parts `X` and `Y`, if
`X' ⊆ X` is matchable and `Y' ⊆ Y` is matchable, then `X' ∪ Y'` is matchable. -/
theorem isMatchable_union_of_isBipartiteWith {V : Type*} [Finite V] {G : SimpleGraph V}
    {X Y X' Y' : Set V} (hG : G.IsBipartiteWith X Y) (hX' : X' ⊆ X) (hY' : Y' ⊆ Y)
    (hmX : IsMatchable G X') (hmY : IsMatchable G Y') :
    IsMatchable G (X' ∪ Y') := by
  classical
  cases nonempty_fintype V
  obtain ⟨M₁₀, hM₁₀, hX'_cov⟩ := exists_bipEdgeMatching_left_of_isMatchable hG hX' hmX
  obtain ⟨M₂rev, hM₂rev, hY'_rev⟩ := exists_bipEdgeMatching_left_of_isMatchable hG.symm hY' hmY
  let M₂ : Finset (V × V) := M₂rev.image Prod.swap
  have hM₂ : IsBipEdgeMatching G X Y M₂ := by
    refine ⟨fun p hp ↦ ?_, fun x y₁ y₂ h₁ h₂ ↦ ?_, fun x₁ x₂ y h₁ h₂ ↦ ?_⟩
    · obtain ⟨⟨b, a⟩, hba, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hb, ha, hadj⟩ := hM₂rev.1 (b, a) hba
      exact ⟨ha, hb, hadj.symm⟩
    · obtain ⟨⟨b₁, a₁⟩, hba₁, heq₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨⟨b₂, a₂⟩, hba₂, heq₂⟩ := Finset.mem_image.mp h₂
      dsimp only [Prod.swap] at heq₁ heq₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₂
      exact hM₂rev.2.2 _ _ _ hba₁ hba₂
    · obtain ⟨⟨b₁, a₁⟩, hba₁, heq₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨⟨b₂, a₂⟩, hba₂, heq₂⟩ := Finset.mem_image.mp h₂
      dsimp only [Prod.swap] at heq₁ heq₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₂
      exact hM₂rev.2.1 _ _ _ hba₁ hba₂
  have hY'_cov : Y' ⊆ (bipRightVerts M₂ : Set V) := by
    intro y hy
    obtain ⟨⟨b, a⟩, hba, hby⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hY'_rev hy))
    dsimp only at hby
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(a, y), Finset.mem_image.mpr ⟨(y, a), hby ▸ hba, rfl⟩, rfl⟩)
  have hcomb : ∀ n (M₁ : Finset (V × V)), IsBipEdgeMatching G X Y M₁ →
      X' ⊆ (bipLeftVerts M₁ : Set V) → (symmDiff M₁ M₂).card = n →
      ∃ M : Finset (V × V), IsBipEdgeMatching G X Y M ∧
        X' ⊆ (bipLeftVerts M : Set V) ∧ bipRightVerts M₂ ⊆ bipRightVerts M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro M₁ hM₁ hX'M₁ hcard
      by_cases hsub : bipRightVerts M₂ ⊆ bipRightVerts M₁
      · exact ⟨M₁, hM₁, hX'M₁, hsub⟩
      · obtain ⟨y₀, hy₀M₂, hy₀M₁⟩ := Finset.not_subset.mp hsub
        obtain ⟨M₁', hM₁', hLsub, hlt⟩ :=
          exists_bipEdgeMatching_symmDiff_lt hM₁ hM₂ hy₀M₂ hy₀M₁
        exact ih (symmDiff M₁' M₂).card (hcard ▸ hlt) M₁' hM₁'
          (hX'M₁.trans (Finset.coe_subset.mpr hLsub)) rfl
  obtain ⟨M, hM, hMX', hMY'⟩ := hcomb _ M₁₀ hM₁₀ hX'_cov rfl
  let L : Set V := (bipLeftVerts M : Set V)
  let R : Set V := (bipRightVerts M : Set V)
  have hLX : L ⊆ X := fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact (hM.1 p hp).1
  have hRY : R ⊆ Y := fun y hy ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy); exact (hM.1 p hp).2.1
  have hexR : ∀ u : L, ∃ y, (u.1, y) ∈ M := fun u ↦ by
    obtain ⟨⟨a, b⟩, hab, ha⟩ := Finset.mem_image.mp (Finset.mem_coe.mp u.2)
    dsimp only at ha; exact ⟨b, ha ▸ hab⟩
  let toR : L → R := fun u ↦
    ⟨(hexR u).choose,
      Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(u.1, (hexR u).choose), (hexR u).choose_spec, rfl⟩)⟩
  have htoR_bij : Bijective toR := by
    refine ⟨fun u₁ u₂ heq ↦ Subtype.ext ?_, fun w ↦ ?_⟩
    · have hy : (toR u₁).1 = (toR u₂).1 := congrArg Subtype.val heq
      exact hM.2.2 u₁.1 u₂.1 (toR u₁).1 (hexR u₁).choose_spec (hy ▸ (hexR u₂).choose_spec)
    · obtain ⟨⟨a, b⟩, hab, hbw⟩ := Finset.mem_image.mp (Finset.mem_coe.mp w.2)
      dsimp only at hbw
      have hab' : (a, w.1) ∈ M := hbw ▸ hab
      have haL : a ∈ L := Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, w.1), hab', rfl⟩)
      exact ⟨⟨a, haL⟩, Subtype.ext (hM.2.1 a (hexR ⟨a, haL⟩).choose w.1
        (hexR ⟨a, haL⟩).choose_spec hab')⟩
  obtain ⟨N, hNverts, hNmatch⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
    (hG.disjoint.mono hLX hRY) (Equiv.ofBijective toR htoR_bij)
    (fun u ↦ (hM.1 (u.1, (hexR u).choose) (hexR u).choose_spec).2.2)
  exact ⟨N, hNmatch, hNverts ▸ Set.union_subset_union hMX'
    (hY'_cov.trans (Finset.coe_subset.mpr hMY'))⟩

end MendelsohnDulmage

/-! ### 5. Ergonomic Specializations on `ofBipartiteAdj` -/

section SumBipartiteSpecializations

variable {α β : Type*}

private lemma inlPreimage_sub_and_map [Fintype α] [DecidableEq α] [DecidableEq β]
    {H_sub : Finset α} {T : Finset (α ⊕ β)} (hT : T ⊆ H_sub.map .inl) :
    (Finset.univ.filter fun a : α ↦ Sum.inl a ∈ T) ⊆ H_sub ∧
      (Finset.univ.filter fun a : α ↦ Sum.inl a ∈ T).map .inl = T := by
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · have haH : (Sum.inl a : α ⊕ β) ∈ H_sub.map .inl := hT (mem_filter.mp ha).2
    simpa using haH
  · ext v
    rcases v with a | b
    · simp
    · simp only [mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false,
        false_iff]
      intro hbT
      have hbH : (Sum.inr b : α ⊕ β) ∈ H_sub.map .inl := hT hbT
      simp at hbH

/-- Right-side saturation criterion for `ofBipartiteAdj R`: the entire right part
`Set.range Sum.inr` is matchable if and only if there is an injective partner map `g : β → α`
satisfying `R (g b) b` for all `b : β`. -/
theorem isMatchable_range_inr_ofBipartiteAdj_iff (R : α → β → Prop) :
    IsMatchable (ofBipartiteAdj R) (Set.range Sum.inr) ↔
      ∃ g : β → α, Injective g ∧ ∀ b : β, R (g b) b := by
  rw [IsBipartiteWith.isMatchable_iff_exists_injective_right (isBipartiteWith_ofBipartiteAdj R)
    Set.Subset.rfl]
  constructor
  · rintro ⟨g, hg, hadj⟩
    have hex : ∀ b : β, ∃ a : α, (g ⟨.inr b, ⟨b, rfl⟩⟩).1 = .inl a :=
      fun b ↦ by obtain ⟨a, ha⟩ := (g ⟨.inr b, ⟨b, rfl⟩⟩).2; exact ⟨a, ha.symm⟩
    let g' : β → α := fun b ↦ (hex b).choose
    have hspec : ∀ b, (g ⟨.inr b, ⟨b, rfl⟩⟩).1 = .inl (g' b) := fun b ↦ (hex b).choose_spec
    refine ⟨g', fun b₁ b₂ heq ↦ ?_, fun b ↦ ?_⟩
    · have hsub : g ⟨.inr b₁, ⟨b₁, rfl⟩⟩ = g ⟨.inr b₂, ⟨b₂, rfl⟩⟩ :=
        Subtype.ext ((hspec b₁).trans (heq ▸ (hspec b₂).symm))
      exact Sum.inr.inj (congrArg Subtype.val (hg hsub))
    · have h := hadj ⟨.inr b, ⟨b, rfl⟩⟩
      rw [hspec b] at h
      exact h
  · rintro ⟨g, hg, hadj⟩
    have hex : ∀ w : Set.range (Sum.inr : β → α ⊕ β), ∃ b : β, .inr b = w.1 := fun w ↦ w.2
    let g' : Set.range (Sum.inr : β → α ⊕ β) → Set.range (Sum.inl : α → α ⊕ β) :=
      fun w ↦ ⟨.inl (g (hex w).choose), ⟨g (hex w).choose, rfl⟩⟩
    refine ⟨g', fun w₁ w₂ heq ↦ Subtype.ext ?_, fun w ↦ ?_⟩
    · have hinl := congrArg Subtype.val heq
      have hgb := hg (Sum.inl.inj hinl)
      exact (hex w₁).choose_spec.symm.trans (hgb ▸ (hex w₂).choose_spec)
    · rw [← (hex w).choose_spec]
      exact hadj (hex w).choose

/-- Hall's marriage criterion for a left subset `H_sub : Finset α` in `ofBipartiteAdj R` when
`α` and `β` are finite. -/
theorem isMatchable_image_inl_ofBipartiteAdj_iff [Finite α] [Fintype β] (R : α → β → Prop)
    (H_sub : Finset α) :
    IsMatchable (ofBipartiteAdj R) (Sum.inl '' (H_sub : Set α)) ↔
      ∀ S ⊆ H_sub, S.card ≤
        ((by classical exact (Finset.univ : Finset β).filter fun b ↦ ∃ a ∈ S, R a b :
          Finset β)).card := by
  classical
  cases nonempty_fintype α
  let X : Finset (α ⊕ β) := Finset.univ.map .inl
  let Y : Finset (α ⊕ β) := Finset.univ.map .inr
  have hG : (ofBipartiteAdj R).IsBipartiteWith (X : Set (α ⊕ β)) (Y : Set (α ⊕ β)) := by
    simpa [X, Y] using isBipartiteWith_ofBipartiteAdj R
  let H' : Finset (α ⊕ β) := H_sub.map .inl
  have hH' : H' ⊆ X := map_subset_map.mpr (subset_univ H_sub)
  have hcoe : (H' : Set (α ⊕ β)) = Sum.inl '' (H_sub : Set α) := by simp [H']
  rw [← hcoe, IsBipartiteWith.isMatchable_iff_forall_card_le_bipartiteNeighbors hG hH']
  constructor
  · intro h S hS
    have hle := h (S.map .inl) (map_subset_map.mpr hS)
    rwa [card_map, bipartiteNeighbors_ofBipartiteAdj, card_map] at hle
  · intro h T hT
    obtain ⟨hSH, hmap⟩ := inlPreimage_sub_and_map hT
    rw [← hmap, card_map, bipartiteNeighbors_ofBipartiteAdj, card_map]
    exact h _ hSH

/-- Sub-side Ore deficiency corollary on `ofBipartiteAdj R`: if every `S ⊆ H_sub` has
`|S| ≤ |N(S)| + d`, then `H_sub` contains a subset `B ⊆ H_sub` matchable in `ofBipartiteAdj R`
with `|H_sub| - d ≤ |B|` and `|H_sub| ≤ |B| + d`. -/
theorem exists_isMatchable_subset_ofBipartiteAdj_of_forall_card_le_add [Finite α] [Fintype β]
    (R : α → β → Prop) (H_sub : Finset α) {d : ℕ}
    (hd : ∀ S ⊆ H_sub, S.card ≤
      ((by classical exact (Finset.univ : Finset β).filter fun b ↦ ∃ a ∈ S, R a b :
        Finset β)).card + d) :
    ∃ B ⊆ H_sub, IsMatchable (ofBipartiteAdj R) (Sum.inl '' (B : Set α)) ∧
      H_sub.card - d ≤ B.card ∧ H_sub.card ≤ B.card + d := by
  classical
  cases nonempty_fintype α
  let X : Finset (α ⊕ β) := Finset.univ.map .inl
  let Y : Finset (α ⊕ β) := Finset.univ.map .inr
  have hG : (ofBipartiteAdj R).IsBipartiteWith (X : Set (α ⊕ β)) (Y : Set (α ⊕ β)) := by
    simpa [X, Y] using isBipartiteWith_ofBipartiteAdj R
  let H' : Finset (α ⊕ β) := H_sub.map .inl
  have hH' : H' ⊆ X := map_subset_map.mpr (subset_univ H_sub)
  have hd' : ∀ T ⊆ H', T.card ≤ (bipartiteNeighbors (ofBipartiteAdj R) Y T).card + d := by
    intro T hT
    obtain ⟨hSH, hmap⟩ := inlPreimage_sub_and_map hT
    rw [← hmap, card_map, bipartiteNeighbors_ofBipartiteAdj, card_map]
    exact hd _ hSH
  obtain ⟨B', hB'H', hB'M, hle₁, hle₂⟩ :=
    IsBipartiteWith.exists_isMatchable_subset_of_forall_card_le_add hG hH' hd'
  obtain ⟨hBH, hBmap⟩ := inlPreimage_sub_and_map hB'H'
  let B : Finset α := Finset.univ.filter fun a ↦ Sum.inl a ∈ B'
  have hBcard : B.card = B'.card := by rw [← hBmap, card_map]
  have hHcard : H_sub.card = H'.card := (card_map _).symm
  have hcoe : (B' : Set (α ⊕ β)) = Sum.inl '' (B : Set α) := by
    rw [← hBmap]
    simp [B]
  refine ⟨B, hBH, hcoe ▸ hB'M, ?_, ?_⟩ <;> omega

/-- Mendelsohn–Dulmage right-saturation specialization on `ofBipartiteAdj R`: if `A' : Finset α`
is matchable on the left and the entire right side `Set.range Sum.inr` is matchable, then there
exist a left subset `I : Finset α` with `A' ⊆ I` and `|I| = |β|` and an equivalence `φ : β ≃ I`
such that `R (φ b) b` holds for every `b : β`. -/
theorem exists_finset_card_eq_and_equiv_of_isMatchable_ofBipartiteAdj [Finite α] [Fintype β]
    {R : α → β → Prop} {A' : Finset α}
    (hA' : IsMatchable (ofBipartiteAdj R) (Sum.inl '' (A' : Set α)))
    (hRight : IsMatchable (ofBipartiteAdj R) (Set.range Sum.inr)) :
    ∃ (I : Finset α) (φ : β ≃ I),
      A' ⊆ I ∧ I.card = Fintype.card β ∧ ∀ b : β, R (φ b).1 b := by
  classical
  cases nonempty_fintype α
  have hA'sub : ((Sum.inl : α → α ⊕ β) '' (A' : Set α)) ⊆ Set.range (Sum.inl : α → α ⊕ β) :=
    Set.image_subset_range (Sum.inl : α → α ⊕ β) (A' : Set α)
  have hMD := isMatchable_union_of_isBipartiteWith (isBipartiteWith_ofBipartiteAdj R)
    hA'sub Set.Subset.rfl hA' hRight
  obtain ⟨M, hM, hcov⟩ := hMD
  let I : Finset α := Finset.univ.filter fun a ↦ Sum.inl a ∈ M.verts
  have hA'I : A' ⊆ I := by
    intro a ha
    refine mem_filter.mpr ⟨mem_univ a, hcov (Or.inl ⟨a, ha, rfl⟩)⟩
  have hex_left : ∀ b : β, ∃ a : α, M.Adj (.inr b) (.inl a) := by
    intro b
    obtain ⟨u, hadj, _⟩ := hM (hcov (Or.inr ⟨b, rfl⟩))
    rcases u with a | b'
    · exact ⟨a, hadj⟩
    · exact ((not_ofBipartiteAdj_adj_inr_inr R b b') hadj.adj_sub).elim
  have hex_right : ∀ a : I, ∃ b : β, M.Adj (.inl a.1) (.inr b) := by
    intro a
    obtain ⟨v, hadj, _⟩ := hM (mem_filter.mp a.2).2
    rcases v with a' | b
    · exact ((not_ofBipartiteAdj_adj_inl_inl R a.1 a') hadj.adj_sub).elim
    · exact ⟨b, hadj⟩
  let toLeft : β → I := fun b ↦
    ⟨(hex_left b).choose,
      mem_filter.mpr ⟨mem_univ _, M.edge_vert (hex_left b).choose_spec.symm⟩⟩
  let toRight : I → β := fun a ↦ (hex_right a).choose
  let φ : β ≃ I :=
    { toFun := toLeft
      invFun := toRight
      left_inv := fun b ↦ by
        have h₁ : M.Adj (.inl (toLeft b).1) (.inr b) := (hex_left b).choose_spec.symm
        have h₂ : M.Adj (.inl (toLeft b).1) (.inr (toRight (toLeft b))) :=
          (hex_right (toLeft b)).choose_spec
        exact Sum.inr.inj (hM.eq_of_adj_left h₂ h₁)
      right_inv := fun a ↦ Subtype.ext <| by
        have h₁ : M.Adj (.inr (toRight a)) (.inl a.1) := (hex_right a).choose_spec.symm
        have h₂ : M.Adj (.inr (toRight a)) (.inl (toLeft (toRight a)).1) :=
          (hex_left (toRight a)).choose_spec
        exact Sum.inl.inj (hM.eq_of_adj_left h₂ h₁) }
  have hcard : I.card = Fintype.card β := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr φ.symm
  refine ⟨I, φ, hA'I, hcard, fun b ↦ ?_⟩
  exact (hex_left b).choose_spec.adj_sub

end SumBipartiteSpecializations

end SimpleGraph

end Papers.arxiv_2606_16921
