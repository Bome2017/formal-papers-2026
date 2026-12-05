module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_16921.Defs
public import Papers.arxiv_2606_16921.GraphPrelims
public import Papers.arxiv_2606_16921.OddCycleShortening

/-!
# Edge-Ordered Graphs, Hyperedge Containment, and Outgoing `G!H`-Coverability Edges

This module defines the edge-ordered preceding subgraph `G^{(e)}`, the hyperedge two-edge
containment predicate `ContainsTwoEdgesOf`, finite matching construction helpers for `G!H` covers,
and proves Claim 3.11 of Eli Berger and Ron Holzman,
*A sharp bound on the integrality gap in the $3$-set cover problem* (`arXiv:2606.16921v1`).

## Main declarations

- **Edge-ordered preceding subgraph**:
  `Papers.arxiv_2606_16921.SimpleGraph.precedingSubgraph`,
  `Papers.arxiv_2606_16921.SimpleGraph.precedingSubgraph_def`,
  `Papers.arxiv_2606_16921.SimpleGraph.precedingSubgraph_adj_iff`,
  `Papers.arxiv_2606_16921.SimpleGraph.mem_edgeSet_precedingSubgraph_iff`,
  `Papers.arxiv_2606_16921.SimpleGraph.precedingSubgraph_le`,
  `Papers.arxiv_2606_16921.SimpleGraph.precedingSubgraph_mono`.
- **Two-edge containment in hyperedges**:
  `Papers.arxiv_2606_16921.SimpleGraph.ContainsTwoEdgesOf`,
  `Papers.arxiv_2606_16921.SimpleGraph.containsTwoEdgesOf_def`,
  `Papers.arxiv_2606_16921.SimpleGraph.containsTwoEdgesOf_iff`,
  `Papers.arxiv_2606_16921.SimpleGraph.ContainsTwoEdgesOf.mono`,
  `Papers.arxiv_2606_16921.SimpleGraph.ContainsTwoEdgesOf.of_adj_three`,
  `Papers.arxiv_2606_16921.SimpleGraph.ContainsTwoEdgesOf.exists_adj_of_three`.
- **`G!H` cover construction helpers**:
  `Papers.arxiv_2606_16921.SimpleGraph.isGHCoverable_of_insert_pm`,
  `Papers.arxiv_2606_16921.SimpleGraph.isGHCoverable_of_insert_edge_pm`,
  `Papers.arxiv_2606_16921.SimpleGraph.isGHCoverable_of_union_pm`.
- **Claim 3.11**:
  `Papers.arxiv_2606_16921.exists_out_edge_ghCoverable`.

## Source correspondence

Corresponds to Subsection 3.3 (`\label{cl:Out}`, lines 331–384) of
`3_cover.tex` (`arXiv:2606.16921v1`), under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16921

open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

namespace SimpleGraph

/-! ### 1. Edge-Ordered Graphs and Preceding Subgraphs -/

section PrecedingSubgraph

variable {V : Type*}

/-- For an edge-ordered simple graph `(G, lt)` and a reference edge `p : G.edgeSet`, the
preceding subgraph `G^{(p)}` consists of all edges `s(u, v) ∈ G.edgeSet` strictly preceding `p`
under `lt`. -/
@[expose] def precedingSubgraph (G : SimpleGraph V) (lt : G.edgeSet → G.edgeSet → Prop)
    (p : G.edgeSet) : SimpleGraph V where
  Adj u v := ∃ hp : s(u, v) ∈ G.edgeSet, lt ⟨s(u, v), hp⟩ p
  symm := ⟨fun {u v} ⟨hp, hlt⟩ ↦
    ⟨by simpa only [Sym2.eq_swap] using hp, by
      have heq : (⟨s(v, u), by simpa only [Sym2.eq_swap] using hp⟩ : G.edgeSet) = ⟨s(u, v), hp⟩ :=
        Subtype.ext Sym2.eq_swap
      rwa [heq]⟩⟩
  loopless := ⟨fun u ⟨hp, _⟩ ↦ G.loopless.irrefl u hp⟩

/-- Definitional equality for `Papers.arxiv_2606_16921.SimpleGraph.precedingSubgraph`. -/
lemma precedingSubgraph_def (G : SimpleGraph V) (lt : G.edgeSet → G.edgeSet → Prop)
    (p : G.edgeSet) :
    (precedingSubgraph G lt p).Adj =
      fun u v ↦ ∃ hp : s(u, v) ∈ G.edgeSet, lt ⟨s(u, v), hp⟩ p :=
  rfl

@[simp, grind =]
theorem precedingSubgraph_adj_iff (G : SimpleGraph V) (lt : G.edgeSet → G.edgeSet → Prop)
    (p : G.edgeSet) (u v : V) :
    (precedingSubgraph G lt p).Adj u v ↔ ∃ hp : s(u, v) ∈ G.edgeSet, lt ⟨s(u, v), hp⟩ p :=
  Iff.rfl

/-- Edge-set membership characterization for `precedingSubgraph`. -/
theorem mem_edgeSet_precedingSubgraph_iff (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) (p : G.edgeSet) (q : Sym2 V) :
    q ∈ (precedingSubgraph G lt p).edgeSet ↔ ∃ hq : q ∈ G.edgeSet, lt ⟨q, hq⟩ p := by
  induction q using Sym2.ind with
  | _ u v => exact precedingSubgraph_adj_iff G lt p u v

/-- The preceding subgraph `precedingSubgraph G lt p` is a subgraph of `G`. -/
theorem precedingSubgraph_le (G : SimpleGraph V) (lt : G.edgeSet → G.edgeSet → Prop)
    (p : G.edgeSet) : precedingSubgraph G lt p ≤ G :=
  fun _ _ ⟨hp, _⟩ ↦ hp

/-- Monotonicity of `precedingSubgraph` along a transitive edge relation. -/
theorem precedingSubgraph_mono {G : SimpleGraph V} {lt : G.edgeSet → G.edgeSet → Prop}
    [IsTrans G.edgeSet lt] {p₁ p₂ : G.edgeSet} (hle : lt p₁ p₂ ∨ p₁ = p₂) :
    precedingSubgraph G lt p₁ ≤ precedingSubgraph G lt p₂ := by
  intro u v ⟨hp, hlt⟩
  rcases hle with h12 | rfl
  · exact ⟨hp, _root_.trans hlt h12⟩
  · exact ⟨hp, hlt⟩

end PrecedingSubgraph

/-! ### 2. Two-Edge Containment in Hyperedges -/

section ContainsTwoEdges

variable {V : Type*}

/-- A set `e : Set V` contains at least two distinct edges of `G`. -/
@[expose] def ContainsTwoEdgesOf (G : SimpleGraph V) (e : Set V) : Prop :=
  ∃ p₁ p₂ : Sym2 V, p₁ ≠ p₂ ∧ p₁ ∈ G.edgeSet ∧ p₂ ∈ G.edgeSet ∧
    (∀ x ∈ p₁, x ∈ e) ∧ (∀ x ∈ p₂, x ∈ e)

/-- Definitional equality for `Papers.arxiv_2606_16921.SimpleGraph.ContainsTwoEdgesOf`. -/
lemma containsTwoEdgesOf_def (G : SimpleGraph V) (e : Set V) :
    ContainsTwoEdgesOf G e =
      (∃ p₁ p₂ : Sym2 V, p₁ ≠ p₂ ∧ p₁ ∈ G.edgeSet ∧ p₂ ∈ G.edgeSet ∧
        (∀ x ∈ p₁, x ∈ e) ∧ (∀ x ∈ p₂, x ∈ e)) := rfl

@[simp, grind =]
theorem containsTwoEdgesOf_iff (G : SimpleGraph V) (e : Set V) :
    ContainsTwoEdgesOf G e ↔
      ∃ p₁ p₂ : Sym2 V, p₁ ≠ p₂ ∧ p₁ ∈ G.edgeSet ∧ p₂ ∈ G.edgeSet ∧
        (∀ x ∈ p₁, x ∈ e) ∧ (∀ x ∈ p₂, x ∈ e) := Iff.rfl

/-- Monotonicity of `ContainsTwoEdgesOf` under subgraph inclusion. -/
theorem ContainsTwoEdgesOf.mono {G G' : SimpleGraph V} (hle : G ≤ G') {e : Set V}
    (h : ContainsTwoEdgesOf G e) : ContainsTwoEdgesOf G' e := by
  obtain ⟨p₁, p₂, hne, hp₁, hp₂, he₁, he₂⟩ := (containsTwoEdgesOf_iff G e).mp h
  exact (containsTwoEdgesOf_iff G' e).mpr
    ⟨p₁, p₂, hne, SimpleGraph.edgeSet_mono hle hp₁, SimpleGraph.edgeSet_mono hle hp₂, he₁, he₂⟩

/-- If `a` is `G`-adjacent to distinct vertices `b` and `d`, then `{a, b, d}` contains at least
two distinct edges of `G`. -/
theorem ContainsTwoEdgesOf.of_adj_three {G : SimpleGraph V} {a b d : V}
    (hab : G.Adj a b) (had : G.Adj a d) (hbd : b ≠ d) :
    ContainsTwoEdgesOf G {a, b, d} := by
  refine (containsTwoEdgesOf_iff G {a, b, d}).mpr ⟨s(a, b), s(a, d), ?_, hab, had, ?_, ?_⟩
  · intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hbd rfl
    · exact G.ne_of_adj had rfl
  · intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  · intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp

/-- If `{x, y, z}` contains at least two distinct edges of `G` and `z ∉ {x, y}`, then `z` is
`G`-adjacent to at least one of `x` or `y`. -/
theorem ContainsTwoEdgesOf.exists_adj_of_three {G : SimpleGraph V} {x y z : V}
    (h : ContainsTwoEdgesOf G {x, y, z}) (hzx : z ≠ x) (hzy : z ≠ y) :
    G.Adj x z ∨ G.Adj y z := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hxz_not, hyz_not⟩ := hnot
  obtain ⟨p₁, p₂, hne, hp₁, hp₂, he₁, he₂⟩ := (containsTwoEdgesOf_iff G {x, y, z}).mp h
  have h_eq_xy : ∀ p ∈ G.edgeSet, (∀ w ∈ p, w ∈ ({x, y, z} : Set V)) → p = s(x, y) := by
    intro p hp hep
    induction p using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := hp
      have hab_ne : a ≠ b := G.ne_of_adj hab
      have ha : a ∈ ({x, y, z} : Set V) := hep a (Sym2.mem_mk_left a b)
      have hb : b ∈ ({x, y, z} : Set V) := hep b (Sym2.mem_mk_right a b)
      have ha_ne_z : a ≠ z := by
        rintro rfl
        rcases hb with rfl | rfl | rfl
        · exact hxz_not hab.symm
        · exact hyz_not hab.symm
        · exact hab_ne rfl
      have hb_ne_z : b ≠ z := by
        rintro rfl
        rcases ha with rfl | rfl | rfl
        · exact hxz_not hab
        · exact hyz_not hab
        · exact hab_ne rfl
      rcases ha with rfl | rfl | rfl
      · rcases hb with rfl | rfl | rfl
        · exact (hab_ne rfl).elim
        · rfl
        · exact (hb_ne_z rfl).elim
      · rcases hb with rfl | rfl | rfl
        · exact Sym2.eq_swap
        · exact (hab_ne rfl).elim
        · exact (hb_ne_z rfl).elim
      · exact (ha_ne_z rfl).elim
  exact hne ((h_eq_xy p₁ hp₁ he₁).trans (h_eq_xy p₂ hp₂ he₂).symm)

end ContainsTwoEdges

/-! ### 3. `G!H`-Cover Construction Helpers from Perfect Matchings -/

section GHCoverHelpers

variable {V : Type*}

/-- If `e` has `ncard = 3` and `a ≠ b` both lie in `e`, then `e = {a, b, z}` for some `z`
distinct from `a` and `b`. -/
lemma exists_eq_triple_of_ncard_eq_three {e : Set V} (hcard : e.ncard = 3)
    {a b : V} (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) :
    ∃ z : V, z ≠ a ∧ z ≠ b ∧ e = {a, b, z} := by
  have hfin : e.Finite := Set.finite_of_ncard_pos (by omega)
  have hdiff_card : (e \ {a, b}).ncard = 1 := by
    have hsub : ({a, b} : Set V) ⊆ e := fun w hw ↦ by
      rcases hw with rfl | rfl
      · exact ha
      · exact hb
    rw [Set.ncard_sdiff hsub, Set.ncard_pair hab, hcard]
  obtain ⟨z, hz_eq⟩ := Set.ncard_eq_one.mp hdiff_card
  have hz_mem : z ∈ e \ {a, b} := by rw [hz_eq]; exact Set.mem_singleton z
  refine ⟨z, fun hza ↦ hz_mem.2 (Or.inl hza), fun hzb ↦ hz_mem.2 (Or.inr hzb), ?_⟩
  ext w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hw
    by_cases hwa : w = a
    · exact Or.inl hwa
    · by_cases hwb : w = b
      · exact Or.inr (Or.inl hwb)
      · have hw_diff : w ∈ e \ {a, b} := ⟨hw, fun h ↦ h.elim hwa hwb⟩
        rw [hz_eq, Set.mem_singleton_iff] at hw_diff
        exact Or.inr (Or.inr hw_diff)
  · rintro (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hz_mem.1

/-- The finite set of edges of `G` induced by a perfect matching `M` of `G.induce S`. -/
private noncomputable def pmFinset [Finite V] {G : SimpleGraph V} {S : Set V}
    (M : (G.induce S).Subgraph) : Finset (Sym2 V) := by
  classical
  exact (Set.toFinite M.edgeSet).toFinset.image (Sym2.map Subtype.val)

private lemma mem_pmFinset_edge [Finite V] {G : SimpleGraph V} {S : Set V}
    {M : (G.induce S).Subgraph} {p : Sym2 V} (hp : p ∈ pmFinset M) :
    ∃ q ∈ M.edgeSet, Sym2.map Subtype.val q = p := by
  classical
  change p ∈ (Set.toFinite M.edgeSet).toFinset.image (Sym2.map Subtype.val) at hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨q, (Set.Finite.mem_toFinset _).mp hq, rfl⟩

private lemma pmFinset_subset_edgeSet [Finite V] {G : SimpleGraph V} {S : Set V}
    (M : (G.induce S).Subgraph) :
    ∀ p ∈ pmFinset M, p ∈ G.edgeSet := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_pmFinset_edge hp
  induction q using Sym2.ind with
  | _ a b => exact M.adj_sub hq

private lemma pmFinset_pairwise_disjoint [Finite V] {G : SimpleGraph V} {S : Set V}
    {M : (G.induce S).Subgraph} (hM : M.IsPerfectMatching) :
    ((pmFinset M : Finset (Sym2 V)) : Set (Sym2 V)).Pairwise
      (fun p q ↦ ∀ v, v ∈ p → v ∉ q) := by
  intro p₁ hp₁ p₂ hp₂ hpne v hvp₁ hvp₂
  obtain ⟨q₁, hq₁, rfl⟩ := mem_pmFinset_edge (Finset.mem_coe.mp hp₁)
  obtain ⟨q₂, hq₂, rfl⟩ := mem_pmFinset_edge (Finset.mem_coe.mp hp₂)
  induction q₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction q₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have hadj₁ : M.Adj a₁ b₁ := hq₁
      have hadj₂ : M.Adj a₂ b₂ := hq₂
      have huniq := _root_.SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
      have hsub_eq : s(a₁, b₁) = s(a₂, b₂) := by
        rcases Sym2.mem_iff.mp hvp₁ with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hvp₂ with h2 | h2
        · have ha : a₁ = a₂ := Subtype.ext h2
          subst ha
          obtain ⟨_, _, hu⟩ := huniq a₁
          have hb : b₁ = b₂ := (hu b₁ hadj₁).trans (hu b₂ hadj₂).symm
          subst hb; rfl
        · have ha : a₁ = b₂ := Subtype.ext h2
          subst ha
          obtain ⟨_, _, hu⟩ := huniq a₁
          have hb : b₁ = a₂ := (hu b₁ hadj₁).trans (hu a₂ hadj₂.symm).symm
          subst hb; exact Sym2.eq_swap
        · have hb : b₁ = a₂ := Subtype.ext h2
          subst hb
          obtain ⟨_, _, hu⟩ := huniq b₁
          have ha : a₁ = b₂ := (hu a₁ hadj₁.symm).trans (hu b₂ hadj₂).symm
          subst ha; exact Sym2.eq_swap
        · have hb : b₁ = b₂ := Subtype.ext h2
          subst hb
          obtain ⟨_, _, hu⟩ := huniq b₁
          have ha : a₁ = a₂ := (hu a₁ hadj₁.symm).trans (hu a₂ hadj₂.symm).symm
          subst ha; rfl
      exact hpne (congrArg (Sym2.map Subtype.val) hsub_eq)

private lemma mem_pmFinset_iff [Finite V] {G : SimpleGraph V} {S : Set V}
    {M : (G.induce S).Subgraph} (hM : M.IsPerfectMatching) (v : V) :
    (∃ p ∈ pmFinset M, v ∈ p) ↔ v ∈ S := by
  classical
  constructor
  · rintro ⟨p, hp, hvp⟩
    obtain ⟨q, _, rfl⟩ := mem_pmFinset_edge hp
    induction q using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hvp with rfl | rfl
      · exact a.2
      · exact b.2
  · intro hvS
    obtain ⟨w, hadj, _⟩ :=
      _root_.SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM ⟨v, hvS⟩
    refine ⟨s(v, w.1), ?_, Sym2.mem_mk_left v w.1⟩
    change s(v, w.1) ∈ (Set.toFinite M.edgeSet).toFinset.image (Sym2.map Subtype.val)
    exact Finset.mem_image.mpr ⟨s(⟨v, hvS⟩, w), (Set.Finite.mem_toFinset _).mpr hadj, rfl⟩

/-- Extend a `G!H` cover of `A` by a perfect matching of `G.induce S` when `A` and `S` are
disjoint. -/
theorem isGHCoverable_of_union_pm [Finite V] {G : SimpleGraph V} {H : Hypergraph V}
    {U A S : Set V} (hA : IsGHCoverable G H A) (hdisj : Disjoint A S) (hU : U = A ∪ S)
    (hpm : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) :
    IsGHCoverable G H U := by
  classical
  obtain ⟨e₃, M₀, he₃, hcard3, hM₀G, hdisj_e₃, hpair₀, hA_cov⟩ := hA
  obtain ⟨M, hM⟩ := hpm
  refine ⟨e₃, M₀ ∪ pmFinset M, he₃, hcard3, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp₀ | hp₁
    · exact hM₀G p hp₀
    · exact pmFinset_subset_edgeSet M p hp₁
  · intro p hp v hvp hve₃
    rcases Finset.mem_union.mp hp with hp₀ | hp₁
    · exact hdisj_e₃ p hp₀ v hvp hve₃
    · have hvA : v ∈ A := (hA_cov v).mpr (Or.inl hve₃)
      have hvS : v ∈ S := (mem_pmFinset_iff hM v).mp ⟨p, hp₁, hvp⟩
      exact Set.disjoint_left.mp hdisj hvA hvS
  · intro p hp q hq hpq v hvp hvq
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp₀ | hp₁ <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hq₀ | hq₁
    · exact hpair₀ (Finset.mem_coe.mpr hp₀) (Finset.mem_coe.mpr hq₀) hpq v hvp hvq
    · have hvA : v ∈ A := (hA_cov v).mpr (Or.inr ⟨p, hp₀, hvp⟩)
      have hvS : v ∈ S := (mem_pmFinset_iff hM v).mp ⟨q, hq₁, hvq⟩
      exact Set.disjoint_left.mp hdisj hvA hvS
    · have hvS : v ∈ S := (mem_pmFinset_iff hM v).mp ⟨p, hp₁, hvp⟩
      have hvA : v ∈ A := (hA_cov v).mpr (Or.inr ⟨q, hq₀, hvq⟩)
      exact Set.disjoint_left.mp hdisj hvA hvS
    · exact pmFinset_pairwise_disjoint hM (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hq₁)
        hpq v hvp hvq
  · intro v
    rw [hU, Set.mem_union, hA_cov v, ← mem_pmFinset_iff hM v]
    simp only [Finset.mem_union]
    constructor
    · rintro ((h1 | ⟨p, hp, hvp⟩) | ⟨p, hp, hvp⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨p, Or.inl hp, hvp⟩
      · exact Or.inr ⟨p, Or.inr hp, hvp⟩
    · rintro (h1 | ⟨p, hp, hvp⟩)
      · exact Or.inl (Or.inl h1)
      · rcases hp with hp | hp
        · exact Or.inl (Or.inr ⟨p, hp, hvp⟩)
        · exact Or.inr ⟨p, hp, hvp⟩

/-- Build a `G!H` cover of `e₃ ∪ S` from a `3`-edge `e₃ ∈ E(H)` and a perfect matching of
`G.induce S` with `Disjoint e₃ S`. -/
theorem isGHCoverable_of_insert_pm [Finite V] {G : SimpleGraph V} {H : Hypergraph V}
    {U e₃ S : Set V} (he₃ : e₃ ∈ E(H)) (hcard3 : e₃.ncard = 3)
    (hdisj : Disjoint e₃ S) (hU : U = e₃ ∪ S)
    (hpm : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) :
    IsGHCoverable G H U := by
  have he₃_cov : IsGHCoverable G H e₃ :=
    ⟨e₃, ∅, he₃, hcard3, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, fun v ↦ by simp⟩
  exact isGHCoverable_of_union_pm he₃_cov hdisj hU hpm

/-- Build a `G!H` cover of `e₃ ∪ {a, b} ∪ S` from a `3`-edge `e₃ ∈ E(H)`, a `G`-edge `s(a, b)`,
and a perfect matching of `G.induce S` when `e₃`, `{a, b}`, and `S` are pairwise disjoint. -/
theorem isGHCoverable_of_insert_edge_pm [Finite V] {G : SimpleGraph V} {H : Hypergraph V}
    {U e₃ S : Set V} {a b : V} (he₃ : e₃ ∈ E(H)) (hcard3 : e₃.ncard = 3) (hab : G.Adj a b)
    (hdisj1 : Disjoint e₃ {a, b}) (hdisj2 : Disjoint (e₃ ∪ {a, b}) S)
    (hU : U = e₃ ∪ {a, b} ∪ S)
    (hpm : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) :
    IsGHCoverable G H U := by
  have hA_cov : IsGHCoverable G H (e₃ ∪ {a, b}) := by
    refine ⟨e₃, {s(a, b)}, he₃, hcard3, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact hab
    · intro p hp v hvp hve₃
      rw [Finset.mem_singleton] at hp
      subst hp
      have hv_ab : v ∈ ({a, b} : Set V) := by
        rcases Sym2.mem_iff.mp hvp with rfl | rfl <;> simp
      exact Set.disjoint_left.mp hdisj1 hve₃ hv_ab
    · intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_singleton] at hp hq
      exact (hpq (hp.trans hq.symm)).elim
    · intro v
      simp only [Set.mem_union, Finset.mem_singleton, exists_eq_left, Sym2.mem_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  exact isGHCoverable_of_union_pm hA_cov hdisj2 hU hpm

end GHCoverHelpers

end SimpleGraph

/-! ### 4. Claim 3.11 -/

section ClaimOut

open _root_.Papers.arxiv_2606_16921.SimpleGraph

variable {V : Type*}

/-- If a perfect matching `M` of `G.induce S` leaves a subset `C ⊆ S` of odd `ncard` inside `S`,
some edge of `M` crosses between `C` and `S \ C`. -/
private lemma exists_crossing_edge_of_odd_ncard [Finite V] {G : SimpleGraph V} {S C : Set V}
    (hCS : C ⊆ S) (hodd : Odd C.ncard)
    {M : (G.induce S).Subgraph} (hM : M.IsPerfectMatching) :
    ∃ u v : V, G.Adj u v ∧ u ∈ S \ C ∧ v ∈ C := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hno
  push Not at hno
  let CFin : Finset V := (Set.toFinite C).toFinset
  have hCFin : (CFin : Set V) = C := Set.Finite.coe_toFinset _
  have huniq := _root_.SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let m : V → Option V := fun v ↦
    if hv : v ∈ C then some ((huniq ⟨v, hCS hv⟩).choose).1 else none
  have hm_stay : ∀ v ∈ CFin, ∃ w ∈ CFin, m v = some w := by
    intro v hv
    have hvC : v ∈ C := hCFin ▸ Finset.mem_coe.mp hv
    let wS := (huniq ⟨v, hCS hvC⟩).choose
    have hadj : M.Adj ⟨v, hCS hvC⟩ wS := (huniq ⟨v, hCS hvC⟩).choose_spec.1
    have hwC : wS.1 ∈ C := by
      by_contra hwNotC
      exact hno wS.1 v (M.adj_sub hadj).symm ⟨wS.2, hwNotC⟩ hvC
    refine ⟨wS.1, Finset.mem_coe.mp (hCFin.symm ▸ hwC), ?_⟩
    dsimp only [m]
    rw [dite_eq_left hvC]
  have hm_match : G.IsMatchOn CFin m := by
    refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · by_cases ha : a ∈ C
      · dsimp only [m] at hab
        rw [dite_eq_left ha] at hab
        cases hab
        have hadj := (huniq ⟨a, hCS ha⟩).choose_spec.1
        obtain ⟨w', hwCFin, hmw⟩ := hm_stay a (Finset.mem_coe.mp (hCFin.symm ▸ ha))
        dsimp only [m] at hmw
        rw [dite_eq_left ha] at hmw
        cases hmw
        exact ⟨Finset.mem_coe.mp (hCFin.symm ▸ ha), hwCFin, M.adj_sub hadj⟩
      · dsimp only [m] at hab
        rw [dite_eq_right ha] at hab
        cases hab
    · by_cases ha : a ∈ C
      · dsimp only [m] at hab
        rw [dite_eq_left ha] at hab
        cases hab
        have hadj := (huniq ⟨a, hCS ha⟩).choose_spec.1
        obtain ⟨w₁, hwCFin, hmw⟩ := hm_stay a (Finset.mem_coe.mp (hCFin.symm ▸ ha))
        dsimp only [m] at hmw
        rw [dite_eq_left ha] at hmw
        have hw₁_eq : w₁ = ((huniq ⟨a, hCS ha⟩).choose).1 := (Option.some.inj hmw).symm
        subst hw₁_eq
        have hwC : ((huniq ⟨a, hCS ha⟩).choose).1 ∈ C := hCFin ▸ Finset.mem_coe.mp hwCFin
        have hback : (huniq ⟨((huniq ⟨a, hCS ha⟩).choose).1, hCS hwC⟩).choose = ⟨a, hCS ha⟩ :=
          ((huniq ⟨((huniq ⟨a, hCS ha⟩).choose).1, hCS hwC⟩).choose_spec.2
            ⟨a, hCS ha⟩ hadj.symm).symm
        dsimp only [m]
        rw [dite_eq_left hwC, hback]
      · dsimp only [m] at hab
        rw [dite_eq_right ha] at hab
        cases hab
  have heven : Even (_root_.SimpleGraph.matchedOn CFin m) :=
    _root_.SimpleGraph.even_matchedOn hm_match
  have hfull : _root_.SimpleGraph.matchedOn CFin m = CFin.card := by
    rw [_root_.SimpleGraph.matchedOn_def]
    congr 1
    ext v
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hv
    obtain ⟨w', _, hmw⟩ := hm_stay v hv
    simp [hmw]
  rw [hfull, ← Set.ncard_coe_finset, hCFin] at heven
  exact Nat.not_even_iff_odd.mpr hodd heven

/-- In `Fin (2 * m + 3)`, if a predicate `P` holds at some `i₁` and fails at some `i₂`, there is
an index `i` where `P i` holds and `P (i + 1)` fails. -/
private lemma exists_fin_true_false_succ {m : ℕ} (P : Fin (2 * m + 3) → Prop)
    (h1 : ∃ i, P i) (h2 : ∃ i, ¬ P i) :
    ∃ i : Fin (2 * m + 3), P i ∧ ¬ P (i + 1) := by
  obtain ⟨i₁, hi₁⟩ := h1
  obtain ⟨i₂, hi₂⟩ := h2
  suffices hstep : ∀ (d : ℕ) (j : Fin (2 * m + 3)),
      P j → ¬ P (j + ⟨d % (2 * m + 3), Nat.mod_lt _ (by omega)⟩) →
      ∃ i : Fin (2 * m + 3), P i ∧ ¬ P (i + 1) by
    have hfin : (⟨(i₂ - i₁).1 % (2 * m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 3)) =
        i₂ - i₁ := Fin.ext (Nat.mod_eq_of_lt (i₂ - i₁).2)
    refine hstep (i₂ - i₁).1 i₁ hi₁ ?_
    rwa [hfin, add_sub_cancel]
  intro d
  induction d with
  | zero =>
    intro j hj hnj
    have h0 : (⟨0 % (2 * m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 3)) = 0 :=
      Fin.ext (Nat.zero_mod _)
    rw [h0, add_zero] at hnj
    exact (hnj hj).elim
  | succ d ih =>
    intro j hj hnj
    let s : Fin (2 * m + 3) := ⟨d % (2 * m + 3), Nat.mod_lt _ (by omega)⟩
    have hs1 : (⟨(d + 1) % (2 * m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 3)) = s + 1 := by
      ext
      change (d + 1) % (2 * m + 3) = (d % (2 * m + 3) + 1 % (2 * m + 3)) % (2 * m + 3)
      rw [Nat.add_mod]
    by_cases hjs : P (j + s)
    · refine ⟨j + s, hjs, ?_⟩
      rwa [add_assoc, ← hs1]
    · exact ih j hj hjs

/-- Index arithmetic on `Fin (2 * m + 3)`: if `k ≠ i`, `k ≠ i + 1`, `k ≠ i + 2`, `k ≠ i - 1`,
then `k` is not cyclically adjacent to `i` or `i + 1`. -/
private lemma fin_not_adj_of_ne_four {m : ℕ} {i k : Fin (2 * m + 3)}
    (hk0 : k ≠ i) (hk1 : k ≠ i + 1) (hk2 : k ≠ i + 2) (hkm1 : k ≠ i - 1) :
    (k ≠ i + 1 ∧ i ≠ k + 1) ∧ (k ≠ i + 1 + 1 ∧ i + 1 ≠ k + 1) := by
  have h11 : (1 : Fin (2 * m + 3)) + 1 = 2 := by ext; rfl
  refine ⟨⟨hk1, fun h ↦ hkm1 (eq_sub_of_add_eq h.symm)⟩,
    ⟨by rwa [add_assoc, h11], fun h ↦ hk0 (add_right_cancel h.symm)⟩⟩

/-- **Claim 3.11**: Let `G` be a finite factor-critical graph and `H` a
hypergraph on `V` such that every hyperedge of `H` contains at least two edges of `G`. Let `c` be
an induced odd cycle in `G` whose vertex set is not `G!H` coverable and whose edges all lie in
`threeShadow H`. Given an edge `u₁v₁ ∈ E(G)` with `u₁ ∉ Set.range c` and `v₁ ∈ Set.range c`,
there exists an edge `u₂v₂ ∈ E(G)` with `u₂ ∉ Set.range c`, `v₂ ∈ Set.range c`, `u₂ ≠ u₁`, and
`Set.range c ∪ {u₁, u₂}` `G!H` coverable. -/
theorem exists_out_edge_ghCoverable {V : Type*} [Finite V] {G : SimpleGraph V}
    {H : Hypergraph V} (hfc : G.IsFactorCritical)
    (htwo : ∀ e ∈ E(H), ContainsTwoEdgesOf G e)
    {m : ℕ} {c : Fin (2 * m + 3) → V} (hc : IsInducedOddCycle G m c)
    (hnot_cov : ¬ IsGHCoverable G H (Set.range c))
    (hcycle_shad : ∀ i : Fin (2 * m + 3), s(c i, c (i + 1)) ∈ threeShadow H)
    {u₁ v₁ : V} (hadj1 : G.Adj u₁ v₁) (hu₁ : u₁ ∉ Set.range c) (hv₁ : v₁ ∈ Set.range c) :
    ∃ u₂ v₂ : V, G.Adj u₂ v₂ ∧ u₂ ∉ Set.range c ∧ v₂ ∈ Set.range c ∧ u₂ ≠ u₁ ∧
      IsGHCoverable G H (Set.range c ∪ {u₁, u₂}) := by
  have h_succ_two : ∀ r : Fin (2 * m + 3), (r + 1) + 1 = r + 2 := by
    intro r
    rw [add_assoc]
    congr 1
  have hz_ex : ∀ i : Fin (2 * m + 3),
      ∃ z : V, z ∉ Set.range c ∧ {c i, c (i + 1), z} ∈ E(H) ∧
        (G.Adj (c i) z ∨ G.Adj (c (i + 1)) z) := by
    intro i
    obtain ⟨hne, e, he, hcard3, hci_e, hci1_e⟩ := mk_mem_threeShadow_iff.mp (hcycle_shad i)
    obtain ⟨z, hzi, hzi1, he_eq⟩ := exists_eq_triple_of_ncard_eq_three hcard3 hci_e hci1_e hne
    have he_triple : {c i, c (i + 1), z} ∈ E(H) := he_eq ▸ he
    have hadj_z : G.Adj (c i) z ∨ G.Adj (c (i + 1)) z :=
      (htwo _ he_triple).exists_adj_of_three hzi hzi1
    refine ⟨z, fun hz_range ↦ ?_, he_triple, hadj_z⟩
    obtain ⟨k, rfl⟩ := hz_range
    have hki : k ≠ i := fun h ↦ hzi (congrArg c h)
    have hki1 : k ≠ i + 1 := fun h ↦ hzi1 (congrArg c h)
    by_cases hki2 : k = i + 2
    · subst hki2
      have hcard_t : ({c i, c (i + 1), c (i + 2)} : Set V).ncard = 3 := by
        rw [← he_eq]; exact hcard3
      have hdisj : Disjoint ({c i, c (i + 1), c (i + 2)} : Set V)
          (Set.range c \ {c i, c (i + 1), c (i + 2)}) := disjoint_sdiff_self_right
      have hunion : Set.range c =
          {c i, c (i + 1), c (i + 2)} ∪ (Set.range c \ {c i, c (i + 1), c (i + 2)}) := by
        refine (Set.union_sdiff_cancel ?_).symm
        rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
      exact hnot_cov (isGHCoverable_of_insert_pm he_triple hcard_t hdisj hunion
        (hc.toIsOddCycle.exists_perfectMatching_erase_three_consecutive i))
    · by_cases hkim1 : k = i - 1
      · subst hkim1
        have hi_eq : (i - 1) + 1 = i := sub_add_cancel i 1
        have hi1_eq : (i - 1) + 2 = i + 1 := by rw [← h_succ_two, hi_eq]
        have htrip_eq : ({c i, c (i + 1), c (i - 1)} : Set V) =
            {c (i - 1), c ((i - 1) + 1), c ((i - 1) + 2)} := by
          rw [hi_eq, hi1_eq]
          ext w
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        have he_t' : {c (i - 1), c ((i - 1) + 1), c ((i - 1) + 2)} ∈ E(H) := htrip_eq ▸ he_triple
        have hcard_t : ({c (i - 1), c ((i - 1) + 1), c ((i - 1) + 2)} : Set V).ncard = 3 := by
          rw [← htrip_eq, ← he_eq]; exact hcard3
        have hdisj : Disjoint ({c (i - 1), c ((i - 1) + 1), c ((i - 1) + 2)} : Set V)
            (Set.range c \ {c (i - 1), c ((i - 1) + 1), c ((i - 1) + 2)}) :=
          disjoint_sdiff_self_right
        have hunion : Set.range c =
            {c (i - 1), c ((i - 1) + 1), c ((i - 1) + 2)} ∪
              (Set.range c \ {c (i - 1), c ((i - 1) + 1), c ((i - 1) + 2)}) := by
          refine (Set.union_sdiff_cancel ?_).symm
          rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
        exact hnot_cov (isGHCoverable_of_insert_pm he_t' hcard_t hdisj hunion
          (hc.toIsOddCycle.exists_perfectMatching_erase_three_consecutive (i - 1)))
      · obtain ⟨hn1, hn2⟩ := fin_not_adj_of_ne_four hki hki1 hki2 hkim1
        rcases hadj_z with hadj_ik | hadj_i1k
        · exact absurd (hc.no_chord hadj_ik) (not_or.mpr hn1)
        · exact absurd (hc.no_chord hadj_i1k) (not_or.mpr hn2)
  let z : Fin (2 * m + 3) → V := fun i ↦ (hz_ex i).choose
  have hz_spec : ∀ i : Fin (2 * m + 3),
      z i ∉ Set.range c ∧ {c i, c (i + 1), z i} ∈ E(H) ∧
        (G.Adj (c i) (z i) ∨ G.Adj (c (i + 1)) (z i)) :=
    fun i ↦ (hz_ex i).choose_spec
  have hcover_from_consec : ∀ (i : Fin (2 * m + 3)) {p q a u₂ v₂ : V},
      G.Adj u₂ v₂ → a ∉ Set.range c → u₂ ∉ Set.range c → u₂ ≠ a →
      p ≠ q →
      ({c i, c (i + 1), c (i + 2)} : Set V) = {p, q, v₂} →
      {p, q, a} ∈ E(H) →
      IsGHCoverable G H (Set.range c ∪ {a, u₂}) := by
    intro i p q a u₂ v₂ hu₂v₂ ha_out hu₂_out hu₂_ne hpq hset_eq heH
    have hv₂_in : v₂ ∈ Set.range c := by
      have hv₂_mem : v₂ ∈ ({c i, c (i + 1), c (i + 2)} : Set V) := by
        rw [hset_eq]; simp
      rcases hv₂_mem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    have hp_in : p ∈ Set.range c := by
      have hp_mem : p ∈ ({c i, c (i + 1), c (i + 2)} : Set V) := by
        rw [hset_eq]; simp
      rcases hp_mem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    have hq_in : q ∈ Set.range c := by
      have hq_mem : q ∈ ({c i, c (i + 1), c (i + 2)} : Set V) := by
        rw [hset_eq]; simp
      rcases hq_mem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨ip, rfl⟩ := hp_in
    obtain ⟨iq, rfl⟩ := hq_in
    obtain ⟨iv₂, rfl⟩ := hv₂_in
    have hcard3 : ({c ip, c iq, a} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hpq, fun h : c ip = a ↦ ha_out ⟨ip, h⟩⟩),
        Set.ncard_pair (fun h : c iq = a ↦ ha_out ⟨iq, h⟩)]
    have hc3 : ({c i, c (i + 1), c (i + 2)} : Set V).ncard = 3 := by
      have h01 : c i ≠ c (i + 1) := G.ne_of_adj (hc.toIsOddCycle.adj_succ i)
      have h02 : c i ≠ c (i + 2) := fun h ↦ by
        have hi2 : i = i + 2 := hc.toIsOddCycle.injective h
        have h20 : (2 : Fin (2 * m + 3)) = 0 := by
          calc (2 : Fin (2 * m + 3)) = (i + 2) - i := (add_sub_cancel_left i 2).symm
            _ = i - i := by rw [← hi2]
            _ = 0 := sub_self i
        have hv := congrArg Fin.val h20
        change 2 % (2 * m + 3) = 0 at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      have h12 : c (i + 1) ≠ c (i + 2) := by
        rw [← h_succ_two]; exact G.ne_of_adj (hc.toIsOddCycle.adj_succ (i + 1))
      rw [Set.ncard_insert_of_notMem (by simp [h01, h02]), Set.ncard_pair h12]
    have h_all_ne : c ip ≠ c iq ∧ c ip ≠ c iv₂ ∧ c iq ≠ c iv₂ := by
      have hc3' := hc3
      rw [hset_eq] at hc3'
      refine ⟨hpq, fun hpv ↦ ?_, fun hqv ↦ ?_⟩
      · have hset2 : ({c ip, c iq, c iv₂} : Set V) = {c ip, c iq} := by
          rw [← hpv]; ext; simp; tauto
        rw [hset2, Set.ncard_pair hpq] at hc3'
        omega
      · have hset2 : ({c ip, c iq, c iv₂} : Set V) = {c ip, c iq} := by
          rw [← hqv]; ext; simp
        rw [hset2, Set.ncard_pair hpq] at hc3'
        omega
    have hdisj1 : Disjoint ({c ip, c iq, a} : Set V) {u₂, c iv₂} := by
      rw [Set.disjoint_left]
      rintro w hw1 hw2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 hw2
      rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2
      · exact hu₂_out ⟨ip, h1.symm.trans h2⟩
      · exact h_all_ne.2.1 (h1.symm.trans h2)
      · exact hu₂_out ⟨iq, h1.symm.trans h2⟩
      · exact h_all_ne.2.2 (h1.symm.trans h2)
      · exact hu₂_ne (h2.symm.trans h1)
      · exact ha_out ⟨iv₂, h2.symm.trans h1⟩
    have hdisj2 : Disjoint (({c ip, c iq, a} : Set V) ∪ {u₂, c iv₂})
        (Set.range c \ {c i, c (i + 1), c (i + 2)}) := by
      rw [Set.disjoint_left]
      rintro w hw ⟨hw_range, hw_not⟩
      rw [hset_eq] at hw_not
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw_not
      rcases hw with (rfl | rfl | rfl) | (rfl | rfl)
      · exact hw_not (Or.inl rfl)
      · exact hw_not (Or.inr (Or.inl rfl))
      · exact ha_out hw_range
      · exact hu₂_out hw_range
      · exact hw_not (Or.inr (Or.inr rfl))
    have hunion : Set.range c ∪ {a, u₂} =
        ({c ip, c iq, a} ∪ {u₂, c iv₂}) ∪ (Set.range c \ {c i, c (i + 1), c (i + 2)}) := by
      ext w
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
      constructor
      · rintro (hwc | rfl | rfl)
        · by_cases hwt : w ∈ ({c i, c (i + 1), c (i + 2)} : Set V)
          · rw [hset_eq] at hwt
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwt
            rcases hwt with rfl | rfl | rfl
            · exact Or.inl (Or.inl (Or.inl rfl))
            · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
            · exact Or.inl (Or.inr (Or.inr rfl))
          · exact Or.inr ⟨hwc, hwt⟩
        · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
        · exact Or.inl (Or.inr (Or.inl rfl))
      · rintro (((rfl | rfl | rfl) | (rfl | rfl)) | ⟨hwc, _⟩)
        · exact Or.inl ⟨ip, rfl⟩
        · exact Or.inl ⟨iq, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨iv₂, rfl⟩
        · exact Or.inl hwc
    exact isGHCoverable_of_insert_edge_pm heH hcard3 hu₂v₂ hdisj1 hdisj2 hunion
      (hc.toIsOddCycle.exists_perfectMatching_erase_three_consecutive i)
  by_cases hcase1 : ∀ i : Fin (2 * m + 3), z i = u₁
  · obtain ⟨M₁, hM₁⟩ := hfc u₁
    have hsub_compl : Set.range c ⊆ ({u₁} : Set V)ᶜ :=
      fun w hw hwu ↦ hu₁ (hwu ▸ hw)
    obtain ⟨u₂, v₂, hadj2, hu₂_diff, hv₂⟩ :=
      exists_crossing_edge_of_odd_ncard hsub_compl hc.toIsOddCycle.odd_ncard hM₁
    have hu₂_ne : u₂ ≠ u₁ := hu₂_diff.1
    have hu₂_out : u₂ ∉ Set.range c := hu₂_diff.2
    obtain ⟨j, rfl⟩ := hv₂
    let i : Fin (2 * m + 3) := j - 2
    have hi2 : c (i + 2) = c j := by congr 1; exact sub_add_cancel j 2
    refine ⟨u₂, c j, hadj2, hu₂_out, ⟨j, rfl⟩, hu₂_ne, ?_⟩
    have hset_eq : ({c i, c (i + 1), c (i + 2)} : Set V) = {c i, c (i + 1), c j} := by
      rw [hi2]
    have heH : {c i, c (i + 1), u₁} ∈ E(H) := by
      simpa only [hcase1 i] using (hz_spec i).2.1
    exact hcover_from_consec i hadj2 hu₁ hu₂_out hu₂_ne
      (G.ne_of_adj (hc.toIsOddCycle.adj_succ i)) hset_eq heH
  · by_cases hcase2 : ∀ i : Fin (2 * m + 3), z i ≠ u₁
    · obtain ⟨j, rfl⟩ := hv₁
      let i : Fin (2 * m + 3) := j - 2
      have hi2 : c (i + 2) = c j := by congr 1; exact sub_add_cancel j 2
      let u₂ := z i
      have hu₂_out : u₂ ∉ Set.range c := (hz_spec i).1
      have hu₂_ne : u₂ ≠ u₁ := hcase2 i
      have hset_eq : ({c i, c (i + 1), c (i + 2)} : Set V) = {c i, c (i + 1), c j} := by
        rw [hi2]
      have hunion_comm : Set.range c ∪ {u₁, u₂} = Set.range c ∪ {u₂, u₁} := by
        rw [Set.pair_comm]
      rcases (hz_spec i).2.2 with hadj_ci | hadj_ci1
      · refine ⟨u₂, c i, hadj_ci.symm, hu₂_out, ⟨i, rfl⟩, hu₂_ne, ?_⟩
        rw [hunion_comm]
        exact hcover_from_consec i hadj1 hu₂_out hu₁ hu₂_ne.symm
          (G.ne_of_adj (hc.toIsOddCycle.adj_succ i)) hset_eq (hz_spec i).2.1
      · refine ⟨u₂, c (i + 1), hadj_ci1.symm, hu₂_out, ⟨i + 1, rfl⟩, hu₂_ne, ?_⟩
        rw [hunion_comm]
        exact hcover_from_consec i hadj1 hu₂_out hu₁ hu₂_ne.symm
          (G.ne_of_adj (hc.toIsOddCycle.adj_succ i)) hset_eq (hz_spec i).2.1
    · push Not at hcase1 hcase2
      obtain ⟨i, hzi_eq, hzi1_ne⟩ := exists_fin_true_false_succ (fun r ↦ z r = u₁) hcase2 hcase1
      let x := c i
      let y := c (i + 1)
      let v := c (i + 2)
      let u₂ := z (i + 1)
      have hv_eq : v = c ((i + 1) + 1) := by dsimp [v]; rw [h_succ_two]
      have hu₂_out : u₂ ∉ Set.range c := (hz_spec (i + 1)).1
      have hu₂_ne : u₂ ≠ u₁ := hzi1_ne
      have he_xy : {x, y, u₁} ∈ E(H) := by
        simpa only [x, y, hzi_eq] using (hz_spec i).2.1
      have hadj_xy_u1 : G.Adj x u₁ ∨ G.Adj y u₁ := by
        simpa only [x, y, hzi_eq] using (hz_spec i).2.2
      have he_yv : {y, v, u₂} ∈ E(H) := by
        simpa only [y, hv_eq, u₂] using (hz_spec (i + 1)).2.1
      have hadj_yv_u2 : G.Adj y u₂ ∨ G.Adj v u₂ := by
        simpa only [y, hv_eq, u₂] using (hz_spec (i + 1)).2.2
      have hunion_comm : Set.range c ∪ {u₁, u₂} = Set.range c ∪ {u₂, u₁} := by
        rw [Set.pair_comm]
      by_cases hxu1 : G.Adj x u₁
      · have hset_x : ({c i, c (i + 1), c (i + 2)} : Set V) = {y, v, x} := by
          dsimp [x, y, v]
          ext a
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        rcases hadj_yv_u2 with hyu2 | hvu2
        · refine ⟨u₂, y, hyu2.symm, hu₂_out, ⟨i + 1, rfl⟩, hu₂_ne, ?_⟩
          rw [hunion_comm]
          exact hcover_from_consec i hxu1.symm hu₂_out hu₁ hu₂_ne.symm
            (by rw [hv_eq]; exact G.ne_of_adj (hc.toIsOddCycle.adj_succ (i + 1))) hset_x he_yv
        · refine ⟨u₂, v, hvu2.symm, hu₂_out, ⟨i + 2, rfl⟩, hu₂_ne, ?_⟩
          rw [hunion_comm]
          exact hcover_from_consec i hxu1.symm hu₂_out hu₁ hu₂_ne.symm
            (by rw [hv_eq]; exact G.ne_of_adj (hc.toIsOddCycle.adj_succ (i + 1))) hset_x he_yv
      · by_cases hvu2 : G.Adj v u₂
        · have hset_v : ({c i, c (i + 1), c (i + 2)} : Set V) = {x, y, v} := rfl
          refine ⟨u₂, v, hvu2.symm, hu₂_out, ⟨i + 2, rfl⟩, hu₂_ne, ?_⟩
          exact hcover_from_consec i hvu2.symm hu₁ hu₂_out hu₂_ne
            (G.ne_of_adj (hc.toIsOddCycle.adj_succ i)) hset_v he_xy
        · have hyu1 : G.Adj y u₁ := hadj_xy_u1.resolve_left hxu1
          have hyu2 : G.Adj y u₂ := hadj_yv_u2.resolve_right hvu2
          let w := c (i + 3)
          have hw_eq : w = c ((i + 2) + 1) := by
            dsimp [w]
            congr 1
            rw [add_assoc]
            congr 1
          have hvw_ne : v ≠ w := by
            rw [hw_eq]; exact G.ne_of_adj (hc.toIsOddCycle.adj_succ (i + 2))
          have hset_y : ({c (i + 1), c ((i + 1) + 1), c ((i + 1) + 2)} : Set V) =
              {v, w, y} := by
            have h1 : c ((i + 1) + 1) = v := hv_eq.symm
            have h2 : c ((i + 1) + 2) = w := by
              rw [hw_eq]; congr 1
              rw [add_assoc, add_comm (1 : Fin (2 * m + 3)) 2, ← add_assoc]
            rw [h1, h2]
            ext a
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          by_cases hzi2 : z (i + 2) = u₁
          · have he_vw : {v, w, u₁} ∈ E(H) := by
              simpa only [v, hw_eq, hzi2] using (hz_spec (i + 2)).2.1
            refine ⟨u₂, y, hyu2.symm, hu₂_out, ⟨i + 1, rfl⟩, hu₂_ne, ?_⟩
            exact hcover_from_consec (i + 1) hyu2.symm hu₁ hu₂_out hu₂_ne
              hvw_ne hset_y he_vw
          · let u₃ := z (i + 2)
            have hu₃_out : u₃ ∉ Set.range c := (hz_spec (i + 2)).1
            have hu₃_ne : u₃ ≠ u₁ := hzi2
            have he_vw : {v, w, u₃} ∈ E(H) := by
              simpa only [v, hw_eq, u₃] using (hz_spec (i + 2)).2.1
            have hadj_vw_u3 : G.Adj v u₃ ∨ G.Adj w u₃ := by
              simpa only [v, hw_eq, u₃] using (hz_spec (i + 2)).2.2
            have hunion_comm3 : Set.range c ∪ {u₁, u₃} = Set.range c ∪ {u₃, u₁} := by
              rw [Set.pair_comm]
            rcases hadj_vw_u3 with hvu3 | hwu3
            · refine ⟨u₃, v, hvu3.symm, hu₃_out, ⟨i + 2, rfl⟩, hu₃_ne, ?_⟩
              rw [hunion_comm3]
              exact hcover_from_consec (i + 1) hyu1.symm hu₃_out hu₁ hu₃_ne.symm
                hvw_ne hset_y he_vw
            · refine ⟨u₃, w, hwu3.symm, hu₃_out, ⟨i + 3, rfl⟩, hu₃_ne, ?_⟩
              rw [hunion_comm3]
              exact hcover_from_consec (i + 1) hyu1.symm hu₃_out hu₁ hu₃_ne.symm
                hvw_ne hset_y he_vw

end ClaimOut

end Papers.arxiv_2606_16921
