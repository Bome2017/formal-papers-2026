module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Patryk Morawski, Yuval
   Wigderson, "The critical probability for percolation on finite graphs", arXiv:2608.19145,
   https://arxiv.org/abs/2608.19145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19145.SpectralWeights
public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Data.Set.Card

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Deferred-Decision Iterative Exploration and Prefix-Atom Conditioning

This module formalizes the finite-cluster deferred-decision exploration loop and product-measure
prefix conditioning used in the proofs of `thm:main large lambda` and `thm:main avg degree` in
Christoph–Morawski–Wigderson (`arXiv:2608.19145`, `alternative.tex`, Section 4) under standard
Lean axioms.

## Main declarations

- **Finite bond clusters and boundary localization**: `clusterFinset`, `clusterFinset_def`,
  `mem_clusterFinset`, `clusterFinset_card_eq_ncard`, `self_mem_clusterFinset`,
  `clusterFinset_nonempty`, `cluster_eq_ncard`,
  `exists_component_ncard_ge_iff_exists_clusterFinset_card_ge`, `edgeTouch`, `edgeTouch_def`,
  `clusterFinset_eq_iff`, `restrictConfig`, `restrictConfig_def`,
  `clusterFinset_eq_image_induce_compl`.
- **Deferred-decision state machine**: `IterState`, `removedOfHistory`, `initState`, `iterStep`,
  `iterRun`, `iterRun_nowin_eq_true_of_forall_clusterFinset`,
  `iterRun_nowin_eq_true_of_forall_component`, `no_giant_subset_iterRun_nowin`.
- **Prefix atoms, conditioning, and iteration bound**: `iterAtom`, `iterAtom_length`,
  `iterAtom_boundary_false`, `iterAtom_mem_iff_of_agree_on_edgeTouch`, `iterAtom_invariant`,
  `bondMeasure_real_inter_restrictConfig_eq`, `bondMeasure_real_inter_clusterFinset_eq`,
  `bondMeasure_real_iterAtom_inter_clusterFinset_eq`, `iterRun_active_and_fail_measureReal_le`,
  `iterRun_nowin_measureReal_le`.
-/

public section

namespace Papers.arxiv_2608_19145

open MeasureTheory ProbabilityTheory unitInterval

private lemma sym2_map_injective' {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      change s(f a₁, f b₁) = s(f a₂, f b₂) at h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf h1, hf h2]
      · rw [hf h1, hf h2, Sym2.eq_swap]

/-! ### 1. Finite Bond Clusters, Boundary Edges, and Induced Restriction -/

section ClusterLocalization

/-- Finite bond percolation cluster of vertex `v` in configuration `ω : G.edgeSet → Bool` on a
finite graph `G`. -/
noncomputable def clusterFinset {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (v : V) : Finset V :=
  (Set.toFinite (G.bondCluster ω v)).toFinset

/-- Definitional expansion of `clusterFinset`. -/
theorem clusterFinset_def {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (v : V) :
    clusterFinset G ω v = (Set.toFinite (G.bondCluster ω v)).toFinset :=
  (rfl)

/-- Membership in `clusterFinset G ω v` characterizes reachability from `v` in `G.bondOpenGraph
ω`. -/
@[simp]
theorem mem_clusterFinset {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (v u : V) :
    u ∈ clusterFinset G ω v ↔ (G.bondOpenGraph ω).Reachable v u := by
  simp [clusterFinset_def]

/-- Coercion of `clusterFinset G ω v` to `Set V` equals `G.bondCluster ω v`. -/
@[simp]
theorem coe_clusterFinset {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (v : V) :
    (clusterFinset G ω v : Set V) = G.bondCluster ω v := by
  simp [clusterFinset_def]

/-- Every vertex belongs to its own `clusterFinset`. -/
theorem self_mem_clusterFinset {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (v : V) :
    v ∈ clusterFinset G ω v :=
  (mem_clusterFinset G ω v v).mpr (SimpleGraph.Reachable.refl v)

/-- Every `clusterFinset` is nonempty. -/
theorem clusterFinset_nonempty {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (v : V) :
    (clusterFinset G ω v).Nonempty :=
  ⟨v, self_mem_clusterFinset G ω v⟩

/-- Cardinality of `clusterFinset G ω v` equals `(G.bondCluster ω v).ncard`. -/
theorem clusterFinset_card_eq_ncard {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (v : V) :
    (clusterFinset G ω v).card = (G.bondCluster ω v).ncard := by
  rw [clusterFinset_def, Set.ncard_eq_toFinset_card]

/-- Support of the connected component of `v` in `G.bondOpenGraph ω` equals `G.bondCluster ω
v`. -/
theorem connectedComponentMk_supp_eq_bondCluster {V : Type*} (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (v : V) :
    ((G.bondOpenGraph ω).connectedComponentMk v).supp = G.bondCluster ω v := by
  ext u
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq, SimpleGraph.mem_bondCluster]
  exact SimpleGraph.reachable_comm

/-- Finite support of any connected component containing `v` equals `clusterFinset G ω v`. -/
theorem connectedComponent_supp_toFinset_eq_clusterFinset {V : Type*} [Finite V]
    (G : SimpleGraph V) (ω : G.edgeSet → Bool)
    {C : (G.bondOpenGraph ω).ConnectedComponent} {v : V} (hv : v ∈ C.supp) :
    (Set.toFinite C.supp).toFinset = clusterFinset G ω v := by
  have hC : C = (G.bondOpenGraph ω).connectedComponentMk v := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
    exact hv.symm
  subst hC
  ext u
  simp [connectedComponentMk_supp_eq_bondCluster]

/-- `ncard` of the connected component of `v` in `G.bondOpenGraph ω` equals `(clusterFinset G ω
v).card`. -/
theorem cluster_eq_ncard {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (v : V) :
    ((G.bondOpenGraph ω).connectedComponentMk v).supp.ncard = (clusterFinset G ω v).card := by
  rw [connectedComponentMk_supp_eq_bondCluster, clusterFinset_card_eq_ncard]

/-- Existence of a connected component of `ncard` at least `L` is equivalent to existence of a
vertex whose `clusterFinset` has cardinality at least `L`. -/
theorem exists_component_ncard_ge_iff_exists_clusterFinset_card_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (L : ℕ) :
    (∃ C : (G.bondOpenGraph ω).ConnectedComponent, L ≤ C.supp.ncard) ↔
      ∃ v : V, L ≤ (clusterFinset G ω v).card := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨v, hv⟩ := C.nonempty_supp
    have hCeq : C = (G.bondOpenGraph ω).connectedComponentMk v := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
      exact hv.symm
    refine ⟨v, ?_⟩
    rwa [← cluster_eq_ncard G ω v, ← hCeq]
  · rintro ⟨v, hv⟩
    refine ⟨(G.bondOpenGraph ω).connectedComponentMk v, ?_⟩
    rwa [cluster_eq_ncard G ω v]

/-- Existence of a connected component whose finite support has cardinality at least `L` is
equivalent to existence of a vertex whose `clusterFinset` has cardinality at least `L`. -/
theorem exists_component_toFinset_card_ge_iff_exists_clusterFinset_card_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) (L : ℕ) :
    (∃ C : (G.bondOpenGraph ω).ConnectedComponent, L ≤ (Set.toFinite C.supp).toFinset.card) ↔
      ∃ v : V, L ≤ (clusterFinset G ω v).card := by
  simp_rw [← Set.ncard_eq_toFinset_card]
  exact exists_component_ncard_ge_iff_exists_clusterFinset_card_ge G ω L

/-- Edges of `G` incident to at least one vertex in `S`. -/
def edgeTouch {V : Type*} (G : SimpleGraph V) (S : Finset V) : Set G.edgeSet :=
  {e | ∃ x ∈ S, x ∈ (e : Sym2 V)}

/-- Definitional expansion of `edgeTouch`. -/
theorem edgeTouch_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    edgeTouch G S = {e : G.edgeSet | ∃ x ∈ S, x ∈ (e : Sym2 V)} :=
  (rfl)

/-- Membership characterization for `edgeTouch`. -/
@[simp]
theorem mem_edgeTouch {V : Type*} (G : SimpleGraph V) (S : Finset V) (e : G.edgeSet) :
    e ∈ edgeTouch G S ↔ ∃ x ∈ S, x ∈ (e : Sym2 V) :=
  Iff.rfl

/-- `edgeTouch` is monotone in the vertex finset `S`. -/
theorem edgeTouch_mono {V : Type*} (G : SimpleGraph V) {S T : Finset V} (hST : S ⊆ T) :
    edgeTouch G S ⊆ edgeTouch G T :=
  fun _ ⟨x, hxS, hxe⟩ ↦ ⟨x, hST hxS, hxe⟩

/-- No edge of `G` touches the empty vertex set. -/
@[simp]
theorem edgeTouch_empty {V : Type*} (G : SimpleGraph V) : edgeTouch G ∅ = ∅ := by
  ext e; simp

/-- `edgeTouch` distributes over finite unions. -/
@[simp]
theorem edgeTouch_union {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S T : Finset V) :
    edgeTouch G (S ∪ T) = edgeTouch G S ∪ edgeTouch G T := by
  ext e
  simp only [mem_edgeTouch, Finset.mem_union, Set.mem_union]
  constructor
  · rintro ⟨x, hxS | hxT, hxe⟩
    · exact Or.inl ⟨x, hxS, hxe⟩
    · exact Or.inr ⟨x, hxT, hxe⟩
  · rintro (⟨x, hxS, hxe⟩ | ⟨x, hxT, hxe⟩)
    · exact ⟨x, Or.inl hxS, hxe⟩
    · exact ⟨x, Or.inr hxT, hxe⟩

private lemma walk_stay_in_of_boundary_false {V : Type*} (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (C : Finset V)
    (hclosed : ∀ ⦃x y : V⦄ (h : G.Adj x y),
      x ∈ C → y ∉ C → ω ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = false)
    {a b : V} (p : (G.bondOpenGraph ω).Walk a b) (ha : a ∈ C) : b ∈ C := by
  induction p with
  | nil => exact ha
  | @cons u c w hadj q ih =>
    rcases hadj with ⟨hG, hω⟩
    have hc : c ∈ C := by
      by_contra hnc
      have hf := hclosed hG ha hnc
      rw [hf] at hω
      exact Bool.false_ne_true hω
    exact ih hc

/-- Exact finite characterization of `clusterFinset G ω v = C`:
`v ∈ C`, every vertex of `C` is reachable from `v` via an open walk contained in `C`, and every
edge of `G` between `C` and `Cᶜ` is closed (`false`) in `ω`. -/
theorem clusterFinset_eq_iff {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (v : V) (C : Finset V) :
    clusterFinset G ω v = C ↔
      v ∈ C ∧
        (∀ u ∈ C, ∃ p : (G.bondOpenGraph ω).Walk v u, ∀ z ∈ p.support, z ∈ C) ∧
        (∀ ⦃x y : V⦄ (h : G.Adj x y),
          x ∈ C → y ∉ C → ω ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = false) := by
  classical
  constructor
  · intro hC
    subst hC
    refine ⟨self_mem_clusterFinset G ω v, fun u hu ↦ ?_, fun x y h hx hy ↦ ?_⟩
    · obtain ⟨p⟩ := (mem_clusterFinset G ω v u).mp hu
      refine ⟨p, fun z hz ↦ ?_⟩
      exact (mem_clusterFinset G ω v z).mpr ⟨p.takeUntil z hz⟩
    · cases hval : ω ⟨s(x, y), G.mem_edgeSet.mpr h⟩
      · rfl
      · exfalso
        have hreach_x : (G.bondOpenGraph ω).Reachable v x := (mem_clusterFinset G ω v x).mp hx
        have hadj : (G.bondOpenGraph ω).Adj x y := ⟨h, hval⟩
        exact hy ((mem_clusterFinset G ω v y).mpr (hreach_x.trans hadj.reachable))
  · rintro ⟨hv, hreach, hclosed⟩
    ext u
    rw [mem_clusterFinset]
    constructor
    · rintro ⟨p⟩
      exact walk_stay_in_of_boundary_false G ω C hclosed p hv
    · intro hu
      obtain ⟨p, _⟩ := hreach u hu
      exact ⟨p⟩

/-- On `clusterFinset G ω v`, every boundary edge of `G` leaving the cluster is `false`. -/
theorem boundary_false_of_clusterFinset_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) {v : V} {C : Finset V} (hC : clusterFinset G ω v = C) :
    ∀ ⦃x y : V⦄ (h : G.Adj x y), x ∈ C → y ∉ C → ω ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = false :=
  ((clusterFinset_eq_iff G ω v C).mp hC).2.2

/-- Every edge of `G` leaving `clusterFinset G ω v` is `false` in `ω`. -/
theorem boundary_false_of_mem_clusterFinset {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (v : V) :
    ∀ ⦃x y : V⦄ (h : G.Adj x y),
      x ∈ clusterFinset G ω v → y ∉ clusterFinset G ω v →
        ω ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = false :=
  boundary_false_of_clusterFinset_eq G ω rfl

private lemma walk_in_transfer {V : Type*} (G : SimpleGraph V)
    {ω₁ ω₂ : G.edgeSet → Bool} {C : Finset V}
    (hagree : ∀ e ∈ edgeTouch G C, ω₁ e = ω₂ e)
    {a b : V} (p : (G.bondOpenGraph ω₁).Walk a b) (hp : ∀ z ∈ p.support, z ∈ C) :
    ∃ q : (G.bondOpenGraph ω₂).Walk a b, ∀ z ∈ q.support, z ∈ C := by
  induction p with
  | nil => exact ⟨.nil, hp⟩
  | @cons u c w hadj p ih =>
    have haC : u ∈ C := hp u (SimpleGraph.Walk.start_mem_support _)
    have hp_sub : ∀ z ∈ p.support, z ∈ C := fun z hz ↦
      hp z (SimpleGraph.Walk.support_cons hadj p ▸ List.mem_cons_of_mem _ hz)
    rcases hadj with ⟨hG, hω₁⟩
    have heTouch : ⟨s(u, c), G.mem_edgeSet.mpr hG⟩ ∈ edgeTouch G C :=
      ⟨u, haC, Sym2.mem_mk_left u c⟩
    have hω₂ : ω₂ ⟨s(u, c), G.mem_edgeSet.mpr hG⟩ = true := by
      rw [← hagree _ heTouch]
      exact hω₁
    obtain ⟨q, hq⟩ := ih hp_sub
    have hadj₂ : (G.bondOpenGraph ω₂).Adj u c := ⟨hG, hω₂⟩
    exact ⟨.cons hadj₂ q, fun z hz ↦ by
      rw [SimpleGraph.Walk.support_cons] at hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact haC
      · exact hq z hz'⟩

/-- Whether `clusterFinset G ω v = C` depends only on `ω`'s restriction to `edgeTouch G C`. -/
theorem clusterFinset_eq_iff_of_agree_on_edgeTouch {V : Type*} [Finite V]
    (G : SimpleGraph V) {ω₁ ω₂ : G.edgeSet → Bool} {v : V} {C : Finset V}
    (hagree : ∀ e ∈ edgeTouch G C, ω₁ e = ω₂ e) :
    clusterFinset G ω₁ v = C ↔ clusterFinset G ω₂ v = C := by
  have himp : ∀ {η₁ η₂ : G.edgeSet → Bool},
      (∀ e ∈ edgeTouch G C, η₁ e = η₂ e) →
      clusterFinset G η₁ v = C → clusterFinset G η₂ v = C := by
    intro η₁ η₂ heq hC
    rw [clusterFinset_eq_iff] at hC ⊢
    rcases hC with ⟨hv, hreach, hclosed⟩
    refine ⟨hv, fun u hu ↦ ?_, fun x y h hx hy ↦ ?_⟩
    · obtain ⟨p, hp⟩ := hreach u hu
      exact walk_in_transfer G heq p hp
    · have heTouch : ⟨s(x, y), G.mem_edgeSet.mpr h⟩ ∈ edgeTouch G C :=
        ⟨x, hx, Sym2.mem_mk_left x y⟩
      rw [← heq _ heTouch]
      exact hclosed h hx hy
  exact ⟨himp hagree, himp (fun e he ↦ (hagree e he).symm)⟩

/-- If `clusterFinset G ω₁ v = C` and `ω₁, ω₂` agree on `edgeTouch G C`, then
`clusterFinset G ω₂ v = C`. -/
theorem clusterFinset_eq_of_agree_on_edgeTouch {V : Type*} [Finite V]
    (G : SimpleGraph V) {ω₁ ω₂ : G.edgeSet → Bool} {v : V} {C : Finset V}
    (hC : clusterFinset G ω₁ v = C) (hagree : ∀ e ∈ edgeTouch G C, ω₁ e = ω₂ e) :
    clusterFinset G ω₂ v = C :=
  (clusterFinset_eq_iff_of_agree_on_edgeTouch G hagree).mp hC

/-- If `clusterFinset G ω₁ v ⊆ S` and `ω₁, ω₂` agree on `edgeTouch G S`, then
`clusterFinset G ω₂ v = clusterFinset G ω₁ v`. -/
theorem clusterFinset_eq_of_subset_of_agree_on_edgeTouch {V : Type*} [Finite V]
    (G : SimpleGraph V) {ω₁ ω₂ : G.edgeSet → Bool} {v : V} {S : Finset V}
    (hsub : clusterFinset G ω₁ v ⊆ S) (hagree : ∀ e ∈ edgeTouch G S, ω₁ e = ω₂ e) :
    clusterFinset G ω₂ v = clusterFinset G ω₁ v :=
  clusterFinset_eq_of_agree_on_edgeTouch G rfl fun e he ↦ hagree e (edgeTouch_mono G hsub he)

/-- Canonical injection from edges of `G.induce (Sᶜ : Set V)` to `((edgeTouch G S)ᶜ : Set
G.edgeSet)`. -/
def inducedEdgeToCompl {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (e : (G.induce (Sᶜ : Set V)).edgeSet) : ↥((edgeTouch G S)ᶜ : Set G.edgeSet) :=
  ⟨⟨e.1.map Subtype.val, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b => exact G.mem_edgeSet.mpr he⟩,
    by
      rintro ⟨x, hxS, hxe⟩
      rcases Sym2.mem_map.mp hxe with ⟨y, _, rfl⟩
      exact y.2 hxS⟩

/-- `inducedEdgeToCompl G S` is injective. -/
theorem inducedEdgeToCompl_injective {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    Function.Injective (inducedEdgeToCompl G S) := by
  intro e₁ e₂ h
  have hmap : e₁.1.map Subtype.val = e₂.1.map Subtype.val :=
    congrArg (fun z ↦ z.1.1) h
  exact Subtype.ext (sym2_map_injective' Subtype.val_injective hmap)

/-- `inducedEdgeToCompl G S` is surjective. -/
theorem inducedEdgeToCompl_surjective {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    Function.Surjective (inducedEdgeToCompl G S) := by
  rintro ⟨⟨e, heG⟩, heNot⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hu : u ∉ S := fun huS ↦ heNot ⟨u, huS, Sym2.mem_mk_left u v⟩
    have hv : v ∉ S := fun hvS ↦ heNot ⟨v, hvS, Sym2.mem_mk_right u v⟩
    refine ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), heG⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- Canonical equivalence between `(G.induce (Sᶜ : Set V)).edgeSet` and `((edgeTouch G S)ᶜ : Set
G.edgeSet)`. -/
noncomputable def inducedEdgeEquiv {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    (G.induce (Sᶜ : Set V)).edgeSet ≃ ↥((edgeTouch G S)ᶜ : Set G.edgeSet) :=
  Equiv.ofBijective (inducedEdgeToCompl G S)
    ⟨inducedEdgeToCompl_injective G S, inducedEdgeToCompl_surjective G S⟩

/-- Evaluation of `inducedEdgeEquiv G S` agrees with `inducedEdgeToCompl G S`. -/
@[simp]
theorem inducedEdgeEquiv_apply {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (e : (G.induce (Sᶜ : Set V)).edgeSet) :
    inducedEdgeEquiv G S e = inducedEdgeToCompl G S e :=
  (rfl)

/-- Restriction of an edge configuration `ω : G.edgeSet → Bool` to the induced subgraph
`G.induce (Sᶜ : Set V)`. -/
def restrictConfig {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (ω : G.edgeSet → Bool) (e : (G.induce (Sᶜ : Set V)).edgeSet) : Bool :=
  ω (inducedEdgeToCompl G S e).1

/-- Definitional expansion of `restrictConfig`. -/
theorem restrictConfig_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (ω : G.edgeSet → Bool) (e : (G.induce (Sᶜ : Set V)).edgeSet) :
    restrictConfig G S ω e = ω (inducedEdgeToCompl G S e).1 :=
  (rfl)

/-- Evaluation of `restrictConfig G S ω` on a pair edge `⟨s(a, b), h⟩`. -/
@[simp]
theorem restrictConfig_apply_mk {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (ω : G.edgeSet → Bool) {a b : ↥(Sᶜ : Set V)}
    (h : s(a, b) ∈ (G.induce (Sᶜ : Set V)).edgeSet) :
    restrictConfig G S ω ⟨s(a, b), h⟩ = ω ⟨s(a.1, b.1), G.mem_edgeSet.mpr h⟩ :=
  (rfl)

private lemma walk_to_induce_compl {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (ω : G.edgeSet → Bool)
    (hclosed : ∀ ⦃x y : V⦄ (h : G.Adj x y),
      x ∈ S → y ∉ S → ω ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = false)
    {a b : V} (p : (G.bondOpenGraph ω).Walk a b) (ha : a ∉ S) :
    ∃ hb : b ∉ S,
      ((G.induce (Sᶜ : Set V)).bondOpenGraph (restrictConfig G S ω)).Reachable
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => refine ⟨ha, SimpleGraph.Reachable.refl _⟩
  | @cons u c w hadj q ih =>
    rcases hadj with ⟨hG, hω⟩
    have hc : c ∉ S := by
      intro hcS
      have hbad := hclosed hG.symm hcS ha
      have hswap : (⟨s(c, u), G.mem_edgeSet.mpr hG.symm⟩ : G.edgeSet) =
          ⟨s(u, c), G.mem_edgeSet.mpr hG⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [hswap, hω] at hbad
      exact Bool.false_ne_true hbad.symm
    obtain ⟨hb, hq⟩ := ih hc
    have hadj_ind :
        ((G.induce (Sᶜ : Set V)).bondOpenGraph (restrictConfig G S ω)).Adj
          ⟨u, ha⟩ ⟨c, hc⟩ := by
      refine ⟨hG, ?_⟩
      simpa [restrictConfig_apply_mk] using hω
    exact ⟨hb, hadj_ind.reachable.trans hq⟩

/-- Whenever `v ∉ S` and every edge between `S` and `Sᶜ` is closed (`false`) in `ω`, the
cluster of `v` in `G` under `ω` is the image of the cluster of `⟨v, hv⟩` in `G - S` under
`restrictConfig G S ω`. -/
theorem clusterFinset_eq_image_induce_compl {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (ω : G.edgeSet → Bool)
    (hclosed : ∀ ⦃x y : V⦄ (h : G.Adj x y),
      x ∈ S → y ∉ S → ω ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = false)
    {v : V} (hv : v ∉ S) :
    clusterFinset G ω v =
      (clusterFinset (G.induce (Sᶜ : Set V)) (restrictConfig G S ω) ⟨v, hv⟩).image
        Subtype.val := by
  ext u
  rw [mem_clusterFinset, Finset.mem_image]
  constructor
  · rintro ⟨p⟩
    obtain ⟨hu, hreach⟩ := walk_to_induce_compl G S ω hclosed p hv
    exact ⟨⟨u, hu⟩, (mem_clusterFinset _ _ _ _).mpr hreach, rfl⟩
  · rintro ⟨u', hu', rfl⟩
    rw [mem_clusterFinset] at hu'
    let hom :
        ((G.induce (Sᶜ : Set V)).bondOpenGraph (restrictConfig G S ω)) →g
          (G.bondOpenGraph ω) :=
      { toFun := Subtype.val
        map_rel' := fun {a b} ⟨hG, hω⟩ ↦ by
          refine ⟨hG, ?_⟩
          simpa [restrictConfig_apply_mk] using hω }
    exact hu'.map hom

/-- Under the boundary-closed hypothesis on `S`, any cluster starting at `v ∉ S` is disjoint from
`S`. -/
theorem clusterFinset_disjoint_of_boundary_false {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Finset V) (ω : G.edgeSet → Bool)
    (hclosed : ∀ ⦃x y : V⦄ (h : G.Adj x y),
      x ∈ S → y ∉ S → ω ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = false)
    {v : V} (hv : v ∉ S) :
    Disjoint S (clusterFinset G ω v) := by
  classical
  rw [clusterFinset_eq_image_induce_compl G S ω hclosed hv, Finset.disjoint_left]
  intro x hxS hximg
  rcases Finset.mem_image.mp hximg with ⟨y, _, rfl⟩
  exact y.2 hxS

end ClusterLocalization

/-! ### 2. Deferred-Decision Iterative Exploration State Machine -/

section IterStateMachine

/-- State of the deterministic deferred-decision cluster exploration process. -/
@[ext]
structure IterState (V : Type*) where
  /-- Sequence of revealed vertex clusters in exploration order. -/
  history : List (Finset V)
  /-- `true` while no step has satisfied `winPred`. -/
  nowin : Bool
  /-- `true` while no step has satisfied `¬ winPred ∧ failPred` or exhausted `V \ S`. -/
  nofail : Bool

/-- Union of all previously revealed clusters in a history list. -/
def removedOfHistory {V : Type*} [DecidableEq V] (h : List (Finset V)) : Finset V :=
  h.foldl (· ∪ ·) ∅

/-- Definitional expansion of `removedOfHistory`. -/
theorem removedOfHistory_def {V : Type*} [DecidableEq V] (h : List (Finset V)) :
    removedOfHistory h = h.foldl (· ∪ ·) ∅ :=
  (rfl)

/-- Empty history removes no vertices. -/
@[simp]
theorem removedOfHistory_nil {V : Type*} [DecidableEq V] :
    removedOfHistory ([] : List (Finset V)) = ∅ :=
  (rfl)

/-- Auxiliary accumulator shift identity for `List.foldl (· ∪ ·)`. -/
theorem foldl_union_eq_union_removedOfHistory {V : Type*} [DecidableEq V]
    (h : List (Finset V)) (S : Finset V) :
    h.foldl (· ∪ ·) S = S ∪ removedOfHistory h := by
  induction h generalizing S with
  | nil => simp [removedOfHistory_nil]
  | cons C hs ih =>
    rw [removedOfHistory_def, List.foldl_cons, List.foldl_cons, Finset.empty_union]
    rw [ih (S ∪ C), ih C, Finset.union_assoc, removedOfHistory_def]

/-- Prepending a cluster to a history adds it to `removedOfHistory`. -/
@[simp]
theorem removedOfHistory_cons {V : Type*} [DecidableEq V] (C : Finset V)
    (h : List (Finset V)) :
    removedOfHistory (C :: h) = C ∪ removedOfHistory h := by
  rw [removedOfHistory_def, List.foldl_cons, Finset.empty_union,
    foldl_union_eq_union_removedOfHistory]

/-- Appending histories takes the union of their removed sets. -/
@[simp]
theorem removedOfHistory_append {V : Type*} [DecidableEq V] (h₁ h₂ : List (Finset V)) :
    removedOfHistory (h₁ ++ h₂) = removedOfHistory h₁ ∪ removedOfHistory h₂ := by
  rw [removedOfHistory_def, List.foldl_append, ← removedOfHistory_def,
    foldl_union_eq_union_removedOfHistory]

/-- Appending a single cluster to a history takes the union with that cluster. -/
theorem removedOfHistory_append_singleton {V : Type*} [DecidableEq V]
    (h : List (Finset V)) (C : Finset V) :
    removedOfHistory (h ++ [C]) = removedOfHistory h ∪ C := by
  rw [removedOfHistory_append, removedOfHistory_cons, removedOfHistory_nil, Finset.union_empty]

/-- Membership in `removedOfHistory h` means membership in some cluster in `h`. -/
theorem mem_removedOfHistory_iff {V : Type*} [DecidableEq V] (x : V) (h : List (Finset V)) :
    x ∈ removedOfHistory h ↔ ∃ C ∈ h, x ∈ C := by
  induction h with
  | nil => simp
  | cons C hs ih =>
    simp [removedOfHistory_cons, ih]

/-- Every cluster occurring in `h` is a subset of `removedOfHistory h`. -/
theorem subset_removedOfHistory_of_mem {V : Type*} [DecidableEq V] {C : Finset V}
    {h : List (Finset V)} (hC : C ∈ h) :
    C ⊆ removedOfHistory h :=
  fun x hx ↦ (mem_removedOfHistory_iff x h).mpr ⟨C, hC, hx⟩

/-- Initial state of the exploration loop with empty history and both flags `true`. -/
def initState (V : Type*) : IterState V :=
  ⟨[], true, true⟩

/-- Definitional expansion of `initState`. -/
theorem initState_def (V : Type*) : initState V = ⟨[], true, true⟩ :=
  (rfl)

/-- Initial state has empty history. -/
@[simp]
theorem initState_history (V : Type*) : (initState V).history = [] :=
  (rfl)

/-- Initial state has `nowin = true`. -/
@[simp]
theorem initState_nowin (V : Type*) : (initState V).nowin = true :=
  (rfl)

/-- Initial state has `nofail = true`. -/
@[simp]
theorem initState_nofail (V : Type*) : (initState V).nofail = true :=
  (rfl)

/-- One step of the deferred-decision iterative exploration loop on edge configuration `ω`. -/
noncomputable def iterStep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (ω : G.edgeSet → Bool) (st : IterState V) : IterState V :=
  if ¬ st.nowin ∨ ¬ st.nofail then st
  else
    let S := removedOfHistory st.history
    @dite (IterState V) (Finset.univ \ S).Nonempty (Classical.propDecidable _)
      (fun hS ↦
        let C := clusterFinset G ω (vPick S hS)
        { history := st.history ++ [C]
          nowin := !(@decide (winPred S C) (Classical.propDecidable _))
          nofail := @decide (winPred S C) (Classical.propDecidable _) ||
            !(@decide (failPred S C) (Classical.propDecidable _)) })
      (fun _ ↦ { st with nofail := false })

/-- Definitional expansion of `iterStep`. -/
theorem iterStep_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (ω : G.edgeSet → Bool) (st : IterState V) :
    iterStep G vPick winPred failPred ω st =
      if ¬ st.nowin ∨ ¬ st.nofail then st
      else
        let S := removedOfHistory st.history
        @dite (IterState V) (Finset.univ \ S).Nonempty (Classical.propDecidable _)
          (fun hS ↦
            let C := clusterFinset G ω (vPick S hS)
            { history := st.history ++ [C]
              nowin := !(@decide (winPred S C) (Classical.propDecidable _))
              nofail := @decide (winPred S C) (Classical.propDecidable _) ||
                !(@decide (failPred S C) (Classical.propDecidable _)) })
          (fun _ ↦ { st with nofail := false }) :=
  (rfl)

/-- Once either `nowin` or `nofail` is `false`, `iterStep` freezes the state. -/
theorem iterStep_of_not_active {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (ω : G.edgeSet → Bool) {st : IterState V} (h : st.nowin = false ∨ st.nofail = false) :
    iterStep G vPick winPred failPred ω st = st := by
  have hcond : ¬ st.nowin = true ∨ ¬ st.nofail = true := by
    rcases h with h1 | h2
    · exact Or.inl (by simp [h1])
    · exact Or.inr (by simp [h2])
  rw [iterStep_def]
  exact ite_eq_left hcond

/-- On an active state whose remaining vertex set is nonempty, `iterStep` reveals the cluster of
`vPick S hS` and updates `history`, `nowin`, and `nofail`. -/
theorem iterStep_of_active_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (ω : G.edgeSet → Bool) {st : IterState V}
    (hw : st.nowin = true) (hf : st.nofail = true)
    (hS : (Finset.univ \ removedOfHistory st.history).Nonempty) :
    let S := removedOfHistory st.history
    let C := clusterFinset G ω (vPick S hS)
    iterStep G vPick winPred failPred ω st =
      { history := st.history ++ [C]
        nowin := !(@decide (winPred S C) (Classical.propDecidable _))
        nofail := @decide (winPred S C) (Classical.propDecidable _) ||
          !(@decide (failPred S C) (Classical.propDecidable _)) } := by
  rw [iterStep_def, ite_eq_right (by simp [hw, hf]), dite_eq_left hS]

/-- On an active state whose remaining vertex set is empty, `iterStep` sets `nofail := false`. -/
theorem iterStep_of_active_empty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (ω : G.edgeSet → Bool) {st : IterState V}
    (hw : st.nowin = true) (hf : st.nofail = true)
    (hS : ¬ (Finset.univ \ removedOfHistory st.history).Nonempty) :
    iterStep G vPick winPred failPred ω st = { st with nofail := false } := by
  rw [iterStep_def, ite_eq_right (by simp [hw, hf]), dite_eq_right hS]

/-- Executing `t` steps of the deferred-decision exploration loop from `initState V`. -/
noncomputable def iterRun {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (ω : G.edgeSet → Bool) : ℕ → IterState V
  | 0 => initState V
  | t + 1 => iterStep G vPick winPred failPred ω (iterRun G vPick winPred failPred ω t)

/-- At step `0`, `iterRun` returns `initState V`. -/
@[simp]
theorem iterRun_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (ω : G.edgeSet → Bool) :
    iterRun G vPick winPred failPred ω 0 = initState V :=
  (rfl)

/-- At step `t + 1`, `iterRun` applies `iterStep` to step `t`. -/
@[simp]
theorem iterRun_succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (ω : G.edgeSet → Bool) (t : ℕ) :
    iterRun G vPick winPred failPred ω (t + 1) =
      iterStep G vPick winPred failPred ω (iterRun G vPick winPred failPred ω t) :=
  (rfl)

/-- If `nowin` is `true` at step `t + 1`, it was `true` at step `t`. -/
theorem iterRun_nowin_of_succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (ω : G.edgeSet → Bool) {t : ℕ}
    (h : (iterRun G vPick winPred failPred ω (t + 1)).nowin = true) :
    (iterRun G vPick winPred failPred ω t).nowin = true := by
  by_contra hfalse
  have hnow : (iterRun G vPick winPred failPred ω t).nowin = false :=
    Bool.eq_false_iff.mpr hfalse
  rw [iterRun_succ, iterStep_of_not_active G vPick winPred failPred ω (Or.inl hnow), hnow] at h
  exact Bool.false_ne_true h

/-- If `nofail` is `true` at step `t + 1`, it was `true` at step `t`. -/
theorem iterRun_nofail_of_succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (ω : G.edgeSet → Bool) {t : ℕ}
    (h : (iterRun G vPick winPred failPred ω (t + 1)).nofail = true) :
    (iterRun G vPick winPred failPred ω t).nofail = true := by
  by_contra hfalse
  have hnf : (iterRun G vPick winPred failPred ω t).nofail = false :=
    Bool.eq_false_iff.mpr hfalse
  rw [iterRun_succ, iterStep_of_not_active G vPick winPred failPred ω (Or.inr hnf), hnf] at h
  exact Bool.false_ne_true h

/-- If `nowin` is `true` at step `t`, it was `true` at every earlier step `s ≤ t`. -/
theorem iterRun_nowin_mono {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (ω : G.edgeSet → Bool) {s t : ℕ} (hst : s ≤ t)
    (h : (iterRun G vPick winPred failPred ω t).nowin = true) :
    (iterRun G vPick winPred failPred ω s).nowin = true := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp hst
    exact h
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact h
    · exact ih (Nat.lt_succ_iff.mp hlt) (iterRun_nowin_of_succ G vPick winPred failPred ω h)

/-- If `nofail` is `true` at step `t`, it was `true` at every earlier step `s ≤ t`. -/
theorem iterRun_nofail_mono {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (ω : G.edgeSet → Bool) {s t : ℕ} (hst : s ≤ t)
    (h : (iterRun G vPick winPred failPred ω t).nofail = true) :
    (iterRun G vPick winPred failPred ω s).nofail = true := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp hst
    exact h
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact h
    · exact ih (Nat.lt_succ_iff.mp hlt) (iterRun_nofail_of_succ G vPick winPred failPred ω h)

/-- No-giant containment (cluster form): if every winning cluster satisfies `winCondition`, and no
vertex cluster in `ω` satisfies `winCondition`, then `(iterRun ... ω t).nowin = true` for every
`t`. -/
theorem iterRun_nowin_eq_true_of_forall_clusterFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (winCondition : Finset V → Prop)
    (hwin : ∀ S C, winPred S C → winCondition C)
    (ω : G.edgeSet → Bool)
    (hnog : ∀ v : V, ¬ winCondition (clusterFinset G ω v)) (t : ℕ) :
    (iterRun G vPick winPred failPred ω t).nowin = true := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterRun_succ]
    set st := iterRun G vPick winPred failPred ω t
    cases hnf : st.nofail
    · rw [iterStep_of_not_active G vPick winPred failPred ω (Or.inr hnf)]
      exact ih
    · by_cases hS : (Finset.univ \ removedOfHistory st.history).Nonempty
      · rw [iterStep_of_active_nonempty G vPick winPred failPred ω ih hnf hS]
        dsimp only
        rw [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hw
        exact hnog _ (hwin _ _ hw)
      · rw [iterStep_of_active_empty G vPick winPred failPred ω ih hnf hS]
        exact ih

/-- No-giant containment (`ConnectedComponent` form): if every winning cluster satisfies
`winCondition` and no connected component of `G.bondOpenGraph ω` satisfies `winCondition`, then
`(iterRun ... ω t).nowin = true` for every `t`. -/
theorem iterRun_nowin_eq_true_of_forall_component {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (winCondition : Finset V → Prop)
    (hwin : ∀ S C, winPred S C → winCondition C)
    (ω : G.edgeSet → Bool)
    (hnog : ∀ C : (G.bondOpenGraph ω).ConnectedComponent,
      ¬ winCondition (Set.toFinite C.supp).toFinset)
    (t : ℕ) :
    (iterRun G vPick winPred failPred ω t).nowin = true := by
  refine iterRun_nowin_eq_true_of_forall_clusterFinset G vPick winPred failPred winCondition
    hwin ω (fun v ↦ ?_) t
  have heq : (Set.toFinite ((G.bondOpenGraph ω).connectedComponentMk v).supp).toFinset =
      clusterFinset G ω v :=
    connectedComponent_supp_toFinset_eq_clusterFinset G ω
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  rw [← heq]
  exact hnog ((G.bondOpenGraph ω).connectedComponentMk v)

/-- Event-inclusion form of no-giant containment: the no-giant event is contained in
`{ω | (iterRun ... ω T).nowin = true}`. -/
theorem no_giant_subset_iterRun_nowin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (winCondition : Finset V → Prop)
    (hwin : ∀ S C, winPred S C → winCondition C) (T : ℕ) :
    {ω : G.edgeSet → Bool | ∀ C : (G.bondOpenGraph ω).ConnectedComponent,
        ¬ winCondition (Set.toFinite C.supp).toFinset} ⊆
      {ω | (iterRun G vPick winPred failPred ω T).nowin = true} :=
  fun ω hω ↦ iterRun_nowin_eq_true_of_forall_component G vPick winPred failPred winCondition
    hwin ω hω T

end IterStateMachine

/-! ### 3. Prefix Atoms, Conditioning, and the `α^T + T * β` Bound -/

section PrefixAtomsAndBound

/-- Prefix history atom at step `t`: configurations whose exploration loop remains active through
step `t` with history `h`. -/
def iterAtom {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (t : ℕ) (h : List (Finset V)) : Set (G.edgeSet → Bool) :=
  {ω | (iterRun G vPick winPred failPred ω t).history = h ∧
    (iterRun G vPick winPred failPred ω t).nowin = true ∧
    (iterRun G vPick winPred failPred ω t).nofail = true}

/-- Definitional expansion of `iterAtom`. -/
theorem iterAtom_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (t : ℕ) (h : List (Finset V)) :
    iterAtom G vPick winPred failPred t h =
      {ω | (iterRun G vPick winPred failPred ω t).history = h ∧
        (iterRun G vPick winPred failPred ω t).nowin = true ∧
        (iterRun G vPick winPred failPred ω t).nofail = true} :=
  (rfl)

/-- Membership characterization for `iterAtom`. -/
@[simp]
theorem mem_iterAtom {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (t : ℕ) (h : List (Finset V)) (ω : G.edgeSet → Bool) :
    ω ∈ iterAtom G vPick winPred failPred t h ↔
      (iterRun G vPick winPred failPred ω t).history = h ∧
        (iterRun G vPick winPred failPred ω t).nowin = true ∧
        (iterRun G vPick winPred failPred ω t).nofail = true :=
  Iff.rfl

private lemma iterAtom_succ_decomp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    {t : ℕ} {h : List (Finset V)} {ω : G.edgeSet → Bool}
    (hω : ω ∈ iterAtom G vPick winPred failPred (t + 1) h) :
    let st := iterRun G vPick winPred failPred ω t
    let S := removedOfHistory st.history
    ∃ hS : (Finset.univ \ S).Nonempty,
      let C := clusterFinset G ω (vPick S hS)
      ω ∈ iterAtom G vPick winPred failPred t st.history ∧
        h = st.history ++ [C] ∧ ¬ winPred S C ∧ ¬ failPred S C := by
  classical
  rcases (mem_iterAtom _ _ _ _ _ _ _).mp hω with ⟨hhist, hnw, hnf⟩
  have hnw_t : (iterRun G vPick winPred failPred ω t).nowin = true :=
    iterRun_nowin_of_succ G vPick winPred failPred ω hnw
  have hnf_t : (iterRun G vPick winPred failPred ω t).nofail = true :=
    iterRun_nofail_of_succ G vPick winPred failPred ω hnf
  set st := iterRun G vPick winPred failPred ω t
  set S := removedOfHistory st.history
  have hS : (Finset.univ \ S).Nonempty := by
    by_contra hempty
    rw [iterRun_succ, iterStep_of_active_empty G vPick winPred failPred ω hnw_t hnf_t hempty]
      at hnf
    exact Bool.false_ne_true hnf
  refine ⟨hS, ⟨rfl, hnw_t, hnf_t⟩, ?_, ?_, ?_⟩
  · rw [iterRun_succ, iterStep_of_active_nonempty G vPick winPred failPred ω hnw_t hnf_t hS]
      at hhist
    exact hhist.symm
  · rw [iterRun_succ, iterStep_of_active_nonempty G vPick winPred failPred ω hnw_t hnf_t hS]
      at hnw
    dsimp only at hnw
    rwa [Bool.not_eq_true', decide_eq_false_iff_not] at hnw
  · rw [iterRun_succ, iterStep_of_active_nonempty G vPick winPred failPred ω hnw_t hnf_t hS]
      at hnf
    dsimp only at hnf
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hnf
    have hwin_not : ¬ winPred S (clusterFinset G ω (vPick S hS)) := by
      rw [iterRun_succ, iterStep_of_active_nonempty G vPick winPred failPred ω hnw_t hnf_t hS]
        at hnw
      dsimp only at hnw
      rwa [Bool.not_eq_true', decide_eq_false_iff_not] at hnw
    rcases hnf with hw | hnf'
    · exact False.elim (hwin_not hw)
    · exact hnf'

/-- Every nonempty prefix atom at step `t` has history length `t`. -/
theorem iterAtom_length {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    {t : ℕ} {h : List (Finset V)} {ω : G.edgeSet → Bool}
    (hω : ω ∈ iterAtom G vPick winPred failPred t h) :
    h.length = t := by
  induction t generalizing h with
  | zero =>
    rcases (mem_iterAtom _ _ _ _ _ _ _).mp hω with ⟨hhist, _, _⟩
    rw [iterRun_zero, initState_history] at hhist
    subst hhist
    rfl
  | succ t ih =>
    obtain ⟨hS, hprev, heq, _, _⟩ := iterAtom_succ_decomp G vPick winPred failPred hω
    subst heq
    simp [ih hprev]

/-- On `ω ∈ iterAtom ... t h`, every edge of `G` between `removedOfHistory h` and its
complement is closed (`false`) in `ω`. -/
theorem iterAtom_boundary_false {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    {t : ℕ} {h : List (Finset V)} {ω : G.edgeSet → Bool}
    (hω : ω ∈ iterAtom G vPick winPred failPred t h) :
    ∀ ⦃x y : V⦄ (hadj : G.Adj x y),
      x ∈ removedOfHistory h → y ∉ removedOfHistory h →
        ω ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ = false := by
  induction t generalizing h with
  | zero =>
    rcases (mem_iterAtom _ _ _ _ _ _ _).mp hω with ⟨hhist, _, _⟩
    rw [iterRun_zero, initState_history] at hhist
    subst hhist
    intro x _ hadj hx
    simp at hx
  | succ t ih =>
    obtain ⟨hS, hprev, heq, _, _⟩ := iterAtom_succ_decomp G vPick winPred failPred hω
    subst heq
    rw [removedOfHistory_append_singleton]
    intro x y hadj hx hy
    rw [Finset.mem_union] at hx hy
    push Not at hy
    rcases hx with hxS | hxC
    · exact ih hprev hadj hxS hy.1
    · exact boundary_false_of_mem_clusterFinset G ω _ hadj hxC hy.2

/-- Membership in `iterAtom ... t h` depends only on `ω`'s values on `edgeTouch G
(removedOfHistory h)`. -/
theorem iterAtom_mem_iff_of_agree_on_edgeTouch {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop)
    (t : ℕ) (h : List (Finset V)) {ω₁ ω₂ : G.edgeSet → Bool}
    (hagree : ∀ e ∈ edgeTouch G (removedOfHistory h), ω₁ e = ω₂ e) :
    ω₁ ∈ iterAtom G vPick winPred failPred t h ↔
      ω₂ ∈ iterAtom G vPick winPred failPred t h := by
  classical
  have himp : ∀ {η₁ η₂ : G.edgeSet → Bool},
      (∀ e ∈ edgeTouch G (removedOfHistory h), η₁ e = η₂ e) →
      η₁ ∈ iterAtom G vPick winPred failPred t h →
      η₂ ∈ iterAtom G vPick winPred failPred t h := by
    clear hagree
    intro η₁ η₂ heq hη₁
    induction t generalizing h with
    | zero =>
      rcases (mem_iterAtom _ _ _ _ _ _ _).mp hη₁ with ⟨hhist, _, _⟩
      rw [iterRun_zero, initState_history] at hhist
      subst hhist
      simp [iterAtom]
    | succ t ih =>
      obtain ⟨hS, hprev, h_eq, hnw, hnf⟩ := iterAtom_succ_decomp G vPick winPred failPred hη₁
      set h₀ := (iterRun G vPick winPred failPred η₁ t).history
      set S₀ := removedOfHistory h₀
      set C := clusterFinset G η₁ (vPick S₀ hS)
      have hS₀_sub : S₀ ⊆ removedOfHistory h := by
        rw [h_eq, removedOfHistory_append_singleton]
        exact Finset.subset_union_left
      have hC_sub : C ⊆ removedOfHistory h := by
        rw [h_eq, removedOfHistory_append_singleton]
        exact Finset.subset_union_right
      have hη₂_prev : η₂ ∈ iterAtom G vPick winPred failPred t h₀ :=
        ih h₀ (fun e he ↦ heq e (edgeTouch_mono G hS₀_sub he)) hprev
      rcases (mem_iterAtom _ _ _ _ _ _ _).mp hη₂_prev with ⟨hhist₂, hnw₂, hnf₂⟩
      have hS₂ : (Finset.univ \ removedOfHistory
          (iterRun G vPick winPred failPred η₂ t).history).Nonempty := by
        rwa [hhist₂]
      have hC_eq : clusterFinset G η₂ (vPick (removedOfHistory
          (iterRun G vPick winPred failPred η₂ t).history) hS₂) = C := by
        have hv_eq : vPick (removedOfHistory
            (iterRun G vPick winPred failPred η₂ t).history) hS₂ = vPick S₀ hS := by
          congr 1
          rw [hhist₂]
        rw [hv_eq]
        exact clusterFinset_eq_of_agree_on_edgeTouch G rfl
          (fun e he ↦ heq e (edgeTouch_mono G hC_sub he))
      rw [mem_iterAtom]
      rw [iterRun_succ, iterStep_of_active_nonempty G vPick winPred failPred η₂ hnw₂ hnf₂ hS₂]
      dsimp only
      rw [hC_eq, hhist₂, ← h_eq]
      refine ⟨rfl, ?_, ?_⟩
      · rw [Bool.not_eq_true', decide_eq_false_iff_not]
        exact hnw
      · rw [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        exact Or.inr hnf
  exact ⟨himp hagree, himp (fun e he ↦ (hagree e he).symm)⟩

/-- Any inductive invariant `Inv : ℕ → Finset V → Prop` closed under `hI_init` and `hI_step` holds
on `removedOfHistory h` for every nonempty prefix atom at step `t ≤ T`. -/
theorem iterAtom_invariant {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (winPred failPred : Finset V → Finset V → Prop) (T : ℕ)
    (Inv : ℕ → Finset V → Prop)
    (hI_init : Inv 0 ∅)
    (hI_step : ∀ t < T, ∀ S C, Inv t S → ¬ winPred S C → ¬ failPred S C → Inv (t + 1) (S ∪ C))
    {t : ℕ} (ht : t ≤ T) {h : List (Finset V)} {ω : G.edgeSet → Bool}
    (hω : ω ∈ iterAtom G vPick winPred failPred t h) :
    Inv t (removedOfHistory h) := by
  induction t generalizing h with
  | zero =>
    rcases (mem_iterAtom _ _ _ _ _ _ _).mp hω with ⟨hhist, _, _⟩
    rw [iterRun_zero, initState_history] at hhist
    subst hhist
    simpa using hI_init
  | succ t ih =>
    obtain ⟨hS, hprev, heq, hnw, hnf⟩ := iterAtom_succ_decomp G vPick winPred failPred hω
    subst heq
    rw [removedOfHistory_append_singleton]
    exact hI_step t ht _ _ (ih (Nat.le_of_lt ht) hprev) hnw hnf

private lemma measurePreserving_splitRestrictMap {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) (S : Finset V) :
    MeasurePreserving
      (fun ω : G.edgeSet → Bool ↦ ((edgeTouch G S).domRestrict ω, restrictConfig G S ω))
      (G.bondMeasure p)
      ((bernoulliHomMeasure (edgeTouch G S) p).prod
        ((G.induce (Sᶜ : Set V)).bondMeasure p)) := by
  let T : Set G.edgeSet := edgeTouch G S
  let g : (↥(Tᶜ : Set G.edgeSet) → Bool) → ((G.induce (Sᶜ : Set V)).edgeSet → Bool) :=
    fun η e ↦ η (inducedEdgeEquiv G S e)
  have hg_meas : Measurable g :=
    Measurable.of_eval fun e ↦ measurable_pi_apply (inducedEdgeEquiv G S e)
  have hg_map : (bernoulliHomMeasure ↥(Tᶜ : Set G.edgeSet) p).map g =
      (G.induce (Sᶜ : Set V)).bondMeasure p := by
    rw [SimpleGraph.bondMeasure_def]
    exact SimpleGraph.map_precomp_bernoulliHomMeasure (inducedEdgeEquiv G S).injective p
  have hg_mp : MeasurePreserving g (bernoulliHomMeasure ↥(Tᶜ : Set G.edgeSet) p)
      ((G.induce (Sᶜ : Set V)).bondMeasure p) :=
    ⟨hg_meas, hg_map⟩
  have hprod_mp : MeasurePreserving (Prod.map id g)
      ((bernoulliHomMeasure T p).prod (bernoulliHomMeasure ↥(Tᶜ : Set G.edgeSet) p))
      ((bernoulliHomMeasure T p).prod ((G.induce (Sᶜ : Set V)).bondMeasure p)) :=
    (MeasurePreserving.id (bernoulliHomMeasure T p)).prod hg_mp
  have hsplit_mp : MeasurePreserving (splitSetMeasurableEquiv T) (G.bondMeasure p)
      ((bernoulliHomMeasure T p).prod (bernoulliHomMeasure ↥(Tᶜ : Set G.edgeSet) p)) := by
    rw [SimpleGraph.bondMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
      bernoulliHomMeasure_def]
    exact measurePreserving_splitSetMeasurableEquiv (fun _ : G.edgeSet ↦ p) T
  have hcomp_eq : (Prod.map id g) ∘ splitSetMeasurableEquiv T =
      (fun ω : G.edgeSet → Bool ↦ (T.domRestrict ω, restrictConfig G S ω)) := by
    ext ω <;> rfl
  rw [← hcomp_eq]
  exact hprod_mp.comp hsplit_mp

/-- Product-measure factorization of `G.bondMeasure p` for an event `A` determined by
`(edgeTouch G S).domRestrict ω` intersected with an event depending on `restrictConfig G S ω`. -/
theorem bondMeasure_real_inter_restrictConfig_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) (S : Finset V) {A : Set (G.edgeSet → Bool)}
    (hA_dep : ∀ ω₁ ω₂, (∀ e ∈ edgeTouch G S, ω₁ e = ω₂ e) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    (B : Set ((G.induce (Sᶜ : Set V)).edgeSet → Bool)) :
    (G.bondMeasure p).real (A ∩ {ω | restrictConfig G S ω ∈ B}) =
      (G.bondMeasure p).real A * ((G.induce (Sᶜ : Set V)).bondMeasure p).real B := by
  let T : Set G.edgeSet := edgeTouch G S
  let A₀ : Set (T → Bool) := {z | ∃ ω ∈ A, T.domRestrict ω = z}
  have hA_pre : A = T.domRestrict ⁻¹' A₀ := by
    ext ω
    constructor
    · intro hω
      exact ⟨ω, hω, rfl⟩
    · rintro ⟨ω₁, hω₁, hres⟩
      have hagree : ∀ e ∈ edgeTouch G S, ω₁ e = ω e := fun e he ↦ by
        have := congrFun hres ⟨e, he⟩
        simpa [Set.domRestrict_apply] using this
      exact (hA_dep ω₁ ω hagree).mp hω₁
  let f : (G.edgeSet → Bool) → (T → Bool) × ((G.induce (Sᶜ : Set V)).edgeSet → Bool) :=
    fun ω ↦ (T.domRestrict ω, restrictConfig G S ω)
  have hf_mp : MeasurePreserving f (G.bondMeasure p)
      ((bernoulliHomMeasure T p).prod ((G.induce (Sᶜ : Set V)).bondMeasure p)) :=
    measurePreserving_splitRestrictMap G p S
  have hmA₀ : MeasurableSet A₀ := by
    rw [measurableSpace_pi_bool_eq_top]
    exact MeasurableSpace.measurableSet_top
  have hmB : MeasurableSet B := by
    rw [measurableSpace_pi_bool_eq_top]
    exact MeasurableSpace.measurableSet_top
  have hpre_AB : A ∩ {ω | restrictConfig G S ω ∈ B} = f ⁻¹' (A₀ ×ˢ B) := by
    ext ω
    simp [f, hA_pre]
  have hpre_A : A = f ⁻¹' (A₀ ×ˢ Set.univ) := by
    ext ω
    simp [f, hA_pre]
  have hm_AB : (G.bondMeasure p) (A ∩ {ω | restrictConfig G S ω ∈ B}) =
      (bernoulliHomMeasure T p) A₀ * ((G.induce (Sᶜ : Set V)).bondMeasure p) B := by
    rw [hpre_AB, hf_mp.measure_preimage (hmA₀.prod hmB).nullMeasurableSet, Measure.prod_prod]
  have hm_A : (G.bondMeasure p) A = (bernoulliHomMeasure T p) A₀ := by
    rw [hpre_A, hf_mp.measure_preimage (hmA₀.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, measure_univ, mul_one]
  rw [measureReal_def, measureReal_def, measureReal_def, hm_AB, hm_A, ENNReal.toReal_mul]

/-- Conditioning on an event `A` determined by `edgeTouch G S` on which all edges between `S` and
`Sᶜ` are closed (`false`), the cluster of `v ∉ S` factors as an independent cluster in `G - S`. -/
theorem bondMeasure_real_inter_clusterFinset_eq {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (p : unitInterval) (S : Finset V) {A : Set (G.edgeSet → Bool)}
    (hA_dep : ∀ ω₁ ω₂, (∀ e ∈ edgeTouch G S, ω₁ e = ω₂ e) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    (hA_closed : ∀ ω ∈ A, ∀ ⦃x y : V⦄ (h : G.Adj x y),
      x ∈ S → y ∉ S → ω ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = false)
    {v : V} (hv : v ∉ S) (Q : Finset V → Prop) :
    (G.bondMeasure p).real (A ∩ {ω | Q (clusterFinset G ω v)}) =
      (G.bondMeasure p).real A *
        ((G.induce (Sᶜ : Set V)).bondMeasure p).real
          {η | Q ((clusterFinset (G.induce (Sᶜ : Set V)) η ⟨v, hv⟩).image Subtype.val)} := by
  let B : Set ((G.induce (Sᶜ : Set V)).edgeSet → Bool) :=
    {η | Q ((clusterFinset (G.induce (Sᶜ : Set V)) η ⟨v, hv⟩).image Subtype.val)}
  have hset : A ∩ {ω | Q (clusterFinset G ω v)} = A ∩ {ω | restrictConfig G S ω ∈ B} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B]
    refine and_congr_right fun hω ↦ ?_
    rw [clusterFinset_eq_image_induce_compl G S ω (hA_closed ω hω) hv]
  rw [hset]
  exact bondMeasure_real_inter_restrictConfig_eq G p S hA_dep B

/-- Conditioning on any prefix history atom `iterAtom ... t h` with nonempty remaining vertices:
revealing the cluster of `vPick (removedOfHistory h) hS` distributes as a cluster in
`G - removedOfHistory h`. -/
theorem bondMeasure_real_iterAtom_inter_clusterFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : unitInterval)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (hvPick : ∀ S h, vPick S h ∈ Finset.univ \ S)
    (winPred failPred : Finset V → Finset V → Prop)
    (t : ℕ) (h : List (Finset V))
    (hS : (Finset.univ \ removedOfHistory h).Nonempty)
    (Q : Finset V → Prop) :
    let S := removedOfHistory h
    let v := vPick S hS
    (G.bondMeasure p).real
        (iterAtom G vPick winPred failPred t h ∩ {ω | Q (clusterFinset G ω v)}) =
      (G.bondMeasure p).real (iterAtom G vPick winPred failPred t h) *
        ((G.induce (Sᶜ : Set V)).bondMeasure p).real
          {η | Q ((clusterFinset (G.induce (Sᶜ : Set V)) η
            ⟨v, (Finset.mem_sdiff.mp (hvPick S hS)).2⟩).image Subtype.val)} := by
  intro S v
  exact bondMeasure_real_inter_clusterFinset_eq G p S
    (fun ω₁ ω₂ hagree ↦ iterAtom_mem_iff_of_agree_on_edgeTouch G vPick winPred failPred t h hagree)
    (fun ω hω ↦ iterAtom_boundary_false G vPick winPred failPred hω)
    (Finset.mem_sdiff.mp (hvPick S hS)).2 Q

/-- Inductive bound on the active survival probability (`≤ α ^ t`) and failure probability
(`≤ t * β`) of `iterRun` for all `t ≤ T`. -/
theorem iterRun_active_and_fail_measureReal_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : unitInterval)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (hvPick : ∀ S h, vPick S h ∈ Finset.univ \ S)
    (winPred failPred : Finset V → Finset V → Prop)
    (T : ℕ) (α β : ℝ) (hα : 0 ≤ α) (_hβ : 0 ≤ β)
    (Inv : ℕ → Finset V → Prop)
    (hI_init : Inv 0 ∅)
    (hI_nonempty : ∀ t ≤ T, ∀ S, Inv t S → (Finset.univ \ S).Nonempty)
    (hI_step : ∀ t < T, ∀ S C, Inv t S → ¬ winPred S C → ¬ failPred S C → Inv (t + 1) (S ∪ C))
    (hwin_prob : ∀ t (ht : t < T) S (hIS : Inv t S),
      ((G.induce (Sᶜ : Set V)).bondMeasure p).real
        {η | ¬ winPred S
          ((clusterFinset (G.induce (Sᶜ : Set V)) η
            ⟨vPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS),
              (Finset.mem_sdiff.mp
                (hvPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS))).2⟩).image
            Subtype.val)} ≤ α)
    (hfail_prob : ∀ t (ht : t < T) S (hIS : Inv t S),
      ((G.induce (Sᶜ : Set V)).bondMeasure p).real
        {η | ¬ winPred S
            ((clusterFinset (G.induce (Sᶜ : Set V)) η
              ⟨vPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS),
                (Finset.mem_sdiff.mp
                  (hvPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS))).2⟩).image
              Subtype.val) ∧
          failPred S
            ((clusterFinset (G.induce (Sᶜ : Set V)) η
              ⟨vPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS),
                (Finset.mem_sdiff.mp
                  (hvPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS))).2⟩).image
              Subtype.val)} ≤ β) :
    ∀ t ≤ T,
      (G.bondMeasure p).real
          {ω | (iterRun G vPick winPred failPred ω t).nowin = true ∧
            (iterRun G vPick winPred failPred ω t).nofail = true} ≤ α ^ t ∧
        (G.bondMeasure p).real
          {ω | (iterRun G vPick winPred failPred ω t).nofail = false} ≤ (t : ℝ) * β := by
  classical
  let μ := G.bondMeasure p
  let Active : ℕ → Set (G.edgeSet → Bool) := fun t ↦
    {ω | (iterRun G vPick winPred failPred ω t).nowin = true ∧
      (iterRun G vPick winPred failPred ω t).nofail = true}
  let Fail : ℕ → Set (G.edgeSet → Bool) := fun t ↦
    {ω | (iterRun G vPick winPred failPred ω t).nofail = false}
  have hm_all : ∀ s : Set (G.edgeSet → Bool), MeasurableSet s := fun s ↦ by
    rw [measurableSpace_pi_bool_eq_top]
    exact MeasurableSpace.measurableSet_top
  intro t ht
  induction t with
  | zero =>
    have hA0 : Active 0 = Set.univ := by
      ext ω
      simp [Active]
    have hF0 : Fail 0 = ∅ := by
      ext ω
      simp [Fail]
    change μ.real (Active 0) ≤ α ^ 0 ∧ μ.real (Fail 0) ≤ ((0 : ℕ) : ℝ) * β
    rw [hA0, hF0]
    simp [μ]
  | succ t ih =>
    obtain ⟨ihA, ihF⟩ := ih (Nat.le_of_lt ht)
    let _ : Fintype (G.edgeSet → Bool) := Fintype.ofFinite (G.edgeSet → Bool)
    let H : Finset (List (Finset V)) :=
      (Finset.univ.filter fun ω : G.edgeSet → Bool ↦
        (iterRun G vPick winPred failPred ω t).nowin = true ∧
        (iterRun G vPick winPred failPred ω t).nofail = true).image
        fun ω ↦ (iterRun G vPick winPred failPred ω t).history
    have hH_nonempty : ∀ h ∈ H, (iterAtom G vPick winPred failPred t h).Nonempty := by
      intro h hh
      rcases Finset.mem_image.mp hh with ⟨ω, hω, rfl⟩
      rcases Finset.mem_filter.mp hω with ⟨_, hnw, hnf⟩
      exact ⟨ω, rfl, hnw, hnf⟩
    have hActive_part :
        Active t = ⋃ h ∈ H, iterAtom G vPick winPred failPred t h := by
      ext ω
      simp only [Set.mem_iUnion, mem_iterAtom, exists_prop, Active, H]
      constructor
      · rintro ⟨hnw, hnf⟩
        refine ⟨(iterRun G vPick winPred failPred ω t).history, ?_, rfl, hnw, hnf⟩
        exact Finset.mem_image.mpr
          ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hnw, hnf⟩, rfl⟩
      · rintro ⟨h, _, _, hnw, hnf⟩
        exact ⟨hnw, hnf⟩
    have hActive_disj : Set.PairwiseDisjoint (H : Set (List (Finset V)))
        (fun h ↦ iterAtom G vPick winPred failPred t h) := by
      intro h₁ _ h₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro ω hω₁ hω₂
      exact hne (hω₁.1.symm.trans hω₂.1)
    have hActive_sum :
        μ.real (Active t) = ∑ h ∈ H, μ.real (iterAtom G vPick winPred failPred t h) := by
      rw [hActive_part]
      exact measureReal_biUnion_finset hActive_disj (fun h _ ↦ hm_all _)
        (fun h _ ↦ measure_ne_top μ _)
    have hActive_succ_sub : Active (t + 1) ⊆ Active t := by
      intro ω ⟨hnw, hnf⟩
      exact ⟨iterRun_nowin_of_succ G vPick winPred failPred ω hnw,
        iterRun_nofail_of_succ G vPick winPred failPred ω hnf⟩
    have hActive_succ_part :
        Active (t + 1) = ⋃ h ∈ H, iterAtom G vPick winPred failPred t h ∩ Active (t + 1) := by
      rw [← Set.iUnion₂_inter, ← hActive_part]
      exact (Set.inter_eq_right.mpr hActive_succ_sub).symm
    have hActive_succ_sum : μ.real (Active (t + 1)) =
        ∑ h ∈ H, μ.real (iterAtom G vPick winPred failPred t h ∩ Active (t + 1)) := by
      conv_lhs => rw [hActive_succ_part]
      exact measureReal_biUnion_finset
        (fun h₁ hh₁ h₂ hh₂ hne ↦
          (hActive_disj hh₁ hh₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
        (fun h _ ↦ hm_all _) (fun h _ ↦ measure_ne_top μ _)
    have hFail_succ_sub : Fail (t + 1) ⊆ Fail t ∪ (Active t ∩ Fail (t + 1)) := by
      intro ω hω
      by_cases hnf : (iterRun G vPick winPred failPred ω t).nofail = false
      · exact Or.inl hnf
      · have hnf_t : (iterRun G vPick winPred failPred ω t).nofail = true :=
          Bool.eq_true_of_not_eq_false hnf
        have hnw_t : (iterRun G vPick winPred failPred ω t).nowin = true := by
          by_contra hnw
          have hnw_f : (iterRun G vPick winPred failPred ω t).nowin = false :=
            Bool.eq_false_iff.mpr hnw
          have hstep := iterStep_of_not_active G vPick winPred failPred ω (Or.inl hnw_f)
          have hfail_eq : (iterRun G vPick winPred failPred ω (t + 1)).nofail = true := by
            rw [iterRun_succ, hstep]
            exact hnf_t
          exact Bool.false_ne_true (hω.symm.trans hfail_eq)
        exact Or.inr ⟨⟨hnw_t, hnf_t⟩, hω⟩
    have hActiveFail_part :
        Active t ∩ Fail (t + 1) =
          ⋃ h ∈ H, iterAtom G vPick winPred failPred t h ∩ Fail (t + 1) := by
      rw [← Set.iUnion₂_inter, ← hActive_part]
    have hActiveFail_sum : μ.real (Active t ∩ Fail (t + 1)) =
        ∑ h ∈ H, μ.real (iterAtom G vPick winPred failPred t h ∩ Fail (t + 1)) := by
      rw [hActiveFail_part]
      exact measureReal_biUnion_finset
        (fun h₁ hh₁ h₂ hh₂ hne ↦
          (hActive_disj hh₁ hh₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
        (fun h _ ↦ hm_all _) (fun h _ ↦ measure_ne_top μ _)
    have hstepA : ∀ h ∈ H,
        μ.real (iterAtom G vPick winPred failPred t h ∩ Active (t + 1)) ≤
          μ.real (iterAtom G vPick winPred failPred t h) * α := by
      intro h hh
      obtain ⟨ω₀, hω₀⟩ := hH_nonempty h hh
      have hIS : Inv t (removedOfHistory h) :=
        iterAtom_invariant G vPick winPred failPred T Inv hI_init hI_step
          (Nat.le_of_lt ht) hω₀
      let S := removedOfHistory h
      let hS : (Finset.univ \ S).Nonempty := hI_nonempty t (Nat.le_of_lt ht) S hIS
      let v := vPick S hS
      have hsub : iterAtom G vPick winPred failPred t h ∩ Active (t + 1) ⊆
          iterAtom G vPick winPred failPred t h ∩ {ω | ¬ winPred S (clusterFinset G ω v)} := by
        intro ω ⟨hω, hnw', _⟩
        refine ⟨hω, ?_⟩
        rcases (mem_iterAtom _ _ _ _ _ _ _).mp hω with ⟨hhist, hnw, hnf⟩
        have hS' : (Finset.univ \ removedOfHistory
            (iterRun G vPick winPred failPred ω t).history).Nonempty := by
          rwa [hhist]
        rw [iterRun_succ, iterStep_of_active_nonempty G vPick winPred failPred ω hnw hnf hS']
          at hnw'
        dsimp only at hnw'
        rw [Bool.not_eq_true', decide_eq_false_iff_not] at hnw'
        simp only [hhist] at hnw'
        exact hnw'
      calc
        μ.real (iterAtom G vPick winPred failPred t h ∩ Active (t + 1))
          ≤ μ.real (iterAtom G vPick winPred failPred t h ∩
              {ω | ¬ winPred S (clusterFinset G ω v)}) := measureReal_mono hsub
        _ = μ.real (iterAtom G vPick winPred failPred t h) *
              ((G.induce (Sᶜ : Set V)).bondMeasure p).real
                {η | ¬ winPred S ((clusterFinset (G.induce (Sᶜ : Set V)) η
                  ⟨v, (Finset.mem_sdiff.mp (hvPick S hS)).2⟩).image Subtype.val)} :=
            bondMeasure_real_iterAtom_inter_clusterFinset_eq G p vPick hvPick winPred failPred
              t h hS (fun C ↦ ¬ winPred S C)
        _ ≤ μ.real (iterAtom G vPick winPred failPred t h) * α :=
            mul_le_mul_of_nonneg_left (hwin_prob t ht S hIS) measureReal_nonneg
    have hstepF : ∀ h ∈ H,
        μ.real (iterAtom G vPick winPred failPred t h ∩ Fail (t + 1)) ≤
          μ.real (iterAtom G vPick winPred failPred t h) * β := by
      intro h hh
      obtain ⟨ω₀, hω₀⟩ := hH_nonempty h hh
      have hIS : Inv t (removedOfHistory h) :=
        iterAtom_invariant G vPick winPred failPred T Inv hI_init hI_step
          (Nat.le_of_lt ht) hω₀
      let S := removedOfHistory h
      let hS : (Finset.univ \ S).Nonempty := hI_nonempty t (Nat.le_of_lt ht) S hIS
      let v := vPick S hS
      have hsub : iterAtom G vPick winPred failPred t h ∩ Fail (t + 1) ⊆
          iterAtom G vPick winPred failPred t h ∩
            {ω | ¬ winPred S (clusterFinset G ω v) ∧ failPred S (clusterFinset G ω v)} := by
        intro ω ⟨hω, hnf'⟩
        refine ⟨hω, ?_⟩
        rcases (mem_iterAtom _ _ _ _ _ _ _).mp hω with ⟨hhist, hnw, hnf⟩
        have hS' : (Finset.univ \ removedOfHistory
            (iterRun G vPick winPred failPred ω t).history).Nonempty := by
          rwa [hhist]
        change (iterRun G vPick winPred failPred ω (t + 1)).nofail = false at hnf'
        rw [iterRun_succ, iterStep_of_active_nonempty G vPick winPred failPred ω hnw hnf hS']
          at hnf'
        dsimp only at hnf'
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
          decide_eq_true_eq] at hnf'
        simp only [hhist] at hnf'
        exact hnf'
      calc
        μ.real (iterAtom G vPick winPred failPred t h ∩ Fail (t + 1))
          ≤ μ.real (iterAtom G vPick winPred failPred t h ∩
              {ω | ¬ winPred S (clusterFinset G ω v) ∧ failPred S (clusterFinset G ω v)}) :=
            measureReal_mono hsub
        _ = μ.real (iterAtom G vPick winPred failPred t h) *
              ((G.induce (Sᶜ : Set V)).bondMeasure p).real
                {η | ¬ winPred S ((clusterFinset (G.induce (Sᶜ : Set V)) η
                    ⟨v, (Finset.mem_sdiff.mp (hvPick S hS)).2⟩).image Subtype.val) ∧
                  failPred S ((clusterFinset (G.induce (Sᶜ : Set V)) η
                    ⟨v, (Finset.mem_sdiff.mp (hvPick S hS)).2⟩).image Subtype.val)} :=
            bondMeasure_real_iterAtom_inter_clusterFinset_eq G p vPick hvPick winPred failPred
              t h hS (fun C ↦ ¬ winPred S C ∧ failPred S C)
        _ ≤ μ.real (iterAtom G vPick winPred failPred t h) * β :=
            mul_le_mul_of_nonneg_left (hfail_prob t ht S hIS) measureReal_nonneg
    refine ⟨?_, ?_⟩
    · calc
        μ.real (Active (t + 1))
          = ∑ h ∈ H, μ.real (iterAtom G vPick winPred failPred t h ∩ Active (t + 1)) :=
              hActive_succ_sum
        _ ≤ ∑ h ∈ H, μ.real (iterAtom G vPick winPred failPred t h) * α :=
              Finset.sum_le_sum hstepA
        _ = μ.real (Active t) * α := by rw [← Finset.sum_mul, hActive_sum]
        _ ≤ α ^ t * α := mul_le_mul_of_nonneg_right ihA hα
        _ = α ^ (t + 1) := by rw [pow_succ]
    · have hActive_le_one : μ.real (Active t) ≤ 1 := by
        simp [μ]
      have hFail_step : μ.real (Active t ∩ Fail (t + 1)) ≤ β := by
        calc
          μ.real (Active t ∩ Fail (t + 1))
            = ∑ h ∈ H, μ.real (iterAtom G vPick winPred failPred t h ∩ Fail (t + 1)) :=
                hActiveFail_sum
          _ ≤ ∑ h ∈ H, μ.real (iterAtom G vPick winPred failPred t h) * β :=
                Finset.sum_le_sum hstepF
          _ = μ.real (Active t) * β := by rw [← Finset.sum_mul, hActive_sum]
          _ ≤ 1 * β := mul_le_mul_of_nonneg_right hActive_le_one _hβ
          _ = β := one_mul β
      have hFail_union : μ.real (Fail (t + 1)) ≤
          μ.real (Fail t) + μ.real (Active t ∩ Fail (t + 1)) :=
        (measureReal_mono hFail_succ_sub).trans (measureReal_union_le _ _)
      calc
        μ.real (Fail (t + 1))
          ≤ μ.real (Fail t) + μ.real (Active t ∩ Fail (t + 1)) := hFail_union
        _ ≤ (t : ℝ) * β + β := add_le_add ihF hFail_step
        _ = ((t + 1 : ℕ) : ℝ) * β := by push_cast; ring

/-- Master deferred-decision bound: after `T` iterations, the probability that `iterRun` has not
won is at most `α ^ T + (T : ℝ) * β`. -/
theorem iterRun_nowin_measureReal_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : unitInterval)
    (vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V)
    (hvPick : ∀ S h, vPick S h ∈ Finset.univ \ S)
    (winPred failPred : Finset V → Finset V → Prop)
    (T : ℕ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (Inv : ℕ → Finset V → Prop)
    (hI_init : Inv 0 ∅)
    (hI_nonempty : ∀ t ≤ T, ∀ S, Inv t S → (Finset.univ \ S).Nonempty)
    (hI_step : ∀ t < T, ∀ S C, Inv t S → ¬ winPred S C → ¬ failPred S C → Inv (t + 1) (S ∪ C))
    (hwin_prob : ∀ t (ht : t < T) S (hIS : Inv t S),
      ((G.induce (Sᶜ : Set V)).bondMeasure p).real
        {η | ¬ winPred S
          ((clusterFinset (G.induce (Sᶜ : Set V)) η
            ⟨vPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS),
              (Finset.mem_sdiff.mp
                (hvPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS))).2⟩).image
            Subtype.val)} ≤ α)
    (hfail_prob : ∀ t (ht : t < T) S (hIS : Inv t S),
      ((G.induce (Sᶜ : Set V)).bondMeasure p).real
        {η | ¬ winPred S
            ((clusterFinset (G.induce (Sᶜ : Set V)) η
              ⟨vPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS),
                (Finset.mem_sdiff.mp
                  (hvPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS))).2⟩).image
              Subtype.val) ∧
          failPred S
            ((clusterFinset (G.induce (Sᶜ : Set V)) η
              ⟨vPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS),
                (Finset.mem_sdiff.mp
                  (hvPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS))).2⟩).image
              Subtype.val)} ≤ β) :
    (G.bondMeasure p).real {ω | (iterRun G vPick winPred failPred ω T).nowin = true} ≤
      α ^ T + (T : ℝ) * β := by
  have hT := iterRun_active_and_fail_measureReal_le G p vPick hvPick winPred failPred T α β hα hβ
    Inv hI_init hI_nonempty hI_step hwin_prob hfail_prob T le_rfl
  have hsub : {ω : G.edgeSet → Bool | (iterRun G vPick winPred failPred ω T).nowin = true} ⊆
      {ω | (iterRun G vPick winPred failPred ω T).nowin = true ∧
          (iterRun G vPick winPred failPred ω T).nofail = true} ∪
        {ω | (iterRun G vPick winPred failPred ω T).nofail = false} := by
    intro ω hnw
    cases hnf : (iterRun G vPick winPred failPred ω T).nofail
    · exact Or.inr hnf
    · exact Or.inl ⟨hnw, hnf⟩
  have hle : (G.bondMeasure p).real
      {ω | (iterRun G vPick winPred failPred ω T).nowin = true} ≤
      (G.bondMeasure p).real
          {ω | (iterRun G vPick winPred failPred ω T).nowin = true ∧
            (iterRun G vPick winPred failPred ω T).nofail = true} +
        (G.bondMeasure p).real
          {ω | (iterRun G vPick winPred failPred ω T).nofail = false} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  exact hle.trans (add_le_add hT.1 hT.2)

end PrefixAtomsAndBound

end Papers.arxiv_2608_19145
