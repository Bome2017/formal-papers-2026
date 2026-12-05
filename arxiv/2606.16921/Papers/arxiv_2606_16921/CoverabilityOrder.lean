module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_16921.CoverabilityOut
public import Papers.arxiv_2606_16921.FactorCriticalPartition

/-!
# Contracted Hypergraph, Induced Edge Orders, and Coverability Lifting

This module formalizes the contracted `3`-uniform hypergraph `H'`, induced strict linear edge
orders under vertex contraction, commuting of contraction and preceding-edge subgraphs, and lifting
of `G'!H'` covers back to `G!H` covers for Subsection 3.3 of Eli Berger and Ron Holzman,
*A sharp bound on the integrality gap in the $3$-set cover problem* (`arXiv:2606.16921v1`).

## Main declarations

- **Contracted hypergraph and edge order**:
  `Papers.arxiv_2606_16921.SimpleGraph.contractVert`,
  `Papers.arxiv_2606_16921.SimpleGraph.contractHypergraph`,
  `Papers.arxiv_2606_16921.SimpleGraph.contractHypergraph_def`,
  `Papers.arxiv_2606_16921.SimpleGraph.minPreimageEdge`,
  `Papers.arxiv_2606_16921.SimpleGraph.contractEdgeOrder`.
- **Coverability lifting**:
  `Papers.arxiv_2606_16921.isGHCoverable_of_contractHypergraph`.

## Source correspondence

Corresponds to Subsection 3.3 (lines 423–456 and 481–483) of
`3_cover.tex` (`arXiv:2606.16921v1`), under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16921

open scoped Finset _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def even_matchedOn unmatchedOn unmatchedOn_def
  matchedOn_add_unmatchedOn)

universe u

namespace SimpleGraph

/-! ### 1. Contracted Hypergraph and Edge-Order Transport -/

section ContractHypergraphAndOrder

variable {V : Type*}

/-- Vertex projection `V → Option {v : V // v ∉ X}` sending `v ∈ X` to `none` and `v ∉ X` to
`some ⟨v, hv⟩`. -/
@[expose] noncomputable def contractVert (X : Set V) (v : V) : Option {v : V // v ∉ X} :=
  @dite _ (v ∈ X) (Classical.propDecidable _) (fun _ ↦ none) (fun hv ↦ some ⟨v, hv⟩)

lemma contractVert_def (X : Set V) (v : V) :
    contractVert X v =
      @dite _ (v ∈ X) (Classical.propDecidable _) (fun _ ↦ none) (fun hv ↦ some ⟨v, hv⟩) := rfl

@[simp]
lemma contractVert_of_mem {X : Set V} {v : V} (hv : v ∈ X) :
    contractVert X v = none := by
  simp [contractVert_def, hv]

@[simp]
lemma contractVert_of_notMem {X : Set V} {v : V} (hv : v ∉ X) :
    contractVert X v = some ⟨v, hv⟩ := by
  simp [contractVert_def, hv]

lemma contractVert_eq_none_iff {X : Set V} {v : V} :
    contractVert X v = none ↔ v ∈ X := by
  by_cases hv : v ∈ X <;> simp [hv]

lemma contractVert_injOn_compl (X : Set V) : Set.InjOn (contractVert X) Xᶜ := by
  intro a ha b hb h
  rw [contractVert_of_notMem ha, contractVert_of_notMem hb] at h
  exact congrArg Subtype.val (Option.some.inj h)

lemma contract_adj_imp_exists_contractVert (G : SimpleGraph V) (X : Set V)
    {a' b' : Option {v : V // v ∉ X}} (hadj : (contract G X).Adj a' b') :
    ∃ a b : V, G.Adj a b ∧ contractVert X a = a' ∧ contractVert X b = b' := by
  rcases a' with _ | u <;> rcases b' with _ | w
  · exact False.elim hadj
  · rcases hadj with ⟨v, hvX, hvw⟩
    exact ⟨v, w.1, hvw, contractVert_of_mem hvX, contractVert_of_notMem w.2⟩
  · rcases hadj with ⟨v, hvX, huv⟩
    exact ⟨u.1, v, huv, contractVert_of_notMem u.2, contractVert_of_mem hvX⟩
  · exact ⟨u.1, w.1, hadj, contractVert_of_notMem u.2, contractVert_of_notMem w.2⟩

lemma contract_adj_of_adj {G : SimpleGraph V} (X : Set V) {a b : V} (hab : G.Adj a b)
    (hne : contractVert X a ≠ contractVert X b) :
    (contract G X).Adj (contractVert X a) (contractVert X b) := by
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
  · simp [ha, hb] at hne
  · rw [contractVert_of_mem ha, contractVert_of_notMem hb]
    exact ⟨a, ha, hab⟩
  · rw [contractVert_of_notMem ha, contractVert_of_mem hb]
    exact ⟨b, hb, hab⟩
  · rw [contractVert_of_notMem ha, contractVert_of_notMem hb]
    exact hab

/-- The contracted `3`-uniform hypergraph `H'` on `Option {v : V // v ∉ X}`: hyperedges avoiding
`none` coincide with hyperedges of `H` disjoint from `X`, while hyperedges containing `none` are
triples `{some u₁, some u₂, none}` (`u₁ ≠ u₂`) such that `X ∪ {u₁.1, u₂.1}` is `G!H` coverable
and `{some u₁, some u₂, none}` contains at least two edges of `contract G X`. -/
@[expose] def contractHypergraph (G : SimpleGraph V) (H : Hypergraph V) (X : Set V) :
    Hypergraph (Option {v : V // v ∉ X}) where
  vertexSet := Set.univ
  edgeSet := {e' |
    (∃ S : Set {v : V // v ∉ X}, e' = Option.some '' S ∧ (Subtype.val '' S) ∈ E(H)) ∨
    (∃ u₁ u₂ : {v : V // v ∉ X}, u₁ ≠ u₂ ∧ e' = {some u₁, some u₂, none} ∧
      IsGHCoverable G H (X ∪ {u₁.1, u₂.1}) ∧
      ContainsTwoEdgesOf (contract G X) e')}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ ↦ trivial

lemma contractHypergraph_def (G : SimpleGraph V) (H : Hypergraph V) (X : Set V) :
    E(contractHypergraph G H X) = {e' |
      (∃ S : Set {v : V // v ∉ X}, e' = Option.some '' S ∧ (Subtype.val '' S) ∈ E(H)) ∨
      (∃ u₁ u₂ : {v : V // v ∉ X}, u₁ ≠ u₂ ∧ e' = {some u₁, some u₂, none} ∧
        IsGHCoverable G H (X ∪ {u₁.1, u₂.1}) ∧
        ContainsTwoEdgesOf (contract G X) e')} := rfl

lemma contractHypergraph_isUniform {G : SimpleGraph V} {H : Hypergraph V} (hu : H.IsUniform 3)
    (X : Set V) : (contractHypergraph G H X).IsUniform 3 := by
  intro e' he'
  rw [contractHypergraph_def] at he'
  rcases he' with ⟨S, rfl, hSH⟩ | ⟨u₁, u₂, hne, rfl, _, _⟩
  · obtain ⟨hfin_img, hcard_img⟩ := hu _ hSH
    have hfin_S : S.Finite := hfin_img.of_finite_image Subtype.val_injective.injOn
    have hcard_S : S.ncard = 3 := by
      rwa [Set.ncard_image_of_injective S Subtype.val_injective] at hcard_img
    exact ⟨hfin_S.image Option.some,
      (Set.ncard_image_of_injective S (Option.some_injective _)).trans hcard_S⟩
  · have h1 : (some u₁ : Option {v : V // v ∉ X}) ∉ ({some u₂, none} : Set _) := by
      simp [hne]
    have h2 : (some u₂ : Option {v : V // v ∉ X}) ≠ none := Option.some_ne_none _
    refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem h1, Set.ncard_pair h2]

lemma contractHypergraph_containsTwoEdges {G : SimpleGraph V} {H : Hypergraph V}
    (htwo : ∀ e ∈ E(H), ContainsTwoEdgesOf G e) (X : Set V) :
    ∀ e' ∈ E(contractHypergraph G H X), ContainsTwoEdgesOf (contract G X) e' := by
  intro e' he'
  rw [contractHypergraph_def] at he'
  rcases he' with ⟨S, rfl, hSH⟩ | ⟨_, _, _, rfl, _, htwo'⟩
  · obtain ⟨p₁, p₂, hpne, hp₁, hp₂, he₁, he₂⟩ := (containsTwoEdgesOf_iff G _).mp (htwo _ hSH)
    have hneV : Nonempty V := by
      induction p₁ using Sym2.ind with
      | _ a _ => exact ⟨a⟩
    let v₀ : V := Classical.choice hneV
    have hlift_edge : ∀ p ∈ G.edgeSet, (∀ v ∈ p, v ∈ Subtype.val '' S) →
        ∃ q : Sym2 (Option {v : V // v ∉ X}),
          q ∈ (contract G X).edgeSet ∧ (∀ w ∈ q, w ∈ Option.some '' S) ∧
          Sym2.map (fun w : Option {v : V // v ∉ X} ↦ w.elim v₀ Subtype.val) q = p := by
      intro p hp hep
      induction p using Sym2.ind with
      | _ a b =>
        obtain ⟨ua, huaS, h_ua⟩ := hep a (Sym2.mem_mk_left a b)
        obtain ⟨ub, hubS, h_ub⟩ := hep b (Sym2.mem_mk_right a b)
        subst h_ua h_ub
        refine ⟨s(some ua, some ub), hp, fun w hw ↦ ?_, rfl⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨ua, huaS, rfl⟩
        · exact ⟨ub, hubS, rfl⟩
    obtain ⟨q₁, hq₁G, hq₁S, hq₁_proj⟩ := hlift_edge p₁ hp₁ he₁
    obtain ⟨q₂, hq₂G, hq₂S, hq₂_proj⟩ := hlift_edge p₂ hp₂ he₂
    refine (containsTwoEdgesOf_iff (contract G X) _).mpr
      ⟨q₁, q₂, fun hqeq ↦ hpne (hq₁_proj ▸ hq₂_proj ▸ congrArg _ hqeq), hq₁G, hq₂G, hq₁S, hq₂S⟩
  · exact htwo'

/-- Any nonempty `Finset` in a strict total order has a unique `lt`-minimum element. -/
private lemma exists_min_of_isStrictTotalOrder {α : Type*} (lt : α → α → Prop)
    [IsStrictTotalOrder α lt] (S : Finset α) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, b ≠ a → lt a b := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert x T hx ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hm_min⟩ := ih hT
      rcases trichotomous_of lt x m with hxm | rfl | hmx
      · refine ⟨x, Finset.mem_insert_self x T, fun b hb hbx ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbT
        · exact (hbx rfl).elim
        · by_cases hbm : b = m
          · subst hbm; exact hxm
          · exact trans_of lt hxm (hm_min b hbT hbm)
      · exact (hx hmT).elim
      · refine ⟨m, Finset.mem_insert_of_mem hmT, fun b hb hbm ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbT
        · exact hmx
        · exact hm_min b hbT hbm
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      exact ⟨x, Finset.mem_singleton_self x, fun b hb hbx ↦
        (hbx (Finset.mem_singleton.mp hb)).elim⟩

private noncomputable def preimageEdgesFinset [Finite V] (G : SimpleGraph V) (X : Set V)
    (p' : (contract G X).edgeSet) : Finset G.edgeSet := by
  classical
  let : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter fun p : G.edgeSet ↦ Sym2.map (contractVert X) p.1 = p'.1

private lemma preimageEdgesFinset_nonempty [Finite V] (G : SimpleGraph V) (X : Set V)
    (p' : (contract G X).edgeSet) : (preimageEdgesFinset G X p').Nonempty := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨p', hp'⟩ := p'
  induction p' using Sym2.ind with
  | _ a' b' =>
    obtain ⟨a, b, hab, rfl, rfl⟩ := contract_adj_imp_exists_contractVert G X hp'
    refine ⟨⟨s(a, b), hab⟩, ?_⟩
    dsimp only [preimageEdgesFinset]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

/-- The `lt`-minimum preimage edge in `G.edgeSet` of a contracted edge
`p' : (contract G X).edgeSet`. -/
noncomputable def minPreimageEdge [Finite V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (X : Set V) (p' : (contract G X).edgeSet) : G.edgeSet :=
  (exists_min_of_isStrictTotalOrder lt (preimageEdgesFinset G X p')
    (preimageEdgesFinset_nonempty G X p')).choose

private lemma minPreimageEdge_spec [Finite V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (X : Set V) (p' : (contract G X).edgeSet) :
    Sym2.map (contractVert X) (minPreimageEdge G lt X p').1 = p'.1 ∧
      ∀ q : G.edgeSet, Sym2.map (contractVert X) q.1 = p'.1 →
        q ≠ minPreimageEdge G lt X p' → lt (minPreimageEdge G lt X p') q := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hspec := (exists_min_of_isStrictTotalOrder lt (preimageEdgesFinset G X p')
    (preimageEdgesFinset_nonempty G X p')).choose_spec
  change minPreimageEdge G lt X p' ∈ preimageEdgesFinset G X p' ∧ _ at hspec
  refine ⟨?_, fun q hq hne ↦ hspec.2 q ?_ hne⟩
  · have hm := hspec.1
    dsimp only [preimageEdgesFinset] at hm
    exact (Finset.mem_filter.mp hm).2
  · dsimp only [preimageEdgesFinset]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩

lemma minPreimageEdge_injective [Finite V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (X : Set V) : Function.Injective (minPreimageEdge G lt X) := by
  intro p'₁ p'₂ h
  apply Subtype.ext
  rw [← (minPreimageEdge_spec G lt X p'₁).1, ← (minPreimageEdge_spec G lt X p'₂).1, h]

/-- Induced strict linear order on `(contract G X).edgeSet` via `minPreimageEdge`. -/
def contractEdgeOrder [Finite V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (X : Set V) (p'₁ p'₂ : (contract G X).edgeSet) : Prop :=
  lt (minPreimageEdge G lt X p'₁) (minPreimageEdge G lt X p'₂)

instance instIsStrictTotalOrderContractEdgeOrder [Finite V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (X : Set V) : IsStrictTotalOrder (contract G X).edgeSet (contractEdgeOrder G lt X) where
  irrefl _ h := irrefl_of lt _ h
  trans _ _ _ h1 h2 := trans_of lt h1 h2
  trichotomous p'₁ p'₂ h1 h2 := by
    rcases trichotomous_of lt (minPreimageEdge G lt X p'₁) (minPreimageEdge G lt X p'₂) with
      hlt1 | heq | hlt2
    · exact (h1 hlt1).elim
    · exact minPreimageEdge_injective G lt X heq
    · exact (h2 hlt2).elim

/-- Contraction commutes with taking preceding subgraphs under `contractEdgeOrder`. -/
theorem precedingSubgraph_contractEdgeOrder_eq [Finite V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (X : Set V) (p' : (contract G X).edgeSet) :
    precedingSubgraph (contract G X) (contractEdgeOrder G lt X) p' =
      contract (precedingSubgraph G lt (minPreimageEdge G lt X p')) X := by
  ext a' b'
  rw [precedingSubgraph_adj_iff]
  constructor
  · rintro ⟨hp', hlt⟩
    dsimp only [contractEdgeOrder] at hlt
    let q := minPreimageEdge G lt X ⟨s(a', b'), hp'⟩
    have hq_map : Sym2.map (contractVert X) q.1 = s(a', b') :=
      (minPreimageEdge_spec G lt X ⟨s(a', b'), hp'⟩).1
    have hq_lt : lt q (minPreimageEdge G lt X p') := hlt
    obtain ⟨q_val, hqG⟩ := q
    induction q_val using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hq_map
      have hne' : a' ≠ b' := (contract G X).ne_of_adj hp'
      rcases hq_map with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [← ha, ← hb] at hne' ⊢
        exact contract_adj_of_adj X ((precedingSubgraph_adj_iff _ _ _ _ _).mpr ⟨hqG, hq_lt⟩) hne'
      · have hqG' : s(b, a) ∈ G.edgeSet := by simpa only [Sym2.eq_swap] using hqG
        have hsub : (⟨s(b, a), hqG'⟩ : G.edgeSet) = ⟨s(a, b), hqG⟩ := Subtype.ext Sym2.eq_swap
        rw [← ha, ← hb] at hne' ⊢
        refine contract_adj_of_adj X ((precedingSubgraph_adj_iff _ _ _ _ _).mpr ⟨hqG', ?_⟩) hne'
        rwa [hsub]
  · intro hadj_c
    have hne' : a' ≠ b' := (contract _ X).ne_of_adj hadj_c
    obtain ⟨a, b, hab_pre, rfl, rfl⟩ := contract_adj_imp_exists_contractVert _ X hadj_c
    obtain ⟨hqG, hlt⟩ := (precedingSubgraph_adj_iff _ _ _ _ _).mp hab_pre
    have hp' : s(contractVert X a, contractVert X b) ∈ (contract G X).edgeSet :=
      contract_adj_of_adj X hqG hne'
    refine ⟨hp', ?_⟩
    dsimp only [contractEdgeOrder]
    let q : G.edgeSet := ⟨s(a, b), hqG⟩
    have hq_map : Sym2.map (contractVert X) q.1 = s(contractVert X a, contractVert X b) := rfl
    by_cases hq_min : q = minPreimageEdge G lt X ⟨_, hp'⟩
    · rw [← hq_min]; exact hlt
    · exact trans_of lt ((minPreimageEdge_spec G lt X ⟨_, hp'⟩).2 q hq_map hq_min) hlt

end ContractHypergraphAndOrder

end SimpleGraph

/-! ### 2. Contraction Coverability Lifting and Gallai–Edmonds Helpers -/

section CoverabilityHelpers

variable {V : Type*}

/-- Transport a perfect matching across a graph isomorphism given by explicit maps. -/
lemma exists_pm_of_bij {W₁ W₂ : Type*}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (toFun : W₁ → W₂) (invFun : W₂ → W₁)
    (left_inv : ∀ x, invFun (toFun x) = x) (right_inv : ∀ y, toFun (invFun y) = y)
    (map_adj : ∀ x y, G₂.Adj (toFun x) (toFun y) ↔ G₁.Adj x y)
    (h : ∃ M : G₁.Subgraph, M.IsPerfectMatching) : ∃ M : G₂.Subgraph, M.IsPerfectMatching :=
  (exists_isPerfectMatching_iff_of_iso
    { toEquiv := { toFun, invFun, left_inv, right_inv }, map_rel_iff' := map_adj _ _ }).mp h

/-- Transport a perfect matching across an equality of vertex subsets. -/
lemma exists_pm_induce_congr {W : Type*} {G : SimpleGraph W} {S T : Set W}
    (hST : S = T) (h : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) :
    ∃ M : (G.induce T).Subgraph, M.IsPerfectMatching := hST ▸ h

/-- Transport a perfect matching along a subgraph inclusion `G₁ ≤ G₂`. -/
lemma exists_pm_induce_mono {W : Type*} {G₁ G₂ : SimpleGraph W} (hle : G₁ ≤ G₂)
    (S : Set W) (h : ∃ M : (G₁.induce S).Subgraph, M.IsPerfectMatching) :
    ∃ M : (G₂.induce S).Subgraph, M.IsPerfectMatching := by
  obtain ⟨M, hM⟩ := h
  have hle' : G₁.induce S ≤ G₂.induce S := fun _ _ hadj ↦ hle hadj
  refine ⟨M.map (_root_.SimpleGraph.Hom.ofLE hle'), hM.1.map_ofLE hle', fun x ↦ ?_⟩
  exact ⟨x, hM.2 x, rfl⟩

/-- Combine perfect matchings on two disjoint sets `A` and `B` into one on `A ∪ B`. -/
lemma exists_pm_union_of_disjoint {W : Type*} {G : SimpleGraph W}
    {A B : Set W} (hdisj : Disjoint A B)
    (hA : ∃ M : (G.induce A).Subgraph, M.IsPerfectMatching)
    (hB : ∃ M : (G.induce B).Subgraph, M.IsPerfectMatching) :
    ∃ M : (G.induce (A ∪ B)).Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨MA, hMA⟩ := hA; obtain ⟨MB, hMB⟩ := hB
  refine ⟨{ verts := Set.univ
            Adj := fun x y ↦
              (∃ (hxA : x.1 ∈ A) (hyA : y.1 ∈ A), MA.Adj ⟨x.1, hxA⟩ ⟨y.1, hyA⟩) ∨
              (∃ (hxB : x.1 ∈ B) (hyB : y.1 ∈ B), MB.Adj ⟨x.1, hxB⟩ ⟨y.1, hyB⟩)
            adj_sub := by rintro x y (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h.adj_sub
            edge_vert := fun _ ↦ trivial
            symm := ⟨by
              rintro x y (⟨a, b, h⟩ | ⟨a, b, h⟩)
              · exact Or.inl ⟨b, a, h.symm⟩
              · exact Or.inr ⟨b, a, h.symm⟩⟩ }, ?_⟩
  rw [_root_.SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro x
  rcases x.2 with hxA | hxB
  · obtain ⟨y, hy, hyu⟩ := _root_.SimpleGraph.Subgraph.isPerfectMatching_iff.mp hMA ⟨x.1, hxA⟩
    exact ⟨⟨y.1, Or.inl y.2⟩, Or.inl ⟨hxA, y.2, hy⟩, fun z hz ↦ hz.elim
      (fun ⟨_, hzA, hzw⟩ ↦ Subtype.ext (congrArg (Subtype.val : A → W) (hyu ⟨z.1, hzA⟩ hzw)))
      fun ⟨hxB, _, _⟩ ↦ (Set.disjoint_left.mp hdisj hxA hxB).elim⟩
  · obtain ⟨y, hy, hyu⟩ := _root_.SimpleGraph.Subgraph.isPerfectMatching_iff.mp hMB ⟨x.1, hxB⟩
    exact ⟨⟨y.1, Or.inr y.2⟩, Or.inr ⟨hxB, y.2, hy⟩, fun z hz ↦ hz.elim
      (fun ⟨hxA, _, _⟩ ↦ (Set.disjoint_left.mp hdisj hxA hxB).elim)
      fun ⟨_, hzB, hzw⟩ ↦ Subtype.ext (congrArg (Subtype.val : B → W) (hyu ⟨z.1, hzB⟩ hzw))⟩

/-- Shifting an odd-cycle factor-critical partition cyclically by `i₀`. -/
lemma IsOddCyclePartition.shift {G : SimpleGraph V} {k : ℕ}
    {U : Fin (2 * k + 1) → Set V} (hU : IsOddCyclePartition G k U) (i₀ : Fin (2 * k + 1)) :
    IsOddCyclePartition G k (fun s ↦ U (i₀ + s)) := by
  obtain ⟨hk, hdisj, hunion, hne, hfcU, hadj⟩ := (isOddCyclePartition_iff G k U).mp hU
  refine (isOddCyclePartition_iff G k _).mpr ⟨hk, ?_, ?_, fun s ↦ hne _, fun s ↦ hfcU _, ?_⟩
  · intro a b hab
    exact hdisj (i₀ + a) (i₀ + b) fun h ↦ hab (add_left_cancel h)
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ v)
    exact ⟨i - i₀, by simpa only [add_sub_cancel] using hvi⟩
  · intro a b hab
    have hab' : i₀ + a ≠ i₀ + b := fun h ↦ hab (add_left_cancel h)
    rw [hadj (i₀ + a) (i₀ + b) hab']
    constructor
    · rintro (h | h)
      · exact Or.inl (add_left_cancel (by simpa only [add_assoc] using h))
      · exact Or.inr (add_left_cancel (by simpa only [add_assoc] using h))
    · rintro (rfl | rfl)
      · exact Or.inl (by rw [add_assoc, add_comm a 1, ← add_assoc])
      · exact Or.inr (by rw [add_assoc])

/-- Lifting a `G'!H'` cover of `Set.univ` back to a `G!H` cover of `Set.univ`. -/
lemma isGHCoverable_of_contractHypergraph [Finite V] {G : SimpleGraph V}
    {H : Hypergraph V} {m : ℕ} {c : Fin (2 * m + 3) → V} (hc : IsInducedOddCycle G m c)
    (hcov' : IsGHCoverable (contract G (Set.range c))
      (contractHypergraph G H (Set.range c)) Set.univ) :
    IsGHCoverable G H Set.univ := by
  classical
  let X := Set.range c
  let G' := contract G X
  let H' := contractHypergraph G H X
  obtain ⟨e'₃, M', he'₃, hcard'3, hM'G, hdisj_e'₃, hpair', hcov'_all⟩ := hcov'
  have hlift_matching : ∀ (F : Finset (Sym2 (Option {v : V // v ∉ X})))
      (A : Set {v : V // v ∉ X}),
      (∀ q ∈ F, q ∈ G'.edgeSet) →
      (F : Set (Sym2 (Option {v : V // v ∉ X}))).Pairwise (fun p q ↦ ∀ w, w ∈ p → w ∉ q) →
      (∀ w : Option {v : V // v ∉ X}, (∃ q ∈ F, w ∈ q) ↔ ∃ u ∈ A, w = some u) →
      ∃ MF : Finset (Sym2 V),
        (∀ p ∈ MF, p ∈ G.edgeSet) ∧
        (MF : Set (Sym2 V)).Pairwise (fun p q ↦ ∀ v, v ∈ p → v ∉ q) ∧
        (∀ v : V, (∃ p ∈ MF, v ∈ p) ↔ v ∈ Subtype.val '' A) := by
    intro F A hFG hFpair hFcov
    let projPair : Sym2 (Option {v : V // v ∉ X}) → Sym2 V :=
      Sym2.map (fun w ↦ w.elim (c 0) Subtype.val)
    refine ⟨F.image projPair, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp hp
      induction q using Sym2.ind with
      | _ a' b' =>
        have hnone_a : a' ≠ none := by
          rintro rfl
          obtain ⟨u, _, hcontra⟩ := (hFcov none).mp ⟨s(none, b'), hqF, Sym2.mem_mk_left _ _⟩
          cases hcontra
        have hnone_b : b' ≠ none := by
          rintro rfl
          obtain ⟨u, _, hcontra⟩ := (hFcov none).mp ⟨s(a', none), hqF, Sym2.mem_mk_right _ _⟩
          cases hcontra
        obtain ⟨ua, rfl⟩ := Option.ne_none_iff_exists'.mp hnone_a
        obtain ⟨ub, rfl⟩ := Option.ne_none_iff_exists'.mp hnone_b
        exact hFG s(some ua, some ub) hqF
    · intro p₁ hp₁ p₂ hp₂ hpne v hvp₁ hvp₂
      obtain ⟨q₁, hq₁F, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨q₂, hq₂F, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₂)
      have hqne : q₁ ≠ q₂ := fun h ↦ hpne (congrArg projPair h)
      have hv_lift : ∀ q ∈ F, v ∈ projPair q →
          ∃ hvX : v ∉ X, (some ⟨v, hvX⟩ : Option {v : V // v ∉ X}) ∈ q := by
        intro q hqF hvq
        induction q using Sym2.ind with
        | _ a' b' =>
          have hnone_a : a' ≠ none := by
            rintro rfl
            obtain ⟨u, _, hc⟩ := (hFcov none).mp ⟨s(none, b'), hqF, Sym2.mem_mk_left _ _⟩
            cases hc
          have hnone_b : b' ≠ none := by
            rintro rfl
            obtain ⟨u, _, hc⟩ := (hFcov none).mp ⟨s(a', none), hqF, Sym2.mem_mk_right _ _⟩
            cases hc
          obtain ⟨ua, rfl⟩ := Option.ne_none_iff_exists'.mp hnone_a
          obtain ⟨ub, rfl⟩ := Option.ne_none_iff_exists'.mp hnone_b
          simp only [projPair, Sym2.map_mk, Option.elim_some, Sym2.mem_iff] at hvq
          rcases hvq with rfl | rfl
          · exact ⟨ua.2, Sym2.mem_mk_left _ _⟩
          · exact ⟨ub.2, Sym2.mem_mk_right _ _⟩
      obtain ⟨hvX, hvq₁⟩ := hv_lift q₁ hq₁F hvp₁
      obtain ⟨_, hvq₂⟩ := hv_lift q₂ hq₂F hvp₂
      exact hFpair (Finset.mem_coe.mpr hq₁F) (Finset.mem_coe.mpr hq₂F) hqne
        (some ⟨v, hvX⟩) hvq₁ hvq₂
    · intro v
      constructor
      · rintro ⟨p, hp, hvp⟩
        obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp hp
        induction q using Sym2.ind with
        | _ a' b' =>
          have hnone_a : a' ≠ none := by
            rintro rfl
            obtain ⟨u, _, hc⟩ := (hFcov none).mp ⟨s(none, b'), hqF, Sym2.mem_mk_left _ _⟩
            cases hc
          have hnone_b : b' ≠ none := by
            rintro rfl
            obtain ⟨u, _, hc⟩ := (hFcov none).mp ⟨s(a', none), hqF, Sym2.mem_mk_right _ _⟩
            cases hc
          obtain ⟨ua, rfl⟩ := Option.ne_none_iff_exists'.mp hnone_a
          obtain ⟨ub, rfl⟩ := Option.ne_none_iff_exists'.mp hnone_b
          simp only [projPair, Sym2.map_mk, Option.elim_some, Sym2.mem_iff] at hvp
          rcases hvp with rfl | rfl
          · obtain ⟨u, huA, hu_eq⟩ := (hFcov (some ua)).mp
              ⟨s(some ua, some ub), hqF, Sym2.mem_mk_left _ _⟩
            cases hu_eq; exact ⟨ua, huA, rfl⟩
          · obtain ⟨u, huA, hu_eq⟩ := (hFcov (some ub)).mp
              ⟨s(some ua, some ub), hqF, Sym2.mem_mk_right _ _⟩
            cases hu_eq; exact ⟨ub, huA, rfl⟩
      · rintro ⟨u, huA, rfl⟩
        obtain ⟨q, hqF, hvq⟩ := (hFcov (some u)).mpr ⟨u, huA, rfl⟩
        refine ⟨projPair q, Finset.mem_image_of_mem projPair hqF, ?_⟩
        induction q using Sym2.ind with
        | _ a' b' =>
          simp only [Sym2.mem_iff] at hvq
          rcases hvq with rfl | rfl
          · exact Sym2.mem_mk_left _ _
          · exact Sym2.mem_mk_right _ _
  rw [contractHypergraph_def] at he'₃
  rcases he'₃ with ⟨S, rfl, hSH⟩ | ⟨u₁, u₂, _, rfl, hcov_pair, _⟩
  · have hnone_not_e'₃ : (none : Option {v : V // v ∉ X}) ∉ Option.some '' S := by
      rintro ⟨_, _, h⟩; cases h
    have hnone_cov : ∃ q₀ ∈ M', (none : Option {v : V // v ∉ X}) ∈ q₀ := by
      rcases (hcov'_all none).mp (Set.mem_univ _) with h1 | h2
      · exact (hnone_not_e'₃ h1).elim
      · exact h2
    obtain ⟨q₀, hq₀M, hnone_q₀⟩ := hnone_cov
    have hq₀G : q₀ ∈ G'.edgeSet := hM'G q₀ hq₀M
    have hq₀_form : ∃ (u₀ : {v : V // v ∉ X}) (v₀ : V),
        v₀ ∈ X ∧ G.Adj u₀.1 v₀ ∧ q₀ = s(some u₀, none) := by
      induction q₀ using Sym2.ind with
      | _ a' b' =>
        simp only [Sym2.mem_iff] at hnone_q₀
        rcases hnone_q₀ with rfl | rfl
        · cases b' with
          | none => exact (G'.loopless.irrefl none hq₀G).elim
          | some u₀ =>
            obtain ⟨v₀, hv₀X, hadj⟩ := hq₀G
            exact ⟨u₀, v₀, hv₀X, hadj.symm, Sym2.eq_swap⟩
        · cases a' with
          | none => exact (G'.loopless.irrefl none hq₀G).elim
          | some u₀ =>
            obtain ⟨v₀, hv₀X, hadj⟩ := hq₀G
            exact ⟨u₀, v₀, hv₀X, hadj, rfl⟩
    obtain ⟨u₀, v₀, hv₀X, hadj₀, hq₀_eq⟩ := hq₀_form
    let F := M'.erase q₀
    let A : Set {v : V // v ∉ X} := {u | u ∉ S ∧ u ≠ u₀}
    have hF_cov : ∀ w : Option {v : V // v ∉ X}, (∃ q ∈ F, w ∈ q) ↔ ∃ u ∈ A, w = some u := by
      intro w
      constructor
      · rintro ⟨q, hqF, hwq⟩
        obtain ⟨hqne, hqM⟩ := Finset.mem_erase.mp hqF
        have hw_not_e'₃ : w ∉ Option.some '' S := hdisj_e'₃ q hqM w hwq
        have hw_not_q₀ : w ∉ q₀ := hpair' (Finset.mem_coe.mpr hqM)
          (Finset.mem_coe.mpr hq₀M) hqne w hwq
        rw [hq₀_eq] at hw_not_q₀
        cases w with
        | none => exact (hw_not_q₀ (Sym2.mem_mk_right _ _)).elim
        | some u =>
          refine ⟨u, ⟨fun huS ↦ hw_not_e'₃ ⟨u, huS, rfl⟩, fun hu₀ ↦ ?_⟩, rfl⟩
          subst hu₀
          exact hw_not_q₀ (Sym2.mem_mk_left _ _)
      · rintro ⟨u, ⟨huS, hu₀⟩, rfl⟩
        rcases (hcov'_all (some u)).mp (Set.mem_univ _) with h1 | ⟨q, hqM, huq⟩
        · rcases h1 with ⟨u', hu'S, heq⟩
          cases heq
          exact (huS hu'S).elim
        · refine ⟨q, Finset.mem_erase.mpr ⟨?_, hqM⟩, huq⟩
          rintro rfl
          rw [hq₀_eq, Sym2.mem_iff] at huq
          rcases huq with h1 | h2
          · exact hu₀ (Option.some.inj h1)
          · cases h2
    obtain ⟨MF, hMFG, hMFpair, hMFcov⟩ := hlift_matching F A
      (fun q hq ↦ hM'G q (Finset.mem_of_mem_erase hq))
      (hpair'.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))) hF_cov
    let e₃ : Set V := Subtype.val '' S
    have hdisj_e₃_pair : Disjoint e₃ {u₀.1, v₀} := by
      rw [Set.disjoint_left]
      rintro w ⟨u, huS, rfl⟩ (h1 | h2)
      · have hu_eq : u = u₀ := Subtype.ext h1
        subst hu_eq
        have h1 : (some u : Option {v : V // v ∉ X}) ∈ Option.some '' S := ⟨u, huS, rfl⟩
        have h2 : (some u : Option {v : V // v ∉ X}) ∈ q₀ := by
          rw [hq₀_eq]; exact Sym2.mem_mk_left _ _
        exact hdisj_e'₃ q₀ hq₀M (some u) h2 h1
      · exact u.2 (h2 ▸ hv₀X)
    have hdisj_rest : Disjoint (e₃ ∪ {u₀.1, v₀}) (X \ {v₀}) := by
      rw [Set.disjoint_left]
      rintro w (⟨u, _, rfl⟩ | rfl | rfl) ⟨hwX, hwv₀⟩
      · exact u.2 hwX
      · exact u₀.2 hwX
      · exact hwv₀ rfl
    have hunion_part : (e₃ ∪ {u₀.1, v₀}) ∪ (X \ {v₀}) = X ∪ e₃ ∪ {u₀.1} := by
      ext w
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
      constructor
      · rintro ((hwe | rfl | rfl) | ⟨hwX, _⟩)
        · exact Or.inl (Or.inr hwe)
        · exact Or.inr rfl
        · exact Or.inl (Or.inl hv₀X)
        · exact Or.inl (Or.inl hwX)
      · rintro ((hwX | hwe) | rfl)
        · by_cases hwv : w = v₀
          · exact Or.inl (Or.inr (Or.inr hwv))
          · exact Or.inr ⟨hwX, hwv⟩
        · exact Or.inl (Or.inl hwe)
        · exact Or.inl (Or.inr (Or.inl rfl))
    have hcov_part : IsGHCoverable G H (X ∪ e₃ ∪ {u₀.1}) :=
      isGHCoverable_of_insert_edge_pm hSH (by
        have hcard' := hcard'3
        rw [Set.ncard_image_of_injective S (Option.some_injective _)] at hcard'
        rw [Set.ncard_image_of_injective S Subtype.val_injective]
        exact hcard') hadj₀ hdisj_e₃_pair hdisj_rest hunion_part.symm
        (hc.toIsOddCycle.exists_perfectMatching_erase hv₀X)
    obtain ⟨e₃', M₁, he₃', hcard3', hM₁G, hdisj₁, hpair₁, hcov₁⟩ := hcov_part
    refine ⟨e₃', M₁ ∪ MF, he₃', hcard3', ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · exact hM₁G p hp₁
      · exact hMFG p hp₂
    · intro p hp v hvp hve₃'
      rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · exact hdisj₁ p hp₁ v hvp hve₃'
      · have hv_part : v ∈ X ∪ e₃ ∪ {u₀.1} := (hcov₁ v).mpr (Or.inl hve₃')
        obtain ⟨u, huA, rfl⟩ := (hMFcov v).mp ⟨p, hp₂, hvp⟩
        rcases hv_part with (huX | ⟨u', hu'S, hu'_eq⟩) | hu₀_eq
        · exact u.2 huX
        · exact huA.1 (Subtype.ext hu'_eq.symm ▸ hu'S)
        · exact huA.2 (Subtype.ext hu₀_eq)
    · intro p hp q hq hpq v hvp hvq
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp₁ | hp₂ <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hq₁ | hq₂
      · exact hpair₁ (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hq₁) hpq v hvp hvq
      · have hv_part : v ∈ X ∪ e₃ ∪ {u₀.1} := (hcov₁ v).mpr (Or.inr ⟨p, hp₁, hvp⟩)
        obtain ⟨u, huA, rfl⟩ := (hMFcov v).mp ⟨q, hq₂, hvq⟩
        rcases hv_part with (huX | ⟨u', hu'S, hu'_eq⟩) | hu₀_eq
        · exact u.2 huX
        · exact huA.1 (Subtype.ext hu'_eq.symm ▸ hu'S)
        · exact huA.2 (Subtype.ext hu₀_eq)
      · obtain ⟨u, huA, rfl⟩ := (hMFcov v).mp ⟨p, hp₂, hvp⟩
        have hv_part : u.1 ∈ X ∪ e₃ ∪ {u₀.1} := (hcov₁ u.1).mpr (Or.inr ⟨q, hq₁, hvq⟩)
        rcases hv_part with (huX | ⟨u', hu'S, hu'_eq⟩) | hu₀_eq
        · exact u.2 huX
        · exact huA.1 (Subtype.ext hu'_eq.symm ▸ hu'S)
        · exact huA.2 (Subtype.ext hu₀_eq)
      · exact hMFpair (Finset.mem_coe.mpr hp₂) (Finset.mem_coe.mpr hq₂) hpq v hvp hvq
    · intro v
      simp only [Set.mem_univ, true_iff]
      have hv_either : v ∈ X ∪ e₃ ∪ {u₀.1} ∨ v ∈ Subtype.val '' A := by
        by_cases hvX : v ∈ X
        · exact Or.inl (Or.inl (Or.inl hvX))
        · by_cases hve₃ : v ∈ e₃
          · exact Or.inl (Or.inl (Or.inr hve₃))
          · by_cases hvu₀ : v = u₀.1
            · exact Or.inl (Or.inr hvu₀)
            · refine Or.inr ⟨⟨v, hvX⟩, ⟨?_, ?_⟩, rfl⟩
              · rintro huS; exact hve₃ ⟨⟨v, hvX⟩, huS, rfl⟩
              · intro h; exact hvu₀ (congrArg Subtype.val h)
      rcases hv_either with h1 | h2
      · rcases (hcov₁ v).mp h1 with h | ⟨p, hp, hvp⟩
        · exact Or.inl h
        · exact Or.inr ⟨p, Finset.mem_union_left _ hp, hvp⟩
      · obtain ⟨p, hp, hvp⟩ := (hMFcov v).mpr h2
        exact Or.inr ⟨p, Finset.mem_union_right _ hp, hvp⟩
  · let A : Set {v : V // v ∉ X} := {u | u ≠ u₁ ∧ u ≠ u₂}
    have hM'_cov : ∀ w : Option {v : V // v ∉ X}, (∃ q ∈ M', w ∈ q) ↔ ∃ u ∈ A, w = some u := by
      intro w
      constructor
      · rintro ⟨q, hqM, hwq⟩
        have hw_not : w ∉ ({some u₁, some u₂, none} : Set _) := hdisj_e'₃ q hqM w hwq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw_not
        cases w with
        | none => exact (hw_not.2.2 rfl).elim
        | some u =>
          exact ⟨u, ⟨fun h ↦ hw_not.1 (congrArg some h), fun h ↦ hw_not.2.1 (congrArg some h)⟩,
            rfl⟩
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        rcases (hcov'_all (some u)).mp (Set.mem_univ _) with h1 | h2
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
          rcases h1 with h | h | h
          · exact (hu1 (Option.some.inj h)).elim
          · exact (hu2 (Option.some.inj h)).elim
          · cases h
        · exact h2
    obtain ⟨MF, hMFG, hMFpair, hMFcov⟩ := hlift_matching M' A hM'G hpair' hM'_cov
    obtain ⟨e₃, M₁, he₃, hcard3, hM₁G, hdisj₁, hpair₁, hcov₁⟩ := hcov_pair
    refine ⟨e₃, M₁ ∪ MF, he₃, hcard3, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · exact hM₁G p hp₁
      · exact hMFG p hp₂
    · intro p hp v hvp hve₃
      rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · exact hdisj₁ p hp₁ v hvp hve₃
      · have hv_part : v ∈ X ∪ {u₁.1, u₂.1} := (hcov₁ v).mpr (Or.inl hve₃)
        obtain ⟨u, huA, rfl⟩ := (hMFcov v).mp ⟨p, hp₂, hvp⟩
        rcases hv_part with huX | h1 | h2
        · exact u.2 huX
        · exact huA.1 (Subtype.ext h1)
        · exact huA.2 (Subtype.ext h2)
    · intro p hp q hq hpq v hvp hvq
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp₁ | hp₂ <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hq₁ | hq₂
      · exact hpair₁ (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hq₁) hpq v hvp hvq
      · have hv_part : v ∈ X ∪ {u₁.1, u₂.1} := (hcov₁ v).mpr (Or.inr ⟨p, hp₁, hvp⟩)
        obtain ⟨u, huA, rfl⟩ := (hMFcov v).mp ⟨q, hq₂, hvq⟩
        rcases hv_part with huX | h1 | h2
        · exact u.2 huX
        · exact huA.1 (Subtype.ext h1)
        · exact huA.2 (Subtype.ext h2)
      · obtain ⟨u, huA, rfl⟩ := (hMFcov v).mp ⟨p, hp₂, hvp⟩
        have hv_part : u.1 ∈ X ∪ {u₁.1, u₂.1} := (hcov₁ u.1).mpr (Or.inr ⟨q, hq₁, hvq⟩)
        rcases hv_part with huX | h1 | h2
        · exact u.2 huX
        · exact huA.1 (Subtype.ext h1)
        · exact huA.2 (Subtype.ext h2)
      · exact hMFpair (Finset.mem_coe.mpr hp₂) (Finset.mem_coe.mpr hq₂) hpq v hvp hvq
    · intro v
      simp only [Set.mem_univ, true_iff]
      have hv_either : v ∈ X ∪ {u₁.1, u₂.1} ∨ v ∈ Subtype.val '' A := by
        by_cases hvX : v ∈ X
        · exact Or.inl (Or.inl hvX)
        · by_cases hvu1 : v = u₁.1
          · exact Or.inl (Or.inr (Or.inl hvu1))
          · by_cases hvu2 : v = u₂.1
            · exact Or.inl (Or.inr (Or.inr hvu2))
            · exact Or.inr ⟨⟨v, hvX⟩, ⟨fun h ↦ hvu1 (congrArg Subtype.val h),
                fun h ↦ hvu2 (congrArg Subtype.val h)⟩, rfl⟩
      rcases hv_either with h1 | h2
      · rcases (hcov₁ v).mp h1 with h | ⟨p, hp, hvp⟩
        · exact Or.inl h
        · exact Or.inr ⟨p, Finset.mem_union_left _ hp, hvp⟩
      · obtain ⟨p, hp, hvp⟩ := (hMFcov v).mpr h2
        exact Or.inr ⟨p, Finset.mem_union_right _ hp, hvp⟩


end CoverabilityHelpers

end Papers.arxiv_2606_16921
