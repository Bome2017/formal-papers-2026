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

import Papers.arxiv_2606_16921.BipartiteMatching

/-!
# Structure of a Minimal Counterexample to Proposition 3.1

This module formalizes Subsection 3.2 ("The structure of a minimal counterexample to
Proposition 3.1") of Eli Berger and Ron Holzman, *A sharp bound on the integrality gap in the
$3$-set cover problem* (`arXiv:2606.16921v1`).

Assuming a vertex-minimum counterexample `H = (V, E)` to Proposition 3.1 and choosing a vertex
`x ∈ V` maximizing the incident low-rank weight `lowWeightAt H f v`, we start from the initial
subgraph `initialShadowGraph H x ≤ shadowGraph H` whose edges are the `2`-edges containing `x`
together with `threeShadow H`, and iteratively adjoin single `2`-edges of `H` crossing a
Gallai–Edmonds odd component `K` of size at least `3` not containing `x` until reaching a
factor-critical subgraph `G ⟨t - 1, _⟩ ≤ shadowGraph H`.

## Main declarations

- **Minimal counterexample predicates**:
  `Papers.arxiv_2606_16921.IsPropCoverCounterexample`,
  `Papers.arxiv_2606_16921.isPropCoverCounterexample_def`,
  `Papers.arxiv_2606_16921.isPropCoverCounterexample_iff`,
  `Papers.arxiv_2606_16921.IsMinimalPropCoverCounterexample`,
  `Papers.arxiv_2606_16921.isMinimalPropCoverCounterexample_def`,
  `Papers.arxiv_2606_16921.isMinimalPropCoverCounterexample_iff`.
- **Initial shadow subgraph**:
  `Papers.arxiv_2606_16921.initialShadowGraph`,
  `Papers.arxiv_2606_16921.initialShadowGraph_def`,
  `Papers.arxiv_2606_16921.initialShadowGraph_adj_iff`,
  `Papers.arxiv_2606_16921.initialShadowGraph_le_shadowGraph`,
  `Papers.arxiv_2606_16921.initialShadowGraph_adj_of_mem_threeShadow`.
- **Constructible factor-critical subgraph sequence**:
  `Papers.arxiv_2606_16921.exists_constructible_factorCritical_subgraph`.

## Source correspondence

Corresponds to Subsection 3.2 of `3_cover.tex`
(`arXiv:2606.16921v1`), inside `Papers.arxiv_2606_16921`:
- `\label{lem:Cons}`: `exists_constructible_factorCritical_subgraph` (with initial graph
  `initialShadowGraph H x`).
- `\label{cl:Low}`: `lowComp_exists_edgeCover`.
- `\label{cl:Edge}`: `highComp_exists_adj_A`.
- `\label{cl:No}`: `highComps_not_isMatchable`.
- `\label{cl:SD}`:
  `highComps_bipartiteNeighbors_bound`.
- `\label{cl:One}`: `exists_tight_highComps_subset`.
- `\label{cl:Ar}`: `card_gallaiEdmondsA_add_one_eq_comps`.
- `\label{cl:Ek}`: `exists_cross_edge_of_tight_highComps`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16921

open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def even_matchedOn unmatchedOn unmatchedOn_def
  matchedOn_add_unmatchedOn)

universe u

section Definitions

/-- Predicate asserting that a finite spanning edge-covering hypergraph `H` of maximum rank at
most `3` is a counterexample to Proposition 3.1: `shadowGraph H` is factor-critical and `H`
admits an exact fractional edge cover `f` with `lowWeight H f < 1`, yet
`¬ (edgeCoverNum H ≤ (Nat.card V - 1) / 2)`. -/
def IsPropCoverCounterexample {V : Type*} [Finite V] (H : Hypergraph V) : Prop :=
  IsSpanning H ∧ IsEdgeCovering H ∧ HasMaxRankLe H 3 ∧
    (shadowGraph H).IsFactorCritical ∧
    (∃ f : Set V → ℝ, IsExactFracEdgeCover H f ∧ lowWeight H f < 1) ∧
    ¬ (edgeCoverNum H ≤ (Nat.card V - 1) / 2)

lemma isPropCoverCounterexample_def {V : Type*} [Finite V] (H : Hypergraph V) :
    IsPropCoverCounterexample H ↔
      IsSpanning H ∧ IsEdgeCovering H ∧ HasMaxRankLe H 3 ∧
        (shadowGraph H).IsFactorCritical ∧
        (∃ f : Set V → ℝ, IsExactFracEdgeCover H f ∧ lowWeight H f < 1) ∧
        ¬ (edgeCoverNum H ≤ (Nat.card V - 1) / 2) := Iff.rfl

@[simp, grind =]
theorem isPropCoverCounterexample_iff {V : Type*} [Finite V] (H : Hypergraph V) :
    IsPropCoverCounterexample H ↔
      IsSpanning H ∧ IsEdgeCovering H ∧ HasMaxRankLe H 3 ∧
        (shadowGraph H).IsFactorCritical ∧
        (∃ f : Set V → ℝ, IsExactFracEdgeCover H f ∧ lowWeight H f < 1) ∧
        ¬ (edgeCoverNum H ≤ (Nat.card V - 1) / 2) := Iff.rfl

/-- Any counterexample to Proposition 3.1 has a nonempty vertex set. -/
theorem IsPropCoverCounterexample.nonempty {V : Type*} [Finite V] {H : Hypergraph V}
    (hce : IsPropCoverCounterexample H) : Nonempty V := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hcov0 : IsEdgeCover H ((∅ : Finset (Set V)) : Set (Set V)) :=
    ⟨by simp, fun v _ ↦ (hemp.false v).elim⟩
  have hle : edgeCoverNum H ≤ (Nat.card V - 1) / 2 :=
    (edgeCoverNum_le_of_isEdgeCover hcov0).trans (Nat.zero_le _)
  exact hce.2.2.2.2.2 hle

/-- Any counterexample to Proposition 3.1 has an odd number of vertices. -/
theorem IsPropCoverCounterexample.odd_natCard {V : Type*} [Finite V] {H : Hypergraph V}
    (hce : IsPropCoverCounterexample H) : Odd (Nat.card V) := by
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hce.nonempty
  rw [Nat.card_eq_fintype_card]
  exact IsFactorCritical.odd_card hce.2.2.2.1

/-- Predicate asserting that `H` is a counterexample to Proposition 3.1 with minimum possible
vertex cardinality `Nat.card V` among all counterexamples in the same universe `u`. -/
def IsMinimalPropCoverCounterexample {V : Type u} [Finite V] (H : Hypergraph V) : Prop :=
  IsPropCoverCounterexample H ∧
    ∀ {W : Type u} [Finite W] (H' : Hypergraph W),
      IsPropCoverCounterexample H' → Nat.card V ≤ Nat.card W

lemma isMinimalPropCoverCounterexample_def {V : Type u} [Finite V] (H : Hypergraph V) :
    IsMinimalPropCoverCounterexample H ↔
      IsPropCoverCounterexample H ∧
        ∀ {W : Type u} [Finite W] (H' : Hypergraph W),
          IsPropCoverCounterexample H' → Nat.card V ≤ Nat.card W := Iff.rfl

@[simp, grind =]
theorem isMinimalPropCoverCounterexample_iff {V : Type u} [Finite V] (H : Hypergraph V) :
    IsMinimalPropCoverCounterexample H ↔
      IsPropCoverCounterexample H ∧
        ∀ {W : Type u} [Finite W] (H' : Hypergraph W),
          IsPropCoverCounterexample H' → Nat.card V ≤ Nat.card W := Iff.rfl

/-- The initial subgraph `G^{(1)} = (V, E^{(1)})` of `shadowGraph H` anchored at `x : V`, whose
edges are all pairs `{u, v} ∈ E(H)` with `u = x ∨ v = x` together with `threeShadow H`. -/
def initialShadowGraph {V : Type*} (H : Hypergraph V) (x : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ({u, v} ∈ E(H) ∧ (u = x ∨ v = x) ∨ s(u, v) ∈ threeShadow H)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim
    (fun ⟨he, hor⟩ ↦ Or.inl ⟨by rwa [Set.pair_comm], hor.symm⟩)
    (fun h3 ↦ Or.inr (by rwa [Sym2.eq_swap]))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma initialShadowGraph_def {V : Type*} (H : Hypergraph V) (x : V) :
    (initialShadowGraph H x).Adj =
      fun u v ↦ u ≠ v ∧ ({u, v} ∈ E(H) ∧ (u = x ∨ v = x) ∨ s(u, v) ∈ threeShadow H) := rfl

@[simp, grind =]
theorem initialShadowGraph_adj_iff {V : Type*} {H : Hypergraph V} {x u v : V} :
    (initialShadowGraph H x).Adj u v ↔
      u ≠ v ∧ ({u, v} ∈ E(H) ∧ (u = x ∨ v = x) ∨ s(u, v) ∈ threeShadow H) := Iff.rfl

/-- Every edge of `initialShadowGraph H x` is an edge of `shadowGraph H`. -/
theorem initialShadowGraph_le_shadowGraph {V : Type*} (H : Hypergraph V) (x : V) :
    initialShadowGraph H x ≤ shadowGraph H := by
  intro u v huv
  rw [initialShadowGraph_adj_iff] at huv
  rw [shadowGraph_adj_iff]
  rcases huv with ⟨hne, ⟨he, _⟩ | h3⟩
  · exact ⟨hne, {u, v}, he, Or.inl (Set.ncard_pair hne), Set.mem_insert u {v},
      Set.mem_insert_of_mem u (Set.mem_singleton v)⟩
  · obtain ⟨_, e, he, hcard, hu, hv⟩ := mk_mem_threeShadow_iff.mp h3
    exact ⟨hne, e, he, Or.inr hcard, hu, hv⟩

/-- Every pair in `threeShadow H` is adjacent in `initialShadowGraph H x`. -/
theorem initialShadowGraph_adj_of_mem_threeShadow {V : Type*} {H : Hypergraph V} {x u v : V}
    (h3 : s(u, v) ∈ threeShadow H) : (initialShadowGraph H x).Adj u v :=
  ⟨(mk_mem_threeShadow_iff.mp h3).1, Or.inr h3⟩

end Definitions

section MinimalCounterexampleStep

private def isHighComp {V : Type*} [Finite V] (H : Hypergraph V) (f : Set V → ℝ)
    (K : Finset V) : Prop :=
  1 ≤ lowWeight (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f)

private noncomputable def highComps {V : Type*} [Fintype V] (H : Hypergraph V) (f : Set V → ℝ)
    (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact (G.gallaiEdmondsComps Finset.univ).filter (isHighComp H f)

private noncomputable def highCompSubtypes {V : Type*} [Fintype V] (H : Hypergraph V)
    (f : Set V → ℝ) (G : SimpleGraph V) :
    Finset {K // K ∈ G.gallaiEdmondsComps Finset.univ} := by
  classical exact Finset.univ.filter fun K ↦ K.1 ∈ highComps H f G

private noncomputable def compNeighborsA {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset (Finset V)) : Finset V := by
  classical
  exact (G.gallaiEdmondsA Finset.univ).filter fun u ↦ ∃ K ∈ S, ∃ v ∈ K, G.Adj v u

/-- Every edge of `G ≤ shadowGraph H` lifts to a hyperedge of `H` containing both endpoints. -/
private lemma exists_mem_edgeSet_of_adj {V : Type*} {H : Hypergraph V} {G : SimpleGraph V}
    (hG_le : G ≤ shadowGraph H) {u v : V} (hadj : G.Adj u v) :
    ∃ e ∈ E(H), u ∈ e ∧ v ∈ e := by
  obtain ⟨_, e, he, _, hu, hv⟩ := shadowGraph_adj_iff.mp (hG_le hadj)
  exact ⟨e, he, hu, hv⟩

/-- A full matching `m` of `G ≤ shadowGraph H` on a finite set `S` lifts to at most `S.card / 2`
hyperedges of `H` covering `S`. -/
private lemma exists_edgeCover_of_full_matchOn {V : Type*} {H : Hypergraph V}
    {G : SimpleGraph V} (hG_le : G ≤ shadowGraph H) {S : Finset V} {m : V → Option V}
    (hm : G.IsMatchOn S m) (hm_card : matchedOn S m = S.card) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧ (S : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧
      C.card ≤ S.card / 2 := by
  classical
  have hall : ∀ x ∈ S, ∃ y ∈ S, m x = some y := by
    intro x hx
    have hsub : S.filter (fun z ↦ (m z).isSome) = S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [← matchedOn_def, hm_card])
    have hx' : x ∈ S.filter (fun z ↦ (m z).isSome) := by rwa [hsub]
    obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hx').2
    exact ⟨y, (hm.1 x y hxy).2.1, hxy⟩
  let edgeOfSym2 : Sym2 V → Set V := fun p ↦
    if h : G.Adj p.out.1 p.out.2 then (exists_mem_edgeSet_of_adj hG_le h).choose else ∅
  have hedgeOfSym2_spec : ∀ {u v : V}, G.Adj u v →
      edgeOfSym2 s(u, v) ∈ E(H) ∧ u ∈ edgeOfSym2 s(u, v) := by
    intro u v huv
    have hout : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := Quot.out_eq s(u, v)
    have hadj_out : G.Adj s(u, v).out.1 s(u, v).out.2 := by
      rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2]
      · rw [h1, h2]; exact huv.symm
    have heq : edgeOfSym2 s(u, v) = (exists_mem_edgeSet_of_adj hG_le hadj_out).choose :=
      dite_eq_left hadj_out
    let E := (exists_mem_edgeSet_of_adj hG_le hadj_out).choose
    have hspec := (exists_mem_edgeSet_of_adj hG_le hadj_out).choose_spec
    have hu_mem : u ∈ E := by
      rcases Sym2.eq_iff.mp hout with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← h1]; exact hspec.2.1
      · rw [← h2]; exact hspec.2.2
    exact ⟨heq ▸ hspec.1, heq ▸ hu_mem⟩
  let liftE : V → Set V := fun x ↦
    match m x with
    | some y => edgeOfSym2 s(x, y)
    | none => ∅
  let C : Finset (Set V) := S.image liftE
  refine ⟨C, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    obtain ⟨y, _, hxy⟩ := hall x hxS
    dsimp only [liftE]; rw [hxy]
    exact (hedgeOfSym2_spec (hm.1 x y hxy).2.2).1
  · intro x hxS
    have hxS' : x ∈ S := Finset.mem_coe.mp hxS
    obtain ⟨y, _, hxy⟩ := hall x hxS'
    refine ⟨liftE x, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxS', rfl⟩), ?_⟩
    dsimp only [liftE]; rw [hxy]
    exact (hedgeOfSym2_spec (hm.1 x y hxy).2.2).2
  · have hfiber : ∀ e ∈ C, 2 ≤ (S.filter fun x ↦ liftE x = e).card := by
      intro e he
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨y, hyS, hxy⟩ := hall x hxS
      have hxy_ne : x ≠ y := G.ne_of_adj (hm.1 x y hxy).2.2
      have hsub2 : ({x, y} : Finset V) ⊆ S.filter fun z ↦ liftE z = liftE x := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨hxS, rfl⟩
        · rw [Finset.mem_singleton] at hz'
          refine Finset.mem_filter.mpr ⟨hz' ▸ hyS, ?_⟩
          rw [hz']
          dsimp only [liftE]
          rw [hm.2 x y hxy, hxy]
          dsimp only
          rw [Sym2.eq_swap]
      calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy_ne).symm
        _ ≤ (S.filter fun z ↦ liftE z = liftE x).card := Finset.card_le_card hsub2
    have hpart : S.card = ∑ e ∈ C, (S.filter fun x ↦ liftE x = e).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [C, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hx ↦ ⟨liftE x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      · intro e₁ _ e₂ _ hne
        exact Finset.disjoint_left.mpr fun x h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum : 2 * C.card ≤ S.card := by
      calc 2 * C.card = ∑ _ ∈ C, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ C, (S.filter fun x ↦ liftE x = e).card := Finset.sum_le_sum hfiber
        _ = S.card := hpart.symm
    omega

/-- Claim `cl:Low`: every Gallai–Edmonds odd component `K` with restricted low-rank weight
`< 1` can be covered by at most `(K.card - 1) / 2` hyperedges of `H`. -/
private lemma lowComp_exists_edgeCover {V : Type u} [Fintype V] {H : Hypergraph V}
    (hmin : IsMinimalPropCoverCounterexample H) {f : Set V → ℝ}
    (hf_exact : IsExactFracEdgeCover H f) {G : SimpleGraph V}
    (hG_le : G ≤ shadowGraph H) (hG_not_fc : ¬ G.IsFactorCritical)
    {K : Finset V} (hK : K ∈ G.gallaiEdmondsComps Finset.univ)
    (hlow : ¬ isHighComp H f K) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧ (K : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧
      C.card ≤ (K.card - 1) / 2 := by
  classical
  obtain ⟨hspan, hcov, hrank, _, _, _⟩ := hmin.1
  let HK := traceSubtype H (K : Set V)
  have hK_lt : Nat.card (K : Set V) < Nat.card V := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
    refine lt_of_le_of_ne K.card_le_univ fun heq ↦ hG_not_fc ?_
    have hKuniv : K = Finset.univ := Finset.eq_univ_of_card K heq
    have hfcK : (G.induce (K : Set V)).IsFactorCritical :=
      gallaiEdmonds_comp_isFactorCritical hK
    refine (isFactorCritical_iff_forall_exists_isMatchOn G).mpr fun v ↦ ?_
    have hvK : v ∈ K := hKuniv ▸ Finset.mem_univ v
    have hcompl : (({⟨v, hvK⟩}ᶜ : Set (K : Set V))) =
        ((Finset.univ.erase (⟨v, hvK⟩ : (K : Set V)) : Finset (K : Set V)) : Set (K : Set V)) := by
      ext z; simp
    have hfcK_v := hfcK ⟨v, hvK⟩
    rw [hcompl] at hfcK_v
    obtain ⟨mK, hmK, hmK_card⟩ :=
      (exists_isPerfectMatching_iff_exists_isMatchOn
        (G.induce (K : Set V)) (Finset.univ.erase ⟨v, hvK⟩)).mp hfcK_v
    let m : V → Option V := fun u ↦
      if hu : u ∈ K then (mK ⟨u, hu⟩).map Subtype.val else none
    refine ⟨m, ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩, ?_⟩
    · by_cases ha : a ∈ K
      · simp only [m, ha, ↓reduceDIte, Option.map_eq_some_iff] at hab
        obtain ⟨b', hab', rfl⟩ := hab
        have hstep := (hmK.1 ⟨a, ha⟩ b' hab')
        have ha_ne : a ≠ v := fun h ↦
          (Finset.mem_erase.mp hstep.1).1 (Subtype.ext h)
        have hb_ne : b'.1 ≠ v := fun h ↦
          (Finset.mem_erase.mp hstep.2.1).1 (Subtype.ext h)
        exact ⟨Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩,
          Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ b'.1⟩, hstep.2.2⟩
      · simp only [m, ha, ↓reduceDIte] at hab; cases hab
    · by_cases ha : a ∈ K
      · simp only [m, ha, ↓reduceDIte, Option.map_eq_some_iff] at hab
        obtain ⟨b', hab', rfl⟩ := hab
        have hb'K : b'.1 ∈ K := b'.2
        simp only [m, hb'K, ↓reduceDIte, hmK.2 ⟨a, ha⟩ b' hab', Option.map_some]
      · simp only [m, ha, ↓reduceDIte] at hab; cases hab
    · rw [matchedOn_def]
      have her_v : (Finset.univ.erase v).card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      rw [matchedOn_def, Finset.card_erase_of_mem (Finset.mem_univ (⟨v, hvK⟩ : (K : Set V))),
        Finset.card_univ, Fintype.card_subtype] at hmK_card
      simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter] at hmK_card
      have hcard_bij :
          ((Finset.univ.erase v).filter fun z ↦ (m z).isSome).card =
          ((Finset.univ.erase (⟨v, hvK⟩ : (K : Set V))).filter fun z ↦ (mK z).isSome).card := by
        refine Finset.card_bij (fun z hz ↦ ⟨z, hKuniv ▸ Finset.mem_univ z⟩)
          (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun z hz ↦ ?_)
        · obtain ⟨hz_er, hsome⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hz_er).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, ?_⟩
          simpa [m, hKuniv ▸ Finset.mem_univ z] using hsome
        · obtain ⟨hz_er, hsome⟩ := Finset.mem_filter.mp hz
          refine ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hz_er).1 (Subtype.ext h), Finset.mem_univ _⟩, ?_⟩, rfl⟩
          simpa [m, z.2] using hsome
      omega
  have hnot_ce : ¬ IsPropCoverCounterexample HK := fun hceK ↦
    not_lt_of_ge (hmin.2 HK hceK) hK_lt
  have hfc_HK : (shadowGraph HK).IsFactorCritical := by
    refine IsFactorCritical.mono ?_ (gallaiEdmonds_comp_isFactorCritical hK)
    exact le_trans (fun _ _ hadj ↦ hG_le hadj)
      (shadowGraph_induce_le_traceSubtype_shadowGraph hrank (K : Set V))
  have hK_sub_V : (K : Set V) ⊆ V(H) := by
    rw [hspan]; exact Set.subset_univ _
  have hcov_num : edgeCoverNum HK ≤ (K.card - 1) / 2 := by
    by_contra hgt
    have hceK : IsPropCoverCounterexample HK :=
      ⟨traceSubtype_isSpanning_of_subset hK_sub_V,
        IsEdgeCovering.traceSubtype hcov (K : Set V),
        HasMaxRankLe.traceSubtype hrank (K : Set V),
        hfc_HK,
        ⟨traceWeight H (K : Set V) f, IsExactFracEdgeCover.traceWeight hf_exact (K : Set V),
          lt_of_not_ge hlow⟩,
        fun hle ↦ hgt (by rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hle)⟩
    exact hnot_ce hceK
  obtain ⟨C, hCE, hCK, hCcard⟩ :=
    exists_finset_subset_edgeSet_cover_of_traceSubtype (K : Set V) hK_sub_V hcov
  exact ⟨C, hCE, hCK, hCcard.trans hcov_num⟩

/-- Claim `cl:Edge`: every Gallai–Edmonds odd component `K` with `isHighComp H f K` has an edge
in `G` to some vertex of `G.gallaiEdmondsA Finset.univ`. -/
private lemma highComp_exists_adj_A {V : Type*} [Fintype V] {H : Hypergraph V}
    (hrank : HasMaxRankLe H 3) {f : Set V → ℝ}
    (hf_exact : IsExactFracEdgeCover H f) (hf_low : lowWeight H f < 1)
    {x : V} {G : SimpleGraph V} (hG_ge : initialShadowGraph H x ≤ G)
    {K : Finset V} (hK : K ∈ G.gallaiEdmondsComps Finset.univ)
    (hhigh : isHighComp H f K) :
    ∃ v ∈ K, ∃ u ∈ G.gallaiEdmondsA Finset.univ, G.Adj v u := by
  classical
  rw [isHighComp, traceWeight_lowWeight_eq hrank (K : Set V) f] at hhigh
  let s3 := (edgesOfCard H 3).filter
    fun e ↦ 1 ≤ (e ∩ (K : Set V)).ncard ∧ (e ∩ (K : Set V)).ncard ≤ 2
  let s12 := (edgeFinset H).filter
    fun e ↦ (e.ncard = 1 ∨ e.ncard = 2) ∧ (e ∩ (K : Set V)).Nonempty
  have hs12_le : ∑ e ∈ s12, f e ≤ lowWeight H f := by
    rw [lowWeight_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e he _ ↦
      hf_exact.1 e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
    obtain ⟨heE, hc, _⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨heE, hc⟩
  have hs3_pos : 0 < ∑ e ∈ s3, f e := by
    change 1 ≤ (∑ e ∈ s3, f e) + ∑ e ∈ s12, f e at hhigh
    linarith
  have hs3_ne : s3.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hs3_pos
    linarith
  obtain ⟨e, he3⟩ := hs3_ne
  obtain ⟨he_card3, _, h2⟩ := Finset.mem_filter.mp he3
  obtain ⟨heE, hcard3⟩ := mem_edgesOfCard.mp he_card3
  obtain ⟨v, hv_inter⟩ :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (e ∩ (K : Set V)).ncard)
  have hu_ex : ∃ u ∈ e, u ∉ (K : Set V) := by
    by_contra hsub
    push Not at hsub
    have hinter_eq : e ∩ (K : Set V) = e := Set.inter_eq_left.mpr hsub
    rw [hinter_eq, hcard3] at h2
    omega
  obtain ⟨u, hue, huK⟩ := hu_ex
  have hvu_ne : v ≠ u := fun h ↦ huK (h ▸ hv_inter.2)
  have h3 : s(v, u) ∈ threeShadow H :=
    mk_mem_threeShadow_iff.mpr ⟨hvu_ne, e, heE, hcard3, hv_inter.1, hue⟩
  have hGvu : G.Adj v u := hG_ge (initialShadowGraph_adj_of_mem_threeShadow h3)
  rcases gallaiEdmonds_adj_mem_comp_or_A hK hv_inter.2 (Finset.mem_univ u) hGvu with huK' | huA
  · exact (huK huK').elim
  · exact ⟨v, hv_inter.2, u, huA, hGvu⟩

/-- Shared cover-assembly step for Claims `cl:No` and `cl:Ar`: given a bijection
`φ : {a // a ∈ A} ≃ I` (`I : Finset {K // K ∈ Comps}`) along edges of `G`, `H` has an edge cover
of size at most `(Fintype.card V - Ic.card + 2 * khigh) / 2` where `Ic = univ \ I` and
`khigh` is the number of high components in `Ic`. -/
private lemma edgeCoverNum_le_of_bipartite_match {V : Type u} [Fintype V]
    {H : Hypergraph V} (hmin : IsMinimalPropCoverCounterexample H)
    {f : Set V → ℝ} (hf_exact : IsExactFracEdgeCover H f)
    {G : SimpleGraph V} (hG_le : G ≤ shadowGraph H) (hG_not_fc : ¬ G.IsFactorCritical)
    {I : Finset {K // K ∈ G.gallaiEdmondsComps Finset.univ}}
    (φ : {a // a ∈ G.gallaiEdmondsA Finset.univ} ≃ I)
    (hφ : ∀ a, gallaiEdmondsBipartiteAdj G Finset.univ (φ a).1 a) :
    ∃ Ic : Finset {K // K ∈ G.gallaiEdmondsComps Finset.univ},
      Ic.card + (G.gallaiEdmondsA Finset.univ).card = (G.gallaiEdmondsComps Finset.univ).card ∧
      (∀ K ∈ Ic, K ∉ I) ∧
      edgeCoverNum H ≤ (Fintype.card V - Ic.card +
        2 * (by classical exact (Ic.filter fun K ↦ isHighComp H f K.1).card)) / 2 := by
  classical
  obtain ⟨hspan, hcov, _, _, _, _⟩ := hmin.1
  let A := G.gallaiEdmondsA Finset.univ
  let C := gallaiEdmondsC G Finset.univ
  let Comps := G.gallaiEdmondsComps Finset.univ
  let Ic : Finset {K // K ∈ Comps} := Finset.univ \ I
  obtain ⟨hCbasic, _, hCdisj, _⟩ := G.gallaiEdmondsComps_props Finset.univ
  obtain ⟨hCodd, hstruc⟩ := G.gallai_edmonds_structure Finset.univ
  let v : {a // a ∈ A} → V := fun a ↦ (hφ a).choose
  have hv_spec : ∀ a : {a // a ∈ A}, v a ∈ (φ a).1.1 ∧ G.Adj (v a) a.1 :=
    fun a ↦ (hφ a).choose_spec
  let uK : {K // K ∈ Comps} → V := fun K ↦
    if hKI : K ∈ I then v (φ.symm ⟨K, hKI⟩) else (hCbasic K.1 K.2).1.choose
  have huK_mem : ∀ K : {K // K ∈ Comps}, uK K ∈ K.1 := by
    intro K
    dsimp only [uK]
    split_ifs with hKI
    · simpa using (hv_spec (φ.symm ⟨K, hKI⟩)).1
    · exact (hCbasic K.1 K.2).1.choose_spec
  have huK_match : ∀ a : {a // a ∈ A}, uK (φ a).1 = v a := by
    intro a
    dsimp only [uK]
    rw [dite_eq_left (φ a).2]
    exact congrArg v (Equiv.symm_apply_apply φ a)
  have hmK_ex : ∀ K : {K // K ∈ Comps},
      ∃ mK : V → Option V, G.IsMatchOn (K.1.erase (uK K)) mK ∧
        matchedOn (K.1.erase (uK K)) mK = (K.1.erase (uK K)).card := by
    intro K
    have hfcK : (G.induce (K.1 : Set V)).IsFactorCritical :=
      gallaiEdmonds_comp_isFactorCritical K.2
    rw [← exists_isPerfectMatching_iff_exists_isMatchOn G (K.1.erase (uK K))]
    let e : (G.induce (K.1 : Set V)).induce ({⟨uK K, huK_mem K⟩}ᶜ : Set (K.1 : Set V)) ≃g
        G.induce ((K.1.erase (uK K) : Finset V) : Set V) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨x.1.1, Finset.mem_erase.mpr
              ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
            invFun := fun y ↦ ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩, fun h ↦
              (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact (exists_isPerfectMatching_iff_of_iso e).mp (hfcK ⟨uK K, huK_mem K⟩)
  obtain ⟨mC, hmC, hmC_card⟩ :=
    (exists_isPerfectMatching_iff_exists_isMatchOn G C).mp
      (gallaiEdmonds_C_has_perfectMatching G Finset.univ)
  let φ' : {a // a ∈ A} → {K // K ∈ Comps} := fun a ↦ (φ a).1
  have hφ'_inj : Function.Injective φ' := fun a₁ a₂ h ↦ φ.injective (Subtype.ext h)
  obtain ⟨m, hm, hmax, _, hm_uK_none⟩ := gallaiEdmonds_isMaxMatch_of_decomp φ' v hφ'_inj hv_spec
    uK huK_mem huK_match (fun K ↦ (hmK_ex K).choose) (fun K ↦ (hmK_ex K).choose_spec) mC
    ⟨hmC, hmC_card⟩
  have hIc_card : Ic.card + A.card = Comps.card := by
    have h1 : Ic.card + I.card = Comps.card := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ,
        Fintype.card_coe]
    have h2 : I.card = A.card := by
      rw [← Fintype.card_coe I, ← Fintype.card_coe A]
      exact Fintype.card_congr φ.symm
    omega
  have hunm_eq : unmatchedOn Finset.univ m = Ic.card := by
    have hadd := matchedOn_add_unmatchedOn Finset.univ m
    rw [Finset.card_univ] at hstruc hadd
    dsimp only [A, Comps] at hIc_card
    omega
  have huK_inj : Set.InjOn uK (Ic : Set {K // K ∈ Comps}) := by
    intro K₁ _ K₂ _ heq
    by_contra hne
    exact Finset.disjoint_left.mp (hCdisj K₁.2 K₂.2 (fun h ↦ hne (Subtype.ext h)))
      (huK_mem K₁) (heq ▸ huK_mem K₂)
  have hunm_set : Finset.univ.filter (fun w ↦ m w = none) = Ic.image uK := by
    refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
    · obtain ⟨K, hKIc, rfl⟩ := Finset.mem_image.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_uK_none K fun a ha ↦ ?_⟩
      exact (Finset.mem_sdiff.mp hKIc).2 (ha ▸ (φ a).2)
    · rw [Finset.card_image_of_injOn huK_inj, ← unmatchedOn_def, hunm_eq]
  let U_rem : Finset V := Ic.biUnion fun K ↦ K.1
  let S_rest : Finset V := Finset.univ \ U_rem
  have hU_rem_card : U_rem.card = ∑ K ∈ Ic, K.1.card :=
    Finset.card_biUnion fun K₁ _ K₂ _ hne ↦ hCdisj K₁.2 K₂.2 (fun h ↦ hne (Subtype.ext h))
  have hm_stay_Ic : ∀ K ∈ Ic, ∀ x ∈ K.1.erase (uK K), ∃ y ∈ K.1.erase (uK K), m x = some y := by
    intro K hKIc
    have hno : ∀ a : {a // a ∈ A}, φ' a ≠ K := fun a ha ↦
      (Finset.mem_sdiff.mp hKIc).2 (ha ▸ (φ a).2)
    exact (gallaiEdmonds_maxMatch_restrict_comp_of_out K.2 (huK_mem K) hm hmax
      (Or.inl (hm_uK_none K hno))).2.2
  have hm_S_rest : ∀ x ∈ S_rest, ∃ y ∈ S_rest, m x = some y := by
    intro x hx
    have hxU : x ∉ U_rem := (Finset.mem_sdiff.mp hx).2
    have hnot_unm : x ∉ Finset.univ.filter (fun w ↦ m w = none) := by
      rw [hunm_set, Finset.mem_image]
      rintro ⟨K, hKIc, rfl⟩
      exact hxU (Finset.mem_biUnion.mpr ⟨K, hKIc, huK_mem K⟩)
    have hmx_ne : m x ≠ none := fun hmn ↦ hnot_unm (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmn⟩)
    obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hmx_ne)
    refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyU ↦ ?_⟩, hxy⟩
    obtain ⟨K, hKIc, hyK⟩ := Finset.mem_biUnion.mp hyU
    have hy_ne_u : y ≠ uK K := by
      intro hyu
      have hmy := hm.2 x y hxy
      rw [hyu, hm_uK_none K fun a ha ↦ (Finset.mem_sdiff.mp hKIc).2 (ha ▸ (φ a).2)] at hmy
      cases hmy
    obtain ⟨z, hz_erase, hyz⟩ := hm_stay_Ic K hKIc y (Finset.mem_erase.mpr ⟨hy_ne_u, hyK⟩)
    have hxz : x = z := Option.some.inj ((hm.2 x y hxy).symm.trans hyz)
    exact hxU (Finset.mem_biUnion.mpr ⟨K, hKIc, hxz ▸ (Finset.mem_erase.mp hz_erase).2⟩)
  let m_rest : V → Option V := fun x ↦ if x ∈ S_rest then m x else none
  have hm_rest : G.IsMatchOn S_rest m_rest := by
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩ <;>
      (by_cases hx : x ∈ S_rest; swap; · simp only [m_rest, hx, ↓reduceIte] at hxy; cases hxy)
    · simp only [m_rest, hx, ↓reduceIte] at hxy
      obtain ⟨y', hy'S, hxy'⟩ := hm_S_rest x hx
      have hyy : y = y' := Option.some.inj (hxy.symm.trans hxy')
      exact ⟨hx, hyy ▸ hy'S, (hm.1 x y hxy).2.2⟩
    · simp only [m_rest, hx, ↓reduceIte] at hxy
      obtain ⟨y', hy'S, hxy'⟩ := hm_S_rest x hx
      have hyy : y = y' := Option.some.inj (hxy.symm.trans hxy')
      simp only [m_rest, hyy ▸ hy'S, ↓reduceIte]
      exact hm.2 x y hxy
  have hm_rest_card : matchedOn S_rest m_rest = S_rest.card := by
    rw [matchedOn_def]; congr 1; ext x
    simp only [Finset.mem_filter, m_rest, and_iff_left_iff_imp]
    intro hx; obtain ⟨y, _, hxy⟩ := hm_S_rest x hx; simp [hx, hxy]
  have hS_rest_even : Even S_rest.card := hm_rest_card ▸ even_matchedOn hm_rest
  obtain ⟨C_rest, hC_rest_sub, hC_rest_cov, hC_rest_card⟩ :=
    exists_edgeCover_of_full_matchOn hG_le hm_rest hm_rest_card
  have hcomp_cov : ∀ K : {K // K ∈ Comps},
      ∃ CK : Finset (Set V), (CK : Set (Set V)) ⊆ E(H) ∧ (K.1 : Set V) ⊆ ⋃₀ (CK : Set (Set V)) ∧
        CK.card ≤ (K.1.card - 1) / 2 + if isHighComp H f K.1 then 1 else 0 := by
    intro K
    by_cases hhigh : isHighComp H f K.1
    · simp only [hhigh, ↓reduceIte]
      obtain ⟨mK, hmK, hmK_card⟩ := hmK_ex K
      obtain ⟨eu, heuE, hu_in⟩ := hcov (uK K) (by rw [hspan]; exact Set.mem_univ _)
      obtain ⟨CK0, hCK0_sub, hCK0_cov, hCK0_card⟩ :=
        exists_edgeCover_of_full_matchOn hG_le hmK hmK_card
      refine ⟨insert eu CK0, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he'
        · exact heuE
        · exact hCK0_sub he'
      · intro w hw
        have hwK : w ∈ K.1 := Finset.mem_coe.mp hw
        by_cases hwu : w = uK K
        · exact ⟨eu, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hwu ▸ hu_in⟩
        · obtain ⟨e, he0, hwe⟩ := hCK0_cov
            (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwu, hwK⟩))
          exact ⟨e, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp he0)), hwe⟩
      · rw [Finset.card_erase_of_mem (huK_mem K)] at hCK0_card
        exact (Finset.card_insert_le _ _).trans (by omega)
    · simp only [hhigh, ↓reduceIte, add_zero]
      exact lowComp_exists_edgeCover hmin hf_exact hG_le hG_not_fc K.2 hhigh
  let C_all : Finset (Set V) := C_rest ∪ Ic.biUnion fun K ↦ (hcomp_cov K).choose
  have hC_all_cov : IsEdgeCover H (C_all : Set (Set V)) := by
    refine ⟨fun e he ↦ ?_, fun w _ ↦ ?_⟩
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with he1 | he2
      · exact hC_rest_sub (Finset.mem_coe.mpr he1)
      · obtain ⟨K, _, heK⟩ := Finset.mem_biUnion.mp he2
        exact (hcomp_cov K).choose_spec.1 (Finset.mem_coe.mpr heK)
    · by_cases hwU : w ∈ U_rem
      · obtain ⟨K, hKIc, hwK⟩ := Finset.mem_biUnion.mp hwU
        obtain ⟨e, heK, hwe⟩ := (hcomp_cov K).choose_spec.2.1 (Finset.mem_coe.mpr hwK)
        exact ⟨e, Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨K, hKIc, Finset.mem_coe.mp heK⟩)), hwe⟩
      · obtain ⟨e, heR, hwe⟩ := hC_rest_cov
          (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwU⟩))
        exact ⟨e, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp heR)), hwe⟩
  have hU_rem_le : U_rem.card ≤ Fintype.card V := by
    simpa [U_rem] using Finset.card_le_univ U_rem
  have hS_rest_card : S_rest.card = Fintype.card V - U_rem.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U_rem), Finset.card_univ]
  have hK_odd_sum : ∑ K ∈ Ic, K.1.card = 2 * (∑ K ∈ Ic, (K.1.card - 1) / 2) + Ic.card := by
    calc ∑ K ∈ Ic, K.1.card
        = ∑ K ∈ Ic, (2 * ((K.1.card - 1) / 2) + 1) := by
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            obtain ⟨r, hr⟩ := hCodd K.1 K.2
            omega
      _ = 2 * (∑ K ∈ Ic, (K.1.card - 1) / 2) + Ic.card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
  have hC_all_card : C_all.card ≤
      (Fintype.card V - Ic.card + 2 * (Ic.filter fun K ↦ isHighComp H f K.1).card) / 2 := by
    calc C_all.card
        ≤ C_rest.card + (Ic.biUnion fun K ↦ (hcomp_cov K).choose).card := Finset.card_union_le _ _
      _ ≤ S_rest.card / 2 + ∑ K ∈ Ic, ((hcomp_cov K).choose).card :=
          Nat.add_le_add hC_rest_card Finset.card_biUnion_le
      _ ≤ S_rest.card / 2 +
            ∑ K ∈ Ic, ((K.1.card - 1) / 2 + if isHighComp H f K.1 then 1 else 0) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun K _ ↦ (hcomp_cov K).choose_spec.2.2) _
      _ = S_rest.card / 2 + ∑ K ∈ Ic, (K.1.card - 1) / 2 +
            (Ic.filter fun K ↦ isHighComp H f K.1).card := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, add_assoc]
      _ = (Fintype.card V - Ic.card + 2 * (Ic.filter fun K ↦ isHighComp H f K.1).card) / 2 := by
          obtain ⟨q, hq⟩ := hS_rest_even
          omega
  exact ⟨Ic, hIc_card, fun K hKIc ↦ (Finset.mem_sdiff.mp hKIc).2,
    (edgeCoverNum_le_of_isEdgeCover hC_all_cov).trans hC_all_card⟩

/-- Claim `cl:No`: the family `highComps H f G` is not matchable in the bipartite graph
`ofBipartiteAdj (gallaiEdmondsBipartiteAdj G Finset.univ)`. -/
private lemma highComps_not_isMatchable {V : Type u} [Fintype V] {H : Hypergraph V}
    (hmin : IsMinimalPropCoverCounterexample H) {f : Set V → ℝ}
    (hf_exact : IsExactFracEdgeCover H f) {G : SimpleGraph V}
    (hG_le : G ≤ shadowGraph H) (hG_not_fc : ¬ G.IsFactorCritical) :
    ¬ IsMatchable (ofBipartiteAdj (gallaiEdmondsBipartiteAdj G Finset.univ))
        (Sum.inl '' (highCompSubtypes H f G :
          Set {K // K ∈ G.gallaiEdmondsComps Finset.univ})) := by
  classical
  intro hM_H
  let Comps := G.gallaiEdmondsComps Finset.univ
  let A := G.gallaiEdmondsA Finset.univ
  have hM_A : IsMatchable (ofBipartiteAdj (gallaiEdmondsBipartiteAdj G Finset.univ))
      (Set.range Sum.inr) := by
    by_cases hD : (G.gallaiEdmondsD Finset.univ).Nonempty
    · obtain ⟨_, _, _, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
      obtain ⟨v, hvD⟩ := hD
      obtain ⟨K₀, hK₀, _⟩ := Finset.mem_biUnion.mp (hCun.symm ▸ hvD)
      obtain ⟨φ, w, hφinj, _, hw⟩ := gallaiEdmonds_exists_matching_A_avoiding hK₀
      exact (isMatchable_range_inr_ofBipartiteAdj_iff _).mpr
        ⟨φ, hφinj, fun a ↦ ⟨w a, (hw a).1, (hw a).2⟩⟩
    · have hD0 : G.gallaiEdmondsD Finset.univ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      have hemp : (Set.range (Sum.inr : {a // a ∈ A} → {K // K ∈ Comps} ⊕ {a // a ∈ A})) = ∅ := by
        ext z; rcases z with _ | a
        · simp
        · obtain ⟨u, huD, _⟩ := (G.mem_gallaiEdmondsA.mp a.2).2.2
          rw [hD0] at huD
          exact (Finset.notMem_empty u huD).elim
      rw [hemp]
      exact isMatchable_empty _
  obtain ⟨I, φ, hHsubI, _, hφ⟩ :=
    exists_finset_card_eq_and_equiv_of_isMatchable_ofBipartiteAdj hM_H hM_A
  obtain ⟨Ic, _, hIc_notI, hcov_le⟩ :=
    edgeCoverNum_le_of_bipartite_match hmin hf_exact hG_le hG_not_fc φ hφ
  have hkhigh : (by classical exact (Ic.filter fun K ↦ isHighComp H f K.1).card) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro K hKIc hhigh
    have hKH : K ∈ highCompSubtypes H f G := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨K.2, hhigh⟩⟩
    exact hIc_notI K hKIc (hHsubI hKH)
  rw [hkhigh] at hcov_le
  have hodd : Odd (Fintype.card V) := by
    rw [← Nat.card_eq_fintype_card]; exact hmin.1.odd_natCard
  obtain ⟨q, hq⟩ := hodd
  have hbad : edgeCoverNum H ≤ (Nat.card V - 1) / 2 := by
    rw [Nat.card_eq_fintype_card]
    omega
  exact hmin.1.2.2.2.2.2 hbad

/-- Immediate structural consequences of `highComps_not_isMatchable` and `highComp_exists_adj_A`:
there are at least two high components (`2 ≤ (highComps H f G).card`) and `A` is nonempty
(`1 ≤ (G.gallaiEdmondsA Finset.univ).card`). -/
private lemma two_le_card_highComps_and_one_le_card_A {V : Type u} [Fintype V] {H : Hypergraph V}
    (hmin : IsMinimalPropCoverCounterexample H) {f : Set V → ℝ}
    (hf_exact : IsExactFracEdgeCover H f) (hf_low : lowWeight H f < 1)
    {x : V} {G : SimpleGraph V} (hG_ge : initialShadowGraph H x ≤ G)
    (hG_le : G ≤ shadowGraph H) (hG_not_fc : ¬ G.IsFactorCritical) :
    2 ≤ (highComps H f G).card ∧ 1 ≤ (G.gallaiEdmondsA Finset.univ).card := by
  classical
  let Comps := G.gallaiEdmondsComps Finset.univ
  have hno := highComps_not_isMatchable hmin hf_exact hG_le hG_not_fc
  have hHsub_card : (highCompSubtypes H f G).card = (highComps H f G).card := by
    refine Finset.card_bij (fun K _ ↦ K.1)
      (fun K hK ↦ (Finset.mem_filter.mp hK).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun K hK ↦ ?_)
    exact ⟨⟨K, (Finset.mem_filter.mp hK).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩, rfl⟩
  have hHsub_ne : (highCompSubtypes H f G).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.coe_empty, Set.image_empty] at hno
    exact hno (isMatchable_empty _)
  obtain ⟨K₀, hK₀⟩ := hHsub_ne
  have hhigh₀ : isHighComp H f K₀.1 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hK₀).2).2
  obtain ⟨_, _, u₀, hu₀A, _⟩ :=
    highComp_exists_adj_A hmin.1.2.2.1 hf_exact hf_low hG_ge K₀.2 hhigh₀
  refine ⟨?_, Finset.card_pos.mpr ⟨u₀, hu₀A⟩⟩
  by_contra hlt2
  have hcard1 : (highCompSubtypes H f G).card = 1 := by
    have : 1 ≤ (highCompSubtypes H f G).card := Finset.card_pos.mpr ⟨K₀, hK₀⟩
    omega
  obtain ⟨K₁, hK₁eq⟩ := Finset.card_eq_one.mp hcard1
  have hhigh₁ : isHighComp H f K₁.1 := by
    have hmem : K₁ ∈ highCompSubtypes H f G := hK₁eq ▸ Finset.mem_singleton_self K₁
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).2).2
  obtain ⟨v₁, hv₁K, u₁, hu₁A, hadj₁⟩ :=
    highComp_exists_adj_A hmin.1.2.2.1 hf_exact hf_low hG_ge K₁.2 hhigh₁
  have hmatch1 : IsMatchable (ofBipartiteAdj (gallaiEdmondsBipartiteAdj G Finset.univ))
      (Sum.inl '' (highCompSubtypes H f G : Set {K // K ∈ Comps})) := by
    rw [hK₁eq, Finset.coe_singleton, Set.image_singleton]
    refine isMatchable_of_injective (Set.disjoint_singleton_left.mpr (by simp))
      (fun _ ↦ ⟨Sum.inr ⟨u₁, hu₁A⟩, Set.mem_singleton _⟩)
      (fun a b _ ↦ Subtype.ext (a.2.trans b.2.symm)) ?_
    rintro ⟨_, rfl⟩
    rw [ofBipartiteAdj_adj_inl_inr]
    exact ⟨v₁, hv₁K, hadj₁⟩
  exact hno hmatch1

/-- Claim `cl:SD` (incorporating `\label{eq:nsci}`, and
`\label{eq:e12}`): for any subset `S ⊆ highComps H f G`,
`(S.card : ℝ) - 2 + lowWeightAt H f x < ((compNeighborsA G S).card : ℝ)`; in particular
`S.card ≤ (compNeighborsA G S).card + 1`, and if `∃ K ∈ S, K.card = 1`, then
`S.card ≤ (compNeighborsA G S).card`. -/
private lemma highComps_bipartiteNeighbors_bound {V : Type*} [Fintype V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hrank : HasMaxRankLe H 3) {f : Set V → ℝ}
    (hf_exact : IsExactFracEdgeCover H f) (hf_low : lowWeight H f < 1)
    {x : V} (hx_max : ∀ v : V, lowWeightAt H f v ≤ lowWeightAt H f x)
    {G : SimpleGraph V} (hG_ge : initialShadowGraph H x ≤ G)
    {S : Finset (Finset V)} (hS : S ⊆ highComps H f G) :
    ((S.card : ℝ) - 2 + lowWeightAt H f x < ((compNeighborsA G S).card : ℝ)) ∧
      S.card ≤ (compNeighborsA G S).card + 1 ∧
      ((∃ K ∈ S, K.card = 1) → S.card ≤ (compNeighborsA G S).card) := by
  classical
  obtain ⟨_, hCclosed, hCdisj, _⟩ := G.gallaiEdmondsComps_props Finset.univ
  let NS := compNeighborsA G S
  have hS_comps : ∀ K ∈ S, K ∈ G.gallaiEdmondsComps Finset.univ := fun K hK ↦
    (Finset.mem_filter.mp (hS hK)).1
  have hS_high : ∀ K ∈ S, isHighComp H f K := fun K hK ↦ (Finset.mem_filter.mp (hS hK)).2
  have hNS_eq : (NS.card : ℝ) =
      ∑ e ∈ edgeFinset H, ((NS.filter (fun u ↦ u ∈ e)).card : ℝ) * f e := by
    calc (NS.card : ℝ)
        = ∑ u ∈ NS, vertexCoverWeight H f u := by
            rw [Finset.sum_congr rfl fun u _ ↦ hf_exact.2 u (by rw [hspan]; exact Set.mem_univ u),
              Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ u ∈ NS, ∑ e ∈ edgeFinset H, if u ∈ e then f e else 0 :=
            Finset.sum_congr rfl fun u _ ↦ vertexCoverWeight_eq_sum_ite H f u
      _ = ∑ e ∈ edgeFinset H, ∑ u ∈ NS, if u ∈ e then f e else 0 := Finset.sum_comm
      _ = ∑ e ∈ edgeFinset H, ((NS.filter (fun u ↦ u ∈ e)).card : ℝ) * f e := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let c : Finset V → ℝ := fun K ↦
    ∑ e ∈ (edgeFinset H).filter (fun e ↦ (e ∩ (K : Set V)).Nonempty),
      ((NS.filter (fun u ↦ u ∈ e)).card : ℝ) * f e
  have h_nsci : ∑ K ∈ S, c K ≤ (NS.card : ℝ) := by
    rw [hNS_eq]
    have hswap : ∑ K ∈ S, c K = ∑ e ∈ edgeFinset H,
        ((S.filter (fun K : Finset V ↦ (e ∩ (K : Set V)).Nonempty)).card : ℝ) *
          (((NS.filter (fun u ↦ u ∈ e)).card : ℝ) * f e) := by
      simp only [c, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have heE : e ∈ E(H) := mem_edgeFinset.mp he
    have hfe : 0 ≤ f e := hf_exact.1 e heE
    by_cases hNS_e : (NS.filter (fun u ↦ u ∈ e)).Nonempty
    · obtain ⟨u, hu⟩ := hNS_e
      obtain ⟨huNS, hue⟩ := Finset.mem_filter.mp hu
      have huA : u ∈ G.gallaiEdmondsA Finset.univ := (Finset.mem_filter.mp huNS).1
      have hcard_le1 : (S.filter (fun K : Finset V ↦ (e ∩ (K : Set V)).Nonempty)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro K₁ hK₁ K₂ hK₂
        by_contra hne
        obtain ⟨hK₁S, v₁, hv₁e, hv₁K₁⟩ := Finset.mem_filter.mp hK₁
        obtain ⟨hK₂S, v₂, hv₂e, hv₂K₂⟩ := Finset.mem_filter.mp hK₂
        have hv₁₂ : v₁ ≠ v₂ := fun h ↦
          Finset.disjoint_left.mp (hCdisj (hS_comps K₁ hK₁S) (hS_comps K₂ hK₂S) hne)
            hv₁K₁ (h ▸ hv₂K₂)
        have hv₁D : v₁ ∈ G.gallaiEdmondsD Finset.univ :=
          (G.gallaiEdmondsComps_props Finset.univ).1 K₁ (hS_comps K₁ hK₁S) |>.2.1 hv₁K₁
        have hv₂D : v₂ ∈ G.gallaiEdmondsD Finset.univ :=
          (G.gallaiEdmondsComps_props Finset.univ).1 K₂ (hS_comps K₂ hK₂S) |>.2.1 hv₂K₂
        have huv₁ : u ≠ v₁ := fun h ↦
          Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
            hv₁D (h ▸ huA)
        have huv₂ : u ≠ v₂ := fun h ↦
          Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
            hv₂D (h ▸ huA)
        have hsub3 : ({u, v₁, v₂} : Set V) ⊆ e := by
          rintro z (rfl | rfl | rfl) <;> assumption
        have hcard3_ge : 3 ≤ e.ncard := by
          have hc := Set.ncard_le_ncard hsub3 (hrank e heE).1
          rwa [Set.ncard_insert_of_notMem (by simp [huv₁, huv₂]), Set.ncard_pair hv₁₂] at hc
        have hcard3 : e.ncard = 3 := le_antisymm (hrank e heE).2 hcard3_ge
        have hGv₁₂ : G.Adj v₁ v₂ := hG_ge (initialShadowGraph_adj_of_mem_threeShadow
          (mk_mem_threeShadow_iff.mpr ⟨hv₁₂, e, heE, hcard3, hv₁e, hv₂e⟩))
        have hv₂K₁ : v₂ ∈ K₁ := hCclosed K₁ (hS_comps K₁ hK₁S) v₁ hv₁K₁ v₂ hv₂D hGv₁₂
        exact Finset.disjoint_left.mp (hCdisj (hS_comps K₁ hK₁S) (hS_comps K₂ hK₂S) hne)
          hv₂K₁ hv₂K₂
      have hcast : ((S.filter (fun K : Finset V ↦ (e ∩ (K : Set V)).Nonempty)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard_le1
      nlinarith [show (0 : ℝ) ≤ ((NS.filter (fun u ↦ u ∈ e)).card : ℝ) * f e by positivity]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNS_e]
      simp
  let lowAtComp : Finset V → ℝ := fun K ↦
    ∑ e ∈ (edgeFinset H).filter (fun e ↦ (e.ncard = 1 ∨ e.ncard = 2) ∧ (e ∩ (K : Set V)).Nonempty),
      f e
  have hc_ge : ∀ K ∈ S, 1 - lowAtComp K ≤ c K := by
    intro K hK
    have hK_comp := hS_comps K hK
    have hhigh := hS_high K hK
    rw [isHighComp, traceWeight_lowWeight_eq hrank (K : Set V) f] at hhigh
    let s3 := (edgesOfCard H 3).filter
      fun e ↦ 1 ≤ (e ∩ (K : Set V)).ncard ∧ (e ∩ (K : Set V)).ncard ≤ 2
    have hs3_le_c : ∑ e ∈ s3, f e ≤ c K := by
      calc ∑ e ∈ s3, f e
          ≤ ∑ e ∈ s3, ((NS.filter (fun u ↦ u ∈ e)).card : ℝ) * f e := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            obtain ⟨he3, h1, h2⟩ := Finset.mem_filter.mp he
            obtain ⟨heE, hcard3⟩ := mem_edgesOfCard.mp he3
            obtain ⟨v, hv_inter⟩ :=
              (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (e ∩ (K : Set V)).ncard)
            have hu_ex : ∃ u ∈ e, u ∉ (K : Set V) := by
              by_contra hsub; push Not at hsub
              rw [Set.inter_eq_left.mpr hsub, hcard3] at h2; omega
            obtain ⟨u, hue, huK⟩ := hu_ex
            have hGvu : G.Adj v u := hG_ge (initialShadowGraph_adj_of_mem_threeShadow
              (mk_mem_threeShadow_iff.mpr
                ⟨fun h ↦ huK (h ▸ hv_inter.2), e, heE, hcard3, hv_inter.1, hue⟩))
            have huA : u ∈ G.gallaiEdmondsA Finset.univ :=
              (gallaiEdmonds_adj_mem_comp_or_A hK_comp hv_inter.2 (Finset.mem_univ u) hGvu
                ).resolve_left huK
            have huNS : u ∈ NS := Finset.mem_filter.mpr ⟨huA, K, hK, v, hv_inter.2, hGvu⟩
            have hpos1 : (1 : ℝ) ≤ ((NS.filter (fun w ↦ w ∈ e)).card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huNS, hue⟩⟩
            nlinarith [hf_exact.1 e heE]
        _ ≤ c K := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e he _ ↦ ?_
            · obtain ⟨he3, h1, _⟩ := Finset.mem_filter.mp he
              exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (mem_edgesOfCard.mp he3).1,
                (Set.ncard_pos (Set.toFinite _)).mp (by omega)⟩
            · have := hf_exact.1 e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
              positivity
    change 1 ≤ (∑ e ∈ s3, f e) + lowAtComp K at hhigh
    linarith
  have hsum_low : ∑ K ∈ S, lowAtComp K =
      ∑ e ∈ (edgeFinset H).filter (fun e ↦ e.ncard = 1 ∨ e.ncard = 2),
        ((S.filter (fun K : Finset V ↦ (e ∩ (K : Set V)).Nonempty)).card : ℝ) * f e := by
    simp only [lowAtComp, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hc12 : e.ncard = 1 ∨ e.ncard = 2
    · have hif : ∀ K : Finset V,
          (if (e.ncard = 1 ∨ e.ncard = 2) ∧ (e ∩ (K : Set V)).Nonempty then f e else 0) =
          if (e ∩ (K : Set V)).Nonempty then f e else 0 := fun K ↦
        if_congr (and_iff_right hc12) rfl rfl
      rw [Finset.sum_congr rfl fun K _ ↦ hif K, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
      split_ifs; rfl
    · have hif : ∀ K : Finset V,
          (if (e.ncard = 1 ∨ e.ncard = 2) ∧ (e ∩ (K : Set V)).Nonempty then f e else 0) = 0 :=
        fun K ↦ ite_eq_right_iff.mpr fun h ↦ (hc12 h.1).elim
      rw [Finset.sum_congr rfl fun K _ ↦ hif K, Finset.sum_const_zero,
        ite_eq_right_iff.mpr fun h ↦ (hc12 h).elim]
  have hsum_id : ∑ K ∈ S, (1 - lowAtComp K) = (S.card : ℝ) -
      ∑ e ∈ (edgeFinset H).filter (fun e ↦ e.ncard = 1 ∨ e.ncard = 2),
        ((S.filter (fun K : Finset V ↦ (e ∩ (K : Set V)).Nonempty)).card : ℝ) * f e := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_low]
  have h_cis : (S.card : ℝ) -
      ∑ e ∈ (edgeFinset H).filter (fun e ↦ e.ncard = 1 ∨ e.ncard = 2),
        ((S.filter (fun K : Finset V ↦ (e ∩ (K : Set V)).Nonempty)).card : ℝ) * f e ≤
      ∑ K ∈ S, c K :=
    hsum_id ▸ Finset.sum_le_sum hc_ge
  have h_e12 :
      ∑ e ∈ (edgeFinset H).filter (fun e ↦ e.ncard = 1 ∨ e.ncard = 2),
        ((S.filter (fun K : Finset V ↦ (e ∩ (K : Set V)).Nonempty)).card : ℝ) * f e ≤
      2 * lowWeight H f - lowWeightAt H f x := by
    let E12 := (edgeFinset H).filter (fun e ↦ e.ncard = 1 ∨ e.ncard = 2)
    calc ∑ e ∈ E12, ((S.filter (fun K : Finset V ↦ (e ∩ (K : Set V)).Nonempty)).card : ℝ) * f e
        ≤ ∑ e ∈ E12, (2 - if x ∈ e then (1 : ℝ) else 0) * f e := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          obtain ⟨heE_fin, hc12⟩ := Finset.mem_filter.mp he
          have heE : e ∈ E(H) := mem_edgeFinset.mp heE_fin
          have hfe : 0 ≤ f e := hf_exact.1 e heE
          let Se := S.filter (fun K : Finset V ↦ (e ∩ (K : Set V)).Nonempty)
          have hSe_le2 : Se.card ≤ 2 := by
            let pick : Finset V → V := fun K ↦
              if hK : (e ∩ (K : Set V)).Nonempty then hK.choose else x
            have hmaps : Set.MapsTo pick (Se : Set (Finset V)) e := by
              intro K hK
              have hne := (Finset.mem_filter.mp (Finset.mem_coe.mp hK)).2
              dsimp only [pick]; rw [dite_eq_left hne]; exact hne.choose_spec.1
            have hinj : Set.InjOn pick (Se : Set (Finset V)) := by
              intro K₁ hK₁ K₂ hK₂ heq; by_contra hne
              have hK₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hK₁)
              have hK₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hK₂)
              dsimp only [pick] at heq
              rw [dite_eq_left hK₁'.2, dite_eq_left hK₂'.2] at heq
              exact Finset.disjoint_left.mp (hCdisj (hS_comps K₁ hK₁'.1) (hS_comps K₂ hK₂'.1) hne)
                hK₁'.2.choose_spec.2 (heq ▸ hK₂'.2.choose_spec.2)
            have hle := Set.ncard_le_ncard_of_injOn pick hmaps hinj (hrank e heE).1
            rw [Set.ncard_coe_finset] at hle; omega
          by_cases hxe : x ∈ e
          · simp only [hxe, ↓reduceIte]
            have hSe_le1 : Se.card ≤ 1 := by
              rw [Finset.card_le_one]
              intro K₁ hK₁ K₂ hK₂; by_contra hne
              obtain ⟨hK₁S, v₁, hv₁e, hv₁K₁⟩ := Finset.mem_filter.mp hK₁
              obtain ⟨hK₂S, v₂, hv₂e, hv₂K₂⟩ := Finset.mem_filter.mp hK₂
              have hv₁₂ : v₁ ≠ v₂ := fun h ↦
                Finset.disjoint_left.mp (hCdisj (hS_comps K₁ hK₁S) (hS_comps K₂ hK₂S) hne)
                  hv₁K₁ (h ▸ hv₂K₂)
              have hcard2 : e.ncard = 2 := by
                have hc := Set.ncard_le_ncard (Set.pair_subset hv₁e hv₂e) (hrank e heE).1
                rw [Set.ncard_pair hv₁₂] at hc; omega
              have he_pair : e = {v₁, v₂} :=
                (Set.eq_of_subset_of_ncard_le (Set.pair_subset hv₁e hv₂e)
                  (by rw [Set.ncard_pair hv₁₂, hcard2]) (hrank e heE).1).symm
              have hGv₁₂ : G.Adj v₁ v₂ :=
                hG_ge ⟨hv₁₂, Or.inl ⟨he_pair ▸ heE, by simpa [he_pair, eq_comm] using hxe⟩⟩
              have hv₂D : v₂ ∈ G.gallaiEdmondsD Finset.univ :=
                (G.gallaiEdmondsComps_props Finset.univ).1 K₂ (hS_comps K₂ hK₂S) |>.2.1 hv₂K₂
              exact Finset.disjoint_left.mp (hCdisj (hS_comps K₁ hK₁S) (hS_comps K₂ hK₂S) hne)
                (hCclosed K₁ (hS_comps K₁ hK₁S) v₁ hv₁K₁ v₂ hv₂D hGv₁₂) hv₂K₂
            have hcast : (Se.card : ℝ) ≤ 1 := by exact_mod_cast hSe_le1
            nlinarith
          · simp only [hxe, ↓reduceIte, sub_zero]
            have hcast : (Se.card : ℝ) ≤ 2 := by exact_mod_cast hSe_le2
            nlinarith
      _ = 2 * lowWeight H f - lowWeightAt H f x := by
          simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, lowWeight_def,
            lowWeightAt_def, Finset.sum_filter, E12]
          congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases hx : x ∈ e <;> simp [hx]
  have hstrict : (S.card : ℝ) - 2 + lowWeightAt H f x < (NS.card : ℝ) := by linarith
  have hx_nonneg : 0 ≤ lowWeightAt H f x := by
    rw [lowWeightAt_def]
    exact Finset.sum_nonneg fun e he ↦
      hf_exact.1 e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
  have hle1 : S.card ≤ NS.card + 1 := by
    have hlt2 : S.card < NS.card + 2 := by
      exact_mod_cast (show (S.card : ℝ) < (NS.card : ℝ) + 2 by linarith)
    omega
  refine ⟨hstrict, hle1, ?_⟩
  rintro ⟨K₀, hK₀S, hK₀_card⟩
  obtain ⟨v, hK₀_eq⟩ := Finset.card_eq_one.mp hK₀_card
  have hK₀_comp := hS_comps K₀ hK₀S
  have hhigh₀ := hS_high K₀ hK₀S
  rw [isHighComp, traceWeight_lowWeight_eq hrank (K₀ : Set V) f] at hhigh₀
  let s3₀ := (edgesOfCard H 3).filter
    fun e ↦ 1 ≤ (e ∩ (K₀ : Set V)).ncard ∧ (e ∩ (K₀ : Set V)).ncard ≤ 2
  have hs3₀_double : 2 * ∑ e ∈ s3₀, f e ≤ c K₀ := by
    rw [Finset.mul_sum]
    calc ∑ e ∈ s3₀, 2 * f e
        ≤ ∑ e ∈ s3₀, ((NS.filter (fun u ↦ u ∈ e)).card : ℝ) * f e := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          obtain ⟨he3, h1, _⟩ := Finset.mem_filter.mp he
          obtain ⟨heE, hcard3⟩ := mem_edgesOfCard.mp he3
          obtain ⟨w, hw_inter⟩ :=
            (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (e ∩ (K₀ : Set V)).ncard)
          have hw_eq_v : w = v := by
            have : w ∈ ({v} : Set V) := by simpa [hK₀_eq] using hw_inter.2
            exact Set.mem_singleton_iff.mp this
          have hve : v ∈ e := hw_eq_v ▸ hw_inter.1
          have hdiff_card : (e \ {v}).ncard = 2 := by
            have := Set.ncard_sdiff_singleton_add_one hve (hrank e heE).1; omega
          obtain ⟨u₁, u₂, hu₁₂, hdiff_eq⟩ := Set.ncard_eq_two.mp hdiff_card
          have hu₁_mem : u₁ ∈ e \ {v} := by rw [hdiff_eq]; exact Set.mem_insert u₁ {u₂}
          have hu₂_mem : u₂ ∈ e \ {v} := by
            rw [hdiff_eq]; exact Set.mem_insert_of_mem u₁ (Set.mem_singleton u₂)
          have hu₁_ne : u₁ ≠ v := Set.notMem_singleton_iff.mp hu₁_mem.2
          have hu₂_ne : u₂ ≠ v := Set.notMem_singleton_iff.mp hu₂_mem.2
          have hv_mem_K₀ : v ∈ K₀ := by simp [hK₀_eq]
          have hGvu₁ : G.Adj v u₁ := hG_ge (initialShadowGraph_adj_of_mem_threeShadow
            (mk_mem_threeShadow_iff.mpr ⟨Ne.symm hu₁_ne, e, heE, hcard3, hve, hu₁_mem.1⟩))
          have hGvu₂ : G.Adj v u₂ := hG_ge (initialShadowGraph_adj_of_mem_threeShadow
            (mk_mem_threeShadow_iff.mpr ⟨Ne.symm hu₂_ne, e, heE, hcard3, hve, hu₂_mem.1⟩))
          have hu₁K₀ : u₁ ∉ K₀ := by simp [hK₀_eq, hu₁_ne]
          have hu₂K₀ : u₂ ∉ K₀ := by simp [hK₀_eq, hu₂_ne]
          have hu₁NS : u₁ ∈ NS := Finset.mem_filter.mpr
            ⟨(gallaiEdmonds_adj_mem_comp_or_A hK₀_comp hv_mem_K₀ (Finset.mem_univ u₁) hGvu₁
              ).resolve_left hu₁K₀, K₀, hK₀S, v, hv_mem_K₀, hGvu₁⟩
          have hu₂NS : u₂ ∈ NS := Finset.mem_filter.mpr
            ⟨(gallaiEdmonds_adj_mem_comp_or_A hK₀_comp hv_mem_K₀ (Finset.mem_univ u₂) hGvu₂
              ).resolve_left hu₂K₀, K₀, hK₀S, v, hv_mem_K₀, hGvu₂⟩
          have hsub2 : ({u₁, u₂} : Finset V) ⊆ NS.filter (fun u ↦ u ∈ e) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨hu₁NS, hu₁_mem.1⟩
            · rw [Finset.mem_singleton] at hz'; subst hz'
              exact Finset.mem_filter.mpr ⟨hu₂NS, hu₂_mem.1⟩
          have hcard2_le : (2 : ℝ) ≤ ((NS.filter (fun u ↦ u ∈ e)).card : ℝ) := by
            have hc := Finset.card_le_card hsub2
            rw [Finset.card_pair hu₁₂] at hc
            exact_mod_cast hc
          nlinarith [hf_exact.1 e heE]
      _ ≤ c K₀ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e he _ ↦ ?_
          · obtain ⟨he3, h1, _⟩ := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (mem_edgesOfCard.mp he3).1,
              (Set.ncard_pos (Set.toFinite _)).mp (by omega)⟩
          · have := hf_exact.1 e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
            positivity
  have hlow₀_eq : lowAtComp K₀ = lowWeightAt H f v := by
    dsimp only [lowAtComp]; rw [lowWeightAt_def]; congr 1; ext e
    simp only [Finset.mem_filter, hK₀_eq, Finset.coe_singleton, Set.inter_singleton_nonempty]
  change 1 ≤ (∑ e ∈ s3₀, f e) + lowAtComp K₀ at hhigh₀
  have hsum_improved :
      ∑ K ∈ S, (1 - lowAtComp K) + (1 - lowWeightAt H f v) ≤ ∑ K ∈ S, c K := by
    rw [← Finset.add_sum_erase S (fun K ↦ 1 - lowAtComp K) hK₀S,
      ← Finset.add_sum_erase S c hK₀S]
    have hrest : ∑ K ∈ S.erase K₀, (1 - lowAtComp K) ≤ ∑ K ∈ S.erase K₀, c K :=
      Finset.sum_le_sum fun K hK ↦ hc_ge K (Finset.mem_of_mem_erase hK)
    linarith
  have hmax_v := hx_max v
  have hlt_v : S.card < NS.card + 1 := by
    exact_mod_cast (show (S.card : ℝ) < (NS.card : ℝ) + 1 by linarith)
  dsimp only [NS] at hlt_v ⊢
  omega

/-- Claim `cl:One`: there exists a subset `S ⊆ highComps H f G` of cardinality `≥ 2` such that
`(compNeighborsA G S).card + 1 = S.card` and `3 ≤ K.card` for every `K ∈ S`. -/
private lemma exists_tight_highComps_subset {V : Type u} [Fintype V] {H : Hypergraph V}
    (hmin : IsMinimalPropCoverCounterexample H) {f : Set V → ℝ}
    (hf_exact : IsExactFracEdgeCover H f) (hf_low : lowWeight H f < 1)
    {x : V} (hx_max : ∀ v : V, lowWeightAt H f v ≤ lowWeightAt H f x)
    {G : SimpleGraph V} (hG_ge : initialShadowGraph H x ≤ G)
    (hG_le : G ≤ shadowGraph H) (hG_not_fc : ¬ G.IsFactorCritical) :
    ∃ S ⊆ highComps H f G,
      2 ≤ S.card ∧ (compNeighborsA G S).card + 1 = S.card ∧ ∀ K ∈ S, 3 ≤ K.card := by
  classical
  obtain ⟨hspan, _, hrank, _, _, _⟩ := hmin.1
  have hno := highComps_not_isMatchable hmin hf_exact hG_le hG_not_fc
  rw [isMatchable_image_inl_ofBipartiteAdj_iff] at hno
  push Not at hno
  obtain ⟨T, hTH, hTgt⟩ := hno
  let S : Finset (Finset V) := T.image Subtype.val
  have hSH : S ⊆ highComps H f G := fun K hK ↦ by
    obtain ⟨K', hK'T, rfl⟩ := Finset.mem_image.mp hK
    exact (Finset.mem_filter.mp (hTH hK'T)).2
  have hScard : S.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
  have hnb_eq :
      (Finset.univ.filter fun a : {a // a ∈ G.gallaiEdmondsA Finset.univ} ↦
        ∃ K ∈ T, gallaiEdmondsBipartiteAdj G Finset.univ K a).card =
      (compNeighborsA G S).card := by
    refine Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ?_)
    · obtain ⟨K, hKT, v, hvK, hadj⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨a.2, K.1, Finset.mem_image.mpr ⟨K, hKT, rfl⟩, v, hvK, hadj⟩
    · obtain ⟨huA, K, hKS, v, hvK, hadj⟩ := Finset.mem_filter.mp hu
      obtain ⟨K', hK'T, rfl⟩ := Finset.mem_image.mp hKS
      exact ⟨⟨u, huA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K', hK'T, v, hvK, hadj⟩, rfl⟩
  rw [hnb_eq, ← hScard] at hTgt
  obtain ⟨_, hle1, hcard1_imp⟩ :=
    highComps_bipartiteNeighbors_bound hspan hrank hf_exact hf_low hx_max hG_ge hSH
  have htight : (compNeighborsA G S).card + 1 = S.card := by omega
  have hS_ge2 : 2 ≤ S.card := by
    by_contra hlt2
    have hS1 : S.card = 1 := by omega
    obtain ⟨K₀, hK₀eq⟩ := Finset.card_eq_one.mp hS1
    obtain ⟨hK₀_comp, hhigh₀⟩ :=
      Finset.mem_filter.mp (hSH (hK₀eq ▸ Finset.mem_singleton_self K₀))
    obtain ⟨v₀, hv₀K, u₀, hu₀A, hadj₀⟩ :=
      highComp_exists_adj_A hrank hf_exact hf_low hG_ge hK₀_comp hhigh₀
    have hpos : 1 ≤ (compNeighborsA G S).card := Finset.card_pos.mpr
      ⟨u₀, Finset.mem_filter.mpr ⟨hu₀A, K₀, hK₀eq ▸ Finset.mem_singleton_self K₀, v₀, hv₀K, hadj₀⟩⟩
    omega
  refine ⟨S, hSH, hS_ge2, htight, fun K hKS ↦ ?_⟩
  obtain ⟨hodd, _⟩ := G.gallai_edmonds_structure Finset.univ
  obtain ⟨m, hm⟩ := hodd K (Finset.mem_filter.mp (hSH hKS)).1
  have hKne1 : K.card ≠ 1 := fun h1 ↦ by
    have := hcard1_imp ⟨K, hKS, h1⟩
    omega
  omega

/-- Claim `cl:Ar`:
`(G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card`. -/
private lemma card_gallaiEdmondsA_add_one_eq_comps {V : Type u} [Fintype V] {H : Hypergraph V}
    (hmin : IsMinimalPropCoverCounterexample H) {f : Set V → ℝ}
    (hf_exact : IsExactFracEdgeCover H f) (hf_low : lowWeight H f < 1)
    {x : V} (hx_max : ∀ v : V, lowWeightAt H f v ≤ lowWeightAt H f x)
    {G : SimpleGraph V} (hG_ge : initialShadowGraph H x ≤ G)
    (hG_le : G ≤ shadowGraph H) (hG_not_fc : ¬ G.IsFactorCritical) :
    (G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card := by
  classical
  obtain ⟨hspan, _, hrank, _, _, _⟩ := hmin.1
  let A := G.gallaiEdmondsA Finset.univ
  let D := G.gallaiEdmondsD Finset.univ
  let C := gallaiEdmondsC G Finset.univ
  let Comps := G.gallaiEdmondsComps Finset.univ
  obtain ⟨hCbasic, _, hCdisj, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
  obtain ⟨hCodd, _⟩ := G.gallai_edmonds_structure Finset.univ
  have hH_ge2 :=
    (two_le_card_highComps_and_one_le_card_A hmin hf_exact hf_low hG_ge hG_le hG_not_fc).1
  have hD_ne : D.Nonempty := by
    obtain ⟨K₀, hK₀⟩ := Finset.card_pos.mp (by omega : 0 < (highComps H f G).card)
    obtain ⟨v₀, hv₀K⟩ := (hCbasic K₀ (Finset.mem_filter.mp hK₀).1).1
    exact ⟨v₀, (hCbasic K₀ (Finset.mem_filter.mp hK₀).1).2.1 hv₀K⟩
  have hAlt : A.card < Comps.card := gallaiEdmonds_card_A_lt_card_comps hD_ne
  have hVodd : Odd (Fintype.card V) := by
    rw [← Nat.card_eq_fintype_card]; exact hmin.1.odd_natCard
  have hCeven : Even C.card := by
    obtain ⟨M, hM⟩ := gallaiEdmonds_C_has_perfectMatching G Finset.univ
    have hcard_C : Fintype.card (gallaiEdmondsC G Finset.univ : Set V) = C.card :=
      Fintype.card_coe _
    rw [← hcard_C]
    exact hM.even_card
  have hD_sum : D.card = ∑ K ∈ Comps, K.card := by
    dsimp only [D]
    rw [← hCun, Finset.card_biUnion (fun K₁ hK₁ K₂ hK₂ hne ↦ hCdisj hK₁ hK₂ hne)]
    rfl
  have hComps_le_D : Comps.card ≤ D.card := by
    rw [hD_sum]
    calc Comps.card = ∑ _ ∈ Comps, 1 := by simp
      _ ≤ ∑ K ∈ Comps, K.card := Finset.sum_le_sum fun K hK ↦ (hCbasic K hK).1.card_pos
  have hD_mod : Even (D.card + Comps.card) := by
    have hComps_sum : Comps.card = ∑ _ ∈ Comps, 1 := by simp
    rw [hD_sum, hComps_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_induction (fun K : Finset V ↦ K.card + 1) (fun n ↦ Even n)
      (fun _ _ ha hb ↦ ha.add hb) Even.zero fun K hK ↦ ?_
    obtain ⟨q, hq⟩ := hCodd K hK
    exact ⟨q + 1, by omega⟩
  have hsum_V := gallaiEdmonds_card_sum G Finset.univ
  rw [Finset.card_univ] at hsum_V
  have hdiff_odd : Odd (Comps.card - A.card) := by
    dsimp only [A, D, C, Comps] at *
    obtain ⟨a, ha⟩ := hVodd
    obtain ⟨b, hb⟩ := hCeven
    obtain ⟨c, hc⟩ := hD_mod
    have hle_sub : b + ((G.gallaiEdmondsD Finset.univ).card +
        (G.gallaiEdmondsA Finset.univ).card) ≤ a + c := by omega
    exact ⟨a + c - (b + ((G.gallaiEdmondsD Finset.univ).card +
      (G.gallaiEdmondsA Finset.univ).card)), by omega⟩
  by_contra hne
  have hge3 : A.card + 3 ≤ Comps.card := by
    dsimp only [A, Comps] at *
    obtain ⟨q, hq⟩ := hdiff_odd
    omega
  let Hsub := highCompSubtypes H f G
  have hHsub_card : Hsub.card = (highComps H f G).card := by
    refine Finset.card_bij (fun K _ ↦ K.1) (fun K hK ↦ (Finset.mem_filter.mp hK).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun K hK ↦ ?_)
    exact ⟨⟨K, (Finset.mem_filter.mp hK).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩, rfl⟩
  have hore_cond : ∀ T ⊆ Hsub,
      T.card ≤ (Finset.univ.filter fun a : {a // a ∈ A} ↦
        ∃ K ∈ T, gallaiEdmondsBipartiteAdj G Finset.univ K a).card + 1 := by
    intro T hTH
    let S : Finset (Finset V) := T.image Subtype.val
    have hSH : S ⊆ highComps H f G := fun K hK ↦ by
      obtain ⟨K', hK'T, rfl⟩ := Finset.mem_image.mp hK
      exact (Finset.mem_filter.mp (hTH hK'T)).2
    have hScard : S.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
    have hnb_eq :
        (Finset.univ.filter fun a : {a // a ∈ A} ↦
          ∃ K ∈ T, gallaiEdmondsBipartiteAdj G Finset.univ K a).card =
        (compNeighborsA G S).card := by
      refine Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ ?_)
      · obtain ⟨K, hKT, v, hvK, hadj⟩ := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨a.2, K.1, Finset.mem_image.mpr ⟨K, hKT, rfl⟩, v, hvK, hadj⟩
      · obtain ⟨huA, K, hKS, v, hvK, hadj⟩ := Finset.mem_filter.mp hu
        obtain ⟨K', hK'T, rfl⟩ := Finset.mem_image.mp hKS
        exact ⟨⟨u, huA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K', hK'T, v, hvK, hadj⟩, rfl⟩
    rw [hnb_eq, ← hScard]
    exact (highComps_bipartiteNeighbors_bound hspan hrank hf_exact hf_low hx_max hG_ge hSH).2.1
  obtain ⟨B, hBH, hBM, hB_ge, _⟩ :=
    exists_isMatchable_subset_ofBipartiteAdj_of_forall_card_le_add
      (gallaiEdmondsBipartiteAdj G Finset.univ) Hsub hore_cond
  obtain ⟨K₀, hK₀⟩ := Finset.card_pos.mp (by omega : 0 < Hsub.card)
  obtain ⟨φ₀, w₀, hφ₀inj, _, hw₀⟩ := gallaiEdmonds_exists_matching_A_avoiding K₀.2
  have hM_A : IsMatchable (ofBipartiteAdj (gallaiEdmondsBipartiteAdj G Finset.univ))
      (Set.range Sum.inr) :=
    (isMatchable_range_inr_ofBipartiteAdj_iff _).mpr
      ⟨φ₀, hφ₀inj, fun a ↦ ⟨w₀ a, (hw₀ a).1, (hw₀ a).2⟩⟩
  obtain ⟨I, φ, hBI, _, hφ⟩ :=
    exists_finset_card_eq_and_equiv_of_isMatchable_ofBipartiteAdj hBM hM_A
  obtain ⟨Ic, hIc_card, hIc_notI, hcov_le⟩ :=
    edgeCoverNum_le_of_bipartite_match hmin hf_exact hG_le hG_not_fc φ hφ
  have hkhigh_le1 : (by classical exact (Ic.filter fun K ↦ isHighComp H f K.1).card) ≤ 1 := by
    have hsub : (by classical exact Ic.filter fun K ↦ isHighComp H f K.1) ⊆ Hsub \ B := by
      intro K hK
      obtain ⟨hKIc, hhigh⟩ := Finset.mem_filter.mp hK
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨K.2, hhigh⟩⟩, fun hKB ↦ ?_⟩
      exact hIc_notI K hKIc (hBI hKB)
    calc (by classical exact (Ic.filter fun K ↦ isHighComp H f K.1).card)
        ≤ (Hsub \ B).card := Finset.card_le_card hsub
      _ = Hsub.card - B.card := Finset.card_sdiff_of_subset hBH
      _ ≤ 1 := by omega
  have hIc_ge3 : 3 ≤ Ic.card := by
    dsimp only [A, Comps] at hge3
    omega
  dsimp only [D, Comps] at hComps_le_D
  have hbad : edgeCoverNum H ≤ (Nat.card V - 1) / 2 := by
    rw [Nat.card_eq_fintype_card]
    omega
  exact hmin.1.2.2.2.2.2 hbad

/-- Claim `cl:Ek`: given `S ⊆ highComps H f G` with `2 ≤ S.card` and
`(compNeighborsA G S).card + 1 = S.card`, there exist `K ∈ S` and `u, w : V` such that `x ∉ K`,
`{u, w} ∈ E(H)`, `¬ G.Adj u w`, and `(u ∈ K ∧ w ∉ K) ∨ (w ∈ K ∧ u ∉ K)`. -/
private lemma exists_cross_edge_of_tight_highComps {V : Type*} [Fintype V] {H : Hypergraph V}
    (hrank : HasMaxRankLe H 3) (hfcH : (shadowGraph H).IsFactorCritical)
    {f : Set V → ℝ} {x : V} {G : SimpleGraph V} (hG_ge : initialShadowGraph H x ≤ G)
    {S : Finset (Finset V)} (hS : S ⊆ highComps H f G)
    (hS_ge2 : 2 ≤ S.card) (htight : (compNeighborsA G S).card + 1 = S.card) :
    ∃ K ∈ S, ∃ u w : V, x ∉ K ∧ {u, w} ∈ E(H) ∧ ¬ G.Adj u w ∧
      ((u ∈ K ∧ w ∉ K) ∨ (w ∈ K ∧ u ∉ K)) := by
  classical
  obtain ⟨_, hCclosed, hCdisj, _⟩ := G.gallaiEdmondsComps_props Finset.univ
  obtain ⟨hCodd, _⟩ := G.gallai_edmonds_structure Finset.univ
  let NS := compNeighborsA G S
  have hK_skip_ex : ∃ K_skip ∈ S, ∀ K ∈ S, K ≠ K_skip → x ∉ K := by
    by_cases hxS : ∃ K ∈ S, x ∈ K
    · obtain ⟨K₀, hK₀S, hxK₀⟩ := hxS
      refine ⟨K₀, hK₀S, fun K hKS hne hxK ↦ ?_⟩
      exact Finset.disjoint_left.mp
        (hCdisj (Finset.mem_filter.mp (hS hK₀S)).1 (Finset.mem_filter.mp (hS hKS)).1 hne.symm)
        hxK₀ hxK
    · push Not at hxS
      obtain ⟨K₀, hK₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨K₀, hK₀S, fun K hKS _ ↦ hxS K hKS⟩
  obtain ⟨K_skip, hK_skipS, hx_not_other⟩ := hK_skip_ex
  let S' := S.erase K_skip
  have hS'_card : S'.card + 1 = S.card := Finset.card_erase_add_one hK_skipS
  have hNS_pos : 1 ≤ NS.card := by dsimp only [NS]; omega
  obtain ⟨u₀, hu₀NS⟩ := Finset.card_pos.mp hNS_pos
  have hu₀A : u₀ ∈ G.gallaiEdmondsA Finset.univ := (Finset.mem_filter.mp hu₀NS).1
  obtain ⟨m, hm, hm_card⟩ :=
    (isFactorCritical_iff_forall_exists_isMatchOn (shadowGraph H)).mp hfcH u₀
  have hm_all : ∀ v, v ≠ u₀ → ∃ w, w ≠ u₀ ∧ m v = some w := by
    have hsub : (Finset.univ.erase u₀).filter (fun z ↦ (m z).isSome) = Finset.univ.erase u₀ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [← matchedOn_def, hm_card, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ])
    intro v hvu
    have hv' : v ∈ (Finset.univ.erase u₀).filter (fun z ↦ (m z).isSome) :=
      hsub.symm ▸ Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
    obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv').2
    exact ⟨w, (Finset.mem_erase.mp (hm.1 v w hvw).2.1).1, hvw⟩
  have hex_out : ∀ K ∈ S', ∃ v ∈ K, ∃ w ∉ K, w ≠ u₀ ∧ m v = some w := by
    intro K hKS'
    have hKS : K ∈ S := Finset.mem_of_mem_erase hKS'
    have hKcomp : K ∈ G.gallaiEdmondsComps Finset.univ := (Finset.mem_filter.mp (hS hKS)).1
    have hu₀NotK : u₀ ∉ K := fun hu₀K ↦
      Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
        ((G.gallaiEdmondsComps_props Finset.univ).1 K hKcomp |>.2.1 hu₀K) hu₀A
    by_contra hno
    push Not at hno
    let mK : V → Option V := fun z ↦ if z ∈ K then m z else none
    have hstay : ∀ z ∈ K, ∃ w ∈ K, m z = some w := by
      intro z hz
      obtain ⟨w, hwu, hzw⟩ := hm_all z (fun h ↦ hu₀NotK (h ▸ hz))
      by_cases hwK : w ∈ K
      · exact ⟨w, hwK, hzw⟩
      · exact (hno z hz w hwK hwu hzw).elim
    have hmK_match : (shadowGraph H).IsMatchOn K mK := by
      refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩ <;>
        (by_cases ha : a ∈ K; swap; · simp only [mK, ha, ↓reduceIte] at hab; cases hab)
      · simp only [mK, ha, ↓reduceIte] at hab
        obtain ⟨b', hb'K, hab'⟩ := hstay a ha
        have hbb : b = b' := Option.some.inj (hab.symm.trans hab')
        exact ⟨ha, hbb ▸ hb'K, (hm.1 a b hab).2.2⟩
      · simp only [mK, ha, ↓reduceIte] at hab
        obtain ⟨b', hb'K, hab'⟩ := hstay a ha
        have hbb : b = b' := Option.some.inj (hab.symm.trans hab')
        simp only [mK, hbb ▸ hb'K, ↓reduceIte]
        exact hm.2 a b hab
    have hmK_card : matchedOn K mK = K.card := by
      rw [matchedOn_def]; congr 1; ext z
      simp only [Finset.mem_filter, mK, and_iff_left_iff_imp]
      intro hz; obtain ⟨w, _, hzw⟩ := hstay z hz; simp [hz, hzw]
    obtain ⟨p, hp⟩ := hmK_card ▸ even_matchedOn hmK_match
    obtain ⟨q, hq⟩ := hCodd K hKcomp
    omega
  let wOf : Finset V → V := fun K ↦
    if hK : K ∈ S' then (hex_out K hK).choose_spec.2.choose else u₀
  have hwOf_inj : Set.InjOn wOf (S' : Set (Finset V)) := by
    intro K₁ hK₁ K₂ hK₂ heq
    by_contra hne
    have hK₁' : K₁ ∈ S' := Finset.mem_coe.mp hK₁
    have hK₂' : K₂ ∈ S' := Finset.mem_coe.mp hK₂
    dsimp only [wOf] at heq
    rw [dite_eq_left hK₁', dite_eq_left hK₂'] at heq
    set v₁ := (hex_out K₁ hK₁').choose
    set v₂ := (hex_out K₂ hK₂').choose
    have hv_eq : v₁ = v₂ := Option.some.inj
      ((hm.2 v₁ _ (hex_out K₁ hK₁').choose_spec.2.choose_spec.2.2).symm.trans
        (heq ▸ hm.2 v₂ _ (hex_out K₂ hK₂').choose_spec.2.choose_spec.2.2))
    have hv₁_mem : v₁ ∈ id K₂ := by
      change v₁ ∈ K₂; rw [hv_eq]; exact (hex_out K₂ hK₂').choose_spec.1
    exact Finset.disjoint_left.mp
      (hCdisj (Finset.mem_filter.mp (hS (Finset.mem_of_mem_erase hK₁'))).1
        (Finset.mem_filter.mp (hS (Finset.mem_of_mem_erase hK₂'))).1 hne)
      (hex_out K₁ hK₁').choose_spec.1 hv₁_mem
  have hex_not_NS : ∃ K ∈ S', wOf K ∉ NS.erase u₀ := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card_of_injOn wOf
      (fun K hK ↦ Finset.mem_coe.mpr (hall K (Finset.mem_coe.mp hK))) hwOf_inj
    rw [Finset.card_erase_of_mem hu₀NS] at hle
    dsimp only [S', NS] at hle hS'_card
    omega
  obtain ⟨K, hKS', hw_not_erase⟩ := hex_not_NS
  have hKS : K ∈ S := Finset.mem_of_mem_erase hKS'
  have hxNotK : x ∉ K := hx_not_other K hKS (Finset.ne_of_mem_erase hKS')
  set u := (hex_out K hKS').choose
  set w := (hex_out K hKS').choose_spec.2.choose
  have huK : u ∈ K := (hex_out K hKS').choose_spec.1
  have hwK : w ∉ K := (hex_out K hKS').choose_spec.2.choose_spec.1
  have hwu₀ : w ≠ u₀ := (hex_out K hKS').choose_spec.2.choose_spec.2.1
  have hmuw : m u = some w := (hex_out K hKS').choose_spec.2.choose_spec.2.2
  have hw_eq : wOf K = w := by dsimp only [wOf]; rw [dite_eq_left hKS']
  have hwNotNS : w ∉ NS := fun hwNS ↦
    hw_not_erase (hw_eq ▸ Finset.mem_erase.mpr ⟨hwu₀, hwNS⟩)
  have hKcomp : K ∈ G.gallaiEdmondsComps Finset.univ := (Finset.mem_filter.mp (hS hKS)).1
  have hnotG : ¬ G.Adj u w := by
    intro hadj
    rcases gallaiEdmonds_adj_mem_comp_or_A hKcomp huK (Finset.mem_univ w) hadj with hwK' | hwA
    · exact hwK hwK'
    · exact hwNotNS (Finset.mem_filter.mpr ⟨hwA, K, hKS, u, huK, hadj⟩)
  have hadjH : (shadowGraph H).Adj u w := (hm.1 u w hmuw).2.2
  have hnot3 : s(u, w) ∉ threeShadow H := fun h3 ↦
    hnotG (hG_ge (initialShadowGraph_adj_of_mem_threeShadow h3))
  obtain ⟨huw_ne, e, heE, hcard23, hue, hwe⟩ := shadowGraph_adj_iff.mp hadjH
  have hcard2 : e.ncard = 2 := by
    rcases hcard23 with h2 | h3
    · exact h2
    · exact (hnot3 (mk_mem_threeShadow_iff.mpr ⟨huw_ne, e, heE, h3, hue, hwe⟩)).elim
  have he_pair : e = {u, w} :=
    (Set.eq_of_subset_of_ncard_le (Set.pair_subset hue hwe)
      (by rw [Set.ncard_pair huw_ne, hcard2]) (hrank e heE).1).symm
  exact ⟨K, hKS, u, w, hxNotK, he_pair ▸ heE, hnotG, Or.inl ⟨huK, hwK⟩⟩

/-- Single iteration step for Lemma `lem:Cons`: any non-factor-critical intermediate subgraph `G`
with `initialShadowGraph H x ≤ G ≤ shadowGraph H` satisfies `(c1)` and admits a `2`-edge `{u, w}`
not yet in `G` crossing an odd component `K` of size `≥ 3` avoiding `x`. -/
private lemma minimal_counterexample_step {V : Type u} [Fintype V] {H : Hypergraph V}
    (hmin : IsMinimalPropCoverCounterexample H) {f : Set V → ℝ}
    (hf_exact : IsExactFracEdgeCover H f) (hf_low : lowWeight H f < 1)
    {x : V} (hx_max : ∀ v : V, lowWeightAt H f v ≤ lowWeightAt H f x)
    {G : SimpleGraph V} (hG_ge : initialShadowGraph H x ≤ G)
    (hG_le : G ≤ shadowGraph H) (hG_not_fc : ¬ G.IsFactorCritical) :
    ((G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card ∧
      1 ≤ (G.gallaiEdmondsA Finset.univ).card) ∧
    ∃ u w : V,
      {u, w} ∈ E(H) ∧ ¬ G.Adj u w ∧
      ∃ K ∈ G.gallaiEdmondsComps Finset.univ,
        3 ≤ K.card ∧ x ∉ K ∧ ((u ∈ K ∧ w ∉ K) ∨ (w ∈ K ∧ u ∉ K)) := by
  classical
  have hA_ge1 : 1 ≤ (G.gallaiEdmondsA Finset.univ).card :=
    (two_le_card_highComps_and_one_le_card_A hmin hf_exact hf_low hG_ge hG_le hG_not_fc).2
  have hAr : (G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card :=
    card_gallaiEdmondsA_add_one_eq_comps hmin hf_exact hf_low hx_max hG_ge hG_le hG_not_fc
  obtain ⟨S, hSH, hS_ge2, htight, hS_ge3⟩ :=
    exists_tight_highComps_subset hmin hf_exact hf_low hx_max hG_ge hG_le hG_not_fc
  obtain ⟨K, hKS, u, w, hxNotK, heuw, hnotG, hcross⟩ :=
    exists_cross_edge_of_tight_highComps hmin.1.2.2.1 hmin.1.2.2.2.1 hG_ge hSH hS_ge2 htight
  exact ⟨⟨hAr, hA_ge1⟩, u, w, heuw, hnotG, K,
    (Finset.mem_filter.mp (hSH hKS)).1, hS_ge3 K hKS, hxNotK, hcross⟩

/-- Main structural lemma `\label{lem:Cons}`: if `H` is a vertex-minimum counterexample to
Proposition 3.1, there exist `x : V`, `t ≥ 1`, and a sequence `G : Fin t → SimpleGraph V`
starting at `initialShadowGraph H x`, ending at a factor-critical graph `G ⟨t - 1, _⟩`, and
advancing at each step by adjoining a `2`-edge of `H` crossing a Gallai–Edmonds odd component of
size at least `3` not containing `x`. -/
theorem exists_constructible_factorCritical_subgraph {V : Type u} [Fintype V] {H : Hypergraph V}
    (hmin : IsMinimalPropCoverCounterexample H) :
    ∃ (x : V) (t : ℕ) (G : Fin t → SimpleGraph V),
      ∃ ht : 1 ≤ t,
      G ⟨0, by omega⟩ = initialShadowGraph H x ∧
      (G ⟨t - 1, by omega⟩).IsFactorCritical ∧
      ∀ (k : ℕ) (hk : k + 1 < t),
        let Gk := G ⟨k, Nat.lt_of_succ_lt hk⟩
        let Gk1 := G ⟨k + 1, hk⟩
        ((Gk.gallaiEdmondsA Finset.univ).card + 1 = (Gk.gallaiEdmondsComps Finset.univ).card ∧
          1 ≤ (Gk.gallaiEdmondsA Finset.univ).card) ∧
        ∃ u w : V,
          {u, w} ∈ E(H) ∧ ¬ Gk.Adj u w ∧
          Gk1 = Gk ⊔ SimpleGraph.fromEdgeSet {s(u, w)} ∧
          ∃ K ∈ Gk.gallaiEdmondsComps Finset.univ,
            3 ≤ K.card ∧ x ∉ K ∧ ((u ∈ K ∧ w ∉ K) ∨ (w ∈ K ∧ u ∉ K)) := by
  classical
  have : Nonempty V := hmin.1.nonempty
  obtain ⟨f, hf_exact, hf_low⟩ := hmin.1.2.2.2.2.1
  obtain ⟨x, _, hx_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun v ↦ lowWeightAt H f v)
      Finset.univ_nonempty
  have hx_max' : ∀ v : V, lowWeightAt H f v ≤ lowWeightAt H f x := fun v ↦
    hx_max v (Finset.mem_univ v)
  let P : ℕ → SimpleGraph V → Prop := fun d G₀ ↦
    initialShadowGraph H x ≤ G₀ → G₀ ≤ shadowGraph H →
    (shadowGraph H).edgeFinset.card - G₀.edgeFinset.card = d →
    ∃ (t : ℕ) (G : Fin t → SimpleGraph V),
      ∃ ht : 1 ≤ t, G ⟨0, by omega⟩ = G₀ ∧ (G ⟨t - 1, by omega⟩).IsFactorCritical ∧
      ∀ (k : ℕ) (hk : k + 1 < t),
        let Gk := G ⟨k, Nat.lt_of_succ_lt hk⟩
        let Gk1 := G ⟨k + 1, hk⟩
        ((Gk.gallaiEdmondsA Finset.univ).card + 1 = (Gk.gallaiEdmondsComps Finset.univ).card ∧
          1 ≤ (Gk.gallaiEdmondsA Finset.univ).card) ∧
        ∃ u w : V, {u, w} ∈ E(H) ∧ ¬ Gk.Adj u w ∧
          Gk1 = Gk ⊔ SimpleGraph.fromEdgeSet {s(u, w)} ∧
          ∃ K ∈ Gk.gallaiEdmondsComps Finset.univ,
            3 ≤ K.card ∧ x ∉ K ∧ ((u ∈ K ∧ w ∉ K) ∨ (w ∈ K ∧ u ∉ K))
  have hbuild : ∀ d G₀, P d G₀ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro G₀ hG₀_ge hG₀_le hd
      by_cases hfc₀ : G₀.IsFactorCritical
      · exact ⟨1, fun _ ↦ G₀, le_rfl, rfl, hfc₀, fun k hk ↦ by omega⟩
      · obtain ⟨hc1, u, w, heuw, hnotG₀, K, hK, hK3, hxNotK, hcross⟩ :=
          minimal_counterexample_step hmin hf_exact hf_low hx_max' hG₀_ge hG₀_le hfc₀
        have huw_ne : u ≠ w := by
          rcases hcross with ⟨huK, hwK⟩ | ⟨hwK, huK⟩
          · exact fun h ↦ hwK (h ▸ huK)
          · exact fun h ↦ huK (h.symm ▸ hwK)
        let G₁ : SimpleGraph V := G₀ ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
        have hG₁_le : G₁ ≤ shadowGraph H := by
          refine sup_le hG₀_le fun a b hab ↦ ?_
          rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hab
          have heuw' : {a, b} ∈ E(H) := by
            rcases Sym2.eq_iff.mp hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact heuw
            · rwa [Set.pair_comm]
          exact shadowGraph_adj_iff.mpr ⟨hab.2, {a, b}, heuw', Or.inl (Set.ncard_pair hab.2),
            Set.mem_insert a {b}, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩
        have hG₁_adj : G₁.Adj u w :=
          Or.inr ((SimpleGraph.fromEdgeSet_adj {s(u, w)}).mpr ⟨Set.mem_singleton _, huw_ne⟩)
        have hssub : G₀.edgeFinset ⊂ G₁.edgeFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨SimpleGraph.edgeFinset_mono le_sup_left, fun heq ↦ hnotG₀ ?_⟩
          have hmem : s(u, w) ∈ G₁.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hG₁_adj
          rwa [← heq, SimpleGraph.mem_edgeFinset] at hmem
        have hcard_lt := Finset.card_lt_card hssub
        have hcard_le_H := Finset.card_le_card (SimpleGraph.edgeFinset_mono hG₁_le)
        have hd₁ : (shadowGraph H).edgeFinset.card - G₁.edgeFinset.card < d := by omega
        obtain ⟨t', G', ht'1, hG'0, hG'fc, hG'step⟩ :=
          ih _ hd₁ G₁ (hG₀_ge.trans le_sup_left) hG₁_le (by congr 2; ext; simp)
        refine ⟨t' + 1, Fin.cons G₀ G', by omega, rfl, ?_, ?_⟩
        · have hidx : (⟨(t' + 1) - 1, by omega⟩ : Fin (t' + 1)) =
              Fin.succ (⟨t' - 1, by omega⟩ : Fin t') := by ext; simp; omega
          rw [hidx, Fin.cons_succ]; exact hG'fc
        · intro k hk; dsimp only
          rcases k with _ | k'
          · have hidx0 : (⟨0, by omega⟩ : Fin (t' + 1)) = 0 := rfl
            have hidx1 : (⟨1, hk⟩ : Fin (t' + 1)) = Fin.succ (⟨0, by omega⟩ : Fin t') := rfl
            rw [hidx0, Fin.cons_zero, hidx1, Fin.cons_succ, hG'0]
            exact ⟨hc1, u, w, heuw, hnotG₀, rfl, K, hK, hK3, hxNotK, hcross⟩
          · have hidx0 : (⟨k' + 1, Nat.lt_of_succ_lt hk⟩ : Fin (t' + 1)) =
                Fin.succ (⟨k', (by omega : k' < t')⟩ : Fin t') := rfl
            have hidx1 : (⟨k' + 2, hk⟩ : Fin (t' + 1)) =
                Fin.succ (⟨k' + 1, by omega⟩ : Fin t') := rfl
            rw [hidx0, hidx1, Fin.cons_succ, Fin.cons_succ]; exact hG'step k' (by omega)
  obtain ⟨t, G, ht1, hG0, hGfc, hGstep⟩ :=
    hbuild ((shadowGraph H).edgeFinset.card - (initialShadowGraph H x).edgeFinset.card)
      (initialShadowGraph H x) le_rfl (initialShadowGraph_le_shadowGraph H x) rfl
  exact ⟨x, t, G, ht1, hG0, hGfc, hGstep⟩

end MinimalCounterexampleStep

end Papers.arxiv_2606_16921
