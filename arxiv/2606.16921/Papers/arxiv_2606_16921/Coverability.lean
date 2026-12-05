module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_16921.CoverabilityGallai

/-!
# `G!H`-Coverability of Factor-Critical Edge-Ordered Graphs (Lemma 3.10)

This module defines the edge condition `(α)`, `(β)`, `(γ)` and proves Lemma 3.10
of Eli Berger and Ron Holzman, *A sharp bound on the integrality gap in the $3$-set cover problem*
(`arXiv:2606.16921v1`).

## Main declarations

- **Edge-order condition**:
  `Papers.arxiv_2606_16921.EdgeOrderCondition`,
  `Papers.arxiv_2606_16921.edgeOrderCondition_def`,
  `Papers.arxiv_2606_16921.edgeOrderCondition_iff`.
- **Lemma 3.10**:
  `Papers.arxiv_2606_16921.exists_ghCoverable_of_edgeOrder`.

## Source correspondence

Corresponds to Subsection 3.3 (`\label{lem:G!H}`, lines 336–344 and 388–492) of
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

section EdgeOrderConditionDef

/-- Edge condition `(α)`, `(β)`, or `(γ)` of Lemma 3.10 for an edge `p` of an
edge-ordered graph `(G, lt)` relative to a `3`-uniform hypergraph `H` and distinguished vertex
`x : V`. -/
def EdgeOrderCondition {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) (H : Hypergraph V) (x : V) (p : G.edgeSet) : Prop :=
  x ∈ p.1 ∨ p.1 ∈ threeShadow H ∨
    (((precedingSubgraph G lt p).gallaiEdmondsA Finset.univ).card + 1 =
        ((precedingSubgraph G lt p).gallaiEdmondsComps Finset.univ).card ∧
      1 ≤ ((precedingSubgraph G lt p).gallaiEdmondsA Finset.univ).card ∧
      ∃ K ∈ (precedingSubgraph G lt p).gallaiEdmondsComps Finset.univ,
        3 ≤ K.card ∧ x ∉ K ∧
        ∃ u w : V, p.1 = s(u, w) ∧ u ∈ K ∧ w ∉ K)

/-- Definitional characterization of `EdgeOrderCondition`. -/
lemma edgeOrderCondition_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) (H : Hypergraph V) (x : V) (p : G.edgeSet) :
    EdgeOrderCondition G lt H x p ↔
      x ∈ p.1 ∨ p.1 ∈ threeShadow H ∨
        (((precedingSubgraph G lt p).gallaiEdmondsA Finset.univ).card + 1 =
            ((precedingSubgraph G lt p).gallaiEdmondsComps Finset.univ).card ∧
          1 ≤ ((precedingSubgraph G lt p).gallaiEdmondsA Finset.univ).card ∧
          ∃ K ∈ (precedingSubgraph G lt p).gallaiEdmondsComps Finset.univ,
            3 ≤ K.card ∧ x ∉ K ∧
            ∃ u w : V, p.1 = s(u, w) ∧ u ∈ K ∧ w ∉ K) := Iff.rfl

@[simp, grind =]
theorem edgeOrderCondition_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) (H : Hypergraph V) (x : V) (p : G.edgeSet) :
    EdgeOrderCondition G lt H x p ↔
      x ∈ p.1 ∨ p.1 ∈ threeShadow H ∨
        (((precedingSubgraph G lt p).gallaiEdmondsA Finset.univ).card + 1 =
            ((precedingSubgraph G lt p).gallaiEdmondsComps Finset.univ).card ∧
          1 ≤ ((precedingSubgraph G lt p).gallaiEdmondsA Finset.univ).card ∧
          ∃ K ∈ (precedingSubgraph G lt p).gallaiEdmondsComps Finset.univ,
            3 ≤ K.card ∧ x ∉ K ∧
            ∃ u w : V, p.1 = s(u, w) ∧ u ∈ K ∧ w ∉ K) := Iff.rfl

end EdgeOrderConditionDef

section PrivateHelpers

variable {V : Type*}

private lemma exists_min_of_isStrictTotalOrder {α : Type*} (lt : α → α → Prop)
    [IsStrictTotalOrder α lt] (S : Finset α) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, b ≠ a → lt a b := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert y T hy ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hm⟩ := ih hT
      rcases trichotomous_of lt y m with hym | rfl | hmy
      · exact ⟨y, Finset.mem_insert_self y T, fun b hb hby ↦
          (Finset.mem_insert.mp hb).elim (fun h ↦ (hby h).elim) fun hbT ↦
            by_cases (fun h : b = m ↦ h ▸ hym) fun h ↦ trans_of lt hym (hm b hbT h)⟩
      · exact (hy hmT).elim
      · exact ⟨m, Finset.mem_insert_of_mem hmT, fun b hb hbm ↦
          (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ hmy) fun hbT ↦ hm b hbT hbm⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT
      exact ⟨y, Finset.mem_singleton_self y, fun b hb hby ↦ (hby (Finset.mem_singleton.mp hb)).elim⟩

private lemma exists_firstPreimageEdge [Finite V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (X : Set V) (p' : (contract G X).edgeSet) :
    ∃ p : G.edgeSet, Sym2.map (contractVert X) p.1 = p'.1 ∧
      ∀ q : G.edgeSet, Sym2.map (contractVert X) q.1 = p'.1 → q ≠ p → lt p q := by
  classical
  have := Fintype.ofFinite V
  have hne : (Finset.univ.filter fun p : G.edgeSet ↦
      Sym2.map (contractVert X) p.1 = p'.1).Nonempty := by
    obtain ⟨p', hp'⟩ := p'; induction p' using Sym2.ind with
    | _ a' b' =>
      obtain ⟨a, b, hab, rfl, rfl⟩ := contract_adj_imp_exists_contractVert G X hp'
      exact ⟨⟨s(a, b), hab⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨p, hp, hmin⟩ := exists_min_of_isStrictTotalOrder lt _ hne
  exact ⟨p, (Finset.mem_filter.mp hp).2, fun q hq hne' ↦
    hmin q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩) hne'⟩

private noncomputable def firstPreimageEdge [Finite V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (X : Set V) (p' : (contract G X).edgeSet) : G.edgeSet :=
  (exists_firstPreimageEdge G lt X p').choose

private lemma firstPreimageEdge_spec [Finite V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (X : Set V) (p' : (contract G X).edgeSet) :
    Sym2.map (contractVert X) (firstPreimageEdge G lt X p').1 = p'.1 ∧
      ∀ q : G.edgeSet, Sym2.map (contractVert X) q.1 = p'.1 →
        q ≠ firstPreimageEdge G lt X p' → lt (firstPreimageEdge G lt X p') q :=
  (exists_firstPreimageEdge G lt X p').choose_spec

private def inducedEdgeOrder [Finite V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (X : Set V) (p'₁ p'₂ : (contract G X).edgeSet) : Prop :=
  lt (firstPreimageEdge G lt X p'₁) (firstPreimageEdge G lt X p'₂)

private lemma isStrictTotalOrder_inducedEdgeOrder [Finite V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (X : Set V) : IsStrictTotalOrder (contract G X).edgeSet (inducedEdgeOrder G lt X) where
  irrefl _ h := irrefl_of lt _ h
  trans _ _ _ h1 h2 := trans_of lt h1 h2
  trichotomous p'₁ p'₂ h1 h2 := by
    rcases trichotomous_of lt (firstPreimageEdge G lt X p'₁)
        (firstPreimageEdge G lt X p'₂) with hlt | heq | hlt
    · exact (h1 hlt).elim
    · exact Subtype.ext (by
        rw [← (firstPreimageEdge_spec G lt X p'₁).1, ← (firstPreimageEdge_spec G lt X p'₂).1, heq])
    · exact (h2 hlt).elim

private lemma precedingSubgraph_inducedEdgeOrder_eq [Finite V] (G : SimpleGraph V)
    (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (X : Set V) (p' : (contract G X).edgeSet) :
    precedingSubgraph (contract G X) (inducedEdgeOrder G lt X) p' =
      contract (precedingSubgraph G lt (firstPreimageEdge G lt X p')) X := by
  ext a' b'; rw [precedingSubgraph_adj_iff]
  constructor
  · rintro ⟨hp', hlt⟩; dsimp only [inducedEdgeOrder] at hlt
    let q := firstPreimageEdge G lt X ⟨s(a', b'), hp'⟩
    have hq_map : Sym2.map (contractVert X) q.1 = s(a', b') :=
      (firstPreimageEdge_spec G lt X ⟨s(a', b'), hp'⟩).1
    have hq_lt : lt q (firstPreimageEdge G lt X p') := hlt
    obtain ⟨q_val, hqG⟩ := q
    induction q_val using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hq_map
      have hne' : a' ≠ b' := (contract G X).ne_of_adj hp'
      rcases hq_map with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [← ha, ← hb] at hne' ⊢
        exact contract_adj_of_adj X ((precedingSubgraph_adj_iff _ _ _ _ _).mpr ⟨hqG, hq_lt⟩) hne'
      · have hqG' : s(b, a) ∈ G.edgeSet := by simpa only [Sym2.eq_swap] using hqG
        rw [← ha, ← hb] at hne' ⊢
        exact contract_adj_of_adj X ((precedingSubgraph_adj_iff _ _ _ _ _).mpr
          ⟨hqG', (Subtype.ext Sym2.eq_swap : (⟨s(b, a), hqG'⟩ : G.edgeSet) = ⟨_, hqG⟩) ▸
            hq_lt⟩) hne'
  · intro hadj_c
    have hne' : a' ≠ b' := (contract _ X).ne_of_adj hadj_c
    obtain ⟨a, b, hab_pre, rfl, rfl⟩ := contract_adj_imp_exists_contractVert _ X hadj_c
    obtain ⟨hqG, hlt⟩ := (precedingSubgraph_adj_iff _ _ _ _ _).mp hab_pre
    have hp' := contract_adj_of_adj X hqG hne'
    refine ⟨hp', ?_⟩; dsimp only [inducedEdgeOrder]
    exact by_cases (fun h : (⟨s(a, b), hqG⟩ : G.edgeSet) = firstPreimageEdge G lt X ⟨_, hp'⟩ ↦
      h ▸ hlt) fun h ↦ trans_of lt ((firstPreimageEdge_spec G lt X ⟨_, hp'⟩).2 _ rfl h) hlt

private lemma exists_pm_pair {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    ∃ M : (G.induce ({a, b} : Set V)).Subgraph, M.IsPerfectMatching := by
  have hne : a ≠ b := G.ne_of_adj hab
  refine ⟨{ verts := Set.univ, Adj := fun x y ↦ x ≠ y
            adj_sub := by rintro ⟨_, rfl | rfl⟩ ⟨_, rfl | rfl⟩ h <;>
              first | exact (h rfl).elim | exact hab | exact hab.symm
            edge_vert := fun _ ↦ trivial, symm := ⟨fun _ _ h ↦ h.symm⟩ },
    _root_.SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun ⟨_, hw⟩ ↦ ?_⟩
  rcases hw with rfl | rfl
  · exact ⟨⟨b, Or.inr rfl⟩, fun h ↦ hne (congrArg Subtype.val h),
      fun ⟨_, hz⟩ h ↦ hz.elim (fun h1 ↦ (h (Subtype.ext h1.symm)).elim) fun h2 ↦ Subtype.ext h2⟩
  · exact ⟨⟨a, Or.inl rfl⟩, fun h ↦ hne (congrArg Subtype.val h).symm,
      fun ⟨_, hz⟩ h ↦ hz.elim (fun h1 ↦ Subtype.ext h1) fun h2 ↦ (h (Subtype.ext h2.symm)).elim⟩

private lemma exists_pm_sdiff_singleton_of_fc {G : SimpleGraph V} {S : Set V}
    (hfc : (G.induce S).IsFactorCritical) {w : V} (hw : w ∈ S) :
    ∃ M : (G.induce (S \ {w})).Subgraph, M.IsPerfectMatching :=
  exists_pm_of_bij (fun x ↦ ⟨x.1.1, x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩)
    (fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 (congrArg Subtype.val h)⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (hfc ⟨w, hw⟩)

private lemma exists_pm_fin_even_block {G : SimpleGraph V} {n : ℕ}
    {v : Fin n → V} (hinj : ∀ i j : Fin n, 1 ≤ i.1 → 1 ≤ j.1 → v i = v j → i = j)
    (hadj : ∀ (r : ℕ) (hr : r + 1 < n), 1 ≤ r → G.Adj (v ⟨r, by omega⟩) (v ⟨r + 1, hr⟩))
    (start t : ℕ) (hstart : 1 ≤ start) (hb : start + 2 * t ≤ n) :
    ∃ M : (G.induce {w | ∃ i : Fin n, start ≤ i.1 ∧ i.1 < start + 2 * t ∧ v i = w}).Subgraph,
      M.IsPerfectMatching := by
  induction t generalizing start with
  | zero =>
    exact ⟨⊥, _root_.SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun ⟨_, _, hlo, hhi, _⟩ ↦
      by omega⟩
  | succ t ih =>
    let i₁ : Fin n := ⟨start, by omega⟩; let i₂ : Fin n := ⟨start + 1, by omega⟩
    let S₁ : Set V := {v i₁, v i₂}
    let S₂ : Set V := {w | ∃ i : Fin n, start + 2 ≤ i.1 ∧ i.1 < (start + 2) + 2 * t ∧ v i = w}
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ hw1 hw2 ↦ by
      rcases hw1 with rfl | rfl <;> rcases hw2 with ⟨i, hlo, _, hi⟩
      · have h1 := congrArg Fin.val (hinj i₁ i (by dsimp [i₁]; omega) (by omega) hi.symm)
        dsimp [i₁] at h1; omega
      · have h1 := congrArg Fin.val (hinj i₂ i (by dsimp [i₂]; omega) (by omega) hi.symm)
        dsimp [i₂] at h1; omega
    have hunion : S₁ ∪ S₂ =
        {w | ∃ i : Fin n, start ≤ i.1 ∧ i.1 < start + 2 * (t + 1) ∧ v i = w} := by
      ext w
      simp only [S₁, S₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      refine ⟨(by rintro ((rfl | rfl) | ⟨i, hlo, hhi, rfl⟩)
                  · exact ⟨i₁, le_rfl, by dsimp [i₁]; omega, rfl⟩
                  · exact ⟨i₂, by dsimp [i₂]; omega, by dsimp [i₂]; omega, rfl⟩
                  · exact ⟨i, by omega, by omega, rfl⟩),
        fun ⟨i, hlo, hhi, hi⟩ ↦ by_cases (fun h1 : i.1 = start ↦
          Or.inl (Or.inl (hi ▸ congrArg v (Fin.ext h1)))) fun h1 ↦ by_cases
            (fun h2 : i.1 = start + 1 ↦ Or.inl (Or.inr (hi ▸ congrArg v (Fin.ext h2)))) fun h2 ↦
              Or.inr ⟨i, by omega, by omega, hi⟩⟩
    exact exists_pm_induce_congr hunion (exists_pm_union_of_disjoint hdisj
      (exists_pm_pair (hadj start (by omega) hstart)) (ih (start + 2) (by omega) (by omega)))

/-- Special case of Lemma 3.10 (`3_cover.tex`, lines 388–398). -/
private lemma ghCoverable_special_case [Finite V] {G : SimpleGraph V} {H : Hypergraph V}
    (htwo : ∀ e ∈ E(H), ContainsTwoEdgesOf G e)
    {k : ℕ} {U : Fin (2 * k + 1) → Set V} (hU : IsOddCyclePartition G k U)
    {x : V} (hx0 : x ∈ U 0)
    (hαβ : ∀ p : G.edgeSet, x ∈ p.1 ∨ p.1 ∈ threeShadow H)
    (hsing : ∀ i : Fin (2 * k + 1), i ≠ 0 → (U i).ncard = 1) :
    IsGHCoverable G H Set.univ := by
  obtain ⟨hk, hdisj, hunion, hne, hfcU, hadjU⟩ := (isOddCyclePartition_iff G k U).mp hU
  let v : Fin (2 * k + 1) → V := fun i ↦ (hne i).choose
  have hv_mem : ∀ i, v i ∈ U i := fun i ↦ (hne i).choose_spec
  have hU_sing : ∀ {i : Fin (2 * k + 1)}, i ≠ 0 → U i = {v i} := fun {i} hi ↦ by
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (hsing i hi)
    have hvi : v i = w := by simpa [hw] using hv_mem i
    rw [hw, hvi]
  have hne0 : ∀ {i : Fin (2 * k + 1)}, 1 ≤ i.1 → i ≠ 0 := fun hi h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
  have hv_inj : ∀ i j : Fin (2 * k + 1), 1 ≤ i.1 → 1 ≤ j.1 → v i = v j → i = j := by
    intro i j _ _ hvij; by_contra hij
    exact Set.disjoint_left.mp (hdisj i j hij) (hv_mem i) (hvij ▸ hv_mem j)
  have hv_ne : ∀ {i j : Fin (2 * k + 1)}, 1 ≤ i.1 → 1 ≤ j.1 → i.1 ≠ j.1 → v i ≠ v j :=
    fun hi hj hne h ↦ hne (congrArg Fin.val (hv_inj _ _ hi hj h))
  have hv_not0 : ∀ {i : Fin (2 * k + 1)}, 1 ≤ i.1 → ∀ w ∈ U 0, v i ≠ w := fun hi w hw heq ↦
    Set.disjoint_left.mp (hdisj _ 0 (hne0 hi)) (hv_mem _) (heq ▸ hw)
  have h_fin_succ : ∀ (r : ℕ) (hr : r + 1 < 2 * k + 1),
      (⟨r, by omega⟩ : Fin (2 * k + 1)) + 1 = ⟨r + 1, hr⟩ := fun r hr ↦ Fin.ext (by
    change (r + 1 % (2 * k + 1)) % (2 * k + 1) = r + 1
    rw [Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega), Nat.mod_eq_of_lt hr])
  have hv_adj : ∀ (r : ℕ) (hr : r + 1 < 2 * k + 1), 1 ≤ r →
      G.Adj (v ⟨r, by omega⟩) (v ⟨r + 1, hr⟩) := by
    intro r hr h1
    let i : Fin (2 * k + 1) := ⟨r, by omega⟩; let j : Fin (2 * k + 1) := ⟨r + 1, hr⟩
    have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [i, j] at this; omega
    obtain ⟨a, ha, b, hb, hab⟩ := (hadjU i j hij).mpr (Or.inl (h_fin_succ r hr).symm)
    rw [hU_sing (hne0 (by dsimp [i]; omega)), Set.mem_singleton_iff] at ha
    rw [hU_sing (hne0 (by dsimp [j]; omega)), Set.mem_singleton_iff] at hb
    rwa [← ha, ← hb]
  let i₁ : Fin (2 * k + 1) := ⟨1, by omega⟩; let i₂ : Fin (2 * k + 1) := ⟨2, by omega⟩
  have hi1 : 1 ≤ i₁.1 := le_rfl
  have hi2 : 1 ≤ i₂.1 := Nat.le_succ 1
  have h12_adj : G.Adj (v i₁) (v i₂) := hv_adj 1 (by omega) le_rfl
  have hx_not12 : x ∉ s(v i₁, v i₂) := by
    rw [Sym2.mem_iff]; rintro (h | h)
    · exact hv_not0 hi1 x hx0 h.symm
    · exact hv_not0 hi2 x hx0 h.symm
  obtain ⟨hne12, e, heH, hcard3, hv1e, hv2e⟩ :=
    mk_mem_threeShadow_iff.mp ((hαβ ⟨s(v i₁, v i₂), h12_adj⟩).resolve_left hx_not12)
  obtain ⟨u, hu1, hu2, he_eq⟩ := exists_eq_triple_of_ncard_eq_three hcard3 hv1e hv2e hne12
  have he_trip : {v i₁, v i₂, u} ∈ E(H) := he_eq ▸ heH
  have hcard_trip : ({v i₁, v i₂, u} : Set V).ncard = 3 := he_eq ▸ hcard3
  have hadj_u : G.Adj (v i₁) u ∨ G.Adj (v i₂) u :=
    (htwo _ he_trip).exists_adj_of_three hu1 hu2
  obtain ⟨j₀, huj₀⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ u)
  have hj₀_ne1 : j₀ ≠ i₁ := by
    rintro rfl; exact hu1 (by simpa [hU_sing (hne0 hi1)] using huj₀)
  have hj₀_ne2 : j₀ ≠ i₂ := by
    rintro rfl; exact hu2 (by simpa [hU_sing (hne0 hi2)] using huj₀)
  have hi₁_add : i₁ + 1 = i₂ := h_fin_succ 1 (by omega)
  have h0_add : (0 : Fin (2 * k + 1)) + 1 = i₁ := h_fin_succ 0 (by omega)
  have hj₀_cases : j₀ = 0 ∨ ∃ _ : 2 ≤ k, j₀ = ⟨3, by omega⟩ := by
    rcases hadj_u with h1u | h2u
    · rcases (hadjU i₁ j₀ hj₀_ne1.symm).mp ⟨v i₁, hv_mem i₁, u, huj₀, h1u⟩ with h | h
      · exact (hj₀_ne2 (h.trans hi₁_add)).elim
      · exact Or.inl (add_right_cancel (h.symm.trans h0_add.symm))
    · rcases (hadjU i₂ j₀ hj₀_ne2.symm).mp ⟨v i₂, hv_mem i₂, u, huj₀, h2u⟩ with h | h
      · by_cases hk1 : k = 1
        · left; rw [h]; apply Fin.ext
          change (2 + 1 % (2 * k + 1)) % (2 * k + 1) = 0; rw [hk1]
        · exact Or.inr ⟨by omega, h.trans (h_fin_succ 2 (by omega))⟩
      · exact (hj₀_ne1 (add_right_cancel (h.symm.trans hi₁_add.symm))).elim
  rcases hj₀_cases with rfl | ⟨hk2, rfl⟩
  · let R : Set V := {w | ∃ i : Fin (2 * k + 1), 3 ≤ i.1 ∧ i.1 < 3 + 2 * (k - 1) ∧ v i = w}
    have hdisj_U0_R : Disjoint (U 0 \ {u}) R := Set.disjoint_left.mpr fun _ hw1 hw2 ↦ by
      rcases hw2 with ⟨i, hlo, _, rfl⟩; exact hv_not0 (by omega) _ hw1.1 rfl
    have hdisj_e : Disjoint ({v i₁, v i₂, u} : Set V) ((U 0 \ {u}) ∪ R) :=
      Set.disjoint_left.mpr fun _ hw1 hw2 ↦ by
        rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with ⟨hw0, hwu⟩ | ⟨i, hlo, _, hi⟩
        · exact hv_not0 hi1 _ hw0 rfl
        · exact hv_ne hi1 (by omega) (by change 1 ≠ i.1; omega) hi.symm
        · exact hv_not0 hi2 _ hw0 rfl
        · exact hv_ne hi2 (by omega) (by change 2 ≠ i.1; omega) hi.symm
        · exact hwu rfl
        · exact hv_not0 (by omega) _ huj₀ hi
    have huniv : (Set.univ : Set V) = {v i₁, v i₂, u} ∪ ((U 0 \ {u}) ∪ R) := by
      ext w
      simp only [Set.mem_univ, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_sdiff, R, Set.mem_ofPred_eq, true_iff]
      obtain ⟨j, hwj⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ w)
      by_cases hj0 : j = 0
      · subst hj0; exact by_cases (fun h : w = u ↦ Or.inl (Or.inr (Or.inr h)))
          fun h ↦ Or.inr (Or.inl ⟨hwj, h⟩)
      · rw [hU_sing hj0, Set.mem_singleton_iff] at hwj; subst hwj
        have hj_pos : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
        by_cases hj1 : j.1 = 1
        · exact Or.inl (Or.inl (congrArg v (Fin.ext hj1)))
        · by_cases hj2 : j.1 = 2
          · exact Or.inl (Or.inr (Or.inl (congrArg v (Fin.ext hj2))))
          · exact Or.inr (Or.inr ⟨j, by omega, by have := j.2; omega, rfl⟩)
    exact isGHCoverable_of_insert_pm he_trip hcard_trip hdisj_e huniv
      (exists_pm_union_of_disjoint hdisj_U0_R (exists_pm_sdiff_singleton_of_fc (hfcU 0) huj₀)
        (exists_pm_fin_even_block hv_inj hv_adj 3 (k - 1) (by omega) (by omega)))
  · let i₃ : Fin (2 * k + 1) := ⟨3, by omega⟩; let ilast : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
    have hi3 : 1 ≤ i₃.1 := Nat.le_add_left 1 2
    have hilast : 1 ≤ ilast.1 := by dsimp [ilast]; omega
    have hu_eq : u = v i₃ := by simpa [i₃, hU_sing (hne0 hi3)] using huj₀
    have hlast0 : ilast ≠ 0 := hne0 hilast
    have hlast_succ : ilast + 1 = 0 := Fin.ext (by
      change (2 * k + 1 % (2 * k + 1)) % (2 * k + 1) = 0
      rw [Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega), Nat.mod_self])
    obtain ⟨a, ha, w₀, hw₀, haw₀⟩ := (hadjU ilast 0 hlast0).mpr (Or.inl hlast_succ.symm)
    rw [hU_sing hlast0, Set.mem_singleton_iff] at ha; rw [ha] at haw₀
    let R : Set V := {z | ∃ i : Fin (2 * k + 1), 4 ≤ i.1 ∧ i.1 < 4 + 2 * (k - 2) ∧ v i = z}
    have hdisj_U0_R : Disjoint (U 0 \ {w₀}) R := Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
      rcases hz2 with ⟨i, hlo, _, rfl⟩; exact hv_not0 (by omega) _ hz1.1 rfl
    have hdisj_ep : Disjoint ({v i₁, v i₂, u} : Set V) {v ilast, w₀} := by
      rw [hu_eq, Set.disjoint_left]
      rintro _ (rfl | rfl | rfl) (hlast | hw)
      · exact hv_ne hi1 hilast (by change 1 ≠ 2 * k; omega) hlast
      · exact hv_not0 hi1 w₀ hw₀ hw
      · exact hv_ne hi2 hilast (by change 2 ≠ 2 * k; omega) hlast
      · exact hv_not0 hi2 w₀ hw₀ hw
      · exact hv_ne hi3 hilast (by change 3 ≠ 2 * k; omega) hlast
      · exact hv_not0 hi3 w₀ hw₀ hw
    have hdisj_rest : Disjoint ({v i₁, v i₂, u} ∪ {v ilast, w₀} : Set V) ((U 0 \ {w₀}) ∪ R) := by
      rw [hu_eq, Set.disjoint_left]
      rintro _ ((rfl | rfl | rfl) | (rfl | rfl)) (⟨hz0, hzw⟩ | ⟨i, hlo, hhi, hi⟩)
      · exact hv_not0 hi1 _ hz0 rfl
      · exact hv_ne hi1 (by omega) (by change 1 ≠ i.1; omega) hi.symm
      · exact hv_not0 hi2 _ hz0 rfl
      · exact hv_ne hi2 (by omega) (by change 2 ≠ i.1; omega) hi.symm
      · exact hv_not0 hi3 _ hz0 rfl
      · exact hv_ne hi3 (by omega) (by change 3 ≠ i.1; omega) hi.symm
      · exact hv_not0 hilast _ hz0 rfl
      · exact hv_ne hilast (by omega) (by change 2 * k ≠ i.1; omega) hi.symm
      · exact hzw rfl
      · exact hv_not0 (by omega) _ hw₀ hi
    have huniv : (Set.univ : Set V) =
        ({v i₁, v i₂, u} ∪ {v ilast, w₀}) ∪ ((U 0 \ {w₀}) ∪ R) := by
      rw [hu_eq]; ext z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_sdiff, R, Set.mem_ofPred_eq, true_iff]
      obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ z)
      by_cases hj0 : j = 0
      · subst hj0; exact by_cases (fun h : z = w₀ ↦ Or.inl (Or.inr (Or.inr h)))
          fun h ↦ Or.inr (Or.inl ⟨hzj, h⟩)
      · rw [hU_sing hj0, Set.mem_singleton_iff] at hzj; subst hzj
        have hj_pos : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
        by_cases hj1 : j.1 = 1
        · exact Or.inl (Or.inl (Or.inl (congrArg v (Fin.ext hj1))))
        · by_cases hj2 : j.1 = 2
          · exact Or.inl (Or.inl (Or.inr (Or.inl (congrArg v (Fin.ext hj2)))))
          · by_cases hj3 : j.1 = 3
            · exact Or.inl (Or.inl (Or.inr (Or.inr (congrArg v (Fin.ext hj3)))))
            · by_cases hjl : j.1 = 2 * k
              · exact Or.inl (Or.inr (Or.inl (congrArg v (Fin.ext hjl))))
              · exact Or.inr (Or.inr ⟨j, by omega, by have := j.2; omega, rfl⟩)
    exact isGHCoverable_of_insert_edge_pm he_trip hcard_trip haw₀ hdisj_ep hdisj_rest huniv
      (exists_pm_union_of_disjoint hdisj_U0_R (exists_pm_sdiff_singleton_of_fc (hfcU 0) hw₀)
        (exists_pm_fin_even_block hv_inj hv_adj 4 (k - 2) (by omega) (by omega)))

/-- Equation `\label{eq:shad}` (`3_cover.tex`, line 445). -/
private lemma mem_threeShadow_contract_of_crossing [Finite V] {G : SimpleGraph V}
    {H : Hypergraph V} (hu : H.IsUniform 3) (hfc : G.IsFactorCritical)
    (htwo : ∀ e ∈ E(H), ContainsTwoEdgesOf G e) (hnot_cov : ¬ IsGHCoverable G H Set.univ)
    {m : ℕ} {c : Fin (2 * m + 3) → V} (hc : IsInducedOddCycle G m c)
    (hosh : ∀ i : Fin (2 * m + 3), s(c i, c (i + 1)) ∈ threeShadow H)
    (hcfc : (contract G (Set.range c)).IsFactorCritical)
    {u v : V} (hadj : G.Adj u v) (huX : u ∉ Set.range c) (hvX : v ∈ Set.range c) :
    s(some ⟨u, huX⟩, (none : Option {w : V // w ∉ Set.range c})) ∈
      threeShadow (contractHypergraph G H (Set.range c)) := by
  let X := Set.range c
  have hnot_cov_X : ¬ IsGHCoverable G H X := fun hcovX ↦ hnot_cov
    (isGHCoverable_of_union_pm hcovX disjoint_compl_right (Set.union_compl_self X).symm
      ((exists_isPerfectMatching_iff_of_iso (contractDeleteNoneIso G X)).mp (hcfc none)))
  obtain ⟨u₂, v₂, hadj₂, hu₂X, hv₂X, hu₂ne, hcov_pair⟩ :=
    exists_out_edge_ghCoverable hfc htwo hc hnot_cov_X hosh hadj huX hvX
  let u₁' : {w : V // w ∉ X} := ⟨u, huX⟩; let u₂' : {w : V // w ∉ X} := ⟨u₂, hu₂X⟩
  have hne' : u₁' ≠ u₂' := fun h ↦ hu₂ne (congrArg Subtype.val h).symm
  have htwo' : ContainsTwoEdgesOf (contract G X) {some u₁', some u₂', none} := by
    have hset : ({none, some u₁', some u₂'} : Set (Option {w : V // w ∉ X})) =
        {some u₁', some u₂', none} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [← hset]
    exact ContainsTwoEdgesOf.of_adj_three ⟨v, hvX, hadj.symm⟩ ⟨v₂, hv₂X, hadj₂.symm⟩
      (fun h ↦ hne' (Option.some.inj h))
  have he' : ({some u₁', some u₂', none} : Set (Option {w : V // w ∉ X})) ∈
      E(contractHypergraph G H X) := by
    rw [contractHypergraph_def]; exact Or.inr ⟨u₁', u₂', hne', rfl, hcov_pair, htwo'⟩
  exact mk_mem_threeShadow_iff.mpr ⟨Option.some_ne_none u₁', _, he',
    (contractHypergraph_isUniform hu X _ he').2, by simp [u₁'], by simp⟩

/-- Equation `\label{eq:con2}` (`3_cover.tex`, line 453). -/
private lemma mem_threeShadow_contract_of_mem_threeShadow [Finite V] {G : SimpleGraph V}
    {H : Hypergraph V} (hu : H.IsUniform 3) (hfc : G.IsFactorCritical)
    (htwo : ∀ e ∈ E(H), ContainsTwoEdgesOf G e) (hnot_cov : ¬ IsGHCoverable G H Set.univ)
    {m : ℕ} {c : Fin (2 * m + 3) → V} (hc : IsInducedOddCycle G m c)
    (hosh : ∀ i : Fin (2 * m + 3), s(c i, c (i + 1)) ∈ threeShadow H)
    (hcfc : (contract G (Set.range c)).IsFactorCritical)
    {a b : V} (hab : G.Adj a b) (hshad : s(a, b) ∈ threeShadow H)
    (hne' : contractVert (Set.range c) a ≠ contractVert (Set.range c) b) :
    s(contractVert (Set.range c) a, contractVert (Set.range c) b) ∈
      threeShadow (contractHypergraph G H (Set.range c)) := by
  let X := Set.range c
  by_cases haX : a ∈ X <;> by_cases hbX : b ∈ X
  · exact (hne' ((contractVert_of_mem haX).trans (contractVert_of_mem hbX).symm)).elim
  · rw [contractVert_of_mem haX, contractVert_of_notMem hbX, Sym2.eq_swap]
    exact mem_threeShadow_contract_of_crossing hu hfc htwo hnot_cov hc hosh hcfc
      hab.symm hbX haX
  · rw [contractVert_of_notMem haX, contractVert_of_mem hbX]
    exact mem_threeShadow_contract_of_crossing hu hfc htwo hnot_cov hc hosh hcfc
      hab haX hbX
  · rw [contractVert_of_notMem haX, contractVert_of_notMem hbX]
    obtain ⟨hne_ab, e, heH, hcard3, hae, hbe⟩ := mk_mem_threeShadow_iff.mp hshad
    obtain ⟨y, hya, hyb, he_eq⟩ := exists_eq_triple_of_ncard_eq_three hcard3 hae hbe hne_ab
    have he_trip : {a, b, y} ∈ E(H) := he_eq ▸ heH
    let a' : {w : V // w ∉ X} := ⟨a, haX⟩; let b' : {w : V // w ∉ X} := ⟨b, hbX⟩
    have hne_a'b' : a' ≠ b' := fun h ↦ hne_ab (congrArg Subtype.val h)
    by_cases hyX : y ∈ X
    · have hcov_pair : IsGHCoverable G H (X ∪ {a, b}) := by
        have hdisj : Disjoint ({a, b, y} : Set V) (X \ {y}) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ by
            rcases h1 with rfl | rfl | rfl
            · exact haX h2.1
            · exact hbX h2.1
            · exact h2.2 rfl
        have hunion : X ∪ {a, b} = {a, b, y} ∪ (X \ {y}) := by
          ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
          constructor
          · rintro (hzX | rfl | rfl)
            · exact by_cases (fun h : z = y ↦ Or.inl (Or.inr (Or.inr h))) fun h ↦ Or.inr ⟨hzX, h⟩
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl rfl))
          · rintro ((rfl | rfl | rfl) | ⟨hzX, _⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl hyX
            · exact Or.inl hzX
        exact isGHCoverable_of_insert_pm he_trip (he_eq ▸ hcard3) hdisj hunion
          (hc.toIsOddCycle.exists_perfectMatching_erase hyX)
      have htwo' : ContainsTwoEdgesOf (contract G X) {some a', some b', none} := by
        rcases (htwo _ he_trip).exists_adj_of_three hya hyb with hay | hby
        · exact ContainsTwoEdgesOf.of_adj_three (G := contract G X) hab ⟨y, hyX, hay⟩
            (Option.some_ne_none b')
        · have hset : ({some b', some a', none} : Set (Option {w : V // w ∉ X})) =
              {some a', some b', none} := by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [← hset]
          exact ContainsTwoEdgesOf.of_adj_three (G := contract G X) hab.symm ⟨y, hyX, hby⟩
            (Option.some_ne_none a')
      have he' : ({some a', some b', none} : Set (Option {w : V // w ∉ X})) ∈
          E(contractHypergraph G H X) := by
        rw [contractHypergraph_def]; exact Or.inr ⟨a', b', hne_a'b', rfl, hcov_pair, htwo'⟩
      exact mk_mem_threeShadow_iff.mpr ⟨fun h ↦ hne_a'b' (Option.some.inj h), _, he',
        (contractHypergraph_isUniform hu X _ he').2, by simp [a'], by simp [b']⟩
    · let S : Set {w : V // w ∉ X} := {a', b', ⟨y, hyX⟩}
      have hval_img : Subtype.val '' S = {a, b, y} := by
        ext z; simp only [Set.mem_image, S, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨by rintro ⟨w, (rfl | rfl | rfl), rfl⟩ <;> simp [a', b'],
          fun h ↦ by rcases h with rfl | rfl | hzy
                     · exact ⟨a', Or.inl rfl, rfl⟩
                     · exact ⟨b', Or.inr (Or.inl rfl), rfl⟩
                     · exact ⟨⟨y, hyX⟩, Or.inr (Or.inr rfl), hzy.symm⟩⟩
      have he' : Option.some '' S ∈ E(contractHypergraph G H X) := by
        rw [contractHypergraph_def]; exact Or.inl ⟨S, rfl, hval_img.symm ▸ he_trip⟩
      exact mk_mem_threeShadow_iff.mpr ⟨fun h ↦ hne_a'b' (Option.some.inj h), Option.some '' S,
        he', (contractHypergraph_isUniform hu X _ he').2, ⟨a', Or.inl rfl, rfl⟩,
        ⟨b', Or.inr (Or.inl rfl), rfl⟩⟩

/-- Matching subtraction helper (`3_cover.tex`, lines 479 & 488). -/
private lemma exists_pm_sdiff_of_nested_stay [DecidableEq V] [Fintype V]
    {Gbar : SimpleGraph V} {Kbar S : Finset V} {X : Set V} {v₀ : V}
    (hKS : Kbar ⊆ S) (hXKbar : X ⊆ (Kbar : Set V)) (hv₀ : v₀ ∈ Kbar)
    {m : V → Option V} (hm : Gbar.IsMatchOn Finset.univ m)
    (hstay_K : ∀ y ∈ Kbar.erase v₀, ∃ z ∈ Kbar.erase v₀, m y = some z)
    (hstay_S : ∀ y ∈ S.erase v₀, ∃ z ∈ S.erase v₀, m y = some z)
    (hpm_Kbar : ∃ M : (Gbar.induce ((Kbar : Set V) \ X)).Subgraph, M.IsPerfectMatching) :
    ∃ M : (Gbar.induce ((S : Set V) \ X)).Subgraph, M.IsPerfectMatching := by
  classical
  have hstay_diff : ∀ y ∈ S \ Kbar, ∃ z ∈ S \ Kbar, m y = some z := by
    intro y hy; obtain ⟨hyS, hyK⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨z, hzSe, hmyz⟩ := hstay_S y (Finset.mem_erase.mpr ⟨fun h ↦ hyK (h ▸ hv₀), hyS⟩)
    obtain ⟨hzv₀, hzS⟩ := Finset.mem_erase.mp hzSe
    have hzK : z ∉ Kbar := fun hzK ↦ by
      obtain ⟨w, hwKe, hmzw⟩ := hstay_K z (Finset.mem_erase.mpr ⟨hzv₀, hzK⟩)
      exact hyK (Option.some.inj ((hm.2 y z hmyz).symm.trans hmzw) ▸ (Finset.mem_erase.mp hwKe).2)
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hzS, hzK⟩, hmyz⟩
  let mD : V → Option V := fun y ↦ if y ∈ S \ Kbar then m y else none
  have hmD : Gbar.IsMatchOn (S \ Kbar) mD := by
    refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩ <;> by_cases ha : a ∈ S \ Kbar
    · dsimp only [mD] at hab; rw [ite_eq_left_iff.mpr (fun h ↦ (h ha).elim)] at hab
      obtain ⟨z, hz, hmaz⟩ := hstay_diff a ha
      have hbz : b = z := Option.some.inj (hab.symm.trans hmaz); subst hbz
      exact ⟨ha, hz, (hm.1 a b hab).2.2⟩
    · dsimp only [mD] at hab; rw [ite_eq_right_iff.mpr (fun h ↦ (ha h).elim)] at hab; cases hab
    · dsimp only [mD] at hab ⊢; rw [ite_eq_left_iff.mpr (fun h ↦ (h ha).elim)] at hab
      obtain ⟨z, hz, hmaz⟩ := hstay_diff a ha
      have hbz : b = z := Option.some.inj (hab.symm.trans hmaz); subst hbz
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]; exact hm.2 a b hab
    · dsimp only [mD] at hab; rw [ite_eq_right_iff.mpr (fun h ↦ (ha h).elim)] at hab; cases hab
  have hmD_card : matchedOn (S \ Kbar) mD = (S \ Kbar).card := by
    rw [matchedOn_def]; congr 1; ext y; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hy; obtain ⟨z, _, hmyz⟩ := hstay_diff y hy
    dsimp only [mD]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hy).elim), hmyz]; rfl
  have hdisj : Disjoint (((S \ Kbar : Finset V) : Set V)) ((Kbar : Set V) \ X) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp (Finset.mem_coe.mp h1)).2 h2.1
  have hunion : (((S \ Kbar : Finset V) : Set V)) ∪ ((Kbar : Set V) \ X) = (S : Set V) \ X := by
    ext y; simp only [Set.mem_union, Finset.mem_coe, Finset.mem_sdiff, Set.mem_sdiff]
    exact ⟨(by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
               · exact ⟨h1, fun hx ↦ h2 (hXKbar hx)⟩
               · exact ⟨hKS h1, h2⟩),
      fun ⟨h1, h2⟩ ↦ by_cases (fun hk : y ∈ Kbar ↦ Or.inr ⟨hk, h2⟩) fun hk ↦ Or.inl ⟨h1, hk⟩⟩
  exact exists_pm_induce_congr hunion (exists_pm_union_of_disjoint hdisj
    ((exists_isPerfectMatching_iff_exists_isMatchOn Gbar (S \ Kbar)).mpr ⟨mD, hmD, hmD_card⟩)
    hpm_Kbar)

/-- Contracting an induced odd cycle inside one part of an odd-cycle factor-critical partition
preserves factor-criticality (`3_cover.tex`, line 459). -/
private lemma isFactorCritical_contract_of_part {G : SimpleGraph V} {k : ℕ}
    {U : Fin (2 * k + 1) → Set V} (hU : IsOddCyclePartition G k U)
    {i₀ : Fin (2 * k + 1)} {m : ℕ} {c₀ : Fin (2 * m + 3) → U i₀}
    (hcfc₀ : (contract (G.induce (U i₀)) (Set.range c₀)).IsFactorCritical) :
    (contract G (Set.range (fun r ↦ (c₀ r).1))).IsFactorCritical := by
  classical
  let X : Set V := Set.range (fun r ↦ (c₀ r).1)
  have hX_sub : X ⊆ U i₀ := by rintro _ ⟨r, rfl⟩; exact (c₀ r).2
  have hX_mem_iff : ∀ u : U i₀, u.1 ∈ X ↔ u ∈ Set.range c₀ := fun u ↦
    ⟨fun ⟨r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩, fun ⟨r, hr⟩ ↦ ⟨r, congrArg Subtype.val hr⟩⟩
  obtain ⟨hk, hdisj, hunion, hne, hfcU, hadjU⟩ := (isOddCyclePartition_iff G k U).mp hU
  let U' : Fin (2 * k + 1) → Set (Option {w : V // w ∉ X}) := fun j ↦ contractVert X '' U j
  have hnone_i₀ : (none : Option {w : V // w ∉ X}) ∈ U' i₀ :=
    ⟨(c₀ 0).1, (c₀ 0).2, contractVert_of_mem ⟨0, rfl⟩⟩
  have hdisj_X : ∀ j, j ≠ i₀ → ∀ v ∈ U j, v ∉ X := fun j hj v hv hvX ↦
    Set.disjoint_left.mp (hdisj j i₀ hj) hv (hX_sub hvX)
  have hmem_U'_iff : ∀ (j : Fin (2 * k + 1)) (v : V), contractVert X v ∈ U' j ↔ v ∈ U j := by
    intro j v; refine ⟨?_, fun hv ↦ ⟨v, hv, rfl⟩⟩
    rintro ⟨w, hwj, hwv⟩
    by_cases hvX : v ∈ X
    · have hwX : w ∈ X := contractVert_eq_none_iff.mp (hwv.trans (contractVert_of_mem hvX))
      have hji₀ : j = i₀ := by by_contra h; exact hdisj_X j h w hwj hwX
      subst j; exact hX_sub hvX
    · have hwX : w ∉ X := fun hwX ↦ by
        rw [contractVert_of_mem hwX, contractVert_of_notMem hvX] at hwv; cases hwv
      rwa [← contractVert_injOn_compl X hwX hvX hwv]
  refine ((isOddCyclePartition_iff (contract G X) k U').mpr ⟨hk, ?_, ?_, fun j ↦ (hne j).image _,
      ?_, ?_⟩).isFactorCritical
  · intro j₁ j₂ hj; rw [Set.disjoint_left]
    rintro _ ⟨v₁, hv₁, rfl⟩ hv₂
    exact Set.disjoint_left.mp (hdisj j₁ j₂ hj) hv₁ ((hmem_U'_iff j₂ v₁).mp hv₂)
  · ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases w with
    | none => exact ⟨i₀, hnone_i₀⟩
    | some u =>
      obtain ⟨j, huj⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ u.1)
      exact ⟨j, u.1, huj, contractVert_of_notMem u.2⟩
  · intro j; by_cases hji₀ : j = i₀
    · subst j
      let iso : contract (G.induce (U i₀)) (Set.range c₀) ≃g (contract G X).induce (U' i₀) :=
        { toEquiv :=
            { toFun := fun z ↦ match z with
                | none => ⟨none, hnone_i₀⟩
                | some u =>
                  have huX : u.1.1 ∉ X := fun h ↦ u.2 ((hX_mem_iff u.1).mp h)
                  ⟨some ⟨u.1.1, huX⟩, ⟨u.1.1, u.1.2, contractVert_of_notMem huX⟩⟩
              invFun := fun z ↦ match z with
                | ⟨none, _⟩ => none
                | ⟨some u, hz⟩ =>
                  have huU : u.1 ∈ U i₀ := (hmem_U'_iff i₀ u.1).mp
                    (by rwa [contractVert_of_notMem u.2])
                  some ⟨⟨u.1, huU⟩, fun h ↦ u.2 ((hX_mem_iff ⟨u.1, huU⟩).mpr h)⟩
              left_inv := fun z ↦ by cases z <;> rfl
              right_inv := fun z ↦ by rcases z with ⟨_ | u, hz⟩ <;> rfl }
          map_rel_iff' := by
            rintro (_ | u) (_ | w)
            · exact Iff.rfl
            · exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hX_sub hv⟩, (hX_mem_iff _).mp hv, h⟩,
                fun ⟨v, hv, h⟩ ↦ ⟨v.1, (hX_mem_iff v).mpr hv, h⟩⟩
            · exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hX_sub hv⟩, (hX_mem_iff _).mp hv, h⟩,
                fun ⟨v, hv, h⟩ ↦ ⟨v.1, (hX_mem_iff v).mpr hv, h⟩⟩
            · exact Iff.rfl }
      exact (_root_.SimpleGraph.Iso.isFactorCritical_iff iso).mp hcfc₀
    · have hnone_not : (none : Option {w : V // w ∉ X}) ∉ U' j := fun hz ↦
        hdisj_X j hji₀ (c₀ 0).1
          ((hmem_U'_iff j (c₀ 0).1).mp ((contractVert_of_mem (X := X) ⟨0, rfl⟩).symm ▸ hz)) ⟨0, rfl⟩
      let iso : G.induce (U j) ≃g (contract G X).induce (U' j) :=
        { toEquiv :=
            { toFun := fun u ↦ ⟨some ⟨u.1, hdisj_X j hji₀ u.1 u.2⟩,
                ⟨u.1, u.2, contractVert_of_notMem (hdisj_X j hji₀ u.1 u.2)⟩⟩
              invFun := fun z ↦ match z with
                | ⟨none, hz⟩ => (hnone_not hz).elim
                | ⟨some u, hz⟩ =>
                  ⟨u.1, (hmem_U'_iff j u.1).mp (by rwa [contractVert_of_notMem u.2])⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun ⟨w, hz⟩ ↦ match w, hz with
                | none, hz => (hnone_not hz).elim
                | some _, _ => rfl }
          map_rel_iff' := Iff.rfl }
      exact (_root_.SimpleGraph.Iso.isFactorCritical_iff iso).mp (hfcU j)
  · intro j₁ j₂ hj; rw [← hadjU j₁ j₂ hj]
    refine ⟨fun ⟨w₁, hw₁, w₂, hw₂, hadj'⟩ ↦ ?_, fun ⟨a, ha, b, hb, hab⟩ ↦ ?_⟩
    · obtain ⟨a, b, hab, rfl, rfl⟩ := contract_adj_imp_exists_contractVert G X hadj'
      exact ⟨a, (hmem_U'_iff j₁ a).mp hw₁, b, (hmem_U'_iff j₂ b).mp hw₂, hab⟩
    · have hne' : contractVert X a ≠ contractVert X b := fun heq ↦
        Set.disjoint_left.mp (hdisj j₁ j₂ hj) ha ((hmem_U'_iff j₂ a).mp (heq ▸ ⟨b, hb, rfl⟩))
      exact ⟨contractVert X a, ⟨a, ha, rfl⟩, contractVert X b, ⟨b, hb, rfl⟩,
        contract_adj_of_adj X hab hne'⟩

end PrivateHelpers

section MainLemma

/-- Lemma 3.10 (`\label{lem:G!H}`, `3_cover.tex`, lines 336–344 and 388–492):
Let `|V| > 1`, let `(G, lt)` be a factor-critical edge-ordered graph on `V`, and let `H` be a
`3`-uniform hypergraph on `V` such that every edge of `H` contains at least two edges of `G`.
If there exists `x : V` such that every edge of `G` satisfies `(α)`, `(β)`, or `(γ)`, then
`Set.univ : Set V` is `G!H` coverable. -/
theorem exists_ghCoverable_of_edgeOrder.{u} {V : Type u} [Fintype V]
    (hcard : 1 < Fintype.card V)
    {G : SimpleGraph V} (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt]
    (hfc : G.IsFactorCritical) {H : Hypergraph V} (hu : H.IsUniform 3)
    (htwo : ∀ e ∈ E(H), ContainsTwoEdgesOf G e)
    (x : V) (hcond : ∀ p : G.edgeSet, EdgeOrderCondition G lt H x p) :
    IsGHCoverable G H Set.univ := by
  suffices hind : ∀ (n : ℕ) {W : Type u} [Fintype W], Fintype.card W = n → 1 < Fintype.card W →
      ∀ {G : SimpleGraph W} (lt : G.edgeSet → G.edgeSet → Prop) [IsStrictTotalOrder G.edgeSet lt],
        G.IsFactorCritical → ∀ {H : Hypergraph W}, H.IsUniform 3 →
        (∀ e ∈ E(H), ContainsTwoEdgesOf G e) →
        ∀ x : W, (∀ p : G.edgeSet, EdgeOrderCondition G lt H x p) →
        IsGHCoverable G H Set.univ from
    hind (Fintype.card V) rfl hcard lt hfc hu htwo x hcond
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ hn hcard G lt _ hfc H hu htwo x hcond
    classical
    obtain ⟨k, U₀, hU₀⟩ := IsFactorCritical.exists_isOddCyclePartition hfc
      (by rwa [Nat.card_eq_fintype_card])
    obtain ⟨i_x, hx_Ui⟩ := Set.mem_iUnion.mp
      (((isOddCyclePartition_iff G k U₀).mp hU₀).2.2.1.symm ▸ Set.mem_univ x)
    let U : Fin (2 * k + 1) → Set W := fun s ↦ U₀ (i_x + s)
    have hU : IsOddCyclePartition G k U := IsOddCyclePartition.shift hU₀ i_x
    have hx0 : x ∈ U 0 := by simpa [U] using hx_Ui
    by_cases hspec : (∀ p : G.edgeSet, x ∈ p.1 ∨ p.1 ∈ threeShadow H) ∧
        ∀ i : Fin (2 * k + 1), i ≠ 0 → (U i).ncard = 1
    · exact ghCoverable_special_case htwo hU hx0 hspec.1 hspec.2
    · -- Common contraction framework (`3_cover.tex`, lines 413–456)
      by_contra hnot_cov
      suffices hcycle : ∃ (m : ℕ) (c : Fin (2 * m + 3) → W),
          IsInducedOddCycle G m c ∧ x ∉ Set.range c ∧
          (∀ r : Fin (2 * m + 3), s(c r, c (r + 1)) ∈ threeShadow H) ∧
          (contract G (Set.range c)).IsFactorCritical ∧
          ∀ p' : (contract G (Set.range c)).edgeSet,
            let p := firstPreimageEdge G lt (Set.range c) p'
            x ∉ p.1 → p.1 ∉ threeShadow H →
            (∀ a b, p.1 = s(a, b) → a ∉ Set.range c ∧ b ∉ Set.range c) →
            EdgeOrderCondition (contract G (Set.range c)) (inducedEdgeOrder G lt (Set.range c))
              (contractHypergraph G H (Set.range c)) (contractVert (Set.range c) x) p' by
        obtain ⟨m, c, hc, hnoxo, hosh, hcfc, hgamma'⟩ := hcycle
        let X := Set.range c; let W' := Option {w : W // w ∉ X}
        let G' := contract G X; let H' := contractHypergraph G H X
        let x' : W' := contractVert X x; let lt' := inducedEdgeOrder G lt X
        have hcard'_gt1 : 1 < Fintype.card W' := Fintype.one_lt_card_iff.mpr
          ⟨none, x', by rw [show x' = some ⟨x, hnoxo⟩ from contractVert_of_notMem hnoxo]
                        exact (Option.some_ne_none _).symm⟩
        have hcard'_lt : Fintype.card W' < n := by
          have hlt := natCard_contract_verts_lt (V := W) (X := X) (by
            change 2 ≤ (Set.range c).ncard; have := hc.toIsOddCycle.three_le_ncard; omega)
          rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hn] at hlt
        have hcond' : ∀ p' : G'.edgeSet, EdgeOrderCondition G' lt' H' x' p' := by
          intro p'
          let p := firstPreimageEdge G lt X p'
          have hmap := (firstPreimageEdge_spec G lt X p').1
          have ⟨a, b, hp_eq⟩ : ∃ a b : W, p.1 = s(a, b) := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) p.1
          have hab : G.Adj a b := G.mem_edgeSet.mp (hp_eq ▸ p.2)
          have hp'_eq : p'.1 = s(contractVert X a, contractVert X b) := by
            rw [← hmap, hp_eq, Sym2.map_mk]
          have hne_ab' : contractVert X a ≠ contractVert X b :=
            G'.ne_of_adj (G'.mem_edgeSet.mp (hp'_eq ▸ p'.2))
          by_cases hxp : x ∈ p.1
          · rw [edgeOrderCondition_iff]; left; rw [hp'_eq, Sym2.mem_iff]
            rw [hp_eq, Sym2.mem_iff] at hxp
            rcases hxp with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
          · by_cases hshad_p : p.1 ∈ threeShadow H
            · rw [edgeOrderCondition_iff]; right; left; rw [hp'_eq]
              exact mem_threeShadow_contract_of_mem_threeShadow hu hfc htwo hnot_cov hc hosh hcfc
                hab (hp_eq ▸ hshad_p) hne_ab'
            · by_cases haX : a ∈ X
              · have hbX : b ∉ X := fun hbX ↦
                  hne_ab' ((contractVert_of_mem haX).trans (contractVert_of_mem hbX).symm)
                rw [edgeOrderCondition_iff]; right; left
                rw [hp'_eq, contractVert_of_mem haX, contractVert_of_notMem hbX, Sym2.eq_swap]
                exact mem_threeShadow_contract_of_crossing hu hfc htwo hnot_cov hc hosh hcfc
                  hab.symm hbX haX
              · by_cases hbX : b ∈ X
                · rw [edgeOrderCondition_iff]; right; left
                  rw [hp'_eq, contractVert_of_notMem haX, contractVert_of_mem hbX]
                  exact mem_threeShadow_contract_of_crossing hu hfc htwo hnot_cov hc hosh hcfc
                    hab haX hbX
                · exact hgamma' p' hxp hshad_p fun u w hpuw ↦ by
                    rcases Sym2.eq_iff.mp (hp_eq.symm.trans hpuw) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                      exact ⟨by assumption, by assumption⟩
        exact hnot_cov (isGHCoverable_of_contractHypergraph hc
          (@ih (Fintype.card W') hcard'_lt W' _ rfl hcard'_gt1 G' lt'
            (isStrictTotalOrder_inducedEdgeOrder G lt X) hcfc H'
            (contractHypergraph_isUniform hu X) (contractHypergraph_containsTwoEdges htwo X)
            x' hcond'))
      by_cases hαβ : ∀ p : G.edgeSet, x ∈ p.1 ∨ p.1 ∈ threeShadow H
      · -- Possibility 1 (`3_cover.tex`, lines 457–459)
        have hnsing : ¬ ∀ i : Fin (2 * k + 1), i ≠ 0 → (U i).ncard = 1 := fun hs ↦ hspec ⟨hαβ, hs⟩
        push Not at hnsing
        obtain ⟨i₀, hi₀0, hncard_ne⟩ := hnsing
        obtain ⟨_, hdisjU, _, hneU, hfcU, _⟩ := (isOddCyclePartition_iff G k U).mp hU
        have hncard_pos : 0 < (U i₀).ncard := (Set.ncard_pos (Set.toFinite _)).mpr (hneU i₀)
        obtain ⟨m, c₀, hc₀, hcfc₀⟩ := IsFactorCritical.exists_isInducedOddCycle_contract (hfcU i₀)
          (by rw [Nat.card_coe_set_eq]; omega)
        let c : Fin (2 * m + 3) → W := fun r ↦ (c₀ r).1
        have hc : IsInducedOddCycle G m c := by
          obtain ⟨h1, h2⟩ := (isInducedOddCycle_iff _ m c₀).mp hc₀
          exact (isInducedOddCycle_iff G m c).mpr
            ⟨(isOddCycle_iff G m c).mpr ⟨fun _ _ h ↦ h1.injective (Subtype.ext h), h1.adj_succ⟩, h2⟩
        have hnoxo : x ∉ Set.range c := fun ⟨r, hr⟩ ↦
          Set.disjoint_left.mp (hdisjU 0 i₀ hi₀0.symm) hx0 (hr ▸ (c₀ r).2)
        refine ⟨m, c, hc, hnoxo,
          fun r ↦ (hαβ ⟨s(c r, c (r + 1)), hc.toIsOddCycle.adj_succ r⟩).resolve_left
            fun hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact hnoxo ⟨_, rfl⟩,
          isFactorCritical_contract_of_part hU hcfc₀, fun p' hxp hsp _ ↦
            ((hαβ _).elim hxp hsp).elim⟩
      · -- Possibility 2 (`3_cover.tex`, lines 461–492)
        push Not at hαβ
        let S_γ : Finset G.edgeSet :=
          Finset.univ.filter fun p : G.edgeSet ↦ x ∉ p.1 ∧ p.1 ∉ threeShadow H
        obtain ⟨ebar, hebar_mem, hebar_min⟩ := exists_min_of_isStrictTotalOrder lt S_γ (by
          obtain ⟨p₀, hp₀x, hp₀s⟩ := hαβ
          exact ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀x, hp₀s⟩⟩)
        obtain ⟨hebar_x, hebar_s⟩ := (Finset.mem_filter.mp hebar_mem).2
        have hebar_lt_αβ : ∀ q : G.edgeSet, lt q ebar → x ∈ q.1 ∨ q.1 ∈ threeShadow H := by
          intro q hlt; by_contra hq; push Not at hq
          exact irrefl_of lt q (trans_of lt hlt (hebar_min q
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1, hq.2⟩)
            fun h ↦ irrefl_of lt ebar (h ▸ hlt)))
        let Gbar := precedingSubgraph G lt ebar
        obtain ⟨hAbar_eq, _, Kbar, hKbar, hKbar_card, hx_not_Kbar, _, _, _, _, _⟩ :=
          (((edgeOrderCondition_iff G lt H x ebar).mp (hcond ebar)).resolve_left
            hebar_x).resolve_left hebar_s
        have hW_ne : Nonempty W := ⟨x⟩
        have hW_odd : Odd (Fintype.card W) := IsFactorCritical.odd_card hfc
        obtain ⟨m₀, cbar₀, hcbar₀, hcfc_bar₀⟩ := IsFactorCritical.exists_isInducedOddCycle_contract
          (gallaiEdmonds_comp_isFactorCritical hKbar)
          (by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; omega)
        let cbar : Fin (2 * m₀ + 3) → W := fun r ↦ (cbar₀ r).1
        have hcbar : IsOddCycle Gbar m₀ cbar := (isOddCycle_iff Gbar m₀ cbar).mpr
          ⟨fun _ _ h ↦ hcbar₀.toIsOddCycle.injective (Subtype.ext h), hcbar₀.toIsOddCycle.adj_succ⟩
        have hsub_cbar_K : Set.range cbar ⊆ (Kbar : Set W) := by
          rintro _ ⟨r, rfl⟩; exact (cbar₀ r).2
        have hpm_Kbar_cbar : ∃ M : (Gbar.induce ((Kbar : Set W) \ Set.range cbar)).Subgraph,
            M.IsPerfectMatching :=
          exists_pm_of_bij
            (fun z ↦ ⟨z.1.1, z.1.2, fun ⟨r, hr⟩ ↦ z.2 ⟨r, Subtype.ext hr⟩⟩)
            (fun z ↦ ⟨⟨z.1, z.2.1⟩, fun ⟨r, hr⟩ ↦ z.2.2 ⟨r, congrArg Subtype.val hr⟩⟩)
            (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl)
            ((exists_isPerfectMatching_iff_of_iso
              (contractDeleteNoneIso (Gbar.induce (Kbar : Set W)) (Set.range cbar₀))).mp
              (hcfc_bar₀ none))
        obtain ⟨m, c, hc, hsub_c_cbar, _, hpm_short⟩ :=
          exists_oddShortening_subgraph (precedingSubgraph_le G lt ebar) hcbar
        let X : Set W := Set.range c
        have hX_sub_K : X ⊆ (Kbar : Set W) := hsub_c_cbar.trans hsub_cbar_K
        have hX_ne : X.Nonempty := ⟨c 0, 0, rfl⟩
        have hnoxo : x ∉ X := fun hxX ↦ hx_not_Kbar (hX_sub_K hxX)
        have hosh : ∀ r : Fin (2 * m + 3), s(c r, c (r + 1)) ∈ threeShadow H := by
          intro r
          let q : G.edgeSet := ⟨s(c r, c (r + 1)), hc.toIsOddCycle.adj_succ r⟩
          have hxq : x ∉ q.1 := fun hx ↦ by
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact hnoxo ⟨_, rfl⟩
          by_cases hlt : lt q ebar
          · exact (hebar_lt_αβ q hlt).resolve_left hxq
          · have hebar_le_q : lt ebar q ∨ ebar = q :=
              (trichotomous_of lt q ebar).elim (fun h ↦ (hlt h).elim)
                fun h ↦ h.elim (fun h ↦ Or.inr h.symm) Or.inl
            obtain ⟨K_q, hK_q, hKbar_sub⟩ := gallaiEdmondsComp_subset_of_le
              (precedingSubgraph_mono hebar_le_q) hW_odd hKbar hAbar_eq
            obtain ⟨_, _, hdisj_q, _⟩ :=
              (precedingSubgraph G lt q).gallaiEdmondsComps_props Finset.univ
            rcases (edgeOrderCondition_iff G lt H x q).mp (hcond q) with
              hx_in | hshad | ⟨_, _, J, hJ, _, _, u, w, hquw, huJ, hwJ⟩
            · exact (hxq hx_in).elim
            · exact hshad
            · exfalso
              have hend : ∀ z ∈ s(c r, c (r + 1)), z ∈ K_q := fun z hz ↦ by
                rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact hKbar_sub (hX_sub_K ⟨_, rfl⟩)
              have huK : u ∈ K_q :=
                hend u (by change u ∈ q.1; rw [hquw]; exact Sym2.mem_mk_left u w)
              have hwK : w ∈ K_q :=
                hend w (by change w ∈ q.1; rw [hquw]; exact Sym2.mem_mk_right u w)
              have hJK : J = K_q := by
                by_contra hne; exact Finset.disjoint_left.mp (hdisj_q hJ hK_q hne) huJ huK
              exact hwJ (hJK ▸ hwK)
        have hpm_Kbar : ∃ M : (Gbar.induce ((Kbar : Set W) \ X)).Subgraph,
            M.IsPerfectMatching := by
          have hunion : ((Kbar : Set W) \ Set.range cbar) ∪ (Set.range cbar \ X) =
              (Kbar : Set W) \ X := by
            ext w; simp only [Set.mem_union, Set.mem_sdiff]
            exact ⟨(by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                       · exact ⟨h1, fun hx ↦ h2 (hsub_c_cbar hx)⟩
                       · exact ⟨hsub_cbar_K h1, h2⟩),
              fun ⟨h1, h2⟩ ↦ by_cases (fun hc : w ∈ Set.range cbar ↦ Or.inr ⟨hc, h2⟩)
                fun hc ↦ Or.inl ⟨h1, hc⟩⟩
          exact exists_pm_induce_congr hunion (exists_pm_union_of_disjoint
            (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1) hpm_Kbar_cbar hpm_short)
        let v₀ : W := c 0; have hv₀Kbar : v₀ ∈ Kbar := hX_sub_K ⟨0, rfl⟩
        obtain ⟨m_bar, hm_bar, hm_bar_card, hm_bar_v₀⟩ :=
          exists_maxMatch_avoiding_of_card_A_add_one Gbar hKbar hAbar_eq hv₀Kbar
        have hm_sup_max : ∀ {G_sup : SimpleGraph W}, Gbar ≤ G_sup →
            G_sup.IsMatchOn Finset.univ m_bar ∧
              matchedOn Finset.univ m_bar = G_sup.maxMatchedOn Finset.univ := by
          intro G_sup hle
          have hm_sup : G_sup.IsMatchOn Finset.univ m_bar :=
            ⟨fun a b hab ↦ ⟨(hm_bar.1 a b hab).1, (hm_bar.1 a b hab).2.1,
              hle (hm_bar.1 a b hab).2.2⟩, hm_bar.2⟩
          have hle_u := G_sup.maxMatchedOn_le_card Finset.univ; rw [Finset.card_univ] at hle_u
          have hge := _root_.SimpleGraph.matchedOn_le_maxMatchedOn hm_sup
          obtain ⟨r, hr⟩ := hW_odd; obtain ⟨s, hs⟩ := G_sup.even_maxMatchedOn Finset.univ
          exact ⟨hm_sup, by omega⟩
        have hstay_Kbar : ∀ y ∈ Kbar.erase v₀, ∃ z ∈ Kbar.erase v₀, m_bar y = some z :=
          (gallaiEdmonds_maxMatch_restrict_comp_of_out hKbar hv₀Kbar hm_bar
            (hm_sup_max le_rfl).2 (Or.inl hm_bar_v₀)).2.2
        have hstay_univ : ∀ y ∈ (Finset.univ : Finset W).erase v₀,
            ∃ z ∈ (Finset.univ : Finset W).erase v₀, m_bar y = some z := by
          intro y hy; obtain ⟨hyv₀, _⟩ := Finset.mem_erase.mp hy
          cases hmy : m_bar y with
          | none =>
            exfalso
            have hsub : ({v₀, y} : Finset W) ⊆ Finset.univ.filter fun w ↦ m_bar w = none :=
              fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hm_bar_v₀) fun h ↦
                  (Finset.mem_singleton.mp h) ▸ hmy⟩
            have hle2 := Finset.card_le_card hsub; rw [Finset.card_pair hyv₀.symm] at hle2
            have hadd := matchedOn_add_unmatchedOn (Finset.univ : Finset W) m_bar
            rw [Finset.card_univ, unmatchedOn_def] at hadd; omega
          | some z =>
            have hzv₀ : z ≠ v₀ := fun h ↦ by
              have hmv := hm_bar.2 y v₀ (h ▸ hmy); rw [hm_bar_v₀] at hmv; cases hmv
            exact ⟨z, Finset.mem_erase.mpr ⟨hzv₀, Finset.mem_univ z⟩, rfl⟩
        have hcfc : (contract G X).IsFactorCritical :=
          IsFactorCritical.contract_of_hasPerfectMatching hfc
            (exists_pm_induce_mono (precedingSubgraph_le G lt ebar) Xᶜ
              (exists_pm_induce_congr (by ext w; simp)
                (exists_pm_sdiff_of_nested_stay (Finset.subset_univ Kbar) hX_sub_K hv₀Kbar
                  hm_bar hstay_Kbar hstay_univ hpm_Kbar)))
        refine ⟨m, c, hc, hnoxo, hosh, hcfc, fun p' hxp hshad_p hdisj_p ↦ ?_⟩
        let W' := Option {w : W // w ∉ X}; let p := firstPreimageEdge G lt X p'
        have hmap := (firstPreimageEdge_spec G lt X p').1
        rw [edgeOrderCondition_iff]; right; right
        have hp_Sγ : p ∈ S_γ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp, hshad_p⟩
        let G_p := precedingSubgraph G lt p
        have hbar_le_p : Gbar ≤ G_p := precedingSubgraph_mono (by_cases
          (fun h : p = ebar ↦ Or.inr h.symm) fun h ↦ Or.inl (hebar_min p hp_Sγ h))
        obtain ⟨K, hK, hKbar_sub⟩ :=
          gallaiEdmondsComp_subset_of_le hbar_le_p hW_odd hKbar hAbar_eq
        have hXK : X ⊆ (K : Set W) := fun w hw ↦ hKbar_sub (hX_sub_K hw)
        have hstay_K : ∀ y ∈ K.erase v₀, ∃ z ∈ K.erase v₀, m_bar y = some z :=
          (gallaiEdmonds_maxMatch_restrict_comp_of_out hK (hKbar_sub hv₀Kbar)
            (hm_sup_max hbar_le_p).1 (hm_sup_max hbar_le_p).2 (Or.inl hm_bar_v₀)).2.2
        obtain ⟨hA'_eq, hComps'_eq⟩ := gallaiEdmonds_contract_comp G_p hK hXK hX_ne
          (exists_pm_induce_mono hbar_le_p _ (exists_pm_sdiff_of_nested_stay hKbar_sub hX_sub_K
            hv₀Kbar hm_bar hstay_Kbar hstay_K hpm_Kbar))
        obtain ⟨hAp_eq, hAp_pos, J, hJ, hJ_card, hx_not_J, u, w, hpuw, huJ, hwJ⟩ :=
          (((edgeOrderCondition_iff G lt H x p).mp (hcond p)).resolve_left hxp).resolve_left hshad_p
        obtain ⟨hCbasic, _, hCdisj, _⟩ := G_p.gallaiEdmondsComps_props Finset.univ
        have hA_disj_X : ∀ z ∈ G_p.gallaiEdmondsA Finset.univ, z ∉ X := fun z hz hzX ↦
          Finset.disjoint_left.mp (G_p.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
            ((hCbasic K hK).2.1 (hXK hzX)) hz
        have hL_disj_X : ∀ L ∈ (G_p.gallaiEdmondsComps Finset.univ).erase K,
            ∀ z ∈ L, z ∉ X := fun L hL z hzL hzX ↦
          Finset.disjoint_left.mp
            (hCdisj (Finset.mem_erase.mp hL).2 hK (Finset.mem_erase.mp hL).1) hzL (hXK hzX)
        let K' : Finset W' := insert none ((K.filter (· ∉ X)).image (contractVert X))
        have hA'_card : ((contract G_p X).gallaiEdmondsA Finset.univ).card =
            (G_p.gallaiEdmondsA Finset.univ).card :=
          hA'_eq ▸ Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ h ↦
            contractVert_injOn_compl X (hA_disj_X z₁ hz₁) (hA_disj_X z₂ hz₂) h
        have hComps'_card : ((contract G_p X).gallaiEdmondsComps Finset.univ).card =
            (G_p.gallaiEdmondsComps Finset.univ).card := by
          rw [hComps'_eq]
          have hnot_mem : K' ∉ ((G_p.gallaiEdmondsComps Finset.univ).erase K).image
              (fun L ↦ L.image (contractVert X)) := fun h ↦ by
            obtain ⟨L, hL, hLeq⟩ := Finset.mem_image.mp h
            obtain ⟨z, hzL, hznone⟩ := Finset.mem_image.mp
              (show (none : W') ∈ L.image (contractVert X) from hLeq ▸ Finset.mem_insert_self _ _)
            exact hL_disj_X L hL z hzL (contractVert_eq_none_iff.mp hznone)
          have hinj_L : Set.InjOn (fun L : Finset W ↦ L.image (contractVert X))
              (((G_p.gallaiEdmondsComps Finset.univ).erase K : Finset (Finset W)) :
                Set (Finset W)) := fun L₁ hL₁ L₂ hL₂ hLeq ↦ by
            obtain ⟨⟨z₁, hz₁⟩, _, _⟩ :=
              hCbasic L₁ (Finset.mem_erase.mp (Finset.mem_coe.mp hL₁)).2
            obtain ⟨z₂, hz₂, hz12⟩ := Finset.mem_image.mp (by
              have hmem : contractVert X z₁ ∈ L₁.image (contractVert X) :=
                Finset.mem_image_of_mem _ hz₁
              exact (show L₁.image (contractVert X) = L₂.image (contractVert X) from hLeq) ▸ hmem)
            have hz_eq := contractVert_injOn_compl X (hL_disj_X L₁ (Finset.mem_coe.mp hL₁) z₁ hz₁)
              (hL_disj_X L₂ (Finset.mem_coe.mp hL₂) z₂ hz₂) hz12.symm
            subst hz_eq; by_contra hne
            exact Finset.disjoint_left.mp
              (hCdisj (Finset.mem_erase.mp (Finset.mem_coe.mp hL₁)).2
                (Finset.mem_erase.mp (Finset.mem_coe.mp hL₂)).2 hne) hz₁ hz₂
          rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injOn hinj_L,
            Finset.card_erase_of_mem hK]
          have hpos := Finset.card_pos.mpr ⟨K, hK⟩; omega
        obtain ⟨huX, hwX⟩ := hdisj_p u w hpuw
        have hp'_uw : p'.1 = s(contractVert X u, contractVert X w) := by
          rw [← hmap, hpuw, Sym2.map_mk]
        rw [precedingSubgraph_inducedEdgeOrder_eq G lt X p']
        refine ⟨by rw [hA'_card, hComps'_card]; exact hAp_eq,
          by rw [hA'_card]; exact hAp_pos, ?_⟩
        by_cases hJK : J = K
        · subst hJK
          have hK'_mem : K' ∈ (contract G_p X).gallaiEdmondsComps Finset.univ :=
            hComps'_eq ▸ Finset.mem_insert_self _ _
          have hu'_mem : contractVert X u ∈ K' :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨huJ, huX⟩))
          have hK'_ge2 : 2 ≤ K'.card := Finset.one_lt_card.mpr
            ⟨none, Finset.mem_insert_self _ _, contractVert X u, hu'_mem,
              by rw [contractVert_of_notMem huX]; exact (Option.some_ne_none _).symm⟩
          have hK'_odd : Odd K'.card := by
            have : Nonempty (K' : Set W') := ⟨⟨none, Finset.mem_insert_self _ _⟩⟩
            have hodd := IsFactorCritical.odd_card (gallaiEdmonds_comp_isFactorCritical hK'_mem)
            rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hodd
          have hnot_K' : ∀ {z : W}, z ∉ J → z ∉ X → contractVert X z ∉ K' := fun hzJ hzX hzK' ↦
            (Finset.mem_insert.mp hzK').elim
              (fun hnone ↦ by rw [contractVert_of_notMem hzX] at hnone; cases hnone)
              fun himg ↦ by
                obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp himg
                exact hzJ (contractVert_injOn_compl X (Finset.mem_filter.mp hy).2 hzX hyz ▸
                  (Finset.mem_filter.mp hy).1)
          exact ⟨K', hK'_mem, by obtain ⟨r, hr⟩ := hK'_odd; omega, hnot_K' hx_not_J hnoxo,
            contractVert X u, contractVert X w, hp'_uw, hu'_mem, hnot_K' hwJ hwX⟩
        · let J' : Finset W' := J.image (contractVert X)
          have hJ_er := Finset.mem_erase.mpr ⟨hJK, hJ⟩
          have hJ'_card : J'.card = J.card :=
            Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ h ↦
              contractVert_injOn_compl X (hL_disj_X J hJ_er z₁ hz₁) (hL_disj_X J hJ_er z₂ hz₂) h
          have hnot_J' : ∀ {z : W}, z ∉ J → z ∉ X → contractVert X z ∉ J' := fun hzJ hzX hzJ' ↦ by
            obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hzJ'
            exact hzJ (contractVert_injOn_compl X (hL_disj_X J hJ_er y hy) hzX hyz ▸ hy)
          exact ⟨J', hComps'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hJ_er),
            by omega, hnot_J' hx_not_J hnoxo, contractVert X u, contractVert X w, hp'_uw,
            Finset.mem_image_of_mem _ huJ, hnot_J' hwJ hwX⟩

end MainLemma

end Papers.arxiv_2606_16921
