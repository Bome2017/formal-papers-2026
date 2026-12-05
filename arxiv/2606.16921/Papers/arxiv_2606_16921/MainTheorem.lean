module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_16921.Coverability
public import Papers.arxiv_2606_16921.GaleShapleyTriples
public import Papers.arxiv_2606_16921.MinimalCounterexample
public import Papers.arxiv_2606_16921.RankThreeReduction

/-!
# Main Theorems: Integrality Gap `3 / 2` for `3`-Set Cover and Stable Edge Sets for Triples

This module discharges Proposition 3.1 by combining the minimal-counterexample
construction (Lemma 3.2, `MinimalCounterexample.lean`) with `G!H`-coverability of factor-critical
edge-ordered graphs (Lemma 3.10, `Coverability.lean`), and deduces all unconditional headline
results of Eli Berger and Ron Holzman, *A sharp bound on the integrality gap in the $3$-set cover
problem* (`arXiv:2606.16921v1`), under standard Lean axioms.

## Main declarations

- **Proposition 3.1**:
  `Papers.arxiv_2606_16921.propCover`,
  `Papers.arxiv_2606_16921.edgeCoverNum_le_half_pred_of_factorCritical`,
  `Papers.arxiv_2606_16921.edgeCoverNum_le_half_pred_of_factorCritical_relaxed`.
- **Theorem 1.2**:
  `Papers.arxiv_2606_16921.three_uniform_edgeCoverNum_le_three_halves_fracWeight`,
  `Papers.arxiv_2606_16921.edgeCoverNum_le_three_halves_fracWeight`,
  `Papers.arxiv_2606_16921.edgeCoverNum_le_three_halves_fracEdgeCoverNum`,
  `Papers.arxiv_2606_16921.edgeCoverNum_div_fracEdgeCoverNum_le_three_halves`.
- **Corollary 1.3**:
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.edgeCoverNum_le_half_of_exact`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.edgeCoverNum_le_half_real_of_exact`.
- **Corollary 1.4**:
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.edgeCoverNum_le_half_of_regular`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.edgeCoverNum_le_half_real_of_regular`.
- **Proposition 4.2**:
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.exists_saturated_support_cover_card_le_half`.
- **Theorem 4.3**:
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.exists_isStableEdgeSet_card_le_half`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.exists_isStableEdgeSet_card_le_half_real`.

## Source correspondence

Corresponds to Section 1, Section 3
(`\label{pro:Cover}` and lines 349–353), and Section 4 of
`3_cover.tex` (`arXiv:2606.16921v1`), under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16921

open scoped Finset _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

/-! ### 1. Proof of Proposition 3.1 from Lemmas 3.2 and 3.10 -/

section PropositionCover

private lemma one_lt_card_of_isPropCoverCounterexample {V : Type*} [Fintype V] {H : Hypergraph V}
    (hce : IsPropCoverCounterexample H) : 1 < Fintype.card V := by
  classical
  have hne : Nonempty V := hce.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  by_contra hle
  have hcard1 : Fintype.card V = 1 := by omega
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨v₀⟩ := hne
  obtain ⟨f, hf_exact, hf_low⟩ := hce.2.2.2.2.1
  have hv₀_cov : vertexCoverWeight H f v₀ = 1 :=
    hf_exact.2 v₀ (hce.1 ▸ Set.mem_univ v₀)
  have hsub_fin : (edgeFinset H).filter (fun e ↦ v₀ ∈ e) ⊆
      (edgeFinset H).filter (fun e ↦ e.ncard = 1 ∨ e.ncard = 2) := by
    intro e he
    obtain ⟨heE, hv₀e⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨heE, Or.inl ?_⟩
    have he_eq : e = {v₀} := by
      ext w
      simp only [Set.mem_singleton_iff]
      exact ⟨fun _ ↦ Subsingleton.elim w v₀, fun hw ↦ hw ▸ hv₀e⟩
    rw [he_eq, Set.ncard_singleton]
  have hsum_le : vertexCoverWeight H f v₀ ≤ lowWeight H f := by
    rw [vertexCoverWeight_def, lowWeight_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_fin
      fun e he _ ↦ hf_exact.1 e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
  linarith

private lemma exists_edge_containing_pair_of_shadow {V : Type*} {H : Hypergraph V}
    {p : Sym2 V} (hp : p ∈ (shadowGraph H).edgeSet) :
    ∃ e ∈ E(H), ∀ v ∈ p, v ∈ e := by
  induction p using Sym2.ind with
  | _ u w =>
    obtain ⟨_, e, heE, _, hu, hw⟩ := (shadowGraph_adj_iff (H := H)).mp hp
    refine ⟨e, heE, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hu
    · exact hw

/-- Proposition 3.1 (`\label{pro:Cover}`, `3_cover.tex`, lines 168–175 and 349–353) in universe
`u`: proved unconditionally by combining Lemma 3.2 and Lemma 3.10. -/
theorem propCover.{u} : PropCoverHolds.{u} := by
  classical
  by_contra hneg
  rw [propCoverHolds_iff] at hneg
  push Not at hneg
  obtain ⟨V₀, hfin₀, H₀, hspan₀, hcov₀, hrank₀, hfc₀, hex₀, hgt₀⟩ := hneg
  have hex_n : ∃ n : ℕ, ∃ (V : Type u) (_ : Finite V) (H : Hypergraph V),
      IsPropCoverCounterexample H ∧ Nat.card V = n :=
    ⟨Nat.card V₀, V₀, hfin₀, H₀, ⟨hspan₀, hcov₀, hrank₀, hfc₀, hex₀, not_le.mpr hgt₀⟩, rfl⟩
  obtain ⟨V, hfin, H, hce, hcardV⟩ := Nat.find_spec hex_n
  have hmin : IsMinimalPropCoverCounterexample H :=
    ⟨hce, fun {W} _ H' hce' ↦ hcardV ▸ Nat.find_min' hex_n ⟨W, inferInstance, H', hce', rfl⟩⟩
  let : Fintype V := Fintype.ofFinite V
  have hcard1 : 1 < Fintype.card V := one_lt_card_of_isPropCoverCounterexample hce
  obtain ⟨x, t, G, ht1, hG0, hGfc, hGstep⟩ := exists_constructible_factorCritical_subgraph hmin
  -- Monotonicity of the sequence `G` and containment in `shadowGraph H`
  have hG_succ : ∀ (k : ℕ) (hk : k + 1 < t),
      G ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ G ⟨k + 1, hk⟩ := by
    intro k hk
    obtain ⟨_, u, w, _, _, heq, _⟩ := hGstep k hk
    rw [heq]
    exact le_sup_left
  have hG_mono : ∀ {a b : ℕ} (ha : a < t) (hb : b < t), a ≤ b → G ⟨a, ha⟩ ≤ G ⟨b, hb⟩ := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
    | succ b ih =>
      by_cases hab' : a = b + 1
      · subst hab'; exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hG_succ b hb)
  have hG_le_shadow : ∀ (k : ℕ) (hk : k < t), G ⟨k, hk⟩ ≤ shadowGraph H := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [hG0]
      exact initialShadowGraph_le_shadowGraph H x
    | succ k ih =>
      intro hk
      obtain ⟨_, u, w, heuw, _, heq, K, _, _, _, hcross⟩ := hGstep k hk
      rw [heq]
      refine sup_le (ih (Nat.lt_of_succ_lt hk)) fun a b hab ↦ ?_
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hab
      have heab : {a, b} ∈ E(H) := by
        rcases Sym2.eq_iff.mp hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact heuw
        · rwa [Set.pair_comm]
      exact (shadowGraph_adj_iff (H := H)).mpr
        ⟨hab.2, {a, b}, heab, Or.inl (Set.ncard_pair hab.2),
          Set.mem_insert a {b}, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩
  let Gtop : SimpleGraph V := G ⟨t - 1, by omega⟩
  -- Birth stage of each edge in `Gtop`
  have hex_stage : ∀ p : Gtop.edgeSet, ∃ k : ℕ, ∃ hk : k < t, p.1 ∈ (G ⟨k, hk⟩).edgeSet :=
    fun p ↦ ⟨t - 1, by omega, p.2⟩
  let stage : Gtop.edgeSet → ℕ := fun p ↦ Nat.find (hex_stage p)
  have hstage_spec : ∀ p : Gtop.edgeSet,
      ∃ hk : stage p < t, p.1 ∈ (G ⟨stage p, hk⟩).edgeSet :=
    fun p ↦ Nat.find_spec (hex_stage p)
  have hstage_lt : ∀ p : Gtop.edgeSet, stage p < t := fun p ↦ (hstage_spec p).1
  have hstage_mem : ∀ p : Gtop.edgeSet, p.1 ∈ (G ⟨stage p, hstage_lt p⟩).edgeSet :=
    fun p ↦ (hstage_spec p).2
  have hstage_le_iff : ∀ (p : Gtop.edgeSet) {k : ℕ} (hk : k < t),
      p.1 ∈ (G ⟨k, hk⟩).edgeSet ↔ stage p ≤ k := by
    intro p k hk
    constructor
    · intro hmem
      exact Nat.find_min' (hex_stage p) ⟨hk, hmem⟩
    · intro hle
      exact SimpleGraph.edgeSet_mono (hG_mono (hstage_lt p) hk hle) (hstage_mem p)
  have hstage_succ_eq : ∀ (p : Gtop.edgeSet) {k : ℕ} (hk : k + 1 < t),
      stage p = k + 1 →
      ∀ {u w : V}, G ⟨k + 1, hk⟩ = G ⟨k, Nat.lt_of_succ_lt hk⟩ ⊔ SimpleGraph.fromEdgeSet {s(u, w)} →
        p.1 = s(u, w) := by
    intro p k hk hst u w heq
    have hmem1 : p.1 ∈ (G ⟨k + 1, hk⟩).edgeSet :=
      (hstage_le_iff p hk).mpr (by omega)
    have hnot0 : p.1 ∉ (G ⟨k, Nat.lt_of_succ_lt hk⟩).edgeSet := by
      intro hmem0
      have hle := (hstage_le_iff p (Nat.lt_of_succ_lt hk)).mp hmem0
      omega
    obtain ⟨p_val, hp_top⟩ := p
    induction p_val using Sym2.ind with
    | _ a b =>
      change (G ⟨k + 1, hk⟩).Adj a b at hmem1
      change ¬ (G ⟨k, Nat.lt_of_succ_lt hk⟩).Adj a b at hnot0
      rw [heq] at hmem1
      rcases hmem1 with hadj0 | hadj1
      · exact (hnot0 hadj0).elim
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hadj1
        exact hadj1.1
  -- Linear edge order `lt` putting `E^{(1)}` first and then `e_1, ..., e_{t-1}` in order
  let eFin : Gtop.edgeSet ≃ Fin (Fintype.card Gtop.edgeSet) := Fintype.equivFin Gtop.edgeSet
  let lt : Gtop.edgeSet → Gtop.edgeSet → Prop := fun p q ↦
    stage p < stage q ∨ (stage p = stage q ∧ (eFin p).1 < (eFin q).1)
  let : IsStrictTotalOrder Gtop.edgeSet lt :=
    { irrefl := fun p h ↦ by
        rcases h with hlt | ⟨_, hlt⟩ <;> omega
      trans := fun a b c h1 h2 ↦ by
        rcases h1 with h1 | ⟨h1e, h1i⟩ <;> rcases h2 with h2 | ⟨h2e, h2i⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨h1e.trans h2e, by omega⟩
      trichotomous := fun a b h1 h2 ↦ by
        by_cases hs1 : stage a < stage b
        · exact (h1 (Or.inl hs1)).elim
        · by_cases hs2 : stage b < stage a
          · exact (h2 (Or.inl hs2)).elim
          · have hseq : stage a = stage b := by omega
            by_cases hi1 : (eFin a).1 < (eFin b).1
            · exact (h1 (Or.inr ⟨hseq, hi1⟩)).elim
            · by_cases hi2 : (eFin b).1 < (eFin a).1
              · exact (h2 (Or.inr ⟨hseq.symm, hi2⟩)).elim
              · exact eFin.injective (Fin.ext (by omega)) }
  have hprec_eq : ∀ (p : Gtop.edgeSet) {k : ℕ} (hk : k + 1 < t),
      stage p = k + 1 → precedingSubgraph Gtop lt p = G ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    intro p k hk hst
    obtain ⟨_, u, w, _, _, heq, _⟩ := hGstep k hk
    have hp_eq : p.1 = s(u, w) := hstage_succ_eq p hk hst heq
    ext a b
    rw [precedingSubgraph_adj_iff]
    constructor
    · rintro ⟨hpq, hlt⟩
      let q : Gtop.edgeSet := ⟨s(a, b), hpq⟩
      have hlt' : stage q < stage p ∨ (stage q = stage p ∧ (eFin q).1 < (eFin p).1) := hlt
      have hsq : stage q ≤ k := by
        rcases hlt' with hs | ⟨hseq, hi⟩
        · omega
        · have hq_eq : q.1 = s(u, w) := hstage_succ_eq q hk (hseq.trans hst) heq
          have hqp : q = p := Subtype.ext (hq_eq.trans hp_eq.symm)
          rw [hqp] at hi
          omega
      exact (hstage_le_iff q (Nat.lt_of_succ_lt hk)).mpr hsq
    · intro hab
      have htop : Gtop.Adj a b := hG_mono (Nat.lt_of_succ_lt hk) (by omega) (by omega) hab
      refine ⟨htop, Or.inl ?_⟩
      have hle := (hstage_le_iff ⟨s(a, b), htop⟩ (Nat.lt_of_succ_lt hk)).mp hab
      omega
  -- The `3`-uniform hypergraph `H₃ = (V, E_3)`
  let H₃ : Hypergraph V :=
    { vertexSet := Set.univ
      edgeSet := {e ∈ E(H) | e.ncard = 3}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hH₃_unif : H₃.IsUniform 3 := fun e he ↦ ⟨Set.toFinite e, he.2⟩
  have hH₃_shad : threeShadow H₃ = threeShadow H := by
    ext p
    induction p using Sym2.ind with
    | _ a b =>
      simp only [mk_mem_threeShadow_iff]
      constructor
      · rintro ⟨hne, e, ⟨heH, hcard3⟩, _, ha, hb⟩
        exact ⟨hne, e, heH, hcard3, ha, hb⟩
      · rintro ⟨hne, e, heH, hcard3, ha, hb⟩
        exact ⟨hne, e, ⟨heH, hcard3⟩, hcard3, ha, hb⟩
  have hH₃_two : ∀ e ∈ E(H₃), ContainsTwoEdgesOf Gtop e := by
    intro e ⟨heH, hcard3⟩
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Set.ncard_eq_three.mp hcard3
    have hmem_ab : s(a, b) ∈ threeShadow H :=
      mk_mem_threeShadow_iff.mpr ⟨hab, {a, b, d}, heH, hcard3, by simp, by simp⟩
    have hmem_ad : s(a, d) ∈ threeShadow H :=
      mk_mem_threeShadow_iff.mpr ⟨had, {a, b, d}, heH, hcard3, by simp, by simp⟩
    have hadj_ab : Gtop.Adj a b := hG_mono (by omega) (by omega) (Nat.zero_le _)
      (hG0.symm ▸ initialShadowGraph_adj_of_mem_threeShadow hmem_ab)
    have hadj_ad : Gtop.Adj a d := hG_mono (by omega) (by omega) (Nat.zero_le _)
      (hG0.symm ▸ initialShadowGraph_adj_of_mem_threeShadow hmem_ad)
    exact ContainsTwoEdgesOf.of_adj_three hadj_ab hadj_ad hbd
  -- Every edge of `Gtop` satisfies `(α)`, `(β)`, or `(γ)`
  have hcond : ∀ p : Gtop.edgeSet, EdgeOrderCondition Gtop lt H₃ x p := by
    intro p
    rw [edgeOrderCondition_iff]
    cases hst : stage p with
    | zero =>
      have hmem0 : p.1 ∈ (initialShadowGraph H x).edgeSet := by
        have h1 := hstage_mem p
        simpa only [hst, hG0] using h1
      obtain ⟨p_val, hp_top⟩ := p
      induction p_val using Sym2.ind with
      | _ a b =>
        obtain ⟨_, ⟨_, hor⟩ | h3⟩ := (initialShadowGraph_adj_iff (H := H) (x := x)).mp hmem0
        · refine Or.inl ?_
          rcases hor with rfl | rfl
          · exact Sym2.mem_mk_left a b
          · exact Sym2.mem_mk_right a b
        · exact Or.inr (Or.inl (hH₃_shad.symm ▸ h3))
    | succ k =>
      have hk : k + 1 < t := hst ▸ hstage_lt p
      obtain ⟨⟨hA_eq, hA_pos⟩, u, w, _, _, heq, K, hK, hK3, hxNotK, hcross⟩ := hGstep k hk
      have hp_eq : p.1 = s(u, w) := hstage_succ_eq p hk hst heq
      have hpre : precedingSubgraph Gtop lt p = G ⟨k, Nat.lt_of_succ_lt hk⟩ :=
        hprec_eq p hk hst
      refine Or.inr (Or.inr ?_)
      rw [hpre]
      refine ⟨hA_eq, hA_pos, K, hK, hK3, hxNotK, ?_⟩
      rcases hcross with ⟨huK, hwNotK⟩ | ⟨hwK, huNotK⟩
      · exact ⟨u, w, hp_eq, huK, hwNotK⟩
      · exact ⟨w, u, hp_eq.trans Sym2.eq_swap, hwK, huNotK⟩
  -- Apply Lemma 3.10 to obtain a `Gtop!H₃` cover of `Set.univ`
  obtain ⟨e₃, M, hcov⟩ := exists_ghCoverable_of_edgeOrder hcard1 lt hGfc hH₃_unif hH₃_two x hcond
  have hcard_M : M.card + 1 = (Nat.card V - 1) / 2 := by
    have h1 := (IsGHCover.card_eq hcov).2
    rwa [Set.ncard_univ] at h1
  -- Replace each edge of `M ⊆ E(Gtop) ⊆ E(shadowGraph H)` by a containing edge of `H`
  have hM_shadow : ∀ p ∈ M, ∃ e ∈ E(H), ∀ v ∈ p, v ∈ e := fun p hp ↦
    exists_edge_containing_pair_of_shadow
      (SimpleGraph.edgeSet_mono (hG_le_shadow (t - 1) (by omega)) (hcov.2.2.1 p hp))
  let edgeOf : Sym2 V → Set V := fun p ↦
    if hp : p ∈ M then (hM_shadow p hp).choose else e₃
  let C : Finset (Set V) := insert e₃ (M.image edgeOf)
  have hC_cov : IsEdgeCover H (C : Set (Set V)) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | himg
      · exact hcov.1.1
      · obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp himg
        dsimp only [edgeOf]
        rw [dite_eq_left hpM]
        exact (hM_shadow p hpM).choose_spec.1
    · intro v _
      rcases (hcov.2.2.2.2.2 v).mp (Set.mem_univ v) with hve₃ | ⟨p, hpM, hvp⟩
      · exact Set.mem_sUnion.mpr ⟨e₃, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hve₃⟩
      · refine Set.mem_sUnion.mpr ⟨edgeOf p,
          Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem edgeOf hpM)), ?_⟩
        dsimp only [edgeOf]
        rw [dite_eq_left hpM]
        exact (hM_shadow p hpM).choose_spec.2 v hvp
  have hC_card : C.card ≤ (Nat.card V - 1) / 2 := by
    calc C.card ≤ (M.image edgeOf).card + 1 := Finset.card_insert_le _ _
      _ ≤ M.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = (Nat.card V - 1) / 2 := hcard_M
  exact hce.2.2.2.2.2 ((edgeCoverNum_le_of_isEdgeCover hC_cov).trans hC_card)

/-- Proposition 3.1 (`\label{pro:Cover}`, `3_cover.tex`, lines 168–175): every finite spanning
edge-covering hypergraph `H` of maximum rank at most `3` whose shadow graph `shadowGraph H` is
factor-critical and which admits an exact fractional edge cover `f` with `lowWeight H f < 1`
satisfies `edgeCoverNum H ≤ (Nat.card V - 1) / 2`. -/
theorem edgeCoverNum_le_half_pred_of_factorCritical.{u} {V : Type u} [Finite V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hcov : IsEdgeCovering H) (hrank : HasMaxRankLe H 3)
    (hfc : (shadowGraph H).IsFactorCritical)
    (hex : ∃ f : Set V → ℝ, IsExactFracEdgeCover H f ∧ lowWeight H f < 1) :
    edgeCoverNum H ≤ (Nat.card V - 1) / 2 :=
  (propCoverHolds_iff.{u}.mp propCover.{u}) H hspan hcov hrank hfc hex

/-- Relaxed form `(b')` of Proposition 3.1 (`3_cover.tex`, line 183): if `shadowGraph H` is
factor-critical and `H` admits a fractional edge cover `f` with
`lowWeight H f + extraCover H f < 1`, then `edgeCoverNum H ≤ (Nat.card V - 1) / 2`. -/
theorem edgeCoverNum_le_half_pred_of_factorCritical_relaxed.{u} {V : Type u} [Finite V]
    {H : Hypergraph V} (hspan : IsSpanning H) (hcov : IsEdgeCovering H) (hrank : HasMaxRankLe H 3)
    (hfc : (shadowGraph H).IsFactorCritical) {f : Set V → ℝ} (hf : IsFracEdgeCover H f)
    (hlt : lowWeight H f + extraCover H f < 1) :
    edgeCoverNum H ≤ (Nat.card V - 1) / 2 :=
  propCover_relaxed_of_propCover propCover.{u} hspan hcov hrank hfc hf hlt

end PropositionCover

/-! ### 2. Unconditional Headline Theorems: Section 1 and Section 4 -/

section MainResults

/-- Theorem 1.2 (`\label{thm:3/2}` for `3`-uniform hypergraphs):
`edgeCoverNum H ≤ (3 / 2) * fracWeight H f`. -/
theorem three_uniform_edgeCoverNum_le_three_halves_fracWeight.{u} {V : Type u} [Finite V]
    {H : Hypergraph V} (hu : H.IsUniform 3) (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f) :
    (edgeCoverNum H : ℝ) ≤ (3 / 2 : ℝ) * fracWeight H f :=
  three_uniform_edgeCoverNum_le_three_halves_fracWeight_of_propCover propCover.{u} hu hspan hcov hf

/-- Theorem 1.2 (`\label{thm:3/2}` in weight form): for any finite spanning edge-covering
hypergraph `H` of rank at most `3` and any fractional edge cover `f`,
`edgeCoverNum H ≤ (3 / 2) * fracWeight H f`. -/
theorem edgeCoverNum_le_three_halves_fracWeight.{u} {V : Type u} [Finite V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hcov : IsEdgeCovering H) (hrank : HasMaxRankLe H 3)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f) :
    (edgeCoverNum H : ℝ) ≤ (3 / 2 : ℝ) * fracWeight H f :=
  edgeCoverNum_le_three_halves_fracWeight_of_propCover propCover.{u} hspan hcov hrank hf

/-- Theorem 1.2 (`\label{thm:3/2}`, `3_cover.tex`, lines 42–44): for any finite spanning
edge-covering hypergraph `H` of rank at most `3`,
`(edgeCoverNum H : ℝ) ≤ (3 / 2) * fracEdgeCoverNum H`. -/
theorem edgeCoverNum_le_three_halves_fracEdgeCoverNum.{u} {V : Type u} [Finite V]
    {H : Hypergraph V} (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    (hrank : HasMaxRankLe H 3) :
    (edgeCoverNum H : ℝ) ≤ (3 / 2 : ℝ) * fracEdgeCoverNum H :=
  edgeCoverNum_le_three_halves_fracEdgeCoverNum_of_propCover propCover.{u} hspan hcov hrank

/-- Theorem 1.2 (`\label{thm:3/2}`, `3_cover.tex`, lines 42–44, ratio form): for any nonempty
finite spanning edge-covering hypergraph `H` of rank at most `3`,
`(edgeCoverNum H : ℝ) / fracEdgeCoverNum H ≤ 3 / 2`. -/
theorem edgeCoverNum_div_fracEdgeCoverNum_le_three_halves.{u} {V : Type u} [Finite V] [Nonempty V]
    {H : Hypergraph V} (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    (hrank : HasMaxRankLe H 3) :
    (edgeCoverNum H : ℝ) / fracEdgeCoverNum H ≤ 3 / 2 :=
  edgeCoverNum_div_fracEdgeCoverNum_le_three_halves_of_propCover propCover.{u} hspan hcov hrank

end MainResults

namespace Hypergraph

/-- Corollary 1.3 (`\label{cor:Ex}`, `3_cover.tex`, lines 46–48): if a `3`-uniform spanning
edge-covering hypergraph `H` on `n = Nat.card V` vertices has an exact fractional edge cover,
then `edgeCoverNum H ≤ Nat.card V / 2`. -/
theorem IsUniform.edgeCoverNum_le_half_of_exact.{u} {V : Type u} [Finite V] {H : Hypergraph V}
    (hu : H.IsUniform 3) (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f) :
    edgeCoverNum H ≤ Nat.card V / 2 :=
  IsUniform.edgeCoverNum_le_half_of_exact_of_propCover propCover.{u} hu hspan hcov hf

/-- Real-valued form of Corollary 1.3. -/
theorem IsUniform.edgeCoverNum_le_half_real_of_exact.{u} {V : Type u} [Finite V] {H : Hypergraph V}
    (hu : H.IsUniform 3) (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f) :
    (edgeCoverNum H : ℝ) ≤ (Nat.card V : ℝ) / 2 :=
  IsUniform.edgeCoverNum_le_half_real_of_exact_of_propCover propCover.{u} hu hspan hcov hf

/-- Corollary 1.4 (`\label{cor:Reg}`, `3_cover.tex`, lines 50–52): if a `3`-uniform spanning
edge-covering hypergraph `H` on `n = Nat.card V` vertices is regular, then
`edgeCoverNum H ≤ Nat.card V / 2`. -/
theorem IsUniform.edgeCoverNum_le_half_of_regular.{u} {V : Type u} [Finite V] {H : Hypergraph V}
    (hu : H.IsUniform 3) (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    (hreg : IsRegular H) :
    edgeCoverNum H ≤ Nat.card V / 2 :=
  IsUniform.edgeCoverNum_le_half_of_regular_of_propCover propCover.{u} hu hspan hcov hreg

/-- Real-valued form of Corollary 1.4. -/
theorem IsUniform.edgeCoverNum_le_half_real_of_regular.{u} {V : Type u} [Finite V]
    {H : Hypergraph V} (hu : H.IsUniform 3) (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    (hreg : IsRegular H) :
    (edgeCoverNum H : ℝ) ≤ (Nat.card V : ℝ) / 2 :=
  IsUniform.edgeCoverNum_le_half_real_of_regular_of_propCover propCover.{u} hu hspan hcov hreg

/-- Proposition 4.2 (`\label{pro:SAT}`, `3_cover.tex`, lines 508–528): for any `3`-uniform
hypergraph `H` on `n = Nat.card V` vertices and any fractional matching `f`, there exists a family
`E' ⊆ {e ∈ E(H) | f e > 0}` of at most `Nat.card V / 2` edges covering all vertices saturated
by `f`. -/
theorem IsUniform.exists_saturated_support_cover_card_le_half.{u} {V : Type u} [Finite V]
    {H : Hypergraph V} (hu : H.IsUniform 3) {f : Set V → ℝ} (hf : IsFracMatching H f) :
    ∃ E' : Finset (Set V),
      (E' : Set (Set V)) ⊆ {e : Set V | e ∈ E(H) ∧ 0 < f e} ∧
      saturatedVerts H f ⊆ ⋃₀ (E' : Set (Set V)) ∧
      E'.card ≤ Nat.card V / 2 :=
  IsUniform.exists_saturated_support_cover_card_le_half_of_propCover propCover.{u} hu hf

/-- Theorem 4.3 (`\label{thm:GSH}`, `3_cover.tex`, lines 530–534): every `3`-uniform hypergraph
`H` equipped with a vertex preference system admits a stable set of edges of cardinality at most
`Nat.card V / 2`. -/
theorem IsUniform.exists_isStableEdgeSet_card_le_half.{u} {V : Type u} [Finite V]
    {H : Hypergraph V} (hu : H.IsUniform 3)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e}) :
    ∃ S : Finset (Set V),
      IsStableEdgeSet H pref (S : Set (Set V)) ∧ S.card ≤ Nat.card V / 2 :=
  IsUniform.exists_isStableEdgeSet_card_le_half_of_propCover propCover.{u} hu pref

/-- Real-valued form of Theorem 4.3. -/
theorem IsUniform.exists_isStableEdgeSet_card_le_half_real.{u} {V : Type u} [Finite V]
    {H : Hypergraph V} (hu : H.IsUniform 3)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e}) :
    ∃ S : Finset (Set V),
      IsStableEdgeSet H pref (S : Set (Set V)) ∧ (S.card : ℝ) ≤ (Nat.card V : ℝ) / 2 :=
  IsUniform.exists_isStableEdgeSet_card_le_half_real_of_propCover propCover.{u} hu pref

end Hypergraph

end Papers.arxiv_2606_16921
