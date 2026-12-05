module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoliang Tang, Hehui Wu, Junchi Zhang,
   "The linear Turán number of the 3-graph $P_5$", arXiv:2601.19068 (v1),
   https://arxiv.org/abs/2601.19068. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19068.TwoConnected
import Papers.arxiv_2601_19068.SubgraphExtensions

/-!
# Disjoint `P_4`/`C_4` and `P_2` Avoidance in Extremal Candidates (Lemma 3.8)

Formalization of Lemma 3.8 (`\label{4P2}`, `main.tex:689–705`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_disjoint_p4_and_p2`,
  `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_disjoint_c4_and_p2`:
  no extremal candidate embeds vertex-disjoint copies of `P_4`/`C_4` and `P_2`.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_p4_and_p2_of_disjoint`,
  `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_c4_and_p2_of_disjoint`:
  induced-subhypergraph avoidance corollaries on disjoint vertex subsets `U_set` and `V_set`.
- `Papers.arxiv_2601_19068.maxDisjointCenterPairs_looseStarUniform_four_ne_two`,
  `Papers.arxiv_2601_19068.fourEdgeAvoidance_nonStar_threshold_witness`:
  discrepancy witnesses for `main.tex:697` and `main.tex:701`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`), lines 689–705:
  the four main avoidance theorems/corollaries above.

## Formalization Notes

- `main.tex:697`: under `main.tex:303`, `S_k` is the `k`-edge linear star `looseStarUniform 3 k`.
  The text claims `γ(S_4) = 2` and `γ(S_{2k}) = 0` (`k ≥ 3`), indexing by `2k` leaves instead
  of `k` edges; actually `γ(S_4) = 0 ≠ 2` (`maxDisjointCenterPairs_looseStarUniform_four_ne_two`),
  while `γ(V) ≤ 2` (`main.tex:698`) remains true.
- `main.tex:701`: the text asserts `|V| + 2 < (15 / 11) * |V|` "since `|V| ≥ 5`", which fails at
  `|V| = 5` (`15 * 5 < 11 * (5 + 2)`). A connected linear non-star `3`-graph has `|V| ≥ 6`
  (`six_le_card_of_not_isStarSubgraph`), where `11 * (n + 2) < 15 * n` holds for all `n ≥ 6`
  (`fourEdgeAvoidance_nonStar_threshold_witness`).
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Embedding Lift, Component Setup, and Connecting-Edge Bounds -/

private lemma map_subtype_of_subset {V : Type*} [DecidableEq V] {s S : Finset V} (hs : s ⊆ S) :
    (s.subtype (· ∈ S)).map (Function.Embedding.subtype _) = s := by
  ext w; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hws, rfl⟩ ↦ hws, fun hw ↦ ⟨w, hs hw, hw, rfl⟩⟩

private lemma mem_restrict_of_subset {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {S e : Finset V} (he : e ∈ G.edges) (hs : e ⊆ S) :
    e.subtype (· ∈ S) ∈ (G.restrict S).edges := by
  rw [mem_edges_restrict_iff, map_subtype_of_subset hs]; exact he

private noncomputable def equivOfEmbed {V : Type*} [DecidableEq V] {m : ℕ}
    (f : Fin m → V) (hinj : Function.Injective f) : Fin m ≃ ↥(univ.image f) :=
  Equiv.ofBijective (fun i ↦ ⟨f i, mem_image_of_mem f (mem_univ i)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun q ↦ by rcases mem_image.mp q.2 with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩

private lemma isCenter_mapEquiv_iff {U V : Type*} [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph 3 U} (φ : U ≃ V) {v : V} :
    IsCenter (F.mapEquiv φ) v ↔ IsCenter F (φ.symm v) := by
  have h : (F.isoMapEquiv φ) (φ.symm v) = v := by rw [isoMapEquiv_apply, φ.apply_symm_apply]
  conv_lhs => rw [← h]
  exact Iso.isCenter_iff (F.isoMapEquiv φ)

private lemma mapEquiv_edges_subset_restrict {V : Type*} [DecidableEq V] {m : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {G : UniformHypergraph 3 V} {f : Fin m → V}
    (hf : F.IsEmbed G f) :
    (F.mapEquiv (equivOfEmbed f (isEmbed_iff.mp hf).1)).edges ⊆
      (G.restrict (univ.image f)).edges := by
  intro e' he'
  rw [edges_mapEquiv] at he'; rcases mem_map.mp he' with ⟨e, heF, rfl⟩
  rw [mem_edges_restrict_iff]
  change (e.map _).map (Function.Embedding.subtype _) ∈ G.edges
  rw [Finset.map_map, Finset.map_eq_image]
  exact (isEmbed_iff.mp hf).2.image_mem heF

private lemma reflTransGen_edges_subset {W : Type*} {H₁ H₂ : UniformHypergraph 3 W}
    (hsub : H₁.edges ⊆ H₂.edges) {a b : W}
    (hrel : Relation.ReflTransGen H₁.toHypergraph.Adj a b) :
    Relation.ReflTransGen H₂.toHypergraph.Adj a b := by
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hadj ih =>
    rcases hadj with ⟨s, hs, hc, hd⟩; rw [toHypergraph_edgeSet] at hs
    rcases hs with ⟨e, he, rfl⟩
    exact Relation.ReflTransGen.tail ih ⟨_, coe_mem_toHypergraph_edgeSet.mpr (hsub he), hc, hd⟩

private lemma exists_component_of_p2_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {U_set : Finset V} {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) (hdisj : Disjoint U_set (univ.image fV)) :
    ∃ C ∈ (G.restrict (U_setᶜ : Finset V)).components,
      let V_set := C.map (Function.Embedding.subtype _)
      Disjoint U_set V_set ∧ (G.restrict V_set).toHypergraph.IsConnected ∧
        (∀ e ∈ incEdgesSet G V_set, e ∉ (G.induce V_set).edges → (e ∩ U_set).Nonempty) ∧
        2 ≤ #(G.restrict V_set).edges := by
  let φV := equivOfEmbed fV (isEmbed_iff.mp hfV).1
  have hconn_sub := (Iso.isConnected_iff (isoMapEquiv φV (loosePath 3 2))).mp
    (isConnected_loosePath_three 2)
  have hconnT : (G.restrict (univ.image fV)).toHypergraph.IsConnected :=
    ⟨⟨hconn_sub.1.choose, by simp⟩, fun a _ b _ ↦ ⟨by simp, by simp,
      reflTransGen_edges_subset (mapEquiv_edges_subset_restrict hfV)
        (hconn_sub.2 (by simp : a ∈ _) (by simp : b ∈ _)).2.2⟩⟩
  obtain ⟨C, hC_comp, hTC⟩ := exists_component_superset_of_isConnected
    (subset_compl_iff_disjoint_right.mpr hdisj.symm)
    ⟨fV 0, mem_image_of_mem fV (mem_univ 0)⟩ hconnT
  refine ⟨C, hC_comp, ?_⟩; dsimp only
  set V_set := C.map (Function.Embedding.subtype _)
  obtain ⟨_, hV_sub, hconnV, hbdV⟩ := restrict_component_isConnected hC_comp
  have mk_e : ∀ a b c : Fin 5, ({a, b, c} : Finset (Fin 5)) ∈ (loosePath 3 2).edges →
      ({fV a, fV b, fV c} : Finset V) ∈ (G.induce V_set).edges := fun a b c h ↦
    mem_induce_edges_iff.mpr ⟨by simpa [image_insert] using (isEmbed_iff.mp hfV).2.image_mem h,
      fun v hv ↦ by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> exact hTC (mem_image_of_mem fV (mem_univ _))⟩
  have hne : ({fV 0, fV 1, fV 2} : Finset V) ≠ {fV 2, fV 3, fV 4} := fun h ↦ by
    have h0 : fV 0 ∈ ({fV 2, fV 3, fV 4} : Finset V) := h ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at h0
    rcases h0 with h0 | h0 | h0 <;> exact absurd ((isEmbed_iff.mp hfV).1 h0) (by decide)
  have h2 : 2 ≤ #(G.induce V_set).edges := by
    have hsub : ({{fV 0, fV 1, fV 2}, {fV 2, fV 3, fV 4}} : Finset (Finset V)) ⊆
        (G.induce V_set).edges := insert_subset_iff.mpr
      ⟨mk_e 0 1 2 (by rw [edges_loosePath_two]; simp),
        singleton_subset_iff.mpr (mk_e 2 3 4 (by rw [edges_loosePath_two]; simp))⟩
    simpa [card_pair hne] using card_le_card hsub
  rw [card_edges_restrict]
  exact ⟨(subset_compl_iff_disjoint_right.mp hV_sub).symm, hconnV,
    fun e he hn ↦ by simpa [compl_compl] using hbdV e he hn, h2⟩

private lemma subtype_inter_eq_imp_edge_eq {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {S e₁ e₂ : Finset V}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) (hc₁ : #(e₁ ∩ S) = 2)
    (hEq : (e₁ ∩ S).subtype (· ∈ S) = (e₂ ∩ S).subtype (· ∈ S)) : e₁ = e₂ := by
  obtain ⟨x, y, hxy, hxy_eq⟩ := card_eq_two.mp hc₁
  have hx₁ : x ∈ e₁ ∩ S := hxy_eq ▸ mem_insert_self x _
  have hy₁ : y ∈ e₁ ∩ S := hxy_eq ▸ mem_insert_of_mem (mem_singleton_self y)
  have hx₂ : (⟨x, (mem_inter.mp hx₁).2⟩ : ↥S) ∈ (e₂ ∩ S).subtype (· ∈ S) :=
    hEq ▸ mem_subtype.mpr hx₁
  have hy₂ : (⟨y, (mem_inter.mp hy₁).2⟩ : ↥S) ∈ (e₂ ∩ S).subtype (· ∈ S) :=
    hEq ▸ mem_subtype.mpr hy₁
  exact hlin.eq_of_pair_subset he₁ he₂ hxy (mem_inter.mp hx₁).1 (mem_inter.mp hy₁).1
    (mem_inter.mp (mem_subtype.mp hx₂)).1 (mem_inter.mp (mem_subtype.mp hy₂)).1

private lemma connectingEdges_split_and_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {U_set V_set : Finset V}
    (hdisj : Disjoint U_set V_set) {U_sub : UniformHypergraph 3 ↥U_set}
    (hU_sub : U_sub.edges ⊆ (G.restrict U_set).edges) (hconnU : U_sub.toHypergraph.IsConnected)
    (hconnV : (G.restrict V_set).toHypergraph.IsConnected)
    (hno1U : ∀ u : ↥U_set, ¬ IsCenter U_sub u) {E_out : Finset (Finset V)}
    (hE_mem : ∀ e ∈ E_out, e ∈ G.edges ∧ (e ∩ U_set).Nonempty ∧ (e ∩ V_set).Nonempty)
    (hE_ncV : ∀ e ∈ E_out, ∀ (v : V) (hv : v ∈ V_set), v ∈ e →
      ¬ IsCenter (G.restrict V_set) ⟨v, hv⟩) :
    (∀ e ∈ E_out,
      (#(e ∩ U_set) = 2 ∧ #(e ∩ V_set) = 1 ∧
        IsCenterPair U_sub ((e ∩ U_set).subtype (· ∈ U_set)) ∧
        ∀ (v : V) (hv : v ∈ V_set), v ∈ e → IsKCenter (G.restrict V_set) 2 ⟨v, hv⟩) ∨
      (#(e ∩ V_set) = 2 ∧ #(e ∩ U_set) = 1 ∧
        IsCenterPair (G.restrict V_set) ((e ∩ V_set).subtype (· ∈ V_set)) ∧
        ∀ (u : V) (hu : u ∈ U_set), u ∈ e → IsKCenter U_sub 2 ⟨u, hu⟩)) ∧
    #E_out ≤ #(centerPairs U_sub) +
      #(twoCenters U_sub) * maxDisjointCenterPairs (G.restrict V_set) := by
  have hsplit : ∀ e ∈ E_out, _ := fun e he ↦
    edgeConnectsSubsets_subhypergraph_of_not_isCenter hG.isLinear hG.not_embeds_p5
      hU_sub Subset.rfl hconnU hconnV
      ((edgeConnectsSubsets_def G U_set V_set e).mpr ⟨hdisj, hE_mem e he⟩)
      (fun u hu _ ↦ hno1U ⟨u, hu⟩) (hE_ncV e he)
  refine ⟨hsplit, ?_⟩; classical
  let EA := E_out.filter fun e ↦ #(e ∩ U_set) = 2
  let EB := E_out.filter fun e ↦ #(e ∩ U_set) ≠ 2
  have hEA_le : #EA ≤ #(centerPairs U_sub) := card_le_card_of_injOn
    (fun e ↦ (e ∩ U_set).subtype (· ∈ U_set))
    (fun e he ↦ (hsplit e (mem_filter.mp he).1).elim
      (fun h ↦ mem_coe.mpr (mem_centerPairs_iff.mpr h.2.2.1))
      (fun h ↦ by have := (mem_filter.mp he).2; omega))
    (fun e₁ h₁ e₂ h₂ hEq ↦ subtype_inter_eq_imp_edge_eq hG.isLinear
      (hE_mem e₁ (mem_filter.mp h₁).1).1 (hE_mem e₂ (mem_filter.mp h₂).1).1
      (mem_filter.mp h₁).2 hEq)
  have hEB_sub : EB ⊆ (twoCenters U_sub).biUnion (fun u ↦ EB.filter (u.1 ∈ ·)) := fun e he ↦ by
    rcases mem_filter.mp he with ⟨he_out, hcne⟩
    rcases hsplit e he_out with ⟨hc2, _⟩ | ⟨_, hc1, _, h2c⟩
    · exact absurd hc2 hcne
    · obtain ⟨u₀, hu₀_eq⟩ := card_eq_one.mp hc1
      have hu₀ := hu₀_eq ▸ mem_singleton_self u₀
      exact mem_biUnion.mpr ⟨⟨u₀, (mem_inter.mp hu₀).2⟩,
        mem_twoCenters_iff.mpr (h2c u₀ (mem_inter.mp hu₀).2 (mem_inter.mp hu₀).1),
        mem_filter.mpr ⟨he, (mem_inter.mp hu₀).1⟩⟩
  have hEB_at_le : ∀ u ∈ twoCenters U_sub,
      #(EB.filter (u.1 ∈ ·)) ≤ maxDisjointCenterPairs (G.restrict V_set) := fun u _ ↦ by
    let EBu := EB.filter (u.1 ∈ ·)
    let cpV : Finset V → Finset ↥V_set := fun e ↦ (e ∩ V_set).subtype (· ∈ V_set)
    have he_out : ∀ {e}, e ∈ EBu → e ∈ E_out := fun h ↦ (mem_filter.mp (mem_filter.mp h).1).1
    have he_u : ∀ {e}, e ∈ EBu → u.1 ∈ e := fun h ↦ (mem_filter.mp h).2
    have hdisj_cp : (↑EBu : Set (Finset V)).PairwiseDisjoint cpV := fun e₁ h₁ e₂ h₂ hne ↦ by
      change Disjoint (cpV e₁) (cpV e₂); rw [disjoint_left]; intro v hv₁ hv₂
      exact hne (hG.isLinear.eq_of_pair_subset (hE_mem e₁ (he_out h₁)).1
        (hE_mem e₂ (he_out h₂)).1 (disjoint_iff_ne.mp hdisj u.1 u.2 v.1 v.2) (he_u h₁)
        (mem_inter.mp (mem_subtype.mp hv₁)).1 (he_u h₂) (mem_inter.mp (mem_subtype.mp hv₂)).1)
    have hinj_cp : Set.InjOn cpV ↑EBu := fun e₁ h₁ e₂ h₂ hEq ↦ by
      obtain ⟨v, hv⟩ := (hE_mem e₁ (he_out h₁)).2.2
      have hv₂ : (⟨v, (mem_inter.mp hv).2⟩ : ↥V_set) ∈ cpV e₂ :=
        hEq ▸ (mem_subtype.mpr hv : (⟨v, (mem_inter.mp hv).2⟩ : ↥V_set) ∈ cpV e₁)
      exact hG.isLinear.eq_of_pair_subset (hE_mem e₁ (he_out h₁)).1
        (hE_mem e₂ (he_out h₂)).1 (disjoint_iff_ne.mp hdisj u.1 u.2 v (mem_inter.mp hv).2)
        (he_u h₁) (mem_inter.mp hv).1 (he_u h₂) (mem_inter.mp (mem_subtype.mp hv₂)).1
    rw [← card_image_of_injOn hinj_cp]
    refine le_maxDisjointCenterPairs_of_pairwiseDisjoint (fun p hp ↦ ?_) fun p₁ h₁ p₂ h₂ hne ↦ ?_
    · rcases mem_image.mp hp with ⟨e, he, rfl⟩
      exact (hsplit e (he_out he)).elim
        (fun h ↦ absurd h.1 (mem_filter.mp (mem_filter.mp he).1).2) (fun h ↦ h.2.2.1)
    · rcases mem_image.mp h₁ with ⟨e₁, he₁, rfl⟩; rcases mem_image.mp h₂ with ⟨e₂, he₂, rfl⟩
      exact hdisj_cp he₁ he₂ fun h ↦ hne (congrArg cpV h)
  have hEB_le : #EB ≤ #(twoCenters U_sub) * maxDisjointCenterPairs (G.restrict V_set) :=
    (card_le_card hEB_sub).trans (card_biUnion_le.trans ((sum_le_sum hEB_at_le).trans_eq
      (by rw [sum_const, smul_eq_mul])))
  have hE_part : #E_out = #EA + #EB := (Finset.card_filter_add_card_filter_not _).symm
  omega

/-! ### 2. Star Case, Non-Star `γ(V) ≥ 1` Case, and Zero-`γ(V)` Reduction -/

private lemma star_case_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {U_set V_set : Finset V}
    (hdisj : Disjoint U_set V_set) {U_sub : UniformHypergraph 3 ↥U_set}
    (hU_sub : U_sub.edges ⊆ (G.restrict U_set).edges) (hconnU : U_sub.toHypergraph.IsConnected)
    (hno1U : ∀ u : ↥U_set, ¬ IsCenter U_sub u)
    (hconnV : (G.restrict V_set).toHypergraph.IsConnected)
    (hbdV : ∀ e ∈ incEdgesSet G V_set, e ∉ (G.induce V_set).edges → (e ∩ U_set).Nonempty)
    (h2edges : 2 ≤ #(G.restrict V_set).edges) (hstar : IsStarSubgraph (G.restrict V_set))
    (hbound : #(centerPairs U_sub) + 2 * #(twoCenters U_sub) ≤ 3) : False := by
  rcases (isStarSubgraph_def _).mp hstar with ⟨k, hiso⟩
  have hk2 : 2 ≤ k := by
    rcases isIso_iff.mp hiso with ⟨φ⟩
    have hcardE := φ.card_edges_eq
    rw [card_edges_looseStarUniform (by decide) k] at hcardE; omega
  obtain ⟨hcardV, hcardE, c', ⟨hc'_cent, _, hc'_leaves⟩, _⟩ :=
    isStarSubgraph_unique_center hk2 hiso
  let L : Finset V := V_set.erase c'.1
  have hL_card : #L = 2 * k := by
    rw [card_erase_of_mem c'.2, ← Fintype.card_coe, hcardV]; omega
  let E_out : Finset (Finset V) := incEdgesSet G L \ (G.induce V_set).edges
  have hE_out_nc : ∀ e ∈ E_out, c'.1 ∉ e := fun e he hc_mem ↦ by
    rcases mem_sdiff.mp he with ⟨he_inc, he_not_ind⟩
    rcases mem_incEdgesSet_iff.mp he_inc with ⟨heG, x, hx⟩
    have hxc : x ≠ c'.1 := ne_of_mem_erase (mem_inter.mp hx).2
    have hxV : x ∈ V_set := mem_of_mem_erase (mem_inter.mp hx).2
    have hdeg1 := (hc'_leaves ⟨x, hxV⟩ (fun h ↦ hxc (congrArg Subtype.val h))).2
    obtain ⟨f', hf'⟩ := card_pos.mp
      (by rw [← degree_def, hdeg1]; decide : 0 < #((G.restrict V_set).incEdges ⟨x, hxV⟩))
    rcases mem_incEdges_iff.mp hf' with ⟨hf'R, hxf'⟩
    have hc'_f' := (isCenter_iff_forall_mem_edges (hG.isLinear.restrict V_set) hconnV c').mp
      hc'_cent f' hf'R
    exact he_not_ind ((hG.isLinear.eq_of_pair_subset heG (mem_edges_restrict_iff.mp hf'R)
      hxc (mem_inter.mp hx).1 hc_mem (mem_map_of_mem _ hxf') (mem_map_of_mem _ hc'_f')) ▸
      mem_induce_edges_iff.mpr ⟨mem_edges_restrict_iff.mp hf'R, fun z hz ↦ by
        rcases mem_map.mp hz with ⟨q, _, rfl⟩; exact q.2⟩)
  have hE_mem : ∀ e ∈ E_out, e ∈ G.edges ∧ (e ∩ U_set).Nonempty ∧ (e ∩ V_set).Nonempty :=
    fun e he ↦ by
      rcases mem_sdiff.mp he with ⟨hi, hn⟩; rcases mem_incEdgesSet_iff.mp hi with ⟨heG, x, hx⟩
      have hneV : (e ∩ V_set).Nonempty :=
        ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_of_mem_erase (mem_inter.mp hx).2⟩⟩
      exact ⟨heG, hbdV e (mem_incEdgesSet_iff.mpr ⟨heG, hneV⟩) hn, hneV⟩
  have hE_out_le := (connectingEdges_split_and_bound hG hdisj hU_sub hconnU hconnV hno1U hE_mem
    (fun e he v hv hve ↦ (hc'_leaves ⟨v, hv⟩
      (fun h ↦ hE_out_nc e he (congrArg Subtype.val h ▸ hve))).1)).2
  have hgamma_le : maxDisjointCenterPairs (G.restrict V_set) ≤ 2 := by
    rw [IsIso.maxDisjointCenterPairs_eq hiso]
    exact maxDisjointCenterPairs_looseStarUniform_le_two k
  have hmul := Nat.mul_le_mul_right #(twoCenters U_sub) hgamma_le
  have hE_out_le3 : #E_out ≤ 3 := by rw [mul_comm] at hmul; omega
  have hind_k : #(G.induce V_set).edges = k := by rw [← card_edges_restrict]; exact hcardE
  have hinc_sub : incEdgesSet G L ⊆ (G.induce V_set).edges ∪ E_out := fun e he ↦
    if h : e ∈ (G.induce V_set).edges then mem_union_left _ h
    else mem_union_right _ (mem_sdiff.mpr ⟨he, h⟩)
  have hinc_le : #(incEdgesSet G L) ≤ k + 3 :=
    (card_le_card hinc_sub).trans ((card_union_le _ _).trans (by omega))
  have hdense := hG.mul_card_le_incEdgesSet L; rw [hL_card] at hdense; omega

private lemma induce_edges_le_sub_two_of_centerPair {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {V_set : Finset V}
    {p : Finset ↥V_set} (hp : IsCenterPair (G.restrict V_set) p) :
    #(G.induce V_set).edges ≤ #V_set - 2 := by
  obtain ⟨v₁', v₂', hv₁₂', rfl⟩ := card_eq_two.mp ((isCenterPair_def _ _).mp hp).1
  have hv₁₂ : v₁'.1 ≠ v₂'.1 := Subtype.coe_ne_coe.mpr hv₁₂'
  have hp_sub : ({v₁'.1, v₂'.1} : Finset V) ⊆ V_set :=
    insert_subset_iff.mpr ⟨v₁'.2, singleton_subset_iff.mpr v₂'.2⟩
  have hp_ind : IsCenterPair (G.induce V_set) {v₁'.1, v₂'.1} := by
    have hm : ({v₁'.1, v₂'.1} : Finset V).subtype (· ∈ V_set) = {v₁', v₂'} := by
      ext q; simp only [mem_subtype, mem_insert, mem_singleton, Subtype.ext_iff]
    rwa [← isCenterPair_subtype_restrict_iff_induce hp_sub, hm]
  rcases (isCenterPair_pair_iff hv₁₂).mp hp_ind with ⟨hnadj, hcov⟩
  let S' := V_set \ {v₁'.1, v₂'.1}
  have hS'_card : #S' = #V_set - 2 := by rw [card_sdiff_of_subset hp_sub, card_pair hv₁₂]
  let A₁ := (G.induce V_set).edges.filter (v₁'.1 ∈ ·)
  let A₂ := (G.induce V_set).edges.filter (v₂'.1 ∈ ·)
  have hcov_A : (G.induce V_set).edges ⊆ A₁ ∪ A₂ := fun e he ↦
    (hcov e he).elim (fun h ↦ mem_union_left _ (mem_filter.mpr ⟨he, h⟩))
      (fun h ↦ mem_union_right _ (mem_filter.mpr ⟨he, h⟩))
  have hbound : ∀ {v : V}, v ∈ ({v₁'.1, v₂'.1} : Finset V) →
      2 * #((G.induce V_set).edges.filter (v ∈ ·)) ≤ #S' := fun {v} hv ↦ by
    let Av := (G.induce V_set).edges.filter (v ∈ ·)
    have hdisj_Av : (↑Av : Set (Finset V)).PairwiseDisjoint (fun e ↦ e.erase v) :=
      fun e₁ h₁ e₂ h₂ hne ↦ disjoint_left.mpr fun q hq₁ hq₂ ↦ hne <|
        hlin.eq_of_pair_subset (mem_induce_edges_iff.mp (mem_filter.mp h₁).1).1
          (mem_induce_edges_iff.mp (mem_filter.mp h₂).1).1 (ne_of_mem_erase hq₁).symm
          (mem_filter.mp h₁).2 (mem_of_mem_erase hq₁) (mem_filter.mp h₂).2 (mem_of_mem_erase hq₂)
    have hsub_Av : Av.biUnion (fun e ↦ e.erase v) ⊆ S' := fun q hq ↦ by
      rcases mem_biUnion.mp hq with ⟨e, he, hqe⟩
      refine mem_sdiff.mpr ⟨(mem_induce_edges_iff.mp (mem_filter.mp he).1).2
        (mem_of_mem_erase hqe), fun hqp ↦ ?_⟩
      have hqv : v ≠ q := (ne_of_mem_erase hqe).symm
      rcases mem_insert.mp hv with rfl | hv' <;> rcases mem_insert.mp hqp with rfl | hqp'
      · exact hqv rfl
      · exact hnadj ⟨_, coe_mem_toHypergraph_edgeSet.mpr (mem_filter.mp he).1,
          (mem_filter.mp he).2, mem_singleton.mp hqp' ▸ mem_of_mem_erase hqe⟩
      · exact hnadj ⟨_, coe_mem_toHypergraph_edgeSet.mpr (mem_filter.mp he).1,
          mem_of_mem_erase hqe, mem_singleton.mp hv' ▸ (mem_filter.mp he).2⟩
      · exact hqv ((mem_singleton.mp hv').trans (mem_singleton.mp hqp').symm)
    calc 2 * #Av = ∑ _e ∈ Av, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ e ∈ Av, #(e.erase v) := sum_congr rfl fun e he ↦ by
        rw [card_erase_of_mem (mem_filter.mp he).2,
          G.edge_card e (mem_induce_edges_iff.mp (mem_filter.mp he).1).1]
      _ = #(Av.biUnion fun e ↦ e.erase v) := (card_biUnion hdisj_Av).symm
      _ ≤ #S' := card_le_card hsub_Av
  have h1 : 2 * #A₁ ≤ #S' := hbound (by simp)
  have h2 : 2 * #A₂ ≤ #S' := hbound (by simp)
  have hle := (card_le_card hcov_A).trans (card_union_le A₁ A₂); omega

private lemma centerPairs_eq_empty_of_gamma_zero {V : Type*} [Fintype V] [DecidableEq V]
    {U : UniformHypergraph 3 V} (hzero : maxDisjointCenterPairs U = 0) : centerPairs U = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  have h1 : #{p} ≤ maxDisjointCenterPairs U := le_maxDisjointCenterPairs_of_pairwiseDisjoint
    (fun q hq ↦ mem_centerPairs_iff.mp (mem_singleton.mp hq ▸ hp)) (by simp)
  rw [card_singleton, hzero] at h1; omega

private lemma exists_edge_out_notMem_of_twoConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) (hUne : U_set.Nonempty)
    (h6 : 6 ≤ #V_set) {u₀ : V} (hu₀V : u₀ ∈ V_set) :
    ∃ e ∈ incEdgesSet G V_set \ (G.induce V_set).edges, u₀ ∉ e := by
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hu₀V]; omega : 0 < #(V_set.erase u₀))
  obtain ⟨y, hyU⟩ := hUne
  have hreach := ((hG.twoConnected u₀).2
    (by simp : (⟨x, mem_compl.mpr (mem_singleton.not.mpr (ne_of_mem_erase hx))⟩ :
      ↥({u₀}ᶜ : Finset V)) ∈ _)
    (by simp : (⟨y, mem_compl.mpr (mem_singleton.not.mpr
      (fun h ↦ disjoint_left.mp hdisj hyU (h ▸ hu₀V)))⟩ : ↥({u₀}ᶜ : Finset V)) ∈ _)).2.2
  obtain ⟨a, b, haV, hbV, ⟨s, hs, has, hbs⟩⟩ := exists_adj_boundary
    (P := fun q : ↥({u₀}ᶜ : Finset V) ↦ q.1 ∈ V_set) hreach (mem_of_mem_erase hx)
    (disjoint_left.mp hdisj hyU)
  rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e', he', rfl⟩
  exact ⟨e'.map (Function.Embedding.subtype _), mem_sdiff.mpr ⟨mem_incEdgesSet_iff.mpr
    ⟨mem_edges_restrict_iff.mp he', ⟨a.1, mem_inter.mpr ⟨mem_map_of_mem _ has, haV⟩⟩⟩,
    fun h_ind ↦ hbV ((mem_induce_edges_iff.mp h_ind).2 (mem_map_of_mem _ hbs))⟩,
    fun hu ↦ by rcases mem_map.mp hu with ⟨q, _, hq⟩; exact mem_compl.mp q.2 (mem_singleton.mpr hq)⟩

private lemma reduce_to_zero_gamma_of_p2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {U_set : Finset V}
    (hUne : U_set.Nonempty) (U_sub : UniformHypergraph 3 ↥U_set)
    (hU_sub : U_sub.edges ⊆ (G.restrict U_set).edges) (hconnU : U_sub.toHypergraph.IsConnected)
    (hno1U : ∀ u : ↥U_set, ¬ IsCenter U_sub u)
    (hb1 : #(centerPairs U_sub) + 2 * #(twoCenters U_sub) ≤ 3)
    (hb2 : #(centerPairs U_sub) + #(twoCenters U_sub) * 3 ≤ 4)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisjUV : Disjoint U_set (univ.image fV)) :
    ∃ V_set : Finset V, Disjoint U_set V_set ∧ maxDisjointCenterPairs (G.restrict V_set) = 0 ∧
      let E_out := incEdgesSet G V_set \ (G.induce V_set).edges
      (∀ e ∈ E_out, #(e ∩ U_set) = 2 ∧ #(e ∩ V_set) = 1 ∧
        IsCenterPair U_sub ((e ∩ U_set).subtype (· ∈ U_set)) ∧
        ∀ (v : V) (hv : v ∈ V_set), v ∈ e → IsKCenter (G.restrict V_set) 2 ⟨v, hv⟩) ∧
      ∃ g₁ ∈ E_out, ∃ g₂ ∈ E_out, ∃ v₁ ∈ V_set, ∃ v₂ ∈ V_set, v₁ ≠ v₂ ∧
        g₁ ∩ V_set = {v₁} ∧ g₂ ∩ V_set = {v₂} ∧
        (g₁ ∩ U_set).subtype (· ∈ U_set) ≠ (g₂ ∩ U_set).subtype (· ∈ U_set) ∧
        2 ≤ #(centerPairs U_sub) := by
  obtain ⟨C, _, hdisj, hconnV, hbdV, h2edges⟩ := exists_component_of_p2_disjoint hfV hdisjUV
  set V_set := C.map (Function.Embedding.subtype _)
  by_cases hstar : IsStarSubgraph (G.restrict V_set)
  · exact (star_case_absurd hG hdisj hU_sub hconnU hno1U hconnV hbdV h2edges hstar hb1).elim
  have h6 : 6 ≤ #V_set := by
    rw [← Fintype.card_coe]
    exact six_le_card_of_not_isStarSubgraph (hG.isLinear.restrict V_set) hconnV hstar
  have hncV : ∀ v : ↥V_set, ¬ IsCenter (G.restrict V_set) v := fun v hc ↦
    hstar ((isStarSubgraph_iff_exists_isCenter (hG.isLinear.restrict V_set) hconnV).mpr ⟨v, hc⟩)
  let E_out := incEdgesSet G V_set \ (G.induce V_set).edges
  have hE_mem : ∀ e ∈ E_out, e ∈ G.edges ∧ (e ∩ U_set).Nonempty ∧ (e ∩ V_set).Nonempty :=
    fun e he ↦ by
      rcases mem_sdiff.mp he with ⟨hi, hn⟩
      exact ⟨(mem_incEdgesSet_iff.mp hi).1, hbdV e hi hn, (mem_incEdgesSet_iff.mp hi).2⟩
  have hcb := connectingEdges_split_and_bound hG hdisj hU_sub hconnU hconnV hno1U hE_mem
    (fun _ _ v hv _ ↦ hncV ⟨v, hv⟩)
  by_cases hpos : 1 ≤ maxDisjointCenterPairs (G.restrict V_set)
  · exfalso
    have hmul := Nat.mul_le_mul_left #(twoCenters U_sub) (maxDisjointCenterPairs_le_three hconnV)
    have hE_out_le := hcb.2
    obtain ⟨M, hMsub, _, hMcard⟩ := exists_eq_maxDisjointCenterPairs (G.restrict V_set)
    obtain ⟨p, hpM⟩ := card_pos.mp (by omega : 0 < #M)
    have hind_le := induce_edges_le_sub_two_of_centerPair hG.isLinear (hMsub p hpM)
    have hsub_ind : (G.induce V_set).edges ⊆ incEdgesSet G V_set := fun e he ↦ by
      rcases mem_induce_edges_iff.mp he with ⟨heG, heV⟩
      obtain ⟨z, hz⟩ := card_pos.mp (by rw [G.edge_card e heG]; decide)
      exact mem_incEdgesSet_iff.mpr ⟨heG, ⟨z, mem_inter.mpr ⟨hz, heV hz⟩⟩⟩
    have hinc_part : #(incEdgesSet G V_set) = #(G.induce V_set).edges + #E_out := by
      rw [← card_sdiff_add_card_eq_card hsub_ind, add_comm]
    have hdense := hG.mul_card_le_incEdgesSet V_set; omega
  have hzero : maxDisjointCenterPairs (G.restrict V_set) = 0 := by omega
  have hcp_empty := centerPairs_eq_empty_of_gamma_zero hzero
  have hcondA : ∀ e ∈ E_out, #(e ∩ U_set) = 2 ∧ #(e ∩ V_set) = 1 ∧
      IsCenterPair U_sub ((e ∩ U_set).subtype (· ∈ U_set)) ∧
      ∀ (v : V) (hv : v ∈ V_set), v ∈ e → IsKCenter (G.restrict V_set) 2 ⟨v, hv⟩ := fun e he ↦
    (hcb.1 e he).resolve_right fun ⟨_, _, hcpV, _⟩ ↦
      notMem_empty _ (hcp_empty ▸ mem_centerPairs_iff.mpr hcpV)
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (by omega : 0 < #V_set)
  obtain ⟨g₁, hg₁, _⟩ := exists_edge_out_notMem_of_twoConnected hG hdisj hUne h6 hx₀
  obtain ⟨hcU₁, hcV₁, hcp₁, _⟩ := hcondA g₁ hg₁
  obtain ⟨v₁, hv₁_eq⟩ := card_eq_one.mp hcV₁
  have hv₁ : v₁ ∈ V_set := (mem_inter.mp (hv₁_eq ▸ mem_singleton_self v₁)).2
  obtain ⟨g₂, hg₂, hv₁_not⟩ := exists_edge_out_notMem_of_twoConnected hG hdisj hUne h6 hv₁
  obtain ⟨_, hcV₂, hcp₂, _⟩ := hcondA g₂ hg₂
  obtain ⟨v₂, hv₂_eq⟩ := card_eq_one.mp hcV₂
  have hv₂_inter := hv₂_eq ▸ mem_singleton_self v₂
  have hv₁₂ : v₁ ≠ v₂ := fun h ↦ hv₁_not (h ▸ (mem_inter.mp hv₂_inter).1)
  have hg₁₂ : g₁ ≠ g₂ := fun h ↦ hv₁_not (h ▸ (mem_inter.mp (hv₁_eq ▸ mem_singleton_self v₁)).1)
  have hcp_ne : (g₁ ∩ U_set).subtype (· ∈ U_set) ≠ (g₂ ∩ U_set).subtype (· ∈ U_set) :=
    fun h ↦ hg₁₂ (subtype_inter_eq_imp_edge_eq hG.isLinear (hE_mem g₁ hg₁).1
      (hE_mem g₂ hg₂).1 hcU₁ h)
  have h2cp : 2 ≤ #(centerPairs U_sub) := by
    have hsub := insert_subset_iff.mpr ⟨mem_centerPairs_iff.mpr hcp₁,
      singleton_subset_iff.mpr (mem_centerPairs_iff.mpr hcp₂)⟩
    simpa [card_pair hcp_ne] using card_le_card hsub
  exact ⟨V_set, hdisj, hzero, hcondA, g₁, hg₁, g₂, hg₂, v₁, hv₁, v₂,
    (mem_inter.mp hv₂_inter).2, hv₁₂, hv₁_eq, hv₂_eq, hcp_ne, h2cp⟩

/-! ### 3. Zero-`γ(V)` Case for `C_4` -/

private lemma reach_in_sdiff_of_twoConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {V_set g₁ g₂ : Finset V} {v₁ v₂ : V}
    (hv₁ : v₁ ∈ V_set) (hv₁₂ : v₁ ≠ v₂) (hg₁_V : g₁ ∩ V_set = {v₁}) (hg₂_V : g₂ ∩ V_set = {v₂})
    (hE_out : ∀ e ∈ incEdgesSet G V_set \ (G.induce V_set).edges, e = g₁ ∨ e = g₂)
    {x : V} (hxV : x ∈ V_set) (hxv₂ : x ≠ v₂) :
    (G.restrict (V_set \ {v₂})).toHypergraph.VertReachable
      ⟨x, mem_sdiff.mpr ⟨hxV, mem_singleton.not.mpr hxv₂⟩⟩
      ⟨v₁, mem_sdiff.mpr ⟨hv₁, mem_singleton.not.mpr hv₁₂⟩⟩ := by
  let S := V_set \ {v₂}
  have hxS : x ∈ S := mem_sdiff.mpr ⟨hxV, mem_singleton.not.mpr hxv₂⟩
  have hv₁S : v₁ ∈ S := mem_sdiff.mpr ⟨hv₁, mem_singleton.not.mpr hv₁₂⟩
  let R_in := Relation.ReflTransGen (G.restrict S).toHypergraph.Adj ⟨x, hxS⟩
  have hrel_main : ∀ z : ↥({v₂}ᶜ : Finset V),
      Relation.ReflTransGen (G.restrict ({v₂}ᶜ : Finset V)).toHypergraph.Adj
        ⟨x, mem_compl.mpr (mem_singleton.not.mpr hxv₂)⟩ z →
      (∃ hz : z.1 ∈ S, R_in ⟨z.1, hz⟩) ∨ R_in ⟨v₁, hv₁S⟩ := fun z hrel ↦ by
    induction hrel with
    | refl => exact Or.inl ⟨hxS, Relation.ReflTransGen.refl⟩
    | @tail a b _ hadj ih =>
      rcases ih with ⟨haS, hRa⟩ | hRv₁
      · rcases hadj with ⟨s, hs, ha, hb⟩; rw [toHypergraph_edgeSet] at hs
        rcases hs with ⟨e', he', rfl⟩; let e := e'.map (Function.Embedding.subtype _)
        have hv₂_not : v₂ ∉ e := fun h ↦ by
          rcases mem_map.mp h with ⟨q, _, hq⟩; exact mem_compl.mp q.2 (mem_singleton.mpr hq)
        by_cases heV : e ⊆ V_set
        · have heS : e ⊆ S := fun w hw ↦
            mem_sdiff.mpr ⟨heV hw, mem_singleton.not.mpr fun h ↦ hv₂_not (h ▸ hw)⟩
          exact Or.inl ⟨heS (mem_map_of_mem _ hb), Relation.ReflTransGen.tail hRa
            ⟨_, coe_mem_toHypergraph_edgeSet.mpr (mem_restrict_of_subset
              (mem_edges_restrict_iff.mp he') heS),
              mem_coe.mpr (mem_subtype.mpr (mem_map_of_mem _ ha)),
              mem_coe.mpr (mem_subtype.mpr (mem_map_of_mem _ hb))⟩⟩
        · have he_out : e ∈ incEdgesSet G V_set \ (G.induce V_set).edges :=
            mem_sdiff.mpr ⟨mem_incEdgesSet_iff.mpr ⟨mem_edges_restrict_iff.mp he',
              ⟨a.1, mem_inter.mpr ⟨mem_map_of_mem _ ha, (mem_sdiff.mp haS).1⟩⟩⟩,
              fun h_ind ↦ heV (mem_induce_edges_iff.mp h_ind).2⟩
          have he_g₁ := (hE_out e he_out).resolve_right
            fun h ↦ hv₂_not (h ▸ (mem_inter.mp (hg₂_V ▸ mem_singleton_self v₂)).1)
          have ha_v₁ : a.1 = v₁ := by
            have hm : a.1 ∈ g₁ ∩ V_set :=
              he_g₁ ▸ mem_inter.mpr ⟨mem_map_of_mem _ ha, (mem_sdiff.mp haS).1⟩
            rwa [hg₁_V, mem_singleton] at hm
          exact Or.inr ((Subtype.ext ha_v₁ : (⟨a.1, haS⟩ : ↥S) = ⟨v₁, hv₁S⟩) ▸ hRa)
      · exact Or.inr hRv₁
  have hreach2 := ((hG.twoConnected v₂).2
    (by simp : (⟨x, mem_compl.mpr (mem_singleton.not.mpr hxv₂)⟩ : ↥({v₂}ᶜ : Finset V)) ∈ _)
    (by simp : (⟨v₁, mem_compl.mpr (mem_singleton.not.mpr hv₁₂)⟩ : ↥({v₂}ᶜ : Finset V)) ∈ _)).2.2
  rcases hrel_main ⟨v₁, mem_compl.mpr (mem_singleton.not.mpr hv₁₂)⟩ hreach2 with ⟨_, h⟩ | h <;>
    exact ⟨by simp, by simp, h⟩

private lemma c4_zero_gamma_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 8 → V}
    (hfU : (looseCycle 3 4).IsEmbed G fU) {V_set g₁ g₂ : Finset V}
    (hdisj : Disjoint (univ.image fU) V_set) (hzero : maxDisjointCenterPairs (G.restrict V_set) = 0)
    (hcondA : ∀ e ∈ incEdgesSet G V_set \ (G.induce V_set).edges, #(e ∩ univ.image fU) = 2 ∧
      #(e ∩ V_set) = 1 ∧
      IsCenterPair ((looseCycle 3 4).mapEquiv (equivOfEmbed fU (isEmbed_iff.mp hfU).1))
        ((e ∩ univ.image fU).subtype (· ∈ univ.image fU)) ∧
      ∀ (v : V) (hv : v ∈ V_set), v ∈ e → IsKCenter (G.restrict V_set) 2 ⟨v, hv⟩)
    (hg₁ : g₁ ∈ incEdgesSet G V_set \ (G.induce V_set).edges)
    (hg₂ : g₂ ∈ incEdgesSet G V_set \ (G.induce V_set).edges) {v₁ v₂ : V} (hv₁ : v₁ ∈ V_set)
    (hv₂ : v₂ ∈ V_set) (hv₁₂ : v₁ ≠ v₂) (hg₁_V : g₁ ∩ V_set = {v₁}) (hg₂_V : g₂ ∩ V_set = {v₂})
    (hcp_ne : (g₁ ∩ univ.image fU).subtype (· ∈ univ.image fU) ≠
      (g₂ ∩ univ.image fU).subtype (· ∈ univ.image fU)) : False := by
  let U_set := univ.image fU; have hfU_inj : Function.Injective fU := (isEmbed_iff.mp hfU).1
  let φU := equivOfEmbed fU hfU_inj; let U_sub := (looseCycle 3 4).mapEquiv φU
  let hisoU := (looseCycle 3 4).isoMapEquiv φU
  let cpU : Finset V → Finset ↥U_set := fun e ↦ (e ∩ U_set).subtype (· ∈ U_set)
  have hcp_sub : ({cpU g₁, cpU g₂} : Finset (Finset ↥U_set)) = centerPairs U_sub :=
    eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mem_centerPairs_iff.mpr (hcondA g₁ hg₁).2.2.1,
        singleton_subset_iff.mpr (mem_centerPairs_iff.mpr (hcondA g₂ hg₂).2.2.1)⟩)
      (by rw [← Iso.card_centerPairs_eq hisoU, card_centerPairs_looseCycle_four,
        card_pair hcp_ne])
  have hE_out_two : ∀ e ∈ incEdgesSet G V_set \ (G.induce V_set).edges, e = g₁ ∨ e = g₂ :=
    fun e he ↦ by
      have hm : cpU e ∈ ({cpU g₁, cpU g₂} : Finset (Finset ↥U_set)) :=
        hcp_sub ▸ mem_centerPairs_iff.mpr (hcondA e he).2.2.1
      have heG := (mem_incEdgesSet_iff.mp (mem_sdiff.mp he).1).1
      rcases mem_insert.mp hm with h1 | h2
      · exact Or.inl (subtype_inter_eq_imp_edge_eq hG.isLinear heG
          (mem_incEdgesSet_iff.mp (mem_sdiff.mp hg₁).1).1 (hcondA e he).1 h1)
      · exact Or.inr (subtype_inter_eq_imp_edge_eq hG.isLinear heG
          (mem_incEdgesSet_iff.mp (mem_sdiff.mp hg₂).1).1 (hcondA e he).1 (mem_singleton.mp h2))
  by_cases hall : ∀ e ∈ (G.induce V_set).edges, v₁ ∈ e ∨ v₂ ∈ e
  · have hnot_cp : ¬ IsCenterPair (G.induce V_set) {v₁, v₂} := by
      have hp_sub := insert_subset_iff.mpr ⟨hv₁, singleton_subset_iff.mpr hv₂⟩
      rw [← isCenterPair_subtype_restrict_iff_induce hp_sub]
      exact fun hp ↦ notMem_empty _ (centerPairs_eq_empty_of_gamma_zero hzero ▸
        mem_centerPairs_iff.mpr hp)
    rw [isCenterPair_pair_iff hv₁₂, not_and] at hnot_cp
    obtain ⟨s, hs, hv₁s, hv₂s⟩ := by_contra fun hn ↦ hnot_cp hn hall
    rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e₀, he₀_ind, rfl⟩
    have he₀G := (mem_induce_edges_iff.mp he₀_ind).1
    obtain ⟨v₃, hv₃₁, hv₃₂, he₀_eq⟩ := exists_third_of_two_mem_edge he₀G hv₁₂ hv₁s hv₂s
    have hv₃V : v₃ ∈ V_set := (mem_induce_edges_iff.mp he₀_ind).2 (by rw [he₀_eq]; simp)
    have hinc_sub : G.incEdges v₃ ⊆ {e₀} := fun e he ↦ by
      rw [mem_singleton]; rcases mem_incEdges_iff.mp he with ⟨heG, hv₃e⟩
      have he_ind : e ∈ (G.induce V_set).edges := by_contra fun he_not ↦ by
        rcases hE_out_two e (mem_sdiff.mpr ⟨mem_incEdgesSet_iff.mpr
            ⟨heG, ⟨v₃, mem_inter.mpr ⟨hv₃e, hv₃V⟩⟩⟩, he_not⟩) with he_g | he_g
        · exact hv₃₁ (mem_singleton.mp (hg₁_V ▸ he_g ▸ mem_inter.mpr ⟨hv₃e, hv₃V⟩))
        · exact hv₃₂ (mem_singleton.mp (hg₂_V ▸ he_g ▸ mem_inter.mpr ⟨hv₃e, hv₃V⟩))
      exact (hall e he_ind).elim
        (fun h ↦ hG.isLinear.eq_of_pair_subset heG he₀G hv₃₁ hv₃e h
          (by rw [he₀_eq]; simp) hv₁s)
        (fun h ↦ hG.isLinear.eq_of_pair_subset heG he₀G hv₃₂ hv₃e h
          (by rw [he₀_eq]; simp) hv₂s)
    have hdeg1 : G.degree v₃ ≤ 1 := by rw [degree_def]; simpa using card_le_card hinc_sub
    have hdeg2 := hG.two_le_degree v₃; omega
  · push Not at hall; obtain ⟨e₁, he₁_ind, hv₁_not_e₁, hv₂_not_e₁⟩ := hall
    rcases mem_induce_edges_iff.mp he₁_ind with ⟨he₁G, he₁V⟩; let S := V_set \ {v₂}
    have he₁S : e₁ ⊆ S := fun z hz ↦
      mem_sdiff.mpr ⟨he₁V hz, mem_singleton.not.mpr fun h ↦ hv₂_not_e₁ (h ▸ hz)⟩
    obtain ⟨x, hx_e₁⟩ := card_pos.mp (by rw [G.edge_card e₁ he₁G]; decide)
    have hreach := reach_in_sdiff_of_twoConnected hG hv₁ hv₁₂ hg₁_V hg₂_V hE_out_two
      (he₁V hx_e₁) (fun h ↦ hv₂_not_e₁ (h ▸ hx_e₁))
    obtain ⟨k, hk2, w, hw, hw_end⟩ := exists_isLinearPathSeq_from_edge_to_vertex
      (hG.isLinear.restrict S) (mem_restrict_of_subset he₁G he₁S)
      (fun h ↦ hv₁_not_e₁ (mem_subtype.mp h)) ⟨⟨x, he₁S hx_e₁⟩, mem_subtype.mpr hx_e₁, hreach⟩
    have hsymm_emb : hisoU.symm.toEmbedding = φU.symm.toEmbedding := by
      ext q; simp [hisoU, Iso.symm_toEquiv]
    have hq_mem : ∀ {g : Finset V}, g ∈ incEdgesSet G V_set \ (G.induce V_set).edges →
        (cpU g).map φU.symm.toEmbedding ∈ centerPairs (looseCycle 3 4) := fun {g} hg ↦ by
      rw [mem_centerPairs_iff, ← hsymm_emb, Iso.isCenterPair_map_iff hisoU.symm]
      exact (hcondA g hg).2.2.1
    have hq₁_mem := hq_mem hg₁; have hq₂_mem := hq_mem hg₂
    have hq_ne : (cpU g₁).map φU.symm.toEmbedding ≠ (cpU g₂).map φU.symm.toEmbedding := fun h ↦
      hcp_ne (Finset.map_injective φU.symm.toEmbedding h)
    rw [centerPairs_looseCycle_four_eq, mem_insert, mem_singleton] at hq₁_mem hq₂_mem
    obtain ⟨i₁', i₁, im, i₂, i₂', hi_nd, hq₁_eq, hq₂_eq, he_c4⟩ :
        ∃ i₁' i₁ im i₂ i₂' : Fin 8, ([i₁', i₁, im, i₂, i₂'] : List (Fin 8)).Nodup ∧
          (cpU g₁).map φU.symm.toEmbedding = {i₁', i₁} ∧
          (cpU g₂).map φU.symm.toEmbedding = {i₂, i₂'} ∧
          ({i₁, im, i₂} : Finset (Fin 8)) ∈ (looseCycle 3 4).edges := by
      rcases hq₁_mem with h1 | h1 <;> rcases hq₂_mem with h2 | h2
      · exact absurd (h1.trans h2.symm) hq_ne
      · exact ⟨4, 0, 1, 2, 6, by decide, h1 ▸ pair_comm 0 4, h2,
          by rw [edges_looseCycle_four]; simp⟩
      · exact ⟨6, 2, 1, 0, 4, by decide, h1 ▸ pair_comm 2 6, h2,
          by rw [edges_looseCycle_four, triple_perm_210]; simp⟩
      · exact absurd (h1.trans h2.symm) hq_ne
    have hcp_img : ∀ (e : Finset V) (a b : Fin 8),
        (cpU e).map φU.symm.toEmbedding = {a, b} → e ∩ U_set = {fU a, fU b} := fun e a b hq ↦ by
      have h2 := congrArg (Finset.map (Function.Embedding.subtype (· ∈ U_set)))
        (show cpU e = ({a, b} : Finset (Fin 8)).map φU.toEmbedding by
          simpa [Finset.map_map] using congrArg (Finset.map φU.toEmbedding) hq)
      rw [map_subtype_of_subset inter_subset_right] at h2
      simp only [Finset.map_insert, Finset.map_singleton] at h2; exact h2
    have mk_edge : ∀ {g : Finset V} {v : V} {a b : Fin 8},
        g ∈ incEdgesSet G V_set \ (G.induce V_set).edges → v ∈ V_set → a ≠ b →
        g ∩ V_set = {v} → g ∩ U_set = {fU a, fU b} → ({v, fU a, fU b} : Finset V) = g :=
      fun {g v a b} hg hv hab hgV hgU ↦ by
        have hnv : ∀ i, v ≠ fU i := fun i h ↦
          disjoint_left.mp hdisj (mem_image_of_mem fU (mem_univ i)) (h ▸ hv)
        exact eq_of_subset_of_card_le (insert_subset_iff.mpr
          ⟨(mem_inter.mp (hgV ▸ mem_singleton_self v)).1, insert_subset_iff.mpr
            ⟨(mem_inter.mp (hgU ▸ mem_insert_self _ _)).1, singleton_subset_iff.mpr
              (mem_inter.mp (hgU ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩⟩)
          (by rw [G.edge_card g (mem_incEdgesSet_iff.mp (mem_sdiff.mp hg).1).1,
            card_insert_of_notMem (by simp [hnv a, hnv b]), card_pair (hfU_inj.ne hab)])
    have hg₁_mem := mk_edge hg₁ hv₁ (fun h ↦ by simp [h] at hi_nd) hg₁_V (hcp_img g₁ i₁' i₁ hq₁_eq)
    have hg₂_mem := mk_edge hg₂ hv₂ (fun h ↦ by simp [h] at hi_nd) hg₂_V (hcp_img g₂ i₂ i₂' hq₂_eq)
    rcases (isLinearPathSeq_def _ _ _).mp hw with ⟨hwinj, hwed⟩
    have lift_edge : ∀ j : Fin k, ({(w ⟨2 * j.1, by omega⟩).1, (w ⟨2 * j.1 + 1, by omega⟩).1,
        (w ⟨2 * j.1 + 2, by omega⟩).1} : Finset V) ∈ G.edges := fun j ↦ by
      simpa [map_insert] using mem_edges_restrict_iff.mp (hwed j)
    let idx : Fin 5 → Fin (2 * k + 1) := fun i ↦ ⟨2 * k - 4 + i.1, by omega⟩
    let w₀ : Fin 5 → V := fun i ↦ (w (idx i)).1
    have hw₀_eq : ∀ (a : Fin 5) (b : ℕ) (hb : b < 2 * k + 1),
        2 * k - 4 + a.1 = b → w₀ a = (w ⟨b, hb⟩).1 := fun a b hb h ↦
      congrArg Subtype.val (congrArg w (Fin.ext (by dsimp [idx]; omega)))
    have hw₀4 : w₀ 4 = v₁ :=
      (hw₀_eq 4 (2 * k) (by omega) (by omega)).trans (congrArg Subtype.val hw_end)
    have he_w0 : ({w₀ 0, w₀ 1, w₀ 2} : Finset V) ∈ G.edges := by
      rw [hw₀_eq 0 (2 * (k - 2)) (by omega) (by omega),
        hw₀_eq 1 (2 * (k - 2) + 1) (by omega) (by omega),
        hw₀_eq 2 (2 * (k - 2) + 2) (by omega) (by omega)]
      exact lift_edge ⟨k - 2, by omega⟩
    have he_w1 : ({w₀ 2, w₀ 3, v₁} : Finset V) ∈ G.edges := by
      rw [← hw₀4, hw₀_eq 2 (2 * (k - 1)) (by omega) (by omega),
        hw₀_eq 3 (2 * (k - 1) + 1) (by omega) (by omega),
        hw₀_eq 4 (2 * (k - 1) + 2) (by omega) (by omega)]
      exact lift_edge ⟨k - 1, by omega⟩
    let L₁ : List V := [w₀ 0, w₀ 1, w₀ 2, w₀ 3, v₁]
    let L₂ : List V := [fU i₁', fU i₁, fU im, fU i₂, fU i₂']
    have hnd_L₁ : L₁.Nodup := by
      dsimp only [L₁]; rw [← hw₀4]
      exact (List.Nodup.map (fun a b hab ↦ Fin.ext (by
        have := congrArg Fin.val (hwinj (Subtype.ext hab)); dsimp [idx] at this; omega))
        (by decide : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup))
    have hL₁_V : ∀ z ∈ L₁, z ∈ V_set ∧ z ≠ v₂ := fun z hz ↦ by
      simp only [L₁, ← hw₀4, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨(mem_sdiff.mp (w _).2).1, mem_singleton.not.mp (mem_sdiff.mp (w _).2).2⟩
    have hL₂_U : ∀ z ∈ L₂, z ∈ U_set := fun z hz ↦ by
      simp only [L₂, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact mem_image_of_mem fU (mem_univ _)
    let L : List V := L₁ ++ L₂ ++ [v₂]
    have hnd_L : L.Nodup := by
      dsimp only [L]; rw [List.append_assoc, List.nodup_append]
      refine ⟨hnd_L₁, List.nodup_append.mpr ⟨(List.nodup_map_iff hfU_inj).mpr hi_nd,
        List.nodup_singleton v₂, fun y hy z hz ↦
          (List.mem_singleton.mp hz) ▸ disjoint_iff_ne.mp hdisj y (hL₂_U y hy) v₂ hv₂⟩,
        fun x hx y hy ↦ (List.mem_append.mp hy).elim
          (fun hy₂ ↦ (disjoint_iff_ne.mp hdisj y (hL₂_U y hy₂) x (hL₁_V x hx).1).symm)
          (fun hy₃ ↦ (List.mem_singleton.mp hy₃) ▸ (hL₁_V x hx).2)⟩
    exact hG.not_embeds_p5 <| (exists_isLinearPathSeq_iff_embeds_loosePath G 5).mp
      ⟨fun i ↦ L[i.1]'i.2, (isLinearPathSeq_def G 5 _).mpr ⟨fun_inj_of_nodup rfl hnd_L, fun j ↦ by
        fin_cases j
        · exact he_w0
        · exact he_w1
        · change ({v₁, fU i₁', fU i₁} : Finset V) ∈ G.edges
          exact hg₁_mem ▸ (mem_incEdgesSet_iff.mp (mem_sdiff.mp hg₁).1).1
        · change ({fU i₁, fU im, fU i₂} : Finset V) ∈ G.edges
          simpa using (isEmbed_iff.mp hfU).2.image_mem he_c4
        · change ({fU i₂, fU i₂', v₂} : Finset V) ∈ G.edges
          exact (triple_perm_120 v₂ (fU i₂) (fU i₂')).trans hg₂_mem ▸
            (mem_incEdgesSet_iff.mp (mem_sdiff.mp hg₂).1).1⟩⟩

/-! ### 4. Main Lemma 3.8 Theorems, Corollaries, and Errata Witnesses -/

/-- An extremal candidate `G` contains no vertex-disjoint copies of `P_4` (`loosePath 3 4`) and
`P_2` (`loosePath 3 2`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_p4_and_p2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 9 → V}
    (hfU : (loosePath 3 4).IsEmbed G fU) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) :
    ¬ Disjoint (Finset.univ.image fU) (Finset.univ.image fV) := by
  intro hdisjUV
  let φU := equivOfEmbed fU (isEmbed_iff.mp hfU).1
  let U_sub := (loosePath 3 4).mapEquiv φU
  have hno1U : ∀ u : ↥(Finset.univ.image fU), ¬ IsCenter U_sub u := fun u hc ↦ by
    have hc' := (isCenter_mapEquiv_iff φU).mp hc
    rw [isCenter_iff_forall_mem_edges
      (isLinear_toHypergraph_iff.mp (isLooseHypertree_loosePath (by decide) 4).isLinear)
      (isConnected_loosePath_three 4)] at hc'
    have h0 := hc' {0, 1, 2} (by rw [edges_loosePath_four]; simp)
    have h3 := hc' {6, 7, 8} (by rw [edges_loosePath_four]; simp)
    generalize φU.symm u = i at h0 h3; revert h0 h3; fin_cases i <;> decide
  have hcp_eq1 : #(centerPairs U_sub) = 1 := by
    rw [← Iso.card_centerPairs_eq (isoMapEquiv φU _), card_centerPairs_loosePath_four]
  have h2c_eq1 : #(twoCenters U_sub) = 1 := by
    rw [← Iso.card_twoCenters_eq (isoMapEquiv φU _), card_twoCenters_loosePath_four]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2le⟩ := reduce_to_zero_gamma_of_p2 hG
    ⟨fU 0, mem_image_of_mem fU (mem_univ 0)⟩ U_sub (mapEquiv_edges_subset_restrict hfU)
    ((Iso.isConnected_iff (isoMapEquiv φU _)).mp (isConnected_loosePath_three 4))
    hno1U (by rw [hcp_eq1, h2c_eq1]) (by rw [hcp_eq1, h2c_eq1]) hfV hdisjUV
  omega

/-- An extremal candidate `G` contains no vertex-disjoint copies of `C_4` (`looseCycle 3 4`)
and `P_2` (`loosePath 3 2`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_c4_and_p2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 8 → V}
    (hfU : (looseCycle 3 4).IsEmbed G fU) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) :
    ¬ Disjoint (Finset.univ.image fU) (Finset.univ.image fV) := by
  intro hdisjUV
  let φU := equivOfEmbed fU (isEmbed_iff.mp hfU).1
  let U_sub := (looseCycle 3 4).mapEquiv φU
  have hno1U : ∀ u : ↥(Finset.univ.image fU), ¬ IsCenter U_sub u := fun u hc ↦ by
    have hc' := (isCenter_mapEquiv_iff φU).mp hc
    rw [isCenter_iff_forall_mem_edges
      (isLinear_toHypergraph_iff.mp (looseCycle_isLinear (by decide) (by decide)))
      (isConnected_looseCycle (by decide) (by decide))] at hc'
    have h0 := hc' {0, 1, 2} (by rw [edges_looseCycle_four]; simp)
    have h2 := hc' {4, 5, 6} (by rw [edges_looseCycle_four]; simp)
    generalize φU.symm u = i at h0 h2; revert h0 h2; fin_cases i <;> decide
  have hcp_eq2 : #(centerPairs U_sub) = 2 := by
    rw [← Iso.card_centerPairs_eq (isoMapEquiv φU _), card_centerPairs_looseCycle_four]
  have h2c_eq0 : #(twoCenters U_sub) = 0 := by
    rw [← Iso.card_twoCenters_eq (isoMapEquiv φU _), card_twoCenters_looseCycle_four]
  obtain ⟨V_set, hdisj, hzero, hcondA, g₁, hg₁, g₂, hg₂, v₁, hv₁, v₂, hv₂, hv₁₂,
      hg₁_V, hg₂_V, hcp_ne, _⟩ :=
    reduce_to_zero_gamma_of_p2 hG ⟨fU 0, mem_image_of_mem fU (mem_univ 0)⟩
      U_sub (mapEquiv_edges_subset_restrict hfU)
      ((Iso.isConnected_iff (isoMapEquiv φU _)).mp
        (isConnected_looseCycle (by decide) (by decide)))
      hno1U (by rw [hcp_eq2, h2c_eq0]; decide) (by rw [hcp_eq2, h2c_eq0]; decide) hfV hdisjUV
  exact c4_zero_gamma_absurd hG hfU hdisj hzero hcondA hg₁ hg₂ hv₁ hv₂ hv₁₂ hg₁_V hg₂_V hcp_ne

private lemma isEmbed_and_image_subset_of_induce {V : Type*} [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) {F : UniformHypergraph 3 (Fin m)}
    (hconn : F.toHypergraph.IsConnected) {G : UniformHypergraph 3 V}
    {S : Finset V} {f : Fin m → V} (hf : F.IsEmbed (G.induce S) f) :
    F.IsEmbed G f ∧ Finset.univ.image f ⊆ S := by
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  refine ⟨isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦
    (mem_induce_edges_iff.mp (hhom.image_mem he)).1⟩, fun v hv ↦ ?_⟩
  rcases mem_image.mp hv with ⟨i, _, rfl⟩
  obtain ⟨j, hij⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) i
  obtain ⟨e, heF, hi⟩ := exists_mem_edges_of_ne_of_isConnected hconn hij
  exact (mem_induce_edges_iff.mp (hhom.image_mem heF)).2 (mem_image_of_mem f hi)

/-- Induced-subhypergraph avoidance for `P_4` and `P_2`: if `U_set` and `V_set` are disjoint,
then `G.induce U_set` and `G.induce V_set` cannot simultaneously embed `P_4` and `P_2`. -/
theorem IsExtremalCandidate.not_embeds_p4_and_p2_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {U_set V_set : Finset V}
    (hdisj : Disjoint U_set V_set) :
    ¬ ((loosePath 3 4).Embeds (G.induce U_set) ∧ (loosePath 3 2).Embeds (G.induce V_set)) := by
  rintro ⟨hU, hV⟩
  rcases embeds_iff.mp hU with ⟨fU, hfU⟩; rcases embeds_iff.mp hV with ⟨fV, hfV⟩
  obtain ⟨hfU', hU_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 4) hfU
  obtain ⟨hfV', hV_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 2) hfV
  exact hG.not_embeds_disjoint_p4_and_p2 hfU' hfV' (hdisj.mono hU_sub hV_sub)

/-- Induced-subhypergraph avoidance for `C_4` and `P_2`: if `U_set` and `V_set` are disjoint,
then `G.induce U_set` and `G.induce V_set` cannot simultaneously embed `C_4` and `P_2`. -/
theorem IsExtremalCandidate.not_embeds_c4_and_p2_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {U_set V_set : Finset V}
    (hdisj : Disjoint U_set V_set) :
    ¬ ((looseCycle 3 4).Embeds (G.induce U_set) ∧
      (loosePath 3 2).Embeds (G.induce V_set)) := by
  rintro ⟨hU, hV⟩
  rcases embeds_iff.mp hU with ⟨fU, hfU⟩; rcases embeds_iff.mp hV with ⟨fV, hfV⟩
  obtain ⟨hfU', hU_sub⟩ := isEmbed_and_image_subset_of_induce (by decide)
    (isConnected_looseCycle (by decide) (by decide)) hfU
  obtain ⟨hfV', hV_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 2) hfV
  exact hG.not_embeds_disjoint_c4_and_p2 hfU' hfV' (hdisj.mono hU_sub hV_sub)

/-- Discrepancy witness for `4`-edge loose stars: `γ(S_4) = 0` and `γ(S_4) ≠ 2`. -/
theorem maxDisjointCenterPairs_looseStarUniform_four_ne_two :
    maxDisjointCenterPairs (looseStarUniform 3 4) = 0 ∧
      maxDisjointCenterPairs (looseStarUniform 3 4) ≠ 2 := by
  have h0 := maxDisjointCenterPairs_looseStarUniform_of_three_le (k := 4) (by decide)
  exact ⟨h0, by omega⟩

/-- Discrepancy witness for the non-star vertex-count threshold: `15 * 5 < 11 * (5 + 2)`, whereas
`11 * (n + 2) < 15 * n` for every `n ≥ 6`. -/
theorem fourEdgeAvoidance_nonStar_threshold_witness :
    15 * 5 < 11 * (5 + 2) ∧ ∀ n : ℕ, 6 ≤ n → 11 * (n + 2) < 15 * n :=
  ⟨by decide, fun n hn ↦ by omega⟩

end Papers.arxiv_2601_19068
