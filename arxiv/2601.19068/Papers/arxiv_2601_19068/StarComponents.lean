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

public import Papers.arxiv_2601_19068.InducedP3

/-!
# Incidence Bounds for Non-Star Components, Disjoint `P_3`/`C_3`, and `P_2`-Deletion Stars

Formalization of Lemma 3.10, Corollary 3.11, and Lemma 3.12 of `arXiv:2601.19068v1`
(`main.tex:1053–1311`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_19068.IsExtremalCandidate.card_incEdgesSet_union_le_of_not_isStarSubgraph`:
  Lemma 3.10, bounding `#(incEdgesSet G (U_set ∪ V_set))` by
  `#(G.induce U_set).edges + #(G.induce V_set).edges + #(centerPairs (G.restrict U_set)) +`
  `#(centerPairs (G.restrict V_set))` for disjoint connected non-star subsets `U_set`, `V_set`.
- `Papers.arxiv_2601_19068.card_incEdgesSet_union_not_le_without_isConnected`: compiling
  counterexample in `extremalG0` showing that Lemma 3.10 fails without connectedness on `U, V`.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_disjoint_p3_and_p3`,
  `not_embeds_disjoint_p3_and_c3`, `not_embeds_disjoint_c3_and_c3`,
  `not_embeds_p3_and_p3_of_disjoint`, `not_embeds_p3_and_c3_of_disjoint`,
  `not_embeds_c3_and_c3_of_disjoint`: Corollary 3.11, excluding vertex-disjoint
  pairs of `P_3` or `C_3` in an extremal candidate `G`.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.not_embeds_disjoint_p2_and_graphL15`,
  `not_embeds_p2_and_graphL15_of_disjoint`, `not_embeds_disjoint_p2_and_p3`,
  `not_embeds_p2_and_p3_of_disjoint`, `not_embeds_disjoint_p2_and_c3`,
  `not_embeds_p2_and_c3_of_disjoint`, `isStarSubgraph_of_disjoint_isConnected`,
  `isStarSubgraph_of_mem_components_compl_p2`: Lemma 3.12, showing that every
  component after deleting an embedded `P_2` is a loose star.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 1053–1062:
    `IsExtremalCandidate.card_incEdgesSet_union_le_of_not_isStarSubgraph`,
    `card_incEdgesSet_union_not_le_without_isConnected`.
  - Lines 1063–1107: `IsExtremalCandidate.not_embeds_disjoint_p3_and_p3`,
    `not_embeds_disjoint_p3_and_c3`, `not_embeds_disjoint_c3_and_c3`,
    `not_embeds_p3_and_p3_of_disjoint`, `not_embeds_p3_and_c3_of_disjoint`,
    `not_embeds_c3_and_c3_of_disjoint`.
  - Lines 1118–1311: `IsExtremalCandidate.not_embeds_disjoint_p2_and_graphL15`,
    `not_embeds_p2_and_graphL15_of_disjoint`, `not_embeds_disjoint_p2_and_p3`,
    `not_embeds_p2_and_p3_of_disjoint`, `not_embeds_disjoint_p2_and_c3`,
    `not_embeds_p2_and_c3_of_disjoint`, `isStarSubgraph_of_disjoint_isConnected`,
    `isStarSubgraph_of_mem_components_compl_p2`.

## Formalization Notes

- `main.tex:1053–1055` (`\label{33}`, Lemma 3.10): the informal statement omits explicit
  connectedness hypotheses on `U` and `V`, although the proof invokes `\label{conpath}` and
  `|E(U)| ≥ 3` (requiring connected non-star subgraphs). Without connectedness, the inequality fails
  on `extremalG0` (which satisfies `IsExtremalCandidate extremalG0`), e.g. for
  `U_set = {0, 1, 5, 6}` and `V_set = {2, 3, 9, 10}`
  (`card_incEdgesSet_union_not_le_without_isConnected`); both `hconnU` and `hconnV` are included
  explicitly in `IsExtremalCandidate.card_incEdgesSet_union_le_of_not_isStarSubgraph` (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Embedding, Restriction, and Linearity Injection Helpers -/

section EmbeddingAndInjectionHelpers

private lemma subtype_map_of_subset {V : Type*} [DecidableEq V] {s S : Finset V} (hs : s ⊆ S) :
    (s.subtype (· ∈ S)).map (Function.Embedding.subtype _) = s := by
  ext w; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hws, rfl⟩ ↦ hws, fun hw ↦ ⟨w, hs hw, hw, rfl⟩⟩

private lemma injOn_subtype_inter_of_isLinear {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) (S : Finset V) :
    Set.InjOn (fun e ↦ (e ∩ S).subtype (· ∈ S))
      {e : Finset V | e ∈ G.edges ∧ #(e ∩ S) = 2} := fun e₁ h₁ e₂ h₂ hEq ↦ by
  dsimp only at hEq
  obtain ⟨x, y, hxy, hxy_eq⟩ := card_eq_two.mp h₁.2
  have hx₁ : x ∈ e₁ ∩ S := hxy_eq ▸ mem_insert_self x {y}
  have hy₁ : y ∈ e₁ ∩ S := hxy_eq ▸ mem_insert_of_mem (mem_singleton_self y)
  have hx₂ : x ∈ e₂ ∩ S := by
    have hm : (⟨x, (mem_inter.mp hx₁).2⟩ : ↥S) ∈ (e₂ ∩ S).subtype (· ∈ S) := by
      rw [← hEq]; exact mem_subtype.mpr hx₁
    exact mem_subtype.mp hm
  have hy₂ : y ∈ e₂ ∩ S := by
    have hm : (⟨y, (mem_inter.mp hy₁).2⟩ : ↥S) ∈ (e₂ ∩ S).subtype (· ∈ S) := by
      rw [← hEq]; exact mem_subtype.mpr hy₁
    exact mem_subtype.mp hm
  exact hlin.eq_of_pair_subset h₁.1 h₂.1 hxy
    (mem_inter.mp hx₁).1 (mem_inter.mp hy₁).1 (mem_inter.mp hx₂).1 (mem_inter.mp hy₂).1

private noncomputable def equivOfEmbed {V : Type*} [DecidableEq V] {m : ℕ}
    (f : Fin m → V) (hinj : Function.Injective f) : Fin m ≃ ↥(univ.image f) :=
  Equiv.ofBijective (fun i ↦ ⟨f i, mem_image_of_mem f (mem_univ i)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun q ↦ by rcases mem_image.mp q.2 with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩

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

private lemma isConnected_restrict_of_isEmbed {V : Type*} [DecidableEq V] {m : ℕ}
    {F : UniformHypergraph 3 (Fin m)} (hconnF : F.toHypergraph.IsConnected)
    {G : UniformHypergraph 3 V} {f : Fin m → V} (hf : F.IsEmbed G f) :
    (G.restrict (univ.image f)).toHypergraph.IsConnected := by
  let φ := equivOfEmbed f (isEmbed_iff.mp hf).1
  have hconn_sub := (Iso.isConnected_iff (isoMapEquiv φ F)).mp hconnF
  exact ⟨⟨hconn_sub.1.choose, by simp⟩, fun a _ b _ ↦ ⟨by simp, by simp,
    reflTransGen_edges_subset (mapEquiv_edges_subset_restrict hf)
      (hconn_sub.2 (by simp : a ∈ _) (by simp : b ∈ _)).2.2⟩⟩

private lemma embeds_restrict_of_isEmbed {V : Type*} [DecidableEq V] {m : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {G : UniformHypergraph 3 V} {f : Fin m → V}
    (hf : F.IsEmbed G f) : F.Embeds (G.restrict (univ.image f)) := by
  let φ := equivOfEmbed f (isEmbed_iff.mp hf).1
  refine embeds_iff.mpr ⟨φ, isEmbed_iff.mpr ⟨φ.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  simpa [Finset.map_eq_image] using
    mapEquiv_edges_subset_restrict hf (map_mem_mapEquiv_edges_iff.mpr he)

private lemma embeds_restrict_mono {r : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} {A B : Finset V} (hAB : A ⊆ B)
    (h : F.Embeds (G.restrict A)) : F.Embeds (G.restrict B) := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  let g : U → ↥B := fun u ↦ ⟨(f u).1, hAB (f u).2⟩
  refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr
    ⟨fun _ _ hEq ↦ hinj (Subtype.ext (congrArg (fun q : ↥B ↦ q.1) hEq)),
      isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have h1 := mem_edges_restrict_iff.mp (hhom.image_mem he)
  rw [mem_edges_restrict_iff]
  have hm : (e.image g).map (Function.Embedding.subtype _) =
      (e.image f).map (Function.Embedding.subtype _) := by
    simp only [Finset.map_eq_image, Finset.image_image]; rfl
  rwa [hm]

private lemma embeds_induce_of_embeds_restrict {V : Type*} [DecidableEq V] {m : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {G : UniformHypergraph 3 V} {S : Finset V}
    (h : F.Embeds (G.restrict S)) : F.Embeds (G.induce S) := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  have hsub : (G.restrict S).IsEmbed (G.induce S) Subtype.val := by
    refine isEmbed_iff.mpr ⟨Subtype.val_injective, isHom_iff.mpr fun e he ↦ ?_⟩
    rw [mem_induce_edges_iff]
    refine ⟨?_, fun v hv ↦ by rcases mem_image.mp hv with ⟨q, _, rfl⟩; exact q.2⟩
    simpa [Finset.map_eq_image] using mem_edges_restrict_iff.mp he
  exact (hsub.comp hf).embeds

private lemma isEmbed_and_image_subset_of_induce {V : Type*} [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) {F : UniformHypergraph 3 (Fin m)}
    (hconn : F.toHypergraph.IsConnected) {G : UniformHypergraph 3 V}
    {S : Finset V} {f : Fin m → V} (hf : F.IsEmbed (G.induce S) f) :
    F.IsEmbed G f ∧ univ.image f ⊆ S := by
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  refine ⟨isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦
    (mem_induce_edges_iff.mp (hhom.image_mem he)).1⟩, fun v hv ↦ ?_⟩
  rcases mem_image.mp hv with ⟨i, _, rfl⟩
  obtain ⟨j, hij⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) i
  obtain ⟨e, heF, hi⟩ := exists_mem_edges_of_ne_of_isConnected hconn hij
  exact (mem_induce_edges_iff.mp (hhom.image_mem heF)).2 (mem_image_of_mem f hi)

private lemma embeds_restrict_of_embeds_induce {V : Type*} [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) {F : UniformHypergraph 3 (Fin m)}
    (hconn : F.toHypergraph.IsConnected) {G : UniformHypergraph 3 V}
    {S : Finset V} (h : F.Embeds (G.induce S)) : F.Embeds (G.restrict S) := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  obtain ⟨hfG, hsub⟩ := isEmbed_and_image_subset_of_induce hm hconn hf
  exact embeds_restrict_mono hsub (embeds_restrict_of_isEmbed hfG)

private lemma not_isStarSubgraph_of_embeds_p3_or_c3 {W : Type*} [Finite W] [DecidableEq W]
    {H : UniformHypergraph 3 W} (hlin : H.IsLinear) (hconn : H.toHypergraph.IsConnected)
    (h : (loosePath 3 3).Embeds H ∨ (looseCycle 3 3).Embeds H) :
    ¬ IsStarSubgraph H := by
  rw [isStarSubgraph_iff_not_embeds_p3_c3 hlin hconn, not_and_or, not_not, not_not]
  exact h

private lemma reflTransGen_restrict_mono {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {A B : Finset V} (hAB : A ⊆ B) {a b : ↥A}
    (hrel : Relation.ReflTransGen (G.restrict A).toHypergraph.Adj a b) :
    Relation.ReflTransGen (G.restrict B).toHypergraph.Adj ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := by
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ hadj ih =>
    rcases hadj with ⟨s, hs, hus, hvs⟩; rw [toHypergraph_edgeSet] at hs
    rcases hs with ⟨f, hf, rfl⟩
    let emb : ↥A ↪ V := Function.Embedding.subtype _
    have hfG : f.map emb ∈ G.edges := mem_edges_restrict_iff.mp hf
    let f' := (f.map emb).subtype (· ∈ B)
    have hf' : f' ∈ (G.restrict B).edges := by
      rw [mem_edges_restrict_iff, subtype_map_of_subset fun z hz ↦ by
        rcases mem_map.mp hz with ⟨q, _, rfl⟩; exact hAB q.2]
      exact hfG
    refine Relation.ReflTransGen.tail ih ⟨_, coe_mem_toHypergraph_edgeSet.mpr hf',
      mem_coe.mpr (mem_subtype.mpr (mem_map_of_mem emb (mem_coe.mp hus))),
      mem_coe.mpr (mem_subtype.mpr (mem_map_of_mem emb (mem_coe.mp hvs)))⟩

private lemma vertReachable_restrict_mono {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {A B : Finset V} (hAB : A ⊆ B) {a b : ↥A}
    (hr : (G.restrict A).toHypergraph.VertReachable a b) :
    (G.restrict B).toHypergraph.VertReachable ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ :=
  ⟨by simp, by simp, reflTransGen_restrict_mono hAB hr.2.2⟩

private lemma isConnected_restrict_union_edge {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {U_set e : Finset V}
    (hconnU : (G.restrict U_set).toHypergraph.IsConnected) (heG : e ∈ G.edges)
    (hne : (e ∩ U_set).Nonempty) :
    (G.restrict (U_set ∪ e)).toHypergraph.IsConnected := by
  let U' := U_set ∪ e
  obtain ⟨u₀, hu₀⟩ := hne
  have hu₀e := (mem_inter.mp hu₀).1; have hu₀U := (mem_inter.mp hu₀).2
  have hu₀' : (⟨u₀, mem_union_left _ hu₀U⟩ : ↥U') ∈ (G.restrict U').toHypergraph.vertexSet := by
    simp
  have heR : e.subtype (· ∈ U') ∈ (G.restrict U').edges := by
    rw [mem_edges_restrict_iff, subtype_map_of_subset subset_union_right]; exact heG
  have hreach0 : ∀ z : ↥U',
      (G.restrict U').toHypergraph.VertReachable ⟨u₀, mem_union_left _ hu₀U⟩ z := fun ⟨z, hz⟩ ↦ by
    rcases mem_union.mp hz with hzU | hze
    · exact vertReachable_restrict_mono subset_union_left
        (hconnU.2 (by simp : (⟨u₀, hu₀U⟩ : ↥U_set) ∈ _) (by simp : (⟨z, hzU⟩ : ↥U_set) ∈ _))
    · exact Hypergraph.VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet.mpr heR)
        (mem_coe.mpr (mem_subtype.mpr hu₀e)) (mem_coe.mpr (mem_subtype.mpr hze))
  exact ⟨⟨_, hu₀'⟩, fun x _ y _ ↦ (hreach0 x).symm.trans (hreach0 y)⟩

end EmbeddingAndInjectionHelpers

/-! ### 2. Lemma 3.10: Incidence Bound for Disjoint Connected Non-Stars -/

section Lemma310

private lemma exists_p3_of_one_inter_not_isCenter {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {U_set e : Finset V}
    (hconnU : (G.restrict U_set).toHypergraph.IsConnected)
    (hnsU : ¬ IsStarSubgraph (G.restrict U_set))
    (heG : e ∈ G.edges) (hc1 : #(e ∩ U_set) = 1) :
    (loosePath 3 3).Embeds (G.restrict (U_set ∪ e)) := by
  let U' := U_set ∪ e
  obtain ⟨u₀, hu₀_eq⟩ := card_eq_one.mp hc1
  have hu₀m : u₀ ∈ e ∩ U_set := hu₀_eq ▸ mem_singleton_self u₀
  have hu₀e := (mem_inter.mp hu₀m).1; have hu₀U := (mem_inter.mp hu₀m).2
  have hnc : ¬ IsCenter (G.restrict U_set) ⟨u₀, hu₀U⟩ := fun hc ↦
    hnsU ((isStarSubgraph_iff_exists_isCenter (hG.isLinear.restrict U_set) hconnU).mpr
      ⟨⟨u₀, hu₀U⟩, hc⟩)
  rw [isCenter_iff_forall_mem_edges (hG.isLinear.restrict U_set) hconnU] at hnc
  push Not at hnc
  obtain ⟨f₀, hf₀, hu₀_not_f₀⟩ := hnc
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (by rw [(G.restrict U_set).edge_card f₀ hf₀]; decide)
  obtain ⟨k, hk2, w, hw, hw_end⟩ := exists_isLinearPathSeq_from_edge_to_vertex
    (hG.isLinear.restrict U_set) hf₀ hu₀_not_f₀
    ⟨x₀, hx₀, hconnU.2 (by simp) (by simp)⟩
  rcases (isLinearPathSeq_def _ _ _).mp hw with ⟨hwinj, hwed⟩
  have hsdiff : #(e \ {u₀}) = 2 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hu₀e), G.edge_card e heG, card_singleton]
  obtain ⟨a, b, hab, hsdiff_eq⟩ := card_eq_two.mp hsdiff
  have ha_m := mem_sdiff.mp (hsdiff_eq ▸ mem_insert_self a {b})
  have hb_m := mem_sdiff.mp (hsdiff_eq ▸ mem_insert_of_mem (mem_singleton_self b))
  have hae := ha_m.1; have hau := mem_singleton.not.mp ha_m.2
  have hbe := hb_m.1; have hbu := mem_singleton.not.mp hb_m.2
  have haU : a ∉ U_set := fun h ↦ hau (mem_singleton.mp (hu₀_eq ▸ mem_inter.mpr ⟨hae, h⟩))
  have hbU : b ∉ U_set := fun h ↦ hbu (mem_singleton.mp (hu₀_eq ▸ mem_inter.mpr ⟨hbe, h⟩))
  have he_eq : e = {u₀, a, b} := by
    rw [← insert_erase hu₀e, ← sdiff_singleton_eq_erase u₀ e, hsdiff_eq]
  let idx : Fin 5 → Fin (2 * k + 1) := fun i ↦ ⟨2 * k - 4 + i.1, by omega⟩
  have hidx_inj : Function.Injective idx := fun i j h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [idx] at this; omega)
  let seq : Fin 7 → ↥U' := fun i ↦
    if h : i.1 < 5 then ⟨(w (idx ⟨i.1, h⟩)).1, mem_union_left _ (w _).2⟩
    else if i.1 = 5 then ⟨a, mem_union_right _ hae⟩
    else ⟨b, mem_union_right _ hbe⟩
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    by_cases hi : i.1 < 5 <;> by_cases hj : j.1 < 5
    · have hval := congrArg Subtype.val hij
      simp only [seq, hi, hj, ↓reduceDIte] at hval
      exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) (hidx_inj (hwinj (Subtype.ext hval))))
    · have hval := congrArg Subtype.val hij
      simp only [seq, hi, hj, ↓reduceDIte] at hval
      split_ifs at hval <;> dsimp only at hval
      · exact (haU (hval ▸ (w _).2)).elim
      · exact (hbU (hval ▸ (w _).2)).elim
    · have hval := congrArg Subtype.val hij
      simp only [seq, hi, hj, ↓reduceDIte] at hval
      split_ifs at hval <;> dsimp only at hval
      · exact (haU (hval.symm ▸ (w _).2)).elim
      · exact (hbU (hval.symm ▸ (w _).2)).elim
    · have hval := congrArg Subtype.val hij
      simp only [seq, hi, hj, ↓reduceDIte] at hval
      by_cases hi5 : i.1 = 5 <;> by_cases hj5 : j.1 = 5 <;>
        simp only [hi5, hj5, ↓reduceIte] at hval
      · exact Fin.ext (by omega)
      · exact (hab hval).elim
      · exact (hab hval.symm).elim
      · have := i.2; have := j.2; exact Fin.ext (by omega)
  have hseq_lt5 : ∀ r : Fin 5, (seq ⟨r.1, by omega⟩).1 = (w (idx r)).1 := fun r ↦ by
    simp [seq, r.2]
  have hseq0 : (seq 0).1 = (w (idx 0)).1 := hseq_lt5 0
  have hseq1 : (seq 1).1 = (w (idx 1)).1 := hseq_lt5 1
  have hseq2 : (seq 2).1 = (w (idx 2)).1 := hseq_lt5 2
  have hseq3 : (seq 3).1 = (w (idx 3)).1 := hseq_lt5 3
  have hseq4' : (seq 4).1 = (w (idx 4)).1 := hseq_lt5 4
  have hseq4 : (seq 4).1 = u₀ := by
    rw [hseq4']
    have heq : idx 4 = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
    rw [heq, hw_end]
  have hlift : ∀ j : Fin k,
      ({(w ⟨2 * j.1, by omega⟩).1, (w ⟨2 * j.1 + 1, by omega⟩).1,
        (w ⟨2 * j.1 + 2, by omega⟩).1} : Finset V) ∈ G.edges := fun j ↦ by
    simpa [map_insert] using mem_edges_restrict_iff.mp (hwed j)
  have hedge : ∀ j : Fin 3,
      ({seq ⟨2 * j.1, by omega⟩, seq ⟨2 * j.1 + 1, by omega⟩,
        seq ⟨2 * j.1 + 2, by omega⟩} : Finset ↥U') ∈ (G.restrict U').edges := by
    intro j; rw [mem_edges_restrict_iff]; simp only [map_insert, map_singleton,
      Function.Embedding.coe_subtype]
    fin_cases j
    · change ({(seq 0).1, (seq 1).1, (seq 2).1} : Finset V) ∈ G.edges
      rw [hseq0, hseq1, hseq2]
      have e0 : idx 0 = ⟨2 * (k - 2), by omega⟩ := Fin.ext (by dsimp [idx]; omega)
      have e1 : idx 1 = ⟨2 * (k - 2) + 1, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
      have e2 : idx 2 = ⟨2 * (k - 2) + 2, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
      rw [e0, e1, e2]; exact hlift ⟨k - 2, by omega⟩
    · change ({(seq 2).1, (seq 3).1, (seq 4).1} : Finset V) ∈ G.edges
      rw [hseq2, hseq3, hseq4']
      have e2 : idx 2 = ⟨2 * (k - 1), by omega⟩ := Fin.ext (by dsimp [idx]; omega)
      have e3 : idx 3 = ⟨2 * (k - 1) + 1, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
      have e4 : idx 4 = ⟨2 * (k - 1) + 2, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
      rw [e2, e3, e4]; exact hlift ⟨k - 1, by omega⟩
    · change ({(seq 4).1, (seq 5).1, (seq 6).1} : Finset V) ∈ G.edges
      rw [hseq4]
      simpa [seq, ← he_eq] using heG
  exact (exists_isLinearPathSeq_iff_embeds_loosePath (G.restrict U') 3).mp
    ⟨seq, (isLinearPathSeq_def _ _ _).mpr ⟨hseq_inj, hedge⟩⟩

private lemma exists_p3_of_two_inter_not_isCenterPair {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {U_set e : Finset V}
    (hconnU : (G.restrict U_set).toHypergraph.IsConnected)
    (heG : e ∈ G.edges) (hc2 : #(e ∩ U_set) = 2)
    (hnp : ¬ IsCenterPair (G.restrict U_set) ((e ∩ U_set).subtype (· ∈ U_set))) :
    (loosePath 3 3).Embeds (G.restrict (U_set ∪ e)) := by
  let U' := U_set ∪ e
  obtain ⟨x₁, x₂, hx₁₂, hx_eq⟩ := card_eq_two.mp hc2
  have hx₁m := hx_eq ▸ mem_insert_self x₁ {x₂}
  have hx₂m := hx_eq ▸ mem_insert_of_mem (mem_singleton_self x₂)
  have hx₁e := (mem_inter.mp hx₁m).1; have hx₁U := (mem_inter.mp hx₁m).2
  have hx₂e := (mem_inter.mp hx₂m).1; have hx₂U := (mem_inter.mp hx₂m).2
  have hsdiff : #(e \ U_set) = 1 := by
    have := card_inter_add_card_sdiff e U_set; rw [G.edge_card e heG, hc2] at this; omega
  obtain ⟨a, ha_eq⟩ := card_eq_one.mp hsdiff
  have ha_m := mem_sdiff.mp (ha_eq ▸ mem_singleton_self a)
  have hae := ha_m.1; have haU := ha_m.2
  have he_eq : e = {a, x₁, x₂} := by
    have hunion : (e ∩ U_set) ∪ (e \ U_set) = e := by
      ext z; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    rw [← hunion, hx_eq, ha_eq]
    ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have hsubU : ({x₁, x₂} : Finset V) ⊆ U_set := fun z hz ↦ by
    rcases mem_insert.mp hz with rfl | hz' <;> [exact hx₁U; exact mem_singleton.mp hz' ▸ hx₂U]
  rw [hx_eq, isCenterPair_subtype_restrict_iff_induce hsubU, isCenterPair_pair_iff hx₁₂] at hnp
  have hnadj : ∀ f ∈ (G.induce U_set).edges, ¬ (x₁ ∈ f ∧ x₂ ∈ f) := fun f hf ⟨h1, h2⟩ ↦ by
    rcases mem_induce_edges_iff.mp hf with ⟨hfG, hfU⟩
    exact haU (hfU (hlin.eq_of_pair_subset heG hfG hx₁₂ hx₁e hx₂e h1 h2 ▸ hae))
  push Not at hnp
  obtain ⟨f₀, hf₀, hx₁_f₀, hx₂_f₀⟩ := hnp fun ⟨s, hs, h1, h2⟩ ↦ by
    rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨f, hf, rfl⟩; exact hnadj f hf ⟨h1, h2⟩
  rcases mem_induce_edges_iff.mp hf₀ with ⟨hf₀G, hf₀U⟩
  obtain ⟨z₀, hz₀⟩ := card_pos.mp (by rw [G.edge_card f₀ hf₀G]; decide)
  let P : ↥U_set → Prop := fun q ↦ q.1 = x₁ ∨ q.1 = x₂ ∨
    ∃ h ∈ (G.induce U_set).edges, (x₁ ∈ h ∨ x₂ ∈ h) ∧ q.1 ∈ h
  obtain ⟨f₁, hf₁, f₂, hf₂, z₂, h12, hx₁_f₂, hx₂_f₂, hz₂_f₁, hz₂_f₂⟩ :
      ∃ f₁ ∈ (G.induce U_set).edges, ∃ f₂ ∈ (G.induce U_set).edges, ∃ z₂ : V,
        (x₁ ∈ f₁ ∨ x₂ ∈ f₁) ∧ x₁ ∉ f₂ ∧ x₂ ∉ f₂ ∧ z₂ ∈ f₁ ∧ z₂ ∈ f₂ := by
    by_cases hPz₀ : P ⟨z₀, hf₀U hz₀⟩
    · rcases hPz₀ with h1 | h2 | ⟨f₁, hf₁, h12, hz₀₁⟩
      · exact absurd (h1 ▸ hz₀) hx₁_f₀
      · exact absurd (h2 ▸ hz₀) hx₂_f₀
      · exact ⟨f₁, hf₁, f₀, hf₀, z₀, h12, hx₁_f₀, hx₂_f₀, hz₀₁, hz₀⟩
    · obtain ⟨q₁, q₂, hPq₁, hnotPq₂, ⟨s, hs, hq₁s, hq₂s⟩⟩ := exists_adj_boundary
        (hconnU.2 (by simp : (⟨x₁, hx₁U⟩ : ↥U_set) ∈ _)
          (by simp : (⟨z₀, hf₀U hz₀⟩ : ↥U_set) ∈ _)).2.2 (Or.inl rfl) hPz₀
      rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨f₂', hf₂', rfl⟩
      let f₂ := f₂'.map (Function.Embedding.subtype _)
      have hf₂ : f₂ ∈ (G.induce U_set).edges := mem_induce_edges_iff.mpr
        ⟨mem_edges_restrict_iff.mp hf₂',
          fun _ hw ↦ by rcases mem_map.mp hw with ⟨p, _, rfl⟩; exact p.2⟩
      have hnot12 : ¬ (x₁ ∈ f₂ ∨ x₂ ∈ f₂) := fun h12 ↦
        hnotPq₂ (Or.inr (Or.inr ⟨f₂, hf₂, h12, mem_map_of_mem _ hq₂s⟩))
      have hq₁_f₂ : q₁.1 ∈ f₂ := mem_map_of_mem _ hq₁s
      rcases hPq₁ with h1 | h2 | ⟨f₁, hf₁, h12, hq₁_f₁⟩
      · exact absurd (Or.inl (h1 ▸ hq₁_f₂)) hnot12
      · exact absurd (Or.inr (h2 ▸ hq₁_f₂)) hnot12
      · exact ⟨f₁, hf₁, f₂, hf₂, q₁.1, h12, fun h ↦ hnot12 (Or.inl h),
          fun h ↦ hnot12 (Or.inr h), hq₁_f₁, hq₁_f₂⟩
  rcases mem_induce_edges_iff.mp hf₁ with ⟨hf₁G, hf₁U⟩
  rcases mem_induce_edges_iff.mp hf₂ with ⟨hf₂G, hf₂U⟩
  obtain ⟨y₀, y₁, hy_set, hy₀₁, hy₁_f₁, hy₀_f₁, hy₀_f₂, hy₁_f₂⟩ :
      ∃ y₀ y₁ : V, ({y₀, y₁} : Finset V) = {x₁, x₂} ∧ y₀ ≠ y₁ ∧
        y₁ ∈ f₁ ∧ y₀ ∉ f₁ ∧ y₀ ∉ f₂ ∧ y₁ ∉ f₂ := h12.elim
    (fun h ↦ ⟨x₂, x₁, by ext w; simp [or_comm], hx₁₂.symm, h,
      fun h' ↦ hnadj f₁ hf₁ ⟨h, h'⟩, hx₂_f₂, hx₁_f₂⟩)
    (fun h ↦ ⟨x₁, x₂, rfl, hx₁₂, h, fun h' ↦ hnadj f₁ hf₁ ⟨h', h⟩, hx₁_f₂, hx₂_f₂⟩)
  have hy₁_ne_z₂ : y₁ ≠ z₂ := fun h ↦ hy₁_f₂ (h ▸ hz₂_f₂)
  have hf₁₂_ne : f₁ ≠ f₂ := fun h ↦ hy₁_f₂ (h ▸ hy₁_f₁)
  obtain ⟨z₁, hz₁_y₁, hz₁_z₂, hf₁_eq⟩ := exists_third_of_two_mem_edge hf₁G hy₁_ne_z₂ hy₁_f₁ hz₂_f₁
  obtain ⟨z₃, z₄, hz₃₄, hz₃_z₂, hz₄_z₂, hf₂_eq⟩ := exists_other_two_of_mem_edge hf₂G hz₂_f₂
  have hdisj₁₂ : ∀ w ∈ f₂, w ∈ f₁ → w = z₂ := fun w hw₂ hw₁ ↦ by_contra fun hwz₂ ↦
    hf₁₂_ne (hlin.eq_of_pair_subset hf₁G hf₂G hwz₂ hw₁ hz₂_f₁ hw₂ hz₂_f₂)
  have hz₃_f₁ : z₃ ∉ f₁ := fun h ↦ hz₃_z₂ (hdisj₁₂ z₃ (by rw [hf₂_eq]; simp) h)
  have hz₄_f₁ : z₄ ∉ f₁ := fun h ↦ hz₄_z₂ (hdisj₁₂ z₄ (by rw [hf₂_eq]; simp) h)
  have hnd6 : ([y₀, y₁, z₁, z₂, z₃, z₄] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hy₀₁, fun h ↦ hy₀_f₁ (h ▸ by rw [hf₁_eq]; simp), fun h ↦ hy₀_f₂ (h ▸ hz₂_f₂),
        fun h ↦ hy₀_f₂ (h ▸ by rw [hf₂_eq]; simp), fun h ↦ hy₀_f₂ (h ▸ by rw [hf₂_eq]; simp)⟩,
      ⟨hz₁_y₁.symm, hy₁_ne_z₂, fun h ↦ hz₃_f₁ (h ▸ hy₁_f₁), fun h ↦ hz₄_f₁ (h ▸ hy₁_f₁)⟩,
      ⟨hz₁_z₂, fun h ↦ hz₃_f₁ (h ▸ by rw [hf₁_eq]; simp),
        fun h ↦ hz₄_f₁ (h ▸ by rw [hf₁_eq]; simp)⟩, ⟨hz₃_z₂.symm, hz₄_z₂.symm⟩, hz₃₄⟩
  have hmemU6 : ∀ z ∈ ([y₀, y₁, z₁, z₂, z₃, z₄] : List V), z ∈ U_set := fun z hz ↦ by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsubU (hy_set ▸ mem_insert_self _ _)
    · exact hsubU (hy_set ▸ mem_insert_of_mem (mem_singleton_self _))
    · exact hf₁U (by rw [hf₁_eq]; simp)
    · exact hf₁U hz₂_f₁
    · exact hf₂U (by rw [hf₂_eq]; simp)
    · exact hf₂U (by rw [hf₂_eq]; simp)
  have hnd7 : ([a, y₀, y₁, z₁, z₂, z₃, z₄] : List V).Nodup :=
    List.nodup_cons.mpr ⟨fun ha6 ↦ haU (hmemU6 a ha6), hnd6⟩
  have hy₀_U' : y₀ ∈ U' := mem_union_left _ (hmemU6 y₀ (by simp))
  have hy₁_U' : y₁ ∈ U' := mem_union_left _ (hmemU6 y₁ (by simp))
  have hz₁_U' : z₁ ∈ U' := mem_union_left _ (hmemU6 z₁ (by simp))
  have hz₂_U' : z₂ ∈ U' := mem_union_left _ (hmemU6 z₂ (by simp))
  have hz₃_U' : z₃ ∈ U' := mem_union_left _ (hmemU6 z₃ (by simp))
  have hz₄_U' : z₄ ∈ U' := mem_union_left _ (hmemU6 z₄ (by simp))
  let L : List ↥U' := [⟨a, mem_union_right _ hae⟩, ⟨y₀, hy₀_U'⟩, ⟨y₁, hy₁_U'⟩,
    ⟨z₁, hz₁_U'⟩, ⟨z₂, hz₂_U'⟩, ⟨z₃, hz₃_U'⟩, ⟨z₄, hz₄_U'⟩]
  have hL_nd : L.Nodup :=
    (List.nodup_map_iff Subtype.val_injective).mp hnd7
  have he_ay : ({a, y₀, y₁} : Finset V) = e := by
    calc ({a, y₀, y₁} : Finset V) = insert a {y₀, y₁} := rfl
      _ = insert a {x₁, x₂} := congrArg (insert a) hy_set
      _ = e := he_eq.symm
  refine (exists_isLinearPathSeq_iff_embeds_loosePath (G.restrict U') 3).mp
    ⟨fun i ↦ L[i.1]'i.2, (isLinearPathSeq_def _ _ _).mpr ⟨fun_inj_of_nodup rfl hL_nd, fun j ↦ ?_⟩⟩
  rw [mem_edges_restrict_iff]
  simp only [map_insert, map_singleton, Function.Embedding.coe_subtype]
  fin_cases j
  · simpa [L, he_ay] using heG
  · simpa [L, ← hf₁_eq] using hf₁G
  · simpa [L, ← hf₂_eq] using hf₂G

private lemma one_sided_isCenterPair_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {U_set V_set e : Finset V}
    (hdisj : Disjoint U_set V_set)
    (hconnU : (G.restrict U_set).toHypergraph.IsConnected)
    (hconnV : (G.restrict V_set).toHypergraph.IsConnected)
    (hnsU : ¬ IsStarSubgraph (G.restrict U_set))
    (hnsV : ¬ IsStarSubgraph (G.restrict V_set))
    (heG : e ∈ G.edges) (hneU : (e ∩ U_set).Nonempty)
    (he_notU : ¬ e ⊆ U_set) (hdisjV : Disjoint e V_set) :
    #(e ∩ U_set) = 2 ∧ IsCenterPair (G.restrict U_set) ((e ∩ U_set).subtype (· ∈ U_set)) := by
  by_contra hnot
  let U' := U_set ∪ e
  have hP2 : (loosePath 3 2).Embeds (G.restrict V_set) :=
    exists_isEmbed_loosePath_two_of_not_isStarSubgraph (hG.isLinear.restrict V_set) hconnV hnsV
  have hdisj' : Disjoint U' V_set := disjoint_union_left.mpr ⟨hdisj, hdisjV⟩
  have hconnU' : (G.restrict U').toHypergraph.IsConnected :=
    isConnected_restrict_union_edge hconnU heG hneU
  have h3_le : 3 ≤ #(G.induce U_set).edges := by
    rw [← card_edges_restrict]
    exact three_le_card_edges_of_not_isStarSubgraph (hG.isLinear.restrict U_set) hconnU hnsU
  have hsub_ind : (G.induce U_set).edges ⊂ (G.induce U').edges := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun f hf ↦ ?_, fun hEq ↦ ?_⟩
    · rcases mem_induce_edges_iff.mp hf with ⟨hfG, hfU⟩
      exact mem_induce_edges_iff.mpr ⟨hfG, hfU.trans subset_union_left⟩
    · have heU' : e ∈ (G.induce U').edges := mem_induce_edges_iff.mpr ⟨heG, subset_union_right⟩
      rw [← hEq, mem_induce_edges_iff] at heU'
      exact he_notU heU'.2
  have h4_le : 4 ≤ #(G.restrict U').edges := by
    rw [card_edges_restrict]
    have hlt := card_lt_card hsub_ind
    omega
  have hc_pos : 1 ≤ #(e ∩ U_set) := card_pos.mpr hneU
  have hc_lt3 : #(e ∩ U_set) < 3 := by
    by_contra hge
    have he3 : #e = 3 := G.edge_card e heG
    have heq : e ∩ U_set = e := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact he_notU (heq ▸ inter_subset_right)
  have hP3 : (loosePath 3 3).Embeds (G.restrict U') := by
    rcases (by omega : #(e ∩ U_set) = 1 ∨ #(e ∩ U_set) = 2) with hc1 | hc2
    · exact exists_p3_of_one_inter_not_isCenter hG hconnU hnsU heG hc1
    · exact exists_p3_of_two_inter_not_isCenterPair hG.isLinear hconnU heG hc2
        (fun hcp ↦ hnot ⟨hc2, hcp⟩)
  have hiso := hG.isIso_loosePath_three_of_disjoint_isConnected hdisj' hconnU' hP3 hP2
  rcases isIso_iff.mp hiso with ⟨φ⟩
  have hcard3 : #(G.restrict U').edges = 3 := by
    rw [φ.card_edges_eq, card_edges_loosePath (by decide) 3]
  omega

/-- For two vertex-disjoint connected non-star induced subhypergraphs `G[U_set]` and `G[V_set]`
in an extremal candidate `G`,
`|E(U_set ∪ V_set)| ≤ |E_3(U_set)| + |E_3(V_set)| + a(U_set) + a(V_set)`. -/
theorem IsExtremalCandidate.card_incEdgesSet_union_le_of_not_isStarSubgraph
    {V : Type*} [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    (hG : IsExtremalCandidate G) {U_set V_set : Finset V}
    (hdisj : Disjoint U_set V_set)
    (hconnU : (G.restrict U_set).toHypergraph.IsConnected)
    (hconnV : (G.restrict V_set).toHypergraph.IsConnected)
    (hnsU : ¬ IsStarSubgraph (G.restrict U_set))
    (hnsV : ¬ IsStarSubgraph (G.restrict V_set)) :
    #(incEdgesSet G (U_set ∪ V_set)) ≤
      #(G.induce U_set).edges + #(G.induce V_set).edges +
        #(centerPairs (G.restrict U_set)) + #(centerPairs (G.restrict V_set)) := by
  classical
  let EU := (G.induce U_set).edges
  let EV := (G.induce V_set).edges
  let E_all := incEdgesSet G (U_set ∪ V_set)
  let E_rem := E_all \ (EU ∪ EV)
  let PU := E_rem.filter fun e ↦
    #(e ∩ U_set) = 2 ∧ IsCenterPair (G.restrict U_set) ((e ∩ U_set).subtype (· ∈ U_set))
  let PV := E_rem.filter fun e ↦
    #(e ∩ V_set) = 2 ∧ IsCenterPair (G.restrict V_set) ((e ∩ V_set).subtype (· ∈ V_set))
  have hcov_all : E_all ⊆ EU ∪ EV ∪ E_rem := fun e he ↦ by
    by_cases h : e ∈ EU ∪ EV
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨he, h⟩)
  have hcov_rem : E_rem ⊆ PU ∪ PV := fun e he ↦ by
    rcases mem_sdiff.mp he with ⟨he_all, he_not⟩
    rcases mem_incEdgesSet_iff.mp he_all with ⟨heG, x, hx⟩
    have hxUV : x ∈ e ∩ U_set ∨ x ∈ e ∩ V_set := by
      rcases mem_inter.mp hx with ⟨hxe, hxUV⟩
      rcases mem_union.mp hxUV with hxU | hxV
      · exact Or.inl (mem_inter.mpr ⟨hxe, hxU⟩)
      · exact Or.inr (mem_inter.mpr ⟨hxe, hxV⟩)
    have he_notU : ¬ e ⊆ U_set := fun h ↦
      he_not (mem_union_left _ (mem_induce_edges_iff.mpr ⟨heG, h⟩))
    have he_notV : ¬ e ⊆ V_set := fun h ↦
      he_not (mem_union_right _ (mem_induce_edges_iff.mpr ⟨heG, h⟩))
    by_cases hneU : (e ∩ U_set).Nonempty <;> by_cases hneV : (e ∩ V_set).Nonempty
    · have hcon : EdgeConnectsSubsets G U_set V_set e :=
        (edgeConnectsSubsets_def G U_set V_set e).mpr ⟨hdisj, heG, hneU, hneV⟩
      rcases edgeConnectsSubsets_centers hG.isLinear hG.not_embeds_p5 hconnU hconnV hcon with
        hs | hs | ⟨hcU, _, hcpU, _⟩ | ⟨hcV, _, hcpV, _⟩
      · exact (hnsU hs).elim
      · exact (hnsV hs).elim
      · exact mem_union_left _ (mem_filter.mpr ⟨he, hcU, hcpU⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he, hcV, hcpV⟩)
    · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hneV
      exact mem_union_left _ (mem_filter.mpr ⟨he,
        one_sided_isCenterPair_of_disjoint hG hdisj hconnU hconnV hnsU hnsV heG hneU
          he_notU hneV⟩)
    · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hneU
      exact mem_union_right _ (mem_filter.mpr ⟨he,
        one_sided_isCenterPair_of_disjoint hG hdisj.symm hconnV hconnU hnsV hnsU heG hneV
          he_notV hneU⟩)
    · rcases hxUV with hxU | hxV
      · exact (hneU ⟨x, hxU⟩).elim
      · exact (hneV ⟨x, hxV⟩).elim
  have hPU_le : #PU ≤ #(centerPairs (G.restrict U_set)) :=
    card_le_card_of_injOn (fun e ↦ (e ∩ U_set).subtype (· ∈ U_set))
      (fun e he ↦ mem_coe.mpr (mem_centerPairs_iff.mpr (mem_filter.mp he).2.2))
      fun e₁ h₁ e₂ h₂ hEq ↦ by
        have h1 := mem_filter.mp (mem_coe.mp h₁)
        have h2 := mem_filter.mp (mem_coe.mp h₂)
        exact injOn_subtype_inter_of_isLinear hG.isLinear U_set
          ⟨(mem_incEdgesSet_iff.mp (mem_sdiff.mp h1.1).1).1, h1.2.1⟩
          ⟨(mem_incEdgesSet_iff.mp (mem_sdiff.mp h2.1).1).1, h2.2.1⟩ hEq
  have hPV_le : #PV ≤ #(centerPairs (G.restrict V_set)) :=
    card_le_card_of_injOn (fun e ↦ (e ∩ V_set).subtype (· ∈ V_set))
      (fun e he ↦ mem_coe.mpr (mem_centerPairs_iff.mpr (mem_filter.mp he).2.2))
      fun e₁ h₁ e₂ h₂ hEq ↦ by
        have h1 := mem_filter.mp (mem_coe.mp h₁)
        have h2 := mem_filter.mp (mem_coe.mp h₂)
        exact injOn_subtype_inter_of_isLinear hG.isLinear V_set
          ⟨(mem_incEdgesSet_iff.mp (mem_sdiff.mp h1.1).1).1, h1.2.1⟩
          ⟨(mem_incEdgesSet_iff.mp (mem_sdiff.mp h2.1).1).1, h2.2.1⟩ hEq
  have h1 : #E_all ≤ #(EU ∪ EV) + #E_rem := (card_le_card hcov_all).trans (card_union_le _ _)
  have h2 : #(EU ∪ EV) ≤ #EU + #EV := card_union_le EU EV
  have h3 : #E_rem ≤ #PU + #PV := (card_le_card hcov_rem).trans (card_union_le _ _)
  change #E_all ≤
    #EU + #EV + #(centerPairs (G.restrict U_set)) + #(centerPairs (G.restrict V_set))
  omega

/-- Counterexample showing the incident-edge union bound fails when connectedness of `U` and `V`
is omitted: in `extremalG0` (which satisfies `IsExtremalCandidate extremalG0`), the disjoint
`4`-vertex induced subhypergraphs on `{0, 1, 5, 6}` and `{2, 3, 9, 10}` are non-stars yet give
`1 + 1 + a(U) + a(V) ≤ 14 < 15 = #E(U ∪ V)`. -/
theorem card_incEdgesSet_union_not_le_without_isConnected :
    ∃ (U_set V_set : Finset (Fin 11)),
      Disjoint U_set V_set ∧
      ¬ IsStarSubgraph (extremalG0.restrict U_set) ∧
      ¬ IsStarSubgraph (extremalG0.restrict V_set) ∧
      #(extremalG0.induce U_set).edges + #(extremalG0.induce V_set).edges +
        #(centerPairs (extremalG0.restrict U_set)) +
          #(centerPairs (extremalG0.restrict V_set)) <
        #(incEdgesSet extremalG0 (U_set ∪ V_set)) := by
  let U_set : Finset (Fin 11) := {0, 1, 5, 6}
  let V_set : Finset (Fin 11) := {2, 3, 9, 10}
  have hns : ∀ S : Finset (Fin 11), #S = 4 → ¬ IsStarSubgraph (extremalG0.restrict S) := by
    intro S hS hstar
    rcases (isStarSubgraph_def _).mp hstar with ⟨k, hk⟩
    rcases isIso_iff.mp hk with ⟨φ⟩
    have hcard := Fintype.card_eq.mpr ⟨φ.toEquiv⟩
    rw [Fintype.card_coe, Fintype.card_fin, hS] at hcard
    omega
  have hcp_le : ∀ S : Finset (Fin 11), #S = 4 →
      #(centerPairs (extremalG0.restrict S)) ≤ 6 := fun S hS ↦ by
    have hsub : centerPairs (extremalG0.restrict S) ⊆ (univ : Finset ↥S).powersetCard 2 :=
      fun p hp ↦ mem_powersetCard.mpr
        ⟨subset_univ p, ((isCenterPair_def _ _).mp (mem_centerPairs_iff.mp hp)).1⟩
    have hcard := (card_le_card hsub).trans_eq (by
      rw [card_powersetCard, card_univ, Fintype.card_coe, hS])
    exact hcard.trans (by decide)
  have hU_e : #(extremalG0.induce U_set).edges ≤ 1 := by
    refine (card_le_card (fun e he ↦ ?_)).trans (by simp : #({({0, 5, 6} : Finset (Fin 11))}) ≤ 1)
    rw [mem_induce_edges_iff, edges_extremalG0] at he
    simp only [mem_insert, mem_singleton] at he ⊢
    rcases he with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl, hsub⟩ <;> first | rfl | exact absurd hsub (by decide)
  have hV_e : #(extremalG0.induce V_set).edges ≤ 1 := by
    refine (card_le_card (fun e he ↦ ?_)).trans
      (by simp : #({({2, 9, 10} : Finset (Fin 11))}) ≤ 1)
    rw [mem_induce_edges_iff, edges_extremalG0] at he
    simp only [mem_insert, mem_singleton] at he ⊢
    rcases he with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl, hsub⟩ <;> first | rfl | exact absurd hsub (by decide)
  have hinc : incEdgesSet extremalG0 (U_set ∪ V_set) = extremalG0.edges := by
    ext e; rw [mem_incEdgesSet_iff, and_iff_left_iff_imp]; intro he
    rw [edges_extremalG0] at he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> exact card_pos.mp (by decide)
  have hinc15 : #(incEdgesSet extremalG0 (U_set ∪ V_set)) = 15 := by
    rw [hinc, card_edges_extremalG0]
  have hU_cp := hcp_le U_set (by decide)
  have hV_cp := hcp_le V_set (by decide)
  exact ⟨U_set, V_set, by decide, hns U_set (by decide), hns V_set (by decide), by omega⟩

end Lemma310

/-! ### 3. Corollary 3.11: Avoiding Disjoint `P_3` and `C_3` -/

section Corollary311

private lemma card_edges_add_centerPairs_le_seven_of_p3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 7 → V}
    (hfU : (loosePath 3 3).IsEmbed G fU) {V_set : Finset V}
    (hdisj : Disjoint (univ.image fU) V_set)
    (hconnV : (G.restrict V_set).toHypergraph.IsConnected)
    (hnsV : ¬ IsStarSubgraph (G.restrict V_set)) :
    #(G.induce (univ.image fU)).edges + #(centerPairs (G.restrict (univ.image fU))) = 7 ∧
      #(univ.image fU) = 7 ∧ (G.restrict (univ.image fU)).toHypergraph.IsConnected ∧
      ¬ IsStarSubgraph (G.restrict (univ.image fU)) := by
  have hconnU := isConnected_restrict_of_isEmbed (isConnected_loosePath_three 3) hfU
  have hP3 := embeds_restrict_of_isEmbed hfU
  have hnsU := not_isStarSubgraph_of_embeds_p3_or_c3 (hG.isLinear.restrict (univ.image fU))
    hconnU (Or.inl hP3)
  have hP2 := exists_isEmbed_loosePath_two_of_not_isStarSubgraph (hG.isLinear.restrict V_set)
    hconnV hnsV
  have hiso := hG.isIso_loosePath_three_of_disjoint_isConnected hdisj hconnU hP3 hP2
  rcases isIso_iff.mp hiso with ⟨φ⟩
  have hE : #(G.induce (univ.image fU)).edges = 3 := by
    rw [← card_edges_restrict, φ.card_edges_eq, card_edges_loosePath (by decide) 3]
  have hC : #(centerPairs (G.restrict (univ.image fU))) = 4 := by
    rw [Iso.card_centerPairs_eq φ, card_centerPairs_loosePath_three]
  have hcard : #(univ.image fU) = 7 := by
    rw [card_image_of_injective _ (isEmbed_iff.mp hfU).1, card_univ, Fintype.card_fin]
  exact ⟨by omega, hcard, hconnU, hnsU⟩

private lemma card_edges_add_centerPairs_le_seven_of_c3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {fU : Fin 6 → V}
    (hfU : (looseCycle 3 3).IsEmbed G fU) :
    #(G.induce (univ.image fU)).edges + #(centerPairs (G.restrict (univ.image fU))) ≤ 7 ∧
      #(univ.image fU) = 6 ∧ (G.restrict (univ.image fU)).toHypergraph.IsConnected ∧
      ¬ IsStarSubgraph (G.restrict (univ.image fU)) := by
  have hconnU := isConnected_restrict_of_isEmbed
    (isConnected_looseCycle (by decide) (by decide)) hfU
  have hC3 := embeds_restrict_of_isEmbed hfU
  have hnsU := not_isStarSubgraph_of_embeds_p3_or_c3 (hG.isLinear.restrict (univ.image fU))
    hconnU (Or.inr hC3)
  have hE := card_edges_induce_looseCycle_three_le_four hG.isLinear hfU
  have hC := (card_centerPairs_restrict_le_of_isEmbed hfU).trans_eq
    card_centerPairs_looseCycle_three
  have hcard : #(univ.image fU) = 6 := by
    rw [card_image_of_injective _ (isEmbed_iff.mp hfU).1, card_univ, Fintype.card_fin]
  exact ⟨by omega, hcard, hconnU, hnsU⟩

private lemma not_disjoint_of_card_edges_add_centerPairs_le_seven {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set)
    (hconnU : (G.restrict U_set).toHypergraph.IsConnected)
    (hconnV : (G.restrict V_set).toHypergraph.IsConnected)
    (hnsU : ¬ IsStarSubgraph (G.restrict U_set))
    (hnsV : ¬ IsStarSubgraph (G.restrict V_set))
    (hU6 : 6 ≤ #U_set) (hV6 : 6 ≤ #V_set)
    (hU7 : #(G.induce U_set).edges + #(centerPairs (G.restrict U_set)) ≤ 7)
    (hV7 : #(G.induce V_set).edges + #(centerPairs (G.restrict V_set)) ≤ 7) : False := by
  have h39 := hG.card_incEdgesSet_union_le_of_not_isStarSubgraph hdisj hconnU hconnV hnsU hnsV
  have hdense := hG.mul_card_le_incEdgesSet (U_set ∪ V_set)
  rw [card_union_of_disjoint hdisj] at hdense
  omega

/-- An extremal candidate `G` contains no vertex-disjoint copies of `P_3` (`loosePath 3 3`) and
`P_3`. -/
theorem IsExtremalCandidate.not_embeds_disjoint_p3_and_p3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : (loosePath 3 3).IsEmbed G fU)
    {fV : Fin 7 → V} (hfV : (loosePath 3 3).IsEmbed G fV) :
    ¬ Disjoint (univ.image fU) (univ.image fV) := fun hdisj ↦ by
  have hconnV := isConnected_restrict_of_isEmbed (isConnected_loosePath_three 3) hfV
  have hnsV := not_isStarSubgraph_of_embeds_p3_or_c3 (hG.isLinear.restrict _) hconnV
    (Or.inl (embeds_restrict_of_isEmbed hfV))
  obtain ⟨hU7, hUc, hconnU, hnsU⟩ :=
    card_edges_add_centerPairs_le_seven_of_p3 hG hfU hdisj hconnV hnsV
  obtain ⟨hV7, hVc, _, _⟩ :=
    card_edges_add_centerPairs_le_seven_of_p3 hG hfV hdisj.symm hconnU hnsU
  exact not_disjoint_of_card_edges_add_centerPairs_le_seven hG hdisj hconnU hconnV hnsU hnsV
    (by omega) (by omega) hU7.le hV7.le

/-- An extremal candidate `G` contains no vertex-disjoint copies of `P_3` (`loosePath 3 3`) and
`C_3` (`looseCycle 3 3`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_p3_and_c3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 7 → V} (hfU : (loosePath 3 3).IsEmbed G fU)
    {fV : Fin 6 → V} (hfV : (looseCycle 3 3).IsEmbed G fV) :
    ¬ Disjoint (univ.image fU) (univ.image fV) := fun hdisj ↦ by
  obtain ⟨hV7, hVc, hconnV, hnsV⟩ := card_edges_add_centerPairs_le_seven_of_c3 hG hfV
  obtain ⟨hU7, hUc, hconnU, hnsU⟩ :=
    card_edges_add_centerPairs_le_seven_of_p3 hG hfU hdisj hconnV hnsV
  exact not_disjoint_of_card_edges_add_centerPairs_le_seven hG hdisj hconnU hconnV hnsU hnsV
    (by omega) (by omega) hU7.le hV7

/-- An extremal candidate `G` contains no vertex-disjoint copies of `C_3` (`looseCycle 3 3`) and
`C_3`. -/
theorem IsExtremalCandidate.not_embeds_disjoint_c3_and_c3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fU : Fin 6 → V} (hfU : (looseCycle 3 3).IsEmbed G fU)
    {fV : Fin 6 → V} (hfV : (looseCycle 3 3).IsEmbed G fV) :
    ¬ Disjoint (univ.image fU) (univ.image fV) := fun hdisj ↦ by
  obtain ⟨hU7, hUc, hconnU, hnsU⟩ := card_edges_add_centerPairs_le_seven_of_c3 hG hfU
  obtain ⟨hV7, hVc, hconnV, hnsV⟩ := card_edges_add_centerPairs_le_seven_of_c3 hG hfV
  exact not_disjoint_of_card_edges_add_centerPairs_le_seven hG hdisj hconnU hconnV hnsU hnsV
    (by omega) (by omega) hU7 hV7

/-- Induced-subhypergraph avoidance for `P_3` and `P_3` on disjoint vertex subsets. -/
theorem IsExtremalCandidate.not_embeds_p3_and_p3_of_disjoint {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) :
    ¬ ((loosePath 3 3).Embeds (G.induce U_set) ∧ (loosePath 3 3).Embeds (G.induce V_set)) := by
  rintro ⟨hU, hV⟩
  rcases embeds_iff.mp hU with ⟨fU, hfU⟩; rcases embeds_iff.mp hV with ⟨fV, hfV⟩
  obtain ⟨hfU', hU_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 3) hfU
  obtain ⟨hfV', hV_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 3) hfV
  exact hG.not_embeds_disjoint_p3_and_p3 hfU' hfV' (hdisj.mono hU_sub hV_sub)

/-- Induced-subhypergraph avoidance for `P_3` and `C_3` on disjoint vertex subsets. -/
theorem IsExtremalCandidate.not_embeds_p3_and_c3_of_disjoint {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) :
    ¬ ((loosePath 3 3).Embeds (G.induce U_set) ∧
      (looseCycle 3 3).Embeds (G.induce V_set)) := by
  rintro ⟨hU, hV⟩
  rcases embeds_iff.mp hU with ⟨fU, hfU⟩; rcases embeds_iff.mp hV with ⟨fV, hfV⟩
  obtain ⟨hfU', hU_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 3) hfU
  obtain ⟨hfV', hV_sub⟩ := isEmbed_and_image_subset_of_induce (by decide)
    (isConnected_looseCycle (by decide) (by decide)) hfV
  exact hG.not_embeds_disjoint_p3_and_c3 hfU' hfV' (hdisj.mono hU_sub hV_sub)

/-- Induced-subhypergraph avoidance for `C_3` and `C_3` on disjoint vertex subsets. -/
theorem IsExtremalCandidate.not_embeds_c3_and_c3_of_disjoint {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) :
    ¬ ((looseCycle 3 3).Embeds (G.induce U_set) ∧
      (looseCycle 3 3).Embeds (G.induce V_set)) := by
  rintro ⟨hU, hV⟩
  rcases embeds_iff.mp hU with ⟨fU, hfU⟩; rcases embeds_iff.mp hV with ⟨fV, hfV⟩
  obtain ⟨hfU', hU_sub⟩ := isEmbed_and_image_subset_of_induce (by decide)
    (isConnected_looseCycle (by decide) (by decide)) hfU
  obtain ⟨hfV', hV_sub⟩ := isEmbed_and_image_subset_of_induce (by decide)
    (isConnected_looseCycle (by decide) (by decide)) hfV
  exact hG.not_embeds_disjoint_c3_and_c3 hfU' hfV' (hdisj.mono hU_sub hV_sub)

end Corollary311

/-! ### 4. Lemma 3.12: Components After Deleting `P_2` Are Loose Stars -/

section Lemma312

private lemma isCenter_mapEquiv_iff {U V : Type*} [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph 3 U} (φ : U ≃ V) {v : V} :
    IsCenter (F.mapEquiv φ) v ↔ IsCenter F (φ.symm v) := by
  have h : (F.isoMapEquiv φ) (φ.symm v) = v := by rw [isoMapEquiv_apply, φ.apply_symm_apply]
  conv_lhs => rw [← h]
  exact Iso.isCenter_iff (F.isoMapEquiv φ)

private lemma c3_isEmbed_graphL15 :
    (looseCycle 3 3).IsEmbed graphL15 (Fin.castLE (by decide)) := by
  refine isEmbed_iff.mpr ⟨Fin.castLE_injective (by decide), isHom_iff.mpr fun e he ↦ ?_⟩
  rw [edges_looseCycle_three] at he; rw [edges_graphL15]
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> decide

private lemma card_inter_add_inter_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {U_set V_set e : Finset V} (heG : e ∈ G.edges)
    (hdisj : Disjoint U_set V_set) (huniv : U_set ∪ V_set = univ) :
    #(e ∩ U_set) + #(e ∩ V_set) = 3 := by
  rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left, huniv, inter_univ, G.edge_card e heG]

private lemma not_mem_center_v2_of_incEdgesAt_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {fV : Fin 5 → V}
    (hfV : (loosePath 3 2).IsEmbed G fV) {U_set : Finset V}
    (hdisj : Disjoint U_set (univ.image fV)) (huniv : U_set ∪ univ.image fV = univ)
    {e : Finset V} (he : e ∈ incEdgesAt G U_set 1) : fV 2 ∉ e := by
  intro hv2
  rcases mem_incEdgesAt_iff.mp he with ⟨heG, hcU⟩
  have hsum := card_inter_add_inter_eq_three heG hdisj huniv
  have hcV : #(e ∩ univ.image fV) = 2 := by omega
  obtain ⟨a, b, hab, hab_eq⟩ := card_eq_two.mp hcV
  have ham := hab_eq ▸ mem_insert_self a {b}
  have hbm := hab_eq ▸ mem_insert_of_mem (mem_singleton_self b)
  obtain ⟨x, hx, hx2⟩ : ∃ x ∈ e ∩ univ.image fV, x ≠ fV 2 := by
    by_cases ha2 : a = fV 2
    · exact ⟨b, hbm, ha2 ▸ hab.symm⟩
    · exact ⟨a, ham, ha2⟩
  rcases mem_inter.mp hx with ⟨hxe, hxV⟩
  obtain ⟨j, _, rfl⟩ := mem_image.mp hxV
  have h0F : ({0, 1, 2} : Finset (Fin 5)) ∈ (loosePath 3 2).edges := by
    rw [edges_loosePath_two]; simp
  have h1F : ({2, 3, 4} : Finset (Fin 5)) ∈ (loosePath 3 2).edges := by
    rw [edges_loosePath_two]; simp
  have h0 : ({fV 0, fV 1, fV 2} : Finset V) ∈ G.edges := by
    simpa [image_insert] using (isEmbed_iff.mp hfV).2.image_mem h0F
  have h1 : ({fV 2, fV 3, fV 4} : Finset V) ∈ G.edges := by
    simpa [image_insert] using (isEmbed_iff.mp hfV).2.image_mem h1F
  have he_subV : e ⊆ univ.image fV := by
    fin_cases j
    · rw [hlin.eq_of_pair_subset heG h0 hx2 hxe hv2 (by simp) (by simp)]
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact mem_image_of_mem fV (mem_univ _)
    · rw [hlin.eq_of_pair_subset heG h0 hx2 hxe hv2 (by simp) (by simp)]
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact mem_image_of_mem fV (mem_univ _)
    · exact (hx2 rfl).elim
    · rw [hlin.eq_of_pair_subset heG h1 hx2 hxe hv2 (by simp) (by simp)]
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact mem_image_of_mem fV (mem_univ _)
    · rw [hlin.eq_of_pair_subset heG h1 hx2 hxe hv2 (by simp) (by simp)]
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact mem_image_of_mem fV (mem_univ _)
  obtain ⟨u, hu⟩ := card_pos.mp (by rw [hcU]; decide)
  exact disjoint_left.mp hdisj (mem_inter.mp hu).2 (he_subV (mem_inter.mp hu).1)

private lemma edgeConnectsSubsets_p2_avoiding_v2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {U_set : Finset V}
    {U_sub : UniformHypergraph 3 ↥U_set} (hU_sub : U_sub.edges ⊆ (G.restrict U_set).edges)
    (hconnU : U_sub.toHypergraph.IsConnected) (hno1U : ∀ u : ↥U_set, ¬ IsCenter U_sub u)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint U_set (univ.image fV)) {e : Finset V} (heG : e ∈ G.edges)
    (hneU : (e ∩ U_set).Nonempty) (hneV : (e ∩ univ.image fV).Nonempty)
    (hv2_not : fV 2 ∉ e) :
    (#(e ∩ U_set) = 2 ∧ #(e ∩ univ.image fV) = 1 ∧
      IsCenterPair U_sub ((e ∩ U_set).subtype (· ∈ U_set))) ∨
    (#(e ∩ univ.image fV) = 2 ∧ #(e ∩ U_set) = 1 ∧
      IsCenterPair ((loosePath 3 2).mapEquiv (equivOfEmbed fV (isEmbed_iff.mp hfV).1))
        ((e ∩ univ.image fV).subtype (· ∈ univ.image fV))) := by
  let φV := equivOfEmbed fV (isEmbed_iff.mp hfV).1
  let V_sub := (loosePath 3 2).mapEquiv φV
  have hconnV : V_sub.toHypergraph.IsConnected :=
    (Iso.isConnected_iff (isoMapEquiv φV _)).mp (isConnected_loosePath_three 2)
  have hv2_uniq : ∀ q : ↥(univ.image fV), IsCenter V_sub q → q.1 = fV 2 := fun q hq ↦ by
    have h2 := (isCenter_loosePath_two_iff _).mp ((isCenter_mapEquiv_iff φV).mp hq)
    have hq_eq : q = φV 2 := by rw [← h2, φV.apply_symm_apply]
    exact congrArg Subtype.val hq_eq
  have hres := edgeConnectsSubsets_subhypergraph_of_not_isCenter hG.isLinear hG.not_embeds_p5
    hU_sub (mapEquiv_edges_subset_restrict hfV) hconnU hconnV
    ((edgeConnectsSubsets_def G U_set (univ.image fV) e).mpr ⟨hdisj, heG, hneU, hneV⟩)
    (fun u hu _ ↦ hno1U ⟨u, hu⟩)
    (fun v hv hve hcv ↦ hv2_not (hv2_uniq ⟨v, hv⟩ hcv ▸ hve))
  rcases hres with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h2, h3⟩

private lemma card_incEdgesAt_one_le_four_of_p2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {U_set : Finset V}
    {U_sub : UniformHypergraph 3 ↥U_set} (hU_sub : U_sub.edges ⊆ (G.restrict U_set).edges)
    (hconnU : U_sub.toHypergraph.IsConnected) (hno1U : ∀ u : ↥U_set, ¬ IsCenter U_sub u)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint U_set (univ.image fV)) (huniv : U_set ∪ univ.image fV = univ) :
    #(incEdgesAt G U_set 1) ≤ 4 := by
  let V_set := univ.image fV
  let φV := equivOfEmbed fV (isEmbed_iff.mp hfV).1
  let V_sub := (loosePath 3 2).mapEquiv φV
  have hmap : ∀ e ∈ incEdgesAt G U_set 1,
      #(e ∩ V_set) = 2 ∧ IsCenterPair V_sub ((e ∩ V_set).subtype (· ∈ V_set)) := fun e he ↦ by
    rcases mem_incEdgesAt_iff.mp he with ⟨heG, hcU⟩
    have hsum : #(e ∩ U_set) + #(e ∩ V_set) = 3 := card_inter_add_inter_eq_three heG hdisj huniv
    have hcV : #(e ∩ V_set) = 2 := by omega
    have hneU : (e ∩ U_set).Nonempty := card_pos.mp (by omega)
    have hneV : (e ∩ V_set).Nonempty := card_pos.mp (by omega)
    have hv2_not := not_mem_center_v2_of_incEdgesAt_one hG.isLinear hfV hdisj huniv he
    rcases edgeConnectsSubsets_p2_avoiding_v2 hG hU_sub hconnU hno1U hfV hdisj heG hneU hneV
        hv2_not with ⟨hcU2, _⟩ | ⟨_, _, hcpV⟩
    · omega
    · exact ⟨hcV, hcpV⟩
  have hle : #(incEdgesAt G U_set 1) ≤ #(centerPairs V_sub) :=
    card_le_card_of_injOn (fun e ↦ (e ∩ V_set).subtype (· ∈ V_set))
      (fun e he ↦ mem_coe.mpr (mem_centerPairs_iff.mpr (hmap e he).2))
      fun e₁ h₁ e₂ h₂ hEq ↦ injOn_subtype_inter_of_isLinear hG.isLinear V_set
        ⟨(mem_incEdgesAt_iff.mp (mem_coe.mp h₁)).1, (hmap e₁ (mem_coe.mp h₁)).1⟩
        ⟨(mem_incEdgesAt_iff.mp (mem_coe.mp h₂)).1, (hmap e₂ (mem_coe.mp h₂)).1⟩ hEq
  rw [← Iso.card_centerPairs_eq (isoMapEquiv φV _), card_centerPairs_loosePath_two] at hle
  exact hle

private lemma card_incEdgesAt_two_filter_mem_le {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {U_set : Finset V} {v₀ : V}
    (hv₀ : v₀ ∉ U_set) :
    2 * #((incEdgesAt G U_set 2).filter (v₀ ∈ ·)) ≤ #U_set := by
  let Ev := (incEdgesAt G U_set 2).filter (v₀ ∈ ·)
  have hdisj : (Ev : Set (Finset V)).PairwiseDisjoint (fun e ↦ e ∩ U_set) := by
    intro e₁ h₁ e₂ h₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    rcases mem_filter.mp h₁ with ⟨he₁, hv₁⟩; rcases mem_filter.mp h₂ with ⟨he₂, hv₂⟩
    have hxv₀ : x ≠ v₀ := fun h ↦ hv₀ (h ▸ (mem_inter.mp hx₁).2)
    exact hlin.eq_of_pair_subset (mem_incEdgesAt_iff.mp he₁).1
      (mem_incEdgesAt_iff.mp he₂).1 hxv₀ (mem_inter.mp hx₁).1 hv₁ (mem_inter.mp hx₂).1 hv₂
  have hsum : #(Ev.biUnion (fun e ↦ e ∩ U_set)) = 2 * #Ev := by
    rw [card_biUnion hdisj, sum_congr rfl fun e he ↦
      (mem_incEdgesAt_iff.mp (mem_filter.mp he).1).2, sum_const, smul_eq_mul, mul_comm]
  have hsub : Ev.biUnion (fun e ↦ e ∩ U_set) ⊆ U_set :=
    biUnion_subset.mpr fun _ _ ↦ inter_subset_right
  exact hsum ▸ card_le_card hsub

private lemma isCenterPair_of_incEdgesAt_two_not_mem_v2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {U_set : Finset V}
    {U_sub : UniformHypergraph 3 ↥U_set} (hU_sub : U_sub.edges ⊆ (G.restrict U_set).edges)
    (hconnU : U_sub.toHypergraph.IsConnected) (hno1U : ∀ u : ↥U_set, ¬ IsCenter U_sub u)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint U_set (univ.image fV)) (huniv : U_set ∪ univ.image fV = univ)
    {e : Finset V} (he : e ∈ incEdgesAt G U_set 2) (hv2_not : fV 2 ∉ e) :
    IsCenterPair U_sub ((e ∩ U_set).subtype (· ∈ U_set)) := by
  let V_set := univ.image fV
  rcases mem_incEdgesAt_iff.mp he with ⟨heG, hcU⟩
  have hsum : #(e ∩ U_set) + #(e ∩ V_set) = 3 := card_inter_add_inter_eq_three heG hdisj huniv
  have hcV : #(e ∩ V_set) = 1 := by omega
  have hneU : (e ∩ U_set).Nonempty := card_pos.mp (by omega)
  have hneV : (e ∩ V_set).Nonempty := card_pos.mp (by omega)
  rcases edgeConnectsSubsets_p2_avoiding_v2 hG hU_sub hconnU hno1U hfV hdisj heG hneU hneV
      hv2_not with ⟨_, _, hcpU⟩ | ⟨hcV2, _⟩
  · exact hcpU
  · change #(e ∩ V_set) = 2 at hcV2; omega

private lemma card_incEdgesAt_two_le_half_add_centerPairs {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {U_set : Finset V}
    {U_sub : UniformHypergraph 3 ↥U_set} (hU_sub : U_sub.edges ⊆ (G.restrict U_set).edges)
    (hconnU : U_sub.toHypergraph.IsConnected) (hno1U : ∀ u : ↥U_set, ¬ IsCenter U_sub u)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint U_set (univ.image fV)) (huniv : U_set ∪ univ.image fV = univ) :
    #(incEdgesAt G U_set 2) ≤ #U_set / 2 + #(centerPairs U_sub) := by
  classical
  let E₂ := incEdgesAt G U_set 2
  let E_in := E₂.filter (fV 2 ∈ ·)
  let E_out := E₂.filter (fV 2 ∉ ·)
  have hv2_notU : fV 2 ∉ U_set :=
    disjoint_right.mp hdisj (mem_image_of_mem fV (mem_univ 2))
  have h1 : 2 * #E_in ≤ #U_set := card_incEdgesAt_two_filter_mem_le hG.isLinear hv2_notU
  have h2 : #E_out ≤ #(centerPairs U_sub) :=
    card_le_card_of_injOn (fun e ↦ (e ∩ U_set).subtype (· ∈ U_set))
      (fun e he ↦ mem_coe.mpr (mem_centerPairs_iff.mpr
        (isCenterPair_of_incEdgesAt_two_not_mem_v2 hG hU_sub hconnU hno1U hfV hdisj huniv
          (mem_filter.mp he).1 (mem_filter.mp he).2)))
      fun e₁ h₁ e₂ h₂ hEq ↦ injOn_subtype_inter_of_isLinear hG.isLinear U_set
        ⟨(mem_incEdgesAt_iff.mp (mem_filter.mp (mem_coe.mp h₁)).1).1,
          (mem_incEdgesAt_iff.mp (mem_filter.mp (mem_coe.mp h₁)).1).2⟩
        ⟨(mem_incEdgesAt_iff.mp (mem_filter.mp (mem_coe.mp h₂)).1).1,
          (mem_incEdgesAt_iff.mp (mem_filter.mp (mem_coe.mp h₂)).1).2⟩ hEq
  have hpart : #E₂ = #E_in + #E_out :=
    (Finset.card_filter_add_card_filter_not (s := E₂) (fV 2 ∈ ·)).symm
  change #E₂ ≤ #U_set / 2 + #(centerPairs U_sub)
  omega

private lemma union_eq_univ_of_p2_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {U_set : Finset V}
    {U_sub : UniformHypergraph 3 ↥U_set} (hU_sub : U_sub.edges ⊆ (G.restrict U_set).edges)
    (hconnU : U_sub.toHypergraph.IsConnected) (hno1U : ∀ u : ↥U_set, ¬ IsCenter U_sub u)
    (hU_p3_c3 : (loosePath 3 3).Embeds (G.induce U_set) ∨
      (looseCycle 3 3).Embeds (G.induce U_set))
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    (hdisj : Disjoint U_set (univ.image fV))
    (hU_ext : ∀ g ∈ G.edges, Disjoint g (univ.image fV) →
      1 ≤ #(g ∩ U_set) → #(g ∩ U_set) ≤ 2 → False) :
    U_set ∪ univ.image fV = univ := by
  classical
  let V_set := univ.image fV
  let S := U_set ∪ V_set
  have hdisj_uv : Disjoint U_set V_set := hdisj
  by_contra hne_univ
  obtain ⟨w, hwS⟩ : ∃ w : V, w ∉ S := by
    by_contra hall; push Not at hall; exact hne_univ (eq_univ_iff_forall.mpr hall)
  have hv2V : fV 2 ∈ V_set := mem_image_of_mem fV (mem_univ 2)
  have hw_ne_v2 : w ≠ fV 2 := fun h ↦ hwS (h ▸ mem_union_right _ hv2V)
  rcases hconnU.1 with ⟨u₀, _⟩
  have hu₀_ne_v2 : u₀.1 ≠ fV 2 := disjoint_iff_ne.mp hdisj_uv u₀.1 u₀.2 (fV 2) hv2V
  let A : Finset ↥({fV 2}ᶜ : Finset V) := (S.erase (fV 2)).subtype (· ∈ ({fV 2}ᶜ : Finset V))
  have hconn_compl := hG.twoConnected (fV 2)
  let q_u₀ : ↥({fV 2}ᶜ : Finset V) := ⟨u₀.1, mem_compl.mpr (mem_singleton.not.mpr hu₀_ne_v2)⟩
  let q_w : ↥({fV 2}ᶜ : Finset V) := ⟨w, mem_compl.mpr (mem_singleton.not.mpr hw_ne_v2)⟩
  have hq_u₀ : q_u₀ ∈ A := mem_subtype.mpr (mem_erase.mpr ⟨hu₀_ne_v2, mem_union_left _ u₀.2⟩)
  have hq_w : q_w ∉ A := fun h ↦ hwS (mem_of_mem_erase (mem_subtype.mp h))
  obtain ⟨q₁, q₂, hq₁A, hq₂A, s, hs, hq₁s, hq₂s⟩ := exists_adj_boundary
    (hconn_compl.2 (by simp : q_u₀ ∈ _) (by simp : q_w ∈ _)).2.2 hq_u₀ hq_w
  rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨g₀, hg₀, rfl⟩
  let g := g₀.map (Function.Embedding.subtype _)
  have hgG : g ∈ G.edges := mem_edges_restrict_iff.mp hg₀
  have hv2_not_g : fV 2 ∉ g := fun hv2 ↦ by
    rcases mem_map.mp hv2 with ⟨p, _, hp⟩
    exact mem_compl.mp p.2 (mem_singleton.mpr hp)
  have hq₁_g : q₁.1 ∈ g := mem_map_of_mem _ hq₁s
  have hq₁_S : q₁.1 ∈ S := mem_of_mem_erase (mem_subtype.mp hq₁A)
  have hq₂_g : q₂.1 ∈ g := mem_map_of_mem _ hq₂s
  have hq₂_notS : q₂.1 ∉ S := fun hS ↦
    hq₂A (mem_subtype.mpr (mem_erase.mpr ⟨mem_singleton.not.mp (mem_compl.mp q₂.2), hS⟩))
  by_cases hneU : (g ∩ U_set).Nonempty <;> by_cases hneV : (g ∩ V_set).Nonempty
  · have hsub_erase : (g ∩ U_set) ∪ (g ∩ V_set) ⊆ g.erase q₂.1 := fun z hz ↦ by
      rcases mem_union.mp hz with hzU | hzV
      · exact mem_erase.mpr ⟨fun h ↦ hq₂_notS (mem_union_left _ (h ▸ (mem_inter.mp hzU).2)),
          (mem_inter.mp hzU).1⟩
      · exact mem_erase.mpr ⟨fun h ↦ hq₂_notS (mem_union_right _ (h ▸ (mem_inter.mp hzV).2)),
          (mem_inter.mp hzV).1⟩
    have hsum_le : #(g ∩ U_set) + #(g ∩ V_set) ≤ 2 := by
      rw [← card_union_of_disjoint (hdisj_uv.mono inter_subset_right inter_subset_right)]
      have hle := card_le_card hsub_erase
      rwa [card_erase_of_mem hq₂_g, G.edge_card g hgG] at hle
    rcases edgeConnectsSubsets_p2_avoiding_v2 hG hU_sub hconnU hno1U hfV hdisj_uv hgG hneU hneV
        hv2_not_g with ⟨hcU2, hcV1, _⟩ | ⟨hcV2, hcU1, _⟩
    · rw [hcU2, hcV1] at hsum_le; exact absurd hsum_le (by decide)
    · rw [hcV2, hcU1] at hsum_le; exact absurd hsum_le (by decide)
  · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hneV
    have hc1 : 1 ≤ #(g ∩ U_set) := Nat.succ_le_of_lt (card_pos.mpr hneU)
    have hc2 : #(g ∩ U_set) ≤ 2 := by
      have hsub : g ∩ U_set ⊆ g.erase q₂.1 := fun z hz ↦
        mem_erase.mpr ⟨fun h ↦ hq₂_notS (mem_union_left _ (h ▸ (mem_inter.mp hz).2)),
          (mem_inter.mp hz).1⟩
      have hle := card_le_card hsub
      rwa [card_erase_of_mem hq₂_g, G.edge_card g hgG] at hle
    exact hU_ext g hgG hneV hc1 hc2
  · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hneU
    have hg_not : g ∉ ({{fV 0, fV 1, fV 2}, {fV 2, fV 3, fV 4}} : Finset (Finset V)) := by
      intro hmem; simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h <;> exact hv2_not_g (h ▸ by simp)
    have hdisj' : Disjoint U_set (V_set ∪ g) :=
      disjoint_union_right.mpr ⟨hdisj_uv, hneU.symm⟩
    rcases embeds_p3_or_c3_of_p2_add_edge hG.isLinear hfV hgG hg_not hneV hv2_not_g with
      hP3 | hC3
    · rcases hU_p3_c3 with hU_p3 | hU_c3
      · exact hG.not_embeds_p3_and_p3_of_disjoint hdisj' ⟨hU_p3, hP3⟩
      · exact hG.not_embeds_p3_and_c3_of_disjoint hdisj'.symm ⟨hP3, hU_c3⟩
    · rcases hU_p3_c3 with hU_p3 | hU_c3
      · exact hG.not_embeds_p3_and_c3_of_disjoint hdisj' ⟨hU_p3, hC3⟩
      · exact hG.not_embeds_c3_and_c3_of_disjoint hdisj' ⟨hU_c3, hC3⟩
  · rcases mem_union.mp hq₁_S with hq₁U | hq₁V
    · exact hneU ⟨q₁.1, mem_inter.mpr ⟨hq₁_g, hq₁U⟩⟩
    · exact hneV ⟨q₁.1, mem_inter.mpr ⟨hq₁_g, hq₁V⟩⟩

private lemma card_edges_eq_sum_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) {U_set V_set : Finset V}
    (hdisj : Disjoint U_set V_set) (huniv : U_set ∪ V_set = univ) :
    #G.edges = #(G.induce V_set).edges + #(incEdgesAt G U_set 1) +
      #(incEdgesAt G U_set 2) + #(G.induce U_set).edges := by
  have hcompl : (U_setᶜ : Finset V) = V_set := by
    ext x; simp only [mem_compl]
    refine ⟨fun hx ↦ ?_, fun hxV hxU ↦ disjoint_left.mp hdisj hxU hxV⟩
    rcases mem_union.mp (huniv ▸ mem_univ x) with hxU | hxV
    · exact (hx hxU).elim
    · exact hxV
  have h1 := card_edges_eq_induce_compl_add_incEdgesSet G U_set
  have h2 := card_incEdgesSet_eq_add G U_set
  have h3 := card_incEdgesAt_three G U_set
  rw [hcompl] at h1
  omega

private lemma card_fintype_of_disjoint_union_embed {V : Type*} [Fintype V] [DecidableEq V]
    {m n : ℕ} {F : UniformHypergraph 3 (Fin m)} {H : UniformHypergraph 3 (Fin n)}
    {G : UniformHypergraph 3 V} {f : Fin m → V} {g : Fin n → V}
    (hf : F.IsEmbed G f) (hg : H.IsEmbed G g)
    (hdisj : Disjoint (univ.image f) (univ.image g))
    (huniv : univ.image f ∪ univ.image g = univ) :
    Fintype.card V = m + n := by
  rw [← card_univ, ← huniv, card_union_of_disjoint hdisj,
    card_image_of_injective _ (isEmbed_iff.mp hf).1,
    card_image_of_injective _ (isEmbed_iff.mp hg).1,
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]

/-- An extremal candidate `G` contains no vertex-disjoint copies of `P_2` (`loosePath 3 2`) and
`L_{15}` (`graphL15`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_p2_and_graphL15 {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    {fU : Fin 7 → V} (hfU : graphL15.IsEmbed G fU) :
    ¬ Disjoint (univ.image fV) (univ.image fU) := fun hdisjVU ↦ by
  let V_set := univ.image fV
  let U_set := univ.image fU
  have hdisj : Disjoint U_set V_set := hdisjVU.symm
  let φU := equivOfEmbed fU (isEmbed_iff.mp hfU).1
  let U_sub := graphL15.mapEquiv φU
  have hU_sub : U_sub.edges ⊆ (G.restrict U_set).edges := mapEquiv_edges_subset_restrict hfU
  have hconnU : U_sub.toHypergraph.IsConnected :=
    (Iso.isConnected_iff (isoMapEquiv φU _)).mp isConnected_graphL15
  have hno1U : ∀ u : ↥U_set, ¬ IsCenter U_sub u := fun u hc ↦
    not_isCenter_graphL15 _ ((isCenter_mapEquiv_iff φU).mp hc)
  have hU_c3 : (loosePath 3 3).Embeds (G.induce U_set) ∨
      (looseCycle 3 3).Embeds (G.induce U_set) := by
    refine Or.inr (embeds_induce_of_embeds_restrict (embeds_restrict_mono ?_
      (embeds_restrict_of_isEmbed (hfU.comp c3_isEmbed_graphL15))))
    intro v hv; rcases mem_image.mp hv with ⟨i, _, rfl⟩
    exact mem_image_of_mem fU (mem_univ _)
  have hU_ext : ∀ g ∈ G.edges, Disjoint g V_set → 1 ≤ #(g ∩ U_set) → #(g ∩ U_set) ≤ 2 → False :=
    fun g hg hdisjV hc1 hc2 ↦ by
      have hP3_ind := embeds_loosePath_three_of_graphL15_add_edge hG.isLinear hfU hg hc1 hc2
      have hP3_res := embeds_restrict_of_embeds_induce (by decide) (isConnected_loosePath_three 3)
        hP3_ind
      have hconn_Ug := isConnected_restrict_union_edge
        (isConnected_restrict_of_isEmbed isConnected_graphL15 hfU) hg (card_pos.mp hc1)
      have hiso := hG.isIso_loosePath_three_of_disjoint_isConnected
        (disjoint_union_left.mpr ⟨hdisj, hdisjV⟩) hconn_Ug hP3_res
        (embeds_restrict_of_isEmbed hfV)
      rcases isIso_iff.mp hiso with ⟨φ⟩
      have hcard3 : #(G.restrict (U_set ∪ g)).edges = 3 := by
        rw [φ.card_edges_eq, card_edges_loosePath (by decide) 3]
      have h4_le : 4 ≤ #(G.restrict U_set).edges := by
        have hle := card_le_card hU_sub
        rwa [card_edges_mapEquiv, card_edges_graphL15] at hle
      have hsub_Ug : (G.induce U_set).edges ⊆ (G.induce (U_set ∪ g)).edges := fun e he ↦
        mem_induce_edges_iff.mpr ⟨(mem_induce_edges_iff.mp he).1,
          (mem_induce_edges_iff.mp he).2.trans subset_union_left⟩
      rw [card_edges_restrict] at hcard3 h4_le
      have hle := card_le_card hsub_Ug
      omega
  have huniv : U_set ∪ V_set = univ :=
    union_eq_univ_of_p2_disjoint hG hU_sub hconnU hno1U hU_c3 hfV hdisj hU_ext
  have hcardV : Fintype.card V = 12 :=
    card_fintype_of_disjoint_union_embed hfU hfV hdisj huniv
  have hpart := card_edges_eq_sum_of_partition G hdisj huniv
  have hEV : #(G.induce V_set).edges = 2 := card_edges_induce_loosePath_two_eq_two hG.isLinear hfV
  have hE1 : #(incEdgesAt G U_set 1) ≤ 4 :=
    card_incEdgesAt_one_le_four_of_p2 hG hU_sub hconnU hno1U hfV hdisj huniv
  have hE2 : #(incEdgesAt G U_set 2) ≤ 3 := by
    have hle : #(incEdgesAt G U_set 2) ≤ #U_set / 2 + #(centerPairs U_sub) :=
      card_incEdgesAt_two_le_half_add_centerPairs hG hU_sub hconnU hno1U hfV hdisj huniv
    have hU7 : #U_set = 7 := by
      rw [card_image_of_injective _ (isEmbed_iff.mp hfU).1, card_univ, Fintype.card_fin]
    have hcp0 : #(centerPairs U_sub) = 0 := by
      rw [← Iso.card_centerPairs_eq (isoMapEquiv φU _), centerPairs_graphL15_eq_empty, card_empty]
    omega
  have hEU : #(G.induce U_set).edges ≤ 7 :=
    card_edges_induce_le_seven_of_card_eq_seven hG.isLinear (by
      rw [card_image_of_injective _ (isEmbed_iff.mp hfU).1, card_univ, Fintype.card_fin])
  have hdense := hG.dense
  rw [hcardV] at hdense
  omega

/-- Induced-subhypergraph avoidance for `P_2` and `L_{15}` on disjoint vertex subsets. -/
theorem IsExtremalCandidate.not_embeds_p2_and_graphL15_of_disjoint {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) :
    ¬ ((loosePath 3 2).Embeds (G.induce U_set) ∧ graphL15.Embeds (G.induce V_set)) := by
  rintro ⟨hV, hU⟩
  rcases embeds_iff.mp hV with ⟨fV, hfV⟩; rcases embeds_iff.mp hU with ⟨fU, hfU⟩
  obtain ⟨hfV', hV_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 2) hfV
  obtain ⟨hfU', hU_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) isConnected_graphL15 hfU
  exact hG.not_embeds_disjoint_p2_and_graphL15 hfV' hfU' (hdisj.mono hV_sub hU_sub)

/-- An extremal candidate `G` contains no vertex-disjoint copies of `P_2` (`loosePath 3 2`) and
`P_3` (`loosePath 3 3`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_p2_and_p3 {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    {fU : Fin 7 → V} (hfU : (loosePath 3 3).IsEmbed G fU) :
    ¬ Disjoint (univ.image fV) (univ.image fU) := fun hdisjVU ↦ by
  let V_set := univ.image fV
  let U_set := univ.image fU
  have hdisj : Disjoint U_set V_set := hdisjVU.symm
  have hconnU := isConnected_restrict_of_isEmbed (isConnected_loosePath_three 3) hfU
  have hP3_res := embeds_restrict_of_isEmbed hfU
  have hnsU := not_isStarSubgraph_of_embeds_p3_or_c3 (hG.isLinear.restrict U_set) hconnU
    (Or.inl hP3_res)
  have hno1U : ∀ u : ↥U_set, ¬ IsCenter (G.restrict U_set) u := fun u hc ↦
    hnsU ((isStarSubgraph_iff_exists_isCenter (hG.isLinear.restrict U_set) hconnU).mpr ⟨u, hc⟩)
  have hU_p3 : (loosePath 3 3).Embeds (G.induce U_set) ∨
      (looseCycle 3 3).Embeds (G.induce U_set) :=
    Or.inl (embeds_induce_of_embeds_restrict hP3_res)
  have hU_ext : ∀ g ∈ G.edges, Disjoint g V_set → 1 ≤ #(g ∩ U_set) → #(g ∩ U_set) ≤ 2 → False :=
    fun g hg hdisjV hc1 hc2 ↦ by
      have hconn_Ug := isConnected_restrict_union_edge hconnU hg (card_pos.mp hc1)
      have hP3_Ug := embeds_restrict_mono (subset_union_left : U_set ⊆ U_set ∪ g) hP3_res
      have hiso := hG.isIso_loosePath_three_of_disjoint_isConnected
        (disjoint_union_left.mpr ⟨hdisj, hdisjV⟩) hconn_Ug hP3_Ug (embeds_restrict_of_isEmbed hfV)
      rcases isIso_iff.mp hiso with ⟨φ⟩
      have hcard3 : #(G.induce (U_set ∪ g)).edges = 3 := by
        rw [← card_edges_restrict, φ.card_edges_eq, card_edges_loosePath (by decide) 3]
      have h3_le : 3 ≤ #(G.induce U_set).edges := by
        rw [← card_edges_restrict]
        exact three_le_card_edges_of_not_isStarSubgraph (hG.isLinear.restrict U_set) hconnU hnsU
      have hg_notU : g ∉ (G.induce U_set).edges := fun hm ↦ by
        have hsub := (mem_induce_edges_iff.mp hm).2
        rw [inter_eq_left.mpr hsub, G.edge_card g hg] at hc2
        omega
      have hsub_Ug : (G.induce U_set).edges ⊂ (G.induce (U_set ∪ g)).edges :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦
          mem_induce_edges_iff.mpr ⟨(mem_induce_edges_iff.mp he).1,
            (mem_induce_edges_iff.mp he).2.trans subset_union_left⟩,
          fun hEq ↦ hg_notU (hEq ▸ mem_induce_edges_iff.mpr ⟨hg, subset_union_right⟩)⟩
      have hlt := card_lt_card hsub_Ug
      omega
  have huniv : U_set ∪ V_set = univ :=
    union_eq_univ_of_p2_disjoint hG Subset.rfl hconnU hno1U hU_p3 hfV hdisj hU_ext
  have hisoU := hG.isIso_loosePath_three_of_disjoint_isConnected hdisj hconnU hP3_res
    (embeds_restrict_of_isEmbed hfV)
  rcases isIso_iff.mp hisoU with ⟨φU⟩
  have hcardV : Fintype.card V = 12 :=
    card_fintype_of_disjoint_union_embed hfU hfV hdisj huniv
  have hpart := card_edges_eq_sum_of_partition G hdisj huniv
  have hEV : #(G.induce V_set).edges = 2 := card_edges_induce_loosePath_two_eq_two hG.isLinear hfV
  have hE1 : #(incEdgesAt G U_set 1) ≤ 4 :=
    card_incEdgesAt_one_le_four_of_p2 hG Subset.rfl hconnU hno1U hfV hdisj huniv
  have hE2 : #(incEdgesAt G U_set 2) ≤ 7 := by
    have hle : #(incEdgesAt G U_set 2) ≤ #U_set / 2 + #(centerPairs (G.restrict U_set)) :=
      card_incEdgesAt_two_le_half_add_centerPairs hG Subset.rfl hconnU hno1U hfV hdisj huniv
    have hU7 : #U_set = 7 := by
      rw [card_image_of_injective _ (isEmbed_iff.mp hfU).1, card_univ, Fintype.card_fin]
    have hcp4 : #(centerPairs (G.restrict U_set)) = 4 := by
      rw [Iso.card_centerPairs_eq φU, card_centerPairs_loosePath_three]
    omega
  have hEU : #(G.induce U_set).edges = 3 := by
    rw [← card_edges_restrict, φU.card_edges_eq, card_edges_loosePath (by decide) 3]
  have hdense := hG.dense
  rw [hcardV] at hdense
  omega

/-- Induced-subhypergraph avoidance for `P_2` and `P_3` on disjoint vertex subsets. -/
theorem IsExtremalCandidate.not_embeds_p2_and_p3_of_disjoint {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) :
    ¬ ((loosePath 3 2).Embeds (G.induce U_set) ∧ (loosePath 3 3).Embeds (G.induce V_set)) := by
  rintro ⟨hV, hU⟩
  rcases embeds_iff.mp hV with ⟨fV, hfV⟩; rcases embeds_iff.mp hU with ⟨fU, hfU⟩
  obtain ⟨hfV', hV_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 2) hfV
  obtain ⟨hfU', hU_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 3) hfU
  exact hG.not_embeds_disjoint_p2_and_p3 hfV' hfU' (hdisj.mono hV_sub hU_sub)

/-- An extremal candidate `G` contains no vertex-disjoint copies of `P_2` (`loosePath 3 2`) and
`C_3` (`looseCycle 3 3`). -/
theorem IsExtremalCandidate.not_embeds_disjoint_p2_and_c3 {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    {fU : Fin 6 → V} (hfU : (looseCycle 3 3).IsEmbed G fU) :
    ¬ Disjoint (univ.image fV) (univ.image fU) := fun hdisjVU ↦ by
  let V_set := univ.image fV
  let U_set := univ.image fU
  have hdisj : Disjoint U_set V_set := hdisjVU.symm
  have hconnU := isConnected_restrict_of_isEmbed
    (isConnected_looseCycle (by decide) (by decide)) hfU
  have hC3_res := embeds_restrict_of_isEmbed hfU
  have hnsU := not_isStarSubgraph_of_embeds_p3_or_c3 (hG.isLinear.restrict U_set) hconnU
    (Or.inr hC3_res)
  have hno1U : ∀ u : ↥U_set, ¬ IsCenter (G.restrict U_set) u := fun u hc ↦
    hnsU ((isStarSubgraph_iff_exists_isCenter (hG.isLinear.restrict U_set) hconnU).mpr ⟨u, hc⟩)
  have hU_c3 : (loosePath 3 3).Embeds (G.induce U_set) ∨
      (looseCycle 3 3).Embeds (G.induce U_set) :=
    Or.inr (embeds_induce_of_embeds_restrict hC3_res)
  have hP2_ind := embeds_induce_of_embeds_restrict (embeds_restrict_of_isEmbed hfV)
  have hU_ext : ∀ g ∈ G.edges, Disjoint g V_set → 1 ≤ #(g ∩ U_set) → #(g ∩ U_set) ≤ 2 → False :=
    fun g hg hdisjV hc1 hc2 ↦ by
      have hdisj' : Disjoint V_set (U_set ∪ g) :=
        disjoint_union_right.mpr ⟨hdisj.symm, hdisjV.symm⟩
      rcases embeds_loosePath_three_or_graphL15_of_c3_add_edge hG.isLinear hfU hg hc1 hc2 with
        hP3 | hL15
      · exact hG.not_embeds_p2_and_p3_of_disjoint hdisj' ⟨hP2_ind, hP3⟩
      · exact hG.not_embeds_p2_and_graphL15_of_disjoint hdisj' ⟨hP2_ind, hL15⟩
  have huniv : U_set ∪ V_set = univ :=
    union_eq_univ_of_p2_disjoint hG Subset.rfl hconnU hno1U hU_c3 hfV hdisj hU_ext
  have hcardV : Fintype.card V = 11 :=
    card_fintype_of_disjoint_union_embed hfU hfV hdisj huniv
  have hpart := card_edges_eq_sum_of_partition G hdisj huniv
  have hEV : #(G.induce V_set).edges = 2 := card_edges_induce_loosePath_two_eq_two hG.isLinear hfV
  have hE1 : #(incEdgesAt G U_set 1) ≤ 4 :=
    card_incEdgesAt_one_le_four_of_p2 hG Subset.rfl hconnU hno1U hfV hdisj huniv
  have hEU_le : #(G.induce U_set).edges ≤ 4 :=
    card_edges_induce_looseCycle_three_le_four hG.isLinear hfU
  have hbound : #(G.induce U_set).edges + #(incEdgesAt G U_set 2) ≤ 7 := by
    by_cases h4 : #(G.induce U_set).edges = 4
    · have hE2 : #(incEdgesAt G U_set 2) ≤ 3 :=
        card_incEdgesAt_two_looseCycle_three_le_of_card_four hG.isLinear hfU h4
      omega
    · have hv2_notU : fV 2 ∉ U_set :=
        disjoint_right.mp hdisj (mem_image_of_mem fV (mem_univ 2))
      have hE2 : #(incEdgesAt G U_set 2) ≤ 4 :=
        card_incEdgesAt_two_looseCycle_three_compl_le hG.isLinear hfU hv2_notU
          fun e he hv2_not ↦ isCenterPair_of_incEdgesAt_two_not_mem_v2 hG Subset.rfl hconnU hno1U
            hfV hdisj huniv he hv2_not
      omega
  have hdense := hG.dense
  rw [hcardV] at hdense
  omega

/-- Induced-subhypergraph avoidance for `P_2` and `C_3` on disjoint vertex subsets. -/
theorem IsExtremalCandidate.not_embeds_p2_and_c3_of_disjoint {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set) :
    ¬ ((loosePath 3 2).Embeds (G.induce U_set) ∧
      (looseCycle 3 3).Embeds (G.induce V_set)) := by
  rintro ⟨hV, hU⟩
  rcases embeds_iff.mp hV with ⟨fV, hfV⟩; rcases embeds_iff.mp hU with ⟨fU, hfU⟩
  obtain ⟨hfV', hV_sub⟩ :=
    isEmbed_and_image_subset_of_induce (by decide) (isConnected_loosePath_three 2) hfV
  obtain ⟨hfU', hU_sub⟩ := isEmbed_and_image_subset_of_induce (by decide)
    (isConnected_looseCycle (by decide) (by decide)) hfU
  exact hG.not_embeds_disjoint_p2_and_c3 hfV' hfU' (hdisj.mono hV_sub hU_sub)

/-- If `U_set` and `V_set` are disjoint vertex subsets of an extremal candidate `G` such that
`G.restrict U_set` is connected and `G.restrict V_set` embeds `P_2`, then `G.restrict U_set` is a
loose star. -/
theorem IsExtremalCandidate.isStarSubgraph_of_disjoint_isConnected {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set)
    (hconnU : (G.restrict U_set).toHypergraph.IsConnected)
    (hP2 : (loosePath 3 2).Embeds (G.restrict V_set)) :
    IsStarSubgraph (G.restrict U_set) := by
  rw [isStarSubgraph_iff_not_embeds_p3_c3 (hG.isLinear.restrict U_set) hconnU]
  have hP2_ind := embeds_induce_of_embeds_restrict hP2
  refine ⟨fun hP3 ↦ ?_, fun hC3 ↦ ?_⟩
  · exact hG.not_embeds_p2_and_p3_of_disjoint hdisj.symm
      ⟨hP2_ind, embeds_induce_of_embeds_restrict hP3⟩
  · exact hG.not_embeds_p2_and_c3_of_disjoint hdisj.symm
      ⟨hP2_ind, embeds_induce_of_embeds_restrict hC3⟩

/-- After deleting the vertices of an arbitrary embedded `P_2` (`loosePath 3 2`) in an extremal
candidate `G`, every connected component of `G.restrict ((univ.image fV)ᶜ)` is a loose star. -/
theorem IsExtremalCandidate.isStarSubgraph_of_mem_components_compl_p2 {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    {fV : Fin 5 → V} (hfV : (loosePath 3 2).IsEmbed G fV)
    {C : Finset ↥((univ.image fV)ᶜ : Finset V)}
    (hC : C ∈ (G.restrict ((univ.image fV)ᶜ : Finset V)).components) :
    IsStarSubgraph ((G.restrict ((univ.image fV)ᶜ : Finset V)).restrict C) := by
  classical
  let V_set := univ.image fV
  let C' := C.map (Function.Embedding.subtype _)
  obtain ⟨_, hC'S, hconnC', _⟩ := restrict_component_isConnected hC
  have hdisj : Disjoint C' V_set := disjoint_left.mpr fun x hx hxV ↦
    (mem_compl.mp (hC'S hx)) hxV
  have hmemC : ∀ {x : V} (hx : x ∈ C'), (⟨x, hC'S hx⟩ : ↥(V_setᶜ : Finset V)) ∈ C :=
    fun {x} hx ↦ by
      rcases mem_map.mp hx with ⟨q, hq, hqx⟩
      exact (Subtype.ext hqx : q = ⟨x, hC'S hx⟩) ▸ hq
  let φ : ↥C' ≃ ↥C :=
    { toFun := fun x ↦ ⟨⟨x.1, hC'S x.2⟩, hmemC x.2⟩
      invFun := fun q ↦ ⟨q.1.1, mem_map.mpr ⟨q.1, q.2, rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hiso : (G.restrict C').Iso ((G.restrict (V_setᶜ : Finset V)).restrict C) :=
    ⟨φ, fun e _ ↦ by
      rw [mem_edges_restrict_iff, mem_edges_restrict_iff, mem_edges_restrict_iff]
      have hmap : ((e.map φ.toEmbedding).map (Function.Embedding.subtype _)).map
          (Function.Embedding.subtype _) = e.map (Function.Embedding.subtype _) := by
        ext v; simp only [mem_map, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨a, ⟨b, ⟨c, hce, hbc⟩, hab⟩, hbv⟩
          exact ⟨c, hce, by rw [← hbv, ← hab, ← hbc]; rfl⟩
        · rintro ⟨c, hce, hcv⟩
          exact ⟨⟨c.1, hC'S c.2⟩, ⟨φ c, ⟨c, hce, rfl⟩, rfl⟩, hcv⟩
      rw [hmap]⟩
  have hstar := hG.isStarSubgraph_of_disjoint_isConnected hdisj hconnC'
    (embeds_restrict_of_isEmbed hfV)
  rcases (isStarSubgraph_def _).mp hstar with ⟨k, hk⟩
  exact (isStarSubgraph_def _).mpr ⟨k, (isIso_iff.mpr ⟨hiso.symm⟩).trans hk⟩

end Lemma312

end Papers.arxiv_2601_19068
