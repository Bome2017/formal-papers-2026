module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicun Zhen, Shouxian Zhu, Shipeng Mao, "An
   efficient and rigorous criterion for the admissible time step of deforming grids in
   generalized Lagrangian and ALE methods", arXiv:2609.18308, https://arxiv.org/abs/2609.18308.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18308.PuncturedCovering
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Punctured Chart Local-Homeomorphism Transfer for Interior Singularities

This module lifts punctured local homeomorphism hypotheses on interior regular grid neighborhoods
(an interior chart punctured by `S`) to full local homeomorphisms of `ϕ s₀` at `x`, together with
shared generic fiber and open-embedding transfer lemmas used by both interior and boundary gluing:

1. Generic singleton-fiber extraction inside any nonempty open subset `W ⊆ Ω`
   (`exists_unique_fiber_in_open`) and open-image membership for element interiors
   (`mem_interior_image_of_mem_interior_elem`);
2. Subtype-codomain and domain-restriction monotonicity open-embedding helpers
   (`isOpenEmbedding_subtype_codomain`, `isOpenEmbedding_domRestrict_mono`);
3. Disjoint-neighborhood double-preimage contradiction via Lemma 1(3)
   (`false_of_disjoint_nbhd_fiber_eq`);
4. Full punctured interior local-homeomorphism upgrade
   (`isLocalHomeomorphOn_interior_of_punctured`).

## Main declarations

- `Papers.arxiv_2609_18308.exists_unique_fiber_in_open`
- `Papers.arxiv_2609_18308.mem_interior_image_of_mem_interior_elem`
- `Papers.arxiv_2609_18308.isOpenEmbedding_subtype_codomain`
- `Papers.arxiv_2609_18308.isOpenEmbedding_domRestrict_mono`
- `Papers.arxiv_2609_18308.false_of_disjoint_nbhd_fiber_eq`
- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_interior_of_punctured`

## Source correspondence

Corresponds to the punctured local-injectivity and invariance-of-domain arguments for interior
edges and interior vertices in Section 2, Proof of Theorem 1 (`\label{thm: criterion}`, lines
201–235) of `cas-sc-sample.tex` (`arXiv:2609.18308`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Set Topology Metric Filter MeasureTheory

/-- Any nonempty open subset `W ⊆ Ω` contains a point `x₀` whose `ϕ s₀`-fiber in `Ω` has
cardinality `1`. -/
theorem exists_unique_fiber_in_open {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition d Ω ι} (hNull : HasNullSkeleton K)
    {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d} {ϕElem : ι → ℝ → Euc d → Euc d}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {W : Set (Euc d)} (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hW_Ω : W ⊆ Ω) :
    ∃ x₀ ∈ W, Nat.card {z ∈ Ω | ϕ s₀ z = ϕ s₀ x₀} = 1 := by
  by_contra hnone
  push Not at hnone
  have hae := lemma1_ae_fiber_card_eq_one hΩ hNull hϕ
  rw [ae_iff] at hae
  have hsub : W ⊆ {x : Euc d | ¬(x ∈ Ω → Nat.card {z ∈ Ω | ϕ s₀ z = ϕ s₀ x} = 1)} := by
    intro x hx h
    exact hnone x hx (h (hW_Ω hx))
  have hnull : volume W = 0 := measure_mono_null hsub hae
  exact (hW_open.measure_pos (μ := volume) hW_ne).ne' hnull

/-- At any element interior point `w ∈ interior (K.elem i)`, the image `ϕ s₀ w` lies in
`interior Ω`. -/
theorem mem_interior_image_of_mem_interior_elem {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {i : ι} {w : Euc d} (hw : w ∈ interior (K.elem i)) :
    ϕ s₀ w ∈ interior Ω := by
  obtain ⟨r, _, _, hr_pos, hcb_int, _, _, _, hemb, _, _⟩ :=
    exists_ball_isOpenEmbedding_of_mem_interior_elem hϕ hw
  have himg_open : IsOpen (ϕ s₀ '' Metric.ball w r) := by
    rw [← Set.range_domRestrict (ϕ s₀) (Metric.ball w r)]
    exact hemb.isOpen_range
  have himg_sub : ϕ s₀ '' Metric.ball w r ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact hϕ.mapsTo_domain_s₀
      (K.elem_subset i (interior_subset (hcb_int (Metric.ball_subset_closedBall hz))))
  exact interior_maximal himg_sub himg_open ⟨w, Metric.mem_ball_self hr_pos, rfl⟩

/-- Lift an `IsOpenEmbedding` composed with `Subtype.val` to the subtype codomain `s`. -/
theorem isOpenEmbedding_subtype_codomain {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {s : Set β} (f : α → s)
    (hf : IsOpenEmbedding (Subtype.val ∘ f)) : IsOpenEmbedding f := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hf.continuous.subtype_mk _)
    (fun a b hab ↦ hf.injective (congrArg Subtype.val hab))
    fun U hU ↦ ?_
  have hU_open : IsOpen ((Subtype.val ∘ f) '' U) := hf.isOpenMap U hU
  have hpre_eq : (Subtype.val ⁻¹' ((Subtype.val ∘ f) '' U) : Set s) = f '' U := by
    ext ⟨y, hy⟩
    simp [Subtype.ext_iff]
  rw [← hpre_eq]
  exact hU_open.preimage continuous_subtype_val

/-- Restricting an open embedding `t.domRestrict f` to an open subset `s ⊆ t` yields an
`IsOpenEmbedding` on `s`. -/
theorem isOpenEmbedding_domRestrict_mono {d : ℕ} {f : Euc d → Euc d}
    {s t : Set (Euc d)} (hs : IsOpen s) (hst : s ⊆ t)
    (hemb : IsOpenEmbedding (t.domRestrict f)) :
    IsOpenEmbedding (s.domRestrict f) := by
  let j : s → t := fun w ↦ ⟨w.1, hst w.2⟩
  have hj : IsOpenEmbedding j := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_subtype_val.subtype_mk _)
      (fun a b hab ↦ Subtype.ext (congrArg (fun z : t ↦ z.1) hab))
      fun U hU ↦ ?_
    have hU_euc : IsOpen (Subtype.val '' U : Set (Euc d)) := hs.isOpenMap_subtype_val U hU
    have hpre : (Subtype.val ⁻¹' (Subtype.val '' U : Set (Euc d)) : Set t) = j '' U := by
      ext ⟨w, hw⟩
      simp [j, Subtype.ext_iff]
    rw [← hpre]
    exact hU_euc.preimage continuous_subtype_val
  exact hemb.comp hj

/-- If every interior image in an open neighborhood `B_img` of `ϕ s₀ p_euc` admits a preimage in
`Ω \ N_p` disjoint from an open neighborhood `N_p` of `p_euc`, Lemma 1(3) yields a contradiction.
-/
theorem false_of_disjoint_nbhd_fiber_eq {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition d Ω ι} (hNull : HasNullSkeleton K)
    {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d} {ϕElem : ι → ℝ → Euc d → Euc d}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {p_euc : Euc d} (hpΩ : p_euc ∈ Ω)
    {N_p B_img : Set (Euc d)} (hN_open : IsOpen N_p) (hpN : p_euc ∈ N_p)
    (hB_open : IsOpen B_img) (hpB : ϕ s₀ p_euc ∈ B_img)
    (hpre : ∀ w ∈ interior Ω ∩ B_img, ∃ z ∈ Ω, z ∉ N_p ∧ ϕ s₀ z = w) :
    False := by
  have hs₀ : s₀ ∈ Set.Icc 0 s₀ := Set.right_mem_Icc.mpr hϕ.s₀_pos.le
  have hpU : p_euc ∈ ⋃ i, K.elem i := by rw [K.iUnion_elem]; exact hpΩ
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpU
  obtain ⟨W_i, hW_i_open, hKiW, hCont_i⟩ := hϕ.elem_open_nbhd i
  let V_p : Set (Euc d) := N_p ∩ (W_i ∩ (ϕElem i s₀) ⁻¹' B_img)
  have hVp_open : IsOpen V_p :=
    hN_open.inter (hCont_i.continuousOn.isOpen_inter_preimage hW_i_open hB_open)
  have hp_Vp : p_euc ∈ V_p := by
    refine ⟨hpN, hKiW hpi, ?_⟩
    change ϕElem i s₀ p_euc ∈ B_img
    rwa [← hϕ.agrees_on_elem i s₀ hs₀ p_euc hpi]
  have hp_cl : p_euc ∈ closure (interior (K.elem i)) := by
    rw [K.closure_interior_elem i]
    exact hpi
  obtain ⟨w₀, hw₀_Vp, hw₀_int⟩ := mem_closure_iff.mp hp_cl V_p hVp_open hp_Vp
  let O_p : Set (Euc d) := V_p ∩ interior (K.elem i)
  have hOp_open : IsOpen O_p := hVp_open.inter isOpen_interior
  have hOp_ne : O_p.Nonempty := ⟨w₀, hw₀_Vp, hw₀_int⟩
  have hOp_Ω : O_p ⊆ Ω := inter_subset_right.trans (interior_subset.trans (K.elem_subset i))
  obtain ⟨w, hw_Op, hw_uniq⟩ := exists_unique_fiber_in_open hΩ hNull hϕ hOp_open hOp_ne hOp_Ω
  have hw_img_int : ϕ s₀ w ∈ interior Ω := mem_interior_image_of_mem_interior_elem hϕ hw_Op.2
  have hw_img_B : ϕ s₀ w ∈ B_img := by
    rw [hϕ.agrees_on_elem i s₀ hs₀ w (interior_subset hw_Op.2)]
    exact hw_Op.1.2.2
  obtain ⟨z, hzΩ, hz_nN, hfz⟩ := hpre (ϕ s₀ w) ⟨hw_img_int, hw_img_B⟩
  obtain ⟨x₁, hx₁⟩ := Nat.card_eq_one_iff_exists.mp hw_uniq
  have hw_fib : (⟨w, hOp_Ω hw_Op, rfl⟩ : {u ∈ Ω | ϕ s₀ u = ϕ s₀ w}) = x₁ := hx₁ _
  have hz_fib : (⟨z, hzΩ, hfz⟩ : {u ∈ Ω | ϕ s₀ u = ϕ s₀ w}) = x₁ := hx₁ _
  have hzw : z = w := congrArg Subtype.val (hz_fib.trans hw_fib.symm)
  exact hz_nN (hzw ▸ hw_Op.1.1)

/-- Lift a punctured interior-chart local homeomorphism assumption off a closed thin set `S`
(preserving connectedness of open neighborhoods and containing `0` inside a single element
`K.elem i`) to `IsLocalHomeomorphOn` at `⟨x, hxΩ⟩`. -/
theorem isLocalHomeomorphOn_interior_of_punctured {d : ℕ} {Ω : Set (Euc d)}
    (hΩ : IsCompactDomain Ω) {ι : Type*} [Finite ι] {K : GridDecomposition d Ω ι}
    (hNull : HasNullSkeleton K) {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc d} (hx_int : x ∈ interior Ω)
    {ε : ℝ} (hε : 0 < ε) {U : Set (Euc d)} (hU_int : U ⊆ interior Ω)
    {Φ : Euc d → Euc d} (hΦ_bij : Set.BijOn Φ (Metric.ball 0 ε) U)
    (hΦ_cont : ContinuousOn Φ (Metric.ball 0 ε)) (hΦ0 : Φ 0 = x)
    {S : Set (Euc d)} (hS_closed : IsClosed S) (h0_S : (0 : Euc d) ∈ S)
    (hΦ_S_elem : ∃ i, x ∈ K.elem i ∧ ∀ u ∈ Metric.ball 0 ε ∩ S, Φ u ∈ K.elem i)
    (hloc : ∀ u (hu : u ∈ Metric.ball 0 ε \ S),
      IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
        {⟨Φ u, interior_subset (hU_int (hΦ_bij.mapsTo hu.1))⟩})
    (hconn : ∀ V : Set (Euc d), IsOpen V → IsConnected V → IsConnected (V \ S)) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
      {⟨x, interior_subset hx_int⟩} := by
  cases d with
  | zero =>
    have hxΩ : x ∈ Ω := interior_subset hx_int
    have hK_nS : x ∉ K.skeleton := by
      rw [hasNullSkeleton_zero_iff.mp hNull]
      exact notMem_empty x
    obtain ⟨i, hxi, _⟩ := K.existsUnique_mem_interior_of_notMem_skeleton hxΩ hK_nS
    exact isLocalHomeomorphOn_of_mem_interior_elem hϕ hxi
  | succ m =>
    have hxΩ : x ∈ Ω := interior_subset hx_int
    obtain ⟨r_elem, hr_elem_pos, _, h_elem_inj, _⟩ := exists_ball_elem_injOn hϕ hxΩ
    have hΦ_at0 : ContinuousAt Φ 0 :=
      hΦ_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
    have hpre_nhds : Φ ⁻¹' Metric.ball x r_elem ∈ 𝓝 (0 : Euc (m + 1)) :=
      hΦ_at0.preimage_mem_nhds
        (by rw [hΦ0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_elem_pos))
    obtain ⟨δ_r, hδ_r_pos, hδ_r_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hpre_nhds
    let δ_big : ℝ := min ε δ_r
    have hδ_big_pos : 0 < δ_big := lt_min hε hδ_r_pos
    let δ : ℝ := δ_big / 2
    have hδ_pos : 0 < δ := half_pos hδ_big_pos
    have hδ_lt_big : δ < δ_big := half_lt_self hδ_big_pos
    have hcb_sub_ball : Metric.closedBall (0 : Euc (m + 1)) δ ⊆ Metric.ball 0 δ_big :=
      Metric.closedBall_subset_ball hδ_lt_big
    have hbig_sub_ε : Metric.ball (0 : Euc (m + 1)) δ_big ⊆ Metric.ball 0 ε :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hbig_sub_elem : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ_big,
        Φ u ∈ Metric.closedBall x r_elem := fun u hu ↦
      Metric.ball_subset_closedBall (hδ_r_sub (Metric.ball_subset_ball (min_le_right _ _) hu))
    let G : Euc (m + 1) → Euc (m + 1) := ϕ s₀ ∘ Φ
    have hG_cont : ContinuousOn G (Metric.closedBall 0 δ) := by
      refine hϕ.continuousOn_s₀.comp (hΦ_cont.mono (hcb_sub_ball.trans hbig_sub_ε)) ?_
      intro u hu
      exact interior_subset (hU_int (hΦ_bij.mapsTo (hbig_sub_ε (hcb_sub_ball hu))))
    have hG_loc : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ \ S, ∃ r > 0,
        Metric.ball u r ⊆ Metric.ball 0 δ \ S ∧
        IsOpenEmbedding ((Metric.ball u r).domRestrict G) := by
      intro u ⟨hu_δ, hu_nS⟩
      have huε : u ∈ Metric.ball 0 ε :=
        hbig_sub_ε (hcb_sub_ball (Metric.ball_subset_closedBall hu_δ))
      have hΦu_int : Φ u ∈ interior Ω := hU_int (hΦ_bij.mapsTo huε)
      obtain ⟨r₀, hr₀_pos, _, hemb_f⟩ :=
        exists_ball_openEmbedding_of_isLocalHomeomorphOn_interior hϕ.mapsTo_domain_s₀
          hϕ.continuousOn_s₀ hΦu_int (hloc u ⟨huε, hu_nS⟩)
      have hΦ_at_u : ContinuousAt Φ u := hΦ_cont.continuousAt (Metric.isOpen_ball.mem_nhds huε)
      have hnhds_u : (Metric.ball 0 δ \ S) ∩ Φ ⁻¹' Metric.ball (Φ u) r₀ ∈ 𝓝 u :=
        Filter.inter_mem ((Metric.isOpen_ball.sdiff hS_closed).mem_nhds ⟨hu_δ, hu_nS⟩)
          (hΦ_at_u.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos)))
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds_u
      refine ⟨r, hr_pos, fun w hw ↦ (hr_sub hw).1, ?_⟩
      let j_Φ : Metric.ball u r → Metric.ball (Φ u) r₀ := fun w ↦ ⟨Φ w.1, (hr_sub w.2).2⟩
      have hj_emb : IsOpenEmbedding j_Φ := by
        have hcont_Φr : ContinuousOn Φ (Metric.ball u r) :=
          hΦ_cont.mono (fun w hw ↦ hbig_sub_ε
            (hcb_sub_ball (Metric.ball_subset_closedBall (hr_sub hw).1.1)))
        have hinj_Φr : Set.InjOn Φ (Metric.ball u r) :=
          hΦ_bij.injOn.mono (fun w hw ↦ hbig_sub_ε
            (hcb_sub_ball (Metric.ball_subset_closedBall (hr_sub hw).1.1)))
        exact isOpenEmbedding_subtype_codomain j_Φ
          (Metric.isOpen_ball.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
            (E := Euc (m + 1)) (F := Euc (m + 1)) hcont_Φr hinj_Φr rfl)
      have hcomp : (Metric.ball u r).domRestrict G =
          (Metric.ball (Φ u) r₀).domRestrict (ϕ s₀) ∘ j_Φ := rfl
      rw [hcomp]
      exact hemb_f.comp hj_emb
    obtain ⟨i_S, hxi_S, hS_elem⟩ := hΦ_S_elem
    have hG_inj_S : Set.InjOn G (Metric.closedBall 0 δ ∩ S) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁ε : p₁ ∈ Metric.ball 0 ε := hbig_sub_ε (hcb_sub_ball hp₁.1)
      have hp₂ε : p₂ ∈ Metric.ball 0 ε := hbig_sub_ε (hcb_sub_ball hp₂.1)
      have hp₁_cb : Φ p₁ ∈ Metric.closedBall x r_elem := hbig_sub_elem p₁ (hcb_sub_ball hp₁.1)
      have hp₂_cb : Φ p₂ ∈ Metric.closedBall x r_elem := hbig_sub_elem p₂ (hcb_sub_ball hp₂.1)
      have hp₁_elem : Φ p₁ ∈ K.elem i_S := hS_elem p₁ ⟨hp₁ε, hp₁.2⟩
      have hp₂_elem : Φ p₂ ∈ K.elem i_S := hS_elem p₂ ⟨hp₂ε, hp₂.2⟩
      obtain ⟨hinj_i, heq_i⟩ := h_elem_inj i_S hxi_S
      have hϕ_eq : ϕElem i_S s₀ (Φ p₁) = ϕElem i_S s₀ (Φ p₂) := by
        rw [← heq_i ⟨hp₁_cb, hp₁_elem⟩, ← heq_i ⟨hp₂_cb, hp₂_elem⟩]
        exact heq
      exact hΦ_bij.injOn hp₁ε hp₂ε (hinj_i hp₁_cb hp₂_cb hϕ_eq)
    have hG_disj : ∀ q ∈ Metric.closedBall 0 δ \ S,
        ∀ p ∈ Metric.closedBall 0 δ ∩ S, G q ≠ G p := by
      intro q hq p hp heq
      have hq_big : q ∈ Metric.ball 0 δ_big \ S := ⟨hcb_sub_ball hq.1, hq.2⟩
      have hqε : q ∈ Metric.ball 0 ε := hbig_sub_ε hq_big.1
      have hpε : p ∈ Metric.ball 0 ε := hbig_sub_ε (hcb_sub_ball hp.1)
      have hqp : q ≠ p := fun h ↦ hq.2 (h ▸ hp.2)
      have hΦ_ne : Φ q ≠ Φ p := fun h ↦ hqp (hΦ_bij.injOn hqε hpε h)
      let r_sep : ℝ := dist (Φ q) (Φ p) / 2
      have hr_sep_pos : 0 < r_sep := half_pos (dist_pos.mpr hΦ_ne)
      have hΦq_int : Φ q ∈ interior Ω := hU_int (hΦ_bij.mapsTo hqε)
      obtain ⟨r₀, hr₀_pos, _, hemb_f⟩ :=
        exists_ball_openEmbedding_of_isLocalHomeomorphOn_interior hϕ.mapsTo_domain_s₀
          hϕ.continuousOn_s₀ hΦq_int (hloc q ⟨hqε, hq.2⟩)
      have hΦ_at_q : ContinuousAt Φ q := hΦ_cont.continuousAt (Metric.isOpen_ball.mem_nhds hqε)
      have hnhds_q : Metric.ball 0 ε ∩ Φ ⁻¹' (Metric.ball (Φ q) r₀ ∩ Metric.ball (Φ q) r_sep) ∈
          𝓝 q :=
        Filter.inter_mem (Metric.isOpen_ball.mem_nhds hqε)
          (hΦ_at_q.preimage_mem_nhds ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
            ⟨Metric.mem_ball_self hr₀_pos, Metric.mem_ball_self hr_sep_pos⟩))
      obtain ⟨r_q, hr_q_pos, hr_q_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds_q
      have hemb_Gq : IsOpenEmbedding ((Metric.ball q r_q).domRestrict G) := by
        have hcont_Φq : ContinuousOn Φ (Metric.ball q r_q) :=
          hΦ_cont.mono (fun w hw ↦ (hr_q_sub hw).1)
        have hinj_Φq : Set.InjOn Φ (Metric.ball q r_q) :=
          hΦ_bij.injOn.mono (fun w hw ↦ (hr_q_sub hw).1)
        let j_Φ : Metric.ball q r_q → Metric.ball (Φ q) r₀ := fun w ↦ ⟨Φ w.1, (hr_q_sub w.2).2.1⟩
        have hj_emb : IsOpenEmbedding j_Φ := isOpenEmbedding_subtype_codomain j_Φ
          (Metric.isOpen_ball.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
            (E := Euc (m + 1)) (F := Euc (m + 1)) hcont_Φq hinj_Φq rfl)
        have hcomp : (Metric.ball q r_q).domRestrict G =
            (Metric.ball (Φ q) r₀).domRestrict (ϕ s₀) ∘ j_Φ := rfl
        rw [hcomp]
        exact hemb_f.comp hj_emb
      let B_img : Set (Euc (m + 1)) := G '' Metric.ball q r_q
      have hB_open : IsOpen B_img := by
        dsimp [B_img]
        rw [← Set.range_domRestrict G (Metric.ball q r_q)]
        exact hemb_Gq.isOpen_range
      have hpB : ϕ s₀ (Φ p) ∈ B_img := ⟨q, Metric.mem_ball_self hr_q_pos, heq⟩
      refine false_of_disjoint_nbhd_fiber_eq hΩ hNull hϕ
        (interior_subset (hU_int (hΦ_bij.mapsTo hpε))) Metric.isOpen_ball
        (Metric.mem_ball_self hr_sep_pos) hB_open hpB ?_
      rintro w ⟨_, ⟨u, hu, rfl⟩⟩
      have hu_sep : Φ u ∈ Metric.ball (Φ q) r_sep := (hr_q_sub hu).2.2
      refine ⟨Φ u, interior_subset (hU_int (hΦ_bij.mapsTo (hr_q_sub hu).1)), fun hmem ↦ ?_, rfl⟩
      have htri : dist (Φ q) (Φ p) ≤ dist (Φ q) (Φ u) + dist (Φ u) (Φ p) :=
        dist_triangle (Φ q) (Φ u) (Φ p)
      have h1 : dist (Φ u) (Φ q) < r_sep := hu_sep
      have h2 : dist (Φ u) (Φ p) < r_sep := hmem
      rw [dist_comm] at h1
      linarith [show 2 * r_sep = dist (Φ q) (Φ p) by dsimp [r_sep]; ring]
    have huniq : ∀ V : Set (Euc (m + 1)), IsOpen V → IsConnected V → (0 : Euc (m + 1)) ∈ V →
        V ⊆ Metric.ball 0 δ → ∃ u₀ ∈ V \ S, ∀ u ∈ V \ S, G u = G u₀ → u = u₀ := by
      intro V hV_open hV_conn _ hV_sub
      have hVS_conn := hconn V hV_open hV_conn
      have hVS_open : IsOpen (V \ S) := hV_open.sdiff hS_closed
      have hVS_sub_ε : V \ S ⊆ Metric.ball 0 ε :=
        sdiff_subset.trans
          (hV_sub.trans (Metric.ball_subset_closedBall.trans (hcb_sub_ball.trans hbig_sub_ε)))
      have hΦ_VS_open : IsOpen (Φ '' (V \ S)) :=
        hVS_open.image_of_continuousOn_of_injOn (E := Euc (m + 1)) (F := Euc (m + 1))
          (hΦ_cont.mono hVS_sub_ε) (hΦ_bij.injOn.mono hVS_sub_ε) rfl
      obtain ⟨w₀, hw₀⟩ := hVS_conn.nonempty
      have hΦ_VS_ne : (Φ '' (V \ S)).Nonempty := ⟨Φ w₀, w₀, hw₀, rfl⟩
      have hΦ_VS_Ω : Φ '' (V \ S) ⊆ Ω := by
        rintro _ ⟨u, hu, rfl⟩
        exact interior_subset (hU_int (hΦ_bij.mapsTo (hVS_sub_ε hu)))
      obtain ⟨_, ⟨u₀, hu₀_VS, rfl⟩, hfib⟩ :=
        exists_unique_fiber_in_open hΩ hNull hϕ hΦ_VS_open hΦ_VS_ne hΦ_VS_Ω
      refine ⟨u₀, hu₀_VS, fun u hu hGu ↦ ?_⟩
      obtain ⟨x₁, hx₁⟩ := Nat.card_eq_one_iff_exists.mp hfib
      have h_u0 : (⟨Φ u₀, hΦ_VS_Ω ⟨u₀, hu₀_VS, rfl⟩, rfl⟩ :
          {z ∈ Ω | ϕ s₀ z = ϕ s₀ (Φ u₀)}) = x₁ := hx₁ _
      have h_u : (⟨Φ u, hΦ_VS_Ω ⟨u, hu, rfl⟩, hGu⟩ :
          {z ∈ Ω | ϕ s₀ z = ϕ s₀ (Φ u₀)}) = x₁ := hx₁ _
      exact hΦ_bij.injOn (hVS_sub_ε hu) (hVS_sub_ε hu₀_VS)
        (congrArg Subtype.val (h_u.trans h_u0.symm))
    obtain ⟨δ', hδ'_pos, hδ'_le, hG_inj⟩ := injOn_of_punctured_isLocalHomeomorph hδ_pos
      h0_S hG_cont hG_loc hG_inj_S hG_disj
      (fun V hVo hVc _ _ ↦ hconn V hVo hVc) huniq
    have hδ'_ε : δ' ≤ ε :=
      hδ'_le.trans (hδ_lt_big.le.trans (min_le_left _ _))
    let W : Set (Euc (m + 1)) := Φ '' Metric.ball 0 δ'
    have hW_open : IsOpen W :=
      Metric.isOpen_ball.image_of_continuousOn_of_injOn (E := Euc (m + 1)) (F := Euc (m + 1))
        (hΦ_cont.mono (Metric.ball_subset_ball hδ'_ε))
        (hΦ_bij.injOn.mono (Metric.ball_subset_ball hδ'_ε)) rfl
    have hxW : x ∈ W := ⟨0, Metric.mem_ball_self hδ'_pos, hΦ0⟩
    have hW_int : W ⊆ interior Ω := by
      rintro _ ⟨u, hu, rfl⟩
      exact hU_int (hΦ_bij.mapsTo (Metric.ball_subset_ball hδ'_ε hu))
    have hf_inj_W : Set.InjOn (ϕ s₀) W := by
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
      rw [hG_inj hu₁ hu₂ heq]
    have hemb_W : IsOpenEmbedding (W.domRestrict (ϕ s₀)) :=
      hW_open.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
        (E := Euc (m + 1)) (F := Euc (m + 1))
        (hϕ.continuousOn_s₀.mono (hW_int.trans interior_subset)) hf_inj_W rfl
    exact isLocalHomeomorphOn_singleton_of_interior_openEmbedding hϕ.mapsTo_domain_s₀ hxΩ
      hW_open hxW hW_int hemb_W

end Papers.arxiv_2609_18308
