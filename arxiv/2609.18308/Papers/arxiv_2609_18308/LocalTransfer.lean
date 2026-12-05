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

public import Papers.arxiv_2609_18308.MeasureGeneric
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Local Homeomorphism Transfer from Ambient Charts and Half-Ball Injectivity

This module extracts the reusable `IsLocalHomeomorphOn` transfer lemmas used across element
interiors, interfaces, edges, and vertices in the proof of Theorem 1:

1. Transfer from an ambient interior open embedding `W ⊆ interior Ω` to
   `hmaps.restrict f Ω Ω` (`isLocalHomeomorphOn_singleton_of_interior_openEmbedding`);
2. Continuous chart inversion from `Set.BijOn` on open Euclidean sets
   (`chart_inv_of_bijOn_continuousOn`);
3. Odd-reflection upgrade from half-ball boundary injectivity near `frontier Ω` to
   `IsLocalHomeomorphOn (hmaps.restrict f Ω Ω) {⟨x, hxΩ⟩}`
   (`isLocalHomeomorphOn_singleton_of_halfBall_injOn`);
4. Local homeomorphism at element interior points (`isLocalHomeomorphOn_of_mem_interior_elem`).

## Main declarations

- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_singleton_of_interior_openEmbedding`
- `Papers.arxiv_2609_18308.chart_inv_of_bijOn_continuousOn`
- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_singleton_of_halfBall_injOn`
- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_of_mem_interior_elem`

## Source correspondence

Corresponds to `cas-sc-sample.tex` (`arXiv:2609.18308`),
Section 2, Proof of Theorem 1, element-interior step (lines 189–190) and chart/half-ball local
homeomorphism reductions used throughout Cases 1–3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Set Topology Metric Filter

/-- If `W ⊆ interior Ω` is open and `W.domRestrict f` is an open embedding into `Euc d`, then
`hmaps.restrict f Ω Ω` is locally a homeomorphism at `⟨x, hxΩ⟩` for every `x ∈ W`. -/
theorem isLocalHomeomorphOn_singleton_of_interior_openEmbedding {d : ℕ} {Ω : Set (Euc d)}
    {f : Euc d → Euc d} (hmaps : Set.MapsTo f Ω Ω) {x : Euc d} (hxΩ : x ∈ Ω)
    {W : Set (Euc d)} (hW_open : IsOpen W) (hxW : x ∈ W) (hW_int : W ⊆ interior Ω)
    (hemb : IsOpenEmbedding (W.domRestrict f)) :
    IsLocalHomeomorphOn (hmaps.restrict f Ω Ω) {⟨x, hxΩ⟩} := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  rintro p hp
  obtain rfl : p = ⟨x, hxΩ⟩ := hp
  have hW_Ω : W ⊆ Ω := hW_int.trans interior_subset
  let S : Set Ω := Subtype.val ⁻¹' W
  have hS_open : IsOpen S := hW_open.preimage continuous_subtype_val
  let φ : S ≃ₜ W :=
    { toFun := fun q ↦ ⟨q.1.1, q.2⟩
      invFun := fun w ↦ ⟨⟨w.1, hW_Ω w.2⟩, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hemb_comp : IsOpenEmbedding ((W.domRestrict f) ∘ φ) := hemb.comp φ.isOpenEmbedding
  have hS_emb : IsOpenEmbedding (S.domRestrict (hmaps.restrict f Ω Ω)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact (hemb_comp.continuous.subtype_mk fun q ↦ hmaps (hW_Ω (φ q).2))
    · intro a b hab
      exact hemb_comp.injective (congrArg Subtype.val hab)
    · intro U hU_open
      have hU_euc : IsOpen (((W.domRestrict f) ∘ φ) '' U) := hemb_comp.isOpenMap U hU_open
      have himg_eq : Subtype.val ⁻¹' (((W.domRestrict f) ∘ φ) '' U) =
          (S.domRestrict (hmaps.restrict f Ω Ω)) '' U := by
        ext q
        constructor
        · rintro ⟨a, haU, ha_eq⟩
          exact ⟨a, haU, Subtype.ext ha_eq⟩
        · rintro ⟨a, haU, rfl⟩
          exact ⟨a, haU, rfl⟩
      rw [← himg_eq]
      exact hU_euc.preimage continuous_subtype_val
  exact ⟨S, hS_open.mem_nhds hxW, hS_emb⟩

/-- Any continuous bijection `Φ` from an open set `B ⊆ Euc d` onto `U ⊆ Euc d` admits a continuous
inverse `inv : Euc d → Euc d` on `U`. -/
theorem chart_inv_of_bijOn_continuousOn {d : ℕ} {B U : Set (Euc d)}
    (hB : IsOpen B) {Φ : Euc d → Euc d}
    (hbij : Set.BijOn Φ B U) (hcont : ContinuousOn Φ B) :
    ∃ inv : Euc d → Euc d, ContinuousOn inv U ∧
      (∀ u ∈ B, inv (Φ u) = u) ∧ (∀ w ∈ U, inv w ∈ B ∧ Φ (inv w) = w) := by
  by_cases hne : B.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hne
    have : Nonempty B := ⟨⟨b₀, hb₀⟩⟩
    have hemb : IsOpenEmbedding (B.domRestrict Φ) :=
      hB.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
        (E := Euc d) (F := Euc d) hcont hbij.injOn rfl
    let e := hemb.toOpenPartialHomeomorph (B.domRestrict Φ)
    let inv : Euc d → Euc d := fun w ↦ (e.symm w).1
    have hU_eq : U = Set.range (B.domRestrict Φ) := by
      rw [Set.range_domRestrict, hbij.image_eq]
    refine ⟨inv, ?_, fun u hu ↦ ?_, fun w hw ↦ ?_⟩
    · have hcont_symm : ContinuousOn e.symm U := by
        rw [hU_eq, ← Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target (B.domRestrict Φ) hemb]
        exact e.continuousOn_symm
      exact continuous_subtype_val.continuousOn.comp hcont_symm (Set.mapsTo_univ _ _)
    · have hleft : e.symm ((B.domRestrict Φ) ⟨u, hu⟩) = ⟨u, hu⟩ :=
        e.left_inv (by
          rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
          exact Set.mem_univ _)
      exact congrArg Subtype.val hleft
    · have hw_rng : w ∈ Set.range (B.domRestrict Φ) := hU_eq ▸ hw
      have hright : (B.domRestrict Φ) (e.symm w) = w :=
        e.right_inv (by
          rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
          exact hw_rng)
      exact ⟨(e.symm w).2, hright⟩
  · have hB_empty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hU_empty : U = ∅ := by
      rw [← hbij.image_eq, hB_empty, Set.image_empty]
    refine ⟨id, (by rw [hU_empty]; exact continuousOn_empty id),
      fun _ hu ↦ (hB_empty ▸ hu).elim, fun _ hw ↦ (hU_empty ▸ hw).elim⟩

/-- Half-ball local injectivity near a regular boundary point `x ∈ frontier Ω` upgrades via odd
reflection to `IsLocalHomeomorphOn (hmaps.restrict f Ω Ω) {⟨x, hxΩ⟩}`. -/
theorem isLocalHomeomorphOn_singleton_of_halfBall_injOn {m : ℕ}
    {Ω : Set (Euc (m + 1))} {f : Euc (m + 1) → Euc (m + 1)}
    (hmaps : Set.MapsTo f Ω Ω) (hf_cont : ContinuousOn f Ω)
    (hf_fr : Set.MapsTo f (frontier Ω) (frontier Ω))
    {x : Euc (m + 1)} (hxΩ : x ∈ Ω)
    {ε_x : ℝ} {U_x : Set (Euc (m + 1))} {Φ_x : Euc (m + 1) → Euc (m + 1)}
    (hε_x : 0 < ε_x) (hU_x : IsOpen U_x)
    (hΦ_x_bij : Set.BijOn Φ_x (Metric.ball 0 ε_x) U_x)
    (hΦ_x_cont : ContinuousOn Φ_x (Metric.ball 0 ε_x)) (hΦ_x0 : Φ_x 0 = x)
    (hΦ_x_Ω : ∀ u ∈ Metric.ball 0 ε_x, 0 ≤ u 0 ↔ Φ_x u ∈ Ω)
    (hΦ_x_fr : ∀ u ∈ Metric.ball 0 ε_x, u 0 = 0 ↔ Φ_x u ∈ frontier Ω)
    {ε_y : ℝ} {U_y : Set (Euc (m + 1))} {Φ_y : Euc (m + 1) → Euc (m + 1)}
    (hε_y : 0 < ε_y) (hU_y : IsOpen U_y)
    (hΦ_y_bij : Set.BijOn Φ_y (Metric.ball 0 ε_y) U_y)
    (hΦ_y_cont : ContinuousOn Φ_y (Metric.ball 0 ε_y)) (hΦ_y0 : Φ_y 0 = f x)
    (hΦ_y_Ω : ∀ w ∈ Metric.ball 0 ε_y, 0 ≤ w 0 ↔ Φ_y w ∈ Ω)
    (hΦ_y_fr : ∀ w ∈ Metric.ball 0 ε_y, w 0 = 0 ↔ Φ_y w ∈ frontier Ω)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ ε_x)
    (hmaps_Uy : ∀ u ∈ Metric.ball 0 δ, 0 ≤ u 0 → f (Φ_x u) ∈ U_y)
    (hmaps_nfr : ∀ u ∈ Metric.ball 0 δ, 0 < u 0 → f (Φ_x u) ∉ frontier Ω)
    (hinj_half : Set.InjOn f (Φ_x '' {u ∈ Metric.ball 0 δ | 0 ≤ u 0})) :
    IsLocalHomeomorphOn (hmaps.restrict f Ω Ω) {⟨x, hxΩ⟩} := by
  obtain ⟨inv_x, hinv_x_cont, hinv_x_left, hinv_x_right⟩ :=
    chart_inv_of_bijOn_continuousOn Metric.isOpen_ball hΦ_x_bij hΦ_x_cont
  obtain ⟨inv_y, hinv_y_cont, hinv_y_left, hinv_y_right⟩ :=
    chart_inv_of_bijOn_continuousOn Metric.isOpen_ball hΦ_y_bij hΦ_y_cont
  let g : Euc (m + 1) → Euc (m + 1) := fun u ↦ if 0 ≤ u 0 then inv_y (f (Φ_x u)) else 0
  have hg_cont : ContinuousOn g {u ∈ Metric.ball 0 δ | 0 ≤ u 0} := by
    have h_comp : ContinuousOn (fun u ↦ inv_y (f (Φ_x u))) {u ∈ Metric.ball 0 δ | 0 ≤ u 0} := by
      refine hinv_y_cont.comp (hf_cont.comp (hΦ_x_cont.mono ?_) ?_) ?_
      · exact fun u hu ↦ Metric.ball_subset_ball hδ_le hu.1
      · exact fun u hu ↦ (hΦ_x_Ω u (Metric.ball_subset_ball hδ_le hu.1)).mp hu.2
      · exact fun u hu ↦ hmaps_Uy u hu.1 hu.2
    exact h_comp.congr fun _ hu ↦ by
      dsimp only [g]
      rw [ite_eq_left hu.2]
  have hg_mem_ball : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ, 0 ≤ u 0 →
      g u ∈ Metric.ball (0 : Euc (m + 1)) ε_y ∧ Φ_y (g u) = f (Φ_x u) := by
    intro u hu hu_ge
    dsimp only [g]
    rw [ite_eq_left hu_ge]
    exact hinv_y_right _ (hmaps_Uy u hu hu_ge)
  have hg_nonneg : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ, 0 ≤ u 0 → 0 ≤ g u 0 := by
    intro u hu hu_ge
    obtain ⟨hmem_y, hΦ_eq⟩ := hg_mem_ball u hu hu_ge
    rw [hΦ_y_Ω _ hmem_y, hΦ_eq]
    exact hmaps ((hΦ_x_Ω u (Metric.ball_subset_ball hδ_le hu)).mp hu_ge)
  have hg_bdry : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ, 0 ≤ u 0 → (u 0 = 0 ↔ g u 0 = 0) := by
    intro u hu hu_ge
    obtain ⟨hmem_y, hΦ_eq⟩ := hg_mem_ball u hu hu_ge
    have hu_eps : u ∈ Metric.ball (0 : Euc (m + 1)) ε_x := Metric.ball_subset_ball hδ_le hu
    constructor
    · intro hu0
      have hfx_fr : f (Φ_x u) ∈ frontier Ω := hf_fr ((hΦ_x_fr u hu_eps).mp hu0)
      exact (hΦ_y_fr _ hmem_y).mpr (hΦ_eq ▸ hfx_fr)
    · intro hgu0
      by_contra hu_ne
      have hu_pos : 0 < u 0 := lt_of_le_of_ne hu_ge (Ne.symm hu_ne)
      exact hmaps_nfr u hu hu_pos (hΦ_eq ▸ (hΦ_y_fr _ hmem_y).mp hgu0)
  have hg_inj : Set.InjOn g {u ∈ Metric.ball (0 : Euc (m + 1)) δ | 0 ≤ u 0} := by
    intro u hu v hv heq
    have hfu := (hg_mem_ball u hu.1 hu.2).2
    have hfv := (hg_mem_ball v hv.1 hv.2).2
    have hΦ_eq : Φ_x u = Φ_x v :=
      hinj_half ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (hfu.symm.trans ((congrArg Φ_y heq).trans hfv))
    exact hΦ_x_bij.injOn (Metric.ball_subset_ball hδ_le hu.1)
      (Metric.ball_subset_ball hδ_le hv.1) hΦ_eq
  let G := oddReflectMap m g
  have hG_emb : IsOpenEmbedding ((Metric.ball (0 : Euc (m + 1)) δ).domRestrict G) :=
    halfBall_oddReflection_isOpenEmbedding hg_cont hg_nonneg hg_bdry hg_inj
  have hG_img_open : IsOpen (G '' Metric.ball 0 δ) := by
    rw [← Set.range_domRestrict G (Metric.ball 0 δ)]
    exact hG_emb.isOpen_range
  let V_Euc : Set (Euc (m + 1)) := (G '' Metric.ball 0 δ) ∩ Metric.ball 0 ε_y
  have hV_Euc_open : IsOpen V_Euc := hG_img_open.inter Metric.isOpen_ball
  let B' : Set (Euc (m + 1)) := Metric.ball 0 δ ∩ G ⁻¹' V_Euc
  have hB'_open : IsOpen B' := by
    have hpre :
        Subtype.val '' ((Metric.ball (0 : Euc (m + 1)) δ).domRestrict G ⁻¹' V_Euc) = B' := by
      ext u
      simp [B', and_comm]
    rw [← hpre]
    exact Metric.isOpen_ball.isOpenMap_subtype_val _ (hV_Euc_open.preimage hG_emb.continuous)
  have hG0 : G 0 = 0 := by
    have h0 : (0 : Euc (m + 1)) 0 = 0 := by simp
    dsimp only [G, g]
    rw [oddReflectMap_of_nonneg h0.ge, ite_eq_left h0.ge, hΦ_x0, ← hΦ_y0]
    exact hinv_y_left 0 (Metric.mem_ball_self hε_y)
  have h0_B' : (0 : Euc (m + 1)) ∈ B' :=
    ⟨Metric.mem_ball_self hδ_pos, ⟨0, Metric.mem_ball_self hδ_pos, rfl⟩,
      by rw [hG0]; exact Metric.mem_ball_self hε_y⟩
  let U' : Set (Euc (m + 1)) := U_x ∩ inv_x ⁻¹' B'
  let V' : Set (Euc (m + 1)) := U_y ∩ inv_y ⁻¹' V_Euc
  have hU'_open : IsOpen U' := hinv_x_cont.isOpen_inter_preimage hU_x hB'_open
  have hV'_open : IsOpen V' := hinv_y_cont.isOpen_inter_preimage hU_y hV_Euc_open
  have hxU' : x ∈ U' := by
    refine ⟨hΦ_x0 ▸ hΦ_x_bij.mapsTo (Metric.mem_ball_self hε_x), ?_⟩
    rw [← hΦ_x0]
    change inv_x (Φ_x 0) ∈ B'
    rw [hinv_x_left 0 (Metric.mem_ball_self hε_x)]
    exact h0_B'
  let S : Set Ω := Subtype.val ⁻¹' U'
  let T : Set Ω := Subtype.val ⁻¹' V'
  have hS_open : IsOpen S := hU'_open.preimage continuous_subtype_val
  have hT_open : IsOpen T := hV'_open.preimage continuous_subtype_val
  have : Nonempty (Metric.ball (0 : Euc (m + 1)) δ) := ⟨⟨0, Metric.mem_ball_self hδ_pos⟩⟩
  let eG := hG_emb.toOpenPartialHomeomorph ((Metric.ball (0 : Euc (m + 1)) δ).domRestrict G)
  have hV_sub_range : V_Euc ⊆ Set.range ((Metric.ball (0 : Euc (m + 1)) δ).domRestrict G) := by
    rw [Set.range_domRestrict]
    exact inter_subset_left
  have htoFun_mem : ∀ p : S, ⟨f p.1.1, hmaps p.1.2⟩ ∈ T := by
    intro p
    have hp_Ux : p.1.1 ∈ U_x := p.2.1
    have hp_B' : inv_x p.1.1 ∈ B' := p.2.2
    obtain ⟨hu_eps, hu_eq⟩ := hinv_x_right p.1.1 hp_Ux
    have hu0 : 0 ≤ inv_x p.1.1 0 := (hΦ_x_Ω _ hu_eps).mpr (hu_eq.symm ▸ p.1.2)
    have hGu : G (inv_x p.1.1) = inv_y (f p.1.1) := by
      dsimp only [G, g]
      rw [oddReflectMap_of_nonneg hu0, ite_eq_left hu0, hu_eq]
    have hfp_Uy : f p.1.1 ∈ U_y := by
      have h := hmaps_Uy (inv_x p.1.1) hp_B'.1 hu0
      rwa [hu_eq] at h
    refine ⟨hfp_Uy, ?_⟩
    change inv_y (f p.1.1) ∈ V_Euc
    rw [← hGu]
    exact hp_B'.2
  let invS_val : T → Euc (m + 1) := fun q ↦ Φ_x ((eG.symm (inv_y q.1.1)).1)
  have hinvS_props : ∀ q : T, invS_val q ∈ U' ∧ invS_val q ∈ Ω ∧ f (invS_val q) = q.1.1 := by
    intro q
    have hq_Uy : q.1.1 ∈ U_y := q.2.1
    have hq_V : inv_y q.1.1 ∈ V_Euc := q.2.2
    obtain ⟨hw_eps, hw_eq⟩ := hinv_y_right q.1.1 hq_Uy
    have hw0 : 0 ≤ inv_y q.1.1 0 := (hΦ_y_Ω _ hw_eps).mpr (hw_eq.symm ▸ q.1.2)
    let u := eG.symm (inv_y q.1.1)
    have hGu_eq : G u.1 = inv_y q.1.1 :=
      eG.right_inv (by
        rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact hV_sub_range hq_V)
    have hu0 : 0 ≤ u.1 0 := by
      by_contra hneg
      have hlt : u.1 0 < 0 := not_le.mp hneg
      have hG_neg : G u.1 0 < 0 := by
        dsimp [G]
        rw [oddReflectMap_of_neg hlt, reflectCoordZero_apply_zero]
        have hru_pos : 0 < reflectCoordZero m u.1 0 := by
          rw [reflectCoordZero_apply_zero]
          linarith
        have hru_ball : reflectCoordZero m u.1 ∈ Metric.ball (0 : Euc (m + 1)) δ := by
          rw [Metric.mem_ball, dist_zero_right, norm_reflectCoordZero, ← dist_zero_right]
          exact u.2
        have hge := hg_nonneg (reflectCoordZero m u.1) hru_ball hru_pos.le
        have hne : g (reflectCoordZero m u.1) 0 ≠ 0 := fun h0 ↦
          hru_pos.ne' ((hg_bdry (reflectCoordZero m u.1) hru_ball hru_pos.le).mpr h0)
        linarith [lt_of_le_of_ne hge hne.symm]
      linarith [show G u.1 0 = inv_y q.1.1 0 from congrArg (fun z : Euc (m + 1) ↦ z 0) hGu_eq]
    have hu_B' : u.1 ∈ B' := ⟨u.2, by change G u.1 ∈ V_Euc; rw [hGu_eq]; exact hq_V⟩
    have hu_eps : u.1 ∈ Metric.ball (0 : Euc (m + 1)) ε_x := Metric.ball_subset_ball hδ_le u.2
    have hΦu_Ux : Φ_x u.1 ∈ U_x := hΦ_x_bij.mapsTo hu_eps
    have hΦu_U' : Φ_x u.1 ∈ U' :=
      ⟨hΦu_Ux, by change inv_x (Φ_x u.1) ∈ B'; rwa [hinv_x_left u.1 hu_eps]⟩
    have hΦu_Ω : Φ_x u.1 ∈ Ω := (hΦ_x_Ω u.1 hu_eps).mp hu0
    have hf_eq : f (Φ_x u.1) = q.1.1 := by
      have h1 : G u.1 = g u.1 := oddReflectMap_of_nonneg hu0
      have h2 := (hg_mem_ball u.1 u.2 hu0).2
      rw [← h1, hGu_eq] at h2
      exact h2.symm.trans hw_eq
    exact ⟨hΦu_U', hΦu_Ω, hf_eq⟩
  let φ : S ≃ₜ T :=
    { toFun := fun p ↦ ⟨⟨f p.1.1, hmaps p.1.2⟩, htoFun_mem p⟩
      invFun := fun q ↦ ⟨⟨invS_val q, (hinvS_props q).2.1⟩, (hinvS_props q).1⟩
      left_inv := fun p ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hp_Ux : p.1.1 ∈ U_x := p.2.1
        obtain ⟨hu_eps, hu_eq⟩ := hinv_x_right p.1.1 hp_Ux
        have hu0 : 0 ≤ inv_x p.1.1 0 := (hΦ_x_Ω _ hu_eps).mpr (hu_eq.symm ▸ p.1.2)
        have hGu : G (inv_x p.1.1) = inv_y (f p.1.1) := by
          dsimp only [G, g]
          rw [oddReflectMap_of_nonneg hu0, ite_eq_left hu0, hu_eq]
        have hu_left : eG.symm (inv_y (f p.1.1)) = ⟨inv_x p.1.1, p.2.2.1⟩ := by
          rw [← hGu]
          exact eG.left_inv (by
            rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
            exact Set.mem_univ (⟨inv_x p.1.1, p.2.2.1⟩ : Metric.ball (0 : Euc (m + 1)) δ))
        change Φ_x (eG.symm (inv_y (f p.1.1))).1 = p.1.1
        rw [hu_left, hu_eq]
      right_inv := fun q ↦ Subtype.ext (Subtype.ext (hinvS_props q).2.2)
      continuous_toFun :=
        (hf_cont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun p ↦ p.1.2).subtype_mk _ |>.subtype_mk _
      continuous_invFun := by
        have h_invy : Continuous (fun q : T ↦ inv_y q.1.1) :=
          hinv_y_cont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
            fun q ↦ q.2.1
        have h_eG : Continuous (fun q : T ↦ eG.symm (inv_y q.1.1)) := by
          refine eG.continuousOn_symm.comp_continuous h_invy fun q ↦ ?_
          rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
          exact hV_sub_range q.2.2
        have h_Φx : Continuous invS_val :=
          hΦ_x_cont.comp_continuous (continuous_subtype_val.comp h_eG)
            fun q ↦ Metric.ball_subset_ball hδ_le (eG.symm (inv_y q.1.1)).2
        exact (h_Φx.subtype_mk _).subtype_mk _ }
  have hcomp : S.domRestrict (hmaps.restrict f Ω Ω) = Subtype.val ∘ φ := rfl
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  rintro p hp
  obtain rfl : p = ⟨x, hxΩ⟩ := hp
  refine ⟨S, hS_open.mem_nhds hxU', ?_⟩
  rw [hcomp]
  exact hT_open.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding

/-- At any element interior point `x ∈ interior (K.elem i)`, `hmaps.restrict (ϕ s₀) Ω Ω` is a
local homeomorphism at `⟨x, hxΩ⟩`. -/
theorem isLocalHomeomorphOn_of_mem_interior_elem {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {i : ι} {x : Euc d} (hx : x ∈ interior (K.elem i)) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
      {⟨x, K.elem_subset i (interior_subset hx)⟩} := by
  obtain ⟨r, _, _, hr_pos, hcb_int, _, _, _, hemb_ball, _, _⟩ :=
    exists_ball_isOpenEmbedding_of_mem_interior_elem hϕ hx
  exact isLocalHomeomorphOn_singleton_of_interior_openEmbedding hϕ.mapsTo_domain_s₀
    (K.elem_subset i (interior_subset hx)) Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
    ((Metric.ball_subset_closedBall.trans hcb_int).trans (K.interior_elem_subset_interior i))
    hemb_ball

end Papers.arxiv_2609_18308
