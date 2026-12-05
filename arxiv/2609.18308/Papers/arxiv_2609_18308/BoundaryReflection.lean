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

public import Papers.arxiv_2609_18308.HalfSpaceCharts
import PaperLib.Analysis.BrouwerDegree.Basic
import Mathlib.Topology.ContinuousOn
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

/-!
# Boundary Reflection Open Embedding for Half-Space Manifolds

This module proves `exists_openEmbedding_of_boundary`: near any boundary point `x ∈ ∂X` of a
topological manifold modeled on `EuclideanHalfSpace (m + 1)`, a continuous boundary-preserving
map locally injective on `∂X` and on `X \ ∂X` restricts to an open embedding around `x` via
homological degree constancy of its odd reflection.

## Main declarations

- `Papers.arxiv_2609_18308.exists_openEmbedding_of_boundary`

## Source correspondence

Corresponds to the boundary local-homeomorphism reflection argument in Section 2, Theorem
(`\label{thm: Prokhorova}`, lines 145–154) of `cas-sc-sample.tex`
(`arXiv:2609.18308`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Filter Metric Module Set TopologicalSpace Topology
open scoped Manifold

/-- A continuous boundary-preserving map between `EuclideanHalfSpace (m + 1)` manifolds that is
locally injective on `∂X` and on `X \ ∂X` admits an open neighborhood around every boundary point
`x ∈ ∂X` on which it restricts to an open embedding. -/
theorem exists_openEmbedding_of_boundary {m : ℕ}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) Y]
    {f : X → Y} (hf_cont : Continuous f)
    (hf_bdry : Set.MapsTo f ((modelWithCornersEuclideanHalfSpace (m + 1)).boundary X)
      ((modelWithCornersEuclideanHalfSpace (m + 1)).boundary Y))
    (hf_inj_bdry : IsLocallyInjective
      (((modelWithCornersEuclideanHalfSpace (m + 1)).boundary X).domRestrict f))
    (hf_inj_int : IsLocallyInjective
      ((Set.univ \ (modelWithCornersEuclideanHalfSpace (m + 1)).boundary X).domRestrict f))
    {x : X} (hx_bdry : x ∈ (modelWithCornersEuclideanHalfSpace (m + 1)).boundary X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsOpenEmbedding (U.domRestrict f) := by
  let bdryX := (modelWithCornersEuclideanHalfSpace (m + 1)).boundary X
  let bdryY := (modelWithCornersEuclideanHalfSpace (m + 1)).boundary Y
  let eX := chartAt (EuclideanHalfSpace (m + 1)) x
  let eY := chartAt (EuclideanHalfSpace (m + 1)) (f x)
  have hxX : x ∈ eX.source := mem_chart_source _ x
  have hfxY : f x ∈ eY.source := mem_chart_source _ (f x)
  let x₀ : Euc (m + 1) := (eX x).1
  let y₀ : Euc (m + 1) := (eY (f x)).1
  have hx₀_zero : x₀ 0 = 0 := (mem_boundary_euclideanHalfSpace_iff_of_chart eX hxX).mp hx_bdry
  have hy₀_zero : y₀ 0 = 0 :=
    (mem_boundary_euclideanHalfSpace_iff_of_chart eY hfxY).mp (hf_bdry hx_bdry)
  have hx₀_add_0 : ∀ u : Euc (m + 1), (x₀ + u) 0 = u 0 := fun u ↦ by
    change x₀.ofLp 0 + u.ofLp 0 = u.ofLp 0
    rw [hx₀_zero, zero_add]
  obtain ⟨W₀_sub, hW₀_open, hxW₀, hW₀_inj⟩ := hf_inj_bdry ⟨x, hx_bdry⟩
  obtain ⟨W₀, hW₀_amb, hW₀_eq⟩ := isOpen_induced_iff.mp hW₀_open
  have hx_W₀ : x ∈ W₀ := by
    change (⟨x, hx_bdry⟩ : ↥bdryX) ∈ Subtype.val ⁻¹' W₀
    rwa [hW₀_eq]
  have hW₀_inj_bdry : Set.InjOn f (W₀ ∩ bdryX) := by
    intro a ha b hb hab
    have ha_sub : (⟨a, ha.2⟩ : ↥bdryX) ∈ W₀_sub := hW₀_eq ▸ ha.1
    have hb_sub : (⟨b, hb.2⟩ : ↥bdryX) ∈ W₀_sub := hW₀_eq ▸ hb.1
    exact congrArg Subtype.val (hW₀_inj ha_sub hb_sub hab)
  let T_X : Set (EuclideanHalfSpace (m + 1)) := eX.target ∩ eX.symm ⁻¹' (W₀ ∩ f ⁻¹' eY.source)
  have hT_X_open : IsOpen T_X :=
    eX.isOpen_inter_preimage_symm (hW₀_amb.inter (eY.open_source.preimage hf_cont))
  have hxT_X : eX x ∈ T_X :=
    ⟨eX.map_source hxX, show eX.symm (eX x) ∈ W₀ ∩ f ⁻¹' eY.source by
      rw [eX.left_inv hxX]; exact ⟨hx_W₀, hfxY⟩⟩
  obtain ⟨O_X, hO_X_open, hO_X_eq⟩ := isOpen_induced_iff.mp hT_X_open
  have hx₀_O : x₀ ∈ O_X := by
    change eX x ∈ Subtype.val ⁻¹' O_X
    rwa [hO_X_eq]
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hO_X_open x₀ hx₀_O
  have hu_mem_T : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ, ∀ hu : 0 ≤ u 0,
      (⟨x₀ + u, (hx₀_add_0 u).symm ▸ hu⟩ : EuclideanHalfSpace (m + 1)) ∈ T_X := by
    intro u hu hu_ge
    have hball : x₀ + u ∈ Metric.ball x₀ δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu
    change (⟨x₀ + u, (hx₀_add_0 u).symm ▸ hu_ge⟩ : EuclideanHalfSpace (m + 1)) ∈ T_X
    rw [← hO_X_eq]
    exact hδ_sub hball
  let g : Euc (m + 1) → Euc (m + 1) := fun u ↦
    if hu : 0 ≤ u 0 then (eY (f (eX.symm ⟨x₀ + u, (hx₀_add_0 u).symm ▸ hu⟩))).1 - y₀ else 0
  have hg_cont : ContinuousOn g {u ∈ Metric.ball (0 : Euc (m + 1)) δ | 0 ≤ u 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : {u ∈ Metric.ball (0 : Euc (m + 1)) δ | 0 ≤ u 0} → EuclideanHalfSpace (m + 1) :=
      fun u ↦ ⟨x₀ + u.1, (hx₀_add_0 u.1).symm ▸ u.2.2⟩
    have hj_cont : Continuous j :=
      (continuous_const.add continuous_subtype_val).subtype_mk _
    have hj_tgt : ∀ u : {u ∈ Metric.ball (0 : Euc (m + 1)) δ | 0 ≤ u 0}, j u ∈ eX.target :=
      fun u ↦ (hu_mem_T u.1 u.2.1 u.2.2).1
    have hcomp : Continuous fun u : {u ∈ Metric.ball (0 : Euc (m + 1)) δ | 0 ≤ u 0} ↦
        (eY (f (eX.symm (j u)))).1 - y₀ :=
      (continuous_subtype_val.comp (eY.continuousOn.comp_continuous
        (hf_cont.comp (eX.continuousOn_symm.comp_continuous hj_cont hj_tgt))
        fun u ↦ (hu_mem_T u.1 u.2.1 u.2.2).2.2)).sub continuous_const
    exact hcomp.congr fun u ↦ by
      dsimp only [Set.domRestrict_apply, g, j]
      rw [dite_eq_left u.2.2]
  have hg_nonneg : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ, 0 ≤ u 0 → 0 ≤ g u 0 := by
    intro u _ hu_ge
    dsimp only [g]
    rw [dite_eq_left hu_ge, WithLp.ofLp_sub, Pi.sub_apply, hy₀_zero, sub_zero]
    exact (eY _).2
  have hg_bdry : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ, 0 ≤ u 0 → (u 0 = 0 ↔ g u 0 = 0) := by
    intro u hu hu_ge
    have huT := hu_mem_T u hu hu_ge
    let z := eX.symm ⟨x₀ + u, (hx₀_add_0 u).symm ▸ hu_ge⟩
    have hzX : z ∈ eX.source := eX.map_target huT.1
    have heXz : (eX z).1 0 = u 0 := by
      change (eX (eX.symm ⟨x₀ + u, (hx₀_add_0 u).symm ▸ hu_ge⟩)).1 0 = u 0
      rw [eX.right_inv huT.1]
      exact hx₀_add_0 u
    have hfz_bdry : f z ∈ bdryY ↔ g u 0 = 0 := by
      rw [mem_boundary_euclideanHalfSpace_iff_of_chart eY huT.2.2]
      dsimp only [g, z]
      rw [dite_eq_left hu_ge]
      simp [hy₀_zero]
    constructor
    · intro hu0
      have hz_bdry : z ∈ bdryX :=
        (mem_boundary_euclideanHalfSpace_iff_of_chart eX hzX).mpr (heXz.trans hu0)
      exact hfz_bdry.mp (hf_bdry hz_bdry)
    · intro hgu0
      by_contra hu_ne
      have hu_pos : 0 < u 0 := lt_of_le_of_ne hu_ge (Ne.symm hu_ne)
      have hz_nint : z ∉ bdryX := fun hz_bdry ↦
        hu_pos.ne' (heXz.symm.trans ((mem_boundary_euclideanHalfSpace_iff_of_chart eX hzX).mp
          hz_bdry))
      have hemb_z := exists_openEmbedding_of_interior hf_cont hf_inj_int hz_nint
      exact notMem_boundary_of_exists_openEmbedding hf_cont hz_nint hemb_z (hfz_bdry.mpr hgu0)
  have hg_inj_bdry : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ, u 0 = 0 →
      ∀ v ∈ Metric.ball (0 : Euc (m + 1)) δ, v 0 = 0 → g u = g v → u = v := by
    intro u hu hu0 v hv hv0 heq
    have huT := hu_mem_T u hu hu0.ge
    have hvT := hu_mem_T v hv hv0.ge
    dsimp only [g] at heq
    rw [dite_eq_left hu0.ge, dite_eq_left hv0.ge, sub_left_inj] at heq
    let zu := eX.symm ⟨x₀ + u, (hx₀_add_0 u).symm ▸ hu0.ge⟩
    let zv := eX.symm ⟨x₀ + v, (hx₀_add_0 v).symm ▸ hv0.ge⟩
    have hzu_bdry : zu ∈ bdryX := by
      refine (mem_boundary_euclideanHalfSpace_iff_of_chart eX (eX.map_target huT.1)).mpr ?_
      change (eX (eX.symm ⟨x₀ + u, (hx₀_add_0 u).symm ▸ hu0.ge⟩)).1 0 = 0
      rw [eX.right_inv huT.1, hx₀_add_0 u, hu0]
    have hzv_bdry : zv ∈ bdryX := by
      refine (mem_boundary_euclideanHalfSpace_iff_of_chart eX (eX.map_target hvT.1)).mpr ?_
      change (eX (eX.symm ⟨x₀ + v, (hx₀_add_0 v).symm ▸ hv0.ge⟩)).1 0 = 0
      rw [eX.right_inv hvT.1, hx₀_add_0 v, hv0]
    have hf_eq : f zu = f zv := eY.injOn huT.2.2 hvT.2.2 (Subtype.ext heq)
    have hz_eq : zu = zv := hW₀_inj_bdry ⟨huT.2.1, hzu_bdry⟩ ⟨hvT.2.1, hzv_bdry⟩ hf_eq
    have hp_eq : (⟨x₀ + u, (hx₀_add_0 u).symm ▸ hu0.ge⟩ : EuclideanHalfSpace (m + 1)) =
        ⟨x₀ + v, (hx₀_add_0 v).symm ▸ hv0.ge⟩ := eX.symm.injOn huT.1 hvT.1 hz_eq
    have hsum_eq : x₀ + u = x₀ + v := congrArg Subtype.val hp_eq
    exact add_left_cancel hsum_eq
  let G := oddReflectMap m g
  have hU_ref : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ, reflectCoordZero m u ∈ Metric.ball 0 δ := by
    intro u hu
    simpa [Metric.mem_ball, dist_zero_right, norm_reflectCoordZero] using hu
  have hG_cont : ContinuousOn G (Metric.ball 0 δ) :=
    continuousOn_oddReflectMap_of_continuousOn hU_ref hg_cont
      fun u hu hu0 ↦ (hg_bdry u hu hu0.ge).mp hu0
  have hg0 : g 0 = 0 := by
    have h0_ge : (0 : Euc (m + 1)) 0 = 0 := by simp
    have hx_left : eX.symm ⟨x₀ + 0, (hx₀_add_0 0).symm ▸ h0_ge.ge⟩ = x := by
      rw [← eX.left_inv hxX]
      congr 1
      apply Subtype.ext
      simp [x₀]
    dsimp only [g]
    rw [dite_eq_left h0_ge.ge, hx_left]
    simp [y₀]
  have hG_zero : G 0 = 0 := by
    dsimp only [G]
    rw [oddReflectMap_of_nonneg (le_refl _), hg0]
  have hG_zero_iff : ∀ u ∈ Metric.ball 0 δ, G u = 0 ↔ u = 0 := by
    intro u hu
    refine ⟨fun hGu ↦ ?_, fun hu0 ↦ hu0 ▸ hG_zero⟩
    rcases le_or_gt 0 (u 0) with hu_ge | hu_neg
    · dsimp only [G] at hGu
      rw [oddReflectMap_of_nonneg hu_ge] at hGu
      have hgu0 : g u 0 = 0 := by simp [hGu]
      have hu0 : u 0 = 0 := (hg_bdry u hu hu_ge).mpr hgu0
      exact hg_inj_bdry u hu hu0 0 (Metric.mem_ball_self hδ_pos) (by simp) (hGu.trans hg0.symm)
    · dsimp only [G] at hGu
      rw [oddReflectMap_of_neg hu_neg] at hGu
      have hgru : g (reflectCoordZero m u) = 0 := by
        simpa using (congrArg (reflectCoordZero m) hGu).trans
          (reflectCoordZero_eq_self_of_zero (by simp))
      have hgru0 : g (reflectCoordZero m u) 0 = 0 := by simp [hgru]
      have hru_pos : 0 < reflectCoordZero m u 0 := by simp; linarith
      have hru0 := (hg_bdry (reflectCoordZero m u) (hU_ref u hu) hru_pos.le).mpr hgru0
      linarith
  let η : ℝ := δ / 2
  have hη_pos : 0 < η := half_pos hδ_pos
  have hcbη_sub : Metric.closedBall (0 : Euc (m + 1)) η ⊆ Metric.ball 0 δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ_pos)
  let projBdry : Euc (m + 1) → Euc (m + 1) := fun u ↦ u - (u 0) • EuclideanSpace.single 0 1
  have hproj0 : ∀ u : Euc (m + 1), projBdry u 0 = 0 := fun u ↦ by simp [projBdry]
  have hproj_norm : ∀ u : Euc (m + 1), ‖projBdry u‖ ≤ ‖u‖ := fun u ↦ by
    have hsq : ‖projBdry u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hs : ∀ k : Fin m, projBdry u k.succ = u k.succ := fun k ↦ by simp [projBdry]
      simp only [hproj0 u, hs, norm_zero, sq, zero_mul, zero_add, le_add_iff_nonneg_left]
      positivity
    nlinarith [norm_nonneg (projBdry u), norm_nonneg u]
  have hproj_mem : ∀ u ∈ Metric.closedBall (0 : Euc (m + 1)) η,
      projBdry u ∈ Metric.ball 0 δ := fun u hu ↦
    hcbη_sub (by
      have hu_norm : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      simpa [Metric.mem_closedBall, dist_zero_right] using (hproj_norm u).trans hu_norm)
  let G_sep : Euc (m + 1) → Euc (m + 1) := fun u ↦
    WithLp.toLp 2 fun j : Fin (m + 1) ↦ if j = 0 then u 0 else g (projBdry u) j
  have hG_sep_cont : ContinuousOn G_sep (Metric.closedBall 0 η) := by
    have hproj_cont : Continuous projBdry :=
      continuous_id.sub
        (((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0)).smul continuous_const)
    have hg_proj : ContinuousOn (fun u ↦ g (projBdry u)) (Metric.closedBall 0 η) :=
      hg_cont.comp hproj_cont.continuousOn fun u hu ↦ ⟨hproj_mem u hu, (hproj0 u).ge⟩
    have hpi : ContinuousOn (fun u ↦ fun j : Fin (m + 1) ↦
        if j = 0 then u 0 else g (projBdry u) j) (Metric.closedBall 0 η) := by
      rw [continuousOn_pi]
      intro j
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        exact (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0).continuousOn
      · simp only [hj, ↓reduceIte]
        exact (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) j).continuousOn.comp
          hg_proj (Set.mapsTo_univ _ _)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).continuousOn.comp hpi
      (Set.mapsTo_univ _ _)
  have hG_sep_inj : Set.InjOn G_sep (Metric.closedBall 0 η) := by
    intro u hu v hv heq
    have h0 : u 0 = v 0 := by
      simpa [G_sep] using congrArg (fun w : Euc (m + 1) ↦ w 0) heq
    have hgp0_u : g (projBdry u) 0 = 0 :=
      (hg_bdry (projBdry u) (hproj_mem u hu) (hproj0 u).ge).mp (hproj0 u)
    have hgp0_v : g (projBdry v) 0 = 0 :=
      (hg_bdry (projBdry v) (hproj_mem v hv) (hproj0 v).ge).mp (hproj0 v)
    have hgp_eq : g (projBdry u) = g (projBdry v) := by
      ext j
      by_cases hj : j = 0
      · simpa [hj] using hgp0_u.trans hgp0_v.symm
      · have hj_eq := congrArg (fun w : Euc (m + 1) ↦ w j) heq
        simpa [G_sep, hj] using hj_eq
    have hproj_eq : projBdry u = projBdry v :=
      hg_inj_bdry (projBdry u) (hproj_mem u hu) (hproj0 u)
        (projBdry v) (hproj_mem v hv) (hproj0 v) hgp_eq
    calc u = projBdry u + (u 0) • EuclideanSpace.single 0 1 := by simp [projBdry]
      _ = projBdry v + (v 0) • EuclideanSpace.single 0 1 := by rw [hproj_eq, h0]
      _ = v := by simp [projBdry]
  have hG_sep0 : G_sep 0 = 0 := by
    ext j
    by_cases hj : j = 0
    · simp [G_sep, hj]
    · have hp0 : projBdry 0 = 0 := by simp [projBdry]
      simp [G_sep, hj, hp0, hg0]
  have hG_sep_deg : TauCeti.brouwerDegree G_sep (Metric.ball 0 η) 0 = 1 ∨
      TauCeti.brouwerDegree G_sep (Metric.ball 0 η) 0 = -1 := by
    let Bη : Opens (Euc (m + 1)) := ⟨Metric.ball 0 η, Metric.isOpen_ball⟩
    have hBη_cont : ContinuousOn G_sep Bη :=
      hG_sep_cont.mono Metric.ball_subset_closedBall
    have hBη_emb : IsOpenEmbedding ((Bη : Set (Euc (m + 1))).domRestrict G_sep) :=
      Bη.isOpen.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
        (E := Euc (m + 1)) (F := Euc (m + 1)) hBη_cont
        (hG_sep_inj.mono Metric.ball_subset_closedBall) rfl
    let o := stdEucOrientation (m + 1)
    have hd : finrank ℝ (Euc (m + 1)) = m + 1 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)
    let gB := opensRestrictMap Bη hBη_cont
    have hfib_eq : gB ⁻¹' {0} = {⟨0, Metric.mem_ball_self hη_pos⟩} := by
      ext ⟨u, hu⟩
      simp_rw [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      change G_sep u = 0 ↔ u = 0
      refine ⟨fun h0 ↦ ?_, fun hu0 ↦ hu0 ▸ hG_sep0⟩
      exact hG_sep_inj (Metric.ball_subset_closedBall hu)
        (Metric.mem_closedBall_self hη_pos.le) (h0.trans hG_sep0.symm)
    change TauCeti.brouwerDegree G_sep (Bη : Set (Euc (m + 1))) 0 = 1 ∨
      TauCeti.brouwerDegree G_sep (Bη : Set (Euc (m + 1))) 0 = -1
    rw [TauCeti.brouwerDegree_euclideanSpace_eq_localDegree o Bη.isOpen hBη_cont 0]
    change (o.comap Bη.isOpenEmbedding').localDegree o hd gB 0 = 1 ∨
      (o.comap Bη.isOpenEmbedding').localDegree o hd gB 0 = -1
    rw [(o.comap Bη.isOpenEmbedding').localDegree_eq_localIndex o hd hd gB hfib_eq]
    exact (o.comap Bη.isOpenEmbedding').localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o
      hd (f := gB) hBη_emb.isLocalHomeomorph.isLocalHomeomorphOn
      (Set.mem_univ (⟨0, Metric.mem_ball_self hη_pos⟩ : Bη))
  have hG_deg0 : TauCeti.brouwerDegree G (Metric.ball 0 η) 0 = 1 ∨
      TauCeti.brouwerDegree G (Metric.ball 0 η) 0 = -1 := by
    have hdeg_eq : TauCeti.brouwerDegree G (Metric.ball 0 η) 0 =
        TauCeti.brouwerDegree G_sep (Metric.ball 0 η) 0 := by
      refine TauCeti.brouwerDegree_eq_of_segment_ne Metric.isOpen_ball Metric.isBounded_ball
        (hG_cont.mono (Metric.closure_ball_subset_closedBall.trans hcbη_sub))
        (hG_sep_cont.mono Metric.closure_ball_subset_closedBall) fun t ht u hu h0 ↦ ?_
      have hu_sph : u ∈ Metric.sphere (0 : Euc (m + 1)) η := Metric.frontier_ball_subset_sphere hu
      have hu_ball : u ∈ Metric.ball (0 : Euc (m + 1)) δ :=
        hcbη_sub (Metric.sphere_subset_closedBall hu_sph)
      have hu_ne : u ≠ 0 := by
        intro hzero
        rw [hzero, Metric.mem_sphere, dist_self] at hu_sph
        exact hη_pos.ne hu_sph
      rcases lt_trichotomy (u 0) 0 with hu_neg | hu0 | hu_pos
      · have hGu_neg : G u 0 < 0 := by
          dsimp [G]
          rw [oddReflectMap_of_neg hu_neg, reflectCoordZero_apply_zero]
          have hru_pos : 0 < reflectCoordZero m u 0 := by simp; linarith
          have hge := hg_nonneg (reflectCoordZero m u) (hU_ref u hu_ball) hru_pos.le
          have hne : g (reflectCoordZero m u) 0 ≠ 0 := fun hz ↦
            hru_pos.ne' ((hg_bdry (reflectCoordZero m u) (hU_ref u hu_ball) hru_pos.le).mpr hz)
          linarith [lt_of_le_of_ne hge hne.symm]
        have hsum0 : (1 - t) * G u 0 + t * u 0 = 0 := by
          simpa [G_sep] using congrArg (fun w : Euc (m + 1) ↦ w 0) h0
        have hlt : (1 - t) * G u 0 + t * u 0 < 0 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · linarith
          · have h1 : (1 - t) * G u 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2)
              hGu_neg.le
            have h2 : t * u 0 < 0 := mul_neg_of_pos_of_neg ht_pos hu_neg
            linarith
        exact hlt.ne hsum0
      · have hG_eq_sep : G_sep u = G u := by
          have hp_u : projBdry u = u := by simp [projBdry, hu0]
          dsimp [G]
          rw [oddReflectMap_of_nonneg hu0.ge]
          ext j
          by_cases hj : j = 0
          · have hg0_u := (hg_bdry u hu_ball hu0.ge).mp hu0
            simp [G_sep, hj, hu0, hg0_u]
          · simp [G_sep, hj, hp_u]
        have hGu0 : G u = 0 := by
          have h1 : (1 - t) • G u + t • G_sep u = G u := by
            rw [hG_eq_sep, ← add_smul, sub_add_cancel, one_smul]
          exact h1 ▸ h0
        exact hu_ne ((hG_zero_iff u hu_ball).mp hGu0)
      · have hGu_pos : 0 < G u 0 := by
          dsimp [G]
          rw [oddReflectMap_of_nonneg hu_pos.le]
          have hge := hg_nonneg u hu_ball hu_pos.le
          have hne : g u 0 ≠ 0 := fun hz ↦ hu_pos.ne' ((hg_bdry u hu_ball hu_pos.le).mpr hz)
          exact lt_of_le_of_ne hge hne.symm
        have hsum0 : (1 - t) * G u 0 + t * u 0 = 0 := by
          simpa [G_sep] using congrArg (fun w : Euc (m + 1) ↦ w 0) h0
        have hgt : 0 < (1 - t) * G u 0 + t * u 0 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · linarith
          · have h1 : 0 ≤ (1 - t) * G u 0 := mul_nonneg (sub_nonneg.mpr ht.2) hGu_pos.le
            have h2 : 0 < t * u 0 := mul_pos ht_pos hu_pos
            linarith
        exact hgt.ne' hsum0
    rwa [hdeg_eq]
  have hsne : (Metric.sphere (0 : Euc (m + 1)) η).Nonempty := by
    refine ⟨EuclideanSpace.single 0 η, ?_⟩
    simp [Real.norm_of_nonneg hη_pos.le]
  have hG_norm_cont : ContinuousOn (fun u ↦ ‖G u‖) (Metric.sphere (0 : Euc (m + 1)) η) :=
    (hG_cont.mono (Metric.sphere_subset_closedBall.trans hcbη_sub)).norm
  obtain ⟨u_min, hu_min_sph, hu_min⟩ :=
    (isCompact_sphere (0 : Euc (m + 1)) η).exists_isMinOn hsne hG_norm_cont
  let ρ : ℝ := ‖G u_min‖
  have hρ_pos : 0 < ρ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hu_eq : u_min = 0 :=
      (hG_zero_iff u_min (hcbη_sub (Metric.sphere_subset_closedBall hu_min_sph))).mp h0
    rw [hu_eq, Metric.mem_sphere, dist_self] at hu_min_sph
    exact hη_pos.ne hu_min_sph
  have hG_deg_ball : ∀ v ∈ Metric.ball (0 : Euc (m + 1)) ρ,
      TauCeti.brouwerDegree G (Metric.ball 0 η) v = 1 ∨
        TauCeti.brouwerDegree G (Metric.ball 0 η) v = -1 := by
    intro v hv
    have hsub_eq : TauCeti.brouwerDegree G (Metric.ball 0 η) 0 =
        TauCeti.brouwerDegree (fun u ↦ G u - v) (Metric.ball 0 η) 0 := by
      refine TauCeti.brouwerDegree_eq_of_norm_sub_lt Metric.isOpen_ball Metric.isBounded_ball
        (hG_cont.mono (Metric.closure_ball_subset_closedBall.trans hcbη_sub))
        ((hG_cont.mono (Metric.closure_ball_subset_closedBall.trans hcbη_sub)).sub
          continuousOn_const)
        fun u hu ↦ ?_
      have hu_sph : u ∈ Metric.sphere (0 : Euc (m + 1)) η := Metric.frontier_ball_subset_sphere hu
      have hmin_le : ρ ≤ ‖G u‖ := hu_min hu_sph
      rw [Metric.mem_ball, dist_zero_right] at hv
      have hdiff : (G u - v) - G u = -v := by abel
      rw [hdiff, norm_neg, sub_zero]
      exact hv.trans_le hmin_le
    rw [TauCeti.brouwerDegree_sub_const] at hsub_eq
    rwa [← hsub_eq]
  let C : Opens (Euc (m + 1)) :=
    ⟨Metric.ball 0 η ∩ {u : Euc (m + 1) | 0 < u 0},
      Metric.isOpen_ball.inter
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0))⟩
  have hC_sub_ball : (C : Set (Euc (m + 1))) ⊆ Metric.ball 0 δ :=
    inter_subset_left.trans (Metric.ball_subset_ball (half_lt_self hδ_pos).le)
  have hC_conn : IsPreconnected (C : Set (Euc (m + 1))) := by
    have hhalf_conv : Convex ℝ {u : Euc (m + 1) | 0 < u 0} := by
      intro a ha b hb s t hs ht hst
      change 0 < (s • a + t • b) 0
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have ht1 : t = 1 := by linarith
        simpa [ht1] using hb
      · nlinarith [mul_pos hs_pos ha, mul_nonneg ht (le_of_lt hb)]
    exact ((convex_ball (0 : Euc (m + 1)) η).inter hhalf_conv).isPreconnected
  have hlocC : IsLocalHomeomorphOn ((C : Set (Euc (m + 1))).domRestrict G) Set.univ := by
    refine (isLocalHomeomorph_domRestrict_of_forall_openEmbedding
      fun u huC ↦ ?_).isLocalHomeomorphOn
    have huδ : u ∈ Metric.ball 0 δ := hC_sub_ball huC
    have hu_ge : 0 ≤ u 0 := huC.2.le
    have huT := hu_mem_T u huδ hu_ge
    let z := eX.symm ⟨x₀ + u, (hx₀_add_0 u).symm ▸ hu_ge⟩
    have hzX : z ∈ eX.source := eX.map_target huT.1
    have hz_nint : z ∉ bdryX := fun hbdry ↦ by
      have h0 := (mem_boundary_euclideanHalfSpace_iff_of_chart eX hzX).mp hbdry
      have heXz : (eX z).1 0 = u 0 := by
        change (eX (eX.symm ⟨x₀ + u, (hx₀_add_0 u).symm ▸ hu_ge⟩)).1 0 = u 0
        rw [eX.right_inv huT.1, hx₀_add_0 u]
      exact huC.2.ne' (heXz.symm.trans h0)
    let intX : Set X := Set.univ \ bdryX
    have hz_int : z ∈ intX := ⟨Set.mem_univ z, hz_nint⟩
    obtain ⟨W_z₀, hWz₀_open, hzWz₀, hWz₀_inj⟩ := hf_inj_int ⟨z, hz_int⟩
    obtain ⟨Wz_amb, hWz_open, hWz_eq⟩ := isOpen_induced_iff.mp hWz₀_open
    have hzWz : z ∈ Wz_amb := by
      change (⟨z, hz_int⟩ : intX) ∈ Subtype.val ⁻¹' Wz_amb
      rwa [hWz_eq]
    let Wz : Set X := Wz_amb ∩ intX
    have hWz_inj : Set.InjOn f Wz := by
      intro a ha b hb hab
      have ha_sub : (⟨a, ha.2⟩ : intX) ∈ W_z₀ := hWz_eq ▸ ha.1
      have hb_sub : (⟨b, hb.2⟩ : intX) ∈ W_z₀ := hWz_eq ▸ hb.1
      exact congrArg Subtype.val (hWz₀_inj ha_sub hb_sub hab)
    let jC : C → EuclideanHalfSpace (m + 1) :=
      fun w ↦ ⟨x₀ + w.1, (hx₀_add_0 w.1).symm ▸ w.2.2.le⟩
    have hjC_cont : Continuous jC :=
      (continuous_const.add continuous_subtype_val).subtype_mk _
    have hjC_tgt : ∀ w : C, jC w ∈ eX.target :=
      fun w ↦ (hu_mem_T w.1 (hC_sub_ball w.2) w.2.2.le).1
    let ψC : C → X := fun w ↦ eX.symm (jC w)
    have hψC_cont : Continuous ψC := eX.continuousOn_symm.comp_continuous hjC_cont hjC_tgt
    let O_sub : Set C := ψC ⁻¹' (Wz_amb ∩ f ⁻¹' eY.source)
    have hO_sub_open : IsOpen O_sub :=
      (hWz_open.inter (eY.open_source.preimage hf_cont)).preimage hψC_cont
    let O_u : Set (Euc (m + 1)) := Subtype.val '' O_sub
    have hO_u_open : IsOpen O_u := C.isOpen.isOpenMap_subtype_val O_sub hO_sub_open
    have hu_Ou : u ∈ O_u := ⟨⟨u, huC⟩, ⟨hzWz, huT.2.2⟩, rfl⟩
    have hOu_C : O_u ⊆ (C : Set (Euc (m + 1))) := by
      rintro _ ⟨w, _, rfl⟩
      exact w.2
    have hOu_cont : ContinuousOn G O_u := hG_cont.mono (hOu_C.trans hC_sub_ball)
    have hOu_inj : Set.InjOn G O_u := by
      rintro w₁ ⟨w₁', hw₁', rfl⟩ w₂ ⟨w₂', hw₂', rfl⟩ heq
      have hw₁T := hu_mem_T w₁'.1 (hC_sub_ball w₁'.2) w₁'.2.2.le
      have hw₂T := hu_mem_T w₂'.1 (hC_sub_ball w₂'.2) w₂'.2.2.le
      have hG1 : G w₁'.1 = (eY (f (ψC w₁'))).1 - y₀ := by
        dsimp [G, g]
        rw [oddReflectMap_of_nonneg w₁'.2.2.le, dite_eq_left w₁'.2.2.le]
      have hG2 : G w₂'.1 = (eY (f (ψC w₂'))).1 - y₀ := by
        dsimp [G, g]
        rw [oddReflectMap_of_nonneg w₂'.2.2.le, dite_eq_left w₂'.2.2.le]
      rw [hG1, hG2, sub_left_inj] at heq
      have hf_eq : f (ψC w₁') = f (ψC w₂') := eY.injOn hw₁'.2 hw₂'.2 (Subtype.ext heq)
      have hw₁_nint : ψC w₁' ∉ bdryX := fun hbdry ↦ by
        have h0 := (mem_boundary_euclideanHalfSpace_iff_of_chart eX (eX.map_target hw₁T.1)).mp hbdry
        have h1 : (eX (ψC w₁')).1 0 = w₁'.1 0 := by
          change (eX (eX.symm (jC w₁'))).1 0 = w₁'.1 0
          rw [eX.right_inv hw₁T.1, hx₀_add_0]
        exact w₁'.2.2.ne' (h1.symm.trans h0)
      have hw₂_nint : ψC w₂' ∉ bdryX := fun hbdry ↦ by
        have h0 := (mem_boundary_euclideanHalfSpace_iff_of_chart eX (eX.map_target hw₂T.1)).mp hbdry
        have h1 : (eX (ψC w₂')).1 0 = w₂'.1 0 := by
          change (eX (eX.symm (jC w₂'))).1 0 = w₂'.1 0
          rw [eX.right_inv hw₂T.1, hx₀_add_0]
        exact w₂'.2.2.ne' (h1.symm.trans h0)
      have hψ_eq : ψC w₁' = ψC w₂' :=
        hWz_inj ⟨hw₁'.1, Set.mem_univ _, hw₁_nint⟩ ⟨hw₂'.1, Set.mem_univ _, hw₂_nint⟩ hf_eq
      have hj_eq : jC w₁' = jC w₂' := eX.symm.injOn hw₁T.1 hw₂T.1 hψ_eq
      exact add_left_cancel (congrArg Subtype.val hj_eq)
    exact ⟨O_u, hO_u_open, hu_Ou, hOu_C,
      hO_u_open.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
        (E := Euc (m + 1)) (F := Euc (m + 1)) hOu_cont hOu_inj rfl⟩
  have hG_at0 : ContinuousAt G 0 :=
    hG_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
  have hpre_nhds : G ⁻¹' Metric.ball 0 ρ ∈ 𝓝 (0 : Euc (m + 1)) :=
    hG_at0.preimage_mem_nhds (by
      rw [hG_zero]
      exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hpre_nhds
  let δ' : ℝ := min η δ₀
  have hδ'_pos : 0 < δ' := lt_min hη_pos hδ₀_pos
  have hδ'_le_η : δ' ≤ η := min_le_left _ _
  have hδ'_le_δ : δ' ≤ δ := hδ'_le_η.trans (half_le_self hδ_pos.le)
  have hg_inj : Set.InjOn g {u ∈ Metric.ball (0 : Euc (m + 1)) δ' | 0 ≤ u 0} := by
    intro u₁ hu₁ u₂ hu₂ heq
    rcases eq_or_lt_of_le hu₁.2 with hu₁0 | hu₁_pos
    · have hg₁0 : g u₁ 0 = 0 := (hg_bdry u₁ (Metric.ball_subset_ball hδ'_le_δ hu₁.1) hu₁.2).mp
        hu₁0.symm
      have hg₂0 : g u₂ 0 = 0 := by simpa [heq] using hg₁0
      have hu₂0 : u₂ 0 = 0 := (hg_bdry u₂ (Metric.ball_subset_ball hδ'_le_δ hu₂.1) hu₂.2).mpr hg₂0
      exact hg_inj_bdry u₁ (Metric.ball_subset_ball hδ'_le_δ hu₁.1) hu₁0.symm
        u₂ (Metric.ball_subset_ball hδ'_le_δ hu₂.1) hu₂0 heq
    · let v : Euc (m + 1) := g u₁
      have hv_ball : v ∈ Metric.ball 0 ρ := by
        have hGu₁ : G u₁ = v := by dsimp [G]; exact oddReflectMap_of_nonneg hu₁.2
        rw [← hGu₁]
        exact hδ₀_sub (Metric.ball_subset_ball (min_le_right _ _) hu₁.1)
      have hv_pos : 0 < v 0 := by
        have hge := hg_nonneg u₁ (Metric.ball_subset_ball hδ'_le_δ hu₁.1) hu₁.2
        have hne : g u₁ 0 ≠ 0 := fun h0 ↦
          hu₁_pos.ne' ((hg_bdry u₁ (Metric.ball_subset_ball hδ'_le_δ hu₁.1) hu₁.2).mpr h0)
        exact lt_of_le_of_ne hge hne.symm
      have hv_nfr : v ∉ G '' frontier (Metric.ball 0 η) := by
        rintro ⟨w, hw, hGw⟩
        have hw_sph : w ∈ Metric.sphere (0 : Euc (m + 1)) η := Metric.frontier_ball_subset_sphere hw
        have hmin_le : ρ ≤ ‖G w‖ := hu_min hw_sph
        rw [Metric.mem_ball, dist_zero_right, ← hGw] at hv_ball
        linarith
      have hzeros_sub : ∀ z ∈ Metric.ball (0 : Euc (m + 1)) η,
          G z = v → z ∈ (C : Set (Euc (m + 1))) := by
        intro z hz hGz
        refine ⟨hz, ?_⟩
        by_contra hz_n
        change ¬(0 < z 0) at hz_n
        rcases eq_or_lt_of_le (not_lt.mp hz_n) with hz0 | hz_neg
        · have hz_ball : z ∈ Metric.ball 0 δ := Metric.ball_subset_ball (half_lt_self hδ_pos).le hz
          have hGz0 : G z 0 = 0 := by
            dsimp [G]
            rw [oddReflectMap_of_nonneg hz0.ge]
            exact (hg_bdry z hz_ball hz0.ge).mp hz0
          rw [hGz] at hGz0
          exact hv_pos.ne' hGz0
        · have hz_ball : z ∈ Metric.ball 0 δ := Metric.ball_subset_ball (half_lt_self hδ_pos).le hz
          have hGz_neg : G z 0 < 0 := by
            dsimp [G]
            rw [oddReflectMap_of_neg hz_neg, reflectCoordZero_apply_zero]
            have hrz_pos : 0 < reflectCoordZero m z 0 := by simp; linarith
            have hge := hg_nonneg (reflectCoordZero m z) (hU_ref z hz_ball) hrz_pos.le
            have hne : g (reflectCoordZero m z) 0 ≠ 0 := fun h0 ↦
              hrz_pos.ne' ((hg_bdry (reflectCoordZero m z) (hU_ref z hz_ball) hrz_pos.le).mpr h0)
            linarith [lt_of_le_of_ne hge hne.symm]
          linarith [show G z 0 = v 0 from congrArg (fun w : Euc (m + 1) ↦ w 0) hGz]
      have hsub := subsingleton_zeros_of_abs_brouwerDegree_eq_one
        (W := ⟨Metric.ball 0 η, Metric.isOpen_ball⟩) (C := C) Metric.isBounded_ball
        (hG_cont.mono (Metric.closure_ball_subset_closedBall.trans hcbη_sub))
        hv_nfr (hG_deg_ball v hv_ball) hzeros_sub hC_conn
        (hG_cont.mono hC_sub_ball) hlocC
      have hu₁_zero : u₁ ∈ {z ∈ Metric.ball (0 : Euc (m + 1)) η | G z = v} :=
        ⟨Metric.ball_subset_ball hδ'_le_η hu₁.1, by dsimp [G]; exact oddReflectMap_of_nonneg hu₁.2⟩
      have hu₂_zero : u₂ ∈ {z ∈ Metric.ball (0 : Euc (m + 1)) η | G z = v} :=
        ⟨Metric.ball_subset_ball hδ'_le_η hu₂.1,
          by dsimp [G]; exact (oddReflectMap_of_nonneg hu₂.2).trans heq.symm⟩
      exact hsub hu₁_zero hu₂_zero
  have hg_emb : IsOpenEmbedding ((Metric.ball (0 : Euc (m + 1)) δ').domRestrict G) :=
    halfBall_oddReflection_isOpenEmbedding
      (hg_cont.mono (fun u hu ↦ ⟨Metric.ball_subset_ball hδ'_le_δ hu.1, hu.2⟩))
      (fun u hu ↦ hg_nonneg u (Metric.ball_subset_ball hδ'_le_δ hu))
      (fun u hu ↦ hg_bdry u (Metric.ball_subset_ball hδ'_le_δ hu))
      hg_inj
  let B : Set (Euc (m + 1)) := Metric.ball x₀ δ'
  let G_tr : Euc (m + 1) → Euc (m + 1) := fun w ↦ y₀ + G (w - x₀)
  have htoFun : ∀ w : B, w.1 - x₀ ∈ Metric.ball (0 : Euc (m + 1)) δ' := fun w ↦ by
    have hw : dist w.1 x₀ < δ' := w.2
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact hw
  have hinvFun : ∀ u : Metric.ball (0 : Euc (m + 1)) δ', x₀ + u.1 ∈ B := fun u ↦ by
    change dist (x₀ + u.1) x₀ < δ'
    rw [dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
    exact u.2
  let ψ_sub : B ≃ₜ Metric.ball (0 : Euc (m + 1)) δ' :=
    { toFun := fun w ↦ ⟨w.1 - x₀, htoFun w⟩
      invFun := fun u ↦ ⟨x₀ + u.1, hinvFun u⟩
      left_inv := fun w ↦ Subtype.ext (add_sub_cancel x₀ w.1)
      right_inv := fun u ↦ Subtype.ext (add_sub_cancel_left x₀ u.1)
      continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk htoFun
      continuous_invFun := (continuous_const.add continuous_subtype_val).subtype_mk hinvFun }
  have hG_tr_emb : IsOpenEmbedding (B.domRestrict G_tr) := by
    have hcomp : B.domRestrict G_tr =
        (Homeomorph.addLeft y₀) ∘ ((Metric.ball (0 : Euc (m + 1)) δ').domRestrict G) ∘ ψ_sub := rfl
    rw [hcomp]
    exact (Homeomorph.addLeft y₀).isOpenEmbedding.comp (hg_emb.comp ψ_sub.isOpenEmbedding)
  have hB_tgt : ∀ w ∈ B, ∀ hw : 0 ≤ w 0, (⟨w, hw⟩ : EuclideanHalfSpace (m + 1)) ∈ eX.target ∧
      f (eX.symm ⟨w, hw⟩) ∈ eY.source ∧ (eY (f (eX.symm ⟨w, hw⟩))).1 = G_tr w := by
    intro w hw hw_ge
    have hu_ball : w - x₀ ∈ Metric.ball (0 : Euc (m + 1)) δ :=
      Metric.ball_subset_ball hδ'_le_δ
        (by simpa [B, Metric.mem_ball, dist_eq_norm] using hw)
    have hu0 : 0 ≤ (w - x₀) 0 := by
      change 0 ≤ w.ofLp 0 - x₀.ofLp 0
      rw [hx₀_zero, sub_zero]
      exact hw_ge
    have hwT := hu_mem_T (w - x₀) hu_ball hu0
    have heq_w : x₀ + (w - x₀) = w := add_sub_cancel x₀ w
    have hp_eq : (⟨x₀ + (w - x₀), (hx₀_add_0 (w - x₀)).symm ▸ hu0⟩ :
        EuclideanHalfSpace (m + 1)) = ⟨w, hw_ge⟩ := Subtype.ext heq_w
    refine ⟨hp_eq ▸ hwT.1, hp_eq ▸ hwT.2.2, ?_⟩
    dsimp [G_tr, G, g]
    rw [oddReflectMap_of_nonneg hu0, dite_eq_left hu0, hp_eq]
    abel
  have hG_tr_half : ∀ w ∈ B, 0 ≤ G_tr w 0 → 0 ≤ w 0 := by
    intro w hw hGw
    have hu_ball : w - x₀ ∈ Metric.ball (0 : Euc (m + 1)) δ :=
      Metric.ball_subset_ball hδ'_le_δ
        (by simpa [B, Metric.mem_ball, dist_eq_norm] using hw)
    have hGu0 : 0 ≤ G (w - x₀) 0 := by
      have h0 : G_tr w 0 = G (w - x₀) 0 := by
        change y₀.ofLp 0 + (G (w - x₀)).ofLp 0 = (G (w - x₀)).ofLp 0
        rw [hy₀_zero, zero_add]
      rwa [← h0]
    have hw_diff : 0 ≤ (w - x₀) 0 := by
      by_contra hneg
      have hlt : (w - x₀) 0 < 0 := not_le.mp hneg
      have hG_neg : G (w - x₀) 0 < 0 := by
        dsimp [G]
        rw [oddReflectMap_of_neg hlt, reflectCoordZero_apply_zero]
        have hru_pos : 0 < reflectCoordZero m (w - x₀) 0 := by
          rw [reflectCoordZero_apply_zero]
          linarith
        have hge := hg_nonneg (reflectCoordZero m (w - x₀)) (hU_ref (w - x₀) hu_ball) hru_pos.le
        have hne : g (reflectCoordZero m (w - x₀)) 0 ≠ 0 := fun hz ↦
          hru_pos.ne' ((hg_bdry (reflectCoordZero m (w - x₀)) (hU_ref (w - x₀) hu_ball)
            hru_pos.le).mpr hz)
        linarith [lt_of_le_of_ne hge hne.symm]
      linarith
    have h1 : w 0 = (w - x₀) 0 := by
      change w.ofLp 0 = w.ofLp 0 - x₀.ofLp 0
      rw [hx₀_zero, sub_zero]
    rwa [h1]
  exact isOpenEmbedding_of_euc_openEmbedding hf_cont eX eY hxX hfxY Metric.isOpen_ball
    (Metric.mem_ball_self hδ'_pos) hG_tr_emb hB_tgt hG_tr_half

end Papers.arxiv_2609_18308
