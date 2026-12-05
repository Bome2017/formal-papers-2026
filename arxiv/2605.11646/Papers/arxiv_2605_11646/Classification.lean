module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_11646.HorizontalErratum
public import Papers.arxiv_2605_11646.HorizontalPlanes
public import Papers.arxiv_2605_11646.ParallelPlanes
public import Papers.arxiv_2605_11646.RiemannTypeI
public import Papers.arxiv_2605_11646.RiemannTypeIII
public import Papers.arxiv_2605_11646.RotationalDirichlet

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Headline Classification Theorems, Errata Counterexamples, and Joint Non-Vacuity

Assembles all main classification results of `arXiv:2605.11646` (Theorems `\ref{T1}`, `\ref{T2}`,
`\ref{T3}`, `\ref{ROT1}`, and Corollary `\ref{cor0}`), packages the Erratum 1 counterexamples
showing necessity of the non-planar / distinct-planes hypothesis for `\ref{T2}` and `\ref{ROT1}`
at `Λ = 0`, and constructs genuine non-degenerate witnesses (`typeIIIReflectedFoliation` at `Λ = 0`
and `wulffParaboloidRevFoliation` at `Λ = 8`) verifying joint non-vacuity of all headline
hypotheses.

## Main declarations

- `theorem_T1`, `theorem_T1_planar`, `theorem_T2`, `corollary_cor0`, `theorem_T3`, `theorem_ROT1`.
- `erratum_T2_obliquePlane_counterexample`, `erratum_ROT1_obliquePlane_counterexample`.
- `wulffParaboloidRevFoliation`, `isDirichletCAMC_wulffParaboloidRevFoliation`,
  `joint_nonvacuity_minimal_classification`, `joint_nonvacuity_nonzero_camc`.

## Source correspondence

Corresponds to `arXiv:2605.11646`, Section 1: Theorems 1.2, 1.3, 1.5, 1.6, and Corollary 1.4,
under standard Lean axioms.
See `README.md#formalization-notes` for the three source discrepancies documented and formalized.
-/

public section

namespace Papers.arxiv_2605_11646

open Filter Function ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Subinterval Restriction and Horizontal Reparametrization Helpers -/

private def restrictFoliation (F : CyclicFoliation) (U : Set ℝ)
    (hU_sub : U ⊆ F.domain) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_conn : IsPreconnected U) : CyclicFoliation where
  domain := U
  center := F.center
  frame1 := F.frame1
  frame2 := F.frame2
  radius := F.radius
  isOpen_domain := hU_open
  nonempty_domain := hU_ne
  isPreconnected_domain := hU_conn
  smooth_center := F.smooth_center.mono hU_sub
  smooth_frame1 := F.smooth_frame1.mono hU_sub
  smooth_frame2 := F.smooth_frame2.mono hU_sub
  smooth_radius := F.smooth_radius.mono hU_sub
  norm_frame1 s hs := F.norm_frame1 s (hU_sub hs)
  norm_frame2 s hs := F.norm_frame2 s (hU_sub hs)
  inner_frame1_frame2 s hs := F.inner_frame1_frame2 s (hU_sub hs)
  radius_pos s hs := F.radius_pos s (hU_sub hs)
  regular s hs θ := F.regular s (hU_sub hs) θ

private lemma restrictFoliation_param {F : CyclicFoliation} {U : Set ℝ}
    (hU_sub : U ⊆ F.domain) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_conn : IsPreconnected U) :
    (restrictFoliation F U hU_sub hU_open hU_ne hU_conn).param = F.param := by
  rw [CyclicFoliation.param_def, CyclicFoliation.param_def]; rfl

private lemma restrictFoliation_planeNormal {F : CyclicFoliation} {U : Set ℝ}
    (hU_sub : U ⊆ F.domain) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_conn : IsPreconnected U) (s : ℝ) :
    (restrictFoliation F U hU_sub hU_open hU_ne hU_conn).planeNormal s = F.planeNormal s := by
  rw [CyclicFoliation.planeNormal_def, CyclicFoliation.planeNormal_def]; rfl

private lemma restrictFoliation_isDirichletCAMC {F : CyclicFoliation} {U : Set ℝ}
    (hU_sub : U ⊆ F.domain) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_conn : IsPreconnected U) {Λ : ℝ} (hcamc : F.IsDirichletCAMC Λ) :
    (restrictFoliation F U hU_sub hU_open hU_ne hU_conn).IsDirichletCAMC Λ := by
  rw [CyclicFoliation.isDirichletCAMC_iff] at hcamc ⊢
  rw [restrictFoliation_param]
  exact ⟨fun s hs ↦ hcamc.1 s (hU_sub hs), fun s hs θ hν ↦ hcamc.2 s (hU_sub hs) θ hν⟩

private lemma restrictFoliation_hasHorizontalPlanes {F : CyclicFoliation} {U : Set ℝ}
    (hU_sub : U ⊆ F.domain) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_conn : IsPreconnected U) (hhoriz : F.HasHorizontalPlanes) :
    (restrictFoliation F U hU_sub hU_open hU_ne hU_conn).HasHorizontalPlanes := by
  rw [CyclicFoliation.hasHorizontalPlanes_iff] at hhoriz ⊢
  rcases hhoriz with hpos | hneg
  · exact Or.inl fun s hs ↦ by rw [restrictFoliation_planeNormal]; exact hpos s (hU_sub hs)
  · exact Or.inr fun s hs ↦ by rw [restrictFoliation_planeNormal]; exact hneg s (hU_sub hs)

private lemma circlePlane_eq_of_hasHorizontalPlanes (F : CyclicFoliation)
    (hhoriz : F.HasHorizontalPlanes) {s : ℝ} (hs : s ∈ F.domain) :
    F.circlePlane s = {x : ℝ³ | x 2 = F.center s 2} := by
  rcases (CyclicFoliation.hasHorizontalPlanes_def F).mp hhoriz s hs with ⟨z₀, hz₀⟩
  have hc : F.center s ∈ F.circlePlane s := by rw [CyclicFoliation.mem_circlePlane_iff]
  have hz₀_eq : F.center s 2 = z₀ := by rwa [hz₀] at hc
  rwa [hz₀_eq]

private lemma injOn_center_two_of_deriv_ne_zero (F : CyclicFoliation)
    (hz : ∀ s ∈ F.domain, deriv (fun t ↦ F.center t 2) s ≠ 0) :
    Set.InjOn (fun t ↦ F.center t 2) F.domain := by
  let z : ℝ → ℝ := fun t ↦ F.center t 2
  have hz_sm : ContDiffOn ℝ ⊤ z F.domain :=
    (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn F.smooth_center
  have hz'_cont : ContinuousOn (deriv z) F.domain :=
    (hz_sm.deriv_of_isOpen (m := 1) F.isOpen_domain (by simp)).continuousOn
  have hsign : (∀ s ∈ F.domain, 0 < deriv z s) ∨ (∀ s ∈ F.domain, deriv z s < 0) := by
    by_contra h
    push Not at h
    rcases h with ⟨⟨s₁, hs₁, hle⟩, ⟨s₂, hs₂, hge⟩⟩
    have hlt : deriv z s₁ < 0 := lt_of_le_of_ne hle (hz s₁ hs₁)
    have hgt : 0 < deriv z s₂ := lt_of_le_of_ne hge (hz s₂ hs₂).symm
    have h0 : (0 : ℝ) ∈ deriv z '' F.domain :=
      F.isPreconnected_domain.intermediate_value hs₁ hs₂ hz'_cont ⟨hlt.le, hgt.le⟩
    rcases h0 with ⟨s, hs, hs0⟩
    exact hz s hs hs0
  rcases hsign with hpos | hneg
  · exact (strictMonoOn_of_deriv_pos F.isPreconnected_domain.convex hz_sm.continuousOn
      fun s hs ↦ hpos s (interior_subset hs)).injOn
  · exact (strictAntiOn_of_deriv_neg F.isPreconnected_domain.convex hz_sm.continuousOn
      fun s hs ↦ hneg s (interior_subset hs)).injOn

private lemma horiz_reparam_coords_eq (G : CyclicFoliation) (hhoriz : G.HasHorizontalPlanes)
    (hz : ∀ s ∈ G.domain, deriv (fun t ↦ G.center t 2) s ≠ 0) :
    ∃ (I : Set ℝ) (a b r : ℝ → ℝ) (hopen : IsOpen I) (hnonempty : I.Nonempty)
      (hconn : IsPreconnected I) (ha : ContDiffOn ℝ ⊤ a I) (hb : ContDiffOn ℝ ⊤ b I)
      (hr : ContDiffOn ℝ ⊤ r I) (hr_pos : ∀ u ∈ I, 0 < r u),
      (∀ t ∈ G.domain, G.center t 2 ∈ I ∧ a (G.center t 2) = G.center t 0 ∧
        b (G.center t 2) = G.center t 1 ∧ r (G.center t 2) = G.radius t) ∧
      ∀ Λ : ℝ, G.IsDirichletCAMC Λ ↔
        (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).IsDirichletCAMC Λ := by
  rcases cyclicFoliation_horizontal_reparam G hhoriz hz with
    ⟨I, a, b, r, hopen, hnonempty, hconn, ha, hb, hr, hr_pos, hsurf, hiff⟩
  have hz_inj := injOn_center_two_of_deriv_ne_zero G hz
  refine ⟨I, a, b, r, hopen, hnonempty, hconn, ha, hb, hr, hr_pos, fun t ht ↦ ?_, hiff⟩
  have hztI : G.center t 2 ∈ I := by
    have hx : G.param (toLp 2 ![t, 0]) ∈
        (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).surface := by
      rw [hsurf, CyclicFoliation.mem_surface_iff]; exact ⟨t, ht, 0, rfl⟩
    rw [CyclicFoliation.mem_surface_iff, horizCircleFoliation_domain, horizCircleFoliation_param]
      at hx
    rcases hx with ⟨u, hu, θ, hxeq⟩
    have hx_sl : G.param (toLp 2 ![t, 0]) ∈ G.circleSlice t := by
      rw [CyclicFoliation.mem_circleSlice_iff]; exact ⟨0, rfl⟩
    have hx2 : G.param (toLp 2 ![t, 0]) 2 = G.center t 2 := by
      have hmem := (G.circleSlice_eq_inter_sphere ht ▸ hx_sl).1
      rwa [circlePlane_eq_of_hasHorizontalPlanes G hhoriz ht] at hmem
    have hu_eq : u = G.center t 2 := by
      have h2 := congrArg (fun v : ℝ³ ↦ v 2) hxeq
      simp only [horizCircleParam_apply_two, Matrix.cons_val_zero] at h2
      linarith
    rwa [← hu_eq]
  have hnorm_sq : ∀ θ : ℝ,
      (a (G.center t 2) + r (G.center t 2) * Real.cos θ - G.center t 0) ^ 2 +
        (b (G.center t 2) + r (G.center t 2) * Real.sin θ - G.center t 1) ^ 2 =
        G.radius t ^ 2 := fun θ ↦ by
    let y : ℝ³ := horizCircleParam a b r (toLp 2 ![G.center t 2, θ])
    have hy : y ∈ G.surface := by
      rw [← hsurf, CyclicFoliation.mem_surface_iff, horizCircleFoliation_domain,
        horizCircleFoliation_param]
      exact ⟨G.center t 2, hztI, θ, rfl⟩
    rw [CyclicFoliation.surface_eq_iUnion_circleSlice, Set.mem_iUnion₂] at hy
    rcases hy with ⟨s, hs, hysl⟩
    rw [G.circleSlice_eq_inter_sphere hs, circlePlane_eq_of_hasHorizontalPlanes G hhoriz hs] at hysl
    have hs_eq : s = t := hz_inj hs ht (by
      have h2 : y 2 = G.center s 2 := hysl.1
      simpa [y, horizCircleParam_apply_two] using h2.symm)
    subst hs_eq
    have hns : ‖y - G.center s‖ ^ 2 = G.radius s ^ 2 := by rw [hysl.2]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hns
    simpa [y, horizCircleParam_apply_zero, horizCircleParam_apply_one, horizCircleParam_apply_two]
      using hns
  have h0 := hnorm_sq 0
  have hpi := hnorm_sq Real.pi
  have hp2 := hnorm_sq (Real.pi / 2)
  have hm2 := hnorm_sq (-(Real.pi / 2))
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg, mul_one, mul_zero, mul_neg_one, add_zero]
    at h0 hpi hp2 hm2
  have hr_pos_t : 0 < r (G.center t 2) := hr_pos _ hztI
  have ha_eq : a (G.center t 2) = G.center t 0 := by
    have hdiff : 4 * r (G.center t 2) * (a (G.center t 2) - G.center t 0) = 0 := by linarith
    have hsub : a (G.center t 2) - G.center t 0 = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (by positivity)
    linarith
  have hb_eq : b (G.center t 2) = G.center t 1 := by
    have hdiff : 4 * r (G.center t 2) * (b (G.center t 2) - G.center t 1) = 0 := by linarith
    have hsub : b (G.center t 2) - G.center t 1 = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (by positivity)
    linarith
  have hr_eq : r (G.center t 2) = G.radius t := by
    have hsq : r (G.center t 2) ^ 2 = G.radius t ^ 2 := by rw [ha_eq, hb_eq] at h0; linarith
    nlinarith [G.radius_pos t ht]
  exact ⟨hztI, ha_eq, hb_eq, hr_eq⟩

/-! ### 2. Headline Theorems `\ref{T1}`, `\ref{T2}`, `\ref{cor0}`, `\ref{T3}`, `\ref{ROT1}` -/

/-- **Theorem `\ref{T1}` (coinciding horizontal planes).** If a horizontal-plane `CyclicFoliation`
does not have distinct foliation planes and is Dirichlet CAMC with constant `Λ`, then `Λ = 0` and
its surface lies in a single horizontal plane `{x : ℝ³ | x 2 = z₀}`. -/
theorem theorem_T1_planar (F : CyclicFoliation) (hhoriz : F.HasHorizontalPlanes)
    (hndist : ¬ F.HasDistinctPlanes) {Λ : ℝ} (hcamc : F.IsDirichletCAMC Λ) :
    Λ = 0 ∧ ∃ z₀ : ℝ, F.surface ⊆ {x : ℝ³ | x 2 = z₀} := by
  have hΛ : Λ = 0 := by
    by_contra hne
    exact hndist (F.hasDistinctPlanes_of_isDirichletCAMC_ne_zero hhoriz.hasParallelPlanes hcamc hne)
  refine ⟨hΛ, ?_⟩
  rcases F.exists_hyperplane_of_not_hasDistinctPlanes hhoriz.hasParallelPlanes hndist with
    ⟨v₃, d₀, _, hplane, hsub⟩
  rcases F.nonempty_domain with ⟨s₀, hs₀⟩
  have hv₃_eq : v₃ = EuclideanSpace.single 2 1 ∨ v₃ = -(EuclideanSpace.single 2 1) := by
    rw [← (hplane s₀ hs₀).1]
    rw [CyclicFoliation.hasHorizontalPlanes_iff] at hhoriz
    rcases hhoriz with hpos | hneg
    · exact Or.inl (hpos s₀ hs₀)
    · exact Or.inr (hneg s₀ hs₀)
  rcases hv₃_eq with rfl | rfl
  · refine ⟨d₀, fun x hx ↦ ?_⟩
    have hmem := TauCeti.mem_affineHyperplane_iff.mp (hsub hx)
    simpa [EuclideanSpace.inner_single_left] using hmem
  · refine ⟨-d₀, fun x hx ↦ ?_⟩
    have hmem := TauCeti.mem_affineHyperplane_iff.mp (hsub hx)
    simp [inner_neg_left, EuclideanSpace.inner_single_left] at hmem
    change x 2 = -d₀
    linarith

private lemma isSurfaceOfRevolutionAround_of_horizontal_camc_ne_zero (F : CyclicFoliation)
    (hhoriz : F.HasHorizontalPlanes) {Λ : ℝ} (hcamc : F.IsDirichletCAMC Λ) (hΛ : Λ ≠ 0) :
    ∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround F.surface p₀ (EuclideanSpace.single 2 1) := by
  let cx : ℝ → ℝ := fun t ↦ F.center t 0
  let cy : ℝ → ℝ := fun t ↦ F.center t 1
  let z : ℝ → ℝ := fun t ↦ F.center t 2
  have hcx_sm : ContDiffOn ℝ ⊤ cx F.domain :=
    (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn F.smooth_center
  have hcy_sm : ContDiffOn ℝ ⊤ cy F.domain :=
    (EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn F.smooth_center
  have hz_sm : ContDiffOn ℝ ⊤ z F.domain :=
    (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn F.smooth_center
  have hcx'_cont : ContinuousOn (deriv cx) F.domain :=
    (hcx_sm.deriv_of_isOpen (m := 1) F.isOpen_domain (by simp)).continuousOn
  have hcy'_cont : ContinuousOn (deriv cy) F.domain :=
    (hcy_sm.deriv_of_isOpen (m := 1) F.isOpen_domain (by simp)).continuousOn
  have hz'_cont : ContinuousOn (deriv z) F.domain :=
    (hz_sm.deriv_of_isOpen (m := 1) F.isOpen_domain (by simp)).continuousOn
  have hzero_on_nz : ∀ s ∈ F.domain, deriv z s ≠ 0 → deriv cx s = 0 ∧ deriv cy s = 0 := by
    intro s hs hdz
    have hev : ∀ᶠ t in 𝓝 s, t ∈ F.domain ∧ deriv z t ≠ 0 :=
      Filter.inter_mem (F.isOpen_domain.mem_nhds hs)
        ((hz'_cont.continuousAt (F.isOpen_domain.mem_nhds hs)).eventually_ne hdz)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
    let B : Set ℝ := Metric.ball s ε
    have hB_sub : B ⊆ F.domain := fun t ht ↦ (hball ht).1
    let FB := restrictFoliation F B hB_sub Metric.isOpen_ball ⟨s, Metric.mem_ball_self hε⟩
      (convex_ball s ε).isPreconnected
    have hFB_horiz := restrictFoliation_hasHorizontalPlanes hB_sub Metric.isOpen_ball
      ⟨s, Metric.mem_ball_self hε⟩ (convex_ball s ε).isPreconnected hhoriz
    have hFB_camc := restrictFoliation_isDirichletCAMC hB_sub Metric.isOpen_ball
      ⟨s, Metric.mem_ball_self hε⟩ (convex_ball s ε).isPreconnected hcamc
    rcases horiz_reparam_coords_eq FB hFB_horiz (fun t ht ↦ (hball ht).2) with
      ⟨I, a, b, r, hopen, hnonempty, hconn, ha, hb, hr, hr_pos, hcoords, hiff⟩
    have hH_camc := (hiff Λ).mp hFB_camc
    rw [CyclicFoliation.isDirichletCAMC_iff] at hH_camc
    simp only [horizCircleFoliation_domain, horizCircleFoliation_param] at hH_camc
    have hab' := horizCircleParam_deriv_eq_zero_of_camc_ne_zero hopen (ha.of_le (by simp))
      (hb.of_le (by simp)) (hr.of_le (by simp)) hr_pos
      (fun u hu ↦ let ⟨θ, hν⟩ := hH_camc.1 u hu
        ⟨θ, (unitNormal_horizCircleParam_two_ne_zero_iff
          ((ha.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp))
          ((hb.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp))
          ((hr.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp))
          (hr_pos u hu) θ).mp hν⟩)
      (fun u hu θ hq ↦ hH_camc.2 u hu θ
        ((unitNormal_horizCircleParam_two_ne_zero_iff
          ((ha.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp))
          ((hb.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp))
          ((hr.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp))
          (hr_pos u hu) θ).mpr hq)) hΛ
    have hsB : s ∈ B := Metric.mem_ball_self hε
    have hzsI : z s ∈ I := (hcoords s hsB).1
    have hcx_ev : cx =ᶠ[𝓝 s] fun t ↦ a (z t) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hsB)
        fun t ht ↦ (hcoords t ht).2.1.symm
    have hcy_ev : cy =ᶠ[𝓝 s] fun t ↦ b (z t) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hsB)
        fun t ht ↦ (hcoords t ht).2.2.1.symm
    have ha_d : DifferentiableAt ℝ a (z s) :=
      (ha.contDiffAt (hopen.mem_nhds hzsI)).differentiableAt (by simp)
    have hb_d : DifferentiableAt ℝ b (z s) :=
      (hb.contDiffAt (hopen.mem_nhds hzsI)).differentiableAt (by simp)
    have hz_d : DifferentiableAt ℝ z s :=
      (hz_sm.contDiffAt (F.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)
    constructor
    · rw [hcx_ev.deriv_eq, show (fun t ↦ a (z t)) = a ∘ z from rfl, deriv_comp s ha_d hz_d,
        (hab' (z s) hzsI).1, zero_mul]
    · rw [hcy_ev.deriv_eq, show (fun t ↦ b (z t)) = b ∘ z from rfl, deriv_comp s hb_d hz_d,
        (hab' (z s) hzsI).2, zero_mul]
  have hno_flat_ball : ∀ s ∈ F.domain, ∀ ε > 0, Metric.ball s ε ⊆ F.domain →
      ∃ t ∈ Metric.ball s ε, deriv z t ≠ 0 := by
    intro s hs ε hε hsub
    by_contra hflat
    push Not at hflat
    let B : Set ℝ := Metric.ball s ε
    let FB := restrictFoliation F B hsub Metric.isOpen_ball ⟨s, Metric.mem_ball_self hε⟩
      (convex_ball s ε).isPreconnected
    have hFB_horiz := restrictFoliation_hasHorizontalPlanes hsub Metric.isOpen_ball
      ⟨s, Metric.mem_ball_self hε⟩ (convex_ball s ε).isPreconnected hhoriz
    have hFB_camc := restrictFoliation_isDirichletCAMC hsub Metric.isOpen_ball
      ⟨s, Metric.mem_ball_self hε⟩ (convex_ball s ε).isPreconnected hcamc
    have hndist : ¬ FB.HasDistinctPlanes := by
      rw [CyclicFoliation.hasDistinctPlanes_def]
      push Not
      refine ⟨{x : ℝ³ | x 2 = z s}, fun t ht ↦ ?_⟩
      rw [circlePlane_eq_of_hasHorizontalPlanes FB hFB_horiz ht]
      have hz_const : z t = z s :=
        Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s ε).isPreconnected
          ((hz_sm.mono hsub).differentiableOn (by simp)) hflat ht (Metric.mem_ball_self hε)
      change {x : ℝ³ | x 2 = z t} = {x : ℝ³ | x 2 = z s}
      rw [hz_const]
    exact hΛ (theorem_T1_planar FB hFB_horiz hndist hFB_camc).1
  have hcx'_zero : ∀ s ∈ F.domain, deriv cx s = 0 := by
    intro s hs
    by_contra hne
    have hev : ∀ᶠ t in 𝓝 s, t ∈ F.domain ∧ deriv cx t ≠ 0 :=
      Filter.inter_mem (F.isOpen_domain.mem_nhds hs)
        ((hcx'_cont.continuousAt (F.isOpen_domain.mem_nhds hs)).eventually_ne hne)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
    rcases hno_flat_ball s hs ε hε (fun t ht ↦ (hball ht).1) with ⟨t, htB, hdz⟩
    exact (hball htB).2 (hzero_on_nz t (hball htB).1 hdz).1
  have hcy'_zero : ∀ s ∈ F.domain, deriv cy s = 0 := by
    intro s hs
    by_contra hne
    have hev : ∀ᶠ t in 𝓝 s, t ∈ F.domain ∧ deriv cy t ≠ 0 :=
      Filter.inter_mem (F.isOpen_domain.mem_nhds hs)
        ((hcy'_cont.continuousAt (F.isOpen_domain.mem_nhds hs)).eventually_ne hne)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
    rcases hno_flat_ball s hs ε hε (fun t ht ↦ (hball ht).1) with ⟨t, htB, hdz⟩
    exact (hball htB).2 (hzero_on_nz t (hball htB).1 hdz).2
  rcases F.nonempty_domain with ⟨s₀, hs₀⟩
  have hcx_const : ∀ s ∈ F.domain, cx s = cx s₀ := fun s hs ↦
    F.isOpen_domain.is_const_of_deriv_eq_zero F.isPreconnected_domain
      (hcx_sm.differentiableOn (by simp)) hcx'_zero hs hs₀
  have hcy_const : ∀ s ∈ F.domain, cy s = cy s₀ := fun s hs ↦
    F.isOpen_domain.is_const_of_deriv_eq_zero F.isPreconnected_domain
      (hcy_sm.differentiableOn (by simp)) hcy'_zero hs hs₀
  let p₀ : ℝ³ := toLp 2 ![cx s₀, cy s₀, 0]
  refine ⟨p₀, ?_⟩
  rw [isSurfaceOfRevolutionAround_iff]
  refine ⟨by simp [PiLp.norm_single], fun ψ x hx ↦ ?_⟩
  rw [CyclicFoliation.surface_eq_iUnion_circleSlice, Set.mem_iUnion₂] at hx ⊢
  rcases hx with ⟨s, hs, hxs⟩
  refine ⟨s, hs, ?_⟩
  rw [F.circleSlice_eq_inter_sphere hs, circlePlane_eq_of_hasHorizontalPlanes F hhoriz hs] at hxs ⊢
  let y := rotateAroundAxis p₀ (EuclideanSpace.single 2 1) ψ x
  have hy0 : y 0 - cx s₀ = Real.cos ψ * (x 0 - cx s₀) - Real.sin ψ * (x 1 - cy s₀) := by
    simp [y, rotateAroundAxis_def, p₀, EuclideanSpace.inner_single_right, cross_apply,
      Matrix.vecHead, Matrix.vecTail]
    ring
  have hy1 : y 1 - cy s₀ = Real.sin ψ * (x 0 - cx s₀) + Real.cos ψ * (x 1 - cy s₀) := by
    simp [y, rotateAroundAxis_def, p₀, EuclideanSpace.inner_single_right, cross_apply,
      Matrix.vecHead, Matrix.vecTail]
    ring
  have hy2 : y 2 = x 2 := by
    simp [y, rotateAroundAxis_def, p₀, EuclideanSpace.inner_single_right, cross_apply]
  refine ⟨by change y 2 = F.center s 2; rw [hy2]; exact hxs.1,
    (sq_eq_sq₀ (norm_nonneg _) (F.radius_pos s hs).le).mp ?_⟩
  have hns : ‖x - F.center s‖ ^ 2 = F.radius s ^ 2 := by rw [hxs.2]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hns ⊢
  simp only [PiLp.sub_apply] at hns ⊢
  change (y 0 - cx s) ^ 2 + (y 1 - cy s) ^ 2 + (y 2 - F.center s 2) ^ 2 = F.radius s ^ 2
  rw [hcx_const s hs, hcy_const s hs, hy0, hy1, hy2]
  have hns' :
      (x 0 - cx s₀) ^ 2 + (x 1 - cy s₀) ^ 2 + (x 2 - F.center s 2) ^ 2 = F.radius s ^ 2 := by
    simpa [cx, cy, hcx_const s hs, hcy_const s hs] using hns
  linear_combination hns' +
    ((x 0 - cx s₀) ^ 2 + (x 1 - cy s₀) ^ 2) * Real.cos_sq_add_sin_sq ψ

private lemma deriv_center_two_ne_zero_of_horizontal_distinct_camc_zero (F : CyclicFoliation)
    (hhoriz : F.HasHorizontalPlanes) (hdist : F.HasDistinctPlanes)
    (hcamc : F.IsDirichletCAMC 0) :
    ∀ s ∈ F.domain, deriv (fun t ↦ F.center t 2) s ≠ 0 := by
  let cx : ℝ → ℝ := fun t ↦ F.center t 0
  let cy : ℝ → ℝ := fun t ↦ F.center t 1
  let z : ℝ → ℝ := fun t ↦ F.center t 2
  have hcx_sm : ContDiffOn ℝ ⊤ cx F.domain :=
    (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn F.smooth_center
  have hcy_sm : ContDiffOn ℝ ⊤ cy F.domain :=
    (EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn F.smooth_center
  have hz_sm : ContDiffOn ℝ ⊤ z F.domain :=
    (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn F.smooth_center
  have hcx'_cont : ContinuousOn (deriv cx) F.domain :=
    (hcx_sm.deriv_of_isOpen (m := 1) F.isOpen_domain (by simp)).continuousOn
  have hcy'_cont : ContinuousOn (deriv cy) F.domain :=
    (hcy_sm.deriv_of_isOpen (m := 1) F.isOpen_domain (by simp)).continuousOn
  have hz'_cont : ContinuousOn (deriv z) F.domain :=
    (hz_sm.deriv_of_isOpen (m := 1) F.isOpen_domain (by simp)).continuousOn
  have hr'_cont : ContinuousOn (deriv F.radius) F.domain :=
    (F.smooth_radius.deriv_of_isOpen (m := 1) F.isOpen_domain (by simp)).continuousOn
  intro s₀ hs₀ hdz₀
  rcases F.exists_deriv_inner_center_ne_zero hhoriz.hasParallelPlanes hdist hs₀ with
    ⟨s₁, hs₁, hdz_inner⟩
  have hdz₁ : deriv z s₁ ≠ 0 := by
    rw [CyclicFoliation.hasHorizontalPlanes_iff] at hhoriz
    rcases hhoriz with hpos | hneg
    · have hfn : (fun t ↦ inner ℝ (F.planeNormal s₀) (F.center t)) = z := by
        funext t; rw [hpos s₀ hs₀, EuclideanSpace.inner_single_left]; simp [z]
      rwa [hfn] at hdz_inner
    · have hfn : (fun t ↦ inner ℝ (F.planeNormal s₀) (F.center t)) = fun t ↦ -(z t) := by
        funext t; rw [hneg s₀ hs₀, inner_neg_left, EuclideanSpace.inner_single_left]; simp [z]
      rw [hfn, deriv.fun_neg, neg_ne_zero] at hdz_inner
      exact hdz_inner
  have hne : s₁ ≠ s₀ := fun h ↦ hdz₁ (h ▸ hdz₀)
  have hex : ∃ (β : ℝ) (J : Set ℝ) (l : Filter ℝ),
      β ∈ F.domain ∧ deriv z β = 0 ∧ J ⊆ F.domain ∧ IsOpen J ∧ J.Nonempty ∧
        IsPreconnected J ∧ (∀ t ∈ J, deriv z t ≠ 0) ∧ l.NeBot ∧ l ≤ 𝓝 β ∧ ∀ᶠ t in l, t ∈ J := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hIcc : Set.Icc s₁ s₀ ⊆ F.domain :=
        F.isPreconnected_domain.convex.ordConnected.out hs₁ hs₀
      let S : Set ℝ := Set.Icc s₁ s₀ ∩ {t | deriv z t = 0}
      have hS_ne : S.Nonempty := ⟨s₀, ⟨hlt.le, le_rfl⟩, hdz₀⟩
      have hS_cl : IsClosed S :=
        (hz'_cont.mono hIcc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hS_bdd : BddBelow S := ⟨s₁, fun _ ht ↦ ht.1.1⟩
      let β := sInf S
      have hβS : β ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
      have hβ_lt : s₁ < β := lt_of_le_of_ne hβS.1.1 fun h ↦ hdz₁ (h ▸ hβS.2)
      refine ⟨β, Set.Ioo s₁ β, 𝓝[<] β, hIcc hβS.1, hβS.2,
        fun t ht ↦ hIcc ⟨ht.1.le, ht.2.le.trans hβS.1.2⟩, isOpen_Ioo,
        Set.nonempty_Ioo.mpr hβ_lt, isPreconnected_Ioo, ?_,
        nhdsWithin_Iio_neBot le_rfl, nhdsWithin_le_nhds,
        Ioo_mem_nhdsLT hβ_lt⟩
      intro t ht hdz_t
      have htS : t ∈ S := ⟨⟨ht.1.le, ht.2.le.trans hβS.1.2⟩, hdz_t⟩
      exact not_lt_of_ge (csInf_le hS_bdd htS) ht.2
    · have hIcc : Set.Icc s₀ s₁ ⊆ F.domain :=
        F.isPreconnected_domain.convex.ordConnected.out hs₀ hs₁
      let S : Set ℝ := Set.Icc s₀ s₁ ∩ {t | deriv z t = 0}
      have hS_ne : S.Nonempty := ⟨s₀, ⟨le_rfl, hgt.le⟩, hdz₀⟩
      have hS_cl : IsClosed S :=
        (hz'_cont.mono hIcc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hS_bdd : BddAbove S := ⟨s₁, fun _ ht ↦ ht.1.2⟩
      let β := sSup S
      have hβS : β ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
      have hβ_lt : β < s₁ := lt_of_le_of_ne hβS.1.2 fun h ↦ hdz₁ (h.symm ▸ hβS.2)
      refine ⟨β, Set.Ioo β s₁, 𝓝[>] β, hIcc hβS.1, hβS.2,
        fun t ht ↦ hIcc ⟨hβS.1.1.trans ht.1.le, ht.2.le⟩, isOpen_Ioo,
        Set.nonempty_Ioo.mpr hβ_lt, isPreconnected_Ioo, ?_,
        nhdsWithin_Ioi_neBot le_rfl, nhdsWithin_le_nhds,
        Ioo_mem_nhdsGT hβ_lt⟩
      intro t ht hdz_t
      have htS : t ∈ S := ⟨⟨hβS.1.1.trans ht.1.le, ht.2.le⟩, hdz_t⟩
      exact not_lt_of_ge (le_csSup hS_bdd htS) ht.1
  rcases hex with ⟨β, J, l, hβ, hdzβ, hJ_sub, hJ_open, hJ_ne, hJ_conn, hJ_dz, hl_ne, hl_le, hl_J⟩
  let FJ := restrictFoliation F J hJ_sub hJ_open hJ_ne hJ_conn
  have hFJ_horiz := restrictFoliation_hasHorizontalPlanes hJ_sub hJ_open hJ_ne hJ_conn hhoriz
  have hFJ_camc := restrictFoliation_isDirichletCAMC hJ_sub hJ_open hJ_ne hJ_conn hcamc
  rcases horiz_reparam_coords_eq FJ hFJ_horiz hJ_dz with
    ⟨I, a, b, r, hopen, hnonempty, hconn, ha, hb, hr, hr_pos, hcoords, hiff⟩
  have hH_camc := (hiff 0).mp hFJ_camc
  rw [CyclicFoliation.isDirichletCAMC_iff] at hH_camc
  simp only [horizCircleFoliation_domain, horizCircleFoliation_param] at hH_camc
  have hode := horizCircleParam_ode_of_camc_zero hopen (ha.of_le (by simp)) (hb.of_le (by simp))
    (hr.of_le (by simp)) hr_pos
    (fun u hu ↦ let ⟨θ, hν⟩ := hH_camc.1 u hu
      ⟨θ, (unitNormal_horizCircleParam_two_ne_zero_iff
        ((ha.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp))
        ((hb.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp))
        ((hr.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp))
        (hr_pos u hu) θ).mp hν⟩)
    (fun u hu θ hq ↦ hH_camc.2 u hu θ
      ((unitNormal_horizCircleParam_two_ne_zero_iff
        ((ha.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp))
        ((hb.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp))
        ((hr.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp))
        (hr_pos u hu) θ).mpr hq))
  have hfi : ∃ P Q A B : ℝ, ∀ u ∈ I,
      deriv a u = P * r u ^ 2 ∧ deriv b u = Q * r u ^ 2 ∧
        deriv r u ^ 2 = r u ^ 2 * (A * r u ^ 2 + B) := by
    by_cases hrot : ∀ u ∈ I, deriv a u = 0 ∧ deriv b u = 0
    · rcases hnonempty with ⟨u₀, hu₀⟩
      let k := deriv r u₀ / r u₀
      have hr'_eq : ∀ u ∈ I, deriv r u = k * r u := fun u hu ↦ by
        have hconst : deriv r u / r u = k :=
          hopen.is_const_of_deriv_eq_zero hconn
            (((hr.deriv_of_isOpen (m := 1) hopen (by simp)).differentiableOn (by simp)).fun_div
              (hr.differentiableOn (by simp)) fun t ht ↦ (hr_pos t ht).ne')
            (fun t ht ↦ by
              have hrt := hr.contDiffAt (hopen.mem_nhds ht)
              have hr_d : DifferentiableAt ℝ r t := hrt.differentiableAt (by simp)
              have hr'_d : DifferentiableAt ℝ (deriv r) t :=
                (hrt.derivWithin (m := 1) (by simp)).differentiableAt (by simp)
              have hq := hr'_d.hasDerivAt.fun_div hr_d.hasDerivAt (hr_pos t ht).ne'
              have h3 := (hode t ht).2.2
              rw [(hrot t ht).1, (hrot t ht).2] at h3
              rw [hq.deriv,
                show deriv (deriv r) t * r t - deriv r t * deriv r t = 0 by linear_combination -h3,
                zero_div]
              rfl)
            hu hu₀
        exact (div_eq_iff (hr_pos u hu).ne').mp hconst
      refine ⟨0, 0, 0, k ^ 2, fun u hu ↦ ⟨by rw [(hrot u hu).1]; ring,
        by rw [(hrot u hu).2]; ring, by rw [hr'_eq u hu]; ring⟩⟩
    · push Not at hrot
      have hnonrot : ∃ u ∈ I, deriv a u ≠ 0 ∨ deriv b u ≠ 0 := by
        rcases hrot with ⟨u, hu, h⟩
        exact if ha0 : deriv a u = 0 then ⟨u, hu, Or.inr (h ha0)⟩ else ⟨u, hu, Or.inl ha0⟩
      rcases horizCircleParam_nonrotational_first_integral hopen hnonempty hconn
        (ha.of_le (by simp)) (hb.of_le (by simp)) (hr.of_le (by simp)) hr_pos hode hnonrot with
        ⟨lam, mu, c₁, _, hfi_u⟩
      refine ⟨lam, mu, lam ^ 2 + mu ^ 2, c₁, fun u hu ↦ ?_⟩
      rcases hfi_u u hu with ⟨ha', hb', hr'⟩
      have hru := (hr_pos u hu).ne'
      refine ⟨ha', hb', ?_⟩
      rw [div_pow] at hr'
      have hmul := congrArg (· * r u ^ 2) hr'
      rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hru)] at hmul
      linarith
  rcases hfi with ⟨P, Q, A, B, hfi_u⟩
  have hchain : ∀ t ∈ J,
      deriv cx t = P * F.radius t ^ 2 * deriv z t ∧
      deriv cy t = Q * F.radius t ^ 2 * deriv z t ∧
      deriv F.radius t ^ 2 =
        F.radius t ^ 2 * (A * F.radius t ^ 2 + B) * deriv z t ^ 2 := by
    intro t ht
    have hztI : z t ∈ I := (hcoords t ht).1
    have hcx_ev : cx =ᶠ[𝓝 t] fun s ↦ a (z s) :=
      Filter.eventuallyEq_of_mem (hJ_open.mem_nhds ht) fun s hs ↦ (hcoords s hs).2.1.symm
    have hcy_ev : cy =ᶠ[𝓝 t] fun s ↦ b (z s) :=
      Filter.eventuallyEq_of_mem (hJ_open.mem_nhds ht) fun s hs ↦ (hcoords s hs).2.2.1.symm
    have hr_ev : F.radius =ᶠ[𝓝 t] fun s ↦ r (z s) :=
      Filter.eventuallyEq_of_mem (hJ_open.mem_nhds ht) fun s hs ↦ (hcoords s hs).2.2.2.symm
    have ha_d := (ha.contDiffAt (hopen.mem_nhds hztI)).differentiableAt (by simp)
    have hb_d := (hb.contDiffAt (hopen.mem_nhds hztI)).differentiableAt (by simp)
    have hr_d := (hr.contDiffAt (hopen.mem_nhds hztI)).differentiableAt (by simp)
    have hz_d :=
      (hz_sm.contDiffAt (F.isOpen_domain.mem_nhds (hJ_sub ht))).differentiableAt (by simp)
    rcases hfi_u (z t) hztI with ⟨ha', hb', hr'⟩
    have hr_val : r (z t) = F.radius t := (hcoords t ht).2.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [hcx_ev.deriv_eq, show (fun s ↦ a (z s)) = a ∘ z from rfl, deriv_comp t ha_d hz_d,
        ha', hr_val]
    · rw [hcy_ev.deriv_eq, show (fun s ↦ b (z s)) = b ∘ z from rfl, deriv_comp t hb_d hz_d,
        hb', hr_val]
    · rw [hr_ev.deriv_eq, show (fun s ↦ r (z s)) = r ∘ z from rfl, deriv_comp t hr_d hz_d,
        mul_pow, hr', hr_val]
  have hcx'_t : Tendsto (deriv cx) l (𝓝 (deriv cx β)) :=
    (hcx'_cont.continuousAt (F.isOpen_domain.mem_nhds hβ)).tendsto.mono_left hl_le
  have hcy'_t : Tendsto (deriv cy) l (𝓝 (deriv cy β)) :=
    (hcy'_cont.continuousAt (F.isOpen_domain.mem_nhds hβ)).tendsto.mono_left hl_le
  have hr'_t : Tendsto (deriv F.radius) l (𝓝 (deriv F.radius β)) :=
    (hr'_cont.continuousAt (F.isOpen_domain.mem_nhds hβ)).tendsto.mono_left hl_le
  have hR_t : Tendsto F.radius l (𝓝 (F.radius β)) :=
    (F.smooth_radius.continuousOn.continuousAt (F.isOpen_domain.mem_nhds hβ)).tendsto.mono_left
      hl_le
  have hdz_t : Tendsto (deriv z) l (𝓝 0) := by
    rw [← hdzβ]
    exact (hz'_cont.continuousAt (F.isOpen_domain.mem_nhds hβ)).tendsto.mono_left hl_le
  have hcx'β : deriv cx β = 0 := by
    have h0 : Tendsto (fun t ↦ P * F.radius t ^ 2 * deriv z t) l (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul (hR_t.pow 2)).mul hdz_t)
    exact tendsto_nhds_unique hcx'_t (h0.congr' (hl_J.mono fun t ht ↦ (hchain t ht).1.symm))
  have hcy'β : deriv cy β = 0 := by
    have h0 : Tendsto (fun t ↦ Q * F.radius t ^ 2 * deriv z t) l (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul (hR_t.pow 2)).mul hdz_t)
    exact tendsto_nhds_unique hcy'_t (h0.congr' (hl_J.mono fun t ht ↦ (hchain t ht).2.1.symm))
  have hr'β : deriv F.radius β = 0 := by
    have h0 : Tendsto (fun t ↦ F.radius t ^ 2 * (A * F.radius t ^ 2 + B) * deriv z t ^ 2) l
        (𝓝 0) := by
      simpa using (((hR_t.pow 2).mul ((tendsto_const_nhds.mul (hR_t.pow 2)).add
        tendsto_const_nhds)).mul (hdz_t.pow 2))
    have hsq0 : deriv F.radius β ^ 2 = 0 :=
      tendsto_nhds_unique (hr'_t.pow 2) (h0.congr' (hl_J.mono fun t ht ↦ (hchain t ht).2.2.symm))
    exact sq_eq_zero_iff.mp hsq0
  have hc_d : DifferentiableAt ℝ F.center β :=
    (F.smooth_center.contDiffAt (F.isOpen_domain.mem_nhds hβ)).differentiableAt (by simp)
  have hf1_d : DifferentiableAt ℝ F.frame1 β :=
    (F.smooth_frame1.contDiffAt (F.isOpen_domain.mem_nhds hβ)).differentiableAt (by simp)
  have hf2_d : DifferentiableAt ℝ F.frame2 β :=
    (F.smooth_frame2.contDiffAt (F.isOpen_domain.mem_nhds hβ)).differentiableAt (by simp)
  have hr_d : DifferentiableAt ℝ F.radius β :=
    (F.smooth_radius.contDiffAt (F.isOpen_domain.mem_nhds hβ)).differentiableAt (by simp)
  have hc'β : deriv F.center β = 0 := by
    ext k
    have hk : (deriv F.center β) k = deriv (fun t ↦ F.center t k) β := by
      have hproj := ((EuclideanSpace.proj k : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt β
        hc_d.hasDerivAt).deriv
      exact hproj.symm
    rw [hk, PiLp.zero_apply]
    fin_cases k
    · exact hcx'β
    · exact hcy'β
    · exact hdzβ
  have hf_z : ∀ s ∈ F.domain, F.frame1 s 2 = 0 ∧ F.frame2 s 2 = 0 := fun s hs ↦ by
    have h1 : inner ℝ (F.frame1 s) (F.planeNormal s) = 0 := by
      rw [CyclicFoliation.planeNormal_def]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have h2 : inner ℝ (F.frame2 s) (F.planeNormal s) = 0 := by
      rw [CyclicFoliation.planeNormal_def]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [CyclicFoliation.hasHorizontalPlanes_iff] at hhoriz
    rcases hhoriz with hpos | hneg
    · rw [hpos s hs, EuclideanSpace.inner_single_right] at h1 h2
      exact ⟨by simpa using h1, by simpa using h2⟩
    · rw [hneg s hs, inner_neg_right, EuclideanSpace.inner_single_right] at h1 h2
      simp only [one_mul, RCLike.conj_to_real, neg_eq_zero] at h1 h2
      exact ⟨h1, h2⟩
  have hf1'_z : (deriv F.frame1 β) 2 = 0 := by
    have hproj := ((EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt β
      hf1_d.hasDerivAt).deriv
    have hev : (fun t ↦ F.frame1 t 2) =ᶠ[𝓝 β] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (F.isOpen_domain.mem_nhds hβ) fun t ht ↦ (hf_z t ht).1
    have h0 : deriv (fun t ↦ F.frame1 t 2) β = 0 := by rw [hev.deriv_eq, deriv_const]
    exact hproj.symm.trans h0
  have hf1'_orth : inner ℝ (deriv F.frame1 β) (F.frame1 β) = 0 := by
    have hev : (fun t ↦ inner ℝ (F.frame1 t) (F.frame1 t)) =ᶠ[𝓝 β] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (F.isOpen_domain.mem_nhds hβ) fun t ht ↦ by
        rw [real_inner_self_eq_norm_sq, F.norm_frame1 t ht, one_pow]
    have hd := (hf1_d.hasDerivAt.inner ℝ hf1_d.hasDerivAt).deriv
    rw [hev.deriv_eq, deriv_const] at hd
    rw [real_inner_comm (deriv F.frame1 β) (F.frame1 β)] at hd
    linarith
  have hf1'_col : deriv F.frame1 β =
      inner ℝ (deriv F.frame1 β) (F.frame2 β) • F.frame2 β := by
    have h1 := F.norm_frame1 β hβ
    have h2 := F.norm_frame2 β hβ
    have h12 := F.inner_frame1_frame2 β hβ
    have hf1z := (hf_z β hβ).1
    have hf2z := (hf_z β hβ).2
    have h1sq : F.frame1 β 0 ^ 2 + F.frame1 β 1 ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq (F.frame1 β)
      rw [h1, one_pow, Fin.sum_univ_three, hf1z] at h; linarith
    have h2sq : F.frame2 β 0 ^ 2 + F.frame2 β 1 ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq (F.frame2 β)
      rw [h2, one_pow, Fin.sum_univ_three, hf2z] at h; linarith
    have h12' : F.frame1 β 0 * F.frame2 β 0 + F.frame1 β 1 * F.frame2 β 1 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h12
      simp only [RCLike.inner_apply, conj_trivial, hf1z, hf2z, mul_zero, add_zero] at h12
      linarith
    have hv1 : deriv F.frame1 β 0 * F.frame1 β 0 + deriv F.frame1 β 1 * F.frame1 β 1 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three] at hf1'_orth
      simp only [RCLike.inner_apply, conj_trivial, hf1'_z, hf1z, mul_zero, add_zero] at hf1'_orth
      linarith
    have hv2 : inner ℝ (deriv F.frame1 β) (F.frame2 β) =
        deriv F.frame1 β 0 * F.frame2 β 0 + deriv F.frame1 β 1 * F.frame2 β 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, hf1'_z, hf2z, mul_zero, add_zero]; ring
    have hcross : (F.frame1 β 0 * F.frame2 β 1 - F.frame1 β 1 * F.frame2 β 0) ^ 2 = 1 := by
      nlinarith [h1sq, h2sq, h12']
    have hf2_rel :
        (F.frame2 β 0 = -F.frame1 β 1 ∧ F.frame2 β 1 = F.frame1 β 0) ∨
        (F.frame2 β 0 = F.frame1 β 1 ∧ F.frame2 β 1 = -F.frame1 β 0) := by
      rcases sq_eq_one_iff.mp hcross with hpos | hneg
      · left
        refine ⟨?_, ?_⟩
        · linear_combination -F.frame2 β 0 * h1sq - F.frame1 β 1 * hpos + F.frame1 β 0 * h12'
        · linear_combination -F.frame2 β 1 * h1sq + F.frame1 β 0 * hpos + F.frame1 β 1 * h12'
      · right
        refine ⟨?_, ?_⟩
        · linear_combination -F.frame2 β 0 * h1sq - F.frame1 β 1 * hneg + F.frame1 β 0 * h12'
        · linear_combination -F.frame2 β 1 * h1sq + F.frame1 β 0 * hneg + F.frame1 β 1 * h12'
    ext k; fin_cases k
    · change deriv F.frame1 β 0 = inner ℝ (deriv F.frame1 β) (F.frame2 β) * F.frame2 β 0
      rw [hv2]
      rcases hf2_rel with ⟨h20, h21⟩ | ⟨h20, h21⟩
      · rw [h20, h21]; linear_combination -deriv F.frame1 β 0 * h1sq + F.frame1 β 0 * hv1
      · rw [h20, h21]; linear_combination -deriv F.frame1 β 0 * h1sq + F.frame1 β 0 * hv1
    · change deriv F.frame1 β 1 = inner ℝ (deriv F.frame1 β) (F.frame2 β) * F.frame2 β 1
      rw [hv2]
      rcases hf2_rel with ⟨h20, h21⟩ | ⟨h20, h21⟩
      · rw [h20, h21]; linear_combination -deriv F.frame1 β 1 * h1sq + F.frame1 β 1 * hv1
      · rw [h20, h21]; linear_combination -deriv F.frame1 β 1 * h1sq + F.frame1 β 1 * hv1
    · simp [hf1'_z, hf2z]
  let c_col : ℝ := inner ℝ (deriv F.frame1 β) (F.frame2 β)
  have hT0 : paramTangent (circleParam F.center F.frame1 F.frame2 F.radius) (toLp 2 ![β, 0]) 0 =
      c_col •
        paramTangent (circleParam F.center F.frame1 F.frame2 F.radius) (toLp 2 ![β, 0]) 1 := by
    rw [paramTangent_circleParam_zero hc_d hf1_d hf2_d hr_d 0,
      paramTangent_circleParam_one hc_d hf1_d hf2_d hr_d 0,
      hc'β, hr'β, hf1'_col]
    simp [c_col, smul_smul, mul_comm]
  have hnc0 :
      normalCross (circleParam F.center F.frame1 F.frame2 F.radius) (toLp 2 ![β, 0]) = 0 := by
    rw [normalCross_def, hT0, ofLp_smul, map_smul, LinearMap.smul_apply, cross_self, smul_zero]
    rfl
  exact F.regular β hβ 0 hnc0

/-- **Theorem `\ref{T1}` (complete horizontal-plane classification).** Let `F : CyclicFoliation` be
a Dirichlet CAMC surface with constant `Λ`, foliated by circles contained in horizontal planes.
1. If `Λ ≠ 0`, `F.surface` is a surface of revolution about a vertical axis.
2. If `Λ = 0`, `F.surface` lies in a horizontal plane `z = z₀`, or is a logarithmic surface of
   revolution about a vertical axis, or is an embedded non-rotational Riemann-type minimal surface
   (Types I, II, III up to translation and the `ε ∈ {1, -1}` vertical reflection branch of
   Erratum 2) symmetric across a vertical plane containing its curve of centers. -/
theorem theorem_T1 (F : CyclicFoliation) (hhoriz : F.HasHorizontalPlanes)
    {Λ : ℝ} (hcamc : F.IsDirichletCAMC Λ) :
    (Λ ≠ 0 → ∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround F.surface p₀ (EuclideanSpace.single 2 1)) ∧
    (Λ = 0 →
      (∃ z₀ : ℝ, F.surface ⊆ {x : ℝ³ | x 2 = z₀}) ∨
      ((∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround F.surface p₀ (EuclideanSpace.single 2 1)) ∧
        ∃ c d a₀ b₀ : ℝ, c ≠ 0 ∧ ∀ x ∈ F.surface,
          x 2 = c * Real.log (Real.sqrt ((x 0 - a₀) ^ 2 + (x 1 - b₀) ^ 2)) + d) ∨
      ∃ (I : Set ℝ) (a b r : ℝ → ℝ),
        IsOpen I ∧ I.Nonempty ∧ IsPreconnected I ∧ (∀ s ∈ I, 0 < r s) ∧
        F.surface = horizCircleParam a b r '' {p : ℝ² | p 0 ∈ I} ∧
        IsNonrotationalMinimalProfileOn I a b r ∧
        Set.InjOn (horizCircleParam a b r) {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ Set.Ico 0 (2 * Real.pi)} ∧
        ∃ p₀ n : ℝ³, ‖n‖ = 1 ∧ n 2 = 0 ∧
          (∀ s ∈ I, inner ℝ (toLp 2 ![a s, b s, s] - p₀) n = 0) ∧
          (∀ x ∈ F.surface, reflectAcrossPlane p₀ n x ∈ F.surface)) := by
  refine ⟨fun hΛ ↦ isSurfaceOfRevolutionAround_of_horizontal_camc_ne_zero F hhoriz hcamc hΛ,
    fun hΛ0 ↦ ?_⟩
  subst hΛ0
  by_cases hdist : F.HasDistinctPlanes
  · have hz := deriv_center_two_ne_zero_of_horizontal_distinct_camc_zero F hhoriz hdist hcamc
    exact Or.inr ((cyclicFoliation_horizontal_theorem_T1 F hhoriz hz hcamc).2 rfl)
  · exact Or.inl (theorem_T1_planar F hhoriz hdist hcamc).2

/-- **Theorem `\ref{T2}` (repaired with `HasDistinctPlanes`, Erratum 1).** Every smooth regular
cyclic anisotropic minimal surface (`Λ = 0`) of the Dirichlet energy whose foliation planes do not
all coincide (`HasDistinctPlanes`) has all foliation planes parallel to the `xy`-plane
(`HasHorizontalPlanes`). -/
theorem theorem_T2 (F : CyclicFoliation) (hdist : F.HasDistinctPlanes)
    (hcamc : F.IsDirichletCAMC 0) : F.HasHorizontalPlanes :=
  F.hasHorizontalPlanes_of_hasParallelPlanes_of_camc_zero
    (F.hasParallelPlanes_of_isDirichletCAMC 0 hcamc) hdist hcamc

/-- **Corollary `\ref{cor0}` (global classification of cyclic anisotropic minimal surfaces).**
Any smooth regular cyclic anisotropic minimal surface (`Λ = 0`) with distinct planes (`Erratum 1`)
is either a logarithmic surface of revolution about a vertical axis or a non-rotational
Riemann-type surface of Theorem `\ref{T1}`(2). -/
theorem corollary_cor0 (F : CyclicFoliation) (hdist : F.HasDistinctPlanes)
    (hcamc : F.IsDirichletCAMC 0) :
    ((∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround F.surface p₀ (EuclideanSpace.single 2 1)) ∧
      ∃ c d a₀ b₀ : ℝ, c ≠ 0 ∧ ∀ x ∈ F.surface,
        x 2 = c * Real.log (Real.sqrt ((x 0 - a₀) ^ 2 + (x 1 - b₀) ^ 2)) + d) ∨
    ∃ (I : Set ℝ) (a b r : ℝ → ℝ),
      IsOpen I ∧ I.Nonempty ∧ IsPreconnected I ∧ (∀ s ∈ I, 0 < r s) ∧
      F.surface = horizCircleParam a b r '' {p : ℝ² | p 0 ∈ I} ∧
      IsNonrotationalMinimalProfileOn I a b r ∧
      Set.InjOn (horizCircleParam a b r) {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ Set.Ico 0 (2 * Real.pi)} ∧
      ∃ p₀ n : ℝ³, ‖n‖ = 1 ∧ n 2 = 0 ∧
        (∀ s ∈ I, inner ℝ (toLp 2 ![a s, b s, s] - p₀) n = 0) ∧
        (∀ x ∈ F.surface, reflectAcrossPlane p₀ n x ∈ F.surface) :=
  have hhoriz : F.HasHorizontalPlanes := theorem_T2 F hdist hcamc
  have hz := deriv_center_two_ne_zero_of_horizontal_distinct_camc_zero F hhoriz hdist hcamc
  (cyclicFoliation_horizontal_theorem_T1 F hhoriz hz hcamc).2 rfl

/-- **Theorem `\ref{T3}` (and Remark on vertical planes for `Λ ≠ 0`).** Let `F : CyclicFoliation`
be a Dirichlet CAMC surface with `Λ ≠ 0`. Then:
1. All foliation planes are parallel (`F.HasParallelPlanes`).
2. None of the foliation planes is vertical (`inner ℝ (F.planeNormal s) e₂ ≠ 0`).
3. If the foliation planes are horizontal, `F.surface` is a surface of revolution about a vertical
   axis. -/
theorem theorem_T3 (F : CyclicFoliation) {Λ : ℝ} (hcamc : F.IsDirichletCAMC Λ) (hΛ : Λ ≠ 0) :
    F.HasParallelPlanes ∧
    (∀ s ∈ F.domain, inner ℝ (F.planeNormal s) (EuclideanSpace.single 2 1) ≠ 0) ∧
    (F.HasHorizontalPlanes →
      ∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround F.surface p₀ (EuclideanSpace.single 2 1)) := by
  have hpar := F.hasParallelPlanes_of_isDirichletCAMC Λ hcamc
  exact ⟨hpar,
    F.planeNormal_two_ne_zero_of_hasParallelPlanes_of_camc_ne_zero hpar hcamc hΛ,
    fun hhoriz ↦ (theorem_T1 F hhoriz hcamc).1 hΛ⟩

/-- **Theorem `\ref{ROT1}` (repaired with `Λ ≠ 0 ∨ HasDistinctPlanes`, Erratum 1).** Every smooth
Dirichlet CAMC surface of revolution `R : RevolutionFoliation` that either has `Λ ≠ 0` or is
non-planar (`R.toCyclicFoliation.HasDistinctPlanes`) has rotation axis parallel to the `z`-axis. -/
theorem theorem_ROT1 (R : RevolutionFoliation) {Λ : ℝ}
    (hcamc : R.toCyclicFoliation.IsDirichletCAMC Λ)
    (hnd : Λ ≠ 0 ∨ R.toCyclicFoliation.HasDistinctPlanes) :
    IsAxisParallelToZ R.axisDir := by
  by_cases hΛ : Λ = 0
  · subst hΛ
    have hdist : R.toCyclicFoliation.HasDistinctPlanes := hnd.resolve_left (by simp)
    have hhoriz : R.toCyclicFoliation.HasHorizontalPlanes := theorem_T2 _ hdist hcamc
    rcases R.nonempty_domain with ⟨s₀, hs₀⟩
    have hs₀' : s₀ ∈ R.toCyclicFoliation.domain := by
      rw [RevolutionFoliation.toCyclicFoliation_domain]; exact hs₀
    rw [CyclicFoliation.hasHorizontalPlanes_iff] at hhoriz
    rw [isAxisParallelToZ_iff]
    rcases hhoriz with hpos | hneg
    · exact Or.inl (by simpa using hpos s₀ hs₀')
    · exact Or.inr (by simpa using hneg s₀ hs₀')
  · exact R.isAxisParallelToZ_of_isDirichletCAMC_ne_zero hcamc hΛ

/-! ### 3. Erratum 1 Counterexamples (Oblique Punctured Plane `z = x`) -/

/-- **Erratum 1 counterexample to literal Theorem `\ref{T2}`.** `obliquePlaneFoliation` is a smooth
regular `CyclicFoliation` with `IsDirichletCAMC 0` whose planes are NOT horizontal (they all
coincide with the tilted plane `z = x`). -/
theorem erratum_T2_obliquePlane_counterexample :
    obliquePlaneFoliation.toCyclicFoliation.IsDirichletCAMC 0 ∧
    ¬ obliquePlaneFoliation.toCyclicFoliation.HasHorizontalPlanes ∧
    ¬ obliquePlaneFoliation.toCyclicFoliation.HasDistinctPlanes :=
  ⟨isDirichletCAMC_obliquePlaneFoliation, not_hasHorizontalPlanes_obliquePlaneFoliation,
    fun hdist ↦ not_hasHorizontalPlanes_obliquePlaneFoliation
      (theorem_T2 _ hdist isDirichletCAMC_obliquePlaneFoliation)⟩

/-- **Erratum 1 counterexample to literal Theorem `\ref{ROT1}` at `Λ = 0`.** `obliquePlaneFoliation`
is a smooth `RevolutionFoliation` with `IsDirichletCAMC 0` whose rotation axis `[-1/√2, 0, 1/√2]`
is NOT parallel to the `z`-axis. -/
theorem erratum_ROT1_obliquePlane_counterexample :
    obliquePlaneFoliation.toCyclicFoliation.IsDirichletCAMC 0 ∧
    ¬ IsAxisParallelToZ obliquePlaneFoliation.axisDir :=
  ⟨isDirichletCAMC_obliquePlaneFoliation, not_isAxisParallelToZ_obliquePlaneFoliation⟩

/-! ### 4. Joint Non-Vacuity Witnesses (`typeIIIReflectedFoliation` and Wulff Paraboloid) -/

/-- **Wulff paraboloid revolution foliation (`z = x² + y²`, `z > 0`).** Foliates the punctured
paraboloid `z = x² + y²` (`s > 0`, `r(s) = √s`, `h(s) = s`) around the `z`-axis; it has constant
Dirichlet anisotropic mean curvature `Λ = 8 ≠ 0`. -/
def wulffParaboloidRevFoliation : RevolutionFoliation where
  domain := Set.Ioi 0
  axisPoint := 0
  frame1 := EuclideanSpace.single 0 1
  frame2 := EuclideanSpace.single 1 1
  height s := s
  radius s := Real.sqrt s
  isOpen_domain := isOpen_Ioi
  nonempty_domain := ⟨1, zero_lt_one⟩
  isPreconnected_domain := isPreconnected_Ioi
  smooth_height := contDiffOn_id
  smooth_radius := contDiffOn_id.sqrt fun _ hs ↦ ne_of_gt hs
  norm_frame1 := by simp [PiLp.norm_single]
  norm_frame2 := by simp [PiLp.norm_single]
  inner_frame1_frame2 := by simp [EuclideanSpace.inner_single_left]
  radius_pos _ hs := Real.sqrt_pos.mpr hs
  deriv_ne_zero _ _ := Or.inr (by simp)

private lemma wulffParaboloidRevFoliation_axisDir :
    wulffParaboloidRevFoliation.axisDir = EuclideanSpace.single 2 1 := by
  ext k; fin_cases k <;>
    simp [RevolutionFoliation.axisDir_def, wulffParaboloidRevFoliation, cross_apply]

private lemma wulffParaboloidRevFoliation_param_eq :
    wulffParaboloidRevFoliation.toCyclicFoliation.param =
      horizCircleParam (fun _ ↦ 0) (fun _ ↦ 0) Real.sqrt := by
  funext p; ext k
  rw [CyclicFoliation.param_apply, RevolutionFoliation.toCyclicFoliation_center,
    RevolutionFoliation.toCyclicFoliation_frame1, RevolutionFoliation.toCyclicFoliation_frame2,
    RevolutionFoliation.toCyclicFoliation_radius, wulffParaboloidRevFoliation_axisDir]
  fin_cases k <;> simp [wulffParaboloidRevFoliation, horizCircleParam_apply_zero,
    horizCircleParam_apply_one, horizCircleParam_apply_two]

/-- The Wulff paraboloid revolution foliation has constant Dirichlet anisotropic mean curvature
`Λ = 8`. -/
theorem isDirichletCAMC_wulffParaboloidRevFoliation :
    wulffParaboloidRevFoliation.toCyclicFoliation.IsDirichletCAMC 8 := by
  have hsqrt_d1 : ∀ s : ℝ, 0 < s → HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := fun s hs ↦ by
    simpa [one_div] using Real.hasDerivAt_sqrt hs.ne'
  have hsqrt_d2 : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun t ↦ 1 / (2 * Real.sqrt t)) (-1 / (4 * s * Real.sqrt s)) s := fun s hs ↦ by
    have hsq := Real.sq_sqrt hs.le
    have hsp := Real.sqrt_pos.mpr hs
    refine ((hasDerivAt_const s (1 : ℝ)).fun_div ((hsqrt_d1 s hs).const_mul 2)
      (by positivity)).congr_deriv ?_
    field_simp [hs.ne', hsp.ne']; rw [hsq]; ring
  have hder : ∀ s : ℝ, 0 < s →
      deriv Real.sqrt s = 1 / (2 * Real.sqrt s) ∧
        deriv (deriv Real.sqrt) s = -1 / (4 * s * Real.sqrt s) := fun s hs ↦ by
    refine ⟨(hsqrt_d1 s hs).deriv, ?_⟩
    have hev : deriv Real.sqrt =ᶠ[𝓝 s] fun t ↦ 1 / (2 * Real.sqrt t) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦ (hsqrt_d1 t ht).deriv
    exact ((hsqrt_d2 s hs).congr_of_eventuallyEq hev).deriv
  rw [CyclicFoliation.isDirichletCAMC_iff]
  simp only [RevolutionFoliation.toCyclicFoliation_domain, wulffParaboloidRevFoliation_param_eq]
  refine ⟨fun s hs ↦ ?_, fun s hs θ hν ↦ ?_⟩
  · have hs_pos : 0 < s := hs
    have hsp := Real.sqrt_pos.mpr hs_pos
    have hrd := (hsqrt_d1 s hs_pos).differentiableAt
    have hnc := normalCross_horizCircleParam (a := fun _ ↦ 0) (b := fun _ ↦ 0)
      (differentiableAt_const 0) (differentiableAt_const 0) hrd 0
    have hnc_ne := normalCross_horizCircleParam_ne_zero (a := fun _ ↦ 0) (b := fun _ ↦ 0)
      (differentiableAt_const 0) (differentiableAt_const 0) hrd hsp.ne' 0
    refine ⟨0, ?_⟩
    rw [unitNormal_def, PiLp.smul_apply, smul_eq_mul, hnc]
    refine mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hnc ▸ hnc_ne))) ?_
    simp only [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Matrix.cons_val_succ, Matrix.cons_val_zero, deriv_const', zero_mul, add_zero,
      (hder s hs_pos).1]
    positivity
  · have hs_pos : 0 < s := hs
    have hsp := Real.sqrt_pos.mpr hs_pos
    have hsq := Real.sq_sqrt hs_pos.le
    have hr2 : ContDiffAt ℝ 2 Real.sqrt s := contDiffAt_id.sqrt hs_pos.ne'
    have hq : deriv Real.sqrt s + deriv (fun _ : ℝ ↦ (0 : ℝ)) s * Real.cos θ +
        deriv (fun _ : ℝ ↦ (0 : ℝ)) s * Real.sin θ ≠ 0 := by
      simp only [deriv_const', zero_mul, add_zero, (hder s hs_pos).1]; positivity
    have hiff := horizCircleParam_dirichletAnisotropicMeanCurvature_eq_iff (a := fun _ ↦ 0)
      (b := fun _ ↦ 0) (Λ := 8) contDiffAt_const contDiffAt_const hr2 hsp hq
    dsimp only at hiff; rw [hiff]
    have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := deriv_const s 0
    have hdd0 : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) s = 0 := by
      rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 0]
      exact deriv_const s 0
    rw [hd0, hdd0, (hder s hs_pos).1, (hder s hs_pos).2]
    field_simp [hs_pos.ne', hsp.ne']; rw [hsq]; ring

/-- **Joint non-vacuity for the minimal classification (`\ref{T1}`, `\ref{T2}`, `\ref{cor0}`).**
The non-rotational Riemann-type surface `typeIIIReflectedFoliation` jointly satisfies all
hypotheses of Theorems `\ref{T1}` (`Λ = 0`), `\ref{T2}`, and Corollary `\ref{cor0}`. -/
theorem joint_nonvacuity_minimal_classification :
    let F := typeIIIReflectedFoliation
    F.HasHorizontalPlanes ∧ F.HasDistinctPlanes ∧
      (∀ s ∈ F.domain, deriv (fun t ↦ F.center t 2) s ≠ 0) ∧
      F.IsDirichletCAMC 0 := by
  refine ⟨hasHorizontalPlanes_typeIIIReflectedFoliation,
    hasDistinctPlanes_typeIIIReflectedFoliation, ?_,
    isDirichletCAMC_zero_typeIIIReflectedFoliation⟩
  intro s _
  have hfn : (fun t ↦ typeIIIReflectedFoliation.center t 2) = fun t ↦ t := by
    funext t
    have h0 := congrArg (fun v : ℝ³ ↦ v 2)
      (congrFun typeIIIReflectedFoliation_param (toLp 2 ![t, 0]))
    have hpi := congrArg (fun v : ℝ³ ↦ v 2)
      (congrFun typeIIIReflectedFoliation_param (toLp 2 ![t, Real.pi]))
    simp only [CyclicFoliation.param_apply, horizCircleParam_apply_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, one_smul,
      zero_smul, add_zero, neg_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul] at h0 hpi
    linarith
  rw [hfn, deriv_id'']; exact one_ne_zero

/-- **Joint non-vacuity for the nonzero CAMC & revolution theorems (`\ref{T1}`, `\ref{T3}`,
`\ref{ROT1}`).** The Wulff paraboloid `wulffParaboloidRevFoliation` jointly satisfies all
hypotheses of Theorems `\ref{T1}` (`Λ ≠ 0`), `\ref{T3}`, and `\ref{ROT1}` at `Λ = 8 ≠ 0`. -/
theorem joint_nonvacuity_nonzero_camc :
    let R := wulffParaboloidRevFoliation
    R.toCyclicFoliation.HasHorizontalPlanes ∧
      R.toCyclicFoliation.HasDistinctPlanes ∧
      (∀ s ∈ R.toCyclicFoliation.domain, deriv (fun t ↦ R.toCyclicFoliation.center t 2) s ≠ 0) ∧
      R.toCyclicFoliation.IsDirichletCAMC 8 ∧ (8 : ℝ) ≠ 0 := by
  have hcamc := isDirichletCAMC_wulffParaboloidRevFoliation
  have hpar := wulffParaboloidRevFoliation.hasParallelPlanes_toCyclicFoliation
  have hdist :=
    wulffParaboloidRevFoliation.toCyclicFoliation.hasDistinctPlanes_of_isDirichletCAMC_ne_zero
      hpar hcamc (by norm_num)
  refine ⟨?_, hdist, ?_, hcamc, by norm_num⟩
  · rw [CyclicFoliation.hasHorizontalPlanes_iff]
    exact Or.inl fun s _ ↦ by
      rw [RevolutionFoliation.toCyclicFoliation_planeNormal, wulffParaboloidRevFoliation_axisDir]
  · intro s _
    have hfn : (fun t ↦ wulffParaboloidRevFoliation.toCyclicFoliation.center t 2) = fun t ↦ t := by
      funext t
      rw [RevolutionFoliation.toCyclicFoliation_center, wulffParaboloidRevFoliation_axisDir]
      simp [wulffParaboloidRevFoliation]
    rw [hfn, deriv_id'']; exact one_ne_zero

end

end Papers.arxiv_2605_11646

end
