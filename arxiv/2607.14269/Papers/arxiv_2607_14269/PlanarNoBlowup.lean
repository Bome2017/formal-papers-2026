module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Graf, Ioannis G. Kevrekidis, Alex
   Townsend, "Blow-up Parameter Landscapes for Polynomial Dynamical Systems", arXiv:2607.14269
   (v1), https://arxiv.org/abs/2607.14269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14269.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Papers.arxiv_2607_14269.BlowupDirection
import Papers.arxiv_2607_14269.PlanarFrame
import Papers.arxiv_2607_14269.PlanarRejection
import TauCeti.Topology.OmegaLimit

/-!
# Non-existence of Finite-Time Blow-Up in Dimension `d ≤ 2`

This module formalizes the `d ≤ 2` non-blow-up criterion of Proposition `prop:decomp` and its
positive-orthant counterpart (`BlowupLandscapesarxiv.tex:273-274, 287, 850-851, 900-906`).

## Main declarations

* `Papers.arxiv_2607_14269.no_blowup_of_dim_le_two`: if `d ≤ 2`, `1 ≤ n`, `polyFieldDeg f = n`,
  every equilibrium at infinity is hyperbolic, at least one equilibrium at infinity exists, and
  every equilibrium at infinity has `0 ≤ radialEigenvalue f n z`, then `¬ SystemHasBlowup f`.
* `Papers.arxiv_2607_14269.no_positive_orthant_blowup_of_dim_le_two`: the positive-orthant
  variant, requiring `0 ≤ radialEigenvalue f n z` only at equilibria at infinity with nonnegative
  coordinates, yielding `¬ SystemHasPositiveOrthantBlowup f`.

## Source correspondence

* `BlowupLandscapesarxiv.tex`: Proposition `prop:decomp` (`d ≤ 2` clause, lines `273–274`),
  positive-orthant variant (line `287`), and Supplementary Material Section `subsec:decompproof`
  (lines `850–851`, `900–906`).
-/

public section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2607_14269

/-! ### Reparametrization Wrapper for Open-Ray Compactified Trajectories -/

section ReparametrizationWrapper

private lemma exists_compactified_trajectory {d n : ℕ} {f : PolyField d}
    (hdeg : polyFieldDeg f ≤ n) {tStar : ℝ} (htStar : 0 < tStar)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsSolutionOn f x (Ico 0 tStar))
    (hblow : Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop) :
    ∃ (tInv : ℝ → ℝ) (z : ℝ → EuclideanSpace ℝ (Fin d)) (y : ℝ → ℝ),
      (∀ s > 0, tInv s ∈ Ico 0 tStar) ∧
      (∀ s > 0, z s = ODE.poincareDir (x (tInv s)) ∧ y s = ODE.poincareRad (x (tInv s))) ∧
      (∀ s > 0, 0 < y s ∧ ‖z s‖ ^ 2 + y s ^ 2 = 1) ∧
      (∀ s > 0, HasDerivAt z (tangentialField f n (z s, y s)) s) ∧
      (∀ s > 0, HasDerivAt y (-y s * ⟪z s, rescaledField f n (z s, y s)⟫) s) ∧
      Tendsto y atTop (𝓝 0) ∧
      Tendsto (fun s ↦ ‖z s‖) atTop (𝓝 1) := by
  obtain ⟨tInv, _, hmaps, _, _, _, _, htend, _, hc⟩ :=
    exists_compactified_reparam_Ico hdeg htStar hsol hblow
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ ODE.poincareDir (x (tInv s))
  let y : ℝ → ℝ := fun s ↦ ODE.poincareRad (x (tInv s))
  have hz_deriv : ∀ s > 0, HasDerivAt z (tangentialField f n (z s, y s)) s := by
    intro s hs
    have hp := (hc s hs.le).hasDerivAt (Ici_mem_nhds hs)
    have h1 := hasFDerivAt_fst.comp_hasDerivAt s hp
    dsimp only [Function.comp_def] at h1
    change HasDerivAt z (compactifiedField f n (z s, y s)).1 s at h1
    rwa [compactifiedField_fst] at h1
  have hy_deriv : ∀ s > 0, HasDerivAt y (-y s * ⟪z s, rescaledField f n (z s, y s)⟫) s := by
    intro s hs
    have hp := (hc s hs.le).hasDerivAt (Ici_mem_nhds hs)
    have h1 := hasFDerivAt_snd.comp_hasDerivAt s hp
    dsimp only [Function.comp_def] at h1
    change HasDerivAt y (compactifiedField f n (z s, y s)).2 s at h1
    rwa [compactifiedField_snd] at h1
  have hy_lim : Tendsto y atTop (𝓝 0) :=
    (ODE.tendsto_poincareRad_zero_iff_tendsto_norm_atTop.mpr hblow).comp htend
  have hz_norm_lim : Tendsto (fun s ↦ ‖z s‖) atTop (𝓝 1) := by
    have hsq : Tendsto (fun s ↦ 1 - y s ^ 2) atTop (𝓝 (1 - 0 ^ 2)) :=
      tendsto_const_nhds.sub (hy_lim.pow 2)
    have hsq1 : Tendsto (fun s ↦ 1 - y s ^ 2) atTop (𝓝 1) := by simpa using hsq
    have hsqrt : Tendsto (fun s ↦ √(1 - y s ^ 2)) atTop (𝓝 (√1)) :=
      (Real.continuous_sqrt.tendsto 1).comp hsq1
    have hsqrt1 : Tendsto (fun s ↦ √(1 - y s ^ 2)) atTop (𝓝 1) := by
      simpa only [Real.sqrt_one] using hsqrt
    refine hsqrt1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
    have h1 : 1 - y s ^ 2 = ‖z s‖ ^ 2 := by
      linarith [ODE.norm_poincareDir_sq_add_poincareRad_sq (x (tInv s))]
    rw [h1, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨tInv, z, y, fun s hs ↦ hmaps hs.le, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun _ _ ↦ ⟨ODE.poincareRad_pos _, ODE.norm_poincareDir_sq_add_poincareRad_sq _⟩,
    hz_deriv, hy_deriv, hy_lim, hz_norm_lim⟩

end ReparametrizationWrapper

/-! ### Dimension `d = 2` Winding Contradiction and Main Theorems -/

section PlanarMain

private lemma mem_of_mapClusterPt_of_isClosed {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsClosed K) {f : ℝ → α} {w : α}
    (hw : MapClusterPt w atTop f) (hev : ∀ᶠ s in atTop, f s ∈ K) : w ∈ K := by
  by_contra hwK
  have hfreq : ∃ᶠ s in atTop, f s ∈ Kᶜ :=
    (mapClusterPt_iff_frequently.mp hw) Kᶜ (hK.isOpen_compl.mem_nhds hwK)
  exact (hfreq.and_eventually hev).exists.elim fun _ h ↦ h.1 h.2

private lemma eventually_mem_open_of_cluster_subset {E : Type*} [TopologicalSpace E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) {p : ℝ → E}
    (hpK : ∀ᶠ τ in atTop, p τ ∈ K)
    (hsub : {w | MapClusterPt w atTop p} ⊆ U) :
    ∀ᶠ τ in atTop, p τ ∈ U := by
  by_contra hnot
  have hfreq : ∃ᶠ τ in atTop, p τ ∈ K \ U := by
    rw [Filter.not_eventually] at hnot
    exact hnot.and_eventually hpK |>.mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  have hKU : IsCompact (K \ U) := hK.diff hU
  have hne : (atTop ⊓ 𝓟 (p ⁻¹' (K \ U))).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    obtain ⟨τ, hτ_mem, hτ_s⟩ := (hfreq.and_eventually hs).exists
    exact ⟨τ, hτ_s, hτ_mem⟩
  have hmaps : ∀ᶠ τ in atTop ⊓ 𝓟 (p ⁻¹' (K \ U)), p τ ∈ K \ U :=
    Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)
  obtain ⟨w, hwKU, hw_cl⟩ := hKU.exists_mapClusterPt (Filter.tendsto_principal.mpr hmaps)
  have hw_top : MapClusterPt w atTop p := hw_cl.mono (Filter.tendsto_id.mono_left inf_le_left)
  exact hwKU.2 (hsub hw_top)

private lemma dim_two_no_compactified_escape {f : PolyField 2} {n : ℕ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {y : ℝ → ℝ}
    (hy_pos : ∀ s > 0, 0 < y s)
    (hnorm : ∀ s > 0, ‖z s‖ ^ 2 + y s ^ 2 = 1)
    (hz_deriv : ∀ s > 0, HasDerivAt z (tangentialField f n (z s, y s)) s)
    (hy_lim : Tendsto y atTop (𝓝 0))
    (hz_norm_lim : Tendsto (fun s ↦ ‖z s‖) atTop (𝓝 1))
    (h_no_eq : ∀ w : EuclideanSpace ℝ (Fin 2),
      MapClusterPt w atTop (fun s ↦ ‖z s‖⁻¹ • z s) → infTangentialField f n w ≠ 0)
    (hex_miss : ∃ e₀ : EuclideanSpace ℝ (Fin 2),
      ‖e₀‖ = 1 ∧ ¬ MapClusterPt e₀ atTop (fun s ↦ ‖z s‖⁻¹ • z s)) :
    False := by
  obtain ⟨τ₀, hτ₀_pos, hτ₀_ge⟩ : ∃ τ₀ > 0, ∀ τ ≥ τ₀, (1 / 2 : ℝ) ≤ ‖z τ‖ := by
    obtain ⟨T, hT⟩ :=
      mem_atTop_sets.mp (hz_norm_lim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    exact ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun τ hτ ↦ hT τ ((le_max_left _ _).trans hτ)⟩
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ ‖z τ‖⁻¹ • z τ
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
  have hK : IsCompact K := isCompact_sphere 0 1
  have hu_cont : ContinuousOn u (Ici τ₀) :=
    ContinuousOn.smul
      (ContinuousOn.inv₀
        (fun τ (hτ : τ ∈ Ici τ₀) ↦
          (hz_deriv τ (hτ₀_pos.trans_le hτ)).continuousAt.norm.continuousWithinAt)
        fun τ (hτ : τ ∈ Ici τ₀) ↦ by linarith [hτ₀_ge τ hτ])
      (fun τ (hτ : τ ∈ Ici τ₀) ↦
        (hz_deriv τ (hτ₀_pos.trans_le hτ)).continuousAt.continuousWithinAt)
  have hu_maps : MapsTo u (Ici τ₀) K := by
    intro τ hτ
    have hne : ‖z τ‖ ≠ 0 := by linarith [hτ₀_ge τ hτ]
    simp [K, u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hne]
  let ω : Set (EuclideanSpace ℝ (Fin 2)) := {w | MapClusterPt w atTop u}
  have hω_sub : ω ⊆ K := by
    intro w hw
    change w ∈ {x | MapClusterPt x atTop u} at hw
    rw [TauCeti.setOf_mapClusterPt_atTop_eq_iInter u τ₀] at hw
    have hw0 := mem_iInter.mp hw ⟨τ₀, mem_Ici.mpr le_rfl⟩
    exact hK.isClosed.closure_subset_iff.mpr hu_maps.image_subset hw0
  have hω_cl : IsClosed ω := by
    change IsClosed {x | MapClusterPt x atTop u}
    rw [TauCeti.setOf_mapClusterPt_atTop_eq_iInter u τ₀]
    exact isClosed_iInter fun _ ↦ isClosed_closure
  have hω_comp : IsCompact ω := hK.of_isClosed_subset hω_cl hω_sub
  have hω_pre : IsPreconnected ω :=
    TauCeti.isPreconnected_setOf_mapClusterPt_atTop hK hu_cont hu_maps
  have hω_ne : ω.Nonempty := by
    have hev : ∀ᶠ τ in atTop, u τ ∈ K := by
      filter_upwards [eventually_ge_atTop τ₀] with τ hτ using hu_maps hτ
    obtain ⟨w, -, hw⟩ := hK.exists_mapClusterPt (tendsto_principal.mpr hev)
    exact ⟨w, hw⟩
  let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ⟪rot90 w, infTangentialField f n w⟫
  have hS_cont : Continuous S :=
    continuous_rot90.inner (contDiff_infTangentialField f n (k := 0)).continuous
  have hS_ne : ∀ w ∈ ω, S w ≠ 0 := by
    intro w hw hSw0
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (hω_sub hw)
    have hinf_eq : infTangentialField f n w = S w • rot90 w := by
      have hdec := fin2_eq_inner_smul_add hw_norm (infTangentialField f n w)
      have hrad0 : ⟪w, infTangentialField f n w⟫ = 0 := by
        rw [infTangentialField_apply]
        exact ODE.inner_sphereProject_self hw_norm _
      rw [hrad0, zero_smul, zero_add] at hdec
      exact hdec
    rw [hSw0, zero_smul] at hinf_eq
    exact h_no_eq w hw hinf_eq
  have hS_sign : (∀ w ∈ ω, 0 < S w) ∨ (∀ w ∈ ω, S w < 0) := by
    have himg_pre : IsPreconnected (S '' ω) := hω_pre.image S hS_cont.continuousOn
    have himg_sub : S '' ω ⊆ Iio (0 : ℝ) ∪ Ioi 0 := by
      rintro y ⟨w, hw, rfl⟩
      exact ne_iff_lt_or_gt.mp (hS_ne w hw)
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ absurd (lt_trans hx1 hx2) (lt_irrefl _)
    rcases himg_pre.subset_or_subset isOpen_Iio isOpen_Ioi hdisj himg_sub with hneg | hpos
    · right; intro w hw; exact hneg (mem_image_of_mem S hw)
    · left; intro w hw; exact hpos (mem_image_of_mem S hw)
  obtain ⟨c₀, hc₀, hS_bd⟩ : ∃ c₀ > 0, (∀ w ∈ ω, c₀ ≤ S w) ∨ (∀ w ∈ ω, S w ≤ -c₀) := by
    rcases hS_sign with hpos | hneg
    · obtain ⟨w₀, hw₀, hmin⟩ := hω_comp.exists_isMinOn hω_ne hS_cont.continuousOn
      exact ⟨S w₀, hpos w₀ hw₀, Or.inl fun w hw ↦ hmin hw⟩
    · obtain ⟨w₀, hw₀, hmax⟩ := hω_comp.exists_isMaxOn hω_ne hS_cont.continuousOn
      exact ⟨-S w₀, neg_pos.mpr (hneg w₀ hw₀), Or.inr fun w hw ↦ by
        have hle : S w ≤ S w₀ := hmax hw
        linarith⟩
  obtain ⟨e₀, he₀_norm, he₀_miss⟩ := hex_miss
  let KP : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := closedBall 0 1 ×ˢ Icc 0 1
  have hKP : IsCompact KP := (isCompact_closedBall _ _).prod isCompact_Icc
  let p : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun τ ↦ (z τ, y τ)
  have hpK : ∀ᶠ τ in atTop, p τ ∈ KP := by
    filter_upwards [eventually_ge_atTop τ₀] with τ hτ
    have hτ_pos : 0 < τ := hτ₀_pos.trans_le hτ
    have hny := hnorm τ hτ_pos
    have hyτ := hy_pos τ hτ_pos
    refine ⟨mem_closedBall_zero_iff.mpr ?_, hyτ.le, ?_⟩
    · nlinarith [norm_nonneg (z τ), sq_nonneg (y τ)]
    · nlinarith [sq_nonneg (‖z τ‖)]
  have hp_cl : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, MapClusterPt q atTop p →
      q.1 ∈ ω ∧ q.2 = 0 := by
    rintro ⟨w, y₀⟩ hq
    have hy₀_cl : ClusterPt y₀ (Filter.map y atTop) :=
      hq.map continuous_snd.continuousAt Filter.tendsto_map
    have hy₀ : y₀ = 0 :=
      eq_of_nhds_neBot (hy₀_cl.mono hy_lim)
    have hw_z : MapClusterPt w atTop z :=
      hq.map continuous_fst.continuousAt Filter.tendsto_map
    have hw_u : w ∈ ω := by
      change MapClusterPt w atTop u
      rw [mapClusterPt_iff_frequently]
      intro s hs
      obtain ⟨ε, hε, hs_ball⟩ := Metric.mem_nhds_iff.mp hs
      have hfreq := (mapClusterPt_iff_frequently.mp hw_z) (Metric.ball w (ε / 2))
        (Metric.ball_mem_nhds w (half_pos hε))
      have hnorm_ev : ∀ᶠ τ in atTop, |‖z τ‖ - 1| < ε / 2 ∧ 1 / 2 ≤ ‖z τ‖ := by
        have h1 : ∀ᶠ τ in atTop, |‖z τ‖ - 1| < ε / 2 :=
          (hz_norm_lim.eventually (Metric.ball_mem_nhds (1 : ℝ) (half_pos hε))).mono
            fun _ hs ↦ by simpa only [Metric.mem_ball, Real.dist_eq] using hs
        have h2 := hz_norm_lim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
        exact h1.and h2
      refine (hfreq.and_eventually hnorm_ev).mono fun τ ⟨hzw, hzn, hz_half⟩ ↦ ?_
      apply hs_ball
      have hz_ne : ‖z τ‖ ≠ 0 := by linarith
      have hu_norm : ‖u τ‖ = 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hz_ne]
      have huz : u τ - z τ = (1 - ‖z τ‖) • u τ := by
        rw [sub_smul, one_smul]
        simp [u, smul_smul, mul_inv_cancel₀ hz_ne]
      rw [Metric.mem_ball, dist_eq_norm] at hzw ⊢
      calc
        ‖u τ - w‖ = ‖(u τ - z τ) + (z τ - w)‖ := by congr 1; abel
        _ ≤ ‖u τ - z τ‖ + ‖z τ - w‖ := norm_add_le _ _
        _ = |1 - ‖z τ‖| + ‖z τ - w‖ := by
          rw [huz, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
        _ = |‖z τ‖ - 1| + ‖z τ - w‖ := by rw [abs_sub_comm]
        _ < ε / 2 + ε / 2 := add_lt_add hzn hzw
        _ = ε := add_halves ε
    exact ⟨hw_u, hy₀⟩
  have hS_full_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ⟪rot90 q.1, tangentialField f n q⟫) :=
    (continuous_rot90.comp continuous_fst).inner (contDiff_tangentialField f n (k := 0)).continuous
  have hV_ev : ∃ T₂ ≥ τ₀,
      (∀ τ ≥ T₂, 1 / 2 < ‖z τ‖ ∧ z τ ≠ ‖z τ‖ • e₀) ∧
      ((∀ τ ≥ T₂, c₀ / 2 * ‖z τ‖ ^ 2 < ⟪rot90 (z τ), tangentialField f n (z τ, y τ)⟫) ∨
       (∀ τ ≥ T₂, ⟪rot90 (z τ), tangentialField f n (z τ, y τ)⟫ < -c₀ / 2 * ‖z τ‖ ^ 2)) := by
    have hV₀_open : IsOpen {q : EuclideanSpace ℝ (Fin 2) × ℝ |
        1 / 2 < ‖q.1‖ ∧ q.1 ≠ ‖q.1‖ • e₀} := by
      have hne_open : IsOpen {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.1 ≠ ‖q.1‖ • e₀} := by
        have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.1 - ‖q.1‖ • e₀) :=
          continuous_fst.sub (continuous_fst.norm.smul continuous_const)
        have hne_eq : {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.1 ≠ ‖q.1‖ • e₀} =
            (fun q ↦ q.1 - ‖q.1‖ • e₀) ⁻¹' {y | y ≠ 0} := by
          ext q; simp [sub_ne_zero]
        rw [hne_eq]
        exact isOpen_ne.preimage hcont
      exact (isOpen_lt continuous_const continuous_fst.norm).inter hne_open
    have he₀_sub : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, MapClusterPt q atTop p →
        1 / 2 < ‖q.1‖ ∧ q.1 ≠ ‖q.1‖ • e₀ := by
      intro q hq
      obtain ⟨hw, _⟩ := hp_cl q hq
      have hw_norm : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp (hω_sub hw)
      refine ⟨by linarith, fun heq ↦ he₀_miss ?_⟩
      rw [hw_norm, one_smul] at heq
      rwa [← heq]
    rcases hS_bd with hpos | hneg
    · let V : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {q |
        (1 / 2 < ‖q.1‖ ∧ q.1 ≠ ‖q.1‖ • e₀) ∧
          c₀ / 2 * ‖q.1‖ ^ 2 < ⟪rot90 q.1, tangentialField f n q⟫}
      have hV_open : IsOpen V := hV₀_open.inter
        (isOpen_lt (continuous_const.mul (continuous_fst.norm.pow 2)) hS_full_cont)
      have hV_sub : {q | MapClusterPt q atTop p} ⊆ V := by
        intro q hq
        refine ⟨he₀_sub q hq, ?_⟩
        obtain ⟨hw, hy0⟩ := hp_cl q hq
        have hw_norm : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp (hω_sub hw)
        have hq_eq : q = (q.1, 0) := Prod.ext rfl hy0
        rw [hq_eq, tangentialField_zero_right, hw_norm, one_pow, mul_one]
        linarith [hpos q.1 hw]
      obtain ⟨T, hT⟩ :=
        mem_atTop_sets.mp (eventually_mem_open_of_cluster_subset hKP hV_open hpK hV_sub)
      refine ⟨max T τ₀, le_max_right _ _, fun τ hτ ↦ (hT τ ((le_max_left _ _).trans hτ)).1, ?_⟩
      exact Or.inl fun τ hτ ↦ (hT τ ((le_max_left _ _).trans hτ)).2
    · let V : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {q |
        (1 / 2 < ‖q.1‖ ∧ q.1 ≠ ‖q.1‖ • e₀) ∧
          ⟪rot90 q.1, tangentialField f n q⟫ < -c₀ / 2 * ‖q.1‖ ^ 2}
      have hV_open : IsOpen V := hV₀_open.inter
        (isOpen_lt hS_full_cont (continuous_const.mul (continuous_fst.norm.pow 2)))
      have hV_sub : {q | MapClusterPt q atTop p} ⊆ V := by
        intro q hq
        refine ⟨he₀_sub q hq, ?_⟩
        obtain ⟨hw, hy0⟩ := hp_cl q hq
        have hw_norm : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp (hω_sub hw)
        have hq_eq : q = (q.1, 0) := Prod.ext rfl hy0
        rw [hq_eq, tangentialField_zero_right, hw_norm, one_pow, mul_one]
        linarith [hneg q.1 hw]
      obtain ⟨T, hT⟩ :=
        mem_atTop_sets.mp (eventually_mem_open_of_cluster_subset hKP hV_open hpK hV_sub)
      refine ⟨max T τ₀, le_max_right _ _, fun τ hτ ↦ (hT τ ((le_max_left _ _).trans hτ)).1, ?_⟩
      exact Or.inr fun τ hτ ↦ (hT τ ((le_max_left _ _).trans hτ)).2
  obtain ⟨T₂, hT₂_ge, hT₂_slit, hT₂_speed⟩ := hV_ev
  have hT₂_pos : 0 < T₂ := hτ₀_pos.trans_le hT₂_ge
  let θ : ℝ → ℝ := fun τ ↦ Complex.arg (-(toComplex (z τ) / toComplex e₀))
  have he₀_C : toComplex e₀ ≠ 0 := (toComplex_ne_zero_iff e₀).mpr fun h0 ↦ by simp [h0] at he₀_norm
  have hθ_deriv : ∀ τ ≥ T₂, HasDerivAt θ
      (⟪rot90 (z τ), tangentialField f n (z τ, y τ)⟫ / ‖z τ‖ ^ 2) τ := by
    intro τ hτ
    have hτ_pos : 0 < τ := hT₂_pos.trans_le hτ
    obtain ⟨hz_half, hz_ne_e₀⟩ := hT₂_slit τ hτ
    have hz_ne : z τ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_half; linarith
    have hz_C : toComplex (z τ) ≠ 0 := (toComplex_ne_zero_iff (z τ)).mpr hz_ne
    have hslit : -(toComplex (z τ) / toComplex e₀) ∈ Complex.slitPlane :=
      neg_div_toComplex_mem_slitPlane he₀_norm hz_ne_e₀
    let γ : ℝ → ℂ := fun s ↦ -(toComplex (z s) / toComplex e₀)
    have hγ_deriv :
        HasDerivAt γ (-(toComplex (tangentialField f n (z τ, y τ)) / toComplex e₀)) τ := by
      have hzC : HasDerivAt (fun s ↦ toComplex (z s))
          (toComplex (tangentialField f n (z τ, y τ))) τ :=
        toComplex.hasFDerivAt.comp_hasDerivAt τ (hz_deriv τ hτ_pos)
      exact (hzC.div_const (toComplex e₀)).neg
    have hlog := hγ_deriv.clog_real hslit
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hlog
    have hfn : (Complex.imCLM ∘ fun s ↦ Complex.log (γ s)) = θ := by
      ext s; simp [θ, γ, Complex.log_im]
    rw [hfn] at him
    refine him.congr_deriv ?_
    have hdiv_eq : -(toComplex (tangentialField f n (z τ, y τ)) / toComplex e₀) / γ τ =
        toComplex (tangentialField f n (z τ, y τ)) / toComplex (z τ) := by
      simp only [γ]
      field_simp [he₀_C, hz_C]
    rw [Complex.imCLM_apply, hdiv_eq, im_div_toComplex]
  let T₃ := T₂ + (4 * Real.pi + 1) / c₀
  have hT₂₃ : T₂ ≤ T₃ := by linarith [show 0 < (4 * Real.pi + 1) / c₀ by positivity]
  have hbd_θ : |θ T₃ - θ T₂| ≤ 2 * Real.pi := by
    have h1 := Complex.abs_arg_le_pi (-(toComplex (z T₃) / toComplex e₀))
    have h2 := Complex.abs_arg_le_pi (-(toComplex (z T₂) / toComplex e₀))
    calc
      |θ T₃ - θ T₂| ≤ |θ T₃| + |θ T₂| := abs_sub _ _
      _ ≤ Real.pi + Real.pi := add_le_add h1 h2
      _ = 2 * Real.pi := by ring
  rcases hT₂_speed with hpos | hneg
  · let F : ℝ → ℝ := fun τ ↦ θ τ - (c₀ / 2) * τ
    have hF_mono : MonotoneOn F (Icc T₂ T₃) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T₂ T₃)
      · exact fun τ hτ ↦
          ((hθ_deriv τ hτ.1).sub
            (((hasDerivAt_id τ).const_mul (c₀ / 2)).congr_deriv
              (mul_one _))).continuousAt.continuousWithinAt
      · intro τ hτ
        have hτIoo : τ ∈ Ioo T₂ T₃ := by simpa only [interior_Icc] using hτ
        exact ((hθ_deriv τ hτIoo.1.le).sub
          (((hasDerivAt_id τ).const_mul (c₀ / 2)).congr_deriv (mul_one _))).hasDerivWithinAt
      · intro τ hτ
        have hτIoo : τ ∈ Ioo T₂ T₃ := by simpa only [interior_Icc] using hτ
        have hz2 : 0 < ‖z τ‖ ^ 2 := sq_pos_of_pos (by linarith [(hT₂_slit τ hτIoo.1.le).1])
        have hge := (le_div_iff₀ hz2).mpr (hpos τ hτIoo.1.le).le
        linarith
    have hle := hF_mono (left_mem_Icc.mpr hT₂₃) (right_mem_Icc.mpr hT₂₃) hT₂₃
    have hmul : (c₀ / 2) * (T₃ - T₂) ≤ θ T₃ - θ T₂ := by dsimp [F] at hle; linarith
    have hval : (c₀ / 2) * (T₃ - T₂) = 2 * Real.pi + 1 / 2 := by
      simp only [T₃, add_sub_cancel_left]
      field_simp [hc₀.ne']
      ring
    linarith [le_abs_self (θ T₃ - θ T₂)]
  · let F : ℝ → ℝ := fun τ ↦ -θ τ - (c₀ / 2) * τ
    have hF_mono : MonotoneOn F (Icc T₂ T₃) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T₂ T₃)
      · exact fun τ hτ ↦
          ((hθ_deriv τ hτ.1).neg.sub
            (((hasDerivAt_id τ).const_mul (c₀ / 2)).congr_deriv
              (mul_one _))).continuousAt.continuousWithinAt
      · intro τ hτ
        have hτIoo : τ ∈ Ioo T₂ T₃ := by simpa only [interior_Icc] using hτ
        exact ((hθ_deriv τ hτIoo.1.le).neg.sub
          (((hasDerivAt_id τ).const_mul (c₀ / 2)).congr_deriv (mul_one _))).hasDerivWithinAt
      · intro τ hτ
        have hτIoo : τ ∈ Ioo T₂ T₃ := by simpa only [interior_Icc] using hτ
        have hz2 : 0 < ‖z τ‖ ^ 2 := sq_pos_of_pos (by linarith [(hT₂_slit τ hτIoo.1.le).1])
        have hle' := (div_le_iff₀ hz2).mpr (hneg τ hτIoo.1.le).le
        linarith
    have hle := hF_mono (left_mem_Icc.mpr hT₂₃) (right_mem_Icc.mpr hT₂₃) hT₂₃
    have hmul : (c₀ / 2) * (T₃ - T₂) ≤ -(θ T₃ - θ T₂) := by dsimp [F] at hle; linarith
    have hval : (c₀ / 2) * (T₃ - T₂) = 2 * Real.pi + 1 / 2 := by
      simp only [T₃, add_sub_cancel_left]
      field_simp [hc₀.ne']
      ring
    linarith [neg_le_abs (θ T₃ - θ T₂)]

/-- **Non-existence of finite-time blow-up in dimension `d ≤ 2`** (`prop:decomp`,
`BlowupLandscapesarxiv.tex:273-274, 850-851, 900-906`): if `d ≤ 2`, `1 ≤ n`,
`polyFieldDeg f = n`, every equilibrium at infinity is hyperbolic, at least one equilibrium at
infinity exists, and every equilibrium at infinity satisfies `0 ≤ radialEigenvalue f n z`, then the
system `ẋ = f(x)` has no finite-time blow-up from any initial condition. -/
theorem no_blowup_of_dim_le_two {d n : ℕ} (hd : d ≤ 2) {f : PolyField d}
    (hdeg : polyFieldDeg f = n)
    (hhyp : ∀ z, IsEquilibriumAtInf f n z → IsHyperbolicAtInf f n z)
    (hex : ∃ z, IsEquilibriumAtInf f n z)
    (hnonneg : ∀ z, IsEquilibriumAtInf f n z → 0 ≤ radialEigenvalue f n z) :
    ¬ SystemHasBlowup f := by
  intro hblow
  rw [systemHasBlowup_iff] at hblow
  rcases hblow with ⟨x₀, hx₀⟩
  rw [hasFiniteTimeBlowup_iff] at hx₀
  rcases hx₀ with ⟨tStar, htStar, x, _, hsol, hblow⟩
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · obtain ⟨e, he⟩ := hex
    have he0 : e = 0 := Subsingleton.elim e 0
    have h1 := ((isEquilibriumAtInf_iff f n e).mp he).1
    rw [he0, norm_zero] at h1
    exact zero_ne_one h1
  · obtain ⟨_, z, y, _, _, hny, hz_deriv, hy_deriv, hy_lim, hz_norm_lim⟩ :=
      exists_compactified_trajectory hdeg.le htStar hsol hblow
    exact dim_one_no_compactified_escape
      (fun s hs ↦ (hz_deriv s hs).continuousAt) (fun s hs ↦ (hny s hs).1)
      hy_deriv hy_lim hz_norm_lim fun e he _ ↦
        lt_of_le_of_ne (hnonneg e he)
          (radialEigenvalue_ne_zero_of_isHyperbolicAtInf (hhyp e he)).symm
  · obtain ⟨_, z, y, _, _, hny, hz_deriv, hy_deriv, hy_lim, hz_norm_lim⟩ :=
      exists_compactified_trajectory hdeg.le htStar hsol hblow
    obtain ⟨e₀, he₀⟩ := hex
    have he₀_norm : ‖e₀‖ = 1 := ((isEquilibriumAtInf_iff f n e₀).mp he₀).1
    have h_not_mem : ∀ e, IsEquilibriumAtInf f n e →
        ¬ MapClusterPt e atTop (fun s ↦ ‖z s‖⁻¹ • z s) := by
      intro e he
      exact not_mapClusterPt_of_isHyperbolicAtInf_pos (fun s hs ↦ (hny s hs).1)
        (fun s hs ↦ (hny s hs).2) hz_deriv hy_deriv hy_lim hz_norm_lim (hhyp e he)
        (lt_of_le_of_ne (hnonneg e he)
          (radialEigenvalue_ne_zero_of_isHyperbolicAtInf (hhyp e he)).symm)
    exact dim_two_no_compactified_escape (fun s hs ↦ (hny s hs).1)
      (fun s hs ↦ (hny s hs).2) hz_deriv hy_lim hz_norm_lim
      (fun w hw hinf0 ↦
        h_not_mem w ((isEquilibriumAtInf_iff f n w).mpr
          ⟨by
            have hev : ∀ᶠ s in atTop, ‖z s‖⁻¹ • z s ∈
                Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
              filter_upwards
                [hz_norm_lim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
                with s hs
              have hne : ‖z s‖ ≠ 0 := by linarith
              simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
                inv_mul_cancel₀ hne]
            have hsub := mem_of_mapClusterPt_of_isClosed isClosed_sphere hw hev
            exact mem_sphere_zero_iff_norm.mp hsub, hinf0⟩) hw)
      ⟨e₀, he₀_norm, h_not_mem e₀ he₀⟩

/-- **Positive-orthant non-blow-up criterion in dimension `d ≤ 2`**
(`BlowupLandscapesarxiv.tex:287`): if `d ≤ 2`, `1 ≤ n`, `polyFieldDeg f = n`, every equilibrium at
infinity is hyperbolic, at least one equilibrium at infinity exists, and every equilibrium at
infinity in the closed nonnegative orthant `[0, ∞)^d` satisfies `0 ≤ radialEigenvalue f n z`, then
the system `ẋ = f(x)` has no finite-time blow-up in the open positive orthant `(0, ∞)^d`. -/
theorem no_positive_orthant_blowup_of_dim_le_two {d n : ℕ} (hd : d ≤ 2)
    {f : PolyField d} (hdeg : polyFieldDeg f = n)
    (hhyp : ∀ z, IsEquilibriumAtInf f n z → IsHyperbolicAtInf f n z)
    (hex : ∃ z, IsEquilibriumAtInf f n z)
    (hnonneg : ∀ z, IsEquilibriumAtInf f n z → (∀ i, 0 ≤ z i) → 0 ≤ radialEigenvalue f n z) :
    ¬ SystemHasPositiveOrthantBlowup f := by
  intro hblow
  rw [systemHasPositiveOrthantBlowup_iff] at hblow
  rcases hblow with ⟨x₀, hx₀⟩
  rw [hasPositiveOrthantBlowup_iff] at hx₀
  rcases hx₀ with ⟨_, tStar, htStar, x, _, hsol, hpos, hblow⟩
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · obtain ⟨e, he⟩ := hex
    have he0 : e = 0 := Subsingleton.elim e 0
    have h1 := ((isEquilibriumAtInf_iff f n e).mp he).1
    rw [he0, norm_zero] at h1
    exact zero_ne_one h1
  · obtain ⟨tInv, z, y, htInv_Ico, hzy_eq, hny, hz_deriv, hy_deriv, hy_lim, hz_norm_lim⟩ :=
      exists_compactified_trajectory hdeg.le htStar hsol hblow
    have hz_pos : ∀ s > 0, 0 < z s 0 := by
      intro s hs
      have hx0 : 0 < x (tInv s) 0 :=
        mem_positiveOrthant_iff.mp (hpos (tInv s) (htInv_Ico s hs)) 0
      rw [(hzy_eq s hs).1, ODE.poincareDir_eq_poincareRad_smul, PiLp.smul_apply, smul_eq_mul]
      exact mul_pos (ODE.poincareRad_pos _) hx0
    refine dim_one_no_compactified_escape
      (fun s hs ↦ (hz_deriv s hs).continuousAt) (fun s hs ↦ (hny s hs).1)
      hy_deriv hy_lim hz_norm_lim fun e he he_inner ↦ ?_
    have he_nonneg : ∀ i : Fin 1, 0 ≤ e i := by
      intro i
      rw [Fin.eq_zero i]
      obtain ⟨S, hS⟩ := mem_atTop_sets.mp (he_inner.and (eventually_gt_atTop (0 : ℝ)))
      obtain ⟨h_in, hs_pos⟩ := hS (max S 1) (le_max_left _ _)
      have hz0 : 0 < z (max S 1) 0 := hz_pos _ hs_pos
      have hin' : 0 < e 0 * z (max S 1) 0 := by
        simpa only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
          mul_comm (z _ 0)] using h_in
      exact (pos_of_mul_pos_left hin' hz0.le).le
    exact lt_of_le_of_ne (hnonneg e he he_nonneg)
      (radialEigenvalue_ne_zero_of_isHyperbolicAtInf (hhyp e he)).symm
  · obtain ⟨tInv, z, y, htInv_Ico, hzy_eq, hny, hz_deriv, hy_deriv, hy_lim, hz_norm_lim⟩ :=
      exists_compactified_trajectory hdeg.le htStar hsol hblow
    have hz_nonneg : ∀ s > 0, ∀ i : Fin 2, 0 < z s i := by
      intro s hs i
      have hxi : 0 < x (tInv s) i :=
        mem_positiveOrthant_iff.mp (hpos (tInv s) (htInv_Ico s hs)) i
      rw [(hzy_eq s hs).1, ODE.poincareDir_eq_poincareRad_smul, PiLp.smul_apply, smul_eq_mul]
      exact mul_pos (ODE.poincareRad_pos _) hxi
    have h_cl_nonneg : ∀ w : EuclideanSpace ℝ (Fin 2),
        MapClusterPt w atTop (fun s ↦ ‖z s‖⁻¹ • z s) → (∀ i : Fin 2, 0 ≤ w i) ∧ ‖w‖ = 1 := by
      intro w hw
      have hw_norm : ‖w‖ = 1 := by
        have hev : ∀ᶠ s in atTop, ‖z s‖⁻¹ • z s ∈
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          filter_upwards
            [hz_norm_lim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
            with s hs
          have hne : ‖z s‖ ≠ 0 := by linarith
          simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ hne]
        exact mem_sphere_zero_iff_norm.mp
          (mem_of_mapClusterPt_of_isClosed isClosed_sphere hw hev)
      refine ⟨fun i ↦ ?_, hw_norm⟩
      have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v i} :=
        isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)
      have hev : ∀ᶠ s in atTop, ‖z s‖⁻¹ • z s ∈
          {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v i} := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        change 0 ≤ (‖z s‖⁻¹ • z s) i
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hz_nonneg s hs i).le
      exact mem_of_mapClusterPt_of_isClosed hclosed hw hev
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have he₀_miss : ¬ MapClusterPt e₀ atTop (fun s ↦ ‖z s‖⁻¹ • z s) := by
      intro he₀_cl
      have h0 := (h_cl_nonneg e₀ he₀_cl).1 0
      simp [e₀] at h0
      linarith
    refine dim_two_no_compactified_escape (fun s hs ↦ (hny s hs).1)
      (fun s hs ↦ (hny s hs).2) hz_deriv hy_lim hz_norm_lim (fun w hw hinf0 ↦ ?_)
      ⟨e₀, he₀_norm, he₀_miss⟩
    obtain ⟨hw_nonneg, hw_norm⟩ := h_cl_nonneg w hw
    have hw_eq : IsEquilibriumAtInf f n w :=
      (isEquilibriumAtInf_iff f n w).mpr ⟨hw_norm, hinf0⟩
    exact not_mapClusterPt_of_isHyperbolicAtInf_pos (fun s hs ↦ (hny s hs).1)
      (fun s hs ↦ (hny s hs).2) hz_deriv hy_deriv hy_lim hz_norm_lim (hhyp w hw_eq)
      (lt_of_le_of_ne (hnonneg w hw_eq hw_nonneg)
        (radialEigenvalue_ne_zero_of_isHyperbolicAtInf (hhyp w hw_eq)).symm) hw

end PlanarMain

end Papers.arxiv_2607_14269
