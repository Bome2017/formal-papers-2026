module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.Extension
public import Papers.arxiv_2608_11553.WeakTestFields

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Leray--Hopf Weak Solution Verification for the Extended Pure-Swirl Field

Verification that the extended pure-swirl velocity `swirlVelExt P α` is a global Leray--Hopf
weak solution on $[0, T]$ with smooth initial datum `swirlVel0 P α` and force `swirlForce P α`,
satisfying `\eqref{eq:weak-form}` and the energy inequality (`prop:extension`).

## Main declarations

* `swirlVelExt_isLerayHopfSolution`: `IsLerayHopfSolution P.T (swirlVel0 P α) (swirlForce P α)
  (swirlVelExt P α)` (`prop:extension`).

## Source correspondence (`main.tex`)

* Section 4, Proposition `\label{prop:extension}` (`\eqref{eq:weak-form}`):
  `swirlVelExt_isLerayHopfSolution`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace Laplacian MeasureTheory
  Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology


/-! ### 3. Verification of the Leray--Hopf weak formulation (`\eqref{eq:weak-form}`) -/

private lemma swirlVelExt_weakForm_hasDerivAt (P : AnnularBump) (α : ℝ)
    {φ : Spacetime3 → Vec3} {U : Set Vec3} {I : Set ℝ}
    (hU : IsOpen U) (hc : cylinderClosure ⊆ U) (hI : IsOpen I) (hIcc : Icc 0 P.T ⊆ I)
    (hφ_cd : ContDiffOn ℝ ∞ φ (U ×ˢ I))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 P.T) :
    ∀ s ∈ uIcc 0 t₁,
      HasDerivAt (fun τ ↦ ∫ x in cylinderSet, ⟪swirlVel P α (x, τ), φ (x, τ)⟫_ℝ)
        (∫ x in cylinderSet,
          (⟪deriv (fun τ ↦ swirlVel P α (x, τ)) s, φ (x, s)⟫_ℝ +
            ⟪swirlVel P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ)) s := by
  have hopen_φ : IsOpen (U ×ˢ I) := hU.prod hI
  have hdt_φ_cont : ContinuousOn
      (fun z : Spacetime3 ↦ deriv (fun τ ↦ φ (z.1, τ)) z.2) (U ×ˢ I) := by
    have hfd := ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuousOn_fderiv_of_isOpen
      hopen_φ le_rfl).clm_apply (continuousOn_const (c := ((0 : Vec3), (1 : ℝ))))
    refine hfd.congr fun z hz ↦ ?_
    have hdiff_q : DifferentiableAt ℝ φ (z.1, z.2) :=
      (hφ_cd.differentiableOn (by simp)).differentiableAt (hopen_φ.mem_nhds hz)
    have hline : HasDerivAt (fun τ : ℝ ↦ (z.1, τ)) ((0 : Vec3), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hdiff_q.hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
  let T' : ℝ := (t₁ + P.T) / 2
  have hT'_lt : T' < P.T := by dsimp [T']; linarith [ht₁.2]
  have ht₁_lt : t₁ < T' := by dsimp [T']; linarith [ht₁.2]
  have hT''_lt : (T' + P.T) / 2 < P.T := by linarith
  have hT'_lt_T'' : T' < (T' + P.T) / 2 := by linarith
  have hv_cd : ContDiffOn ℝ 1 (swirlVel P α) (univ ×ˢ Iio ((T' + P.T) / 2)) :=
    (contDiffOn_swirlVel_spacetime α hT''_lt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hopen_v : IsOpen (univ ×ˢ Iio ((T' + P.T) / 2)) :=
    (isOpen_univ : IsOpen (univ : Set Vec3)).prod isOpen_Iio
  have hdt_v_cont : ContinuousOn
      (fun z : Spacetime3 ↦ deriv (fun τ ↦ swirlVel P α (z.1, τ)) z.2)
      (univ ×ˢ Iio ((T' + P.T) / 2)) := by
    have hfd := (hv_cd.continuousOn_fderiv_of_isOpen hopen_v le_rfl).clm_apply
      (continuousOn_const (c := ((0 : Vec3), (1 : ℝ))))
    refine hfd.congr fun z hz ↦ ?_
    have hdiff_q : DifferentiableAt ℝ (swirlVel P α) (z.1, z.2) :=
      (hv_cd.differentiableOn one_ne_zero).differentiableAt (hopen_v.mem_nhds ⟨mem_univ _, hz.2⟩)
    have hline : HasDerivAt (fun τ : ℝ ↦ (z.1, τ)) ((0 : Vec3), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hdiff_q.hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
  intro s hs
  rw [uIcc_of_le ht₁.1.le] at hs
  have hs_lt : s < T' := lt_of_le_of_lt hs.2 ht₁_lt
  have hs_gt : -1 < s := by linarith [hs.1]
  obtain ⟨δI, hδI_pos, hδI⟩ := Metric.isOpen_iff.mp hI s (hIcc ⟨hs.1, hs.2.trans ht₁.2.le⟩)
  let a : ℝ := max (-1) (s - δI / 2)
  let b : ℝ := min T' (s + δI / 2)
  have ha_lt : a < s := max_lt hs_gt (by linarith)
  have hb_gt : s < b := lt_min hs_lt (by linarith)
  have hab_I : Icc a b ⊆ I := by
    intro τ hτ
    refine hδI ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : s - δI / 2 ≤ τ := (le_max_right _ _).trans hτ.1
    have h2 : τ ≤ s + δI / 2 := hτ.2.trans (min_le_right _ _)
    constructor <;> linarith
  let K : Set Spacetime3 := cylinderClosure ×ˢ Icc a b
  have hK_comp : IsCompact K := isCompact_cylinderClosure.prod isCompact_Icc
  have hF'_cont : ContinuousOn
      (fun z : Spacetime3 ↦
        ⟪deriv (fun τ ↦ swirlVel P α (z.1, τ)) z.2, φ z⟫_ℝ +
          ⟪swirlVel P α z, deriv (fun τ ↦ φ (z.1, τ)) z.2⟫_ℝ) K :=
    ((hdt_v_cont.mono fun z (hz : z ∈ K) ↦
      ⟨mem_univ _, lt_of_le_of_lt (hz.2.2.trans (min_le_left _ _)) hT'_lt_T''⟩).inner
      (hφ_cd.continuousOn.mono fun z (hz : z ∈ K) ↦ ⟨hc hz.1, hab_I hz.2⟩)).add
      ((hv_cd.continuousOn.mono fun z (hz : z ∈ K) ↦
        ⟨mem_univ _, lt_of_le_of_lt (hz.2.2.trans (min_le_left _ _)) hT'_lt_T''⟩).inner
        (hdt_φ_cont.mono fun z (hz : z ∈ K) ↦ ⟨hc hz.1, hab_I hz.2⟩))
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont
  have hvs_cont : ContinuousOn (fun x ↦ swirlVel P α (x, s)) cylinderClosure :=
    (contDiff_swirlVel_space (P := P) (t := s) α
      (lt_of_le_of_lt hs.2 ht₁.2)).continuous.continuousOn.mono (subset_univ cylinderClosure)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := cylDomainMeas) (x₀ := s) (s := Ioo a b)
    (F := fun τ x ↦ ⟪swirlVel P α (x, τ), φ (x, τ)⟫_ℝ)
    (F' := fun τ x ↦
      ⟪deriv (fun u ↦ swirlVel P α (x, u)) τ, φ (x, τ)⟫_ℝ +
        ⟪swirlVel P α (x, τ), deriv (fun u ↦ φ (x, u)) τ⟫_ℝ)
    (Ioo_mem_nhds ha_lt hb_gt)
    (Filter.eventually_of_mem (Ioo_mem_nhds ha_lt hb_gt) fun τ hτ ↦
      ((((contDiff_swirlVel_space α
          ((hτ.2.trans_le (min_le_left _ _)).trans hT'_lt)).continuous.continuousOn.mono
        cylinderSet_subset_cylinderClosure).inner
        (hφ_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x hx ↦ ⟨hc (cylinderSet_subset_cylinderClosure hx),
            hab_I ⟨hτ.1.le, hτ.2.le⟩⟩))).aestronglyMeasurable
          measurableSet_cylinderSet))
    (integrableOn_cyl_of_continuousOn hc
      (((contDiff_swirlVel_space (P := P) (t := s) α
        (lt_of_le_of_lt hs.2 ht₁.2)).continuous.continuousOn.mono (subset_univ U)).inner
        (hφ_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hx ↦ ⟨hx, hIcc ⟨hs.1, hs.2.trans ht₁.2.le⟩⟩))))
    (((hdt_v_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ ↦ ⟨mem_univ _,
        lt_of_le_of_lt hs.2 (show t₁ < (T' + P.T) / 2 by linarith)⟩)).inner
      (hφ_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx ↦ ⟨hc hx, hIcc ⟨hs.1, hs.2.trans ht₁.2.le⟩⟩))).add
      (hvs_cont.inner
        (hdt_φ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hx ↦ ⟨hc hx, hIcc ⟨hs.1, hs.2.trans ht₁.2.le⟩⟩)))
      |>.aestronglyMeasurable isClosed_cylinderClosure.measurableSet |>.mono_measure
      (Measure.restrict_mono cylinderSet_subset_cylinderClosure le_rfl))
    (ae_restrict_mem measurableSet_cylinderSet |>.mono fun x hx τ hτ ↦
      (hM (x, τ) ⟨cylinderSet_subset_cylinderClosure hx, ⟨hτ.1.le, hτ.2.le⟩⟩).trans
        (le_max_right 0 M))
    (integrable_const (max 0 M))
    (ae_restrict_mem measurableSet_cylinderSet |>.mono fun x hx τ hτ ↦ by
      have hdiff_v : DifferentiableAt ℝ (fun u ↦ swirlVel P α (x, u)) τ :=
        ((contDiffOn_swirlVel_spacetime α hT''_lt).differentiableOn (by simp)
          |>.differentiableAt
          (hopen_v.mem_nhds ⟨mem_univ _,
            lt_of_lt_of_le (hτ.2.trans_le (min_le_left _ _)) (by linarith)⟩)).comp τ
            ((differentiableAt_const x).prodMk differentiableAt_id)
      have hdiff_φτ : DifferentiableAt ℝ (fun u ↦ φ (x, u)) τ :=
        ((hφ_cd.differentiableOn (by simp)).differentiableAt
          (hopen_φ.mem_nhds ⟨hc (cylinderSet_subset_cylinderClosure hx),
            hab_I ⟨hτ.1.le, hτ.2.le⟩⟩)).comp τ
            ((differentiableAt_const x).prodMk differentiableAt_id)
      exact by
        simpa [add_comm] using
          HasDerivAt.inner (𝕜 := ℝ) hdiff_v.hasDerivAt hdiff_φτ.hasDerivAt)).2

private lemma swirlVelExt_weakForm_deriv_eq (P : AnnularBump) (α : ℝ)
    {φ : Spacetime3 → Vec3} {U : Set Vec3} {I : Set ℝ}
    (hU : IsOpen U) (hc : cylinderClosure ⊆ U) (hI : IsOpen I) (hIcc : Icc 0 P.T ⊆ I)
    (hφ_cd : ContDiffOn ℝ ∞ φ (U ×ˢ I))
    (hφ_V : ∀ t ∈ Icc 0 P.T, (fun x ↦ φ (x, t)) ∈ scriptV)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 P.T) :
    EqOn
      (fun s ↦ ∫ x in cylinderSet,
        (⟪deriv (fun τ ↦ swirlVel P α (x, τ)) s, φ (x, s)⟫_ℝ +
          ⟪swirlVel P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ))
      (fun s ↦
        (∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ) -
        (∫ x in cylinderSet,
          velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
            (velGradOfField (fun y ↦ φ (y, s)) x)) +
        (∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ)) (Ioo 0 t₁) := by
  have hopen_φ : IsOpen (U ×ˢ I) := hU.prod hI
  have hdt_φ_cont : ContinuousOn
      (fun z : Spacetime3 ↦ deriv (fun τ ↦ φ (z.1, τ)) z.2) (U ×ˢ I) := by
    have hfd := ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuousOn_fderiv_of_isOpen
      hopen_φ le_rfl).clm_apply (continuousOn_const (c := ((0 : Vec3), (1 : ℝ))))
    refine hfd.congr fun z hz ↦ ?_
    have hdiff_q : DifferentiableAt ℝ φ (z.1, z.2) :=
      (hφ_cd.differentiableOn (by simp)).differentiableAt (hopen_φ.mem_nhds hz)
    have hline : HasDerivAt (fun τ : ℝ ↦ (z.1, τ)) ((0 : Vec3), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hdiff_q.hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
  intro s hs
  have hs_lt : s < P.T := hs.2.trans ht₁.2
  obtain ⟨_, hStokes⟩ := swirl_isClassicalNS_and_Stokes (P := P) (α := α)
  obtain ⟨hSt, hBdry⟩ := hStokes
  obtain ⟨_, _, _, hEq⟩ := hSt s ⟨hs.1.le, hs_lt⟩
  have hgrad0 : ∀ x : Vec3, ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := fun _ ↦ by simp [gradient]
  have hpt : ∀ x ∈ cylinderSet,
      ⟪deriv (fun τ ↦ swirlVel P α (x, τ)) s, φ (x, s)⟫_ℝ +
        ⟪swirlVel P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ =
        ⟪laplacian (fun y ↦ swirlVel P α (y, s)) x, φ (x, s)⟫_ℝ +
          ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ +
          ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ := by
    intro x hx
    have h1 := (hEq x hx).2
    rw [hgrad0, add_zero] at h1
    have h2 : deriv (fun τ ↦ swirlVel P α (x, τ)) s =
        laplacian (fun y ↦ swirlVel P α (y, s)) x + swirlForce P α (x, s) := by
      have h1' := sub_eq_iff_eq_add.mp h1
      abel_nf at h1' ⊢
      exact h1'
    rw [h2, inner_add_left, swirlVelExt_of_lt hs_lt]
  let ψs : scriptV := ⟨fun x ↦ φ (x, s), hφ_V s ⟨hs.1.le, hs_lt.le⟩⟩
  have hlap_ibp := setIntegral_inner_laplacian_eq_neg_velGradPairing_of_scriptV
    isOpen_univ (subset_univ _)
    ((contDiff_swirlVel_space α hs_lt).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    (hBdry s ⟨hs.1.le, hs_lt⟩) ψs
  have hlap_eq :
      ∫ x in cylinderSet, ⟪laplacian (fun y ↦ swirlVel P α (y, s)) x, φ (x, s)⟫_ℝ =
      -(∫ x in cylinderSet,
        velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
          (velGradOfField (fun y ↦ φ (y, s)) x)) := by
    change ∫ x in cylinderSet,
      ⟪laplacian (fun y ↦ swirlVel P α (y, s)) x, (ψs : Vec3 → Vec3) x⟫_ℝ = _
    rw [hlap_ibp]
    congr 1
    refine setIntegral_congr_ae measurableSet_cylinderSet ?_
    let vs : scriptV := ⟨fun x ↦ swirlVel P α (x, s), swirlVel_mem_scriptV P α hs.1.le hs_lt⟩
    have hw_eq : (swirlVelExtV P α s).1 = toCylH1ₗ vs := by
      simp [swirlVelExtV_def, hs.1.le, hs_lt, vs]
    rw [hw_eq]
    filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp
      (weakGrad_toCylH1ₗ_ae vs)] with x hx hx_mem
    rw [hx hx_mem]
  have hint1 : IntegrableOn
      (fun x ↦ ⟪laplacian (fun y ↦ swirlVel P α (y, s)) x, φ (x, s)⟫_ℝ)
      cylinderSet volume :=
    integrableOn_cyl_of_continuousOn hc
      ((((contDiff_swirlVel_space α hs_lt).contDiffOn.of_le
          (WithTop.coe_le_coe.mpr le_top)).continuousOn_laplacian
        isOpen_univ |>.mono (subset_univ _)).inner
        (hφ_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hx ↦ ⟨hx, hIcc ⟨hs.1.le, hs_lt.le⟩⟩)))
  have hint2 : IntegrableOn
      (fun x ↦ ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ) cylinderSet volume :=
    integrableOn_cyl_of_continuousOn hc
      (((contDiffOn_swirlForce_spacetime α
          (show (s + P.T) / 2 < P.T by linarith)).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ ↦ ⟨mem_univ _, show s < (s + P.T) / 2 by linarith⟩)).inner
        (hφ_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hx ↦ ⟨hx, hIcc ⟨hs.1.le, hs_lt.le⟩⟩)))
  have hint3 : IntegrableOn
      (fun x ↦ ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ) cylinderSet volume :=
    integrableOn_cyl_of_continuousOn hc
      ((((contDiff_swirlVel_space α hs_lt).continuous.continuousOn.mono
        (subset_univ _)).congr (fun _ _ ↦ swirlVelExt_of_lt hs_lt)).inner
        (hdt_φ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hx ↦ ⟨hx, hIcc ⟨hs.1.le, hs_lt.le⟩⟩)))
  have hdG_s :
      (∫ x in cylinderSet,
        (⟪deriv (fun τ ↦ swirlVel P α (x, τ)) s, φ (x, s)⟫_ℝ +
          ⟪swirlVel P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ)) =
      ∫ x in cylinderSet,
        (⟪laplacian (fun y ↦ swirlVel P α (y, s)) x, φ (x, s)⟫_ℝ +
          ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ +
          ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ) :=
    setIntegral_congr_fun measurableSet_cylinderSet hpt
  have hsplit_int :
      (∫ x in cylinderSet,
        (⟪laplacian (fun y ↦ swirlVel P α (y, s)) x, φ (x, s)⟫_ℝ +
          ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ +
          ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ)) =
      (∫ x in cylinderSet, ⟪laplacian (fun y ↦ swirlVel P α (y, s)) x, φ (x, s)⟫_ℝ) +
      (∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ) +
      (∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ) := by
    have h1 := integral_add (hint1.add hint2) hint3
    have h2 := integral_add hint1 hint2
    dsimp only [Pi.add_apply] at h1
    rw [h1, h2]
  dsimp only
  rw [hdG_s, hsplit_int, hlap_eq]
  rw [add_comm _ (∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ),
    ← add_assoc, ← sub_eq_add_neg]

private lemma swirlVelExt_weakForm_Ioo (P : AnnularBump) (α : ℝ)
    {φ : Spacetime3 → Vec3} {U : Set Vec3} {I : Set ℝ}
    (hU : IsOpen U) (hc : cylinderClosure ⊆ U) (hI : IsOpen I) (hIcc : Icc 0 P.T ⊆ I)
    (hφ_cd : ContDiffOn ℝ ∞ φ (U ×ˢ I))
    (hφ_V : ∀ t ∈ Icc 0 P.T, (fun x ↦ φ (x, t)) ∈ scriptV)
    (hint_vdtφ_t : Integrable
      (fun s ↦ ∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ)
      (timeIntervalMeas P.T))
    (hint_grad_t : Integrable
      (fun s ↦ ∫ x in cylinderSet,
        velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
          (velGradOfField (fun y ↦ φ (y, s)) x))
      (timeIntervalMeas P.T))
    (hint_fφ_t : Integrable
      (fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ)
      (timeIntervalMeas P.T))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 P.T) :
    -(∫ s in Ioo 0 t₁, ∫ x in cylinderSet,
        ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ) +
      (∫ s in Ioo 0 t₁, ∫ x in cylinderSet,
        velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
          (velGradOfField (fun y ↦ φ (y, s)) x)) =
    (∫ x in cylinderSet, ⟪swirlVel0 P α x, φ (x, 0)⟫_ℝ) +
      (∫ s in Ioo 0 t₁, ∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ) -
      (∫ x in cylinderSet, ⟪swirlVelExt P α (x, t₁), φ (x, t₁)⟫_ℝ) := by
  let G : ℝ → ℝ := fun s ↦ ∫ x in cylinderSet, ⟪swirlVel P α (x, s), φ (x, s)⟫_ℝ
  let dG : ℝ → ℝ := fun s ↦
    ∫ x in cylinderSet,
      (⟪deriv (fun τ ↦ swirlVel P α (x, τ)) s, φ (x, s)⟫_ℝ +
        ⟪swirlVel P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ)
  have hderiv_G : ∀ s ∈ uIcc 0 t₁, HasDerivAt G (dG s) s :=
    swirlVelExt_weakForm_hasDerivAt P α hU hc hI hIcc hφ_cd ht₁
  have hdG_eq : EqOn dG
      (fun s ↦
        (∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ) -
        (∫ x in cylinderSet,
          velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
            (velGradOfField (fun y ↦ φ (y, s)) x)) +
        (∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ)) (Ioo 0 t₁) :=
    swirlVelExt_weakForm_deriv_eq P α hU hc hI hIcc hφ_cd hφ_V ht₁
  have hvdtφ_on : IntegrableOn
      (fun s ↦ ∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ)
      (Ioo 0 P.T) volume := hint_vdtφ_t
  have hgrad_on : IntegrableOn
      (fun s ↦ ∫ x in cylinderSet,
        velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
          (velGradOfField (fun y ↦ φ (y, s)) x))
      (Ioo 0 P.T) volume := hint_grad_t
  have hfφ_on : IntegrableOn
      (fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ)
      (Ioo 0 P.T) volume := hint_fφ_t
  have hint_dG : IntervalIntegrable dG volume 0 t₁ := by
    have htot_ioo : IntegrableOn dG (Ioo 0 t₁) volume :=
      (((hvdtφ_on.sub hgrad_on).add hfφ_on).mono_set
        (Ioo_subset_Ioo_right ht₁.2.le)).congr_fun
        (fun s hs ↦ (hdG_eq hs).symm) measurableSet_Ioo
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁.1.le).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr htot_ioo)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_G hint_dG
  rw [intervalIntegral.integral_of_le ht₁.1.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hdG_eq,
    integral_add
      (f := fun s ↦
        (∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ) -
        (∫ x in cylinderSet,
          velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
            (velGradOfField (fun y ↦ φ (y, s)) x)))
      (g := fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ)
      ((hvdtφ_on.sub hgrad_on).mono_set (Ioo_subset_Ioo_right ht₁.2.le))
      (hfφ_on.mono_set (Ioo_subset_Ioo_right ht₁.2.le)),
    integral_sub
      (f := fun s ↦ ∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ)
      (g := fun s ↦ ∫ x in cylinderSet,
        velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
          (velGradOfField (fun y ↦ φ (y, s)) x))
      (hvdtφ_on.mono_set (Ioo_subset_Ioo_right ht₁.2.le))
      (hgrad_on.mono_set (Ioo_subset_Ioo_right ht₁.2.le))] at hftc
  have hG0 : G 0 = ∫ x in cylinderSet, ⟪swirlVel0 P α x, φ (x, 0)⟫_ℝ := rfl
  have hGt₁ : G t₁ = ∫ x in cylinderSet, ⟪swirlVelExt P α (x, t₁), φ (x, t₁)⟫_ℝ := by
    dsimp only [G]
    refine setIntegral_congr_fun measurableSet_cylinderSet fun x _ ↦ ?_
    rw [swirlVelExt_of_lt ht₁.2]
  rw [hG0, hGt₁] at hftc
  linarith

private lemma swirlVelExt_weakForm (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {φ : Spacetime3 → Vec3} (hφ : IsAdmissibleTestField P.T φ) :
    Integrable (fun z ↦ ⟪swirlForce P α z, φ z⟫_ℝ)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) ∧
    -(∫ t in Ioo 0 P.T, ∫ x in cylinderSet,
        ⟪swirlVelExt P α (x, t), deriv (fun s ↦ φ (x, s)) t⟫_ℝ) +
      (∫ t in Ioo 0 P.T, ∫ x in cylinderSet,
        velGradPairing (weakGrad (swirlVelExtV P α t).1 x) (velGradOfField (fun y ↦ φ (y, t)) x)) -
      (∫ t in Ioo 0 P.T, ∫ x in cylinderSet,
        convPairing (swirlVelExt P α (x, t)) (velGradOfField (fun y ↦ φ (y, t)) x)) =
      (∫ x in cylinderSet, ⟪swirlVel0 P α x, φ (x, 0)⟫_ℝ) +
      (∫ t in Ioo 0 P.T, ∫ x in cylinderSet, ⟪swirlForce P α (x, t), φ (x, t)⟫_ℝ) := by
  obtain ⟨⟨U, I, hU, hc, hI, hIcc, hφ_cd⟩, hφ_V, hφ_T⟩ := hφ
  have hint_fφ := integrable_force_inner_testField P hα0 hα1 hU hc hI hIcc hφ_cd
  refine ⟨hint_fφ, ?_⟩
  have hconv_int_zero :
      ∫ t in Ioo 0 P.T, ∫ x in cylinderSet,
        convPairing (swirlVelExt P α (x, t)) (velGradOfField (fun y ↦ φ (y, t)) x) = 0 := by
    rw [setIntegral_eq_zero_of_forall_eq_zero]
    exact fun s hs ↦ swirlVelExt_convective_zero_slice P α hφ_V hs
  rw [hconv_int_zero, sub_zero]
  have hint_fφ_t : Integrable
      (fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ)
      (timeIntervalMeas P.T) := by
    have hmp : MeasurePreserving (MeasurableEquiv.prodComm : Spacetime3 ≃ᵐ ℝ × Vec3)
        (cylDomainMeas.prod (timeIntervalMeas P.T))
        ((timeIntervalMeas P.T).prod cylDomainMeas) :=
      Measure.measurePreserving_swap
    have hint_fφ' : Integrable
        ((fun p : ℝ × Vec3 ↦ ⟪swirlForce P α (p.2, p.1), φ (p.2, p.1)⟫_ℝ) ∘
          ⇑MeasurableEquiv.prodComm)
        (cylDomainMeas.prod (timeIntervalMeas P.T)) := hint_fφ
    exact ((hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp hint_fφ'
      ).integral_prod_left
  have hint_vdtφ_t :=
    integrable_swirlVelExt_inner_deriv_testField P hα0 hα1 hU hc hI hIcc hφ_cd
  have hint_grad_t := integrable_grad_pairing_testField P hα0 hα1 hU hc hI hIcc hφ_cd
  let lhs_t : ℝ → ℝ := fun t₁ ↦
    -(∫ s in Ioo 0 t₁, ∫ x in cylinderSet,
        ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ) +
      (∫ s in Ioo 0 t₁, ∫ x in cylinderSet,
        velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
          (velGradOfField (fun y ↦ φ (y, s)) x))
  let rhs_t : ℝ → ℝ := fun t₁ ↦
    (∫ x in cylinderSet, ⟪swirlVel0 P α x, φ (x, 0)⟫_ℝ) +
      (∫ s in Ioo 0 t₁, ∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ) -
      (∫ x in cylinderSet, ⟪swirlVelExt P α (x, t₁), φ (x, t₁)⟫_ℝ)
  have heq_t : lhs_t =ᶠ[𝓝[<] P.T] rhs_t := by
    filter_upwards [Ioo_mem_nhdsLT P.T_pos] with t₁ ht₁
    exact swirlVelExt_weakForm_Ioo P α hU hc hI hIcc hφ_cd hφ_V
      hint_vdtφ_t hint_grad_t hint_fφ_t ht₁
  have hlim_vdtφ : Tendsto
      (fun t₁ ↦ ∫ s in Ioo 0 t₁, ∫ x in cylinderSet,
        ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ)
      (𝓝[<] P.T)
      (𝓝 (∫ s in Ioo 0 P.T, ∫ x in cylinderSet,
        ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ)) := by
    have hvdtφ_on : IntegrableOn
        (fun s ↦ ∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ)
        (Ioo 0 P.T) volume := hint_vdtφ_t
    have hint_icc : IntegrableOn
        (fun s ↦ ∫ x in cylinderSet, ⟪swirlVelExt P α (x, s), deriv (fun τ ↦ φ (x, τ)) s⟫_ℝ)
        (Icc 0 P.T) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioo).mpr hvdtφ_on
    have hcont_p : Tendsto
        (fun x ↦ ∫ s in Icc 0 x, ∫ x_1 in cylinderSet,
          ⟪swirlVelExt P α (x_1, s), deriv (fun τ ↦ φ (x_1, τ)) s⟫_ℝ)
        (𝓝[<] P.T)
        (𝓝 (∫ s in Icc 0 P.T, ∫ x_1 in cylinderSet,
          ⟪swirlVelExt P α (x_1, s), deriv (fun τ ↦ φ (x_1, τ)) s⟫_ℝ)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT P.T_pos]
      exact (intervalIntegral.continuousOn_primitive_Icc hint_icc P.T
        ⟨P.T_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
    rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo] at hcont_p
    refine hcont_p.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT P.T_pos] with t₁ ht₁
    rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
  have hlim_grad : Tendsto
      (fun t₁ ↦ ∫ s in Ioo 0 t₁, ∫ x in cylinderSet,
        velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
          (velGradOfField (fun y ↦ φ (y, s)) x))
      (𝓝[<] P.T)
      (𝓝 (∫ s in Ioo 0 P.T, ∫ x in cylinderSet,
        velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
          (velGradOfField (fun y ↦ φ (y, s)) x))) := by
    have hgrad_on : IntegrableOn
        (fun s ↦ ∫ x in cylinderSet,
          velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
            (velGradOfField (fun y ↦ φ (y, s)) x))
        (Ioo 0 P.T) volume := hint_grad_t
    have hint_icc : IntegrableOn
        (fun s ↦ ∫ x in cylinderSet,
          velGradPairing (weakGrad (swirlVelExtV P α s).1 x)
            (velGradOfField (fun y ↦ φ (y, s)) x))
        (Icc 0 P.T) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioo).mpr hgrad_on
    have hcont_p : Tendsto
        (fun x ↦ ∫ s in Icc 0 x, ∫ x_1 in cylinderSet,
          velGradPairing (weakGrad (swirlVelExtV P α s).1 x_1)
            (velGradOfField (fun y ↦ φ (y, s)) x_1))
        (𝓝[<] P.T)
        (𝓝 (∫ s in Icc 0 P.T, ∫ x_1 in cylinderSet,
          velGradPairing (weakGrad (swirlVelExtV P α s).1 x_1)
            (velGradOfField (fun y ↦ φ (y, s)) x_1))) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT P.T_pos]
      exact (intervalIntegral.continuousOn_primitive_Icc hint_icc P.T
        ⟨P.T_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
    rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo] at hcont_p
    refine hcont_p.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT P.T_pos] with t₁ ht₁
    rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
  have hlim_fφ : Tendsto
      (fun t₁ ↦ ∫ s in Ioo 0 t₁, ∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ)
      (𝓝[<] P.T)
      (𝓝 (∫ s in Ioo 0 P.T, ∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ)) := by
    have hfφ_on : IntegrableOn
        (fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ)
        (Ioo 0 P.T) volume := hint_fφ_t
    have hint_icc : IntegrableOn
        (fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ)
        (Icc 0 P.T) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioo).mpr hfφ_on
    have hcont_p : Tendsto
        (fun x ↦ ∫ s in Icc 0 x, ∫ x_1 in cylinderSet, ⟪swirlForce P α (x_1, s), φ (x_1, s)⟫_ℝ)
        (𝓝[<] P.T)
        (𝓝 (∫ s in Icc 0 P.T, ∫ x_1 in cylinderSet,
          ⟪swirlForce P α (x_1, s), φ (x_1, s)⟫_ℝ)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT P.T_pos]
      exact (intervalIntegral.continuousOn_primitive_Icc hint_icc P.T
        ⟨P.T_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
    rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo] at hcont_p
    refine hcont_p.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT P.T_pos] with t₁ ht₁
    rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
  let φH1 : ℝ → CylH1Ambient := testFieldH1Slice φ hU hc hIcc hφ_cd
  have hφH1_cont : ContinuousOn φH1 (Icc 0 P.T) :=
    continuousOn_testFieldH1Slice φ hU hc hI hIcc hφ_cd
  have hlim_bdry : Tendsto
      (fun t₁ ↦ ∫ x in cylinderSet, ⟪swirlVelExt P α (x, t₁), φ (x, t₁)⟫_ℝ)
      (𝓝[<] P.T) (𝓝 0) := by
    let γ : ℝ → CylL2 := fun s ↦ if hs : s ≤ P.T then swirlVelExtL2 P hα0 hα1 hs else 0
    have hcont_γ : ContinuousWithinAt γ (Ioo 0 P.T) P.T :=
      (swirlVelExtL2_continuousOn P hα0 hα1 P.T ⟨P.T_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
    have htend_γ : Tendsto γ (𝓝[<] P.T) (𝓝 (γ P.T)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT P.T_pos]
      exact hcont_γ
    let ψL2 : ℝ → CylL2 := fun s ↦ cylH1Value (φH1 s)
    have hcont_ψL2 : ContinuousOn ψL2 (Icc 0 P.T) :=
      cylH1Value.continuous.comp_continuousOn hφH1_cont
    have htend_ψL2 : Tendsto ψL2 (𝓝[<] P.T) (𝓝 (ψL2 P.T)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT P.T_pos]
      exact (hcont_ψL2 P.T ⟨P.T_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
    have hψT_zero : ψL2 P.T = 0 := by
      apply Lp.ext
      have hφT_eq : φH1 P.T =
          toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
            (contDiff_id.prodMk contDiff_const).contDiffOn
            (fun _ hx ↦ ⟨hx, hIcc ⟨P.T_pos.le, le_rfl⟩⟩)) := by
        simp [φH1, testFieldH1Slice_def, P.T_pos.le]
      change (cylH1Value (φH1 P.T) : Vec3 → Vec3) =ᵐ[cylDomainMeas] (0 : CylL2)
      rw [hφT_eq]
      filter_upwards [cylH1Value_toCylH1OfContDiff hU hc
        ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun _ hx ↦ ⟨hx, hIcc ⟨P.T_pos.le, le_rfl⟩⟩)),
        Lp.coeFn_zero Vec3 2 cylDomainMeas,
        ae_restrict_mem measurableSet_cylinderSet] with x h1 h2 hx
      rw [h1, h2, Pi.zero_apply]
      exact hφ_T x (cylinderSet_subset_cylinderClosure hx)
    have htend_ip : Tendsto (fun s ↦ ⟪γ s, ψL2 s⟫_ℝ) (𝓝[<] P.T) (𝓝 0) := by
      have h0 : ⟪γ P.T, ψL2 P.T⟫_ℝ = 0 := by rw [hψT_zero, inner_zero_right]
      rw [← h0]
      exact htend_γ.inner htend_ψL2
    refine htend_ip.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT P.T_pos] with s hs
    have hγs : γ s = swirlVelExtL2 P hα0 hα1 hs.2.le := by simp [γ, hs.2.le]
    have hφs_eq : φH1 s =
        toCylH1OfContDiff hU hc ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun _ hx ↦ ⟨hx, hIcc ⟨hs.1.le, hs.2.le⟩⟩)) := by
      simp [φH1, testFieldH1Slice_def, hs.1.le, hs.2.le]
    rw [hγs, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [swirlVelExtL2_coeFn_ae P hα0 hα1 hs.2.le,
      show (ψL2 s : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ φ (x, s) by
        change (cylH1Value (φH1 s) : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ φ (x, s)
        rw [hφs_eq]
        exact cylH1Value_toCylH1OfContDiff hU hc
          ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
            (contDiff_id.prodMk contDiff_const).contDiffOn
            (fun _ hx ↦ ⟨hx, hIcc ⟨hs.1.le, hs.2.le⟩⟩))] with x hx1 hx2
    rw [hx1, hx2, real_inner_comm]
  have hlim_lhs : Tendsto lhs_t (𝓝[<] P.T) (𝓝 (lhs_t P.T)) :=
    hlim_vdtφ.neg.add hlim_grad
  have hlim_rhs : Tendsto rhs_t (𝓝[<] P.T)
      (𝓝 ((∫ x in cylinderSet, ⟪swirlVel0 P α x, φ (x, 0)⟫_ℝ) +
        (∫ s in Ioo 0 P.T, ∫ x in cylinderSet, ⟪swirlForce P α (x, s), φ (x, s)⟫_ℝ) - 0)) :=
    (tendsto_const_nhds.add hlim_fφ).sub hlim_bdry
  have hfin := tendsto_nhds_unique (hlim_lhs.congr' heq_t) hlim_rhs
  dsimp only [lhs_t] at hfin
  linarith

/-- The extended pure-swirl velocity `swirlVelExt P α` is a Leray--Hopf weak solution on
$[0, T]$ with initial datum `swirlVel0 P α` and force `swirlForce P α`, satisfying
`\eqref{eq:weak-form}` and the energy inequality (`prop:extension`). -/
theorem swirlVelExt_isLerayHopfSolution (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsLerayHopfSolution P.T (swirlVel0 P α) (swirlForce P α) (swirlVelExt P α) := by
  refine ⟨P.T_pos, ?_, ?_, ?_, ?_, ?_, ?_, swirlVelExtV P α,
    swirlVelExtV_aestronglyMeasurable P α, swirlVelExtV_integrable_norm_sq P hα0 hα1,
    ?_, fun _ hφ ↦ swirlVelExt_weakForm P hα0 hα1 hφ,
    integrable_force_inner_swirlVelExt P hα0 hα1, ?_⟩
  · simpa [swirlVelExt_at_zero] using swirlVelExt_memLp_slice P hα0 hα1 P.T_pos.le
  · refine ⟨⟨swirlVelExtL2 P hα0 hα1 P.T_pos.le,
      swirlVelExtL2_mem_H P hα0 hα1 le_rfl P.T_pos.le⟩, ?_⟩
    filter_upwards [swirlVelExtL2_coeFn_ae P hα0 hα1 P.T_pos.le] with x hx
    rw [hx, swirlVelExt_of_lt P.T_pos]
    rfl
  · refine (aestronglyMeasurable_swirlVel P α).congr ?_
    have hae_prod : ∀ᵐ z ∂(cylDomainMeas.prod (timeIntervalMeas P.T)), z.2 < P.T :=
      (Measure.quasiMeasurePreserving_snd (μ := cylDomainMeas)
        (ν := timeIntervalMeas P.T)).ae ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ ht.2)
    filter_upwards [hae_prod] with z hz
    exact (swirlVelExt_of_lt hz).symm
  · let γ : ℝ → CylL2 := fun t ↦ if ht : t ≤ P.T then swirlVelExtL2 P hα0 hα1 ht else 0
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_norm.comp_continuousOn (swirlVelExtL2_continuousOn P hα0 hα1)))
    refine ⟨max 0 B, fun t ht ↦ ?_⟩
    have hγt : γ t = swirlVelExtL2 P hα0 hα1 ht.2 := by
      dsimp [γ]
      split_ifs with h
      · rfl
      · exact absurd ht.2 h
    refine ⟨⟨swirlVelExtL2 P hα0 hα1 ht.2, swirlVelExtL2_mem_H P hα0 hα1 ht.1 ht.2⟩,
      swirlVelExtL2_coeFn_ae P hα0 hα1 ht.2, ?_⟩
    have h1 := hB t ht
    rw [Function.comp_apply] at h1
    dsimp [γ] at h1
    rw [dite_eq_left_of_eq_true (eq_true ht.2), abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_right 0 B)
  · intro ψ
    let γ : ℝ → CylL2 := fun t ↦ if ht : t ≤ P.T then swirlVelExtL2 P hα0 hα1 ht else 0
    have hcont_ip : ContinuousOn (fun t ↦ ⟪γ t, ψ.1⟫_ℝ) (Icc 0 P.T) :=
      ((innerSL ℝ ψ.1).continuous.comp_continuousOn
        (swirlVelExtL2_continuousOn P hα0 hα1)).congr fun t _ ↦ real_inner_comm _ _
    refine hcont_ip.congr fun t ht ↦ ?_
    have hγt : γ t = swirlVelExtL2 P hα0 hα1 ht.2 := by
      dsimp [γ]
      split_ifs with h
      · rfl
      · exact absurd ht.2 h
    dsimp only
    rw [hγt, real_inner_comm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [swirlVelExtL2_coeFn_ae P hα0 hα1 ht.2] with x hx
    rw [hx, real_inner_comm]
  · filter_upwards with x
    exact swirlVelExt_of_lt P.T_pos
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact swirlVelExtV_coeFn_ae P α ht.1.le ht.2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact le_of_eq (swirlVelExt_energy_equality P hα0 hα1 ht.1 ht.2)

end Papers.arxiv_2608_11553
