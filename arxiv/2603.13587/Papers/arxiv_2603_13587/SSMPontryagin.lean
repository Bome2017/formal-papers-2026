module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.PontryaginMaxPrinciple

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2603_13587.APriori

/-!
# Pontryagin's Maximum Principle for Problem $(\mathbf{PS})$ (Theorem 3.2)

Specialization of the ensemble Pontryagin maximum principle (`pontryagin_maximum_principle`,
Theorem 3.1) to the continuous-time state-space model training problem $(\mathbf{PS})$ under
Assumption 2.1 (`SSMMainAssumption`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2603_13587.isSSMAdjointTrajectory_iff_isEnsembleAdjoint_toEnsembleProblem`.
* `Papers.arxiv_2603_13587.ssm_ensemblePMPAssumption`.
* `Papers.arxiv_2603_13587.ssm_pontryagin_maximum_principle`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`, Section 3):
Theorem 3.2 (`\label{thm:cont_max_prin_ps}`,
`main.tex:568-586`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal Interval InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Adjoint Bridge for Problem $(\mathbf{PS})$ -/

section AdjointBridge

private lemma hasFDerivAt_ssmDrift_x {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ matVec (S.A t ω u) y + S.B t ω u) (matVecLI (S.A t ω u)) x := by
  simpa only [← matVecLI_apply] using (matVecLI (S.A t ω u)).hasFDerivAt.add_const _

private lemma fderiv_ssmDrift_x {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ matVec (S.A t ω u) y + S.B t ω u) x = matVecLI (S.A t ω u) :=
  (hasFDerivAt_ssmDrift_x S t ω u x).fderiv

private lemma hasGradientAt_ssmRunningCost_x {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt
      (fun y ↦ S.α * ‖matVec S.C y - ssmTargetAt S ω t‖ ^ 2 + S.β * ‖u‖ ^ 2)
      ((2 * S.α) • matVec S.Cᵀ (matVec S.C x - ssmTargetAt S ω t)) x := by
  have hdiff : HasFDerivAt
      (fun y ↦ S.α * ‖matVec S.C y - ssmTargetAt S ω t‖ ^ 2 + S.β * ‖u‖ ^ 2)
      (S.α • (2 • (innerSL ℝ (matVec S.C x - ssmTargetAt S ω t)).comp (matVecLI S.C))) x := by
    simpa only [← matVecLI_apply] using
      ((((matVecLI S.C).hasFDerivAt.sub_const _).norm_sq).const_mul S.α).add_const _
  have heq : S.α • (2 • (innerSL ℝ (matVec S.C x - ssmTargetAt S ω t)).comp (matVecLI S.C)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((2 * S.α) • matVec S.Cᵀ (matVec S.C x - ssmTargetAt S ω t)) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, matVecLI_apply,
      inner_matVec_right, real_inner_smul_left]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, ← heq]
  exact hdiff

private lemma gradient_ssmRunningCost_x {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ S.α * ‖matVec S.C y - ssmTargetAt S ω t‖ ^ 2 + S.β * ‖u‖ ^ 2) x =
      (2 * S.α) • matVec S.Cᵀ (matVec S.C x - ssmTargetAt S ω t) :=
  (hasGradientAt_ssmRunningCost_x S t ω u x).gradient

/-- Equivalence between the pointwise SSM backward adjoint condition `IsSSMAdjointTrajectory` on
`↥S.Ω_set` and the general ensemble adjoint condition `IsEnsembleAdjoint` for
`S.toEnsembleProblem`. -/
theorem isSSMAdjointTrajectory_iff_isEnsembleAdjoint_toEnsembleProblem
    {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star p : ℝ → ↥S.Ω_set → EuclideanSpace ℝ (Fin n)} :
    (∀ ω : ↥S.Ω_set,
      IsSSMAdjointTrajectory S u_star ω.val (fun t ↦ x_star t ω) (fun t ↦ p t ω)) ↔
    IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p := by
  rw [isEnsembleAdjoint_iff, SSMProblem.toEnsembleProblem_T]
  simp only [isSSMAdjointTrajectory_iff, SSMProblem.toEnsembleProblem_g,
    SSMProblem.toEnsembleProblem_b, SSMProblem.toEnsembleProblem_L, ssmDrift_apply,
    ssmRunningCost_apply]
  have hg : ∀ ω : ↥S.Ω_set,
      -gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) (x_star S.T ω) = 0 := fun ω ↦ by
    have h0 : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) 0 (x_star S.T ω) := by
      simpa only [hasGradientAt_iff_hasFDerivAt, map_zero] using
        hasFDerivAt_const (0 : ℝ) (x_star S.T ω)
    rw [h0.gradient, neg_zero]
  have hrhs : ∀ (ω : ↥S.Ω_set) (t : ℝ),
      -((fderiv ℝ (fun y ↦ matVec (S.A t ω.val (u_star t)) y + S.B t ω.val (u_star t))
        (x_star t ω)).adjoint (p t ω)) +
      gradient (fun y ↦
        S.α * ‖matVec S.C y - ssmTargetAt S ω.val t‖ ^ 2 + S.β * ‖u_star t‖ ^ 2)
        (x_star t ω) =
      -matVec (S.A t ω.val (u_star t))ᵀ (p t ω) +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (x_star t ω) - ssmTargetAt S ω.val t) :=
    fun ω t ↦ by
      rw [fderiv_ssmDrift_x, adjoint_matVecLI, matVecLI_apply, gradient_ssmRunningCost_x]
  simp only [hg, hrhs, forall_and]

end AdjointBridge

/-! ### 2. Verification of `(A1)–(A6)` for Problem $(\mathbf{PS})$ -/

section VerifyAssumptions

private lemma ssm_admissible_norm_le {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMMainAssumption S M_out M_A M_B)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star : ℝ → ↥S.Ω_set → EuclideanSpace ℝ (Fin n)}
    (hx_adm : IsAdmissiblePair S.toEnsembleProblem u_star x_star) :
    ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.Ω_set, ‖x_star t ω‖ ≤ constMX S M_A M_B := by
  have hx_adm' := isAdmissiblePair_iff.mp hx_adm
  have hx_sol' := isEnsembleSolution_iff.mp hx_adm'.2.2.1
  rw [SSMProblem.toEnsembleProblem_T] at hx_sol'
  intro t ht ω
  have hssm : IsSSMStateTrajectory S u_star ω.val (fun s ↦ x_star s ω) := by
    rw [isSSMStateTrajectory_iff]
    refine ⟨hx_sol'.1 ω, ?_, ?_⟩
    · simpa only [SSMProblem.toEnsembleProblem_x₀] using hx_sol'.2.1 ω
    · simpa only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply] using hx_sol'.2.2 ω
  have heq := eqOn_ssmForwardSol_of_isSSMStateTrajectory S h hx_adm'.1 (S.hΩ_sub ω.prop) hssm ht
  rw [heq]
  exact norm_ssmForwardSol_le_constMX S h hx_adm'.1 ω.prop t ht

private lemma ssm_A_lip_u {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMMainAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))}
    (hω : ω ∈ S.Ω_tilde) {u u' : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) (hu' : u' ∈ S.U) :
    ‖S.A t ω u - S.A t ω u'‖ ≤ constGA S * ‖u - u'‖ := by
  obtain ⟨V_U, hV_open, hUV, hV_cd⟩ := h.exists_open_contDiff_u
  have hcd := (hV_cd t ht ω hω).1
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fderiv ℝ (fun v ↦ S.A t ω v))
    (fun v hv ↦ ((hcd.differentiableOn (by decide) v (hUV hv)).differentiableAt
      (hV_open.mem_nhds (hUV hv))).hasFDerivAt.hasFDerivWithinAt)
    (fun v hv ↦ h.norm_fderiv_A_le ht hω hv) h.convex_U hu' hu
  |>.trans_eq (by rw [norm_sub_rev])

private lemma ssm_B_lip_u {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMMainAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))}
    (hω : ω ∈ S.Ω_tilde) {u u' : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) (hu' : u' ∈ S.U) :
    ‖S.B t ω u - S.B t ω u'‖ ≤ constGB S * ‖u - u'‖ := by
  obtain ⟨V_U, hV_open, hUV, hV_cd⟩ := h.exists_open_contDiff_u
  have hcd := (hV_cd t ht ω hω).2
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fderiv ℝ (fun v ↦ S.B t ω v))
    (fun v hv ↦ ((hcd.differentiableOn (by decide) v (hUV hv)).differentiableAt
      (hV_open.mem_nhds (hUV hv))).hasFDerivAt.hasFDerivWithinAt)
    (fun v hv ↦ h.norm_fderiv_B_le ht hω hv) h.convex_U hu' hu
  |>.trans_eq (by rw [norm_sub_rev])

private lemma ssm_omega_lip {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMMainAssumption S M_out M_A M_B) :
    ∃ L_A ≥ 0, ∃ L_B ≥ 0, ∃ L_F ≥ 0,
      (∀ t ∈ Icc 0 S.T, ∀ u ∈ S.U, ∀ ω' ω'' : ↥S.Ω_set,
        ‖S.A t ω'.val u - S.A t ω''.val u‖ ≤ L_A * dist ω' ω'') ∧
      (∀ t ∈ Icc 0 S.T, ∀ u ∈ S.U, ∀ ω' ω'' : ↥S.Ω_set,
        ‖S.B t ω'.val u - S.B t ω''.val u‖ ≤ L_B * dist ω' ω'') ∧
      (∀ t ∈ Icc 0 S.T, ∀ ω' ω'' : ↥S.Ω_set,
        ‖ssmTargetAt S ω'.val t - ssmTargetAt S ω''.val t‖ ≤ L_F * dist ω' ω'') := by
  let K := Icc 0 S.T ×ˢ S.Ω_set ×ˢ S.U
  have hK_cmp : IsCompact K := isCompact_Icc.prod (h.isCompact_omega.prod h.isCompact_U)
  have hK_sub : K ⊆ Icc 0 S.T ×ˢ S.Ω_tilde ×ˢ S.U :=
    fun p hp ↦ ⟨hp.1, S.hΩ_sub hp.2.1, hp.2.2⟩
  obtain ⟨L_A', hLA'⟩ := hK_cmp.exists_bound_of_continuousOn (h.continuous_domega_A.mono hK_sub)
  obtain ⟨L_B', hLB'⟩ := hK_cmp.exists_bound_of_continuousOn (h.continuous_domega_B.mono hK_sub)
  have hdF_cont : ContinuousOn (fderiv ℝ S.F_target) S.Ω_set :=
    (h.contDiff_F.continuousOn_fderiv_of_isOpen h.isOpen_tilde le_rfl).mono S.hΩ_sub
  obtain ⟨L_F', hLF'⟩ := h.isCompact_omega.exists_bound_of_continuousOn hdF_cont
  let L_A : ℝ := max L_A' 0
  let L_B : ℝ := max L_B' 0
  let L_F : ℝ := max L_F' 0
  refine ⟨L_A, le_max_right _ _, L_B, le_max_right _ _, L_F, le_max_right _ _, ?_, ?_, ?_⟩
  · intro t ht u hu ω' ω''
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := L_A)
      (f' := fun η ↦ fderiv ℝ (fun ω ↦ S.A t ω u) η)
      (fun η hη ↦
        (h.differentiable_omega_A t ht η (S.hΩ_sub hη) u hu).hasFDerivAt.hasFDerivWithinAt)
      (fun η hη ↦ (hLA' (t, η, u) ⟨ht, hη, hu⟩).trans (le_max_left _ _))
      h.convex_omega ω''.prop ω'.prop
    simpa only [Subtype.dist_eq, dist_eq_norm] using hmv
  · intro t ht u hu ω' ω''
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := L_B)
      (f' := fun η ↦ fderiv ℝ (fun ω ↦ S.B t ω u) η)
      (fun η hη ↦
        (h.differentiable_omega_B t ht η (S.hΩ_sub hη) u hu).hasFDerivAt.hasFDerivWithinAt)
      (fun η hη ↦ (hLB' (t, η, u) ⟨ht, hη, hu⟩).trans (le_max_left _ _))
      h.convex_omega ω''.prop ω'.prop
    simpa only [Subtype.dist_eq, dist_eq_norm] using hmv
  · intro t ht ω' ω''
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := L_F)
      (f' := fderiv ℝ S.F_target)
      (fun η hη ↦ ((h.contDiff_F.differentiableOn (by decide) η (S.hΩ_sub hη)).differentiableAt
        (h.isOpen_tilde.mem_nhds (S.hΩ_sub hη))).hasFDerivAt.hasFDerivWithinAt)
      (fun η hη ↦ (hLF' η hη).trans (le_max_left _ _))
      h.convex_omega ω''.prop ω'.prop
    rw [ssmTargetAt_of_mem S ω'.val ht, ssmTargetAt_of_mem S ω''.val ht]
    refine (ContinuousMap.norm_coe_le_norm
      (S.F_target ω'.val - S.F_target ω''.val) ⟨t, ht⟩).trans ?_
    simpa only [Subtype.dist_eq, dist_eq_norm] using hmv

private lemma ssm_cont_omega_integral_le {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (s : ℝ → Set ℝ)
    (hs : ∀ t ∈ Icc 0 T, (s t).Nonempty ∧ ∀ y ∈ s t, y ≤ C) :
    (∫ t in (0 : ℝ)..T, sSup (s t)) ≤ T * C := by
  by_cases hi : IntervalIntegrable (fun t ↦ sSup (s t)) volume 0 T
  · calc ∫ t in (0 : ℝ)..T, sSup (s t)
        ≤ ∫ _ in (0 : ℝ)..T, C :=
          intervalIntegral.integral_mono_on hT hi intervalIntegrable_const fun t ht ↦
            csSup_le (hs t ht).1 (hs t ht).2
      _ = T * C := by simp [smul_eq_mul]
  · rw [intervalIntegral.integral_undef hi]
    exact mul_nonneg hT hC

private lemma ssm_measurable_b {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMMainAssumption S M_out M_A M_B) :
    Measurable (fun q : Icc 0 S.toEnsembleProblem.T × EuclideanSpace ℝ (Fin n) ×
        ↥S.toEnsembleProblem.U × ↥S.Ω_set ↦
      S.toEnsembleProblem.b q.1.1 q.2.1 q.2.2.1.1 q.2.2.2) := by
  have : CompactSpace ↥S.Ω_set := isCompact_iff_compactSpace.mp h.isCompact_omega
  let proj : Icc 0 S.toEnsembleProblem.T × EuclideanSpace ℝ (Fin n) ×
        ↥S.toEnsembleProblem.U × ↥S.Ω_set →
      ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) :=
    fun q ↦ (q.1.1, q.2.2.2.val, q.2.2.1.1)
  have hproj_cont : Continuous proj :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hproj_mem : ∀ q, proj q ∈ Icc 0 S.T ×ˢ S.Ω_tilde ×ˢ S.U := fun q ↦
    ⟨⟨q.1.2.1, q.1.2.2.trans_eq (SSMProblem.toEnsembleProblem_T S)⟩, S.hΩ_sub q.2.2.2.prop,
      (congrArg (q.2.2.1.1 ∈ ·) (SSMProblem.toEnsembleProblem_U S)).mp q.2.2.1.2⟩
  have hA_cont : Continuous
      (fun q : Icc 0 S.toEnsembleProblem.T × EuclideanSpace ℝ (Fin n) ×
          ↥S.toEnsembleProblem.U × ↥S.Ω_set ↦
        S.A q.1.1 q.2.2.2.val q.2.2.1.1) :=
    h.continuous_A.comp_continuous hproj_cont hproj_mem
  have hB_cont : Continuous
      (fun q : Icc 0 S.toEnsembleProblem.T × EuclideanSpace ℝ (Fin n) ×
          ↥S.toEnsembleProblem.U × ↥S.Ω_set ↦
        S.B q.1.1 q.2.2.2.val q.2.2.1.1) :=
    h.continuous_B.comp_continuous hproj_cont hproj_mem
  have hb_cont : Continuous
      (fun q : Icc 0 S.toEnsembleProblem.T × EuclideanSpace ℝ (Fin n) ×
          ↥S.toEnsembleProblem.U × ↥S.Ω_set ↦
        matVec (S.A q.1.1 q.2.2.2.val q.2.2.1.1) q.2.1 + S.B q.1.1 q.2.2.2.val q.2.2.1.1) :=
    (continuous_matVec.comp (hA_cont.prodMk (continuous_fst.comp continuous_snd))).add hB_cont
  simp only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply]
  exact hb_cont.measurable

private lemma ssm_measurable_L {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMMainAssumption S M_out M_A M_B) :
    Measurable (fun q : Icc 0 S.toEnsembleProblem.T × EuclideanSpace ℝ (Fin n) ×
        ↥S.toEnsembleProblem.U × ↥S.Ω_set ↦
      S.toEnsembleProblem.L q.1.1 q.2.1 q.2.2.1.1 q.2.2.2) := by
  have : CompactSpace ↥S.Ω_set := isCompact_iff_compactSpace.mp h.isCompact_omega
  have hF_cont : Continuous (fun ω : ↥S.Ω_set ↦ S.F_target ω.val) :=
    h.contDiff_F.continuousOn.comp_continuous continuous_subtype_val fun ω ↦ S.hΩ_sub ω.prop
  have htarget_cont : Continuous
      (fun q : Icc 0 S.toEnsembleProblem.T × EuclideanSpace ℝ (Fin n) ×
          ↥S.toEnsembleProblem.U × ↥S.Ω_set ↦
        ssmTargetAt S q.2.2.2.val q.1.1) := by
    let ι : Icc 0 S.toEnsembleProblem.T → Icc 0 S.T := fun t ↦
      ⟨t.1, ⟨t.2.1, t.2.2.trans_eq (SSMProblem.toEnsembleProblem_T S)⟩⟩
    have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
    have hcont : Continuous
        (fun q : Icc 0 S.toEnsembleProblem.T × EuclideanSpace ℝ (Fin n) ×
            ↥S.toEnsembleProblem.U × ↥S.Ω_set ↦
          S.F_target q.2.2.2.val (ι q.1)) :=
      continuous_eval.comp
        ((hF_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).prodMk
          (hι_cont.comp continuous_fst))
    refine hcont.congr fun q ↦ ?_
    have hq1 : q.1.1 ∈ Icc 0 S.T :=
      ⟨q.1.2.1, q.1.2.2.trans_eq (SSMProblem.toEnsembleProblem_T S)⟩
    exact (ssmTargetAt_of_mem S q.2.2.2.val hq1).symm
  have hCx_cont : Continuous
      (fun q : Icc 0 S.toEnsembleProblem.T × EuclideanSpace ℝ (Fin n) ×
          ↥S.toEnsembleProblem.U × ↥S.Ω_set ↦
        matVec S.C q.2.1) :=
    continuous_matVec.comp (continuous_const.prodMk (continuous_fst.comp continuous_snd))
  have hL_cont : Continuous
      (fun q : Icc 0 S.toEnsembleProblem.T × EuclideanSpace ℝ (Fin n) ×
          ↥S.toEnsembleProblem.U × ↥S.Ω_set ↦
        S.α * ‖matVec S.C q.2.1 - ssmTargetAt S q.2.2.2.val q.1.1‖ ^ 2 + S.β * ‖q.2.2.1.1‖ ^ 2) :=
    (continuous_const.mul ((hCx_cont.sub htarget_cont).norm.pow 2)).add
      (continuous_const.mul ((continuous_subtype_val.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).norm.pow 2))
  simp only [SSMProblem.toEnsembleProblem_L, ssmRunningCost_apply]
  exact hL_cont.measurable

/-- Verification of the general Pontryagin hypotheses `(A1)–(A6)` (`EnsemblePMPAssumption`)
for problem $(\mathbf{PS})$ realized as `S.toEnsembleProblem` under `SSMMainAssumption`, with
tube radius `δ = 1` and linear modulus of continuity `θ(r) = K_θ * r`. -/
theorem ssm_ensemblePMPAssumption {n m d d' : ℕ} {S : SSMProblem n m d d'} {M_out M_A M_B : ℝ}
    (h : SSMMainAssumption S M_out M_A M_B)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)} {x_star : ℝ → ↥S.Ω_set → EuclideanSpace ℝ (Fin n)}
    (hx_adm : IsAdmissiblePair S.toEnsembleProblem u_star x_star) :
    ∃ δ > 0, ∃ M > 0, ∃ θ : ℝ → ℝ,
      EnsemblePMPAssumption S.toEnsembleProblem u_star x_star δ M θ := by
  have : CompactSpace ↥S.Ω_set := isCompact_iff_compactSpace.mp h.isCompact_omega
  have hsep : TopologicalSpace.SeparableSpace ↥S.Ω_set := inferInstance
  have hcomp : CompleteSpace ↥S.Ω_set := h.isCompact_omega.isClosed.completeSpace_coe
  have hMA_pos : 0 < M_A := h.hM_A_pos
  have hMB_pos : 0 < M_B := h.hM_B_pos
  have hMout_pos : 0 < M_out := h.hM_out_pos
  have hα_pos : 0 < S.α := S.hα
  have hβ_pos : 0 < S.β := S.hβ
  have hT_pos : 0 < S.T := S.hT
  have hx_bd := ssm_admissible_norm_le h hx_adm
  obtain ⟨u₀, hu₀⟩ := h.nonempty_U
  obtain ⟨M_U', hMU'⟩ := h.isCompact_U.exists_bound_of_continuousOn continuousOn_id
  let M_U : ℝ := max M_U' 0
  have hMU_nonneg : 0 ≤ M_U := le_max_right _ _
  have hMU_bd : ∀ u ∈ S.U, ‖u‖ ≤ M_U := fun u hu ↦ (hMU' u hu).trans (le_max_left _ _)
  let R_x : ℝ := constMX S M_A M_B + 1
  have hRx_ge_one : 1 ≤ R_x := by linarith [h.constMX_pos]
  have hRx_pos : 0 < R_x := by linarith
  let R_out : ℝ := ‖S.C‖ * R_x + M_out
  have hRout_pos : 0 < R_out := by positivity
  have hx_ball_bd : ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.Ω_set,
      ∀ x ∈ Metric.ball (x_star t ω) 1, ‖x‖ ≤ R_x := by
    intro t ht ω x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc ‖x‖ = ‖(x - x_star t ω) + x_star t ω‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x_star t ω‖ + ‖x_star t ω‖ := norm_add_le _ _
      _ ≤ 1 + constMX S M_A M_B := add_le_add hx.le (hx_bd t ht ω)
      _ = R_x := add_comm _ _
  have hGA_nonneg : 0 ≤ constGA S := h.constGA_nonneg
  have hGB_nonneg : 0 ≤ constGB S := h.constGB_nonneg
  have ht2 : 0 ≤ constGA S * R_x + constGB S := by positivity
  have ht3 : 0 ≤ M_A * R_x + M_B := by positivity
  have ht4 : 0 ≤ 2 * S.α * ‖S.C‖ * R_out := by positivity
  have ht5 : 0 ≤ 2 * S.β * M_U := by positivity
  have ht6 : 0 ≤ S.α * R_out ^ 2 + S.β * M_U ^ 2 := by positivity
  have ht7 : 0 ≤ 2 * S.α * ‖S.C‖ ^ 2 := by positivity
  let M : ℝ :=
    M_A + (constGA S * R_x + constGB S) + (M_A * R_x + M_B) +
      (2 * S.α * ‖S.C‖ * R_out) + (2 * S.β * M_U) +
      (S.α * R_out ^ 2 + S.β * M_U ^ 2) + (2 * S.α * ‖S.C‖ ^ 2)
  have hM_pos : 0 < M := by linarith
  have hMA_le_M : M_A ≤ M := by linarith
  have hGA_le_M : constGA S ≤ M := by
    have hle : constGA S ≤ constGA S * R_x := le_mul_of_one_le_right hGA_nonneg hRx_ge_one
    linarith
  obtain ⟨L_A, hLA, L_B, hLB, L_F, hLF, hA_ω, hB_ω, hF_ω⟩ := ssm_omega_lip h
  let C_b : ℝ := L_A * R_x + L_B
  let C_L : ℝ := 2 * S.α * R_out * L_F
  have hCb_nonneg : 0 ≤ C_b := by positivity
  have hCL_nonneg : 0 ≤ C_L := by positivity
  let K_θ : ℝ := S.T * C_b + S.T * C_L
  have hKθ_nonneg : 0 ≤ K_θ := by positivity
  let θ : ℝ → ℝ := fun r ↦ K_θ * r
  have htarget_bd : ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.Ω_set, ‖ssmTargetAt S ω.val t‖ ≤ M_out :=
    fun t ht ω ↦ by
      rw [ssmTargetAt_of_mem S ω.val ht]
      exact (ContinuousMap.norm_coe_le_norm (S.F_target ω.val) ⟨t, ht⟩).trans
        (h.bound_out (S.F_target ω.val) (S.hF_maps (S.hΩ_sub ω.prop)))
  have hres_bd : ∀ t ∈ Icc 0 S.T, ∀ ω ω' : ↥S.Ω_set, ∀ x ∈ Metric.ball (x_star t ω) 1,
      ‖matVec S.C x - ssmTargetAt S ω'.val t‖ ≤ R_out := by
    intro t ht ω ω' x hx
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_matVec_le _ _).trans
        (mul_le_mul_of_nonneg_left (hx_ball_bd t ht ω x hx) (norm_nonneg _)))
      (htarget_bd t ht ω'))
  refine ⟨1, one_pos, M, hM_pos, θ, ?_⟩
  refine
    { hδ_pos := one_pos
      hM_pos := hM_pos
      complete_omega := hcomp
      separable_omega := hsep
      nonempty_U := by rw [SSMProblem.toEnsembleProblem_U]; exact h.nonempty_U
      closed_U := by rw [SSMProblem.toEnsembleProblem_U]; exact h.isCompact_U.isClosed
      measurable_b := ssm_measurable_b h
      measurable_L := ssm_measurable_L h
      measurable_g := by
        simp only [SSMProblem.toEnsembleProblem_g]
        exact measurable_const
      lip_b := ?_
      bound_b := ?_
      lip_L := ?_
      bound_L := ?_
      lip_g := fun _ _ _ _ _ ↦ by
        simp only [SSMProblem.toEnsembleProblem_g, sub_self, abs_zero]
        exact mul_nonneg hM_pos.le (norm_nonneg _)
      bound_g := fun _ _ _ ↦ by
        simp only [SSMProblem.toEnsembleProblem_g, abs_zero]
        exact hM_pos.le
      isModulus_theta := isModulusOfContinuity_mul_left hKθ_nonneg
      cont_omega_b := ?_
      cont_omega_L := ?_
      cont_omega_g := ?_
      diff_g := fun _ _ _ ↦ by
        simp only [SSMProblem.toEnsembleProblem_g]
        exact differentiableAt_const (0 : ℝ)
      continuousOn_grad_g := ?_
      contDiff_x_b := ?_
      contDiff_x_L := ?_
      lip_grad_b := ?_
      bound_grad_b := ?_
      lip_grad_L := ?_
      bound_grad_L := ?_ }
  · intro t ht ω x hx x' hx' u hu u' hu'
    rw [SSMProblem.toEnsembleProblem_T] at ht
    rw [SSMProblem.toEnsembleProblem_U] at hu hu'
    simp only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply]
    have hsplit : (matVec (S.A t ω.val u) x + S.B t ω.val u) -
        (matVec (S.A t ω.val u') x' + S.B t ω.val u') =
        matVec (S.A t ω.val u) (x - x') + matVec (S.A t ω.val u - S.A t ω.val u') x' +
          (S.B t ω.val u - S.B t ω.val u') := by
      rw [matVec_sub_right, matVec_sub_left]; abel
    rw [hsplit]
    have h1 : ‖matVec (S.A t ω.val u) (x - x')‖ ≤ M_A * ‖x - x'‖ :=
      (norm_matVec_le _ _).trans (mul_le_mul_of_nonneg_right
        (h.bound_A t ht ω.val (S.hΩ_sub ω.prop) u hu) (norm_nonneg _))
    have h2 : ‖matVec (S.A t ω.val u - S.A t ω.val u') x'‖ ≤ constGA S * R_x * ‖u - u'‖ := by
      refine (norm_matVec_le _ _).trans ?_
      calc ‖S.A t ω.val u - S.A t ω.val u'‖ * ‖x'‖
          ≤ (constGA S * ‖u - u'‖) * R_x :=
            mul_le_mul (ssm_A_lip_u h ht (S.hΩ_sub ω.prop) hu hu') (hx_ball_bd t ht ω x' hx')
              (norm_nonneg _) (by positivity)
        _ = constGA S * R_x * ‖u - u'‖ := by ring
    have h3 : ‖S.B t ω.val u - S.B t ω.val u'‖ ≤ constGB S * ‖u - u'‖ :=
      ssm_B_lip_u h ht (S.hΩ_sub ω.prop) hu hu'
    have hsum : ‖matVec (S.A t ω.val u) (x - x') +
        matVec (S.A t ω.val u - S.A t ω.val u') x' + (S.B t ω.val u - S.B t ω.val u')‖ ≤
        M_A * ‖x - x'‖ + (constGA S * R_x + constGB S) * ‖u - u'‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
        |>.trans_eq (by ring)
    have hx_le : M_A * ‖x - x'‖ ≤ M * ‖x - x'‖ :=
      mul_le_mul_of_nonneg_right hMA_le_M (norm_nonneg _)
    have hu_le : (constGA S * R_x + constGB S) * ‖u - u'‖ ≤ M * ‖u - u'‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  · intro t ht ω x hx u hu
    rw [SSMProblem.toEnsembleProblem_T] at ht
    rw [SSMProblem.toEnsembleProblem_U] at hu
    simp only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply]
    have hle : ‖matVec (S.A t ω.val u) x + S.B t ω.val u‖ ≤ M_A * R_x + M_B :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_matVec_le _ _).trans (mul_le_mul (h.bound_A t ht ω.val (S.hΩ_sub ω.prop) u hu)
          (hx_ball_bd t ht ω x hx) (norm_nonneg _) hMA_pos.le))
        (h.bound_B t ht ω.val (S.hΩ_sub ω.prop) u hu))
    linarith
  · intro t ht ω x hx x' hx' u hu u' hu'
    rw [SSMProblem.toEnsembleProblem_T] at ht
    rw [SSMProblem.toEnsembleProblem_U] at hu hu'
    simp only [SSMProblem.toEnsembleProblem_L, ssmRunningCost_apply]
    set r₁ := matVec S.C x - ssmTargetAt S ω.val t
    set r₂ := matVec S.C x' - ssmTargetAt S ω.val t
    have hr₁_le : ‖r₁‖ ≤ R_out := hres_bd t ht ω ω x hx
    have hr₂_le : ‖r₂‖ ≤ R_out := hres_bd t ht ω ω x' hx'
    have hdiff_r : ‖r₁ - r₂‖ ≤ ‖S.C‖ * ‖x - x'‖ := by
      have : r₁ - r₂ = matVec S.C (x - x') := by simp only [r₁, r₂, matVec_sub_right]; abel
      rw [this]; exact norm_matVec_le _ _
    have hsq_r : |‖r₁‖ ^ 2 - ‖r₂‖ ^ 2| ≤ 2 * R_out * ‖S.C‖ * ‖x - x'‖ := by
      rw [show ‖r₁‖ ^ 2 - ‖r₂‖ ^ 2 = (‖r₁‖ + ‖r₂‖) * (‖r₁‖ - ‖r₂‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc (‖r₁‖ + ‖r₂‖) * |‖r₁‖ - ‖r₂‖|
          ≤ (R_out + R_out) * ‖r₁ - r₂‖ :=
            mul_le_mul (add_le_add hr₁_le hr₂_le) (abs_norm_sub_norm_le r₁ r₂)
              (abs_nonneg _) (by positivity)
        _ ≤ (R_out + R_out) * (‖S.C‖ * ‖x - x'‖) :=
            mul_le_mul_of_nonneg_left hdiff_r (by positivity)
        _ = 2 * R_out * ‖S.C‖ * ‖x - x'‖ := by ring
    have hsq_u : |‖u‖ ^ 2 - ‖u'‖ ^ 2| ≤ 2 * M_U * ‖u - u'‖ := by
      rw [show ‖u‖ ^ 2 - ‖u'‖ ^ 2 = (‖u‖ + ‖u'‖) * (‖u‖ - ‖u'‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc (‖u‖ + ‖u'‖) * |‖u‖ - ‖u'‖|
          ≤ (M_U + M_U) * ‖u - u'‖ :=
            mul_le_mul (add_le_add (hMU_bd u hu) (hMU_bd u' hu')) (abs_norm_sub_norm_le u u')
              (abs_nonneg _) (by positivity)
        _ = 2 * M_U * ‖u - u'‖ := by ring
    have hcomb : |(S.α * ‖r₁‖ ^ 2 + S.β * ‖u‖ ^ 2) - (S.α * ‖r₂‖ ^ 2 + S.β * ‖u'‖ ^ 2)| ≤
        (2 * S.α * ‖S.C‖ * R_out) * ‖x - x'‖ + (2 * S.β * M_U) * ‖u - u'‖ := by
      rw [show (S.α * ‖r₁‖ ^ 2 + S.β * ‖u‖ ^ 2) - (S.α * ‖r₂‖ ^ 2 + S.β * ‖u'‖ ^ 2) =
        S.α * (‖r₁‖ ^ 2 - ‖r₂‖ ^ 2) + S.β * (‖u‖ ^ 2 - ‖u'‖ ^ 2) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hα_pos.le, abs_of_nonneg hβ_pos.le]
      calc S.α * |‖r₁‖ ^ 2 - ‖r₂‖ ^ 2| + S.β * |‖u‖ ^ 2 - ‖u'‖ ^ 2|
          ≤ S.α * (2 * R_out * ‖S.C‖ * ‖x - x'‖) + S.β * (2 * M_U * ‖u - u'‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hsq_r hα_pos.le)
              (mul_le_mul_of_nonneg_left hsq_u hβ_pos.le)
        _ = (2 * S.α * ‖S.C‖ * R_out) * ‖x - x'‖ + (2 * S.β * M_U) * ‖u - u'‖ := by ring
    have hx_le : (2 * S.α * ‖S.C‖ * R_out) * ‖x - x'‖ ≤ M * ‖x - x'‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hu_le : (2 * S.β * M_U) * ‖u - u'‖ ≤ M * ‖u - u'‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  · intro t ht ω x hx u hu
    rw [SSMProblem.toEnsembleProblem_T] at ht
    rw [SSMProblem.toEnsembleProblem_U] at hu
    simp only [SSMProblem.toEnsembleProblem_L, ssmRunningCost_apply]
    have h1 := hres_bd t ht ω ω x hx
    have h2 := hMU_bd u hu
    have hnonneg : 0 ≤ S.α * ‖matVec S.C x - ssmTargetAt S ω.val t‖ ^ 2 + S.β * ‖u‖ ^ 2 := by
      positivity
    rw [abs_of_nonneg hnonneg]
    have hle : S.α * ‖matVec S.C x - ssmTargetAt S ω.val t‖ ^ 2 + S.β * ‖u‖ ^ 2 ≤
        S.α * R_out ^ 2 + S.β * M_U ^ 2 := by gcongr
    linarith
  · intro ω ω' ω''
    rw [SSMProblem.toEnsembleProblem_T, SSMProblem.toEnsembleProblem_U]
    refine (ssm_cont_omega_integral_le hT_pos.le
      (mul_nonneg hCb_nonneg (dist_nonneg : 0 ≤ dist ω' ω'')) _ ?_).trans ?_
    · intro t ht
      refine ⟨⟨_, ⟨(x_star t ω, u₀), ⟨Metric.mem_ball_self one_pos, hu₀⟩, rfl⟩⟩, ?_⟩
      rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
      simp only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply]
      rw [show (matVec (S.A t ω'.val u) x + S.B t ω'.val u) -
          (matVec (S.A t ω''.val u) x + S.B t ω''.val u) =
          matVec (S.A t ω'.val u - S.A t ω''.val u) x + (S.B t ω'.val u - S.B t ω''.val u) by
        rw [matVec_sub_left]; abel]
      refine (norm_add_le _ _).trans ?_
      have hA_term : ‖matVec (S.A t ω'.val u - S.A t ω''.val u) x‖ ≤ L_A * R_x * dist ω' ω'' :=
        (norm_matVec_le _ _).trans (by
          calc ‖S.A t ω'.val u - S.A t ω''.val u‖ * ‖x‖
              ≤ (L_A * dist ω' ω'') * R_x :=
                mul_le_mul (hA_ω t ht u hu ω' ω'') (hx_ball_bd t ht ω x hx) (norm_nonneg _)
                  (by positivity)
            _ = L_A * R_x * dist ω' ω'' := by ring)
      have hB_term : ‖S.B t ω'.val u - S.B t ω''.val u‖ ≤ L_B * dist ω' ω'' :=
        hB_ω t ht u hu ω' ω''
      calc ‖matVec (S.A t ω'.val u - S.A t ω''.val u) x‖ + ‖S.B t ω'.val u - S.B t ω''.val u‖
          ≤ L_A * R_x * dist ω' ω'' + L_B * dist ω' ω'' := add_le_add hA_term hB_term
        _ = C_b * dist ω' ω'' := by dsimp [C_b]; ring
    · dsimp only [θ, K_θ]
      have h_nonneg : 0 ≤ S.T * C_L * dist ω' ω'' := by positivity
      linarith
  · intro ω ω' ω''
    rw [SSMProblem.toEnsembleProblem_T, SSMProblem.toEnsembleProblem_U]
    refine (ssm_cont_omega_integral_le hT_pos.le
      (mul_nonneg hCL_nonneg (dist_nonneg : 0 ≤ dist ω' ω'')) _ ?_).trans ?_
    · intro t ht
      refine ⟨⟨_, ⟨(x_star t ω, u₀), ⟨Metric.mem_ball_self one_pos, hu₀⟩, rfl⟩⟩, ?_⟩
      rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
      simp only [SSMProblem.toEnsembleProblem_L, ssmRunningCost_apply]
      set r₁ := matVec S.C x - ssmTargetAt S ω'.val t
      set r₂ := matVec S.C x - ssmTargetAt S ω''.val t
      rw [show (S.α * ‖r₁‖ ^ 2 + S.β * ‖u‖ ^ 2) - (S.α * ‖r₂‖ ^ 2 + S.β * ‖u‖ ^ 2) =
          S.α * ((‖r₁‖ + ‖r₂‖) * (‖r₁‖ - ‖r₂‖)) by ring,
        abs_mul, abs_of_nonneg hα_pos.le, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hdiff : ‖r₁ - r₂‖ ≤ L_F * dist ω' ω'' := by
        rw [show r₁ - r₂ = -(ssmTargetAt S ω'.val t - ssmTargetAt S ω''.val t) by
          simp only [r₁, r₂]; abel, norm_neg]
        exact hF_ω t ht ω' ω''
      calc S.α * ((‖r₁‖ + ‖r₂‖) * |‖r₁‖ - ‖r₂‖|)
          ≤ S.α * ((R_out + R_out) * (L_F * dist ω' ω'')) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add (hres_bd t ht ω ω' x hx)
              (hres_bd t ht ω ω'' x hx)) ((abs_norm_sub_norm_le r₁ r₂).trans hdiff)
              (abs_nonneg _) (by positivity)) hα_pos.le
        _ = C_L * dist ω' ω'' := by dsimp [C_L]; ring
    · dsimp only [θ, K_θ]
      have h_nonneg : 0 ≤ S.T * C_b * dist ω' ω'' := by positivity
      linarith
  · intro ω ω' ω''
    rw [SSMProblem.toEnsembleProblem_T]
    simp only [SSMProblem.toEnsembleProblem_g, sub_self, abs_zero]
    have hne : ((fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) ''
        Metric.ball (x_star S.T ω) 1).Nonempty :=
      ⟨0, x_star S.T ω, Metric.mem_ball_self one_pos, rfl⟩
    refine csSup_le hne ?_
    rintro y ⟨_, _, rfl⟩
    exact mul_nonneg hKθ_nonneg dist_nonneg
  · have hgrad_zero : ∀ p : EuclideanSpace ℝ (Fin n) × ↥S.Ω_set,
        gradient (fun y ↦ S.toEnsembleProblem.g y p.2) p.1 = 0 := fun p ↦ by
      simp only [SSMProblem.toEnsembleProblem_g]
      have h0 : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) 0 p.1 := by
        simpa only [hasGradientAt_iff_hasFDerivAt, map_zero] using hasFDerivAt_const (0 : ℝ) p.1
      exact h0.gradient
    simp_rw [hgrad_zero]
    exact continuousOn_const
  · intro t _ ω u _
    simp only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply]
    simp_rw [← matVecLI_apply]
    exact ((matVecLI (S.A t ω.val u)).contDiff.add contDiff_const).contDiffOn
  · intro t _ ω u _
    simp only [SSMProblem.toEnsembleProblem_L, ssmRunningCost_apply]
    simp_rw [← matVecLI_apply]
    have hsq : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖matVecLI S.C y - ssmTargetAt S ω.val t‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp ((matVecLI S.C).contDiff.sub contDiff_const)
    exact ((contDiff_const.mul hsq).add contDiff_const).contDiffOn
  · intro t ht ω x _ x' _ u hu u' hu'
    rw [SSMProblem.toEnsembleProblem_T] at ht
    rw [SSMProblem.toEnsembleProblem_U] at hu hu'
    simp only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply, fderiv_ssmDrift_x, ← map_sub,
      LinearIsometryEquiv.norm_map]
    calc ‖S.A t ω.val u - S.A t ω.val u'‖
        ≤ constGA S * ‖u - u'‖ := ssm_A_lip_u h ht (S.hΩ_sub ω.prop) hu hu'
      _ ≤ M * ‖u - u'‖ := mul_le_mul_of_nonneg_right hGA_le_M (norm_nonneg _)
      _ ≤ M * (‖x - x'‖ + ‖u - u'‖) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hM_pos.le
  · intro t ht ω x _ u hu
    rw [SSMProblem.toEnsembleProblem_T] at ht
    rw [SSMProblem.toEnsembleProblem_U] at hu
    simp only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply, fderiv_ssmDrift_x,
      LinearIsometryEquiv.norm_map]
    exact (h.bound_A t ht ω.val (S.hΩ_sub ω.prop) u hu).trans hMA_le_M
  · intro t _ ω x _ x' _ u _ u' _
    simp only [SSMProblem.toEnsembleProblem_L, ssmRunningCost_apply, gradient_ssmRunningCost_x]
    rw [← smul_sub, ← matVec_sub_right]
    have hsub : (matVec S.C x - ssmTargetAt S ω.val t) -
        (matVec S.C x' - ssmTargetAt S ω.val t) = matVec S.C (x - x') := by
      rw [matVec_sub_right]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hbd : 2 * S.α * ‖matVec S.Cᵀ (matVec S.C (x - x'))‖ ≤
        (2 * S.α * ‖S.C‖ ^ 2) * ‖x - x'‖ := by
      have h1 : ‖matVec S.Cᵀ (matVec S.C (x - x'))‖ ≤ ‖S.C‖ ^ 2 * ‖x - x'‖ :=
        (norm_matVec_le _ _).trans (by
          rw [norm_transpose_eq]
          calc ‖S.C‖ * ‖matVec S.C (x - x')‖
              ≤ ‖S.C‖ * (‖S.C‖ * ‖x - x'‖) :=
                mul_le_mul_of_nonneg_left (norm_matVec_le _ _) (norm_nonneg _)
            _ = ‖S.C‖ ^ 2 * ‖x - x'‖ := by ring)
      calc 2 * S.α * ‖matVec S.Cᵀ (matVec S.C (x - x'))‖
          ≤ 2 * S.α * (‖S.C‖ ^ 2 * ‖x - x'‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * S.α * ‖S.C‖ ^ 2) * ‖x - x'‖ := by ring
    have hcoeff : 2 * S.α * ‖S.C‖ ^ 2 ≤ M := by linarith
    calc 2 * S.α * ‖matVec S.Cᵀ (matVec S.C (x - x'))‖
        ≤ (2 * S.α * ‖S.C‖ ^ 2) * ‖x - x'‖ := hbd
      _ ≤ M * ‖x - x'‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ ≤ M * (‖x - x'‖ + ‖u - u'‖) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hM_pos.le
  · intro t ht ω x hx u _
    rw [SSMProblem.toEnsembleProblem_T] at ht
    simp only [SSMProblem.toEnsembleProblem_L, ssmRunningCost_apply, gradient_ssmRunningCost_x,
      norm_smul]
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖matVec S.Cᵀ (matVec S.C x - ssmTargetAt S ω.val t)‖ ≤ ‖S.C‖ * R_out :=
      (norm_matVec_le _ _).trans (by
        rw [norm_transpose_eq]
        exact mul_le_mul_of_nonneg_left (hres_bd t ht ω ω x hx) (norm_nonneg _))
    have hbd : 2 * S.α * ‖matVec S.Cᵀ (matVec S.C x - ssmTargetAt S ω.val t)‖ ≤
        2 * S.α * ‖S.C‖ * R_out :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    linarith

end VerifyAssumptions

/-! ### 3. Pontryagin's Maximum Principle for Problem $(\mathbf{PS})$ (Theorem 3.2) -/

/-- **Pontryagin's Maximum Principle for State-Space Model Training $(\mathbf{PS})$
(Theorem 3.2).** Under Assumption 2.1 (`SSMMainAssumption`), every $W^{1,1}$-local minimizer
`(u_star, x_star)` of `S.toEnsembleProblem` admits an adjoint trajectory `p : ℝ → ↥S.Ω_set →
ℝⁿ` solving the backward SSM adjoint ODE `IsSSMAdjointTrajectory` with uniform bound
`‖p t ω‖ ≤ constMP S M_out M_A M_B`, such that `u_star(t)` maximizes `ssmHamiltonian` over
`S.U` for a.e. `t ∈ [0, T]`. -/
theorem ssm_pontryagin_maximum_principle {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMMainAssumption S M_out M_A M_B)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)} {x_star : ℝ → ↥S.Ω_set → EuclideanSpace ℝ (Fin n)}
    (hmin : IsW11LocalMinimizer S.toEnsembleProblem u_star x_star) :
    ∃ p : ℝ → ↥S.Ω_set → EuclideanSpace ℝ (Fin n),
      (∀ ω : ↥S.Ω_set, AbsolutelyContinuousOnInterval (fun t ↦ p t ω) 0 S.T) ∧
      (∀ ω : ↥S.Ω_set,
        IsSSMAdjointTrajectory S u_star ω.val (fun t ↦ x_star t ω) (fun t ↦ p t ω)) ∧
      (∀ t ∈ Icc 0 S.T, Measurable (fun ω ↦ p t ω)) ∧
      (∀ ω : ↥S.Ω_set, ∀ t ∈ Icc 0 S.T, ‖p t ω‖ ≤ constMP S M_out M_A M_B) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 S.T),
        IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p t) u t) S.U (u_star t)) := by
  have hx_adm : IsAdmissiblePair S.toEnsembleProblem u_star x_star :=
    (isW11LocalMinimizer_iff.mp hmin).1
  have hx_adm' := isAdmissiblePair_iff.mp hx_adm
  have hx_sol' := isEnsembleSolution_iff.mp hx_adm'.2.2.1
  rw [SSMProblem.toEnsembleProblem_T] at hx_sol'
  obtain ⟨δ, _, M, _, θ, hPMP⟩ := ssm_ensemblePMPAssumption h hx_adm
  obtain ⟨p, hp_adj, hp_meas, _, hp_max⟩ := pontryagin_maximum_principle hmin hPMP
  rw [SSMProblem.toEnsembleProblem_T] at hp_meas
  rw [SSMProblem.toEnsembleProblem_T, SSMProblem.toEnsembleProblem_U] at hp_max
  have hp_ssm : ∀ ω : ↥S.Ω_set,
      IsSSMAdjointTrajectory S u_star ω.val (fun t ↦ x_star t ω) (fun t ↦ p t ω) :=
    isSSMAdjointTrajectory_iff_isEnsembleAdjoint_toEnsembleProblem.mpr hp_adj
  refine ⟨p, fun ω ↦ (isSSMAdjointTrajectory_iff.mp (hp_ssm ω)).1, hp_ssm, hp_meas, ?_, ?_⟩
  · intro ω t ht
    have hssm_x : IsSSMStateTrajectory S u_star ω.val (fun s ↦ x_star s ω) := by
      rw [isSSMStateTrajectory_iff]
      refine ⟨hx_sol'.1 ω, ?_, ?_⟩
      · simpa only [SSMProblem.toEnsembleProblem_x₀] using hx_sol'.2.1 ω
      · simpa only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply] using hx_sol'.2.2 ω
    have heq_x :=
      eqOn_ssmForwardSol_of_isSSMStateTrajectory S h hx_adm'.1 (S.hΩ_sub ω.prop) hssm_x
    have hp_fwd : IsSSMAdjointTrajectory S u_star ω.val
        (ssmForwardSol S h u_star hx_adm'.1 ω.val) (fun s ↦ p s ω) := by
      have hp' := isSSMAdjointTrajectory_iff.mp (hp_ssm ω)
      rw [isSSMAdjointTrajectory_iff]
      refine ⟨hp'.1, hp'.2.1, ?_⟩
      filter_upwards [hp'.2.2, ae_restrict_mem measurableSet_Icc] with s hs_deriv hs_mem
      simpa only [heq_x hs_mem] using hs_deriv
    have heq_p :=
      eqOn_ssmAdjointSol_of_isSSMAdjointTrajectory S h hx_adm'.1 (S.hΩ_sub ω.prop) hp_fwd ht
    rw [heq_p]
    exact norm_ssmAdjointSol_le_constMP S h hx_adm'.1 ω.prop t ht
  · filter_upwards [hp_max] with t ht
    simpa only [ssmHamiltonian_eq_ensembleHamiltonian] using ht

end Papers.arxiv_2603_13587
