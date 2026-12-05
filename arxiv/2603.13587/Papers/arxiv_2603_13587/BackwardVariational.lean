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

public import Papers.arxiv_2603_13587.ForwardVariational

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Backward Variational Regularity and $C^1$ Dependence in $\omega$ (Lemma 4.1 Part (3))

Uniform continuity in $\omega$, the backward first-order variational ODE, Fr\'echet
differentiability in $\omega$, and joint $C^1([0, T] \times \tilde{\Omega}; \mathbb{R}^n)$
regularity of the adjoint trajectory $p(t, \omega)$ for problem $(\mathbf{PS})$, proved under
standard Lean axioms.

## Main declarations

* `tendsto_ssmAdjointSol_uniform_omega`, `continuousOn_ssmAdjointSol_prod`: uniform continuity in
  $\omega$ and joint continuity of $p(t, \omega)$.
* `ssmVarAdjointField_caratheodory`, `ssmVarAdjointSol`, `hasDerivWithinAt_ssmVarAdjointSol`,
  `hasFDerivAt_omega_ssmAdjointSol`, `continuousOn_ssmVarAdjointSol_prod`,
  `contDiffOn_ssmAdjointSol`: backward variational ODE and $C^1$ regularity of $p(t, \omega)$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`):
Lemma 4.1 Part (3), Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

section BackwardVariational

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

private lemma uniform_omega_ssmAdjointSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    (∀ ε > 0, ∃ δ > 0, ∀ ω' ∈ S.Ω_tilde, ‖ω' - ω‖ < δ → ∀ t ∈ Icc 0 S.T,
        ‖ssmAdjointSol S h u hu ω' t - ssmAdjointSol S h u hu ω t‖ < ε) ∧
      Tendsto (fun ω' ↦ sSup ((fun t ↦
        ‖ssmAdjointSol S h u hu ω' t - ssmAdjointSol S h u hu ω t‖) '' Icc 0 S.T))
        (𝓝[S.Ω_tilde] ω) (𝓝 0) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  obtain ⟨M_p, hM_p⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmAdjointSol S h hu hω)
  let M_p' := max M_p 0
  let sx : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    sSup ((fun t ↦ ‖ssmForwardSol S h u hu ω' t - ssmForwardSol S h u hu ω t‖) '' Icc 0 S.T)
  let R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    (M_p' * (∫ s in (0 : ℝ)..S.T, ‖S.A s ω' (u s) - S.A s ω (u s)‖) +
      2 * S.α * S.T * ‖S.C‖ * (‖S.C‖ * sx ω' + ‖S.F_target ω' - S.F_target ω‖)) *
        Real.exp (S.T * M_A)
  have hA_t := tendsto_integral_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω
  have hsx_t := tendsto_ssmForwardSol_uniform_omega S h hu hω
  have hF_t : Tendsto (fun ω' ↦ ‖S.F_target ω' - S.F_target ω‖) (𝓝[S.Ω_tilde] ω) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun ω' ↦ ‖S.F_target ω' - S.F_target ω‖) S.Ω_tilde ω :=
      ((h.contDiff_F.continuousOn ω hω).sub (continuousWithinAt_const (b := S.F_target ω))).norm
    simpa only [sub_self, norm_zero] using hc.tendsto
  have hR : Tendsto R (𝓝[S.Ω_tilde] ω) (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_mul] using
      ((hA_t.const_mul M_p').add
        (((hsx_t.const_mul ‖S.C‖).add hF_t).const_mul (2 * S.α * S.T * ‖S.C‖))).mul_const
        (Real.exp (S.T * M_A))
  refine tendsto_uniform_and_sup_of_bound (S := S) hR ?_
  filter_upwards [self_mem_nhdsWithin] with ω' hω' t ht
  have hf_int := (ssmAdjointField_caratheodory S h hu hω
    (continuousOn_ssmForwardSol S h hu hω)).integrableOn_comp
    (continuousOn_ssmAdjointSol S h hu hω)
  have hgr := norm_sub_le_backward_full (f₂ := fun s _ ↦
      -matVec (S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω s) -
          ssmTargetAt S ω s)) h.hM_A_pos.le
    (ssmAdjointField_caratheodory S h hu hω' (continuousOn_ssmForwardSol S h hu hω'))
    (continuousOn_ssmAdjointSol S h hu hω') (continuousOn_ssmAdjointSol S h hu hω) hf_int
    (fun r hr ↦ by
      rw [ssmAdjointSol_terminal S h hu hω', zero_sub]
      exact ssmAdjointSol_eq_sub_intervalIntegral S h hu hω' r hr)
    (fun r hr ↦ by
      rw [ssmAdjointSol_terminal S h hu hω, zero_sub]
      exact ssmAdjointSol_eq_sub_intervalIntegral S h hu hω r hr) t ht
  rw [ssmAdjointSol_terminal S h hu hω', ssmAdjointSol_terminal S h hu hω,
    sub_self, norm_zero, zero_add] at hgr
  refine hgr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  have hint_A : IntervalIntegrable (fun s ↦ ‖S.A s ω' (u s) - S.A s ω (u s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω hω')
  have hint_f : IntervalIntegrable (fun s ↦
      ‖(-matVec (S.A s ω' (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
          (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω' s) -
            ssmTargetAt S ω' s)) -
        (-matVec (S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
          (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω s) -
            ssmTargetAt S ω s))‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmAdjointField_caratheodory S h hu hω'
        (continuousOn_ssmForwardSol S h hu hω')).integrableOn_comp
        (continuousOn_ssmAdjointSol S h hu hω)).sub hf_int).norm)
  let c_src : ℝ := 2 * S.α * ‖S.C‖ * (‖S.C‖ * sx ω' + ‖S.F_target ω' - S.F_target ω‖)
  have hmono := intervalIntegral.integral_mono_on S.hT.le hint_f
    ((hint_A.const_mul M_p').add (intervalIntegrable_const (c := c_src))) fun s hs ↦ by
      have heq : (-matVec (S.A s ω' (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω' s) -
              ssmTargetAt S ω' s)) -
          (-matVec (S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω s) -
              ssmTargetAt S ω s)) =
          -matVec (S.A s ω' (u s) - S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω' s -
              ssmForwardSol S h u hu ω s) - (ssmTargetAt S ω' s - ssmTargetAt S ω s)) := by
        simp only [Matrix.transpose_sub, matVec_sub_left, matVec_sub_right, smul_sub]
        abel
      rw [heq]
      have h1 : ‖-matVec (S.A s ω' (u s) - S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s)‖ ≤
          M_p' * ‖S.A s ω' (u s) - S.A s ω (u s)‖ := by
        rw [norm_neg]; refine (norm_matVec_le _ _).trans ?_
        rw [norm_transpose_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM_p s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have h2 : ‖(2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω' s -
            ssmForwardSol S h u hu ω s) - (ssmTargetAt S ω' s - ssmTargetAt S ω s))‖ ≤
          c_src := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hα])]
        dsimp only [c_src]
        rw [mul_assoc (2 * S.α)]
        refine mul_le_mul_of_nonneg_left ((norm_matVec_le _ _).trans ?_) (by linarith [S.hα])
        rw [norm_transpose_eq]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
          (norm_nonneg _)
        · refine (norm_matVec_le _ _).trans (mul_le_mul_of_nonneg_left
            (norm_sub_le_sSup_Icc (continuousOn_ssmForwardSol S h hu hω')
              (continuousOn_ssmForwardSol S h hu hω) hs) (norm_nonneg _))
        · rw [ssmTargetAt_def, ssmTargetAt_def, ← evalTargetAt_apply, ← evalTargetAt_apply,
            ← map_sub]
          exact ((evalTargetAt S s).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (norm_evalTargetAt_le S s))
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [intervalIntegral.integral_add (hint_A.const_mul M_p')
      (intervalIntegrable_const (c := c_src)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hmono
  linarith

/-- Uniform-in-$t$ continuity of `ssmAdjointSol S h u hu · t` in $\omega \in \tilde{\Omega}$. -/
theorem tendsto_ssmAdjointSol_uniform_omega (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    Tendsto (fun ω' ↦ sSup ((fun t ↦
      ‖ssmAdjointSol S h u hu ω' t - ssmAdjointSol S h u hu ω t‖) '' Icc 0 S.T))
      (𝓝[S.Ω_tilde] ω) (𝓝 0) :=
  (uniform_omega_ssmAdjointSol S h hu hω).2

/-- Joint continuity of `(t, ω) ↦ ssmAdjointSol S h u hu ω t` on `[0, T] × S.Ω_tilde`. -/
theorem continuousOn_ssmAdjointSol_prod (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmAdjointSol S h u hu p.2 p.1) (Icc 0 S.T ×ˢ S.Ω_tilde) :=
  continuousOn_prod_of_uniform_omega
    (fun _ hω ↦ continuousOn_ssmAdjointSol S h hu hω)
    (fun _ hω ↦ (uniform_omega_ssmAdjointSol S h hu hω).1)

/-- The backward variational ODE vector field is $L^1$-Carath\'eodory-Lipschitz on `[0, T]` with
constant weight `M_A`. -/
theorem ssmVarAdjointField_caratheodory (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t (z : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ]
          EuclideanSpace ℝ (Fin n)) ↦
        -((matVecLI (S.A t ω (u t))ᵀ).comp z) +
          (-((matVecApplyCLM (ssmAdjointSol S h u hu ω t)).comp
            (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A t η (u t)) ω))) +
            (2 * S.α) • (matVecLI S.Cᵀ).comp
              ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω t) -
                (evalTargetAt S t).comp (fderiv ℝ S.F_target ω))))
      0 S.T (fun _ ↦ M_A) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  let E_var := C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin n)
  let compOp := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let compOp_d'n := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin d')) (EuclideanSpace ℝ (Fin n))
  let compOp_nd' := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d'))
  let compTr := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)
  have htr_dA : ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦ transposeCLM.comp (fderiv ℝ (fun η ↦ S.A p.1 η p.2.2) p.2.1))
      (Icc 0 S.T ×ˢ S.Ω_tilde ×ˢ S.U) :=
    (compTr transposeCLM).continuous.comp_continuousOn h.continuous_domega_A
  have hg₁ := (integrableOn_matVecApplyCLM_comp h
    (continuousOn_ssmAdjointSol S h hu hω) htr_dA hu'.1 hu'.2 hω).neg
  have hF_t : ContinuousOn (fun t ↦ (evalTargetAt S t).comp (fderiv ℝ S.F_target ω))
      (Icc 0 S.T) :=
    (continuousOn_evalTargetAt_comp_fderiv_F h).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hω⟩
  have hg₂_cont : ContinuousOn (fun t ↦ (2 * S.α) • (matVecLI S.Cᵀ).comp
      ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω t) -
        (evalTargetAt S t).comp (fderiv ℝ S.F_target ω))) (Icc 0 S.T) :=
    (continuousOn_const (c := (2 * S.α : ℝ))).smul
      ((compOp_d'n (matVecLI S.Cᵀ)).continuous.comp_continuousOn
        (((compOp_nd' (matVecLI S.C)).continuous.comp_continuousOn
          (continuousOn_ssmVarForwardSol S h hu hω)).sub hF_t))
  change ODE.IsCaratheodoryLipschitzOn
    (fun t z ↦ (-(compOp (matVecLI (S.A t ω (u t))ᵀ))) z +
      (-((matVecApplyCLM (ssmAdjointSol S h u hu ω t)).comp
        (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A t η (u t)) ω))) +
        (2 * S.α) • (matVecLI S.Cᵀ).comp
          ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω t) -
            (evalTargetAt S t).comp (fderiv ℝ S.F_target ω))))
    0 S.T (fun _ ↦ M_A)
  simpa only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, neg_apply, transposeCLM_apply] using
    isCaratheodoryLipschitzOn_linear_bound S.hT.le h.hM_A_pos.le
    ((compOp.continuous.comp
      (matVecLI.continuous.comp transposeCLM.continuous)).neg.comp_aestronglyMeasurable
      (aesm_domRestrict (continuousOn_slice_Icc_U h.continuous_A hω) hu'.1 hu'.2))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simp only [Function.comp_apply, Pi.neg_apply, norm_neg]
        exact (norm_compL_apply_le _).trans (by
          rw [matVecLI.norm_map, transposeCLM_apply, norm_transpose_eq]
          exact h.bound_A t ht ω hω (u t) (hu'.2 t ht)))
    (hg₁.add hg₂_cont.integrableOn_Icc)

/-- Unique Carath\'eodory solution of the backward first-order variational ODE on `[0, T]` with
terminal value `0` at `T` (extended by `0` off `S.Ω_tilde`). -/
noncomputable def ssmVarAdjointSol (h : SSMMainAssumption S M_out M_A M_B)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : IsAdmissibleControl S.toEnsembleProblem u)
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  @dite _ (ω ∈ S.Ω_tilde) (Classical.propDecidable _)
    (fun hω ↦ (ssmVarAdjointField_caratheodory S h hu hω).backwardSol 0 t) (fun _ ↦ 0)

/-- On `S.Ω_tilde`, `ssmVarAdjointSol` equals the Carathéodory `backwardSol` of
`ssmVarAdjointField_caratheodory`. -/
theorem ssmVarAdjointSol_eq_backwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    ssmVarAdjointSol S h u hu ω =
      (ssmVarAdjointField_caratheodory S h hu hω).backwardSol 0 := by
  ext t h_dir; dsimp only [ssmVarAdjointSol]; rw [dite_eq_left hω]

/-- Terminal value `ssmVarAdjointSol S h u hu ω S.T = 0` for `ω ∈ S.Ω_tilde`. -/
@[simp]
theorem ssmVarAdjointSol_terminal (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    ssmVarAdjointSol S h u hu ω S.T = 0 := by
  rw [ssmVarAdjointSol_eq_backwardSol S h hu hω, ODE.IsCaratheodoryLipschitzOn.backwardSol_terminal]

/-- Continuity in `t ∈ [0, T]` of `ssmVarAdjointSol S h u hu ω`. -/
theorem continuousOn_ssmVarAdjointSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    ContinuousOn (ssmVarAdjointSol S h u hu ω) (Icc 0 S.T) :=
  (ssmVarAdjointSol_eq_backwardSol S h hu hω).symm ▸
    (ssmVarAdjointField_caratheodory S h hu hω).continuousOn_backwardSol 0

/-- Integral characterization of `ssmVarAdjointSol` on `[0, T]`. -/
theorem ssmVarAdjointSol_eq_sub_intervalIntegral (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    ∀ t ∈ Icc 0 S.T, ssmVarAdjointSol S h u hu ω t =
      -∫ s in t..S.T,
        (-((matVecLI (S.A s ω (u s))ᵀ).comp (ssmVarAdjointSol S h u hu ω s)) +
          (-((matVecApplyCLM (ssmAdjointSol S h u hu ω s)).comp
            (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A s η (u s)) ω))) +
            (2 * S.α) • (matVecLI S.Cᵀ).comp
              ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω s) -
                (evalTargetAt S s).comp (fderiv ℝ S.F_target ω)))) := fun t ht ↦ by
  rw [ssmVarAdjointSol_eq_backwardSol S h hu hω]
  simpa only [zero_sub] using
    (ssmVarAdjointField_caratheodory S h hu hω).backwardSol_eq_sub_intervalIntegral 0 t ht

private lemma ssmVarAdjointSol_apply_eq_sub_intervalIntegral
    (h : SSMMainAssumption S M_out M_A M_B) {u} (hu : IsAdmissibleControl S.toEnsembleProblem u)
    {ω} (hω : ω ∈ S.Ω_tilde) (h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ∀ t ∈ Icc 0 S.T, ssmVarAdjointSol S h u hu ω t h_dir =
      -∫ s in t..S.T,
        (-matVec (S.A s ω (u s))ᵀ (ssmVarAdjointSol S h u hu ω s h_dir) +
          (-matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmVarForwardSol S h u hu ω s h_dir) -
              evalTargetAt S s (fderiv ℝ S.F_target ω h_dir)))) := by
  intro t ht
  have hint := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
    ((ssmVarAdjointField_caratheodory S h hu hω).integrableOn_comp
      (continuousOn_ssmVarAdjointSol S h hu hω))).mono_set
    (uIcc_subset_uIcc_right (uIcc_of_le S.hT.le ▸ ht))
  have hev := congrArg (fun T ↦ T h_dir) (ssmVarAdjointSol_eq_sub_intervalIntegral S h hu hω t ht)
  rw [neg_apply, ContinuousLinearMap.intervalIntegral_apply hint h_dir] at hev
  simpa only [add_apply, neg_apply, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, matVecLI_apply, matVecApplyCLM_apply,
    transposeCLM_apply] using hev

/-- When `u` is continuous on `[0, T]`, `ssmVarAdjointSol` satisfies the backward variational ODE
everywhere on `[0, T]` as a derivative within `[0, T]`. -/
theorem hasDerivWithinAt_ssmVarAdjointSol (h : SSMMainAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) {ω} (hω : ω ∈ S.Ω_tilde) :
    ∀ t ∈ Icc 0 S.T, HasDerivWithinAt (ssmVarAdjointSol S h u
      (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω)
      (-((matVecLI (S.A t ω (u t))ᵀ).comp (ssmVarAdjointSol S h u
          (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t)) +
        (-((matVecApplyCLM (ssmAdjointSol S h u
          (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t)).comp
          (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A t η (u t)) ω))) +
          (2 * S.α) • (matVecLI S.Cᵀ).comp
            ((matVecLI S.C).comp (ssmVarForwardSol S h u
              (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t) -
              (evalTargetAt S t).comp (fderiv ℝ S.F_target ω)))) (Icc 0 S.T) t := by
  let hu := isAdmissibleControl_of_continuousOn hu_cont hu_U
  let compOp := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let compOp_d'n := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin d')) (EuclideanSpace ℝ (Fin n))
  let compOp_nd' := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d'))
  let compA := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (Matrix (Fin n) (Fin n) ℝ) (EuclideanSpace ℝ (Fin n))
  let compTr := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)
  have hrhs_raw := (compOp.continuous₂.comp_continuousOn
      ((matVecLI.continuous.comp_continuousOn (transposeCLM.continuous.comp_continuousOn
        ((continuousOn_slice_Icc_U h.continuous_A hω).comp (continuousOn_id.prodMk hu_cont)
          fun t ht ↦ ⟨ht, hu_U t ht⟩))).prodMk
        (continuousOn_ssmVarAdjointSol S h hu hω))).neg.add
      (((compA.continuous₂.comp_continuousOn
        ((matVecApplyCLM.continuous.comp_continuousOn
          (continuousOn_ssmAdjointSol S h hu hω)).prodMk
          ((compTr transposeCLM).continuous.comp_continuousOn
            ((continuousOn_slice_Icc_U h.continuous_domega_A hω).comp
              (continuousOn_id.prodMk hu_cont) fun t ht ↦ ⟨ht, hu_U t ht⟩)))).neg).add
        ((continuousOn_const (c := (2 * S.α : ℝ))).smul
          ((compOp_d'n (matVecLI S.Cᵀ)).continuous.comp_continuousOn
            (((compOp_nd' (matVecLI S.C)).continuous.comp_continuousOn
              (continuousOn_ssmVarForwardSol S h hu hω)).sub
              ((continuousOn_evalTargetAt_comp_fderiv_F h).comp
                (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hω⟩)))))
  have hrhs : ContinuousOn (fun t ↦
      -((matVecLI (S.A t ω (u t))ᵀ).comp (ssmVarAdjointSol S h u hu ω t)) +
        (-((matVecApplyCLM (ssmAdjointSol S h u hu ω t)).comp
          (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A t η (u t)) ω))) +
          (2 * S.α) • (matVecLI S.Cᵀ).comp
            ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω t) -
              (evalTargetAt S t).comp (fderiv ℝ S.F_target ω)))) (Icc 0 S.T) :=
    hrhs_raw.congr fun t _ ↦ by
      dsimp only [compOp, compOp_d'n, compOp_nd', compA, compTr, id]
      simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply', Pi.sub_apply,
        uncurry_apply_pair, ContinuousLinearMap.compL_apply, transposeCLM_apply]
  exact fun t ht ↦ (hasDerivWithinAt_intervalIntegral_left_Icc S.hT hrhs 0 t ht).congr
    (fun r hr ↦ by rw [zero_sub]; exact ssmVarAdjointSol_eq_sub_intervalIntegral S h hu hω r hr)
    (by rw [zero_sub]; exact ssmVarAdjointSol_eq_sub_intervalIntegral S h hu hω t ht)

/-- For every admissible control `u`, `ω ∈ S.Ω_tilde`, and `t ∈ [0, T]`, `ssmAdjointSol` is
Fr\'echet differentiable with respect to `ω` with derivative `ssmVarAdjointSol S h u hu ω t`. -/
theorem hasFDerivAt_omega_ssmAdjointSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    HasFDerivAt (fun ω' ↦ ssmAdjointSol S h u hu ω' t) (ssmVarAdjointSol S h u hu ω t) ω := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp h.isOpen_tilde ω hω
  obtain ⟨M_p, hM_p⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmAdjointSol S h hu hω)
  obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmVarAdjointSol S h hu hω)
  let M_p' := max M_p 0
  let M_w' := max M_w 0
  let rx : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun h_dir ↦
    sSup ((fun s ↦ ‖ssmForwardSol S h u hu (ω + h_dir) s - ssmForwardSol S h u hu ω s -
      ssmVarForwardSol S h u hu ω s h_dir‖ / ‖h_dir‖) '' Icc 0 S.T)
  let R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun h_dir ↦
    (M_p' * (∫ s in (0 : ℝ)..S.T, ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
        fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ / ‖h_dir‖) +
      M_w' * (∫ s in (0 : ℝ)..S.T, ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖) +
      2 * S.α * S.T * ‖S.C‖ * (‖S.C‖ * rx h_dir +
        ‖S.F_target (ω + h_dir) - S.F_target ω - fderiv ℝ S.F_target ω h_dir‖ / ‖h_dir‖)) *
      Real.exp (S.T * M_A)
  have hrx_t : Tendsto rx (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := (hasFDerivAt_uniform_ssmForwardSol S h hu hω).1 (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun h_dir hh0 hh_d ↦ ?_⟩
    have hpos := norm_pos_iff.mpr hh0
    have hle : rx h_dir ≤ ε / 2 := csSup_le ((nonempty_Icc.mpr S.hT.le).image _) (by
      rintro _ ⟨s, hs, rfl⟩
      rw [div_le_iff₀ hpos]
      exact hball h_dir (dist_zero_right h_dir ▸ hh_d) s hs)
    have hnn : 0 ≤ rx h_dir :=
      (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans
        (le_csSup ⟨ε / 2, by
          rintro _ ⟨s, hs, rfl⟩; rw [div_le_iff₀ hpos]
          exact hball h_dir (dist_zero_right h_dir ▸ hh_d) s hs⟩
          ⟨0, left_mem_Icc.mpr S.hT.le, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  have hF_diff : HasFDerivAt S.F_target (fderiv ℝ S.F_target ω) ω :=
    ((h.contDiff_F.differentiableOn one_ne_zero ω hω).differentiableAt
      (h.isOpen_tilde.mem_nhds hω)).hasFDerivAt
  have hadd_nhds : Tendsto
      (fun h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦ ω + h_dir)
      (𝓝[≠] 0) (𝓝[S.Ω_tilde] ω) := by
    rw [nhdsWithin_eq_nhds.mpr (h.isOpen_tilde.mem_nhds hω)]
    simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := ω)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds
        (a := (0 : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))) (s := ({0}ᶜ : Set _))))
  have hR_A := tendsto_norm_fderiv_diff_div h h.differentiable_omega_A h.continuous_domega_A
    hu'.1 hu'.2 hω h.continuous_A
  have hR_dA := (tendsto_integral_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω).comp
    hadd_nhds
  have hR_F := tendsto_fderiv_rem_div hF_diff
  have hR : Tendsto R (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero, mul_zero, zero_mul] using
      (((hR_A.const_mul M_p').add (hR_dA.const_mul M_w')).add
        (((hrx_t.const_mul ‖S.C‖).add hR_F).const_mul (2 * S.α * S.T * ‖S.C‖))).mul_const
        (Real.exp (S.T * M_A))
  refine (hasFDerivAt_uniform_of_bound (S := S) hr₀ hR fun h_dir hpos hh r hr ↦ ?_).2 t ht
  have hωh : ω + h_dir ∈ S.Ω_tilde := hr₀_sub (by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hh)
  let p₁ := ssmAdjointSol S h u hu (ω + h_dir)
  let p₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    ssmAdjointSol S h u hu ω s + ssmVarAdjointSol S h u hu ω s h_dir
  let f₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s p ↦
    -matVec (S.A s (ω + h_dir) (u s))ᵀ p +
      (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu (ω + h_dir) s) -
        ssmTargetAt S (ω + h_dir) s)
  let f₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s _ ↦
    (-matVec (S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω s) - ssmTargetAt S ω s)) +
      (-matVec (S.A s ω (u s))ᵀ (ssmVarAdjointSol S h u hu ω s h_dir) +
        (-matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s) +
          (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmVarForwardSol S h u hu ω s h_dir) -
            evalTargetAt S s (fderiv ℝ S.F_target ω h_dir))))
  have hf_int := (ssmAdjointField_caratheodory S h hu hω
    (continuousOn_ssmForwardSol S h hu hω)).integrableOn_comp
    (continuousOn_ssmAdjointSol S h hu hω)
  have hw_int : IntegrableOn (fun s ↦
      -matVec (S.A s ω (u s))ᵀ (ssmVarAdjointSol S h u hu ω s h_dir) +
        (-matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s) +
          (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmVarForwardSol S h u hu ω s h_dir) -
            evalTargetAt S s (fderiv ℝ S.F_target ω h_dir)))) (Icc 0 S.T) := by
    change Integrable _ (volume.restrict (Icc 0 S.T))
    have hm_eq : (fun s ↦ (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h_dir)
        (-((matVecLI (S.A s ω (u s))ᵀ).comp (ssmVarAdjointSol S h u hu ω s)) +
          (-((matVecApplyCLM (ssmAdjointSol S h u hu ω s)).comp
            (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A s η (u s)) ω))) +
            (2 * S.α) • (matVecLI S.Cᵀ).comp
              ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω s) -
                (evalTargetAt S s).comp (fderiv ℝ S.F_target ω))))) =
        fun s ↦ -matVec (S.A s ω (u s))ᵀ (ssmVarAdjointSol S h u hu ω s h_dir) +
          (-matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmVarForwardSol S h u hu ω s h_dir) -
              evalTargetAt S s (fderiv ℝ S.F_target ω h_dir))) := by
      funext s
      simp only [ContinuousLinearMap.apply_apply, add_apply, neg_apply, smul_apply, sub_apply,
        ContinuousLinearMap.comp_apply, matVecLI_apply, matVecApplyCLM_apply, transposeCLM_apply]
    rw [← hm_eq]
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h_dir).integrable_comp
      ((ssmVarAdjointField_caratheodory S h hu hω).integrableOn_comp
        (continuousOn_ssmVarAdjointSol S h hu hω))
  have hp₂_cont : ContinuousOn p₂ (Icc 0 S.T) :=
    (continuousOn_ssmAdjointSol S h hu hω).add
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h_dir).continuous.comp_continuousOn
        (continuousOn_ssmVarAdjointSol S h hu hω))
  have h₂ : ∀ s ∈ Icc 0 S.T, p₂ s = p₂ S.T - ∫ τ in s..S.T, f₂ τ (p₂ τ) := fun s hs ↦ by
    have hi₁ := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr hf_int).mono_set
      (uIcc_subset_uIcc_right (uIcc_of_le S.hT.le ▸ hs))
    have hi₂ := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr hw_int).mono_set
      (uIcc_subset_uIcc_right (uIcc_of_le S.hT.le ▸ hs))
    dsimp only [p₂]
    rw [ssmAdjointSol_eq_sub_intervalIntegral S h hu hω s hs,
      ssmVarAdjointSol_apply_eq_sub_intervalIntegral S h hu hω h_dir s hs,
      ssmAdjointSol_terminal S h hu hω, ssmVarAdjointSol_terminal S h hu hω,
      zero_apply, add_zero, zero_sub,
      intervalIntegral.integral_add hi₁ hi₂]
    abel
  have hgr := norm_sub_le_backward_full (f₂ := f₂) h.hM_A_pos.le
    (ssmAdjointField_caratheodory S h hu hωh (continuousOn_ssmForwardSol S h hu hωh))
    (continuousOn_ssmAdjointSol S h hu hωh) hp₂_cont (hf_int.add hw_int)
    (fun s hs ↦ by
      rw [ssmAdjointSol_terminal S h hu hωh, zero_sub]
      exact ssmAdjointSol_eq_sub_intervalIntegral S h hu hωh s hs) h₂ r hr
  have hterm : p₁ S.T - p₂ S.T = 0 := by
    dsimp only [p₁, p₂]
    rw [ssmAdjointSol_terminal S h hu hωh, ssmAdjointSol_terminal S h hu hω,
      ssmVarAdjointSol_terminal S h hu hω, zero_apply, add_zero, sub_self]
  rw [hterm, norm_zero, zero_add] at hgr
  have hint_A : IntervalIntegrable (fun s ↦ ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
      fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ / ‖h_dir‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_fderiv_diff_div h h.continuous_A h.continuous_domega_A
        hu'.1 hu'.2 hω hωh)
  have hint_dA : IntervalIntegrable (fun s ↦ ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖)
      volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω hωh)
  have hint_f : IntervalIntegrable (fun s ↦ ‖f₁ s (p₂ s) - f₂ s (p₂ s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmAdjointField_caratheodory S h hu hωh
        (continuousOn_ssmForwardSol S h hu hωh)).integrableOn_comp hp₂_cont).sub
        (hf_int.add hw_int)).norm)
  have hrx_bdd : BddAbove ((fun s ↦ ‖ssmForwardSol S h u hu (ω + h_dir) s -
      ssmForwardSol S h u hu ω s - ssmVarForwardSol S h u hu ω s h_dir‖ / ‖h_dir‖) ''
      Icc 0 S.T) :=
    (isCompact_Icc.image_of_continuousOn
      ((((continuousOn_ssmForwardSol S h hu hωh).sub (continuousOn_ssmForwardSol S h hu hω)).sub
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
          h_dir).continuous.comp_continuousOn
          (continuousOn_ssmVarForwardSol S h hu hω))).norm.div_const _)).bddAbove
  let c_rem : ℝ := 2 * S.α * ‖S.C‖ * (‖S.C‖ * rx h_dir +
    ‖S.F_target (ω + h_dir) - S.F_target ω - fderiv ℝ S.F_target ω h_dir‖ / ‖h_dir‖)
  have hmono := intervalIntegral.integral_mono_on S.hT.le (hint_f.div_const ‖h_dir‖)
    (((hint_A.const_mul M_p').add (hint_dA.const_mul M_w')).add
      (intervalIntegrable_const (c := c_rem)))
    fun s hs ↦ by
      have hdiff : f₁ s (p₂ s) - f₂ s (p₂ s) =
          -matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s) +
          (-matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s))ᵀ
            (ssmVarAdjointSol S h u hu ω s h_dir)) +
          (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu (ω + h_dir) s -
              ssmForwardSol S h u hu ω s - ssmVarForwardSol S h u hu ω s h_dir) -
            (ssmTargetAt S (ω + h_dir) s - ssmTargetAt S ω s -
              evalTargetAt S s (fderiv ℝ S.F_target ω h_dir))) := by
        dsimp only [f₁, f₂, p₂]
        simp only [Matrix.transpose_sub, matVec_add_right, matVec_sub_left, matVec_sub_right,
          smul_sub]
        abel
      rw [hdiff, div_le_iff₀ hpos]
      have h1 : ‖-matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s)‖ ≤
          M_p' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ := by
        rw [norm_neg]; refine (norm_matVec_le _ _).trans ?_
        rw [norm_transpose_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM_p s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have h2 : ‖-matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s))ᵀ
            (ssmVarAdjointSol S h u hu ω s h_dir)‖ ≤
          M_w' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * ‖h_dir‖ := by
        rw [norm_neg]; refine (norm_matVec_le _ _).trans ?_; rw [norm_transpose_eq]
        have hwh : ‖ssmVarAdjointSol S h u hu ω s h_dir‖ ≤ M_w' * ‖h_dir‖ :=
          ((ssmVarAdjointSol S h u hu ω s).le_opNorm h_dir).trans
            (mul_le_mul_of_nonneg_right ((hM_w s hs).trans (le_max_left _ _)) hpos.le)
        calc ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * ‖ssmVarAdjointSol S h u hu ω s h_dir‖
          _ ≤ ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * (M_w' * ‖h_dir‖) :=
              mul_le_mul_of_nonneg_left hwh (norm_nonneg _)
          _ = _ := by ring
      have h3 : ‖(2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu (ω + h_dir) s -
              ssmForwardSol S h u hu ω s - ssmVarForwardSol S h u hu ω s h_dir) -
            (ssmTargetAt S (ω + h_dir) s - ssmTargetAt S ω s -
              evalTargetAt S s (fderiv ℝ S.F_target ω h_dir)))‖ ≤
          c_rem * ‖h_dir‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hα])]
        have hsub_le : ‖matVec S.C (ssmForwardSol S h u hu (ω + h_dir) s -
              ssmForwardSol S h u hu ω s - ssmVarForwardSol S h u hu ω s h_dir) -
            (ssmTargetAt S (ω + h_dir) s - ssmTargetAt S ω s -
              evalTargetAt S s (fderiv ℝ S.F_target ω h_dir))‖ ≤
            (‖S.C‖ * rx h_dir + ‖S.F_target (ω + h_dir) - S.F_target ω -
              fderiv ℝ S.F_target ω h_dir‖ / ‖h_dir‖) * ‖h_dir‖ := by
          refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_mul _ _ _).symm)
          · refine (norm_matVec_le _ _).trans ?_
            have hrx_s := (le_csSup hrx_bdd ⟨s, hs, rfl⟩)
            rw [div_le_iff₀ hpos] at hrx_s
            calc ‖S.C‖ * ‖ssmForwardSol S h u hu (ω + h_dir) s - ssmForwardSol S h u hu ω s -
                  ssmVarForwardSol S h u hu ω s h_dir‖
              _ ≤ ‖S.C‖ * (rx h_dir * ‖h_dir‖) := mul_le_mul_of_nonneg_left hrx_s (norm_nonneg _)
              _ = ‖S.C‖ * rx h_dir * ‖h_dir‖ := by ring
          · rw [ssmTargetAt_def, ssmTargetAt_def, ← evalTargetAt_apply, ← evalTargetAt_apply,
              ← map_sub, ← map_sub, div_mul_cancel₀ _ hpos.ne']
            exact ((evalTargetAt S s).le_opNorm _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (norm_evalTargetAt_le S s))
        calc 2 * S.α * ‖matVec S.Cᵀ _‖
          _ ≤ 2 * S.α * (‖S.C‖ * ((‖S.C‖ * rx h_dir +
                ‖S.F_target (ω + h_dir) - S.F_target ω -
                  fderiv ℝ S.F_target ω h_dir‖ / ‖h_dir‖) * ‖h_dir‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith [S.hα])
              refine (norm_matVec_le _ _).trans ?_; rw [norm_transpose_eq]
              exact mul_le_mul_of_nonneg_left hsub_le (norm_nonneg _)
          _ = c_rem * ‖h_dir‖ := by dsimp [c_rem]; ring
      have htri : ‖-matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
              fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s) +
            (-matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s))ᵀ
              (ssmVarAdjointSol S h u hu ω s h_dir)) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu (ω + h_dir) s -
                ssmForwardSol S h u hu ω s - ssmVarForwardSol S h u hu ω s h_dir) -
              (ssmTargetAt S (ω + h_dir) s - ssmTargetAt S ω s -
                evalTargetAt S s (fderiv ℝ S.F_target ω h_dir)))‖ ≤
          M_p' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
              fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ +
            M_w' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * ‖h_dir‖ +
            c_rem * ‖h_dir‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
      refine htri.trans_eq ?_
      field_simp [hpos.ne']
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((hint_A.const_mul M_p').add (hint_dA.const_mul M_w'))
      (intervalIntegrable_const (c := c_rem)),
    intervalIntegral.integral_add (hint_A.const_mul M_p') (hint_dA.const_mul M_w'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hdiv : ‖p₁ r - p₂ r‖ / ‖h_dir‖ ≤ R h_dir := by
    have h1 := div_le_div_of_nonneg_right hgr hpos.le
    rw [mul_div_right_comm] at h1
    dsimp [R, c_rem] at hmono ⊢
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  simpa only [p₁, p₂, sub_add_eq_sub_sub] using (div_le_iff₀ hpos).mp hdiv

private lemma uniform_omega_ssmVarAdjointSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    (∀ ε > 0, ∃ δ > 0, ∀ ω' ∈ S.Ω_tilde, ‖ω' - ω‖ < δ → ∀ t ∈ Icc 0 S.T,
        ‖ssmVarAdjointSol S h u hu ω' t - ssmVarAdjointSol S h u hu ω t‖ < ε) ∧
      Tendsto (fun ω' ↦ sSup ((fun t ↦
        ‖ssmVarAdjointSol S h u hu ω' t - ssmVarAdjointSol S h u hu ω t‖) '' Icc 0 S.T))
        (𝓝[S.Ω_tilde] ω) (𝓝 0) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  let tr_dA : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ] Matrix (Fin n) (Fin n) ℝ) :=
    fun p ↦ transposeCLM.comp (fderiv ℝ (fun η ↦ S.A p.1 η p.2.2) p.2.1)
  have htr_dA : ContinuousOn tr_dA (Icc 0 S.T ×ˢ S.Ω_tilde ×ˢ S.U) :=
    (ContinuousLinearMap.compL ℝ (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)
      transposeCLM).continuous.comp_continuousOn h.continuous_domega_A
  obtain ⟨δ_b, hδ_b_pos, hδ_b_sub, C_dA, hC_dA_pos, hbound_dA⟩ :=
    exists_ball_bound_on_Icc_U h htr_dA hω
  obtain ⟨M_p, hM_p⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmAdjointSol S h hu hω)
  obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmVarAdjointSol S h hu hω)
  let M_p' := max M_p 0
  let M_w' := max M_w 0
  let sp : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    sSup ((fun t ↦ ‖ssmAdjointSol S h u hu ω' t - ssmAdjointSol S h u hu ω t‖) '' Icc 0 S.T)
  let sz : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    sSup ((fun t ↦ ‖ssmVarForwardSol S h u hu ω' t - ssmVarForwardSol S h u hu ω t‖) '' Icc 0 S.T)
  let R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    (M_w' * (∫ s in (0 : ℝ)..S.T, ‖S.A s ω' (u s) - S.A s ω (u s)‖) +
      S.T * C_dA * sp ω' +
      M_p' * (∫ s in (0 : ℝ)..S.T, ‖tr_dA (s, ω', u s) - tr_dA (s, ω, u s)‖) +
      2 * S.α * S.T * ‖S.C‖ * (‖S.C‖ * sz ω' + ‖fderiv ℝ S.F_target ω' - fderiv ℝ S.F_target ω‖)) *
      Real.exp (S.T * M_A)
  have hA_t := tendsto_integral_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω
  have hsp_t := tendsto_ssmAdjointSol_uniform_omega S h hu hω
  have hdA_t := tendsto_integral_norm_diff_of_continuousOn h htr_dA hu'.1 hu'.2 hω
  have hsz_t := (uniform_omega_ssmVarForwardSol S h hu hω).2
  have hdF_t : Tendsto (fun ω' ↦ ‖fderiv ℝ S.F_target ω' - fderiv ℝ S.F_target ω‖)
      (𝓝[S.Ω_tilde] ω) (𝓝 0) := by
    have hc : ContinuousWithinAt
        (fun ω' ↦ ‖fderiv ℝ S.F_target ω' - fderiv ℝ S.F_target ω‖) S.Ω_tilde ω :=
      ((h.contDiff_F.continuousOn_fderiv_of_isOpen h.isOpen_tilde le_rfl ω hω).sub
        (continuousWithinAt_const (b := fderiv ℝ S.F_target ω))).norm
    simpa only [sub_self, norm_zero] using hc.tendsto
  have hR : Tendsto R (𝓝[S.Ω_tilde] ω) (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_mul] using
      ((((hA_t.const_mul M_w').add (hsp_t.const_mul (S.T * C_dA))).add
        (hdA_t.const_mul M_p')).add
        (((hsz_t.const_mul ‖S.C‖).add hdF_t).const_mul (2 * S.α * S.T * ‖S.C‖))).mul_const
        (Real.exp (S.T * M_A))
  refine tendsto_uniform_and_sup_of_bound (S := S) hR ?_
  have hmem : Metric.ball ω δ_b ∈ 𝓝[S.Ω_tilde] ω :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ω hδ_b_pos)
  filter_upwards [hmem] with ω' hω'_ball t ht
  have hω' : ω' ∈ S.Ω_tilde := hδ_b_sub hω'_ball
  have hf_int := (ssmVarAdjointField_caratheodory S h hu hω).integrableOn_comp
    (continuousOn_ssmVarAdjointSol S h hu hω)
  have hgr := norm_sub_le_backward_full (f₂ := fun s _ ↦
      -((matVecLI (S.A s ω (u s))ᵀ).comp (ssmVarAdjointSol S h u hu ω s)) +
        (-((matVecApplyCLM (ssmAdjointSol S h u hu ω s)).comp
          (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A s η (u s)) ω))) +
          (2 * S.α) • (matVecLI S.Cᵀ).comp
            ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω s) -
              (evalTargetAt S s).comp (fderiv ℝ S.F_target ω)))) h.hM_A_pos.le
    (ssmVarAdjointField_caratheodory S h hu hω') (continuousOn_ssmVarAdjointSol S h hu hω')
    (continuousOn_ssmVarAdjointSol S h hu hω) hf_int
    (fun r hr ↦ by
      rw [ssmVarAdjointSol_terminal S h hu hω', zero_sub]
      exact ssmVarAdjointSol_eq_sub_intervalIntegral S h hu hω' r hr)
    (fun r hr ↦ by
      rw [ssmVarAdjointSol_terminal S h hu hω, zero_sub]
      exact ssmVarAdjointSol_eq_sub_intervalIntegral S h hu hω r hr) t ht
  rw [ssmVarAdjointSol_terminal S h hu hω', ssmVarAdjointSol_terminal S h hu hω,
    sub_self, norm_zero, zero_add] at hgr
  refine hgr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  have hint_A : IntervalIntegrable (fun s ↦ ‖S.A s ω' (u s) - S.A s ω (u s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω hω')
  have hint_dA : IntervalIntegrable (fun s ↦ ‖tr_dA (s, ω', u s) - tr_dA (s, ω, u s)‖)
      volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h htr_dA hu'.1 hu'.2 hω hω')
  have hint_f : IntervalIntegrable (fun s ↦
      ‖(-((matVecLI (S.A s ω' (u s))ᵀ).comp (ssmVarAdjointSol S h u hu ω s)) +
          (-((matVecApplyCLM (ssmAdjointSol S h u hu ω' s)).comp (tr_dA (s, ω', u s))) +
            (2 * S.α) • (matVecLI S.Cᵀ).comp
              ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω' s) -
                (evalTargetAt S s).comp (fderiv ℝ S.F_target ω')))) -
        (-((matVecLI (S.A s ω (u s))ᵀ).comp (ssmVarAdjointSol S h u hu ω s)) +
          (-((matVecApplyCLM (ssmAdjointSol S h u hu ω s)).comp (tr_dA (s, ω, u s))) +
            (2 * S.α) • (matVecLI S.Cᵀ).comp
              ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω s) -
                (evalTargetAt S s).comp (fderiv ℝ S.F_target ω))))‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmVarAdjointField_caratheodory S h hu hω').integrableOn_comp
        (continuousOn_ssmVarAdjointSol S h hu hω)).sub hf_int).norm)
  let c_sp : ℝ := C_dA * sp ω'
  let c_src : ℝ := 2 * S.α * ‖S.C‖ *
    (‖S.C‖ * sz ω' + ‖fderiv ℝ S.F_target ω' - fderiv ℝ S.F_target ω‖)
  have hmono := intervalIntegral.integral_mono_on S.hT.le hint_f
    ((((hint_A.const_mul M_w').add (intervalIntegrable_const (c := c_sp))).add
      (hint_dA.const_mul M_p')).add (intervalIntegrable_const (c := c_src))) fun s hs ↦ by
      have heq : (-((matVecLI (S.A s ω' (u s))ᵀ).comp (ssmVarAdjointSol S h u hu ω s)) +
            (-((matVecApplyCLM (ssmAdjointSol S h u hu ω' s)).comp (tr_dA (s, ω', u s))) +
              (2 * S.α) • (matVecLI S.Cᵀ).comp
                ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω' s) -
                  (evalTargetAt S s).comp (fderiv ℝ S.F_target ω')))) -
          (-((matVecLI (S.A s ω (u s))ᵀ).comp (ssmVarAdjointSol S h u hu ω s)) +
            (-((matVecApplyCLM (ssmAdjointSol S h u hu ω s)).comp (tr_dA (s, ω, u s))) +
              (2 * S.α) • (matVecLI S.Cᵀ).comp
                ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω s) -
                  (evalTargetAt S s).comp (fderiv ℝ S.F_target ω)))) =
          -(matVecLI (S.A s ω' (u s) - S.A s ω (u s))ᵀ).comp (ssmVarAdjointSol S h u hu ω s) +
            -((matVecApplyCLM (ssmAdjointSol S h u hu ω' s)).comp (tr_dA (s, ω', u s)) -
              (matVecApplyCLM (ssmAdjointSol S h u hu ω s)).comp (tr_dA (s, ω, u s))) +
            (2 * S.α) • (matVecLI S.Cᵀ).comp
              ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω' s -
                  ssmVarForwardSol S h u hu ω s) -
                (evalTargetAt S s).comp (fderiv ℝ S.F_target ω' - fderiv ℝ S.F_target ω)) := by
        ext h_dir
        simp only [add_apply, neg_apply, smul_apply, sub_apply,
          ContinuousLinearMap.comp_apply, matVecLI_apply, Matrix.transpose_sub, map_sub, smul_sub]
        abel
      rw [heq]
      have h1 : ‖-(matVecLI (S.A s ω' (u s) - S.A s ω (u s))ᵀ).comp
            (ssmVarAdjointSol S h u hu ω s)‖ ≤ M_w' * ‖S.A s ω' (u s) - S.A s ω (u s)‖ := by
        rw [norm_neg]; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [matVecLI.norm_map, norm_transpose_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM_w s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have h2 : ‖-((matVecApplyCLM (ssmAdjointSol S h u hu ω' s)).comp (tr_dA (s, ω', u s)) -
            (matVecApplyCLM (ssmAdjointSol S h u hu ω s)).comp (tr_dA (s, ω, u s)))‖ ≤
          c_sp + M_p' * ‖tr_dA (s, ω', u s) - tr_dA (s, ω, u s)‖ := by
        rw [norm_neg]; refine norm_matVecApplyCLM_comp_sub_le.trans (add_le_add ?_ ?_)
        · rw [mul_comm]
          exact mul_le_mul (hbound_dA s hs ω' hω'_ball (u s) (hu'.2 s hs))
            (norm_sub_le_sSup_Icc (continuousOn_ssmAdjointSol S h hu hω')
              (continuousOn_ssmAdjointSol S h hu hω) hs) (norm_nonneg _) hC_dA_pos.le
        · exact mul_le_mul_of_nonneg_right ((hM_p s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have h3 : ‖(2 * S.α) • (matVecLI S.Cᵀ).comp
            ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω' s -
                ssmVarForwardSol S h u hu ω s) -
              (evalTargetAt S s).comp (fderiv ℝ S.F_target ω' - fderiv ℝ S.F_target ω))‖ ≤
          c_src := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hα])]
        dsimp only [c_src]
        rw [mul_assoc (2 * S.α)]
        refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
          (by linarith [S.hα])
        rw [matVecLI.norm_map, norm_transpose_eq]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
          (norm_nonneg _)
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [matVecLI.norm_map]
          exact mul_le_mul_of_nonneg_left
            (norm_sub_le_sSup_Icc (continuousOn_ssmVarForwardSol S h hu hω')
              (continuousOn_ssmVarForwardSol S h hu hω) hs) (norm_nonneg _)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (norm_evalTargetAt_le S s))
      exact ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq (by ring)
  rw [intervalIntegral.integral_add
      (((hint_A.const_mul M_w').add (intervalIntegrable_const (c := c_sp))).add
        (hint_dA.const_mul M_p')) (intervalIntegrable_const (c := c_src)),
    intervalIntegral.integral_add
      ((hint_A.const_mul M_w').add (intervalIntegrable_const (c := c_sp)))
      (hint_dA.const_mul M_p'),
    intervalIntegral.integral_add (hint_A.const_mul M_w') (intervalIntegrable_const (c := c_sp)),
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  dsimp [R, c_sp, c_src] at hmono ⊢
  have h_assoc1 : S.T * (C_dA * sp ω') = S.T * C_dA * sp ω' := by ring
  have h_assoc2 : S.T * (2 * S.α * ‖S.C‖ * (‖S.C‖ * sz ω' +
      ‖fderiv ℝ S.F_target ω' - fderiv ℝ S.F_target ω‖)) =
    2 * S.α * S.T * ‖S.C‖ * (‖S.C‖ * sz ω' +
      ‖fderiv ℝ S.F_target ω' - fderiv ℝ S.F_target ω‖) := by ring
  linarith

/-- Joint continuity of `(t, ω) ↦ ssmVarAdjointSol S h u hu ω t` on `[0, T] × S.Ω_tilde`. -/
theorem continuousOn_ssmVarAdjointSol_prod (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmVarAdjointSol S h u hu p.2 p.1) (Icc 0 S.T ×ˢ S.Ω_tilde) :=
  continuousOn_prod_of_uniform_omega
    (fun _ hω ↦ continuousOn_ssmVarAdjointSol S h hu hω)
    (fun _ hω ↦ (uniform_omega_ssmVarAdjointSol S h hu hω).1)

/-- When `u` is continuous on `[0, T]`, the adjoint trajectory `(t, ω) ↦ ssmAdjointSol ... ω t`
is jointly $C^1$ on `[0, T] × S.Ω_tilde`. -/
theorem contDiffOn_ssmAdjointSol (h : SSMMainAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) :
    ContDiffOn ℝ 1 (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmAdjointSol S h u (isAdmissibleControl_of_continuousOn hu_cont hu_U) q.2 q.1)
      (Icc 0 S.T ×ˢ S.Ω_tilde) := by
  let hu := isAdmissibleControl_of_continuousOn hu_cont hu_U
  have hu_prod : ContinuousOn (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      (q.1, q.2, u q.1)) (Icc 0 S.T ×ˢ S.Ω_tilde) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk
      (hu_cont.comp continuousOn_fst fun _ hq ↦ hq.1))
  have hmaps : MapsTo (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      (q.1, q.2, u q.1)) (Icc 0 S.T ×ˢ S.Ω_tilde) (Icc 0 S.T ×ˢ S.Ω_tilde ×ˢ S.U) :=
    fun q hq ↦ ⟨hq.1, hq.2, hu_U q.1 hq.1⟩
  have hcont_t_raw := (continuous_matVec.comp_continuousOn
      ((transposeCLM.continuous.comp_continuousOn (h.continuous_A.comp hu_prod hmaps)).prodMk
        (continuousOn_ssmAdjointSol_prod S h hu))).neg.add
      ((continuousOn_const (c := (2 * S.α : ℝ))).smul (continuous_matVec.comp_continuousOn
        ((continuousOn_const (c := S.Cᵀ)).prodMk
          ((continuous_matVec.comp_continuousOn ((continuousOn_const (c := S.C)).prodMk
            (continuousOn_ssmForwardSol_prod S h hu))).sub (continuousOn_ssmTargetAt_prod h)))))
  have hcont_t : ContinuousOn (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      -matVec (S.A q.1 q.2 (u q.1))ᵀ (ssmAdjointSol S h u hu q.2 q.1) +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu q.2 q.1) -
          ssmTargetAt S q.2 q.1)) (Icc 0 S.T ×ˢ S.Ω_tilde) :=
    hcont_t_raw.congr fun q _ ↦ by
      simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply', Pi.sub_apply,
        transposeCLM_apply]
  exact contDiffOn_one_prod_Icc_of_partial S.hT h.isOpen_tilde
    (fun t ht ω hω ↦ hasDerivWithinAt_ssmAdjointSol S h hu_cont hu_U hω t ht)
    (fun t ht ω hω ↦ hasFDerivAt_omega_ssmAdjointSol S h hu hω ht)
    hcont_t (continuousOn_ssmVarAdjointSol_prod S h hu)

end BackwardVariational

end Papers.arxiv_2603_13587
