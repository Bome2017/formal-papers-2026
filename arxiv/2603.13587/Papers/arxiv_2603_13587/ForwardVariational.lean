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

public import Papers.arxiv_2603_13587.VariationalHelpers

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward Variational Regularity and $C^1$ Dependence in $\omega$ (Lemma 4.1 Part (2))

Uniform continuity in $\omega$, the forward first-order variational ODE `\eqref{eq:var_eqn_x}`,
Fr\'echet differentiability in $\omega$, and joint $C^1([0, T] \times \tilde{\Omega}; \mathbb{R}^n)$
regularity of the forward state trajectory $x(t, \omega)$ for problem $(\mathbf{PS})$, proved under
standard Lean axioms.

## Main declarations

* `tendsto_ssmForwardSol_uniform_omega`, `continuousOn_ssmForwardSol_prod`: uniform continuity in
  $\omega$ and joint continuity of $x(t, \omega)$.
* `ssmVarForwardField_caratheodory`, `ssmVarForwardSol`, `hasDerivWithinAt_ssmVarForwardSol`,
  `hasFDerivAt_omega_ssmForwardSol`, `continuousOn_ssmVarForwardSol_prod`,
  `contDiffOn_ssmForwardSol`: forward variational ODE `\eqref{eq:var_eqn_x}` and $C^1$ regularity.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`):
Lemma 4.1 Part (2), `\eqref{eq:var_eqn_x}`, Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

section ForwardVariational

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

private lemma uniform_omega_ssmForwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    (∀ ε > 0, ∃ δ > 0, ∀ ω' ∈ S.Ω_tilde, ‖ω' - ω‖ < δ → ∀ t ∈ Icc 0 S.T,
        ‖ssmForwardSol S h u hu ω' t - ssmForwardSol S h u hu ω t‖ < ε) ∧
      Tendsto (fun ω' ↦ sSup ((fun t ↦
        ‖ssmForwardSol S h u hu ω' t - ssmForwardSol S h u hu ω t‖) '' Icc 0 S.T))
        (𝓝[S.Ω_tilde] ω) (𝓝 0) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  let M_x := (‖S.x₀ ω‖ + S.T * M_B) * Real.exp (S.T * M_A)
  have hMx : ∀ s ∈ Icc 0 S.T, ‖ssmForwardSol S h u hu ω s‖ ≤ M_x :=
    norm_ssmForwardSol_le_tilde S h hu hω
  let R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    (‖S.x₀ ω' - S.x₀ ω‖ +
      (∫ s in (0 : ℝ)..S.T, ‖S.B s ω' (u s) - S.B s ω (u s)‖) +
      M_x * ∫ s in (0 : ℝ)..S.T, ‖S.A s ω' (u s) - S.A s ω (u s)‖) *
        Real.exp (S.T * M_A)
  have hx0_cont : ContinuousWithinAt (fun ω' ↦ ‖S.x₀ ω' - S.x₀ ω‖) S.Ω_tilde ω :=
    ((h.contDiff_x0.continuousOn ω hω).sub continuousWithinAt_const).norm
  have hx0_t : Tendsto (fun ω' ↦ ‖S.x₀ ω' - S.x₀ ω‖) (𝓝[S.Ω_tilde] ω) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using hx0_cont.tendsto
  have hB_t := tendsto_integral_norm_diff_of_continuousOn h h.continuous_B hu'.1 hu'.2 hω
  have hA_t := tendsto_integral_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω
  have hR : Tendsto R (𝓝[S.Ω_tilde] ω) (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_mul] using
      ((hx0_t.add hB_t).add (hA_t.const_mul M_x)).mul_const (Real.exp (S.T * M_A))
  refine tendsto_uniform_and_sup_of_bound (S := S) hR ?_
  filter_upwards [self_mem_nhdsWithin] with ω' hω' t ht
  have hf_int : IntegrableOn (fun s ↦ matVec (S.A s ω (u s)) (ssmForwardSol S h u hu ω s) +
      S.B s ω (u s)) (Icc 0 S.T) :=
    (ssmForwardField_caratheodory S h hu hω).integrableOn_comp
      (continuousOn_ssmForwardSol S h hu hω)
  have hgr := norm_sub_le_forward_full (f₂ := fun s _ ↦
      matVec (S.A s ω (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω (u s)) h.hM_A_pos.le
    (ssmForwardField_caratheodory S h hu hω') (continuousOn_ssmForwardSol S h hu hω')
    (continuousOn_ssmForwardSol S h hu hω) hf_int
    (fun r hr ↦ by
      rw [ssmForwardSol_initial S h hu hω']
      exact ssmForwardSol_eq_add_intervalIntegral S h hu hω' r hr)
    (fun r hr ↦ by
      rw [ssmForwardSol_initial S h hu hω]
      exact ssmForwardSol_eq_add_intervalIntegral S h hu hω r hr) t ht
  rw [ssmForwardSol_initial S h hu hω', ssmForwardSol_initial S h hu hω] at hgr
  refine hgr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  have hint_A : IntervalIntegrable (fun s ↦ ‖S.A s ω' (u s) - S.A s ω (u s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω hω')
  have hint_B : IntervalIntegrable (fun s ↦ ‖S.B s ω' (u s) - S.B s ω (u s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_B hu'.1 hu'.2 hω hω')
  have hint_f : IntervalIntegrable (fun s ↦
      ‖(matVec (S.A s ω' (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω' (u s)) -
        (matVec (S.A s ω (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω (u s))‖)
      volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmForwardField_caratheodory S h hu hω').integrableOn_comp
        (continuousOn_ssmForwardSol S h hu hω)).sub hf_int).norm)
  have hmono := intervalIntegral.integral_mono_on S.hT.le hint_f (hint_B.add (hint_A.const_mul M_x))
    fun s hs ↦ by
      have heq : (matVec (S.A s ω' (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω' (u s)) -
          (matVec (S.A s ω (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω (u s)) =
          (S.B s ω' (u s) - S.B s ω (u s)) +
            matVec (S.A s ω' (u s) - S.A s ω (u s)) (ssmForwardSol S h u hu ω s) := by
        rw [matVec_sub_left]; abel
      rw [heq]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_matVec_le _ _).trans ?_))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hMx s hs) (norm_nonneg _)
  rw [intervalIntegral.integral_add hint_B (hint_A.const_mul M_x),
    intervalIntegral.integral_const_mul] at hmono
  linarith

/-- Uniform-in-$t$ continuity of `ssmForwardSol S h u hu · t` in $\omega \in \tilde{\Omega}$. -/
theorem tendsto_ssmForwardSol_uniform_omega (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    Tendsto (fun ω' ↦ sSup ((fun t ↦
      ‖ssmForwardSol S h u hu ω' t - ssmForwardSol S h u hu ω t‖) '' Icc 0 S.T))
      (𝓝[S.Ω_tilde] ω) (𝓝 0) :=
  (uniform_omega_ssmForwardSol S h hu hω).2

/-- Joint continuity of `(t, ω) ↦ ssmForwardSol S h u hu ω t` on `[0, T] × S.Ω_tilde`. -/
theorem continuousOn_ssmForwardSol_prod (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmForwardSol S h u hu p.2 p.1) (Icc 0 S.T ×ˢ S.Ω_tilde) :=
  continuousOn_prod_of_uniform_omega
    (fun _ hω ↦ continuousOn_ssmForwardSol S h hu hω)
    (fun _ hω ↦ (uniform_omega_ssmForwardSol S h hu hω).1)

/-- The forward variational ODE vector field `(t, z) ↦ A(t, ω; u(t)) ∘ z + ∂_ω A(t, ω; u(t)) x +
∂_ω B(t, ω; u(t))` is $L^1$-Carathéodory-Lipschitz on `[0, T]` with constant weight `M_A`. -/
theorem ssmVarForwardField_caratheodory (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t (z : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ]
          EuclideanSpace ℝ (Fin n)) ↦
        (matVecLI (S.A t ω (u t))).comp z +
          ((matVecApplyCLM (ssmForwardSol S h u hu ω t)).comp
            (fderiv ℝ (fun η ↦ S.A t η (u t)) ω) +
            fderiv ℝ (fun η ↦ S.B t η (u t)) ω))
      0 S.T (fun _ ↦ M_A) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  let E_var := C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin n)
  let compOp : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (E_var →L[ℝ] E_var) :=
    ContinuousLinearMap.compL ℝ (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  obtain ⟨M_dB, hM_dB⟩ := (isCompact_Icc.prod h.isCompact_U).exists_bound_of_continuousOn
    (continuousOn_slice_Icc_U h.continuous_domega_B hω)
  have hg₁ := integrableOn_matVecApplyCLM_comp h (continuousOn_ssmForwardSol S h hu hω)
    h.continuous_domega_A hu'.1 hu'.2 hω
  have hg₂ := integrableOn_domRestrict_of_bound
    (continuousOn_slice_Icc_U h.continuous_domega_B hω) hu'.1 hu'.2
    fun t ht ↦ hM_dB (t, u t) ⟨ht, hu'.2 t ht⟩
  change ODE.IsCaratheodoryLipschitzOn
    (fun t z ↦ compOp (matVecLI (S.A t ω (u t))) z +
      ((matVecApplyCLM (ssmForwardSol S h u hu ω t)).comp
        (fderiv ℝ (fun η ↦ S.A t η (u t)) ω) +
        fderiv ℝ (fun η ↦ S.B t η (u t)) ω))
    0 S.T (fun _ ↦ M_A)
  exact isCaratheodoryLipschitzOn_linear_bound S.hT.le h.hM_A_pos.le
    ((compOp.continuous.comp matVecLI.continuous).comp_aestronglyMeasurable
      (aesm_domRestrict (continuousOn_slice_Icc_U h.continuous_A hω) hu'.1 hu'.2))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (norm_compL_apply_le _).trans (by
          rw [matVecLI.norm_map]; exact h.bound_A t ht ω hω (u t) (hu'.2 t ht)))
    (hg₁.add hg₂)

/-- Unique Carathéodory solution `z(·, ω)` of the forward first-order variational ODE
`\eqref{eq:var_eqn_x}` on `[0, T]` with initial value `∂_ω x₀(ω)` (extended by `0` off
`S.Ω_tilde`). -/
noncomputable def ssmVarForwardSol (h : SSMMainAssumption S M_out M_A M_B)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : IsAdmissibleControl S.toEnsembleProblem u)
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  @dite _ (ω ∈ S.Ω_tilde) (Classical.propDecidable _)
    (fun hω ↦ (ssmVarForwardField_caratheodory S h hu hω).forwardSol (fderiv ℝ S.x₀ ω) t)
    (fun _ ↦ 0)

/-- On `S.Ω_tilde`, `ssmVarForwardSol` equals the Carathéodory `forwardSol` of
`ssmVarForwardField_caratheodory`. -/
theorem ssmVarForwardSol_eq_forwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    ssmVarForwardSol S h u hu ω =
      (ssmVarForwardField_caratheodory S h hu hω).forwardSol (fderiv ℝ S.x₀ ω) := by
  ext t h_dir; dsimp only [ssmVarForwardSol]; rw [dite_eq_left hω]

/-- Initial value `ssmVarForwardSol S h u hu ω 0 = ∂_ω x₀(ω)` for `ω ∈ S.Ω_tilde`. -/
@[simp]
theorem ssmVarForwardSol_initial (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    ssmVarForwardSol S h u hu ω 0 = fderiv ℝ S.x₀ ω := by
  rw [ssmVarForwardSol_eq_forwardSol S h hu hω, ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]

/-- Continuity in `t ∈ [0, T]` of `ssmVarForwardSol S h u hu ω`. -/
theorem continuousOn_ssmVarForwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    ContinuousOn (ssmVarForwardSol S h u hu ω) (Icc 0 S.T) :=
  (ssmVarForwardSol_eq_forwardSol S h hu hω).symm ▸
    (ssmVarForwardField_caratheodory S h hu hω).continuousOn_forwardSol (fderiv ℝ S.x₀ ω)

/-- Integral characterization of `ssmVarForwardSol` on `[0, T]`. -/
theorem ssmVarForwardSol_eq_add_intervalIntegral (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    ∀ t ∈ Icc 0 S.T, ssmVarForwardSol S h u hu ω t =
      fderiv ℝ S.x₀ ω + ∫ s in (0 : ℝ)..t,
        ((matVecLI (S.A s ω (u s))).comp (ssmVarForwardSol S h u hu ω s) +
          ((matVecApplyCLM (ssmForwardSol S h u hu ω s)).comp
            (fderiv ℝ (fun η ↦ S.A s η (u s)) ω) +
            fderiv ℝ (fun η ↦ S.B s η (u s)) ω)) := by
  rw [ssmVarForwardSol_eq_forwardSol S h hu hω]
  exact (ssmVarForwardField_caratheodory S h hu hω).forwardSol_eq_add_intervalIntegral
    (fderiv ℝ S.x₀ ω)

private lemma ssmVarForwardSol_apply_eq_add_intervalIntegral
    (h : SSMMainAssumption S M_out M_A M_B) {u} (hu : IsAdmissibleControl S.toEnsembleProblem u)
    {ω} (hω : ω ∈ S.Ω_tilde) (h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ∀ t ∈ Icc 0 S.T, ssmVarForwardSol S h u hu ω t h_dir =
      fderiv ℝ S.x₀ ω h_dir + ∫ s in (0 : ℝ)..t,
        (matVec (S.A s ω (u s)) (ssmVarForwardSol S h u hu ω s h_dir) +
          (matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir) (ssmForwardSol S h u hu ω s) +
            fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir)) := by
  intro t ht
  have hint := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
    ((ssmVarForwardField_caratheodory S h hu hω).integrableOn_comp
      (continuousOn_ssmVarForwardSol S h hu hω))).mono_set
    (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ ht))
  have hev := congrArg (fun T ↦ T h_dir) (ssmVarForwardSol_eq_add_intervalIntegral S h hu hω t ht)
  rw [add_apply, ContinuousLinearMap.intervalIntegral_apply hint h_dir] at hev
  simpa only [add_apply, ContinuousLinearMap.comp_apply, matVecLI_apply,
    matVecApplyCLM_apply] using hev

/-- When `u` is continuous on `[0, T]`, `ssmVarForwardSol` satisfies `\eqref{eq:var_eqn_x}`
everywhere on `[0, T]` as a derivative within `[0, T]`. -/
theorem hasDerivWithinAt_ssmVarForwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) {ω} (hω : ω ∈ S.Ω_tilde) :
    ∀ t ∈ Icc 0 S.T, HasDerivWithinAt (ssmVarForwardSol S h u
      (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω)
      ((matVecLI (S.A t ω (u t))).comp (ssmVarForwardSol S h u
          (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t) +
        ((matVecApplyCLM (ssmForwardSol S h u
          (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t)).comp
          (fderiv ℝ (fun η ↦ S.A t η (u t)) ω) +
          fderiv ℝ (fun η ↦ S.B t η (u t)) ω)) (Icc 0 S.T) t := by
  let hu := isAdmissibleControl_of_continuousOn hu_cont hu_U
  let compOp := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let compA := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (Matrix (Fin n) (Fin n) ℝ) (EuclideanSpace ℝ (Fin n))
  have hrhs : ContinuousOn (fun t ↦
      (matVecLI (S.A t ω (u t))).comp (ssmVarForwardSol S h u hu ω t) +
        ((matVecApplyCLM (ssmForwardSol S h u hu ω t)).comp
          (fderiv ℝ (fun η ↦ S.A t η (u t)) ω) +
          fderiv ℝ (fun η ↦ S.B t η (u t)) ω)) (Icc 0 S.T) :=
    ((compOp.continuous₂.comp_continuousOn
      ((matVecLI.continuous.comp_continuousOn ((continuousOn_slice_Icc_U h.continuous_A hω).comp
        (continuousOn_id.prodMk hu_cont) fun t ht ↦ ⟨ht, hu_U t ht⟩)).prodMk
        (continuousOn_ssmVarForwardSol S h hu hω)))).add
      ((compA.continuous₂.comp_continuousOn
        ((matVecApplyCLM.continuous.comp_continuousOn
          (continuousOn_ssmForwardSol S h hu hω)).prodMk
          ((continuousOn_slice_Icc_U h.continuous_domega_A hω).comp
            (continuousOn_id.prodMk hu_cont) fun t ht ↦ ⟨ht, hu_U t ht⟩))).add
        ((continuousOn_slice_Icc_U h.continuous_domega_B hω).comp
          (continuousOn_id.prodMk hu_cont) fun t ht ↦ ⟨ht, hu_U t ht⟩))
  exact fun t ht ↦ (hasDerivWithinAt_intervalIntegral_right_Icc S.hT hrhs
    (fderiv ℝ S.x₀ ω) t ht).congr
    (ssmVarForwardSol_eq_add_intervalIntegral S h hu hω)
    (ssmVarForwardSol_eq_add_intervalIntegral S h hu hω t ht)

/-- Uniform-in-`t ∈ [0, T]` Fr\'echet differentiability of `ω' ↦ ssmForwardSol S h u hu ω' t`
at `ω ∈ S.Ω_tilde`. -/
theorem hasFDerivAt_uniform_ssmForwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    (∀ ε > 0, ∃ δ > 0, ∀ h_dir, ‖h_dir‖ < δ → ∀ t ∈ Icc 0 S.T,
      ‖ssmForwardSol S h u hu (ω + h_dir) t - ssmForwardSol S h u hu ω t -
        ssmVarForwardSol S h u hu ω t h_dir‖ ≤ ε * ‖h_dir‖) ∧
      (∀ t ∈ Icc 0 S.T, HasFDerivAt (fun ω' ↦ ssmForwardSol S h u hu ω' t)
        (ssmVarForwardSol S h u hu ω t) ω) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp h.isOpen_tilde ω hω
  obtain ⟨M_x, hM_x⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmForwardSol S h hu hω)
  obtain ⟨M_z, hM_z⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmVarForwardSol S h hu hω)
  let M_x' := max M_x 0
  let M_z' := max M_z 0
  let R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun h_dir ↦
    (‖S.x₀ (ω + h_dir) - S.x₀ ω - fderiv ℝ S.x₀ ω h_dir‖ / ‖h_dir‖ +
      (∫ s in (0 : ℝ)..S.T, ‖S.B s (ω + h_dir) (u s) - S.B s ω (u s) -
        fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir‖ / ‖h_dir‖) +
      M_x' * (∫ s in (0 : ℝ)..S.T, ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
        fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ / ‖h_dir‖) +
      M_z' * ∫ s in (0 : ℝ)..S.T, ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖) *
        Real.exp (S.T * M_A)
  have hx0_diff : HasFDerivAt S.x₀ (fderiv ℝ S.x₀ ω) ω :=
    ((h.contDiff_x0.differentiableOn one_ne_zero ω hω).differentiableAt
      (h.isOpen_tilde.mem_nhds hω)).hasFDerivAt
  have hadd_nhds : Tendsto
      (fun h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦ ω + h_dir)
      (𝓝[≠] 0) (𝓝[S.Ω_tilde] ω) := by
    rw [nhdsWithin_eq_nhds.mpr (h.isOpen_tilde.mem_nhds hω)]
    simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := ω)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds
        (a := (0 : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))) (s := ({0}ᶜ : Set _))))
  have hR_x0 := tendsto_fderiv_rem_div hx0_diff
  have hR_B := tendsto_norm_fderiv_diff_div h h.differentiable_omega_B h.continuous_domega_B
    hu'.1 hu'.2 hω h.continuous_B
  have hR_A := tendsto_norm_fderiv_diff_div h h.differentiable_omega_A h.continuous_domega_A
    hu'.1 hu'.2 hω h.continuous_A
  have hR_dA := (tendsto_integral_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω).comp
    hadd_nhds
  have hR : Tendsto R (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero, mul_zero, zero_mul] using
      (((hR_x0.add hR_B).add (hR_A.const_mul M_x')).add (hR_dA.const_mul M_z')).mul_const
        (Real.exp (S.T * M_A))
  refine hasFDerivAt_uniform_of_bound (S := S) hr₀ hR fun h_dir hpos hh t ht ↦ ?_
  have hωh : ω + h_dir ∈ S.Ω_tilde := hr₀_sub (by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hh)
  let x₁ := ssmForwardSol S h u hu (ω + h_dir)
  let x₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    ssmForwardSol S h u hu ω s + ssmVarForwardSol S h u hu ω s h_dir
  let f₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s x ↦
    matVec (S.A s (ω + h_dir) (u s)) x + S.B s (ω + h_dir) (u s)
  let f₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s _ ↦
    (matVec (S.A s ω (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω (u s)) +
      (matVec (S.A s ω (u s)) (ssmVarForwardSol S h u hu ω s h_dir) +
        (matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir) (ssmForwardSol S h u hu ω s) +
          fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir))
  have hf_int := (ssmForwardField_caratheodory S h hu hω).integrableOn_comp
    (continuousOn_ssmForwardSol S h hu hω)
  have hz_int : IntegrableOn (fun s ↦
      matVec (S.A s ω (u s)) (ssmVarForwardSol S h u hu ω s h_dir) +
        (matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir) (ssmForwardSol S h u hu ω s) +
          fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir)) (Icc 0 S.T) := by
    change Integrable _ (volume.restrict (Icc 0 S.T))
    simpa only [Function.comp_apply, ContinuousLinearMap.apply_apply,
      add_apply, ContinuousLinearMap.comp_apply, matVecLI_apply,
      matVecApplyCLM_apply] using
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h_dir).integrable_comp
        ((ssmVarForwardField_caratheodory S h hu hω).integrableOn_comp
          (continuousOn_ssmVarForwardSol S h hu hω))
  have hx₂_cont : ContinuousOn x₂ (Icc 0 S.T) :=
    (continuousOn_ssmForwardSol S h hu hω).add
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h_dir).continuous.comp_continuousOn
        (continuousOn_ssmVarForwardSol S h hu hω))
  have h₂ : ∀ r ∈ Icc 0 S.T, x₂ r = x₂ 0 + ∫ s in (0 : ℝ)..r, f₂ s (x₂ s) := fun r hr ↦ by
    have hi₁ := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr hf_int).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ hr))
    have hi₂ := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr hz_int).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ hr))
    dsimp only [x₂]
    rw [ssmForwardSol_eq_add_intervalIntegral S h hu hω r hr,
      ssmVarForwardSol_apply_eq_add_intervalIntegral S h hu hω h_dir r hr,
      ssmForwardSol_initial S h hu hω, ssmVarForwardSol_initial S h hu hω,
      intervalIntegral.integral_add hi₁ hi₂]
    abel
  have hgr := norm_sub_le_forward_full (f₂ := f₂) h.hM_A_pos.le
    (ssmForwardField_caratheodory S h hu hωh) (continuousOn_ssmForwardSol S h hu hωh)
    hx₂_cont (hf_int.add hz_int)
    (fun r hr ↦ by
      rw [ssmForwardSol_initial S h hu hωh]
      exact ssmForwardSol_eq_add_intervalIntegral S h hu hωh r hr) h₂ t ht
  have hinit : x₁ 0 - x₂ 0 = S.x₀ (ω + h_dir) - S.x₀ ω - fderiv ℝ S.x₀ ω h_dir := by
    dsimp only [x₁, x₂]
    rw [ssmForwardSol_initial S h hu hωh, ssmForwardSol_initial S h hu hω,
      ssmVarForwardSol_initial S h hu hω]
    abel
  rw [hinit] at hgr
  have hint_B : IntervalIntegrable (fun s ↦ ‖S.B s (ω + h_dir) (u s) - S.B s ω (u s) -
      fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir‖ / ‖h_dir‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_fderiv_diff_div h h.continuous_B h.continuous_domega_B
        hu'.1 hu'.2 hω hωh)
  have hint_A : IntervalIntegrable (fun s ↦ ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
      fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ / ‖h_dir‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_fderiv_diff_div h h.continuous_A h.continuous_domega_A
        hu'.1 hu'.2 hω hωh)
  have hint_dA : IntervalIntegrable (fun s ↦ ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖)
      volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω hωh)
  have hint_f : IntervalIntegrable (fun s ↦ ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmForwardField_caratheodory S h hu hωh).integrableOn_comp hx₂_cont).sub
        (hf_int.add hz_int)).norm)
  have hmono := intervalIntegral.integral_mono_on S.hT.le (hint_f.div_const ‖h_dir‖)
    ((hint_B.add (hint_A.const_mul M_x')).add (hint_dA.const_mul M_z')) fun s hs ↦ by
      have hdiff : f₁ s (x₂ s) - f₂ s (x₂ s) =
          (S.B s (ω + h_dir) (u s) - S.B s ω (u s) - fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir) +
          matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir) (ssmForwardSol S h u hu ω s) +
          matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s))
            (ssmVarForwardSol S h u hu ω s h_dir) := by
        dsimp only [f₁, f₂, x₂]
        rw [matVec_add_right, matVec_sub_left, matVec_sub_left, matVec_sub_left]; abel
      rw [hdiff, div_le_iff₀ hpos]
      have h1 : ‖matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
          fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir) (ssmForwardSol S h u hu ω s)‖ ≤
          M_x' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ := by
        refine (norm_matVec_le _ _).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM_x s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have h2 : ‖matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s))
          (ssmVarForwardSol S h u hu ω s h_dir)‖ ≤
          M_z' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * ‖h_dir‖ := by
        refine (norm_matVec_le _ _).trans ?_
        have hzh : ‖ssmVarForwardSol S h u hu ω s h_dir‖ ≤ M_z' * ‖h_dir‖ :=
          ((ssmVarForwardSol S h u hu ω s).le_opNorm h_dir).trans
            (mul_le_mul_of_nonneg_right ((hM_z s hs).trans (le_max_left _ _)) hpos.le)
        calc ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * ‖ssmVarForwardSol S h u hu ω s h_dir‖
          _ ≤ ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * (M_z' * ‖h_dir‖) :=
              mul_le_mul_of_nonneg_left hzh (norm_nonneg _)
          _ = _ := by ring
      have htri : ‖(S.B s (ω + h_dir) (u s) - S.B s ω (u s) -
          fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir) +
          matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir) (ssmForwardSol S h u hu ω s) +
          matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s))
            (ssmVarForwardSol S h u hu ω s h_dir)‖ ≤
          ‖S.B s (ω + h_dir) (u s) - S.B s ω (u s) -
            fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir‖ +
          M_x' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ +
          M_z' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * ‖h_dir‖ :=
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl h1)) h2))
      refine htri.trans_eq ?_
      field_simp [hpos.ne']
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (hint_B.add (hint_A.const_mul M_x')) (hint_dA.const_mul M_z'),
    intervalIntegral.integral_add hint_B (hint_A.const_mul M_x'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hdiv : ‖x₁ t - x₂ t‖ / ‖h_dir‖ ≤ R h_dir := by
    have h1 := div_le_div_of_nonneg_right hgr hpos.le
    rw [mul_div_right_comm, add_div] at h1
    have h2 : ‖S.x₀ (ω + h_dir) - S.x₀ ω - fderiv ℝ S.x₀ ω h_dir‖ / ‖h_dir‖ +
        (∫ s in (0 : ℝ)..S.T, ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖) / ‖h_dir‖ ≤
        (‖S.x₀ (ω + h_dir) - S.x₀ ω - fderiv ℝ S.x₀ ω h_dir‖ / ‖h_dir‖ +
          (∫ s in (0 : ℝ)..S.T, ‖S.B s (ω + h_dir) (u s) - S.B s ω (u s) -
            fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir‖ / ‖h_dir‖) +
          M_x' * (∫ s in (0 : ℝ)..S.T, ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ / ‖h_dir‖) +
          M_z' * ∫ s in (0 : ℝ)..S.T, ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖) := by
      linarith [hmono]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))
  simpa only [x₁, x₂, sub_add_eq_sub_sub] using (div_le_iff₀ hpos).mp hdiv

/-- For every admissible control `u`, `ω ∈ S.Ω_tilde`, and `t ∈ [0, T]`, `ssmForwardSol` is
Fr\'echet differentiable with respect to `ω` with derivative `ssmVarForwardSol S h u hu ω t`. -/
theorem hasFDerivAt_omega_ssmForwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    HasFDerivAt (fun ω' ↦ ssmForwardSol S h u hu ω' t) (ssmVarForwardSol S h u hu ω t) ω :=
  (hasFDerivAt_uniform_ssmForwardSol S h hu hω).2 t ht

/-- Uniform-in-`t ∈ [0, T]` continuity and sup-norm convergence in `ω ∈ S.Ω_tilde` of
`ssmVarForwardSol`. -/
theorem uniform_omega_ssmVarForwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.Ω_tilde) :
    (∀ ε > 0, ∃ δ > 0, ∀ ω' ∈ S.Ω_tilde, ‖ω' - ω‖ < δ → ∀ t ∈ Icc 0 S.T,
        ‖ssmVarForwardSol S h u hu ω' t - ssmVarForwardSol S h u hu ω t‖ < ε) ∧
      Tendsto (fun ω' ↦ sSup ((fun t ↦
        ‖ssmVarForwardSol S h u hu ω' t - ssmVarForwardSol S h u hu ω t‖) '' Icc 0 S.T))
        (𝓝[S.Ω_tilde] ω) (𝓝 0) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  obtain ⟨δ_b, hδ_b_pos, hδ_b_sub, C_dA, _, hbound_dA⟩ :=
    exists_ball_bound_on_Icc_U h h.continuous_domega_A hω
  obtain ⟨M_x, hM_x⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmForwardSol S h hu hω)
  obtain ⟨M_z, hM_z⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmVarForwardSol S h hu hω)
  let M_x' := max M_x 0
  let M_z' := max M_z 0
  let sx : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    sSup ((fun t ↦ ‖ssmForwardSol S h u hu ω' t - ssmForwardSol S h u hu ω t‖) '' Icc 0 S.T)
  let R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    (‖fderiv ℝ S.x₀ ω' - fderiv ℝ S.x₀ ω‖ +
      M_z' * (∫ s in (0 : ℝ)..S.T, ‖S.A s ω' (u s) - S.A s ω (u s)‖) +
      S.T * C_dA * sx ω' +
      M_x' * (∫ s in (0 : ℝ)..S.T, ‖fderiv ℝ (fun η ↦ S.A s η (u s)) ω' -
        fderiv ℝ (fun η ↦ S.A s η (u s)) ω‖) +
      ∫ s in (0 : ℝ)..S.T, ‖fderiv ℝ (fun η ↦ S.B s η (u s)) ω' -
        fderiv ℝ (fun η ↦ S.B s η (u s)) ω‖) * Real.exp (S.T * M_A)
  have hdx0_t : Tendsto (fun ω' ↦ ‖fderiv ℝ S.x₀ ω' - fderiv ℝ S.x₀ ω‖)
      (𝓝[S.Ω_tilde] ω) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun ω' ↦ ‖fderiv ℝ S.x₀ ω' - fderiv ℝ S.x₀ ω‖) S.Ω_tilde ω :=
      ((h.contDiff_x0.continuousOn_fderiv_of_isOpen h.isOpen_tilde le_rfl ω hω).sub
        continuousWithinAt_const).norm
    simpa only [sub_self, norm_zero] using hc.tendsto
  have hA_t := tendsto_integral_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω
  have hsx_t := tendsto_ssmForwardSol_uniform_omega S h hu hω
  have hdA_t := tendsto_integral_norm_diff_of_continuousOn h h.continuous_domega_A hu'.1 hu'.2 hω
  have hdB_t := tendsto_integral_norm_diff_of_continuousOn h h.continuous_domega_B hu'.1 hu'.2 hω
  have hR : Tendsto R (𝓝[S.Ω_tilde] ω) (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_mul] using
      ((((hdx0_t.add (hA_t.const_mul M_z')).add (hsx_t.const_mul (S.T * C_dA))).add
        (hdA_t.const_mul M_x')).add hdB_t).mul_const (Real.exp (S.T * M_A))
  refine tendsto_uniform_and_sup_of_bound (S := S) hR ?_
  have hmem : Metric.ball ω δ_b ∈ 𝓝[S.Ω_tilde] ω :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ω hδ_b_pos)
  filter_upwards [hmem] with ω' hω'_ball t ht
  have hω' : ω' ∈ S.Ω_tilde := hδ_b_sub hω'_ball
  have hf_int := (ssmVarForwardField_caratheodory S h hu hω).integrableOn_comp
    (continuousOn_ssmVarForwardSol S h hu hω)
  have hgr := norm_sub_le_forward_full (f₂ := fun s _ ↦
      (matVecLI (S.A s ω (u s))).comp (ssmVarForwardSol S h u hu ω s) +
        ((matVecApplyCLM (ssmForwardSol S h u hu ω s)).comp
          (fderiv ℝ (fun η ↦ S.A s η (u s)) ω) +
          fderiv ℝ (fun η ↦ S.B s η (u s)) ω)) h.hM_A_pos.le
    (ssmVarForwardField_caratheodory S h hu hω') (continuousOn_ssmVarForwardSol S h hu hω')
    (continuousOn_ssmVarForwardSol S h hu hω) hf_int
    (fun r hr ↦ by
      rw [ssmVarForwardSol_initial S h hu hω']
      exact ssmVarForwardSol_eq_add_intervalIntegral S h hu hω' r hr)
    (fun r hr ↦ by
      rw [ssmVarForwardSol_initial S h hu hω]
      exact ssmVarForwardSol_eq_add_intervalIntegral S h hu hω r hr) t ht
  rw [ssmVarForwardSol_initial S h hu hω', ssmVarForwardSol_initial S h hu hω] at hgr
  refine hgr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  have hint_A : IntervalIntegrable (fun s ↦ ‖S.A s ω' (u s) - S.A s ω (u s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω hω')
  have hint_dA : IntervalIntegrable (fun s ↦ ‖fderiv ℝ (fun η ↦ S.A s η (u s)) ω' -
      fderiv ℝ (fun η ↦ S.A s η (u s)) ω‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_domega_A hu'.1 hu'.2 hω hω')
  have hint_dB : IntervalIntegrable (fun s ↦ ‖fderiv ℝ (fun η ↦ S.B s η (u s)) ω' -
      fderiv ℝ (fun η ↦ S.B s η (u s)) ω‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_domega_B hu'.1 hu'.2 hω hω')
  have hint_f : IntervalIntegrable (fun s ↦
      ‖((matVecLI (S.A s ω' (u s))).comp (ssmVarForwardSol S h u hu ω s) +
          ((matVecApplyCLM (ssmForwardSol S h u hu ω' s)).comp
            (fderiv ℝ (fun η ↦ S.A s η (u s)) ω') +
            fderiv ℝ (fun η ↦ S.B s η (u s)) ω')) -
        ((matVecLI (S.A s ω (u s))).comp (ssmVarForwardSol S h u hu ω s) +
          ((matVecApplyCLM (ssmForwardSol S h u hu ω s)).comp
            (fderiv ℝ (fun η ↦ S.A s η (u s)) ω) +
            fderiv ℝ (fun η ↦ S.B s η (u s)) ω))‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmVarForwardField_caratheodory S h hu hω').integrableOn_comp
        (continuousOn_ssmVarForwardSol S h hu hω)).sub hf_int).norm)
  have hmono := intervalIntegral.integral_mono_on S.hT.le hint_f
    ((((hint_A.const_mul M_z').add (intervalIntegrable_const (c := C_dA * sx ω'))).add
      (hint_dA.const_mul M_x')).add hint_dB) fun s hs ↦ by
      have heq : ((matVecLI (S.A s ω' (u s))).comp (ssmVarForwardSol S h u hu ω s) +
            ((matVecApplyCLM (ssmForwardSol S h u hu ω' s)).comp
              (fderiv ℝ (fun η ↦ S.A s η (u s)) ω') +
              fderiv ℝ (fun η ↦ S.B s η (u s)) ω')) -
          ((matVecLI (S.A s ω (u s))).comp (ssmVarForwardSol S h u hu ω s) +
            ((matVecApplyCLM (ssmForwardSol S h u hu ω s)).comp
              (fderiv ℝ (fun η ↦ S.A s η (u s)) ω) +
              fderiv ℝ (fun η ↦ S.B s η (u s)) ω)) =
          (matVecLI (S.A s ω' (u s) - S.A s ω (u s))).comp (ssmVarForwardSol S h u hu ω s) +
            ((matVecApplyCLM (ssmForwardSol S h u hu ω' s)).comp
              (fderiv ℝ (fun η ↦ S.A s η (u s)) ω') -
              (matVecApplyCLM (ssmForwardSol S h u hu ω s)).comp
                (fderiv ℝ (fun η ↦ S.A s η (u s)) ω)) +
            (fderiv ℝ (fun η ↦ S.B s η (u s)) ω' - fderiv ℝ (fun η ↦ S.B s η (u s)) ω) := by
        ext h_dir
        simp only [add_apply, sub_apply,
          ContinuousLinearMap.comp_apply, matVecLI_apply, matVec_sub_left]
        abel
      rw [heq]
      have h1 : ‖(matVecLI (S.A s ω' (u s) - S.A s ω (u s))).comp
          (ssmVarForwardSol S h u hu ω s)‖ ≤ M_z' * ‖S.A s ω' (u s) - S.A s ω (u s)‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [matVecLI.norm_map, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM_z s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have h2 : ‖(matVecApplyCLM (ssmForwardSol S h u hu ω' s)).comp
            (fderiv ℝ (fun η ↦ S.A s η (u s)) ω') -
          (matVecApplyCLM (ssmForwardSol S h u hu ω s)).comp
            (fderiv ℝ (fun η ↦ S.A s η (u s)) ω)‖ ≤
          C_dA * sx ω' + M_x' * ‖fderiv ℝ (fun η ↦ S.A s η (u s)) ω' -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω‖ := by
        refine norm_matVecApplyCLM_comp_sub_le.trans (add_le_add ?_ ?_)
        · rw [mul_comm]
          exact mul_le_mul (hbound_dA s hs ω' hω'_ball (u s) (hu'.2 s hs))
            (norm_sub_le_sSup_Icc (continuousOn_ssmForwardSol S h hu hω')
              (continuousOn_ssmForwardSol S h hu hω) hs) (norm_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_right ((hM_x s hs).trans (le_max_left _ _)) (norm_nonneg _)
      exact ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) le_rfl)).trans_eq (by ring)
  rw [intervalIntegral.integral_add
      (((hint_A.const_mul M_z').add (intervalIntegrable_const (c := C_dA * sx ω'))).add
        (hint_dA.const_mul M_x')) hint_dB,
    intervalIntegral.integral_add
      ((hint_A.const_mul M_z').add (intervalIntegrable_const (c := C_dA * sx ω')))
      (hint_dA.const_mul M_x'),
    intervalIntegral.integral_add (hint_A.const_mul M_z')
      (intervalIntegrable_const (c := C_dA * sx ω')),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have h_assoc : S.T * (C_dA * sx ω') = S.T * C_dA * sx ω' := by ring
  linarith

/-- Joint continuity of `(t, ω) ↦ ssmVarForwardSol S h u hu ω t` on `[0, T] × S.Ω_tilde`. -/
theorem continuousOn_ssmVarForwardSol_prod (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmVarForwardSol S h u hu p.2 p.1) (Icc 0 S.T ×ˢ S.Ω_tilde) :=
  continuousOn_prod_of_uniform_omega
    (fun _ hω ↦ continuousOn_ssmVarForwardSol S h hu hω)
    (fun _ hω ↦ (uniform_omega_ssmVarForwardSol S h hu hω).1)

/-- When `u` is continuous on `[0, T]`, the state trajectory `(t, ω) ↦ ssmForwardSol ... ω t`
is jointly $C^1$ on `[0, T] × S.Ω_tilde`. -/
theorem contDiffOn_ssmForwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) :
    ContDiffOn ℝ 1 (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmForwardSol S h u (isAdmissibleControl_of_continuousOn hu_cont hu_U) q.2 q.1)
      (Icc 0 S.T ×ˢ S.Ω_tilde) := by
  let hu := isAdmissibleControl_of_continuousOn hu_cont hu_U
  have hu_prod : ContinuousOn (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      (q.1, q.2, u q.1)) (Icc 0 S.T ×ˢ S.Ω_tilde) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk
      (hu_cont.comp continuousOn_fst fun _ hq ↦ hq.1))
  have hmaps : MapsTo (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      (q.1, q.2, u q.1)) (Icc 0 S.T ×ˢ S.Ω_tilde) (Icc 0 S.T ×ˢ S.Ω_tilde ×ˢ S.U) :=
    fun q hq ↦ ⟨hq.1, hq.2, hu_U q.1 hq.1⟩
  have hcont_t : ContinuousOn (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      matVec (S.A q.1 q.2 (u q.1)) (ssmForwardSol S h u hu q.2 q.1) + S.B q.1 q.2 (u q.1))
      (Icc 0 S.T ×ˢ S.Ω_tilde) :=
    (continuous_matVec.comp_continuousOn ((h.continuous_A.comp hu_prod hmaps).prodMk
      (continuousOn_ssmForwardSol_prod S h hu))).add (h.continuous_B.comp hu_prod hmaps)
  exact contDiffOn_one_prod_Icc_of_partial S.hT h.isOpen_tilde
    (fun t ht ω hω ↦ hasDerivWithinAt_ssmForwardSol S h hu_cont hu_U hω t ht)
    (fun t ht ω hω ↦ hasFDerivAt_omega_ssmForwardSol S h hu hω ht)
    hcont_t (continuousOn_ssmVarForwardSol_prod S h hu)

end ForwardVariational

end Papers.arxiv_2603_13587
