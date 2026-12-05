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

public import Papers.arxiv_2603_13587.BackwardVariational

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Control-Independent Uniform $\partial_\omega$ and $\omega$-Lipschitz Bounds (Lemma 4.1)

Control-independent uniform norm bounds on the Fr\'echet derivatives $\partial_\omega x(t, \omega)$
and $\partial_\omega p(t, \omega)$ and joint Lipschitz estimates on $[0, T] \times \Omega$ for
problem $(\mathbf{PS})$, proved under standard Lean axioms.

## Main declarations

* `exists_norm_ssmVarForwardSol_le`, `exists_bound_ssmVarForwardSol`,
  `norm_ssmForwardSol_sub_omega_le`, `norm_ssmForwardSol_sub_prod_le`.
* `exists_norm_ssmVarAdjointSol_le`, `exists_bound_ssmVarAdjointSol`,
  `norm_ssmAdjointSol_sub_omega_le`, `norm_ssmAdjointSol_sub_prod_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`):
Lemma 4.1 Parts (2)–(3), Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

section UniformOmegaBounds

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

/-- Control-independent uniform norm bound on `ssmVarForwardSol` over `[0, T] × S.Ω_set`. -/
theorem exists_norm_ssmVarForwardSol_le (h : SSMMainAssumption S M_out M_A M_B) :
    ∃ M_dX ≥ 0, ∀ (u : ℝ → EuclideanSpace ℝ (Fin m))
      (hu : IsAdmissibleControl S.toEnsembleProblem u),
      ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.Ω_set, ‖ssmVarForwardSol S h u hu ω t‖ ≤ M_dX := by
  obtain ⟨M_dx0, hM_dx0⟩ := h.isCompact_omega.exists_bound_of_continuousOn
    ((h.contDiff_x0.continuousOn_fderiv_of_isOpen h.isOpen_tilde le_rfl).mono S.hΩ_sub)
  obtain ⟨C_dA, hC_dA_nn, hC_dA⟩ := exists_omega_bound_on_Icc_U h h.continuous_domega_A
  obtain ⟨C_dB, hC_dB_nn, hC_dB⟩ := exists_omega_bound_on_Icc_U h h.continuous_domega_B
  let K_dX := constMX S M_A M_B * C_dA + C_dB
  refine ⟨(max M_dx0 0 + S.T * K_dX) * Real.exp (S.T * M_A), by
    have := S.hT.le; have := h.hM_A_pos.le; have := h.constMX_pos.le; positivity,
    fun u hu t ht ω hω ↦ ?_⟩
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  have hω_tilde := S.hΩ_sub hω
  have hgr := norm_le_of_forward_gronwall S.hT.le h.hM_A_pos.le
    (ssmVarForwardField_caratheodory S h hu hω_tilde)
    (continuousOn_ssmVarForwardSol S h hu hω_tilde)
    (fun r hr ↦ by
      rw [ssmVarForwardSol_initial S h hu hω_tilde]
      exact ssmVarForwardSol_eq_add_intervalIntegral S h hu hω_tilde r hr)
    (fun s hs ↦ by
      rw [ContinuousLinearMap.comp_zero, zero_add]
      exact (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
          ((norm_matVecApplyCLM_le _).trans (norm_ssmForwardSol_le_constMX S h hu hω s hs))
          (hC_dA s hs ω hω (u s) (hu'.2 s hs)) (norm_nonneg _) h.constMX_pos.le))
        (hC_dB s hs ω hω (u s) (hu'.2 s hs)))) t ht
  rw [ssmVarForwardSol_initial S h hu hω_tilde] at hgr
  exact hgr.trans (mul_le_mul_of_nonneg_right
    (add_le_add ((hM_dx0 ω hω).trans (le_max_left _ _)) le_rfl) (Real.exp_nonneg _))

/-- Control-independent uniform bound on the Fr\'echet derivative `∂_ω x(t, ω)` over
`[0, T] × S.Ω_set`. -/
theorem exists_bound_ssmVarForwardSol (h : SSMMainAssumption S M_out M_A M_B) :
    ∃ M_dX ≥ 0, ∀ (u : ℝ → EuclideanSpace ℝ (Fin m))
      (hu : IsAdmissibleControl S.toEnsembleProblem u),
      ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.Ω_set,
        ‖fderiv ℝ (fun ω' ↦ ssmForwardSol S h u hu ω' t) ω‖ ≤ M_dX := by
  obtain ⟨M_dX, hM_dX, hbd⟩ := exists_norm_ssmVarForwardSol_le S h
  refine ⟨M_dX, hM_dX, fun u hu t ht ω hω ↦ ?_⟩
  rw [(hasFDerivAt_omega_ssmForwardSol S h hu (S.hΩ_sub hω) ht).fderiv]
  exact hbd u hu t ht ω hω

/-- Control-independent uniform Lipschitz estimate in `ω ∈ S.Ω_set` for `ssmForwardSol`,
derived via convexity of `S.Ω_set` and the uniform `∂_ω x` bound. -/
theorem norm_ssmForwardSol_sub_omega_le (h : SSMMainAssumption S M_out M_A M_B) :
    ∃ L_Xω ≥ 0, ∀ (u : ℝ → EuclideanSpace ℝ (Fin m))
      (hu : IsAdmissibleControl S.toEnsembleProblem u),
      ∀ t ∈ Icc 0 S.T, ∀ ω₁ ∈ S.Ω_set, ∀ ω₂ ∈ S.Ω_set,
        ‖ssmForwardSol S h u hu ω₁ t - ssmForwardSol S h u hu ω₂ t‖ ≤ L_Xω * ‖ω₁ - ω₂‖ := by
  obtain ⟨M_dX, hM_dX, hbd⟩ := exists_norm_ssmVarForwardSol_le S h
  exact ⟨M_dX, hM_dX, fun u hu t ht ω₁ hω₁ ω₂ hω₂ ↦
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (fun ω hω ↦ (hasFDerivAt_omega_ssmForwardSol S h hu (S.hΩ_sub hω) ht).hasFDerivWithinAt)
      (fun ω hω ↦ hbd u hu t ht ω hω) h.convex_omega hω₂ hω₁⟩

/-- Control-independent uniform norm bound on `ssmVarAdjointSol` over `[0, T] × S.Ω_set`. -/
theorem exists_norm_ssmVarAdjointSol_le (h : SSMMainAssumption S M_out M_A M_B) :
    ∃ M_dP ≥ 0, ∀ (u : ℝ → EuclideanSpace ℝ (Fin m))
      (hu : IsAdmissibleControl S.toEnsembleProblem u),
      ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.Ω_set, ‖ssmVarAdjointSol S h u hu ω t‖ ≤ M_dP := by
  obtain ⟨M_dX, _, hbd_X⟩ := exists_norm_ssmVarForwardSol_le S h
  obtain ⟨M_dF, hM_dF⟩ := h.isCompact_omega.exists_bound_of_continuousOn
    ((h.contDiff_F.continuousOn_fderiv_of_isOpen h.isOpen_tilde le_rfl).mono S.hΩ_sub)
  obtain ⟨C_dA, _, hC_dA⟩ := exists_omega_bound_on_Icc_U h h.continuous_domega_A
  let K_dP := constMP S M_out M_A M_B * C_dA +
    2 * S.α * ‖S.C‖ * (‖S.C‖ * M_dX + max M_dF 0)
  have hK_nn : 0 ≤ K_dP := by
    have := h.constMP_nonneg; have := S.hα.le; positivity
  refine ⟨S.T * K_dP * Real.exp (S.T * M_A), by
    have := S.hT.le; have := h.hM_A_pos.le; positivity, fun u hu t ht ω hω ↦ ?_⟩
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  have hω_tilde := S.hΩ_sub hω
  exact norm_le_of_backward_gronwall S.hT.le h.hM_A_pos.le
    (ssmVarAdjointField_caratheodory S h hu hω_tilde)
    (continuousOn_ssmVarAdjointSol S h hu hω_tilde)
    (fun r hr ↦ by
      rw [zero_sub]; exact ssmVarAdjointSol_eq_sub_intervalIntegral S h hu hω_tilde r hr)
    (fun s hs ↦ by
      rw [ContinuousLinearMap.comp_zero, neg_zero, zero_add]
      have h1 : ‖-((matVecApplyCLM (ssmAdjointSol S h u hu ω s)).comp
            (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A s η (u s)) ω)))‖ ≤
          constMP S M_out M_A M_B * C_dA := by
        rw [norm_neg]; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine mul_le_mul ((norm_matVecApplyCLM_le _).trans
          (norm_ssmAdjointSol_le_constMP S h hu hω s hs)) ?_ (norm_nonneg _) h.constMP_nonneg
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖transposeCLM (p := n) (q := n)‖ * ‖fderiv ℝ (fun η ↦ S.A s η (u s)) ω‖
          _ ≤ 1 * C_dA := mul_le_mul
              (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
                rw [one_mul, transposeCLM_apply, norm_transpose_eq])
              (hC_dA s hs ω hω (u s) (hu'.2 s hs)) (norm_nonneg _) zero_le_one
          _ = C_dA := one_mul _
      have h2 : ‖(2 * S.α) • (matVecLI S.Cᵀ).comp
            ((matVecLI S.C).comp (ssmVarForwardSol S h u hu ω s) -
              (evalTargetAt S s).comp (fderiv ℝ S.F_target ω))‖ ≤
          2 * S.α * ‖S.C‖ * (‖S.C‖ * M_dX + max M_dF 0) := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hα]), mul_assoc (2 * S.α)]
        refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
          (by linarith [S.hα])
        rw [matVecLI.norm_map, norm_transpose_eq]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
          (norm_nonneg _)
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [matVecLI.norm_map]
          exact mul_le_mul_of_nonneg_left (hbd_X u hu s hs ω hω) (norm_nonneg _)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
            simpa only [one_mul] using mul_le_mul (norm_evalTargetAt_le S s)
              ((hM_dF ω hω).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)) t ht

/-- Control-independent uniform bound on the Fr\'echet derivative `∂_ω p(t, ω)` over
`[0, T] × S.Ω_set`. -/
theorem exists_bound_ssmVarAdjointSol (h : SSMMainAssumption S M_out M_A M_B) :
    ∃ M_dP ≥ 0, ∀ (u : ℝ → EuclideanSpace ℝ (Fin m))
      (hu : IsAdmissibleControl S.toEnsembleProblem u),
      ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.Ω_set,
        ‖fderiv ℝ (fun ω' ↦ ssmAdjointSol S h u hu ω' t) ω‖ ≤ M_dP := by
  obtain ⟨M_dP, hM_dP, hbd⟩ := exists_norm_ssmVarAdjointSol_le S h
  refine ⟨M_dP, hM_dP, fun u hu t ht ω hω ↦ ?_⟩
  rw [(hasFDerivAt_omega_ssmAdjointSol S h hu (S.hΩ_sub hω) ht).fderiv]
  exact hbd u hu t ht ω hω

/-- Control-independent uniform Lipschitz estimate in `ω ∈ S.Ω_set` for `ssmAdjointSol`,
derived via convexity of `S.Ω_set` and the uniform `∂_ω p` bound. -/
theorem norm_ssmAdjointSol_sub_omega_le (h : SSMMainAssumption S M_out M_A M_B) :
    ∃ L_Pω ≥ 0, ∀ (u : ℝ → EuclideanSpace ℝ (Fin m))
      (hu : IsAdmissibleControl S.toEnsembleProblem u),
      ∀ t ∈ Icc 0 S.T, ∀ ω₁ ∈ S.Ω_set, ∀ ω₂ ∈ S.Ω_set,
        ‖ssmAdjointSol S h u hu ω₁ t - ssmAdjointSol S h u hu ω₂ t‖ ≤ L_Pω * ‖ω₁ - ω₂‖ := by
  obtain ⟨M_dP, hM_dP, hbd⟩ := exists_norm_ssmVarAdjointSol_le S h
  exact ⟨M_dP, hM_dP, fun u hu t ht ω₁ hω₁ ω₂ hω₂ ↦
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (fun ω hω ↦ (hasFDerivAt_omega_ssmAdjointSol S h hu (S.hΩ_sub hω) ht).hasFDerivWithinAt)
      (fun ω hω ↦ hbd u hu t ht ω hω) h.convex_omega hω₂ hω₁⟩

/-- Control-independent joint Lipschitz estimate on `[0, T] × S.Ω_set` for `ssmForwardSol`. -/
theorem norm_ssmForwardSol_sub_prod_le (h : SSMMainAssumption S M_out M_A M_B) :
    ∃ L ≥ 0, ∀ (u : ℝ → EuclideanSpace ℝ (Fin m))
      (hu : IsAdmissibleControl S.toEnsembleProblem u),
      ∀ p ∈ Icc 0 S.T ×ˢ S.Ω_set, ∀ q ∈ Icc 0 S.T ×ˢ S.Ω_set,
        ‖ssmForwardSol S h u hu p.2 p.1 - ssmForwardSol S h u hu q.2 q.1‖ ≤ L * dist p q := by
  obtain ⟨L_Xω, hL_Xω, hω_le⟩ := norm_ssmForwardSol_sub_omega_le S h
  let L_Xt := M_A * constMX S M_A M_B + M_B
  have hL_Xt : 0 ≤ L_Xt := add_nonneg (mul_nonneg h.hM_A_pos.le h.constMX_pos.le) h.hM_B_pos.le
  refine ⟨L_Xt + L_Xω, add_nonneg hL_Xt hL_Xω, fun u hu p hp q hq ↦ ?_⟩
  have h1 := norm_ssmForwardSol_sub_le S h hu hp.2 hp.1 hq.1
  have h2 := hω_le u hu q.1 hq.1 p.2 hp.2 q.2 hq.2
  have hdt : |p.1 - q.1| ≤ dist p q :=
    Real.dist_eq p.1 q.1 ▸ (le_max_left (dist p.1 q.1) (dist p.2 q.2)).trans_eq Prod.dist_eq.symm
  have hdω : ‖p.2 - q.2‖ ≤ dist p q :=
    dist_eq_norm p.2 q.2 ▸ (le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans_eq Prod.dist_eq.symm
  calc ‖ssmForwardSol S h u hu p.2 p.1 - ssmForwardSol S h u hu q.2 q.1‖
    _ ≤ ‖ssmForwardSol S h u hu p.2 p.1 - ssmForwardSol S h u hu p.2 q.1‖ +
        ‖ssmForwardSol S h u hu p.2 q.1 - ssmForwardSol S h u hu q.2 q.1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L_Xt * |p.1 - q.1| + L_Xω * ‖p.2 - q.2‖ := add_le_add h1 h2
    _ ≤ L_Xt * dist p q + L_Xω * dist p q :=
        add_le_add (mul_le_mul_of_nonneg_left hdt hL_Xt) (mul_le_mul_of_nonneg_left hdω hL_Xω)
    _ = (L_Xt + L_Xω) * dist p q := by ring

/-- Control-independent joint Lipschitz estimate on `[0, T] × S.Ω_set` for `ssmAdjointSol`. -/
theorem norm_ssmAdjointSol_sub_prod_le (h : SSMMainAssumption S M_out M_A M_B) :
    ∃ L ≥ 0, ∀ (u : ℝ → EuclideanSpace ℝ (Fin m))
      (hu : IsAdmissibleControl S.toEnsembleProblem u),
      ∀ p ∈ Icc 0 S.T ×ˢ S.Ω_set, ∀ q ∈ Icc 0 S.T ×ˢ S.Ω_set,
        ‖ssmAdjointSol S h u hu p.2 p.1 - ssmAdjointSol S h u hu q.2 q.1‖ ≤ L * dist p q := by
  obtain ⟨L_Pω, hL_Pω, hω_le⟩ := norm_ssmAdjointSol_sub_omega_le S h
  let L_Pt := M_A * constMP S M_out M_A M_B +
    2 * S.α * ‖S.C‖ * (‖S.C‖ * constMX S M_A M_B + M_out)
  have hL_Pt : 0 ≤ L_Pt := by
    have := h.hM_A_pos.le; have := h.constMP_nonneg; have := S.hα.le
    have := h.constMX_pos.le; have := h.hM_out_pos.le; positivity
  refine ⟨L_Pt + L_Pω, add_nonneg hL_Pt hL_Pω, fun u hu p hp q hq ↦ ?_⟩
  have h1 := norm_ssmAdjointSol_sub_le S h hu hp.2 hp.1 hq.1
  have h2 := hω_le u hu q.1 hq.1 p.2 hp.2 q.2 hq.2
  have hdt : |p.1 - q.1| ≤ dist p q :=
    Real.dist_eq p.1 q.1 ▸ (le_max_left (dist p.1 q.1) (dist p.2 q.2)).trans_eq Prod.dist_eq.symm
  have hdω : ‖p.2 - q.2‖ ≤ dist p q :=
    dist_eq_norm p.2 q.2 ▸ (le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans_eq Prod.dist_eq.symm
  calc ‖ssmAdjointSol S h u hu p.2 p.1 - ssmAdjointSol S h u hu q.2 q.1‖
    _ ≤ ‖ssmAdjointSol S h u hu p.2 p.1 - ssmAdjointSol S h u hu p.2 q.1‖ +
        ‖ssmAdjointSol S h u hu p.2 q.1 - ssmAdjointSol S h u hu q.2 q.1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L_Pt * |p.1 - q.1| + L_Pω * ‖p.2 - q.2‖ := add_le_add h1 h2
    _ ≤ L_Pt * dist p q + L_Pω * dist p q :=
        add_le_add (mul_le_mul_of_nonneg_left hdt hL_Pt) (mul_le_mul_of_nonneg_left hdω hL_Pω)
    _ = (L_Pt + L_Pω) * dist p q := by ring

end UniformOmegaBounds

end Papers.arxiv_2603_13587
