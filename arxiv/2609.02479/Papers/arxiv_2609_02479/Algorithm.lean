module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Jun Dong, "Accelerated
   Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms
   for Comonotone Inclusions", arXiv:2609.02479, https://arxiv.org/abs/2609.02479. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02479.Discretization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Double Inertial Halpern Forward-Backward Splitting Algorithm and Trajectory Consistency

This module formalizes under standard Lean axioms the trajectory-level $\mathcal{O}(h^2)$
discretization consistency theorems along strong global solutions and the Double Inertial Halpern
Forward-Backward Splitting (DI-H-FBS) algorithm from `arXiv:2609.02479`:

1. **Trajectory-level $\mathcal{O}(h^2)$ consistency along strong global solutions**: essential
   boundedness of $\ddot{x}(t)$ and Lipschitz continuity of $\dot{x}(t)$ on compact intervals
   $[t_0, T]$ along any `IsStrongGlobalSol`, together with trajectory-level endpoint balance
   (Eq. 24), second-difference, and shifted Halpern (Eq. 25) $\mathcal{O}(h^2)$ consistency bounds.
2. **DI-H-FBS algorithm, algebraic equivalence, stationarity, and special cases**: admissibility
   predicate, recursive iteration sequence `dihfbsIter`, bracket equivalence for $v_n$, fixed-point
   invariance on $\mathrm{zer}(A+B)$, and exact reductions to classical Forward-Backward Splitting,
   Lorenz–Pock inertial FBS, relaxed inertial FBS, and Cholamjiak–Cholamjiak–Suantai inertial
   Halpern FBS.

## Main declarations

- `IsStrongGlobalSol.exists_ae_norm_ddx_le_and_lipschitz_dx`,
  `IsStrongGlobalSol.exists_endpoint_balance_consistency`,
  `IsStrongGlobalSol.exists_second_diff_consistency`,
  `IsStrongGlobalSol.exists_shifted_halpern_consistency`
- `IsAdmissibleDIHFBSParams`, `dihfbsInitStep`, `dihfbsW`, `dihfbsZ`, `dihfbsY`, `dihfbsV`,
  `dihfbsStep`, `dihfbsIter`, `dihfbsV_eq_bracket`, `dihfbsStep_eq_bracket`,
  `dihfbsIter_eq_const_of_mem_zeroSet`, `dihfbsIter_classical_fbs`, `dihfbsIter_lorenz_pock`,
  `dihfbsIter_relaxed_inertial_fbs`, `dihfbsIter_cholamjiak`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.02479`):
- Section 5.1 (lines 958–1025), Eq. (24) (`\label{eq:compact_balance}`), Eq. (25)
  (`\label{eq:compact_halpern}`): `IsStrongGlobalSol.exists_ae_norm_ddx_le_and_lipschitz_dx`,
  `IsStrongGlobalSol.exists_endpoint_balance_consistency`,
  `IsStrongGlobalSol.exists_second_diff_consistency`,
  `IsStrongGlobalSol.exists_shifted_halpern_consistency`, `dihfbsV_eq_bracket`,
  `dihfbsStep_eq_bracket`, `dihfbsIter_classical_fbs`, `dihfbsIter_lorenz_pock`,
  `dihfbsIter_relaxed_inertial_fbs`, `dihfbsIter_cholamjiak`.
- Algorithm 1 (`\label{alg:DIH_FBS}`, lines 1027–1047): `IsAdmissibleDIHFBSParams`,
  `dihfbsInitStep`, `dihfbsW`, `dihfbsZ`, `dihfbsY`, `dihfbsV`, `dihfbsStep`, `dihfbsIter`,
  `dihfbsIter_eq_const_of_mem_zeroSet`.

-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_02479

/-! ### 1. Trajectory-Level $\mathcal{O}(h^2)$ Consistency Along Strong Global Solutions -/

section TrajectoryConsistency

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ae_gt_of_restrict_Icc_alg {t₀ T : ℝ} : ∀ᵐ t ∂volume.restrict (Icc t₀ T), t₀ < t := by
  have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with t ht_ne ht_mem
  exact lt_of_le_of_ne ht_mem.1 (Ne.symm ht_ne)

private lemma exists_nonneg_bound_of_continuousOn_Icc {E : Type*} [SeminormedAddCommGroup E]
    {t₀ T : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Icc t₀ T)) :
    ∃ M ≥ 0, ∀ t ∈ Icc t₀ T, ‖g t‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨max 0 M₀, le_max_left _ _, fun t ht ↦ (hM₀ t ht).trans (le_max_right _ _)⟩

private lemma exists_bound_and_lip_of_contDiffOn_Ici {t₀ T : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici t₀)) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ t ∈ Icc t₀ T, |f t| ≤ M) ∧
      (∀ t ∈ Ioc t₀ T, |deriv f t| ≤ L) ∧
      (∀ s ∈ Icc t₀ T, ∀ t ∈ Icc t₀ T, |f s - f t| ≤ L * |s - t|) := by
  have hsub : Icc t₀ T ⊆ Ici t₀ := Icc_subset_Ici_self
  obtain ⟨M, hM, hf_bd⟩ := exists_nonneg_bound_of_continuousOn_Icc (hf.continuousOn.mono hsub)
  obtain ⟨L, hL, hdf_bd⟩ := exists_nonneg_bound_of_continuousOn_Icc
    ((hf.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).mono hsub)
  refine ⟨M, L, hM, hL, fun t ht ↦ Real.norm_eq_abs _ ▸ hf_bd t ht, fun t ht ↦ ?_,
    fun s hs t ht ↦ ?_⟩
  · rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht.1), ← Real.norm_eq_abs]
    exact hdf_bd t ⟨ht.1.le, ht.2⟩
  · have h_le := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc t₀ T)
      (fun u hu ↦ (hf.differentiableOn one_ne_zero u (hsub hu)).hasDerivWithinAt.mono hsub)
      (fun u hu ↦ hdf_bd u hu) (convex_Icc t₀ T) ht hs
    simpa only [Real.norm_eq_abs] using h_le

/-- **Essential boundedness of $\ddot{x}$ and Lipschitz continuity of $\dot{x}$ on compact time
intervals**: under `AssumptionH1Full` and `AssumptionH2`, for every strong global solution $x$ and
every $T \ge t_0$, `deriv (derivWithin x (Ici t₀))` is essentially bounded on $[t_0, T]$ and
`derivWithin x (Ici t₀)` is Lipschitz continuous on $[t_0, T]$. -/
theorem IsStrongGlobalSol.exists_ae_norm_ddx_le_and_lipschitz_dx [CompleteSpace H]
    {ρ ν t₀ γMin γMax T : ℝ} {A : H → Set H} {B : H → H} {lam γ δ θ φ ψ : ℝ → ℝ}
    {x₀ u₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSol t₀ A B lam γ (auxAlpha δ (auxGamma θ φ ψ))
      (auxBeta lam θ (auxGamma θ φ ψ)) (auxB lam θ δ (auxGamma θ φ ψ)) x₀ u₀ x)
    (hH1 : AssumptionH1Full ρ ν t₀ γMin γMax A B lam γ δ θ φ ψ) (hH2 : AssumptionH2 A B)
    (ht₀T : t₀ ≤ T) :
    ∃ L_v ≥ 0,
      (∀ᵐ t ∂volume.restrict (Icc t₀ T), ‖deriv (derivWithin x (Ici t₀)) t‖ ≤ L_v) ∧
      (∀ s ∈ Icc t₀ T, ∀ t ∈ Icc t₀ T,
        ‖derivWithin x (Ici t₀) s - derivWithin x (Ici t₀) t‖ ≤ L_v * |s - t|) := by
  have hsub : Icc t₀ T ⊆ Ici t₀ := Icc_subset_Ici_self
  set Γ := auxGamma θ φ ψ
  set dx := derivWithin x (Ici t₀)
  have hΓ_c1 : ContDiffOn ℝ 1 Γ (Ici t₀) := contDiffOn_auxGamma hH1.2.2.1 hH1.2.2.2.1 hH1.2.2.2.2.1
  obtain ⟨M_δ, L_δ, hM_δ, hL_δ, hδ_bd, hdδ_bd, -⟩ := exists_bound_and_lip_of_contDiffOn_Ici
    (T := T) hH1.2.1
  obtain ⟨_, L_Γ, -, hL_Γ, -, hdΓ_bd, -⟩ := exists_bound_and_lip_of_contDiffOn_Ici (T := T) hΓ_c1
  obtain ⟨M_lamθ, L_lamθ, hM_lamθ, hL_lamθ, hlamθ_bd, hdlamθ_bd, -⟩ :=
    exists_bound_and_lip_of_contDiffOn_Ici (T := T) (hH1.core.2.2.2.1.mul hH1.2.2.1)
  obtain ⟨_, L_lam, -, hL_lam, -, hdlam_bd, -⟩ :=
    exists_bound_and_lip_of_contDiffOn_Ici (T := T) hH1.core.2.2.2.1
  obtain ⟨_, L_γ, -, hL_γ, -, hdγ_bd, -⟩ :=
    exists_bound_and_lip_of_contDiffOn_Ici (T := T) hH1.core.2.2.2.2.1
  obtain ⟨M_invΓ, hM_invΓ, hinvΓ_bd⟩ := exists_nonneg_bound_of_continuousOn_Icc (T := T)
    ((continuousOn_const.sub (hΓ_c1.continuousOn.mono hsub)).inv₀
      fun t ht ↦ (sub_pos.mpr (hH1.2.2.2.2.2 t (hsub ht)).2.2.2.2).ne')
  obtain ⟨M_invδ, hM_invδ, hinvδ_bd⟩ := exists_nonneg_bound_of_continuousOn_Icc (T := T)
    ((hH1.2.1.continuousOn.mono hsub).inv₀ fun t ht ↦ (hH1.2.2.2.2.2 t (hsub ht)).1.ne')
  obtain ⟨M_invlam, hM_invlam, hinvlam_bd⟩ := exists_nonneg_bound_of_continuousOn_Icc (T := T)
    ((hH1.core.2.2.2.1.continuousOn.mono hsub).inv₀ fun t ht ↦ (hH1.core.lam_pos (hsub ht)).ne')
  obtain ⟨M_v, hM_v, hv_bd⟩ :=
    exists_nonneg_bound_of_continuousOn_Icc (hx.2.1.continuousOn.mono hsub)
  obtain ⟨xBar, hxBar⟩ := hH2
  obtain ⟨M_x, hM_x, hx_bd⟩ := exists_nonneg_bound_of_continuousOn_Icc
    ((hx.1.continuousOn.mono hsub).sub continuousOn_const : ContinuousOn (fun t ↦ x t - xBar) _)
  obtain ⟨M_B, hM_B, hB_bd⟩ := exists_nonneg_bound_of_continuousOn_Icc
    (((hH1.core.2.2.1.lipschitzWith hH1.core.2.1).continuous.comp_continuousOn
      (hx.1.continuousOn.mono hsub)) : ContinuousOn (fun t ↦ B (x t)) _)
  have hR_ac : IsLocallyACOnIci t₀ (fun s ↦ fbResidualOp A B (γ s) (x s)) :=
    isLocallyACOnIci_fbResidualOp hH1.core ⟨xBar, hxBar⟩ hx.1
  have hT_ac : IsLocallyACOnIci t₀ (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) :=
    isLocallyACOnIci_splittingOp hH1.core ⟨xBar, hxBar⟩ hx.1
  obtain ⟨M_R, hM_R, hR_bd⟩ :=
    exists_nonneg_bound_of_continuousOn_Icc (hR_ac.continuousOn.mono hsub)
  obtain ⟨M_T, hM_T, hT_bd⟩ :=
    exists_nonneg_bound_of_continuousOn_Icc (hT_ac.continuousOn.mono hsub)
  obtain ⟨ΩLow, hΩ_pos, hΩ_le⟩ := hH1.core.exists_pos_le_omegaConst
  have hν_pos : 0 < ν := hH1.core.2.1
  have hγMin_pos : 0 < γMin := hH1.core.gammaMin_pos
  let M_α : ℝ := (M_δ + L_Γ) * M_invΓ + L_δ * M_invδ
  let M_β : ℝ := M_lamθ * M_invΓ
  let M_b : ℝ := (L_lamθ + M_lamθ * (L_δ * M_invδ)) * M_invΓ
  let M_dR : ℝ := 4 * (1 / ΩLow + 4) * (ν / γMin) * M_v +
    (2 * M_x + 8 * ν * M_B) * L_γ / γMin
  let M_dT : ℝ := L_lam * M_invlam ^ 2 * M_R + M_invlam * M_dR
  let L_v : ℝ := M_α * M_v + M_β * M_dT + M_b * M_T
  have hL_v_nn : 0 ≤ L_v := by dsimp only [L_v, M_α, M_β, M_b, M_dR, M_dT]; positivity
  have hinv_lam_ac : IsLocallyACOnIci t₀ (fun s ↦ (lam s)⁻¹) :=
    hH1.core.isLocallyACOnIci_lam.inv fun s hs ↦ (hH1.core.lam_pos hs).ne'
  have hddx_ae : ∀ᵐ t ∂volume.restrict (Icc t₀ T), ‖deriv dx t‖ ≤ L_v := by
    filter_upwards [ae_gt_of_restrict_Icc_alg, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub hH1.core.isLocallyACOnIci_lam.ae_hasDerivAt,
      ae_restrict_of_ae_restrict_of_subset hsub (hinv_lam_ac.ae_hasDerivAt_smul hR_ac),
      ae_restrict_of_ae_restrict_of_subset hsub
        (ae_norm_deriv_fbResidualOp_le_of_omegaLow hH1.core hΩ_pos hΩ_le hxBar hx.1),
      ae_restrict_of_ae_restrict_of_subset hsub hx.2.2.1]
      with t ht_gt ht_Icc hlam_d hprod_d hdR_le hode
    have ht_Ioc : t ∈ Ioc t₀ T := ⟨ht_gt, ht_Icc.2⟩
    have ht_Ici : t ∈ Ici t₀ := ht_Icc.1
    have hinvΓ_t : |(1 - Γ t)⁻¹| ≤ M_invΓ := by
      simpa only [Real.norm_eq_abs, Pi.inv_apply, Pi.sub_apply] using hinvΓ_bd t ht_Icc
    have hinvδ_t : |(δ t)⁻¹| ≤ M_invδ := by
      simpa only [Real.norm_eq_abs, Pi.inv_apply] using hinvδ_bd t ht_Icc
    have hinvlam_t : |(lam t)⁻¹| ≤ M_invlam := by
      simpa only [Real.norm_eq_abs, Pi.inv_apply] using hinvlam_bd t ht_Icc
    have hα_le : |auxAlpha δ Γ t| ≤ M_α := by
      rw [auxAlpha_apply, div_eq_mul_inv, div_eq_mul_inv]
      have h1 : |δ t - deriv Γ t| ≤ M_δ + L_Γ :=
        (abs_sub _ _).trans (add_le_add (hδ_bd t ht_Icc) (hdΓ_bd t ht_Ioc))
      have hp1 : |(δ t - deriv Γ t) * (1 - Γ t)⁻¹| ≤ (M_δ + L_Γ) * M_invΓ := by
        rw [abs_mul]
        exact mul_le_mul h1 hinvΓ_t (abs_nonneg _) (by positivity)
      have hp2 : |deriv δ t * (δ t)⁻¹| ≤ L_δ * M_invδ := by
        rw [abs_mul]
        exact mul_le_mul (hdδ_bd t ht_Ioc) hinvδ_t (abs_nonneg _) hL_δ
      exact (abs_sub _ _).trans (add_le_add hp1 hp2)
    have hβ_le : |auxBeta lam θ Γ t| ≤ M_β := by
      rw [auxBeta_apply, div_eq_mul_inv, abs_mul]
      exact mul_le_mul (hlamθ_bd t ht_Icc) hinvΓ_t (abs_nonneg _) hM_lamθ
    have hb_le : |auxB lam θ δ Γ t| ≤ M_b := by
      rw [auxB_apply, div_eq_mul_inv, div_eq_mul_inv, abs_mul]
      have h1 : |lam t * θ t * (deriv δ t * (δ t)⁻¹)| ≤ M_lamθ * (L_δ * M_invδ) := by
        rw [abs_mul (lam t * θ t), abs_mul (deriv δ t)]
        exact mul_le_mul (hlamθ_bd t ht_Icc)
          (mul_le_mul (hdδ_bd t ht_Ioc) hinvδ_t (abs_nonneg _) hL_δ) (by positivity) hM_lamθ
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hdlamθ_bd t ht_Ioc) h1))
        hinvΓ_t (abs_nonneg _) (by positivity)
    have hγ_ge : γMin ≤ γ t := (hH1.core.gamma_mem_Icc ht_Ici).1
    have hγ_pos : 0 < γ t := hH1.core.gamma_pos ht_Ici
    have hdR_t : ‖deriv (fun s ↦ fbResidualOp A B (γ s) (x s)) t‖ ≤ M_dR := by
      rw [← hx.derivWithin_eq_deriv_of_gt ht_gt] at hdR_le
      have h1 : 4 * (1 / ΩLow + 4) * (ν / γ t) * ‖dx t‖ ≤
          4 * (1 / ΩLow + 4) * (ν / γMin) * M_v :=
        mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hν_pos.le hγMin_pos hγ_ge)
          (by positivity)) (hv_bd t ht_Icc) (norm_nonneg _) (by positivity)
      have hx_t : ‖x t - xBar‖ ≤ M_x := hx_bd t ht_Icc
      have hB_t : ‖B (x t)‖ ≤ M_B := hB_bd t ht_Icc
      have hnum_le : 2 * ‖x t - xBar‖ + 8 * ν * ‖B (x t)‖ ≤ 2 * M_x + 8 * ν * M_B := by
        have hB8 : 8 * ν * ‖B (x t)‖ ≤ 8 * ν * M_B :=
          mul_le_mul_of_nonneg_left hB_t (by positivity)
        linarith
      have h2 : 2 * |deriv γ t| / γ t * ‖x t - xBar‖ + 8 * ν * |deriv γ t| / γ t * ‖B (x t)‖ ≤
          (2 * M_x + 8 * ν * M_B) * L_γ / γMin := by
        rw [show 2 * |deriv γ t| / γ t * ‖x t - xBar‖ + 8 * ν * |deriv γ t| / γ t * ‖B (x t)‖ =
          (2 * ‖x t - xBar‖ + 8 * ν * ‖B (x t)‖) * |deriv γ t| / γ t by ring]
        exact div_le_div₀ (by positivity)
          (mul_le_mul hnum_le (hdγ_bd t ht_Ioc) (abs_nonneg _) (by positivity))
          hγMin_pos hγ_ge
      dsimp only [M_dR]; linarith
    have hdT_t : ‖deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t‖ ≤ M_dT := by
      have hT_eq : (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) =
          fun s ↦ (lam s)⁻¹ • fbResidualOp A B (γ s) (x s) := rfl
      rw [hT_eq, hprod_d.deriv]
      have hd_inv : deriv (fun s ↦ (lam s)⁻¹) t = -deriv lam t * ((lam t)⁻¹) ^ 2 := by
        have hinv_d : HasDerivAt (fun s ↦ (lam s)⁻¹) (-deriv lam t / lam t ^ 2) t :=
          hlam_d.inv (hH1.core.lam_pos ht_Ici).ne'
        rw [hinv_d.deriv]
        ring
      rw [hd_inv]
      have htri := norm_add_le ((-deriv lam t * ((lam t)⁻¹) ^ 2) • fbResidualOp A B (γ t) (x t))
        ((lam t)⁻¹ • deriv (fun s ↦ fbResidualOp A B (γ s) (x s)) t)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_pow] at htri
      have hp1 : |deriv lam t| * |(lam t)⁻¹| ^ 2 * ‖fbResidualOp A B (γ t) (x t)‖ ≤
          L_lam * M_invlam ^ 2 * M_R :=
        mul_le_mul (mul_le_mul (hdlam_bd t ht_Ioc)
          (pow_le_pow_left₀ (abs_nonneg _) hinvlam_t 2)
          (sq_nonneg _) hL_lam) (hR_bd t ht_Icc) (norm_nonneg _) (by positivity)
      have hp2 : |(lam t)⁻¹| * ‖deriv (fun s ↦ fbResidualOp A B (γ s) (x s)) t‖ ≤
          M_invlam * M_dR :=
        mul_le_mul hinvlam_t hdR_t (norm_nonneg _) hM_invlam
      dsimp only [M_dT]; linarith
    have hddx_eq : deriv dx t =
        -(auxAlpha δ Γ t • dx t +
          auxBeta lam θ Γ t • deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t +
          auxB lam θ δ Γ t • splittingOp A B (lam t) (γ t) (x t)) :=
      eq_neg_of_add_eq_zero_left (by rw [← hode]; abel)
    rw [hddx_eq, norm_neg]
    have htri1 := norm_add_le
      (auxAlpha δ Γ t • dx t +
        auxBeta lam θ Γ t • deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t)
      (auxB lam θ δ Γ t • splittingOp A B (lam t) (γ t) (x t))
    have htri2 := norm_add_le (auxAlpha δ Γ t • dx t)
      (auxBeta lam θ Γ t • deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t)
    rw [norm_smul, Real.norm_eq_abs] at htri1
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at htri2
    have hv_t : ‖dx t‖ ≤ M_v := hv_bd t ht_Icc
    have hm1 := mul_le_mul hα_le hv_t (norm_nonneg _) (by dsimp [M_α]; positivity)
    have hm2 := mul_le_mul hβ_le hdT_t (norm_nonneg _) (by dsimp [M_β]; positivity)
    have hm3 := mul_le_mul hb_le (hT_bd t ht_Icc) (norm_nonneg _) (by dsimp [M_b]; positivity)
    dsimp only [L_v]; linarith
  refine ⟨L_v, hL_v_nn, hddx_ae, ?_⟩
  have hlip_ord : ∀ {s t : ℝ}, s ∈ Icc t₀ T → t ∈ Icc t₀ T → s ≤ t →
      ‖dx t - dx s‖ ≤ L_v * (t - s) := fun {s t} hs ht hst ↦ by
    have hint_T : IntegrableOn (deriv dx) (Icc t₀ T) volume :=
      hx.2.1.locallyIntegrableOn_deriv ht₀T
    have his : IntervalIntegrable (deriv dx) volume t₀ s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hint_T.mono_set (Icc_subset_Icc_right hs.2))
    have hit : IntervalIntegrable (deriv dx) volume s t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
        (hint_T.mono_set (Icc_subset_Icc hs.1 ht.2))
    have hdiff_eq : dx t - dx s = ∫ u in s..t, deriv dx u := by
      have h1 := hx.2.1.eq_add_intervalIntegral hs.1
      have h2 := hx.2.1.eq_add_intervalIntegral ht.1
      have hadd := intervalIntegral.integral_add_adjacent_intervals his hit
      dsimp only [dx] at hadd ⊢
      rw [h1, h2, ← hadd]; abel
    have hae_st : ∀ᵐ u ∂volume.restrict (Icc s t), ‖deriv dx u‖ ≤ L_v :=
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 ht.2) hddx_ae
    calc ‖dx t - dx s‖ = ‖∫ u in s..t, deriv dx u‖ := by rw [hdiff_eq]
      _ ≤ ∫ u in s..t, ‖deriv dx u‖ := intervalIntegral.norm_integral_le_integral_norm hst
      _ ≤ ∫ _ in s..t, L_v :=
          intervalIntegral.integral_mono_ae_restrict hst hit.norm intervalIntegrable_const hae_st
      _ = L_v * (t - s) := by simp [mul_comm]
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hlip_ord hs ht hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hlip_ord ht hs hts

/-- **Trajectory-level endpoint balance $\mathcal{O}(h^2)$ consistency (Eq. 24)**: under
`AssumptionH1Full` and `AssumptionH2`, every strong global solution $x$ on $[t_0, +\infty)$
satisfies the uniform endpoint balance truncation bound over $[t_0, T]$ with anchor
$\hat{x} = \Phi(t_0) - \Psi(t_0)$. -/
theorem IsStrongGlobalSol.exists_endpoint_balance_consistency [CompleteSpace H]
    {ρ ν t₀ γMin γMax T : ℝ} {A : H → Set H} {B : H → H} {lam γ δ θ φ ψ : ℝ → ℝ}
    {x₀ u₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSol t₀ A B lam γ (auxAlpha δ (auxGamma θ φ ψ))
      (auxBeta lam θ (auxGamma θ φ ψ)) (auxB lam θ δ (auxGamma θ φ ψ)) x₀ u₀ x)
    (hH1 : AssumptionH1Full ρ ν t₀ γMin γMax A B lam γ δ θ φ ψ) (hH2 : AssumptionH2 A B)
    (ht₀T : t₀ ≤ T) :
    let Γ := auxGamma θ φ ψ
    let dx := derivWithin x (Ici t₀)
    let xHat := shdsPhi δ x dx t₀ - shdsPsi A B δ θ Γ γ x dx t₀
    ∃ C ≥ 0, ∀ {h : ℝ}, 0 < h → ∀ {n : ℕ}, 1 ≤ n →
      gridPt t₀ h (n - 1) ∈ Set.Icc t₀ T → gridPt t₀ h n ∈ Set.Icc t₀ T →
      let tn1 := gridPt t₀ h (n - 1)
      let tn := gridPt t₀ h n
      let wn := x tn + φ tn • (x tn - x tn1)
      let yn := MonotoneOperator.resolvent A (γ tn) (wn - γ tn • B wn)
      ‖x tn - ((δ tn * h) • xHat + (1 - δ tn * h) • x tn1 +
          Γ tn • (x tn - x tn1) - (h * θ tn) • (wn - yn))‖ ≤ C * h ^ 2 := by
  dsimp only
  have hsub : Icc t₀ T ⊆ Ici t₀ := Icc_subset_Ici_self
  set Γ := auxGamma θ φ ψ
  set dx := derivWithin x (Ici t₀)
  obtain ⟨L_v, -, -, hdx_lip⟩ := hx.exists_ae_norm_ddx_le_and_lipschitz_dx hH1 hH2 ht₀T
  obtain ⟨M_v, -, hdx_bd⟩ := exists_nonneg_bound_of_continuousOn_Icc (hx.2.1.continuousOn.mono hsub)
  obtain ⟨M_δ, _, -, -, hδ_bd, -, -⟩ := exists_bound_and_lip_of_contDiffOn_Ici (T := T) hH1.2.1
  obtain ⟨M_θ, _, -, -, hθ_bd, -, -⟩ := exists_bound_and_lip_of_contDiffOn_Ici (T := T) hH1.2.2.1
  obtain ⟨M_φ, _, -, -, hφ_bd, -, -⟩ := exists_bound_and_lip_of_contDiffOn_Ici (T := T) hH1.2.2.2.1
  obtain ⟨M_1Γ, -, h1Γ_bd⟩ := exists_nonneg_bound_of_continuousOn_Icc (T := T)
    (continuousOn_const.sub ((contDiffOn_auxGamma hH1.2.2.1 hH1.2.2.2.1
      hH1.2.2.2.2.1).continuousOn.mono hsub))
  exact norm_endpoint_balance_sub_le hH1.core.1 hH1.core.2.1 hH1.core.2.2.1
    hH1.core.2.2.2.2.2.1 hH1.core.2.2.2.2.2.2.1 ht₀T
    (fun t ht ↦ hH1.core.gamma_mem_Icc ht.1) (fun t ht ↦ hx.hasDerivWithinAt ht.1)
    hdx_bd hdx_lip hδ_bd hθ_bd hφ_bd
    (fun t ht ↦ by simpa only [Real.norm_eq_abs, Pi.sub_apply] using h1Γ_bd t ht)
    (fun t ht ↦ ⟨(hH1.2.2.2.2.2 t ht.1).1.ne', hx.shdsPhi_sub_shdsPsi_eq_const hH1 hH2 ht.1⟩)

/-- **Trajectory-level second-difference $\mathcal{O}(h^2)$ consistency**: under
`AssumptionH1Full` and `AssumptionH2`, every strong global solution $x$ satisfies
$\|(x(t_{n+1}) - x(t_n)) - (x(t_n) - x(t_{n-1}))\| \le L_v h^2$ uniformly over $[t_0, T]$. -/
theorem IsStrongGlobalSol.exists_second_diff_consistency [CompleteSpace H]
    {ρ ν t₀ γMin γMax T : ℝ} {A : H → Set H} {B : H → H} {lam γ δ θ φ ψ : ℝ → ℝ}
    {x₀ u₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSol t₀ A B lam γ (auxAlpha δ (auxGamma θ φ ψ))
      (auxBeta lam θ (auxGamma θ φ ψ)) (auxB lam θ δ (auxGamma θ φ ψ)) x₀ u₀ x)
    (hH1 : AssumptionH1Full ρ ν t₀ γMin γMax A B lam γ δ θ φ ψ) (hH2 : AssumptionH2 A B)
    (ht₀T : t₀ ≤ T) :
    ∃ L_v ≥ 0, ∀ {h : ℝ}, 0 < h → ∀ {n : ℕ}, 1 ≤ n →
      gridPt t₀ h (n - 1) ∈ Set.Icc t₀ T →
      gridPt t₀ h n ∈ Set.Icc t₀ T →
      gridPt t₀ h (n + 1) ∈ Set.Icc t₀ T →
      ‖(x (gridPt t₀ h (n + 1)) - x (gridPt t₀ h n)) -
          (x (gridPt t₀ h n) - x (gridPt t₀ h (n - 1)))‖ ≤ L_v * h ^ 2 := by
  obtain ⟨L_v, hL_v, -, hdx_lip⟩ := hx.exists_ae_norm_ddx_le_and_lipschitz_dx hH1 hH2 ht₀T
  exact ⟨L_v, hL_v, fun {h} hh {n} hn htn1 htn htn2 ↦
    norm_second_diff_le (fun t ht ↦ hx.hasDerivWithinAt ht.1) hdx_lip hh hn htn1 htn htn2⟩

/-- **Trajectory-level shifted Halpern $\mathcal{O}(h^2)$ consistency (Eq. 25)**: under
`AssumptionH1Full` and `AssumptionH2`, every strong global solution $x$ on $[t_0, +\infty)$
satisfies the uniform shifted Halpern truncation bound over $[t_0, T]$ with anchor
$\hat{x} = \Phi(t_0) - \Psi(t_0)$. -/
theorem IsStrongGlobalSol.exists_shifted_halpern_consistency [CompleteSpace H]
    {ρ ν t₀ γMin γMax T : ℝ} {A : H → Set H} {B : H → H} {lam γ δ θ φ ψ : ℝ → ℝ}
    {x₀ u₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSol t₀ A B lam γ (auxAlpha δ (auxGamma θ φ ψ))
      (auxBeta lam θ (auxGamma θ φ ψ)) (auxB lam θ δ (auxGamma θ φ ψ)) x₀ u₀ x)
    (hH1 : AssumptionH1Full ρ ν t₀ γMin γMax A B lam γ δ θ φ ψ) (hH2 : AssumptionH2 A B)
    (ht₀T : t₀ ≤ T) :
    let Γ := auxGamma θ φ ψ
    let dx := derivWithin x (Ici t₀)
    let xHat := shdsPhi δ x dx t₀ - shdsPsi A B δ θ Γ γ x dx t₀
    ∃ C ≥ 0, ∀ {h : ℝ}, 0 < h → ∀ {n : ℕ}, 1 ≤ n →
      gridPt t₀ h (n - 1) ∈ Set.Icc t₀ T →
      gridPt t₀ h n ∈ Set.Icc t₀ T →
      gridPt t₀ h (n + 1) ∈ Set.Icc t₀ T →
      let tn1 := gridPt t₀ h (n - 1)
      let tn := gridPt t₀ h n
      let tn2 := gridPt t₀ h (n + 1)
      let wn := x tn + φ tn • (x tn - x tn1)
      let yn := MonotoneOperator.resolvent A (γ tn) (wn - γ tn • B wn)
      ‖x tn2 - ((δ tn * h) • xHat + (1 - δ tn * h) •
          (x tn + Γ tn • (x tn - x tn1) - (h * θ tn) • (wn - yn)))‖ ≤ C * h ^ 2 := by
  dsimp only
  have hsub : Icc t₀ T ⊆ Ici t₀ := Icc_subset_Ici_self
  set Γ := auxGamma θ φ ψ
  set dx := derivWithin x (Ici t₀)
  set xHat := shdsPhi δ x dx t₀ - shdsPsi A B δ θ Γ γ x dx t₀
  obtain ⟨xBar, hxBar⟩ := hH2
  obtain ⟨L_v, -, -, hdx_lip⟩ := hx.exists_ae_norm_ddx_le_and_lipschitz_dx hH1 ⟨xBar, hxBar⟩ ht₀T
  obtain ⟨M_v, -, hdx_bd⟩ := exists_nonneg_bound_of_continuousOn_Icc (hx.2.1.continuousOn.mono hsub)
  obtain ⟨_, L_γ, -, -, -, -, hγ_lip⟩ :=
    exists_bound_and_lip_of_contDiffOn_Ici (T := T) hH1.core.2.2.2.2.1
  obtain ⟨M_δ, L_δ, -, -, hδ_bd, -, hδ_lip⟩ :=
    exists_bound_and_lip_of_contDiffOn_Ici (T := T) hH1.2.1
  obtain ⟨M_θ, L_θ, -, -, hθ_bd, -, hθ_lip⟩ :=
    exists_bound_and_lip_of_contDiffOn_Ici (T := T) hH1.2.2.1
  obtain ⟨M_φ, _, -, -, hφ_bd, -, -⟩ :=
    exists_bound_and_lip_of_contDiffOn_Ici (T := T) hH1.2.2.2.1
  obtain ⟨M_Γ, L_Γ, -, -, hΓ_bd, -, hΓ_lip⟩ := exists_bound_and_lip_of_contDiffOn_Ici (T := T)
    (contDiffOn_auxGamma hH1.2.2.1 hH1.2.2.2.1 hH1.2.2.2.2.1)
  obtain ⟨M_x, -, hx_xBar⟩ := exists_nonneg_bound_of_continuousOn_Icc
    ((hx.1.continuousOn.mono hsub).sub continuousOn_const : ContinuousOn (fun t ↦ x t - xBar) _)
  obtain ⟨M_xHat, -, hx_xHat⟩ := exists_nonneg_bound_of_continuousOn_Icc
    ((hx.1.continuousOn.mono hsub).sub continuousOn_const : ContinuousOn (fun t ↦ x t - xHat) _)
  obtain ⟨M_B, -, hBx_bd⟩ := exists_nonneg_bound_of_continuousOn_Icc
    (((hH1.core.2.2.1.lipschitzWith hH1.core.2.1).continuous.comp_continuousOn
      (hx.1.continuousOn.mono hsub)) : ContinuousOn (fun t ↦ B (x t)) _)
  exact norm_shifted_halpern_sub_le hH1.core.1 hH1.core.2.1 hH1.core.2.2.1
    hH1.core.2.2.2.2.2.1 hH1.core.2.2.2.2.2.2.1 ht₀T
    (fun t ht ↦ hH1.core.gamma_mem_Icc ht.1) hγ_lip (fun t ht ↦ hx.hasDerivWithinAt ht.1)
    hdx_bd hdx_lip hδ_bd hδ_lip hθ_bd hθ_lip hφ_bd hΓ_bd hΓ_lip hxBar hx_xBar hBx_bd hx_xHat
    (fun t ht ↦ ⟨(hH1.2.2.2.2.2 t ht.1).1.ne',
      hx.shdsPhi_sub_shdsPsi_eq_const hH1 ⟨xBar, hxBar⟩ ht.1⟩)

end TrajectoryConsistency

/-! ### 2. Double Inertial Halpern Forward-Backward Splitting Algorithm (DI-H-FBS) -/

section DIHFBSAlgorithm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Admissibility conditions on the discrete parameter sequences
`δ θ φ ψ γ : ℕ → ℝ` for the Double Inertial Halpern Forward-Backward Splitting iteration
relative to comonotonicity constant `ρ` and cocoercivity constant `ν`:
$\delta_n \in (0, 1)$, $\theta_n \in [0, 1]$, $\phi_n, \psi_n \ge 0$,
$\Gamma_n := \theta_n \phi_n + (1 - \theta_n) \psi_n < 1$, and
$\gamma_n \in (\max\{0, -2\rho\}, 2\nu)$ for all $n \ge 0$. -/
structure IsAdmissibleDIHFBSParams (ρ ν : ℝ) (δ θ φ ψ γ : ℕ → ℝ) : Prop where
  δ_mem : ∀ n : ℕ, δ n ∈ Set.Ioo (0 : ℝ) 1
  θ_mem : ∀ n : ℕ, θ n ∈ Set.Icc (0 : ℝ) 1
  φ_nonneg : ∀ n : ℕ, 0 ≤ φ n
  ψ_nonneg : ∀ n : ℕ, 0 ≤ ψ n
  gammaCombo_lt_one : ∀ n : ℕ, gammaCombo (θ n) (φ n) (ψ n) < 1
  γ_mem : ∀ n : ℕ, γ n ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)

/-- Definitional unfolding of `IsAdmissibleDIHFBSParams`. -/
theorem isAdmissibleDIHFBSParams_def {ρ ν : ℝ} {δ θ φ ψ γ : ℕ → ℝ} :
    IsAdmissibleDIHFBSParams ρ ν δ θ φ ψ γ ↔
      (∀ n : ℕ, δ n ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ n : ℕ, θ n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n : ℕ, 0 ≤ φ n) ∧
      (∀ n : ℕ, 0 ≤ ψ n) ∧
      (∀ n : ℕ, gammaCombo (θ n) (φ n) (ψ n) < 1) ∧
      (∀ n : ℕ, γ n ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)) :=
  ⟨fun h ↦ ⟨h.δ_mem, h.θ_mem, h.φ_nonneg, h.ψ_nonneg, h.gammaCombo_lt_one, h.γ_mem⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Logical characterization of `IsAdmissibleDIHFBSParams`. -/
@[simp, grind =] theorem isAdmissibleDIHFBSParams_iff {ρ ν : ℝ} {δ θ φ ψ γ : ℕ → ℝ} :
    IsAdmissibleDIHFBSParams ρ ν δ θ φ ψ γ ↔
      (∀ n : ℕ, δ n ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ n : ℕ, θ n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n : ℕ, 0 ≤ φ n) ∧
      (∀ n : ℕ, 0 ≤ ψ n) ∧
      (∀ n : ℕ, gammaCombo (θ n) (φ n) (ψ n) < 1) ∧
      (∀ n : ℕ, γ n ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν)) :=
  isAdmissibleDIHFBSParams_def

/-- Initial step $x_1 = x_0 + \frac{\delta_0}{1 - \Gamma_0}(x_{\mathrm{anc}} - x_0) -
\frac{\theta_0}{1 - \Gamma_0}\bigl(x_0 - J_{\gamma_0 A}(x_0 - \gamma_0 B x_0)\bigr)$ of DI-H-FBS,
where $\Gamma_0 = \theta_0 \phi_0 + (1 - \theta_0) \psi_0$. -/
noncomputable def dihfbsInitStep (A : H → Set H) (B : H → H)
    (δ₀ θ₀ φ₀ ψ₀ γ₀ : ℝ) (xAnc x₀ : H) : H :=
  x₀ + (δ₀ / (1 - gammaCombo θ₀ φ₀ ψ₀)) • (xAnc - x₀) -
    (θ₀ / (1 - gammaCombo θ₀ φ₀ ψ₀)) • fbResidualOp A B γ₀ x₀

/-- Definitional unfolding of `dihfbsInitStep`. -/
theorem dihfbsInitStep_def (A : H → Set H) (B : H → H)
    (δ₀ θ₀ φ₀ ψ₀ γ₀ : ℝ) (xAnc x₀ : H) :
    dihfbsInitStep A B δ₀ θ₀ φ₀ ψ₀ γ₀ xAnc x₀ =
      x₀ + (δ₀ / (1 - gammaCombo θ₀ φ₀ ψ₀)) • (xAnc - x₀) -
        (θ₀ / (1 - gammaCombo θ₀ φ₀ ψ₀)) • fbResidualOp A B γ₀ x₀ := by rfl

/-- Evaluation formula for `dihfbsInitStep`. -/
@[simp, grind =] theorem dihfbsInitStep_apply (A : H → Set H) (B : H → H)
    (δ₀ θ₀ φ₀ ψ₀ γ₀ : ℝ) (xAnc x₀ : H) :
    dihfbsInitStep A B δ₀ θ₀ φ₀ ψ₀ γ₀ xAnc x₀ =
      x₀ + (δ₀ / (1 - gammaCombo θ₀ φ₀ ψ₀)) • (xAnc - x₀) -
        (θ₀ / (1 - gammaCombo θ₀ φ₀ ψ₀)) • fbResidualOp A B γ₀ x₀ := by rfl

/-- First inertial point $w_n = x_n + \phi_n (x_n - x_{n-1})$. -/
def dihfbsW (φn : ℝ) (xn xn1 : H) : H := xn + φn • (xn - xn1)

/-- Definitional unfolding of `dihfbsW`. -/
theorem dihfbsW_def (φn : ℝ) (xn xn1 : H) : dihfbsW φn xn xn1 = xn + φn • (xn - xn1) := by rfl

/-- Evaluation formula for `dihfbsW`. -/
@[simp, grind =] theorem dihfbsW_apply (φn : ℝ) (xn xn1 : H) :
    dihfbsW φn xn xn1 = xn + φn • (xn - xn1) := by rfl

/-- Second inertial point $z_n = x_n + \psi_n (x_n - x_{n-1})$. -/
def dihfbsZ (ψn : ℝ) (xn xn1 : H) : H := xn + ψn • (xn - xn1)

/-- Definitional unfolding of `dihfbsZ`. -/
theorem dihfbsZ_def (ψn : ℝ) (xn xn1 : H) : dihfbsZ ψn xn xn1 = xn + ψn • (xn - xn1) := by rfl

/-- Evaluation formula for `dihfbsZ`. -/
@[simp, grind =] theorem dihfbsZ_apply (ψn : ℝ) (xn xn1 : H) :
    dihfbsZ ψn xn xn1 = xn + ψn • (xn - xn1) := by rfl

/-- Resolvent update $y_n = J_{\gamma_n A}(w_n - \gamma_n B w_n)$. -/
noncomputable def dihfbsY (A : H → Set H) (B : H → H) (γn φn : ℝ) (xn xn1 : H) : H :=
  MonotoneOperator.resolvent A γn (dihfbsW φn xn xn1 - γn • B (dihfbsW φn xn xn1))

/-- Definitional unfolding of `dihfbsY`. -/
theorem dihfbsY_def (A : H → Set H) (B : H → H) (γn φn : ℝ) (xn xn1 : H) :
    dihfbsY A B γn φn xn xn1 =
      MonotoneOperator.resolvent A γn (dihfbsW φn xn xn1 - γn • B (dihfbsW φn xn xn1)) := by rfl

/-- Evaluation formula for `dihfbsY`. -/
@[simp, grind =] theorem dihfbsY_apply (A : H → Set H) (B : H → H) (γn φn : ℝ) (xn xn1 : H) :
    dihfbsY A B γn φn xn xn1 =
      MonotoneOperator.resolvent A γn (dihfbsW φn xn xn1 - γn • B (dihfbsW φn xn xn1)) := by rfl

/-- Shifted combination $v_n = (1 - \theta_n) z_n + \theta_n y_n$. -/
def dihfbsV (θn : ℝ) (yn zn : H) : H := (1 - θn) • zn + θn • yn

/-- Definitional unfolding of `dihfbsV`. -/
theorem dihfbsV_def (θn : ℝ) (yn zn : H) : dihfbsV θn yn zn = (1 - θn) • zn + θn • yn := by rfl

/-- Evaluation formula for `dihfbsV`. -/
@[simp, grind =] theorem dihfbsV_apply (θn : ℝ) (yn zn : H) :
    dihfbsV θn yn zn = (1 - θn) • zn + θn • yn := by rfl

/-- Single step $x_{n+1} = \delta_n x_{\mathrm{anc}} + (1 - \delta_n) v_n$ of DI-H-FBS. -/
noncomputable def dihfbsStep (A : H → Set H) (B : H → H)
    (δn θn φn ψn γn : ℝ) (xAnc xn xn1 : H) : H :=
  δn • xAnc + (1 - δn) • dihfbsV θn (dihfbsY A B γn φn xn xn1) (dihfbsZ ψn xn xn1)

/-- Definitional unfolding of `dihfbsStep`. -/
theorem dihfbsStep_def (A : H → Set H) (B : H → H)
    (δn θn φn ψn γn : ℝ) (xAnc xn xn1 : H) :
    dihfbsStep A B δn θn φn ψn γn xAnc xn xn1 =
      δn • xAnc + (1 - δn) • dihfbsV θn (dihfbsY A B γn φn xn xn1) (dihfbsZ ψn xn xn1) := by rfl

/-- Evaluation formula for `dihfbsStep`. -/
@[simp, grind =] theorem dihfbsStep_apply (A : H → Set H) (B : H → H)
    (δn θn φn ψn γn : ℝ) (xAnc xn xn1 : H) :
    dihfbsStep A B δn θn φn ψn γn xAnc xn xn1 =
      δn • xAnc + (1 - δn) • dihfbsV θn (dihfbsY A B γn φn xn xn1) (dihfbsZ ψn xn xn1) := by rfl

/-- Full recursive sequence $\{x_n\}_{n \in \mathbb{N}}$ generated by the DI-H-FBS iteration
from anchor $x_{\mathrm{anc}}$ and starting point $x_0$. -/
noncomputable def dihfbsIter (A : H → Set H) (B : H → H)
    (δ θ φ ψ γ : ℕ → ℝ) (xAnc x₀ : H) : ℕ → H
  | 0 => x₀
  | 1 => dihfbsInitStep A B (δ 0) (θ 0) (φ 0) (ψ 0) (γ 0) xAnc x₀
  | n + 2 => dihfbsStep A B (δ (n + 1)) (θ (n + 1)) (φ (n + 1)) (ψ (n + 1)) (γ (n + 1))
      xAnc (dihfbsIter A B δ θ φ ψ γ xAnc x₀ (n + 1))
      (dihfbsIter A B δ θ φ ψ γ xAnc x₀ n)

/-- Base value $x_0$ of `dihfbsIter`. -/
@[simp] theorem dihfbsIter_zero (A : H → Set H) (B : H → H)
    (δ θ φ ψ γ : ℕ → ℝ) (xAnc x₀ : H) :
    dihfbsIter A B δ θ φ ψ γ xAnc x₀ 0 = x₀ := by rfl

/-- First iterate $x_1$ of `dihfbsIter`. -/
@[simp] theorem dihfbsIter_one (A : H → Set H) (B : H → H)
    (δ θ φ ψ γ : ℕ → ℝ) (xAnc x₀ : H) :
    dihfbsIter A B δ θ φ ψ γ xAnc x₀ 1 =
      dihfbsInitStep A B (δ 0) (θ 0) (φ 0) (ψ 0) (γ 0) xAnc x₀ := by rfl

/-- Recursive update formula for $x_{n+1}$ ($n \ge 1$) in `dihfbsIter`. -/
theorem dihfbsIter_succ_of_pos (A : H → Set H) (B : H → H)
    (δ θ φ ψ γ : ℕ → ℝ) (xAnc x₀ : H) {n : ℕ} (hn : 1 ≤ n) :
    dihfbsIter A B δ θ φ ψ γ xAnc x₀ (n + 1) =
      dihfbsStep A B (δ n) (θ n) (φ n) (ψ n) (γ n) xAnc
        (dihfbsIter A B δ θ φ ψ γ xAnc x₀ n)
        (dihfbsIter A B δ θ φ ψ γ xAnc x₀ (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [dihfbsIter]

/-- **Algebraic bracket equivalence**:
$v_n = (1 - \theta_n) z_n + \theta_n y_n = x_n + \Gamma_n (x_n - x_{n-1}) - \theta_n (w_n - y_n)$,
where $\Gamma_n = \theta_n \phi_n + (1 - \theta_n) \psi_n$. -/
theorem dihfbsV_eq_bracket (θn φn ψn : ℝ) (xn xn1 yn : H) :
    dihfbsV θn yn (dihfbsZ ψn xn xn1) =
      xn + gammaCombo θn φn ψn • (xn - xn1) -
        θn • (dihfbsW φn xn xn1 - yn) := by
  simp only [dihfbsV, dihfbsZ, dihfbsW, gammaCombo_apply]
  module

/-- Exact step equivalence using the bracket identity:
$x_{n+1} = \delta_n x_{\mathrm{anc}} + (1 - \delta_n)\bigl(x_n + \Gamma_n(x_n - x_{n-1}) -
\theta_n(w_n - y_n)\bigr)$. -/
theorem dihfbsStep_eq_bracket (A : H → Set H) (B : H → H)
    (δn θn φn ψn γn : ℝ) (xAnc xn xn1 : H) :
    dihfbsStep A B δn θn φn ψn γn xAnc xn xn1 =
      δn • xAnc + (1 - δn) •
        (xn + gammaCombo θn φn ψn • (xn - xn1) -
          θn • (dihfbsW φn xn xn1 - dihfbsY A B γn φn xn xn1)) := by
  rw [dihfbsStep, dihfbsV_eq_bracket]

/-- **Fixed-point stationarity of DI-H-FBS**: if $x_{\mathrm{anc}} = x_0 \in \mathrm{zer}(A + B)$
and $\gamma_n > \max(0, -2\rho)$ for all $n$, then `dihfbsIter` remains identically equal to $x_0$
for all $n$. -/
theorem dihfbsIter_eq_const_of_mem_zeroSet [CompleteSpace H] {ρ : ℝ} {A : H → Set H} {B : H → H}
    (hA : IsMaximalRhoComonotone ρ A)
    (δ θ φ ψ γ : ℕ → ℝ) (hγ : ∀ n : ℕ, max 0 (-2 * ρ) < γ n)
    {x₀ : H}
    (hx₀ : x₀ ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) :
    ∀ n : ℕ, dihfbsIter A B δ θ φ ψ γ x₀ x₀ n = x₀ := by
  have hR0 : ∀ n : ℕ, fbResidualOp A B (γ n) x₀ = 0 := fun n ↦ by
    have hγ0 : 0 < γ n := lt_of_le_of_lt (le_max_left 0 (-2 * ρ)) (hγ n)
    have h2ρ : -2 * ρ < γ n := (max_lt_iff.mp (hγ n)).2
    exact (fbResidualOp_eq_zero_iff_mem_zeroSet hA hγ0 (by linarith) x₀).mpr hx₀
  have hY0 : ∀ n : ℕ, MonotoneOperator.resolvent A (γ n) (x₀ - γ n • B x₀) = x₀ := fun n ↦ by
    have h := hR0 n
    rw [fbResidualOp_def, sub_eq_zero] at h
    exact h.symm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 =>
      simp only [dihfbsIter_one, dihfbsInitStep_def, hR0 0, sub_self, smul_zero, add_zero,
        sub_zero]
    | m + 2 =>
      have hm1 : dihfbsIter A B δ θ φ ψ γ x₀ x₀ (m + 1) = x₀ := ih (m + 1) (by omega)
      have hm0 : dihfbsIter A B δ θ φ ψ γ x₀ x₀ m = x₀ := ih m (by omega)
      simp only [dihfbsIter, hm1, hm0, dihfbsStep, dihfbsV, dihfbsZ, dihfbsY, dihfbsW,
        sub_self, smul_zero, add_zero, hY0 (m + 1)]
      module

/-- **Special case 1 — Classical Forward-Backward Splitting**: when $\delta_n = 0$, $\phi_n = 0$,
$\psi_n = 0$, and $\theta_n = 1$, DI-H-FBS reduces to
$x_{n+1} = J_{\gamma_n A}(x_n - \gamma_n B x_n)$ for every $n \in \mathbb{N}$. -/
theorem dihfbsIter_classical_fbs (A : H → Set H) (B : H → H)
    (γ : ℕ → ℝ) (xAnc x₀ : H) (n : ℕ) :
    dihfbsIter A B (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) γ xAnc x₀ (n + 1) =
      MonotoneOperator.resolvent A (γ n)
        (dihfbsIter A B (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) γ xAnc x₀ n -
          γ n • B (dihfbsIter A B (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
            γ xAnc x₀ n)) := by
  cases n with
  | zero =>
    change dihfbsInitStep A B 0 1 0 0 (γ 0) xAnc x₀ =
      MonotoneOperator.resolvent A (γ 0) (x₀ - γ 0 • B x₀)
    simp only [dihfbsInitStep_def, gammaCombo_apply, fbResidualOp_def]
    norm_num
  | succ m =>
    rw [dihfbsIter_succ_of_pos A B _ _ _ _ _ xAnc x₀ (Nat.succ_pos m)]
    simp only [dihfbsStep, dihfbsV, dihfbsZ, dihfbsY, dihfbsW]
    norm_num

/-- **Special case 2 — Lorenz–Pock inertial FBS**: when $\delta_n = 0$, $\theta_n = 1$, and
$\psi_n = 0$, DI-H-FBS reduces for $n \ge 1$ to
$w_n = x_n + \phi_n (x_n - x_{n-1})$,
$x_{n+1} = J_{\gamma_n A}(w_n - \gamma_n B w_n)$. -/
theorem dihfbsIter_lorenz_pock (A : H → Set H) (B : H → H)
    (φ γ : ℕ → ℝ) (xAnc x₀ : H) {n : ℕ} (hn : 1 ≤ n) :
    let seq := dihfbsIter A B (fun _ ↦ 0) (fun _ ↦ 1) φ (fun _ ↦ 0) γ xAnc x₀
    let wn := seq n + φ n • (seq n - seq (n - 1))
    seq (n + 1) = MonotoneOperator.resolvent A (γ n) (wn - γ n • B wn) := by
  intro seq wn
  dsimp only [seq]
  rw [dihfbsIter_succ_of_pos A B _ _ φ _ γ xAnc x₀ hn]
  simp only [dihfbsStep, dihfbsV, dihfbsY, dihfbsW, sub_self, zero_smul, zero_add, sub_zero,
    one_smul]
  rfl

/-- **Relaxed inertial FBS reduction**: when $\delta_n = 0$ and $\phi_n = \psi_n$,
DI-H-FBS reduces for $n \ge 1$ to
$w_n = x_n + \phi_n (x_n - x_{n-1})$,
$x_{n+1} = (1 - \theta_n) w_n + \theta_n J_{\gamma_n A}(w_n - \gamma_n B w_n)$. -/
theorem dihfbsIter_relaxed_inertial_fbs (A : H → Set H) (B : H → H)
    (θ φ γ : ℕ → ℝ) (xAnc x₀ : H) {n : ℕ} (hn : 1 ≤ n) :
    let seq := dihfbsIter A B (fun _ ↦ 0) θ φ φ γ xAnc x₀
    let wn := seq n + φ n • (seq n - seq (n - 1))
    seq (n + 1) = (1 - θ n) • wn +
      θ n • MonotoneOperator.resolvent A (γ n) (wn - γ n • B wn) := by
  intro seq wn
  dsimp only [seq]
  rw [dihfbsIter_succ_of_pos A B _ θ φ φ γ xAnc x₀ hn]
  simp only [dihfbsStep, dihfbsV, dihfbsZ, dihfbsY, dihfbsW, zero_smul, sub_zero, one_smul,
    zero_add]
  rfl

/-- **Special case 3 — Cholamjiak–Cholamjiak–Suantai inertial Halpern FBS**: when $\psi_n = \phi_n$
and $\theta_n = 1$, DI-H-FBS reduces for $n \ge 1$ to
$w_n = x_n + \phi_n(x_n - x_{n-1})$,
$x_{n+1} = \delta_n x_{\mathrm{anc}} + (1 - \delta_n) J_{\gamma_n A}(w_n - \gamma_n B w_n)$. -/
theorem dihfbsIter_cholamjiak (A : H → Set H) (B : H → H)
    (δ φ γ : ℕ → ℝ) (xAnc x₀ : H) {n : ℕ} (hn : 1 ≤ n) :
    let seq := dihfbsIter A B δ (fun _ ↦ 1) φ φ γ xAnc x₀
    let wn := seq n + φ n • (seq n - seq (n - 1))
    seq (n + 1) = δ n • xAnc +
      (1 - δ n) • MonotoneOperator.resolvent A (γ n) (wn - γ n • B wn) := by
  intro seq wn
  dsimp only [seq]
  rw [dihfbsIter_succ_of_pos A B δ _ φ φ γ xAnc x₀ hn]
  simp only [dihfbsStep, dihfbsV, dihfbsY, dihfbsW, sub_self, zero_smul, zero_add, one_smul]
  rfl

end DIHFBSAlgorithm

end Papers.arxiv_2609_02479
