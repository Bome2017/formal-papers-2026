/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.NearTerminalLimit

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Near-Terminal Asymptotic Expansions (`Remark \ref{terminal_semiconcavity_rem}`)

Formalization of the near-terminal asymptotic expansions of
`Remark \ref{terminal_semiconcavity_rem}` (`\eqref{terminal_hessian_phi}`,
`\eqref{terminal_directional_osl}`, `\eqref{Ceta_terminal_expansion}`, and the componentwise
covariance expansion) from Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift
optimizer for non-convex optimization* (`arXiv:2605.24485`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:

* `tendsto_hessianMatrix_phiLambda_locally_uniform`: locally uniform convergence
  `D_x^2 Φ_λ(t, ·) → (T / λ) D^2 f` as `t ↑ T` (`\eqref{terminal_hessian_phi}`).
* `inner_barycenter_sub_near_terminal`: near-terminal directional one-sided Lipschitz expansion
  (`\eqref{terminal_directional_osl}`).
* `traceCovSegment_near_terminal`: near-terminal segment trace covariance expansion
  (`\eqref{Ceta_terminal_expansion}`).
* `condTermCov_near_terminal`: near-terminal componentwise covariance expansion
  (`Remark \ref{terminal_semiconcavity_rem}`, line 652).

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Remark `\ref{terminal_semiconcavity_rem}` (`lines 619–655`):
  `tendsto_hessianMatrix_phiLambda_locally_uniform` (`\eqref{terminal_hessian_phi}`),
  `inner_barycenter_sub_near_terminal` (`\eqref{terminal_directional_osl}`),
  `traceCovSegment_near_terminal` (`\eqref{Ceta_terminal_expansion}`),
  `condTermCov_near_terminal` (`line 652`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 4. Near-Terminal Asymptotic Expansions (`Remark \ref{terminal_semiconcavity_rem}`) -/

section NearTerminalExpansions

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Remark 2.9(2) (Hessian convergence `\eqref{terminal_hessian_phi}`).**
As `t ↑ T`, `D_x^2 Φ_λ(t, ·)` converges to `(T / λ) D^2 f` locally uniformly on `ℝ^d`. -/
theorem tendsto_hessianMatrix_phiLambda_locally_uniform (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    TendstoUniformlyOn (fun t x ↦ hessianMatrix (phiLambda f T β lam t) x)
      (fun x ↦ (T / lam) • hessianMatrix f x) (𝓝[<] T) K := by
  by_cases hKne : K.Nonempty
  · refine tendstoUniformlyOn_of_matrix_entry fun i j ↦ ?_
    set ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    set ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    set piGibbs := gibbsDensity f T β lam
    have hπ_cd2 := contDiff_gibbsDensity hf T β lam
    have hπ_cd1 : ContDiff ℝ 1 piGibbs := hπ_cd2.of_le (by norm_num)
    have hDπ_cd1 : ContDiff ℝ 1 (fderiv ℝ piGibbs) := hπ_cd2.fderiv_right (m := 1) le_rfl
    obtain ⟨m, hm, hm_bound, hev⟩ := exists_min_gibbsDensity_on hf hT hβ hlam hK hKne
    have hD2h_lim := tendsto_fderiv_fderiv_hLambda_locally_uniform hf hT hβ hlam K hK
    have hinv_lim : TendstoUniformlyOn (fun t x ↦ (hLambda f T β lam t x)⁻¹)
        (fun x ↦ (piGibbs x)⁻¹) (𝓝[<] T) K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hev (by positivity : 0 < ε * m ^ 2 / 4)] with t ht x hx
      obtain ⟨_, hdiff_h, hinv_diff⟩ := ht x hx
      rw [Real.dist_eq]
      calc |(piGibbs x)⁻¹ - (hLambda f T β lam t x)⁻¹|
          ≤ (4 / m ^ 2) * |hLambda f T β lam t x - piGibbs x| := hinv_diff
        _ < (4 / m ^ 2) * (ε * m ^ 2 / 4) := by gcongr
        _ = ε := by field_simp [hm.ne']
    have hinv_bdd : ∀ x ∈ K, |(piGibbs x)⁻¹| ≤ 2 / m := fun x hx ↦ by
      have hπ_pos : 0 < piGibbs x := gibbsDensity_pos hf hT hβ hlam x
      rw [abs_of_pos (inv_pos.2 hπ_pos), inv_le_comm₀ hπ_pos (by positivity), inv_div]
      linarith [hm_bound x hx]
    have hinv2_lim : TendstoUniformlyOn (fun t x ↦ (hLambda f T β lam t x)⁻¹ ^ 2)
        (fun x ↦ (piGibbs x)⁻¹ ^ 2) (𝓝[<] T) K := by
      simpa only [sq] using tendstoUniformlyOn_mul_of_bdd hinv_lim hinv_lim
        (by positivity) (by positivity) hinv_bdd hinv_bdd
    have hinv2_bdd : ∀ x ∈ K, |(piGibbs x)⁻¹ ^ 2| ≤ (2 / m) ^ 2 := fun x hx ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hinv_bdd x hx) 2
    have hDhi_lim := tendstoUniformlyOn_fderiv_eval hf hT hβ hlam K hK ei
    have hDhj_lim := tendstoUniformlyOn_fderiv_eval hf hT hβ hlam K hK ej
    have hD2hij_lim : TendstoUniformlyOn
        (fun t x ↦ fderiv ℝ (fderiv ℝ (hLambda f T β lam t)) x ei ej)
        (fun x ↦ fderiv ℝ (fderiv ℝ piGibbs) x ei ej) (𝓝[<] T) K := by
      have hD2h_m := Metric.tendstoUniformlyOn_iff.1 hD2h_lim
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hei_pos : 0 < ‖ei‖ := by simp [ei]
      have hej_pos : 0 < ‖ej‖ := by simp [ej]
      filter_upwards [hD2h_m (ε / (‖ei‖ * ‖ej‖)) (by positivity)] with t ht x hx
      have htx := ht x hx
      rw [Real.dist_eq]
      rw [dist_eq_norm] at htx
      calc |fderiv ℝ (fderiv ℝ piGibbs) x ei ej -
              fderiv ℝ (fderiv ℝ (hLambda f T β lam t)) x ei ej|
          = ‖(fderiv ℝ (fderiv ℝ piGibbs) x -
              fderiv ℝ (fderiv ℝ (hLambda f T β lam t)) x) ei ej‖ := rfl
        _ ≤ ‖fderiv ℝ (fderiv ℝ piGibbs) x -
              fderiv ℝ (fderiv ℝ (hLambda f T β lam t)) x‖ * ‖ei‖ * ‖ej‖ :=
            (fderiv ℝ (fderiv ℝ piGibbs) x -
              fderiv ℝ (fderiv ℝ (hLambda f T β lam t)) x).le_opNorm₂ ei ej
        _ < (ε / (‖ei‖ * ‖ej‖)) * ‖ei‖ * ‖ej‖ := by gcongr
        _ = ε := by field_simp [hei_pos.ne', hej_pos.ne']
    have hDπi_cont : Continuous fun x ↦ fderiv ℝ piGibbs x ei :=
      hDπ_cd1.continuous.clm_apply continuous_const
    have hDπj_cont : Continuous fun x ↦ fderiv ℝ piGibbs x ej :=
      hDπ_cd1.continuous.clm_apply continuous_const
    have hD2πij_cont : Continuous fun x ↦ fderiv ℝ (fderiv ℝ piGibbs) x ei ej :=
      ((hDπ_cd1.fderiv_right (m := 0) le_rfl).continuous.clm_apply continuous_const).clm_apply
        continuous_const
    obtain ⟨xi_max, _, hxi_max⟩ := hK.exists_isMaxOn hKne hDπi_cont.abs.continuousOn
    obtain ⟨xj_max, _, hxj_max⟩ := hK.exists_isMaxOn hKne hDπj_cont.abs.continuousOn
    obtain ⟨xij_max, _, hxij_max⟩ := hK.exists_isMaxOn hKne hD2πij_cont.abs.continuousOn
    have hDhij_prod_lim := tendstoUniformlyOn_mul_of_bdd hDhi_lim hDhj_lim
      (abs_nonneg _) (abs_nonneg _) (fun x hx ↦ hxi_max hx) (fun x hx ↦ hxj_max hx)
    have htermA_lim := tendstoUniformlyOn_mul_of_bdd hinv2_lim hDhij_prod_lim
      (by positivity) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hinv2_bdd
      (fun x hx ↦ by
        rw [abs_mul]; exact mul_le_mul (hxi_max hx) (hxj_max hx) (abs_nonneg _) (abs_nonneg _))
    have htermB_lim := tendstoUniformlyOn_mul_of_bdd hinv_lim hD2hij_lim
      (by positivity) (abs_nonneg _) hinv_bdd (fun x hx ↦ hxij_max hx)
    have hcomb_lim : TendstoUniformlyOn
        (fun t x ↦ (2 * β) * ((hLambda f T β lam t x)⁻¹ ^ 2 *
            (fderiv ℝ (hLambda f T β lam t) x ei * fderiv ℝ (hLambda f T β lam t) x ej)) -
          (2 * β) * ((hLambda f T β lam t x)⁻¹ *
            fderiv ℝ (fderiv ℝ (hLambda f T β lam t)) x ei ej))
        (fun x ↦ (2 * β) * ((piGibbs x)⁻¹ ^ 2 * (fderiv ℝ piGibbs x ei * fderiv ℝ piGibbs x ej)) -
          (2 * β) * ((piGibbs x)⁻¹ * fderiv ℝ (fderiv ℝ piGibbs) x ei ej))
        (𝓝[<] T) K := by
      have hA_m := Metric.tendstoUniformlyOn_iff.1 htermA_lim
      have hB_m := Metric.tendstoUniformlyOn_iff.1 htermB_lim
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hA_m (ε / (4 * β)) (by positivity), hB_m (ε / (4 * β)) (by positivity)]
        with t htA htB x hx
      have hAx := htA x hx
      have hBx := htB x hx
      rw [Real.dist_eq] at hAx hBx ⊢
      have heq :
          ((2 * β) * ((piGibbs x)⁻¹ ^ 2 * (fderiv ℝ piGibbs x ei * fderiv ℝ piGibbs x ej)) -
            (2 * β) * ((piGibbs x)⁻¹ * fderiv ℝ (fderiv ℝ piGibbs) x ei ej)) -
          ((2 * β) * ((hLambda f T β lam t x)⁻¹ ^ 2 *
              (fderiv ℝ (hLambda f T β lam t) x ei * fderiv ℝ (hLambda f T β lam t) x ej)) -
            (2 * β) * ((hLambda f T β lam t x)⁻¹ *
              fderiv ℝ (fderiv ℝ (hLambda f T β lam t)) x ei ej)) =
          (2 * β) * ((piGibbs x)⁻¹ ^ 2 * (fderiv ℝ piGibbs x ei * fderiv ℝ piGibbs x ej) -
            (hLambda f T β lam t x)⁻¹ ^ 2 *
              (fderiv ℝ (hLambda f T β lam t) x ei * fderiv ℝ (hLambda f T β lam t) x ej)) -
          (2 * β) * ((piGibbs x)⁻¹ * fderiv ℝ (fderiv ℝ piGibbs) x ei ej -
            (hLambda f T β lam t x)⁻¹ *
              fderiv ℝ (fderiv ℝ (hLambda f T β lam t)) x ei ej) := by ring
      rw [heq]
      refine (abs_sub _ _).trans_lt ?_
      rw [abs_mul (2 * β), abs_mul (2 * β), abs_of_pos (by positivity : 0 < 2 * β)]
      calc 2 * β * |(piGibbs x)⁻¹ ^ 2 * (fderiv ℝ piGibbs x ei * fderiv ℝ piGibbs x ej) -
              (hLambda f T β lam t x)⁻¹ ^ 2 *
                (fderiv ℝ (hLambda f T β lam t) x ei * fderiv ℝ (hLambda f T β lam t) x ej)| +
            2 * β * |(piGibbs x)⁻¹ * fderiv ℝ (fderiv ℝ piGibbs) x ei ej -
              (hLambda f T β lam t x)⁻¹ *
                fderiv ℝ (fderiv ℝ (hLambda f T β lam t)) x ei ej|
          < 2 * β * (ε / (4 * β)) + 2 * β * (ε / (4 * β)) := by gcongr
        _ = ε := by field_simp [hβ.ne']; ring
    have hlhs_eq : ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K,
        (2 * β) * ((hLambda f T β lam t x)⁻¹ ^ 2 *
            (fderiv ℝ (hLambda f T β lam t) x ei * fderiv ℝ (hLambda f T β lam t) x ej)) -
          (2 * β) * ((hLambda f T β lam t x)⁻¹ *
            fderiv ℝ (fderiv ℝ (hLambda f T β lam t)) x ei ej) =
        hessianMatrix (phiLambda f T β lam t) x i j := by
      filter_upwards [self_mem_nhdsWithin] with t (ht_lt : t < T) x _
      have hh_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hLambda f T β lam t) := by
        rw [hLambda_eq_convolution]
        exact TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 ht_lt))
          (ae_of_all _ (gibbsDensity_norm_le hf hT hβ hlam))
      have hh_cd2 : ContDiff ℝ 2 (hLambda f T β lam t) :=
        hh_cd.of_le (WithTop.coe_le_coe.2 le_top)
      have hh_cd1 : ContDiff ℝ 1 (hLambda f T β lam t) :=
        hh_cd.of_le (WithTop.coe_le_coe.2 le_top)
      have hDh_cd1 : ContDiff ℝ 1 (fderiv ℝ (hLambda f T β lam t)) :=
        hh_cd2.fderiv_right (m := 1) le_rfl
      have hphi_eq : phiLambda f T β lam t =
          fun z ↦ (-2 * β) * Real.log (hLambda f T β lam t z) :=
        funext (phiLambda_def f T β lam t)
      have hphi_fd : fderiv ℝ (phiLambda f T β lam t) =
          fun z ↦ (-2 * β * (hLambda f T β lam t z)⁻¹) • fderiv ℝ (hLambda f T β lam t) z := by
        ext z v
        have hh_pos := hLambda_pos hf hT hβ hlam ht_lt z
        have hexp := ((Real.hasDerivAt_log hh_pos.ne').comp_hasFDerivAt z
          (hh_cd1.differentiable one_ne_zero z).hasFDerivAt).const_mul (-2 * β)
        rw [hphi_eq]
        change (fderiv ℝ (fun y ↦ -2 * β * (Real.log ∘ hLambda f T β lam t) y) z) v = _
        rw [hexp.fderiv]
        simp [mul_comm, mul_assoc]
      rw [hessianMatrix_apply, hphi_fd]
      have hh_pos := hLambda_pos hf hT hβ hlam ht_lt x
      have hinv_d : HasFDerivAt (fun z ↦ -2 * β * (hLambda f T β lam t z)⁻¹)
          ((2 * β * (hLambda f T β lam t x)⁻¹ ^ 2) • fderiv ℝ (hLambda f T β lam t) x) x := by
        have h1 := ((hasDerivAt_inv hh_pos.ne').comp_hasFDerivAt x
          (hh_cd1.differentiable one_ne_zero x).hasFDerivAt).const_mul (-2 * β)
        refine h1.congr_fderiv ?_
        ext w
        simp only [smul_apply, smul_eq_mul]
        ring
      have hfull := hinv_d.smul (hDh_cd1.differentiable one_ne_zero x).hasFDerivAt
      change _ = ((fderiv ℝ ((fun z ↦ -2 * β * (hLambda f T β lam t z)⁻¹) •
        fderiv ℝ (hLambda f T β lam t)) x) ei) ej
      rw [hfull.fderiv]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul, ei, ej]
      ring
    have hrhs_eq : ∀ x,
        (2 * β) * ((piGibbs x)⁻¹ ^ 2 * (fderiv ℝ piGibbs x ei * fderiv ℝ piGibbs x ej)) -
          (2 * β) * ((piGibbs x)⁻¹ * fderiv ℝ (fderiv ℝ piGibbs) x ei ej) =
        ((T / lam) • hessianMatrix f x) i j := by
      intro x
      have hπ_pos : 0 < piGibbs x := gibbsDensity_pos hf hT hβ hlam x
      have hDf_cd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.contDiff.fderiv_right (m := 1) le_rfl
      have hπ_fd : fderiv ℝ piGibbs = fun w ↦ (-invTemp T β lam * piGibbs w) • fderiv ℝ f w :=
        fderiv_gibbsDensity_eq hf T β lam
      have hπ_fd2 : fderiv ℝ (fderiv ℝ piGibbs) x =
          (-invTemp T β lam * piGibbs x) • fderiv ℝ (fderiv ℝ f) x +
            ((-invTemp T β lam) • fderiv ℝ piGibbs x).smulRight (fderiv ℝ f x) := by
        conv_lhs => rw [hπ_fd]
        exact (((hπ_cd1.differentiable one_ne_zero x).hasFDerivAt.const_mul
          (-invTemp T β lam)).smul (hDf_cd1.differentiable one_ne_zero x).hasFDerivAt).fderiv
      have hfd1_ei : fderiv ℝ piGibbs x ei = -invTemp T β lam * piGibbs x * fderiv ℝ f x ei := by
        rw [hπ_fd]; simp [smul_eq_mul]
      have hfd1_ej : fderiv ℝ piGibbs x ej = -invTemp T β lam * piGibbs x * fderiv ℝ f x ej := by
        rw [hπ_fd]; simp [smul_eq_mul]
      have hfd2_eiej : fderiv ℝ (fderiv ℝ piGibbs) x ei ej =
          invTemp T β lam ^ 2 * piGibbs x * (fderiv ℝ f x ei * fderiv ℝ f x ej) -
            invTemp T β lam * piGibbs x * fderiv ℝ (fderiv ℝ f) x ei ej := by
        rw [hπ_fd2]
        simp only [add_apply, ContinuousLinearMap.smulRight_apply,
          smul_apply, smul_eq_mul, hfd1_ei]
        ring
      rw [hfd1_ei, hfd1_ej, hfd2_eiej, Matrix.smul_apply, hessianMatrix_apply, smul_eq_mul]
      have h2βα := two_mul_beta_mul_invTemp (T := T) hβ.ne' hlam.ne'
      have hcancel : (2 * β) * ((piGibbs x)⁻¹ ^ 2 *
          ((-invTemp T β lam * piGibbs x * fderiv ℝ f x ei) *
            (-invTemp T β lam * piGibbs x * fderiv ℝ f x ej))) -
          (2 * β) * ((piGibbs x)⁻¹ *
            (invTemp T β lam ^ 2 * piGibbs x * (fderiv ℝ f x ei * fderiv ℝ f x ej) -
              invTemp T β lam * piGibbs x * fderiv ℝ (fderiv ℝ f) x ei ej)) =
          (2 * β * invTemp T β lam) * fderiv ℝ (fderiv ℝ f) x ei ej := by
        field_simp [hπ_pos.ne']
        ring
      rw [hcancel, h2βα]
    simp_rw [hrhs_eq] at hcomb_lim
    exact hcomb_lim.congr hlhs_eq
  · rw [not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact tendstoUniformlyOn_empty

/-- Simultaneous entrywise uniform bound on `D² Φ_λ(t, y) - (T / λ) D² f(y)` over a compact
set `K` as `t ↑ T`. -/
private lemma eventually_hessianMatrix_phiLambda_entry_bound (hf : BasicAssumptions f)
    {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] T, ∀ y ∈ K, ∀ i j : Fin d,
      |hessianMatrix (phiLambda f T β lam t) y i j -
        ((T / lam) • hessianMatrix f y) i j| ≤ δ := by
  have hmat := tendsto_hessianMatrix_phiLambda_locally_uniform hf hT hβ hlam K hK
  have hall : ∀ p : Fin d × Fin d, ∀ᶠ t in 𝓝[<] T, ∀ y ∈ K,
      |hessianMatrix (phiLambda f T β lam t) y p.1 p.2 -
        ((T / lam) • hessianMatrix f y) p.1 p.2| ≤ δ := fun p ↦ by
    have hp := Metric.tendstoUniformlyOn_iff.1
      (tendstoUniformlyOn_matrix_entry hmat p.1 p.2) δ hδ
    refine hp.mono fun t ht y hy ↦ ?_
    have hty := ht y hy
    rw [Real.dist_eq, abs_sub_comm] at hty
    exact hty.le
  exact (eventually_all.2 hall).mono fun t ht y hy i j ↦ ht (i, j) y hy

/-- Continuity of `y ↦ vᵀ D²g(y) v` when `g` is `C^2`. -/
private lemma continuous_quadraticForm_hessianMatrix {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (v : EuclideanSpace ℝ (Fin d)) :
    Continuous fun y ↦ v.ofLp ⬝ᵥ (hessianMatrix g y *ᵥ v.ofLp) := by
  have heq : (fun y ↦ v.ofLp ⬝ᵥ (hessianMatrix g y *ᵥ v.ofLp)) =
      fun y ↦ fderiv ℝ (fderiv ℝ g) y v v :=
    funext fun y ↦ quadraticForm_hessianMatrix g y v
  rw [heq]
  exact (((hg.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous.clm_apply
    continuous_const).clm_apply continuous_const

/-- Uniform segment-integral bound for `A - c • B` over a convex set `K'`. -/
private lemma abs_integral_segment_sub_smul_le
    {A B : EuclideanSpace ℝ (Fin d) → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    {K' : Set (EuclideanSpace ℝ (Fin d))} (hK'_conv : Convex ℝ K')
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ K') (hx₂ : x₂ ∈ K')
    {c M : ℝ} (hbound : ∀ y ∈ K', |A y - c * B y| ≤ M) :
    |(∫ θ in (0 : ℝ)..1, A (x₁ + θ • (x₂ - x₁))) -
      c * ∫ θ in (0 : ℝ)..1, B (x₁ + θ • (x₂ - x₁))| ≤ M := by
  have hseg : Continuous fun θ : ℝ ↦ x₁ + θ • (x₂ - x₁) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hA_seg : Continuous fun θ : ℝ ↦ A (x₁ + θ • (x₂ - x₁)) := hA_cont.comp hseg
  have hB_seg : Continuous fun θ : ℝ ↦ B (x₁ + θ • (x₂ - x₁)) := hB_cont.comp hseg
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hA_seg.intervalIntegrable 0 1)
      ((hB_seg.const_mul c).intervalIntegrable 0 1)]
  refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one).trans ?_
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((hA_seg.sub (hB_seg.const_mul c)).abs.intervalIntegrable 0 1)
    (intervalIntegrable_const (μ := volume)) fun θ hθ ↦ by
      have hconv := hK'_conv hx₁ hx₂ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
      have hlin : (1 - θ) • x₁ + θ • x₂ = x₁ + θ • (x₂ - x₁) := by module
      rw [hlin] at hconv
      exact hbound (x₁ + θ • (x₂ - x₁)) hconv
  rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono

/-- **Remark 2.9(3) (Near-terminal directional one-sided Lipschitz expansion
`\eqref{terminal_directional_osl}`).**
Uniformly for `x₁, x₂` in any compact set `K`, as `t ↑ T`:
`⟪a_λ(t, x₂) - a_λ(t, x₁), x₂ - x₁⟫ =
  ‖x₂ - x₁‖² - (T(T - t) / λ) ∫_0^1 (x₂ - x₁)ᵀ D²f(x(θ)) (x₂ - x₁) dθ + o(T - t) ‖x₂ - x₁‖²`. -/
theorem inner_barycenter_sub_near_terminal (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ∀ x₁ ∈ K, ∀ x₂ ∈ K,
      |⟪barycenter f T β lam t x₂ - barycenter f T β lam t x₁, x₂ - x₁⟫_ℝ -
        (‖x₂ - x₁‖ ^ 2 - (T * (T - t) / lam) *
          ∫ θ in (0 : ℝ)..1,
            (x₂ - x₁).ofLp ⬝ᵥ
              (hessianMatrix f (x₁ + θ • (x₂ - x₁)) *ᵥ (x₂ - x₁).ofLp))| ≤
        ε * (T - t) * ‖x₂ - x₁‖ ^ 2 := by
  by_cases hKne : K.Nonempty
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    set K' : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
    have hK'_conv : Convex ℝ K' := convex_closedBall 0 R
    have hhess_lim := eventually_hessianMatrix_phiLambda_entry_bound hf hT hβ hlam K'
      (isCompact_closedBall 0 R) (δ := ε / ((d : ℝ) + 1)) (by positivity)
    filter_upwards [self_mem_nhdsWithin, hhess_lim] with t (ht_lt : t < T) htH x₁ hx₁ x₂ hx₂
    have hsub_pos : 0 < T - t := sub_pos.2 ht_lt
    set v : EuclideanSpace ℝ (Fin d) := x₂ - x₁
    have hphi_cd2 : ContDiff ℝ 2 (phiLambda f T β lam t) :=
      (contDiff_phiLambda hf hT hβ hlam ht_lt).of_le (WithTop.coe_le_coe.2 le_top)
    have hquad_norm : ∀ y ∈ K',
        |v.ofLp ⬝ᵥ (hessianMatrix (phiLambda f T β lam t) y *ᵥ v.ofLp) -
          (T / lam) * (v.ofLp ⬝ᵥ (hessianMatrix f y *ᵥ v.ofLp))| ≤ ε * ‖v‖ ^ 2 := by
      intro y hy
      set A : Matrix (Fin d) (Fin d) ℝ :=
        hessianMatrix (phiLambda f T β lam t) y - (T / lam) • hessianMatrix f y
      have hsub_q : v.ofLp ⬝ᵥ (hessianMatrix (phiLambda f T β lam t) y *ᵥ v.ofLp) -
          (T / lam) * (v.ofLp ⬝ᵥ (hessianMatrix f y *ᵥ v.ofLp)) =
          v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
        dsimp only [A]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hsub_q]
      have hsum_abs : (∑ i : Fin d, |v.ofLp i|) ^ 2 ≤ (d : ℝ) * ‖v‖ ^ 2 := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
          (fun i ↦ |v.ofLp i|) (fun _ ↦ (1 : ℝ))
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sq_abs] at hcs
        have hsq : (∑ i : Fin d, |v.ofLp i|) ^ 2 ≤
            (√(∑ i : Fin d, v.ofLp i ^ 2) * √(d : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hcs 2
        have hsum_v : ∑ i : Fin d, v.ofLp i ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Nat.cast_nonneg d), hsum_v] at hsq
        linarith
      calc |v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)|
          = |∑ i : Fin d, ∑ j : Fin d, v.ofLp i * (A i j * v.ofLp j)| := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ ≤ ∑ i : Fin d, |∑ j : Fin d, v.ofLp i * (A i j * v.ofLp j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, |v.ofLp i * (A i j * v.ofLp j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, (ε / ((d : ℝ) + 1)) * (|v.ofLp i| * |v.ofLp j|) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            calc |v.ofLp i| * (|A i j| * |v.ofLp j|)
                ≤ |v.ofLp i| * ((ε / ((d : ℝ) + 1)) * |v.ofLp j|) := by gcongr; exact htH y hy i j
              _ = (ε / ((d : ℝ) + 1)) * (|v.ofLp i| * |v.ofLp j|) := by ring
        _ = (ε / ((d : ℝ) + 1)) * (∑ i : Fin d, |v.ofLp i|) ^ 2 := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
        _ ≤ (ε / ((d : ℝ) + 1)) * ((d : ℝ) * ‖v‖ ^ 2) := by gcongr
        _ ≤ ε * ‖v‖ ^ 2 := by
            have hle : (ε / ((d : ℝ) + 1)) * (d : ℝ) ≤ ε := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
            calc (ε / ((d : ℝ) + 1)) * ((d : ℝ) * ‖v‖ ^ 2)
                = ((ε / ((d : ℝ) + 1)) * (d : ℝ)) * ‖v‖ ^ 2 := by ring
              _ ≤ ε * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hcont_phi : Continuous fun θ : ℝ ↦
        v.ofLp ⬝ᵥ (hessianMatrix (phiLambda f T β lam t) (x₁ + θ • v) *ᵥ v.ofLp) :=
      (continuous_quadraticForm_hessianMatrix hphi_cd2 v).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hrewrite :
        ⟪barycenter f T β lam t x₂ - barycenter f T β lam t x₁, x₂ - x₁⟫_ℝ -
          (‖x₂ - x₁‖ ^ 2 - (T * (T - t) / lam) *
            ∫ θ in (0 : ℝ)..1,
              (x₂ - x₁).ofLp ⬝ᵥ
                (hessianMatrix f (x₁ + θ • (x₂ - x₁)) *ᵥ (x₂ - x₁).ofLp)) =
        -(T - t) * ((∫ θ in (0 : ℝ)..1,
            v.ofLp ⬝ᵥ (hessianMatrix (phiLambda f T β lam t) (x₁ + θ • v) *ᵥ v.ofLp)) -
          (T / lam) * ∫ θ in (0 : ℝ)..1,
            v.ofLp ⬝ᵥ (hessianMatrix f (x₁ + θ • v) *ᵥ v.ofLp)) := by
      rw [inner_barycenter_sub_eq_hessian_integral hf hT hβ hlam ht_lt x₁ x₂]
      have hsplit1 : ∫ θ in (0 : ℝ)..1,
          v.ofLp ⬝ᵥ ((1 - (T - t) • hessianMatrix (phiLambda f T β lam t) (x₁ + θ • v)) *ᵥ
            v.ofLp) =
          ‖v‖ ^ 2 - (T - t) * ∫ θ in (0 : ℝ)..1,
            v.ofLp ⬝ᵥ (hessianMatrix (phiLambda f T β lam t) (x₁ + θ • v) *ᵥ v.ofLp) := by
        have heq : (fun θ : ℝ ↦
            v.ofLp ⬝ᵥ ((1 - (T - t) • hessianMatrix (phiLambda f T β lam t) (x₁ + θ • v)) *ᵥ
              v.ofLp)) =
            fun θ : ℝ ↦ ‖v‖ ^ 2 - (T - t) *
              (v.ofLp ⬝ᵥ (hessianMatrix (phiLambda f T β lam t) (x₁ + θ • v) *ᵥ v.ofLp)) :=
          funext fun θ ↦ by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
              dotProduct_smul, smul_eq_mul]
            congr 1
            simpa [real_inner_self_eq_norm_sq] using
              (EuclideanSpace.inner_eq_star_dotProduct v v).symm
        rw [heq, intervalIntegral.integral_sub intervalIntegrable_const
          ((hcont_phi.intervalIntegrable 0 1).const_mul (T - t)),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
          intervalIntegral.integral_const_mul]
      dsimp only [v] at hsplit1
      rw [hsplit1]
      ring
    have hint_bound := abs_integral_segment_sub_smul_le
      (continuous_quadraticForm_hessianMatrix hphi_cd2 v)
      (continuous_quadraticForm_hessianMatrix hf.contDiff v)
      hK'_conv (hR hx₁) (hR hx₂) hquad_norm
    dsimp only [v] at hint_bound
    rw [hrewrite, abs_mul, abs_neg, abs_of_pos hsub_pos]
    calc (T - t) * |(∫ θ in (0 : ℝ)..1,
          (x₂ - x₁).ofLp ⬝ᵥ
            (hessianMatrix (phiLambda f T β lam t) (x₁ + θ • (x₂ - x₁)) *ᵥ (x₂ - x₁).ofLp)) -
          (T / lam) * ∫ θ in (0 : ℝ)..1,
            (x₂ - x₁).ofLp ⬝ᵥ (hessianMatrix f (x₁ + θ • (x₂ - x₁)) *ᵥ (x₂ - x₁).ofLp)|
        ≤ (T - t) * (ε * ‖x₂ - x₁‖ ^ 2) := mul_le_mul_of_nonneg_left hint_bound hsub_pos.le
      _ = ε * (T - t) * ‖x₂ - x₁‖ ^ 2 := by ring
  · rw [not_nonempty_iff_eq_empty] at hKne; subst hKne
    exact Eventually.of_forall fun _ _ hx₁ ↦ False.elim hx₁

/-- **Remark 2.9(4) (Near-terminal segment trace covariance expansion
`\eqref{Ceta_terminal_expansion}`).**
Uniformly for `x₁, x₂` in any compact set `K`, as `t ↑ T`:
`C_{η_λ}(t, x₁, x₂) = 2dβ(T - t) - (2βT / λ)(T - t)² ∫_0^1 Δf(x(θ)) dθ + o((T - t)²)`. -/
theorem traceCovSegment_near_terminal (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ∀ x₁ ∈ K, ∀ x₂ ∈ K,
      |traceCovSegment f T β lam t x₁ x₂ -
        (2 * (d : ℝ) * β * (T - t) - (2 * β * T / lam) * (T - t) ^ 2 *
          ∫ θ in (0 : ℝ)..1, Δ f (x₁ + θ • (x₂ - x₁)))| ≤
        ε * (T - t) ^ 2 := by
  by_cases hKne : K.Nonempty
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    set K' : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
    have hK'_conv : Convex ℝ K' := convex_closedBall 0 R
    have hhess_lim := eventually_hessianMatrix_phiLambda_entry_bound hf hT hβ hlam K'
      (isCompact_closedBall 0 R) (δ := ε / (2 * β * ((d : ℝ) + 1))) (by positivity)
    filter_upwards [self_mem_nhdsWithin, hhess_lim] with t (ht_lt : t < T) htH x₁ hx₁ x₂ hx₂
    set v : EuclideanSpace ℝ (Fin d) := x₂ - x₁
    have hlap_bound : ∀ y ∈ K',
        |Δ (phiLambda f T β lam t) y - (T / lam) * Δ f y| ≤ ε / (2 * β) := by
      intro y hy
      rw [← trace_hessianMatrix_eq_laplacian, ← trace_hessianMatrix_eq_laplacian]
      have htr : (hessianMatrix (phiLambda f T β lam t) y).trace -
          (T / lam) * (hessianMatrix f y).trace =
          ∑ i : Fin d, (hessianMatrix (phiLambda f T β lam t) y -
            (T / lam) • hessianMatrix f y) i i := by
        simp [Matrix.trace, Matrix.diag_apply, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [htr]
      calc |∑ i : Fin d, (hessianMatrix (phiLambda f T β lam t) y -
              (T / lam) • hessianMatrix f y) i i|
          ≤ ∑ i : Fin d, |(hessianMatrix (phiLambda f T β lam t) y -
              (T / lam) • hessianMatrix f y) i i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin d, ε / (2 * β * ((d : ℝ) + 1)) :=
            Finset.sum_le_sum fun i _ ↦ htH y hy i i
        _ = (d : ℝ) * (ε / (2 * β * ((d : ℝ) + 1))) := by simp
        _ ≤ ε / (2 * β) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hphi_cd2 : ContDiff ℝ 2 (phiLambda f T β lam t) :=
      (contDiff_phiLambda hf hT hβ hlam ht_lt).of_le (WithTop.coe_le_coe.2 le_top)
    have hcont_phi : Continuous fun θ : ℝ ↦ Δ (phiLambda f T β lam t) (x₁ + θ • v) :=
      hphi_cd2.continuous_laplacian.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hrewrite :
        traceCovSegment f T β lam t x₁ x₂ -
          (2 * (d : ℝ) * β * (T - t) - (2 * β * T / lam) * (T - t) ^ 2 *
            ∫ θ in (0 : ℝ)..1, Δ f (x₁ + θ • (x₂ - x₁))) =
        -(2 * β * (T - t) ^ 2) * ((∫ θ in (0 : ℝ)..1, Δ (phiLambda f T β lam t) (x₁ + θ • v)) -
          (T / lam) * ∫ θ in (0 : ℝ)..1, Δ f (x₁ + θ • v)) := by
      rw [traceCovSegment_eq_integral_laplacian_phiLambda hf hT hβ hlam ht_lt x₁ x₂]
      have hsplit1 : ∫ θ in (0 : ℝ)..1,
          ((d : ℝ) - (T - t) * Δ (phiLambda f T β lam t) (x₁ + θ • v)) =
          (d : ℝ) - (T - t) * ∫ θ in (0 : ℝ)..1, Δ (phiLambda f T β lam t) (x₁ + θ • v) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((hcont_phi.intervalIntegrable 0 1).const_mul (T - t)),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
          intervalIntegral.integral_const_mul]
      dsimp only [v] at hsplit1
      rw [hsplit1]
      ring
    have hint_bound := abs_integral_segment_sub_smul_le
      hphi_cd2.continuous_laplacian hf.contDiff.continuous_laplacian
      hK'_conv (hR hx₁) (hR hx₂) hlap_bound
    rw [hrewrite, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * β * (T - t) ^ 2)]
    calc 2 * β * (T - t) ^ 2 * |(∫ θ in (0 : ℝ)..1,
          Δ (phiLambda f T β lam t) (x₁ + θ • (x₂ - x₁))) -
          (T / lam) * ∫ θ in (0 : ℝ)..1, Δ f (x₁ + θ • (x₂ - x₁))|
        ≤ 2 * β * (T - t) ^ 2 * (ε / (2 * β)) :=
          mul_le_mul_of_nonneg_left hint_bound (by positivity)
      _ = ε * (T - t) ^ 2 := by field_simp [hβ.ne']
  · rw [not_nonempty_iff_eq_empty] at hKne; subst hKne
    exact Eventually.of_forall fun _ _ hx₁ ↦ False.elim hx₁

/-- **Remark 2.9(5) (Near-terminal componentwise covariance expansion, line 652).**
Componentwise and locally uniformly in `x`, as `t ↑ T`:
`Cov_{η_{λ,t,x}}(Y_i, Y_j) = 2β(T - t) δ_{ij} - (2βT / λ)(T - t)² ∂_{ij} f(x) + o((T - t)²)`. -/
theorem condTermCov_near_terminal (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (i j : Fin d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K,
      |(condTermCov f T β lam t x) i j -
        (2 * β * (T - t) * (if i = j then (1 : ℝ) else 0) -
          (2 * β * T / lam) * (T - t) ^ 2 * (hessianMatrix f x i j))| ≤
        ε * (T - t) ^ 2 := by
  have hhess_lim := eventually_hessianMatrix_phiLambda_entry_bound hf hT hβ hlam K hK
    (δ := ε / (2 * β)) (by positivity)
  filter_upwards [self_mem_nhdsWithin, hhess_lim] with t (ht_lt : t < T) htH x hx
  have hsub_pos : 0 < T - t := sub_pos.2 ht_lt
  have hmat := hessianMatrix_phiLambda_eq_sub_condTermCov hf hT hβ hlam ht_lt x
  have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hmat
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hentry
  have hcov_ij : (condTermCov f T β lam t x) i j =
      2 * β * (T - t) * (if i = j then (1 : ℝ) else 0) -
        2 * β * (T - t) ^ 2 * hessianMatrix (phiLambda f T β lam t) x i j := by
    have hmul := congrArg (fun r : ℝ ↦ (2 * β * (T - t) ^ 2) * r) hentry
    have h1 : (2 * β * (T - t) ^ 2) * (1 / (T - t) * (if i = j then (1 : ℝ) else 0) -
        1 / (2 * β * (T - t) ^ 2) * (condTermCov f T β lam t x) i j) =
        2 * β * (T - t) * (if i = j then (1 : ℝ) else 0) - (condTermCov f T β lam t x) i j := by
      field_simp [hβ.ne', hsub_pos.ne']
    rw [h1] at hmul
    linarith
  have hdiff_eq :
      (condTermCov f T β lam t x) i j -
        (2 * β * (T - t) * (if i = j then (1 : ℝ) else 0) -
          (2 * β * T / lam) * (T - t) ^ 2 * (hessianMatrix f x i j)) =
      -(2 * β * (T - t) ^ 2) *
        (hessianMatrix (phiLambda f T β lam t) x i j -
          ((T / lam) • hessianMatrix f x) i j) := by
    rw [hcov_ij, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * β * (T - t) ^ 2)]
  calc 2 * β * (T - t) ^ 2 * |hessianMatrix (phiLambda f T β lam t) x i j -
        ((T / lam) • hessianMatrix f x) i j|
      ≤ 2 * β * (T - t) ^ 2 * (ε / (2 * β)) :=
        mul_le_mul_of_nonneg_left (htH x hx i j) (by positivity)
    _ = ε * (T - t) ^ 2 := by field_simp [hβ.ne']

end NearTerminalExpansions

end Papers.arxiv_2605_24485

end
