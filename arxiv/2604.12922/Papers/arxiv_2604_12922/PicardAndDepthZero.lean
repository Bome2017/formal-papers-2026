module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo G Rebholz, "Convergence
   analysis and proof of acceleration for NGMRES applied to the Picard iteration for
   Navier-Stokes equations", arXiv:2604.12922, https://arxiv.org/abs/2604.12922. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12922.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Picard Residual Bounds, Depth-$0$ NGMRES Convergence, and $L^2$ Optimization Norm Estimates

This module proves Lemma 2.1, Theorem 3.1 (`\label{thm0}`, NGMRES–Picard
with depth $m = 0$), and the discrete $L^2$-norm estimates of Section 3.3
from He and Rebholz (`arXiv:2604.12922`).

## Main declarations

- **Lemma 2.1 (`wg1`, `wg2`)**: `formNorm_picardResidual_le`, `nsNonlinearResidual_picard_eq`,
  `dualFormNorm_nsNonlinearResidual_picard_le`, `lemma_picard_nonlinear_residual`.
- **Theorem 3.1 (`thm0`, base case $m = 0$)**: `nsNonlinearResidual_depthZero_eq`,
  `dualFormNorm_nsNonlinearResidual_depthZero_le_comb`, `thm_ngmres_depthZero_theta`,
  `thm_ngmres_depthZero_gamma`, `thm_ngmres_depthZero`.
- **Section 3.3 ($L^2$ optimization norm in 2D and 3D)**:
  `dualFormNorm_L2_nsNonlinearResidual_depthZero_theta`,
  `dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma`,
  `dualFormNorm_L2_nsNonlinearResidual_depthZero_2D`,
  `dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma_2D`,
  `dualFormNorm_L2_nsNonlinearResidual_depthZero_3D`,
  `dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma_3D`, and
  `exists_counterexample_L2_gamma_kappa_bound` (refuting the literal `γ^{L²} κ ‖g(u_k)‖_{L²}`
  estimate of `NGMRESNSE_SIAM.tex:855-866`; see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_12922

open TauCeti.PDE

section Lemma21

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For any Oseen–Picard step $\tilde{u}_{k+1}$ from $u_k$ with $\nu > 0$ and skew-symmetric
convection $b(u_k, w, w) = 0$, the Picard residual $w_{k+1} = \tilde{u}_{k+1} - u_k$ satisfies
$\|\nabla w_{k+1}\| \le \nu^{-1} \|g(u_k)\|_{V'}$. -/
theorem formNorm_picardResidual_le {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν) {f : V →ₗ[ℝ] ℝ}
    {uCurr uTilde : V}
    (hskew : b uCurr (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) = 0)
    (hg : IsDualFormBounded A (nsNonlinearResidual A b ν f uCurr))
    (hstep : IsOseenPicardStep A b ν f uCurr uTilde) :
    formNorm A (picardResidual uCurr uTilde) ≤
      ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr) := by
  set w : V := picardResidual uCurr uTilde
  have heq : ν * A w w = -nsNonlinearResidual A b ν f uCurr w := by
    have hp := hstep w
    have hAw : A w w = A uTilde w - A uCurr w := by
      simp [w, picardResidual_def]
    have hbw : b uCurr w w = b uCurr uTilde w - b uCurr uCurr w := by
      simp [w, picardResidual_def]
    rw [nsNonlinearResidual_apply, hAw]
    linarith [hbw, hskew]
  rw [← formNorm_sq hA w] at heq
  have hle :
      ν * formNorm A w ^ 2 ≤
        dualFormNorm A (nsNonlinearResidual A b ν f uCurr) * formNorm A w := by
    calc
      ν * formNorm A w ^ 2 = -nsNonlinearResidual A b ν f uCurr w := heq
      _ ≤ |-nsNonlinearResidual A b ν f uCurr w| := le_abs_self _
      _ = |nsNonlinearResidual A b ν f uCurr w| := abs_neg _
      _ ≤ dualFormNorm A (nsNonlinearResidual A b ν f uCurr) * formNorm A w :=
        abs_apply_le_dualFormNorm_mul hA (isDualFormBounded_iff.mp hg) w
  by_cases hw : formNorm A w = 0
  · rw [hw]
    exact mul_nonneg (inv_nonneg.mpr hν.le) (dualFormNorm_nonneg A _)
  · have hpos : 0 < formNorm A w := lt_of_le_of_ne (formNorm_nonneg A w) (Ne.symm hw)
    have hmul : ν * formNorm A w ≤ dualFormNorm A (nsNonlinearResidual A b ν f uCurr) := by
      nlinarith [sq (formNorm A w)]
    exact (le_inv_mul_iff₀ hν).mpr hmul

/-- Exact convective identity for the nonlinear residual at the Oseen–Picard iterate
$\tilde{u}_{k+1}$: $(g(\tilde{u}_{k+1}), v) = b(w_{k+1}, \tilde{u}_{k+1}, v)$ for all $v \in V$. -/
theorem nsNonlinearResidual_picard_eq {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν : ℝ} {f : V →ₗ[ℝ] ℝ}
    {uCurr uTilde : V} (hstep : IsOseenPicardStep A b ν f uCurr uTilde) :
    nsNonlinearResidual A b ν f uTilde = b (picardResidual uCurr uTilde) uTilde := by
  ext v
  rw [nsNonlinearResidual_apply]
  have hp := hstep v
  have hsub : b (picardResidual uCurr uTilde) uTilde v =
      b uTilde uTilde v - b uCurr uTilde v := by
    simp [picardResidual_def]
  linarith

/-- Under the standing trilinear and forcing bounds with $\kappa = M \nu^{-2} F$, the nonlinear
residual at the Oseen–Picard iterate satisfies
$\|g(\tilde{u}_{k+1})\|_{V'} \le \kappa \|g(u_k)\|_{V'}$. -/
theorem dualFormNorm_nsNonlinearResidual_picard_le {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M F : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F)
    {f : V →ₗ[ℝ] ℝ} (hf : ∀ v : V, |f v| ≤ F * formNorm A v)
    {uCurr uTilde : V}
    (hskew : ∀ w : V, b uCurr w w = 0)
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hstep : IsOseenPicardStep A b ν f uCurr uTilde) :
    dualFormNorm A (nsNonlinearResidual A b ν f uTilde) ≤
      oseenKappa M ν F * dualFormNorm A (nsNonlinearResidual A b ν f uCurr) := by
  have hg : IsDualFormBounded A (nsNonlinearResidual A b ν f uCurr) :=
    isDualFormBounded_nsNonlinearResidual hA hb (isDualFormBounded_iff.mpr ⟨F, hf⟩) uCurr
  have hw : formNorm A (picardResidual uCurr uTilde) ≤
      ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr) :=
    formNorm_picardResidual_le hA hν (hskew _) hg hstep
  have huTilde : formNorm A uTilde ≤ ν⁻¹ * F :=
    formNorm_le_of_isOseenPicardStep hA hν hF hf (hskew uTilde) hstep
  rw [nsNonlinearResidual_picard_eq hstep]
  calc
    dualFormNorm A (b (picardResidual uCurr uTilde) uTilde)
      ≤ M * formNorm A (picardResidual uCurr uTilde) * formNorm A uTilde :=
        dualFormNorm_convective_le hM hb _ _
    _ ≤ M * (ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr)) * (ν⁻¹ * F) := by
        have h1 : 0 ≤ M * formNorm A (picardResidual uCurr uTilde) :=
          mul_nonneg hM (formNorm_nonneg A _)
        have h2 : 0 ≤ M * (ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr)) :=
          mul_nonneg hM (mul_nonneg (inv_nonneg.mpr hν.le) (dualFormNorm_nonneg A _))
        have hstep1 :
            M * formNorm A (picardResidual uCurr uTilde) * formNorm A uTilde ≤
              M * (ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr)) * formNorm A uTilde :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hM) (formNorm_nonneg A uTilde)
        exact hstep1.trans (mul_le_mul_of_nonneg_left huTilde h2)
    _ = oseenKappa M ν F * dualFormNorm A (nsNonlinearResidual A b ν f uCurr) := by
        rw [oseenKappa_def]
        ring

/-- Combined Oseen–Picard residual estimates establishing both
$\|\nabla w_{k+1}\| \le \nu^{-1} \|g(u_k)\|_{V'}$ and
$\|g(\tilde{u}_{k+1})\|_{V'} \le \kappa \|g(u_k)\|_{V'}$. -/
theorem lemma_picard_nonlinear_residual {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M F : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F)
    {f : V →ₗ[ℝ] ℝ} (hf : ∀ v : V, |f v| ≤ F * formNorm A v)
    {uCurr uTilde : V}
    (hskew : ∀ w : V, b uCurr w w = 0)
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hstep : IsOseenPicardStep A b ν f uCurr uTilde) :
    formNorm A (picardResidual uCurr uTilde) ≤
        ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ∧
      dualFormNorm A (nsNonlinearResidual A b ν f uTilde) ≤
        oseenKappa M ν F * dualFormNorm A (nsNonlinearResidual A b ν f uCurr) :=
  ⟨formNorm_picardResidual_le hA hν (hskew _)
      (isDualFormBounded_nsNonlinearResidual hA hb (isDualFormBounded_iff.mpr ⟨F, hf⟩) uCurr) hstep,
    dualFormNorm_nsNonlinearResidual_picard_le hA hν hM hF hf hskew hb hstep⟩

end Lemma21

section Theorem31

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Exact nonlinear residual identity for depth $m = 0$: for
$u_{k+1} = \alpha \tilde{u}_{k+1} + (1 - \alpha) u_k$ with $\tilde{u}_{k+1}$ solving the
Oseen–Picard step from $u_k$,
$$g(u_{k+1}) = \bigl(\alpha g(\tilde{u}_{k+1}) + (1 - \alpha) g(u_k)\bigr)
  - \alpha(1 - \alpha) b(w_{k+1}, w_{k+1}, \cdot).$$ -/
theorem nsNonlinearResidual_depthZero_eq {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν : ℝ} {f : V →ₗ[ℝ] ℝ}
    {uCurr uTilde : V} (α : ℝ)
    (hstep : IsOseenPicardStep A b ν f uCurr uTilde) :
    nsNonlinearResidual A b ν f (α • uTilde + (1 - α) • uCurr) =
      (α • nsNonlinearResidual A b ν f uTilde + (1 - α) • nsNonlinearResidual A b ν f uCurr) -
        (α * (1 - α)) • b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) := by
  ext v
  simp only [nsNonlinearResidual_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, picardResidual_def, map_add, map_sub, map_smul]
  have hp := hstep v
  linarith

/-- Intermediate $V'$-norm estimate for depth $m = 0$: for $|\alpha| \le \bar{\alpha}$ and
convective bound constant $M \ge 0$,
$$\|g(u_{k+1})\|_{V'} \le \|\alpha g(\tilde{u}_{k+1}) + (1 - \alpha) g(u_k)\|_{V'}
  + M \bar{\alpha} (1 + \bar{\alpha}) \|\nabla w_{k+1}\|^2.$$ -/
theorem dualFormNorm_nsNonlinearResidual_depthZero_le_comb {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M α αBar : ℝ}
    (hM : 0 ≤ M) (hα : |α| ≤ αBar)
    {f : V →ₗ[ℝ] ℝ} (hf : IsDualFormBounded A f)
    {uCurr uTilde : V}
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hstep : IsOseenPicardStep A b ν f uCurr uTilde) :
    dualFormNorm A (nsNonlinearResidual A b ν f (α • uTilde + (1 - α) • uCurr)) ≤
      dualFormNorm A (α • nsNonlinearResidual A b ν f uTilde +
          (1 - α) • nsNonlinearResidual A b ν f uCurr) +
        M * αBar * (1 + αBar) * formNorm A (picardResidual uCurr uTilde) ^ 2 := by
  rw [nsNonlinearResidual_depthZero_eq α hstep]
  have hgTilde : IsDualFormBounded A (nsNonlinearResidual A b ν f uTilde) :=
    isDualFormBounded_nsNonlinearResidual hA hb hf uTilde
  have hgCurr : IsDualFormBounded A (nsNonlinearResidual A b ν f uCurr) :=
    isDualFormBounded_nsNonlinearResidual hA hb hf uCurr
  have hcomb : IsDualFormBounded A
      (α • nsNonlinearResidual A b ν f uTilde + (1 - α) • nsNonlinearResidual A b ν f uCurr) :=
    (hgTilde.smul α).add (hgCurr.smul (1 - α))
  have hrem : IsDualFormBounded A
      ((α * (1 - α)) • b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde)) :=
    (isDualFormBounded_convective hb _ _).smul _
  have htri := dualFormNorm_sub_le hA hcomb hrem
  have habs : |α * (1 - α)| ≤ αBar * (1 + αBar) := by
    rw [abs_mul]
    have h1 : |1 - α| ≤ 1 + αBar := by
      calc
        |1 - α| = |1 + (-α)| := by ring_nf
        _ ≤ |1| + |-α| := abs_add_le 1 (-α)
        _ = 1 + |α| := by simp
        _ ≤ 1 + αBar := add_le_add le_rfl hα
    exact mul_le_mul hα h1 (abs_nonneg _) ((abs_nonneg α).trans hα)
  have hquad :
      dualFormNorm A
          ((α * (1 - α)) • b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde)) ≤
        M * αBar * (1 + αBar) * formNorm A (picardResidual uCurr uTilde) ^ 2 := by
    rw [dualFormNorm_smul]
    have hconv := dualFormNorm_convective_le hM hb
      (picardResidual uCurr uTilde) (picardResidual uCurr uTilde)
    have hconv_nn : 0 ≤ M * formNorm A (picardResidual uCurr uTilde) *
        formNorm A (picardResidual uCurr uTilde) :=
      mul_nonneg (mul_nonneg hM (formNorm_nonneg A _)) (formNorm_nonneg A _)
    calc
      |α * (1 - α)| *
          dualFormNorm A (b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde))
        ≤ (αBar * (1 + αBar)) *
            (M * formNorm A (picardResidual uCurr uTilde) *
              formNorm A (picardResidual uCurr uTilde)) :=
          mul_le_mul habs hconv (dualFormNorm_nonneg A _)
            (mul_nonneg ((abs_nonneg α).trans hα) (by linarith [abs_nonneg α]))
      _ = M * αBar * (1 + αBar) * formNorm A (picardResidual uCurr uTilde) ^ 2 := by ring
  exact htri.trans (add_le_add le_rfl hquad)

private lemma depthZero_residual_comb_eq {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν : ℝ} {f : V →ₗ[ℝ] ℝ}
    (uCurr uTilde : V) (α : ℝ) :
    α • nsNonlinearResidual A b ν f uTilde + (1 - α) • nsNonlinearResidual A b ν f uCurr =
      affineComb (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
        ![α, 1 - α] := by
  simp [affineComb_def, Fin.sum_univ_two, ngmresResidualTuple_def]

/-- Depth-zero one-step $\theta_{k+1}$ bound for NGMRES–Picard with $|\alpha| \le \bar{\alpha}$
and $A$-bounded forcing $f$:
$$\|g(u_{k+1})\|_{V'} \le \theta_{k+1} \|g(u_k)\|_{V'}
  + M \nu^{-2} \bar{\alpha}(1 + \bar{\alpha}) \|g(u_k)\|_{V'}^2.$$ -/
theorem thm_ngmres_depthZero_theta {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M α αBar : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hα : |α| ≤ αBar)
    {f : V →ₗ[ℝ] ℝ} (hf : IsDualFormBounded A f)
    {uCurr uTilde uNext : V}
    (hskew : ∀ w : V, b uCurr w w = 0)
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hstep : IsNGMRESStepZero A b ν f uCurr uTilde α uNext) :
    dualFormNorm A (nsNonlinearResidual A b ν f uNext) ≤
      ngmresGainTheta A (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
          ![α, 1 - α] *
        dualFormNorm A (nsNonlinearResidual A b ν f uCurr) +
      M * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
        dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 := by
  have hstep0 := isNGMRESStep_zero_iff_isNGMRESStepZero.mpr hstep
  obtain ⟨hpic, _, huNext⟩ := isNGMRESStepZero_iff.mp hstep
  subst huNext
  have hcomb := dualFormNorm_nsNonlinearResidual_depthZero_le_comb hA hM hα hf hb hpic
  have htheta :
      dualFormNorm A
          (α • nsNonlinearResidual A b ν f uTilde + (1 - α) • nsNonlinearResidual A b ν f uCurr) =
        ngmresGainTheta A (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
            ![α, 1 - α] *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) := by
    rw [depthZero_residual_comb_eq]
    simpa [ngmresResidualTuple_def] using
      (isNGMRESStep_iff.mp hstep0).2.1.dualFormNorm_affineComb_eq_theta_mul
  have hw := formNorm_picardResidual_le hA hν (hskew _)
    (isDualFormBounded_nsNonlinearResidual hA hb hf uCurr) hpic
  have hw_sq :
      formNorm A (picardResidual uCurr uTilde) ^ 2 ≤
        (ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr)) ^ 2 :=
    pow_le_pow_left₀ (formNorm_nonneg A _) hw 2
  have hcoeff_nn : 0 ≤ M * αBar * (1 + αBar) := by
    have hαBar : 0 ≤ αBar := (abs_nonneg α).trans hα
    positivity
  calc
    dualFormNorm A (nsNonlinearResidual A b ν f (α • uTilde + (1 - α) • uCurr))
      ≤ dualFormNorm A (α • nsNonlinearResidual A b ν f uTilde +
            (1 - α) • nsNonlinearResidual A b ν f uCurr) +
          M * αBar * (1 + αBar) * formNorm A (picardResidual uCurr uTilde) ^ 2 := hcomb
    _ ≤ ngmresGainTheta A (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
            ![α, 1 - α] *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) +
        M * αBar * (1 + αBar) *
          (ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr)) ^ 2 := by
        rw [htheta]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hw_sq hcoeff_nn)
    _ = ngmresGainTheta A (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
            ![α, 1 - α] *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) +
        M * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 := by ring

/-- Depth-zero one-step $\gamma_{k+1}\kappa$ bound for NGMRES–Picard with
$|\alpha| \le \bar{\alpha}$ and arbitrary $\kappa = M \nu^{-2} F \ge 0$:
$$\|g(u_{k+1})\|_{V'} \le \gamma_{k+1} \kappa \|g(u_k)\|_{V'}
  + M \nu^{-2} \bar{\alpha}(1 + \bar{\alpha}) \|g(u_k)\|_{V'}^2.$$ -/
theorem thm_ngmres_depthZero_gamma {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M F α αBar : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hα : |α| ≤ αBar)
    {f : V →ₗ[ℝ] ℝ} (hf : ∀ v : V, |f v| ≤ F * formNorm A v)
    {uCurr uTilde uNext : V}
    (hskew : ∀ w : V, b uCurr w w = 0)
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hstep : IsNGMRESStepZero A b ν f uCurr uTilde α uNext) :
    dualFormNorm A (nsNonlinearResidual A b ν f uNext) ≤
      ngmresGainGamma A (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
          ![α, 1 - α] * oseenKappa M ν F *
        dualFormNorm A (nsNonlinearResidual A b ν f uCurr) +
      M * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
        dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 := by
  have hstep0 := isNGMRESStep_zero_iff_isNGMRESStepZero.mpr hstep
  obtain ⟨hpic, _, huNext⟩ := isNGMRESStepZero_iff.mp hstep
  subst huNext
  have hcomb := dualFormNorm_nsNonlinearResidual_depthZero_le_comb hA hM hα
    (isDualFormBounded_iff.mpr ⟨F, hf⟩) hb hpic
  have hgamma :
      dualFormNorm A
          (α • nsNonlinearResidual A b ν f uTilde + (1 - α) • nsNonlinearResidual A b ν f uCurr) =
        ngmresGainGamma A (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
            ![α, 1 - α] *
          dualFormNorm A (nsNonlinearResidual A b ν f uTilde) := by
    rw [depthZero_residual_comb_eq]
    simpa [ngmresResidualTuple_def] using
      (isNGMRESStep_iff.mp hstep0).2.1.dualFormNorm_affineComb_eq_gamma_mul
  have hwg2 := dualFormNorm_nsNonlinearResidual_picard_le hA hν hM hF hf hskew hb hpic
  have hlin :
      dualFormNorm A
          (α • nsNonlinearResidual A b ν f uTilde + (1 - α) • nsNonlinearResidual A b ν f uCurr) ≤
        ngmresGainGamma A (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
            ![α, 1 - α] * oseenKappa M ν F *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) := by
    rw [hgamma, mul_assoc]
    exact mul_le_mul_of_nonneg_left hwg2 (ngmresGainGamma_nonneg A _ _)
  have hw := formNorm_picardResidual_le hA hν (hskew _)
    (isDualFormBounded_nsNonlinearResidual hA hb (isDualFormBounded_iff.mpr ⟨F, hf⟩) uCurr) hpic
  have hw_sq :
      formNorm A (picardResidual uCurr uTilde) ^ 2 ≤
        (ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr)) ^ 2 :=
    pow_le_pow_left₀ (formNorm_nonneg A _) hw 2
  have hcoeff_nn : 0 ≤ M * αBar * (1 + αBar) := by
    have hαBar : 0 ≤ αBar := (abs_nonneg α).trans hα
    positivity
  calc
    dualFormNorm A (nsNonlinearResidual A b ν f (α • uTilde + (1 - α) • uCurr))
      ≤ dualFormNorm A (α • nsNonlinearResidual A b ν f uTilde +
            (1 - α) • nsNonlinearResidual A b ν f uCurr) +
          M * αBar * (1 + αBar) * formNorm A (picardResidual uCurr uTilde) ^ 2 := hcomb
    _ ≤ ngmresGainGamma A (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
            ![α, 1 - α] * oseenKappa M ν F *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) +
        M * αBar * (1 + αBar) *
          (ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr)) ^ 2 :=
        add_le_add hlin (mul_le_mul_of_nonneg_left hw_sq hcoeff_nn)
    _ = ngmresGainGamma A (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
            ![α, 1 - α] * oseenKappa M ν F *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) +
        M * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 := by ring

/-- Combined depth-zero one-step convergence bounds in both $\theta_{k+1}$ and
$\gamma_{k+1}\kappa$ for NGMRES–Picard with depth $m = 0$. -/
theorem thm_ngmres_depthZero {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M F α αBar : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hα : |α| ≤ αBar)
    {f : V →ₗ[ℝ] ℝ} (hf : ∀ v : V, |f v| ≤ F * formNorm A v)
    {uCurr uTilde uNext : V}
    (hskew : ∀ w : V, b uCurr w w = 0)
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hstep : IsNGMRESStepZero A b ν f uCurr uTilde α uNext) :
    dualFormNorm A (nsNonlinearResidual A b ν f uNext) ≤
        ngmresGainTheta A (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
            ![α, 1 - α] *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) +
        M * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 ∧
      dualFormNorm A (nsNonlinearResidual A b ν f uNext) ≤
        ngmresGainGamma A (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
            ![α, 1 - α] * oseenKappa M ν F *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) +
        M * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 :=
  ⟨thm_ngmres_depthZero_theta hA hν hM hα (isDualFormBounded_iff.mpr ⟨F, hf⟩) hskew hb hstep,
    thm_ngmres_depthZero_gamma hA hν hM hF hα hf hskew hb hstep⟩

end Theorem31

section Section33L2OptNorm

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Discrete $L^2$-norm $\theta_{k+1}^{L^2}$ estimate for depth $m = 0$ under an inverse-inequality
convective bound $\|b(w, w, \cdot)\|_{L^2} \le C_{\mathrm{inv}} \|\nabla w\|^2$ (measured via the
$L^2$ dual form norm `dualFormNorm L`):
$$\|g(u_{k+1}^h)\|_{L^2} \le \theta_{k+1}^{L^2} \|g(u_k^h)\|_{L^2}
  + C_{\mathrm{inv}} \nu^{-2} \bar{\alpha}(1 + \bar{\alpha}) \|g(u_k^h)\|_{V'}^2.$$ -/
theorem dualFormNorm_L2_nsNonlinearResidual_depthZero_theta
    {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (hL : IsInnerProductForm L)
    {b : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν Cinv α αBar : ℝ}
    (hν : 0 < ν) (hCinv : 0 ≤ Cinv) (hα : |α| ≤ αBar)
    {f : Vh →ₗ[ℝ] ℝ}
    {uCurr uTilde uNext : Vh}
    (hskew : b uCurr (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) = 0)
    (hgA : IsDualFormBounded A (nsNonlinearResidual A b ν f uCurr))
    (hgL_curr : IsDualFormBounded L (nsNonlinearResidual A b ν f uCurr))
    (hgL_tilde : IsDualFormBounded L (nsNonlinearResidual A b ν f uTilde))
    (hinv : ∀ v : Vh,
      |b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) v| ≤
        Cinv * formNorm A (picardResidual uCurr uTilde) ^ 2 * formNorm L v)
    (hpic : IsOseenPicardStep A b ν f uCurr uTilde)
    (hminL : IsDualAffineMinimizer L
      (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr]) ![α, 1 - α])
    (huNext : uNext = α • uTilde + (1 - α) • uCurr) :
    dualFormNorm L (nsNonlinearResidual A b ν f uNext) ≤
      ngmresGainTheta L (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
          ![α, 1 - α] *
        dualFormNorm L (nsNonlinearResidual A b ν f uCurr) +
      Cinv * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
        dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 := by
  subst huNext
  rw [nsNonlinearResidual_depthZero_eq α hpic]
  have hcombL : IsDualFormBounded L
      (α • nsNonlinearResidual A b ν f uTilde + (1 - α) • nsNonlinearResidual A b ν f uCurr) :=
    (hgL_tilde.smul α).add (hgL_curr.smul (1 - α))
  have hremL : IsDualFormBounded L
      ((α * (1 - α)) • b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde)) :=
    (isDualFormBounded_iff.mpr
      ⟨Cinv * formNorm A (picardResidual uCurr uTilde) ^ 2, hinv⟩).smul _
  have htri := dualFormNorm_sub_le hL hcombL hremL
  have htheta :
      dualFormNorm L
          (α • nsNonlinearResidual A b ν f uTilde + (1 - α) • nsNonlinearResidual A b ν f uCurr) =
        ngmresGainTheta L (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
            ![α, 1 - α] *
          dualFormNorm L (nsNonlinearResidual A b ν f uCurr) := by
    rw [depthZero_residual_comb_eq]
    simpa [ngmresResidualTuple_def] using hminL.dualFormNorm_affineComb_eq_theta_mul
  have habs : |α * (1 - α)| ≤ αBar * (1 + αBar) := by
    rw [abs_mul]
    have h1 : |1 - α| ≤ 1 + αBar := by
      calc
        |1 - α| = |1 + (-α)| := by ring_nf
        _ ≤ |1| + |-α| := abs_add_le 1 (-α)
        _ = 1 + |α| := by simp
        _ ≤ 1 + αBar := add_le_add le_rfl hα
    exact mul_le_mul hα h1 (abs_nonneg _) ((abs_nonneg α).trans hα)
  have hinv_dual :
      dualFormNorm L (b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde)) ≤
        Cinv * formNorm A (picardResidual uCurr uTilde) ^ 2 :=
    dualFormNorm_le_of_forall_le (mul_nonneg hCinv (sq_nonneg _)) hinv
  have hw := formNorm_picardResidual_le hA hν hskew hgA hpic
  have hw_sq :
      formNorm A (picardResidual uCurr uTilde) ^ 2 ≤
        (ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr)) ^ 2 :=
    pow_le_pow_left₀ (formNorm_nonneg A _) hw 2
  have hαBar : 0 ≤ αBar := (abs_nonneg α).trans hα
  calc
    dualFormNorm L
        ((α • nsNonlinearResidual A b ν f uTilde + (1 - α) • nsNonlinearResidual A b ν f uCurr) -
          (α * (1 - α)) • b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde))
      ≤ dualFormNorm L (α • nsNonlinearResidual A b ν f uTilde +
            (1 - α) • nsNonlinearResidual A b ν f uCurr) +
          dualFormNorm L ((α * (1 - α)) •
            b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde)) := htri
    _ ≤ ngmresGainTheta L (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
            ![α, 1 - α] *
          dualFormNorm L (nsNonlinearResidual A b ν f uCurr) +
        (αBar * (1 + αBar)) *
          (Cinv * (ν⁻¹ * dualFormNorm A (nsNonlinearResidual A b ν f uCurr)) ^ 2) := by
        rw [htheta, dualFormNorm_smul]
        refine add_le_add le_rfl (mul_le_mul habs ?_ (dualFormNorm_nonneg L _) (by positivity))
        exact hinv_dual.trans (mul_le_mul_of_nonneg_left hw_sq hCinv)
    _ = ngmresGainTheta L (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
            ![α, 1 - α] *
          dualFormNorm L (nsNonlinearResidual A b ν f uCurr) +
        Cinv * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 := by ring

/-- Discrete $L^2$-norm $\gamma_{k+1}^{L^2}$ estimate for depth $m = 0$ under an inverse-inequality
convective bound:
$$\|g(u_{k+1}^h)\|_{L^2} \le \gamma_{k+1}^{L^2} \|g(\tilde{u}_{k+1}^h)\|_{L^2}
  + C_{\mathrm{inv}} \nu^{-2} \bar{\alpha}(1 + \bar{\alpha}) \|g(u_k^h)\|_{V'}^2.$$ -/
theorem dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma
    {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (hL : IsInnerProductForm L)
    {b : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν Cinv α αBar : ℝ}
    (hν : 0 < ν) (hCinv : 0 ≤ Cinv) (hα : |α| ≤ αBar)
    {f : Vh →ₗ[ℝ] ℝ}
    {uCurr uTilde uNext : Vh}
    (hskew : b uCurr (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) = 0)
    (hgA : IsDualFormBounded A (nsNonlinearResidual A b ν f uCurr))
    (hgL_curr : IsDualFormBounded L (nsNonlinearResidual A b ν f uCurr))
    (hgL_tilde : IsDualFormBounded L (nsNonlinearResidual A b ν f uTilde))
    (hinv : ∀ v : Vh,
      |b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) v| ≤
        Cinv * formNorm A (picardResidual uCurr uTilde) ^ 2 * formNorm L v)
    (hpic : IsOseenPicardStep A b ν f uCurr uTilde)
    (hminL : IsDualAffineMinimizer L
      (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr]) ![α, 1 - α])
    (huNext : uNext = α • uTilde + (1 - α) • uCurr) :
    dualFormNorm L (nsNonlinearResidual A b ν f uNext) ≤
      ngmresGainGamma L (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
          ![α, 1 - α] *
        dualFormNorm L (nsNonlinearResidual A b ν f uTilde) +
      Cinv * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
        dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 := by
  have htheta := dualFormNorm_L2_nsNonlinearResidual_depthZero_theta hA hL hν hCinv hα hskew hgA
    hgL_curr hgL_tilde hinv hpic hminL huNext
  have h1 := hminL.dualFormNorm_affineComb_eq_theta_mul
  have h2 := hminL.dualFormNorm_affineComb_eq_gamma_mul
  have hr0 : ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr] 0 =
      nsNonlinearResidual A b ν f uTilde := ngmresResidualTuple_zero _ _ _
  have hr1 : ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr] 1 =
      nsNonlinearResidual A b ν f uCurr := ngmresResidualTuple_succ _ _ _ 0
  rw [hr1] at h1
  rw [hr0] at h2
  linarith

/-- Two-dimensional discrete $L^2$-norm $\theta_{k+1}^{L^2}$ estimate for mesh width
$0 < h < 1$ with inverse-inequality constant $C_{\mathrm{inv}} = C (\log(h^{-1}))^{1/2}$. -/
theorem dualFormNorm_L2_nsNonlinearResidual_depthZero_2D
    {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (hL : IsInnerProductForm L)
    {b : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν C h α αBar : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hh0 : 0 < h) (hh1 : h < 1) (hα : |α| ≤ αBar)
    {f : Vh →ₗ[ℝ] ℝ}
    {uCurr uTilde uNext : Vh}
    (hskew : b uCurr (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) = 0)
    (hgA : IsDualFormBounded A (nsNonlinearResidual A b ν f uCurr))
    (hgL_curr : IsDualFormBounded L (nsNonlinearResidual A b ν f uCurr))
    (hgL_tilde : IsDualFormBounded L (nsNonlinearResidual A b ν f uTilde))
    (hinv : ∀ v : Vh,
      |b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) v| ≤
        (C * Real.sqrt (Real.log h⁻¹)) *
          formNorm A (picardResidual uCurr uTilde) ^ 2 * formNorm L v)
    (hpic : IsOseenPicardStep A b ν f uCurr uTilde)
    (hminL : IsDualAffineMinimizer L
      (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr]) ![α, 1 - α])
    (huNext : uNext = α • uTilde + (1 - α) • uCurr) :
    dualFormNorm L (nsNonlinearResidual A b ν f uNext) ≤
      ngmresGainTheta L (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
          ![α, 1 - α] *
        dualFormNorm L (nsNonlinearResidual A b ν f uCurr) +
      C * Real.sqrt (Real.log h⁻¹) * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
        dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 := by
  have hlog : 0 < Real.log h⁻¹ := Real.log_pos ((one_lt_inv₀ hh0).mpr hh1)
  exact dualFormNorm_L2_nsNonlinearResidual_depthZero_theta hA hL hν
    (mul_nonneg hC (Real.sqrt_pos.mpr hlog).le) hα hskew hgA hgL_curr hgL_tilde
    hinv hpic hminL huNext

/-- Two-dimensional discrete $L^2$-norm $\gamma_{k+1}^{L^2}$ estimate for mesh width
$0 < h < 1$ with inverse-inequality constant $C_{\mathrm{inv}} = C (\log(h^{-1}))^{1/2}$. -/
theorem dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma_2D
    {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (hL : IsInnerProductForm L)
    {b : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν C h α αBar : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hh0 : 0 < h) (hh1 : h < 1) (hα : |α| ≤ αBar)
    {f : Vh →ₗ[ℝ] ℝ}
    {uCurr uTilde uNext : Vh}
    (hskew : b uCurr (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) = 0)
    (hgA : IsDualFormBounded A (nsNonlinearResidual A b ν f uCurr))
    (hgL_curr : IsDualFormBounded L (nsNonlinearResidual A b ν f uCurr))
    (hgL_tilde : IsDualFormBounded L (nsNonlinearResidual A b ν f uTilde))
    (hinv : ∀ v : Vh,
      |b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) v| ≤
        (C * Real.sqrt (Real.log h⁻¹)) *
          formNorm A (picardResidual uCurr uTilde) ^ 2 * formNorm L v)
    (hpic : IsOseenPicardStep A b ν f uCurr uTilde)
    (hminL : IsDualAffineMinimizer L
      (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr]) ![α, 1 - α])
    (huNext : uNext = α • uTilde + (1 - α) • uCurr) :
    dualFormNorm L (nsNonlinearResidual A b ν f uNext) ≤
      ngmresGainGamma L (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
          ![α, 1 - α] *
        dualFormNorm L (nsNonlinearResidual A b ν f uTilde) +
      C * Real.sqrt (Real.log h⁻¹) * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
        dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 := by
  have hlog : 0 < Real.log h⁻¹ := Real.log_pos ((one_lt_inv₀ hh0).mpr hh1)
  exact dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma hA hL hν
    (mul_nonneg hC (Real.sqrt_pos.mpr hlog).le) hα hskew hgA hgL_curr hgL_tilde
    hinv hpic hminL huNext

/-- Three-dimensional discrete $L^2$-norm $\theta_{k+1}^{L^2}$ estimate for mesh width
$h > 0$ with inverse-inequality constant $C_{\mathrm{inv}} = C h^{-1/2}$. -/
theorem dualFormNorm_L2_nsNonlinearResidual_depthZero_3D
    {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (hL : IsInnerProductForm L)
    {b : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν C h α αBar : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hh0 : 0 < h) (hα : |α| ≤ αBar)
    {f : Vh →ₗ[ℝ] ℝ}
    {uCurr uTilde uNext : Vh}
    (hskew : b uCurr (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) = 0)
    (hgA : IsDualFormBounded A (nsNonlinearResidual A b ν f uCurr))
    (hgL_curr : IsDualFormBounded L (nsNonlinearResidual A b ν f uCurr))
    (hgL_tilde : IsDualFormBounded L (nsNonlinearResidual A b ν f uTilde))
    (hinv : ∀ v : Vh,
      |b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) v| ≤
        (C * (Real.sqrt h)⁻¹) *
          formNorm A (picardResidual uCurr uTilde) ^ 2 * formNorm L v)
    (hpic : IsOseenPicardStep A b ν f uCurr uTilde)
    (hminL : IsDualAffineMinimizer L
      (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr]) ![α, 1 - α])
    (huNext : uNext = α • uTilde + (1 - α) • uCurr) :
    dualFormNorm L (nsNonlinearResidual A b ν f uNext) ≤
      ngmresGainTheta L (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
          ![α, 1 - α] *
        dualFormNorm L (nsNonlinearResidual A b ν f uCurr) +
      C * (Real.sqrt h)⁻¹ * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
        dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 := by
  have hsqrt : 0 < (Real.sqrt h)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hh0)
  exact dualFormNorm_L2_nsNonlinearResidual_depthZero_theta hA hL hν
    (mul_nonneg hC hsqrt.le) hα hskew hgA hgL_curr hgL_tilde hinv hpic hminL huNext

/-- Three-dimensional discrete $L^2$-norm $\gamma_{k+1}^{L^2}$ estimate for mesh width
$h > 0$ with inverse-inequality constant $C_{\mathrm{inv}} = C h^{-1/2}$. -/
theorem dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma_3D
    {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (hL : IsInnerProductForm L)
    {b : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν C h α αBar : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hh0 : 0 < h) (hα : |α| ≤ αBar)
    {f : Vh →ₗ[ℝ] ℝ}
    {uCurr uTilde uNext : Vh}
    (hskew : b uCurr (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) = 0)
    (hgA : IsDualFormBounded A (nsNonlinearResidual A b ν f uCurr))
    (hgL_curr : IsDualFormBounded L (nsNonlinearResidual A b ν f uCurr))
    (hgL_tilde : IsDualFormBounded L (nsNonlinearResidual A b ν f uTilde))
    (hinv : ∀ v : Vh,
      |b (picardResidual uCurr uTilde) (picardResidual uCurr uTilde) v| ≤
        (C * (Real.sqrt h)⁻¹) *
          formNorm A (picardResidual uCurr uTilde) ^ 2 * formNorm L v)
    (hpic : IsOseenPicardStep A b ν f uCurr uTilde)
    (hminL : IsDualAffineMinimizer L
      (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr]) ![α, 1 - α])
    (huNext : uNext = α • uTilde + (1 - α) • uCurr) :
    dualFormNorm L (nsNonlinearResidual A b ν f uNext) ≤
      ngmresGainGamma L (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
          ![α, 1 - α] *
        dualFormNorm L (nsNonlinearResidual A b ν f uTilde) +
      C * (Real.sqrt h)⁻¹ * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
        dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 := by
  have hsqrt : 0 < (Real.sqrt h)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hh0)
  exact dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma hA hL hν
    (mul_nonneg hC hsqrt.le) hα hskew hgA hgL_curr hgL_tilde hinv hpic hminL huNext

section L2GammaCounterexample

private def ceL : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ u 0 * v 0 + u 1 * v 1 + u 2 * v 2)
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private def ceA : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ u 0 * v 0 + u 1 * v 1 + 100 * u 2 * v 2)
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private def ceB : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun u ↦
      LinearMap.mk₂ ℝ (fun v w ↦ u 0 * (v 1 * w 2 - v 2 * w 1))
        (fun v₁ v₂ w ↦ by simp only [Pi.add_apply]; ring)
        (fun c v w ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun v w₁ w₂ ↦ by simp only [Pi.add_apply]; ring)
        (fun c v w ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    map_add' := fun u₁ u₂ ↦ by
      refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
      change (u₁ 0 + u₂ 0) * (v 1 * w 2 - v 2 * w 1) =
        u₁ 0 * (v 1 * w 2 - v 2 * w 1) + u₂ 0 * (v 1 * w 2 - v 2 * w 1)
      ring
    map_smul' := fun c u ↦ by
      refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
      change (c * u 0) * (v 1 * w 2 - v 2 * w 1) = c * (u 0 * (v 1 * w 2 - v 2 * w 1))
      ring }

private def ceF : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun v ↦ v 1
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private lemma ceL_isInnerProductForm : IsInnerProductForm ceL := by
  refine isInnerProductForm_iff.mpr ⟨fun u v ↦ by dsimp [ceL]; ring, fun v hv ↦ ?_⟩
  dsimp [ceL]
  by_contra hle
  push Not at hle
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  apply hv
  ext i
  fin_cases i <;> assumption

private lemma ceA_isInnerProductForm : IsInnerProductForm ceA := by
  refine isInnerProductForm_iff.mpr ⟨fun u v ↦ by dsimp [ceA]; ring, fun v hv ↦ ?_⟩
  dsimp [ceA]
  by_contra hle
  push Not at hle
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  apply hv
  ext i
  fin_cases i <;> assumption

private lemma formNorm_ceL_le_ceA (v : Fin 3 → ℝ) : formNorm ceL v ≤ formNorm ceA v := by
  have hsq : formNorm ceL v ^ 2 ≤ formNorm ceA v ^ 2 := by
    rw [formNorm_sq ceL_isInnerProductForm, formNorm_sq ceA_isInnerProductForm]
    dsimp [ceL, ceA]
    nlinarith [sq_nonneg (v 2)]
  nlinarith [formNorm_nonneg ceL v, formNorm_nonneg ceA v]

private lemma abs_ceB_le_M (x y z : Fin 3 → ℝ) :
    |ceB x y z| ≤ (1 / 10 : ℝ) * formNorm ceA x * formNorm ceA y * formNorm ceA z := by
  have hsq : (10 * ceB x y z) ^ 2 ≤
      (formNorm ceA x * formNorm ceA y * formNorm ceA z) ^ 2 := by
    have hx : x 0 ^ 2 ≤ formNorm ceA x ^ 2 := by
      rw [formNorm_sq ceA_isInnerProductForm]; dsimp [ceA]
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have hyz : (10 * (y 1 * z 2 - y 2 * z 1)) ^ 2 ≤
        formNorm ceA y ^ 2 * formNorm ceA z ^ 2 := by
      rw [formNorm_sq ceA_isInnerProductForm, formNorm_sq ceA_isInnerProductForm]
      dsimp [ceA]
      have hcs : (10 * (y 1 * z 2 - y 2 * z 1)) ^ 2 ≤
          (y 1 ^ 2 + 100 * y 2 ^ 2) * (z 1 ^ 2 + 100 * z 2 ^ 2) := by
        nlinarith [sq_nonneg (y 1 * z 1 + 100 * y 2 * z 2)]
      have h1 : y 1 ^ 2 + 100 * y 2 ^ 2 ≤ y 0 * y 0 + y 1 * y 1 + 100 * y 2 * y 2 := by
        nlinarith [sq_nonneg (y 0)]
      have h2 : z 1 ^ 2 + 100 * z 2 ^ 2 ≤ z 0 * z 0 + z 1 * z 1 + 100 * z 2 * z 2 := by
        nlinarith [sq_nonneg (z 0)]
      have h3 : 0 ≤ y 0 * y 0 + y 1 * y 1 + 100 * y 2 * y 2 := by
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
      exact hcs.trans (mul_le_mul h1 h2 (by positivity) h3)
    have hprod : (10 * ceB x y z) ^ 2 = x 0 ^ 2 * (10 * (y 1 * z 2 - y 2 * z 1)) ^ 2 := by
      change (10 * (x 0 * (y 1 * z 2 - y 2 * z 1))) ^ 2 = _
      ring
    rw [hprod]
    calc
      x 0 ^ 2 * (10 * (y 1 * z 2 - y 2 * z 1)) ^ 2
        ≤ formNorm ceA x ^ 2 * (formNorm ceA y ^ 2 * formNorm ceA z ^ 2) :=
          mul_le_mul hx hyz (sq_nonneg _) (sq_nonneg _)
      _ = (formNorm ceA x * formNorm ceA y * formNorm ceA z) ^ 2 := by ring
  have hprod_nn : 0 ≤ formNorm ceA x * formNorm ceA y * formNorm ceA z :=
    mul_nonneg (mul_nonneg (formNorm_nonneg ceA x) (formNorm_nonneg ceA y)) (formNorm_nonneg ceA z)
  have h10 : |10 * ceB x y z| ≤ formNorm ceA x * formNorm ceA y * formNorm ceA z := by
    nlinarith [sq_abs (10 * ceB x y z), abs_nonneg (10 * ceB x y z), hprod_nn]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h10
  linarith

private lemma abs_ceB_le_inv (x y z : Fin 3 → ℝ) :
    |ceB x y z| ≤ 1 * formNorm ceA x * formNorm ceA y * formNorm ceL z := by
  have hsq : ceB x y z ^ 2 ≤ (formNorm ceA x * formNorm ceA y * formNorm ceL z) ^ 2 := by
    have hx : x 0 ^ 2 ≤ formNorm ceA x ^ 2 := by
      rw [formNorm_sq ceA_isInnerProductForm]; dsimp [ceA]
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have hyz : (y 1 * z 2 - y 2 * z 1) ^ 2 ≤ formNorm ceA y ^ 2 * formNorm ceL z ^ 2 := by
      rw [formNorm_sq ceA_isInnerProductForm, formNorm_sq ceL_isInnerProductForm]
      dsimp [ceA, ceL]
      have hcs : (y 1 * z 2 - y 2 * z 1) ^ 2 ≤ (y 1 ^ 2 + y 2 ^ 2) * (z 1 ^ 2 + z 2 ^ 2) := by
        nlinarith [sq_nonneg (y 1 * z 1 + y 2 * z 2)]
      have h1 : y 1 ^ 2 + y 2 ^ 2 ≤ y 0 * y 0 + y 1 * y 1 + 100 * y 2 * y 2 := by
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]
      have h2 : z 1 ^ 2 + z 2 ^ 2 ≤ z 0 * z 0 + z 1 * z 1 + z 2 * z 2 := by
        nlinarith [sq_nonneg (z 0)]
      have h3 : 0 ≤ y 0 * y 0 + y 1 * y 1 + 100 * y 2 * y 2 := by
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
      exact hcs.trans (mul_le_mul h1 h2 (by positivity) h3)
    have hprod : ceB x y z ^ 2 = x 0 ^ 2 * (y 1 * z 2 - y 2 * z 1) ^ 2 := by
      change (x 0 * (y 1 * z 2 - y 2 * z 1)) ^ 2 = _
      ring
    rw [hprod]
    calc
      x 0 ^ 2 * (y 1 * z 2 - y 2 * z 1) ^ 2
        ≤ formNorm ceA x ^ 2 * (formNorm ceA y ^ 2 * formNorm ceL z ^ 2) :=
          mul_le_mul hx hyz (sq_nonneg _) (sq_nonneg _)
      _ = (formNorm ceA x * formNorm ceA y * formNorm ceL z) ^ 2 := by ring
  have hprod_nn : 0 ≤ formNorm ceA x * formNorm ceA y * formNorm ceL z :=
    mul_nonneg (mul_nonneg (formNorm_nonneg ceA x) (formNorm_nonneg ceA y)) (formNorm_nonneg ceL z)
  rw [one_mul]
  nlinarith [sq_abs (ceB x y z), abs_nonneg (ceB x y z), hprod_nn]

/-- Counterexample refuting a literal discrete $L^2$-norm $\gamma_{k+1}^{L^2}\kappa\|g(u_k)\|_{L^2}$
estimate (both with and without an extra convective factor $M$ in the quadratic term) under all
standing assumptions (gradient inner product $A$, $L^2$ inner product $L$ with Poincaré bound
$\|v\|_L \le \|v\|_A$, skew-symmetric convection $b$ satisfying both the $V$-trilinear bound with
$M > 0$ and the $L^2$ inverse-inequality bound with $C_{\mathrm{inv}} > 0$, viscosity $\nu > 0$,
forcing bound $F > 0$ with $0 < \kappa < 1$, exact Oseen–Picard step, and exact $L^2$-norm affine
minimizer). The failure occurs because the $V'$-contraction
$\|g(\tilde{u}_{k+1})\|_{V'} \le \kappa \|g(u_k)\|_{V'}$ does not hold in the $L^2$ norm. -/
theorem exists_counterexample_L2_gamma_kappa_bound :
    ∃ (A L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
      (b : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
      (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (ν M F Cinv α αBar : ℝ)
      (uCurr uTilde uNext : Fin 3 → ℝ),
      IsInnerProductForm A ∧ IsInnerProductForm L ∧
      (∀ v, formNorm L v ≤ formNorm A v) ∧
      0 < ν ∧ 0 < M ∧ 0 < F ∧ 0 < Cinv ∧
      0 < oseenKappa M ν F ∧ oseenKappa M ν F < 1 ∧
      (∀ v, |f v| ≤ F * formNorm A v) ∧
      (∀ x y, b x y y = 0) ∧
      (∀ x y z, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z) ∧
      (∀ x y z, |b x y z| ≤ Cinv * formNorm A x * formNorm A y * formNorm L z) ∧
      IsOseenPicardStep A b ν f uCurr uTilde ∧
      |α| ≤ αBar ∧
      IsDualAffineMinimizer L
        (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr]) ![α, 1 - α] ∧
      uNext = α • uTilde + (1 - α) • uCurr ∧
      oseenKappa M ν F * dualFormNorm L (nsNonlinearResidual A b ν f uCurr) <
        dualFormNorm L (nsNonlinearResidual A b ν f uTilde) ∧
      ngmresGainGamma L (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
          ![α, 1 - α] * oseenKappa M ν F * dualFormNorm L (nsNonlinearResidual A b ν f uCurr) +
        Cinv * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 <
        dualFormNorm L (nsNonlinearResidual A b ν f uNext) ∧
      ngmresGainGamma L (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr])
          ![α, 1 - α] * oseenKappa M ν F * dualFormNorm L (nsNonlinearResidual A b ν f uCurr) +
        Cinv * M * ν⁻¹ ^ 2 * αBar * (1 + αBar) *
          dualFormNorm A (nsNonlinearResidual A b ν f uCurr) ^ 2 <
        dualFormNorm L (nsNonlinearResidual A b ν f uNext) := by
  let uCurr : Fin 3 → ℝ := ![1 / 10, 1, 0]
  let uTilde : Fin 3 → ℝ := ![0, 10000 / 10001, -(10 / 10001)]
  let r₀ : Fin 3 → ℝ := ![0, -(1 / 10001), -(1000 / 10001)]
  let r₁ : Fin 3 → ℝ := ![1 / 10, 0, 1 / 10]
  let α : ℝ := 300050002 / 500060102
  let αBar : ℝ := 2 / 3
  let uNext : Fin 3 → ℝ := α • uTilde + (1 - α) • uCurr
  have hpic : IsOseenPicardStep ceA ceB 1 ceF uCurr uTilde := fun v ↦ by
    change 1 * (uTilde 0 * v 0 + uTilde 1 * v 1 + 100 * uTilde 2 * v 2) +
      uCurr 0 * (uTilde 1 * v 2 - uTilde 2 * v 1) = v 1
    simp only [uCurr, uTilde, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hgCurr_L : nsNonlinearResidual ceA ceB 1 ceF uCurr = ceL r₁ := by
    refine LinearMap.ext fun v ↦ ?_
    rw [nsNonlinearResidual_apply]
    change 1 * (uCurr 0 * v 0 + uCurr 1 * v 1 + 100 * uCurr 2 * v 2) +
      uCurr 0 * (uCurr 1 * v 2 - uCurr 2 * v 1) - v 1 =
      r₁ 0 * v 0 + r₁ 1 * v 1 + r₁ 2 * v 2
    simp only [uCurr, r₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hgCurr_A : nsNonlinearResidual ceA ceB 1 ceF uCurr = ceA ![1 / 10, 0, 1 / 1000] := by
    refine LinearMap.ext fun v ↦ ?_
    rw [hgCurr_L]
    change r₁ 0 * v 0 + r₁ 1 * v 1 + r₁ 2 * v 2 =
      (1 / 10 : ℝ) * v 0 + 0 * v 1 + 100 * (1 / 1000 : ℝ) * v 2
    simp only [r₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hgTilde_L : nsNonlinearResidual ceA ceB 1 ceF uTilde = ceL r₀ := by
    refine LinearMap.ext fun v ↦ ?_
    rw [nsNonlinearResidual_apply]
    change 1 * (uTilde 0 * v 0 + uTilde 1 * v 1 + 100 * uTilde 2 * v 2) +
      uTilde 0 * (uTilde 1 * v 2 - uTilde 2 * v 1) - v 1 =
      r₀ 0 * v 0 + r₀ 1 * v 1 + r₀ 2 * v 2
    simp only [uTilde, r₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hnorm_curr_L_sq :
      dualFormNorm ceL (nsNonlinearResidual ceA ceB 1 ceF uCurr) ^ 2 = 1 / 50 := by
    rw [hgCurr_L, dualFormNorm_apply_left ceL_isInnerProductForm,
      formNorm_sq ceL_isInnerProductForm]
    change r₁ 0 * r₁ 0 + r₁ 1 * r₁ 1 + r₁ 2 * r₁ 2 = 1 / 50
    simp only [r₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hnorm_curr_A_sq :
      dualFormNorm ceA (nsNonlinearResidual ceA ceB 1 ceF uCurr) ^ 2 = 101 / 10000 := by
    rw [hgCurr_A, dualFormNorm_apply_left ceA_isInnerProductForm,
      formNorm_sq ceA_isInnerProductForm]
    change (1 / 10 : ℝ) * (1 / 10) + 0 * 0 + 100 * (1 / 1000) * (1 / 1000) = 101 / 10000
    norm_num
  have hnorm_tilde_L_sq :
      dualFormNorm ceL (nsNonlinearResidual ceA ceB 1 ceF uTilde) ^ 2 = 1000001 / 100020001 := by
    rw [hgTilde_L, dualFormNorm_apply_left ceL_isInnerProductForm,
      formNorm_sq ceL_isInnerProductForm]
    change r₀ 0 * r₀ 0 + r₀ 1 * r₀ 1 + r₀ 2 * r₀ 2 = 1000001 / 100020001
    simp only [r₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hminL : IsDualAffineMinimizer ceL
      (ngmresResidualTuple (nsNonlinearResidual ceA ceB 1 ceF) uTilde ![uCurr]) ![α, 1 - α] := by
    refine isDualAffineMinimizer_iff.mpr ⟨by rw [isAffineWeight_iff, Fin.sum_univ_two]; simp,
      fun β hβ ↦ ?_⟩
    have hsum : β 0 + β 1 = 1 := by simpa [isAffineWeight_iff, Fin.sum_univ_two] using hβ
    have hβ1 : β 1 = 1 - β 0 := by linarith
    have hcomb_eq : ∀ t : ℝ,
        affineComb (ngmresResidualTuple (nsNonlinearResidual ceA ceB 1 ceF) uTilde ![uCurr])
          ![t, 1 - t] = ceL (t • r₀ + (1 - t) • r₁) := fun t ↦ by
      refine LinearMap.ext fun v ↦ ?_
      rw [affineComb_def, Fin.sum_univ_two, show (1 : Fin 2) = Fin.succ 0 from rfl]
      simp only [ngmresResidualTuple_zero, ngmresResidualTuple_succ, Matrix.cons_val_zero,
        Matrix.cons_val_succ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hgTilde_L,
        hgCurr_L, map_add, map_smul]
    have hβ_vec : β = ![β 0, 1 - β 0] := by
      ext i
      fin_cases i
      · rfl
      · simpa using hβ1
    rw [hβ_vec, hcomb_eq α, hcomb_eq (β 0),
      dualFormNorm_apply_left ceL_isInnerProductForm,
      dualFormNorm_apply_left ceL_isInnerProductForm]
    have hsq : formNorm ceL (α • r₀ + (1 - α) • r₁) ^ 2 ≤
        formNorm ceL (β 0 • r₀ + (1 - β 0) • r₁) ^ 2 := by
      rw [formNorm_sq ceL_isInnerProductForm, formNorm_sq ceL_isInnerProductForm]
      change (α * r₀ 0 + (1 - α) * r₁ 0) * (α * r₀ 0 + (1 - α) * r₁ 0) +
          (α * r₀ 1 + (1 - α) * r₁ 1) * (α * r₀ 1 + (1 - α) * r₁ 1) +
          (α * r₀ 2 + (1 - α) * r₁ 2) * (α * r₀ 2 + (1 - α) * r₁ 2) ≤
        (β 0 * r₀ 0 + (1 - β 0) * r₁ 0) * (β 0 * r₀ 0 + (1 - β 0) * r₁ 0) +
          (β 0 * r₀ 1 + (1 - β 0) * r₁ 1) * (β 0 * r₀ 1 + (1 - β 0) * r₁ 1) +
          (β 0 * r₀ 2 + (1 - β 0) * r₁ 2) * (β 0 * r₀ 2 + (1 - β 0) * r₁ 2)
      simp only [r₀, r₁, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (β 0 - 300050002 / 500060102)]
    nlinarith [formNorm_nonneg ceL (α • r₀ + (1 - α) • r₁),
      formNorm_nonneg ceL (β 0 • r₀ + (1 - β 0) • r₁)]
  have hnext_bdd : IsDualFormBounded ceL (nsNonlinearResidual ceA ceB 1 ceF uNext) := by
    have hres_eq := nsNonlinearResidual_depthZero_eq (A := ceA) (b := ceB) (ν := 1) (f := ceF)
      α hpic
    have h1 : IsDualFormBounded ceL (nsNonlinearResidual ceA ceB 1 ceF uTilde) := by
      rw [hgTilde_L]
      exact isDualFormBounded_iff.mpr ⟨formNorm ceL r₀, fun v ↦
        abs_apply_le_formNorm_mul ceL_isInnerProductForm r₀ v⟩
    have h2 : IsDualFormBounded ceL (nsNonlinearResidual ceA ceB 1 ceF uCurr) := by
      rw [hgCurr_L]
      exact isDualFormBounded_iff.mpr ⟨formNorm ceL r₁, fun v ↦
        abs_apply_le_formNorm_mul ceL_isInnerProductForm r₁ v⟩
    have h3 : IsDualFormBounded ceL
        (ceB (picardResidual uCurr uTilde) (picardResidual uCurr uTilde)) :=
      isDualFormBounded_iff.mpr
        ⟨1 * formNorm ceA (picardResidual uCurr uTilde) *
          formNorm ceA (picardResidual uCurr uTilde), fun v ↦ abs_ceB_le_inv _ _ v⟩
    change IsDualFormBounded ceL (nsNonlinearResidual ceA ceB 1 ceF (α • uTilde + (1 - α) • uCurr))
    rw [hres_eq]
    exact ((h1.smul α).add (h2.smul (1 - α))).sub (h3.smul _)
  have hnext_lb : (1 / 30 : ℝ) < dualFormNorm ceL (nsNonlinearResidual ceA ceB 1 ceF uNext) := by
    let e₀ : Fin 3 → ℝ := ![1, 0, 0]
    have he₀ : formNorm ceL e₀ = 1 := by
      have hsq : formNorm ceL e₀ ^ 2 = 1 := by
        rw [formNorm_sq ceL_isInnerProductForm]
        change (1 : ℝ) * 1 + 0 * 0 + 0 * 0 = 1
        norm_num
      nlinarith [formNorm_nonneg ceL e₀]
    have hval : nsNonlinearResidual ceA ceB 1 ceF uNext e₀ = (1 - α) * (1 / 10) := by
      rw [nsNonlinearResidual_apply]
      change 1 * (uNext 0 * e₀ 0 + uNext 1 * e₀ 1 + 100 * uNext 2 * e₀ 2) +
        uNext 0 * (uNext 1 * e₀ 2 - uNext 2 * e₀ 1) - e₀ 1 = (1 - α) * (1 / 10)
      simp only [uNext, uTilde, uCurr, e₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hle := abs_apply_le_dualFormNorm_mul ceL_isInnerProductForm
      (isDualFormBounded_iff.mp hnext_bdd) e₀
    rw [he₀, mul_one, hval] at hle
    have hα_lt : (1 / 30 : ℝ) < (1 - α) * (1 / 10) := by norm_num [α]
    exact hα_lt.trans_le ((le_abs_self _).trans hle)
  have hcurr_L_lt : dualFormNorm ceL (nsNonlinearResidual ceA ceB 1 ceF uCurr) < 3 / 20 := by
    have hnn := dualFormNorm_nonneg ceL (nsNonlinearResidual ceA ceB 1 ceF uCurr)
    nlinarith [hnorm_curr_L_sq]
  have hγ_le : ngmresGainGamma ceL
      (ngmresResidualTuple (nsNonlinearResidual ceA ceB 1 ceF) uTilde ![uCurr]) ![α, 1 - α] ≤ 1 :=
    hminL.ngmresGainGamma_le_one
  have hκ_eq : oseenKappa (1 / 10) 1 1 = 1 / 10 := by rw [oseenKappa_def]; norm_num
  have hlin_lt :
      ngmresGainGamma ceL
          (ngmresResidualTuple (nsNonlinearResidual ceA ceB 1 ceF) uTilde ![uCurr]) ![α, 1 - α] *
        oseenKappa (1 / 10) 1 1 *
        dualFormNorm ceL (nsNonlinearResidual ceA ceB 1 ceF uCurr) < 3 / 200 := by
    rw [hκ_eq]
    have hnn := dualFormNorm_nonneg ceL (nsNonlinearResidual ceA ceB 1 ceF uCurr)
    calc
      ngmresGainGamma ceL
            (ngmresResidualTuple (nsNonlinearResidual ceA ceB 1 ceF) uTilde ![uCurr]) ![α, 1 - α] *
          (1 / 10 : ℝ) *
          dualFormNorm ceL (nsNonlinearResidual ceA ceB 1 ceF uCurr)
        ≤ 1 * (1 / 10 : ℝ) *
            dualFormNorm ceL (nsNonlinearResidual ceA ceB 1 ceF uCurr) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hγ_le (by norm_num)) hnn
      _ < 3 / 200 := by linarith [hcurr_L_lt]
  refine ⟨ceA, ceL, ceB, ceF, 1, 1 / 10, 1, 1, α, αBar, uCurr, uTilde, uNext,
    ceA_isInnerProductForm, ceL_isInnerProductForm, formNorm_ceL_le_ceA,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hκ_eq]; norm_num, by rw [hκ_eq]; norm_num,
    fun v ↦ by
      change |v 1| ≤ 1 * formNorm ceA v
      rw [one_mul]
      have hsq : v 1 ^ 2 ≤ formNorm ceA v ^ 2 := by
        rw [formNorm_sq ceA_isInnerProductForm]; dsimp [ceA]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
      nlinarith [sq_abs (v 1), abs_nonneg (v 1), formNorm_nonneg ceA v],
    fun x y ↦ by change x 0 * (y 1 * y 2 - y 2 * y 1) = 0; ring,
    abs_ceB_le_M, abs_ceB_le_inv, hpic,
    by rw [abs_of_pos (by norm_num [α] : 0 < α)]; norm_num [α, αBar],
    hminL, rfl, ?_, ?_, ?_⟩
  · rw [hκ_eq]
    have hnn1 := dualFormNorm_nonneg ceL (nsNonlinearResidual ceA ceB 1 ceF uCurr)
    have hnn2 := dualFormNorm_nonneg ceL (nsNonlinearResidual ceA ceB 1 ceF uTilde)
    nlinarith [hnorm_curr_L_sq, hnorm_tilde_L_sq]
  · rw [hnorm_curr_A_sq]
    have hquad : (1 : ℝ) * 1⁻¹ ^ 2 * αBar * (1 + αBar) * (101 / 10000) = 101 / 9000 := by
      norm_num [αBar]
    linarith [hlin_lt, hnext_lb, hquad]
  · rw [hnorm_curr_A_sq]
    have hquad : (1 : ℝ) * (1 / 10) * 1⁻¹ ^ 2 * αBar * (1 + αBar) * (101 / 10000) =
        101 / 90000 := by
      norm_num [αBar]
    linarith [hlin_lt, hnext_lb, hquad]

end L2GammaCounterexample

end Section33L2OptNorm

end Papers.arxiv_2604_12922
