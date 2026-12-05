module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henock Mwanza Lubukayi, Mechack Kabanga
   Ntolo, "Locally calibrated and mesh-free inference for spatial point distributions:
   closed-form null, contamination law, and detectability threshold", arXiv:2609.16497 (v1),
   https://arxiv.org/abs/2609.16497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16497.CalibratedNull
public import Papers.arxiv_2609_16497.SecondOrderMoment
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Harmonic Mean-Value Identities and Exponentially Tilted Measures

This module formalizes the analytical infrastructure for Proposition 3.2 of Lubukayi and Ntolo
(`arXiv:2609.16497v1`):
1. Exponentially tilted Poisson intensity measure `perturbedMeasure` and spatial Laplacian
   `spatialLaplacian` defined as the trace of `spatialHessian`.
2. Gaussian integration-by-parts (`integral_gaussianKernel_mul_coord_mul`) and isotropic Gaussian
   mean-value (`gaussian_harmonic_mean_value`) and second-moment (`gaussian_harmonic_sq_moment`)
   identities for harmonic functions with quadratic growth.
3. Parametric differentiation under the integral sign at `ε = 0` (`hasDerivAt_integral_exp_phi`)
   and change-of-variables formulas for `perturbedMeasure`.
-/

public section

noncomputable section

open Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_16497

section HarmonicMeanValue

/-- Exponentially tilted Poisson intensity measure `λ_ε = λ_0 exp(ε φ) dx`
(Proposition 3.2). -/
def perturbedMeasure (d : ℕ) (lam0 eps : ℝ) (phi : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (ENNReal.ofReal lam0) •
    volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (eps * phi y)))

/-- Definitional unfolding of `perturbedMeasure`. -/
theorem perturbedMeasure_def (d : ℕ) (lam0 eps : ℝ) (phi : EuclideanSpace ℝ (Fin d) → ℝ) :
    perturbedMeasure d lam0 eps phi =
      (ENNReal.ofReal lam0) •
        volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (eps * phi y))) := by
  unfold perturbedMeasure; rfl

/-- At `ε = 0`, `perturbedMeasure d lam0 0 phi` reduces to `ENNReal.ofReal lam0 • volume`. -/
theorem perturbedMeasure_zero (d : ℕ) (lam0 : ℝ) (phi : EuclideanSpace ℝ (Fin d) → ℝ) :
    perturbedMeasure d lam0 0 phi = (ENNReal.ofReal lam0) • volume := by
  simp [perturbedMeasure_def]

/-- Spatial Laplacian `Δ f(x) = tr(H(f)(x)) = ∑_i ∂_i^2 f(x)` defined via `spatialHessian`
(Proposition 3.2). -/
def spatialLaplacian {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Matrix.trace (spatialHessian f x)

/-- Definitional unfolding of `spatialLaplacian`. -/
theorem spatialLaplacian_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialLaplacian f x =
      ∑ i : Fin d, fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) := by
  unfold spatialLaplacian; simp [Matrix.trace, spatialHessian_apply]

/-- Trace representation `spatialLaplacian f x = Matrix.trace (spatialHessian f x)`. -/
theorem spatialLaplacian_eq_trace {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialLaplacian f x = Matrix.trace (spatialHessian f x) := by
  unfold spatialLaplacian; rfl

/-- Coordinate projection commutes with Bochner integration on `EuclideanSpace ℝ (Fin d)`. -/
lemma integral_coord_apply {d : ℕ} (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : Integrable f volume) :
    (∫ u : EuclideanSpace ℝ (Fin d), f u) i = ∫ u : EuclideanSpace ℝ (Fin d), (f u) i := by
  simpa using
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hf).symm

private lemma abs_coord_le_norm {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i

private lemma norm_single_one_le {d : ℕ} (i : Fin d) : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

private lemma pow_le_one_add_pow {r : ℝ} (hr : 0 ≤ r) {m n : ℕ} (hmn : m ≤ n) :
    r ^ m ≤ 1 + r ^ n := by
  rcases le_total r 1 with h | h
  · linarith [pow_le_one₀ hr h (n := m), pow_nonneg hr n]
  · linarith [pow_le_pow_right₀ h hmn]

/-- Quadratic triangle bound `(1 + ‖w - u‖)^2 ≤ 4 (1 + ‖w‖^2) + 4 ‖u‖^2`. -/
lemma norm_sub_sq_le {d : ℕ} (w u : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖w - u‖) ^ 2 ≤ 4 * (1 + ‖w‖ ^ 2) + 4 * ‖u‖ ^ 2 := by
  have h1 : (1 + ‖w - u‖) ^ 2 ≤ (1 + (‖w‖ + ‖u‖)) ^ 2 := by
    have := norm_sub_le w u; nlinarith [norm_nonneg (w - u), norm_nonneg w, norm_nonneg u]
  nlinarith [sq_nonneg (‖w‖ - 1), sq_nonneg (‖w‖ - ‖u‖)]

private lemma one_add_norm_sub_le {d : ℕ} (w u : EuclideanSpace ℝ (Fin d)) :
    1 + ‖w - u‖ ≤ (1 + ‖w‖) * (1 + ‖u‖) := by
  nlinarith [norm_sub_le w u, norm_nonneg w, norm_nonneg u]

private lemma one_add_norm_sub_smul_le {d : ℕ} (x u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    1 + ‖x - t • u‖ ≤ (1 + ‖x‖) * (1 + |t|) * (1 + ‖u‖) := by
  have htr : ‖x - t • u‖ ≤ ‖x‖ + |t| * ‖u‖ := by
    simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le x (t • u)
  have h0 : 0 ≤ ‖x‖ * |t| * ‖u‖ := by positivity
  nlinarith [norm_nonneg x, norm_nonneg u, abs_nonneg t]

/-- Continuity of the unnormalized isotropic Gaussian kernel `gaussianKernel σ`. -/
lemma continuous_gaussianKernel {d : ℕ} (σ : ℝ) : Continuous (gaussianKernel (d := d) σ) := by
  rw [show (gaussianKernel (d := d) σ) = fun u ↦ Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) from
    funext (gaussianKernel_def σ)]
  fun_prop

private lemma integrable_gauss_poly {d : ℕ} {σ : ℝ} (A : ℝ) (hσ : 0 < σ) (k₁ k₂ : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_le : ∀ u, |f u| ≤ A * (‖u‖ ^ k₁ + ‖u‖ ^ k₂)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ u * f u) volume :=
  (((integrable_gaussianKernel_mul_norm_pow d hσ k₁).add
    (integrable_gaussianKernel_mul_norm_pow d hσ k₂)).const_mul A).mono'
    ((continuous_gaussianKernel σ).aestronglyMeasurable.mul hf_meas)
    (Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos σ u)]
      exact (mul_le_mul_of_nonneg_left (hf_le u) (gaussianKernel_pos σ u).le).trans_eq
        (by dsimp only [Pi.add_apply]; ring))

private lemma abs_phi_sub_le {d : ℕ} {C : ℝ} (hC : 0 ≤ C) {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphi : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2) (x u : EuclideanSpace ℝ (Fin d)) :
    |phi (x - u)| ≤ 4 * C * (1 + ‖x‖ ^ 2) * (1 + ‖u‖ ^ 2) := by
  have h0 : 0 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by positivity
  have hle : 4 * (1 + ‖x‖ ^ 2) + 4 * ‖u‖ ^ 2 ≤ 4 * (1 + ‖x‖ ^ 2) * (1 + ‖u‖ ^ 2) := by linarith
  rw [← Real.norm_eq_abs]
  exact (hphi (x - u)).trans ((mul_le_mul_of_nonneg_left ((norm_sub_sq_le x u).trans hle)
    hC).trans_eq (by ring))

private lemma abs_eps_mul_phi_sub_le {d : ℕ} {C eps : ℝ} (hC : 0 ≤ C)
    {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2)
    (w u : EuclideanSpace ℝ (Fin d)) :
    |eps * phi (w - u)| ≤ 4 * |eps| * C * (1 + ‖w‖ ^ 2) + 4 * |eps| * C * ‖u‖ ^ 2 := by
  have h1 : |phi (w - u)| ≤ C * (1 + ‖w - u‖) ^ 2 := by
    simpa [Real.norm_eq_abs] using hphi (w - u)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (norm_sub_sq_le w u) hC))
    (abs_nonneg eps)).trans_eq (by ring)

private lemma gaussianKernel_mul_exp_quad_le {d : ℕ} {σ C eps : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (heps : 4 * |eps| * C ≤ 1 / (4 * σ ^ 2)) {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphi : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2) (w u : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ u * Real.exp (eps * phi (w - u)) ≤
      Real.exp (4 * |eps| * C * (1 + ‖w‖ ^ 2)) * gaussianKernel (Real.sqrt 2 * σ) u := by
  rw [gaussianKernel_def, gaussianKernel_def, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have harg := (le_abs_self (eps * phi (w - u))).trans
    (abs_eps_mul_phi_sub_le (eps := eps) hC hphi w u)
  have hquad : 4 * |eps| * C * ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 / (4 * σ ^ 2) :=
    (mul_le_mul_of_nonneg_right heps (sq_nonneg ‖u‖)).trans_eq (by ring)
  have hgauss : -‖u‖ ^ 2 / (2 * σ ^ 2) + ‖u‖ ^ 2 / (4 * σ ^ 2) =
      -‖u‖ ^ 2 / (2 * (Real.sqrt 2 * σ) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; have hσne : σ ≠ 0 := hσ.ne'; field_simp; ring
  linarith

private lemma integrable_gaussianKernel_mul_exp_quad {d : ℕ} {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi_cont : Continuous phi)
    (hphi : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2) {eps : ℝ}
    (heps : 4 * |eps| * C ≤ 1 / (4 * σ ^ 2)) (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      gaussianKernel σ u * Real.exp (eps * phi (w - u)) * ‖u‖ ^ k) volume :=
  ((integrable_gaussianKernel_mul_norm_pow d (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ)
    k).const_mul (Real.exp (4 * |eps| * C * (1 + ‖w‖ ^ 2)))).mono'
    ((((continuous_gaussianKernel σ).mul (Real.continuous_exp.comp (continuous_const.mul
      (hphi_cont.comp (by fun_prop))))).mul (continuous_norm.pow k)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussianKernel_pos σ u),
        abs_of_pos (Real.exp_pos _), abs_pow, abs_norm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (gaussianKernel_mul_exp_quad_le hσ hC heps hphi w u)
        (pow_nonneg (norm_nonneg u) k))

/-- Directional derivative bound along coordinate basis vectors under linear gradient growth. -/
lemma abs_fderiv_single_le {d : ℕ} {C : ℝ} {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ phi y‖ ≤ C * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 phi y‖ ≤ C)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |fderiv ℝ phi y (EuclideanSpace.single i 1)| ≤ C * (1 + ‖y‖) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb y).1) (by positivity)
  exact (ContinuousLinearMap.le_opNorm (fderiv ℝ phi y) (EuclideanSpace.single i 1)).trans
    ((mul_le_mul (hb y).2.1 (norm_single_one_le i) (norm_nonneg _) (by positivity)).trans_eq
      (by ring))

private lemma abs_fderiv2_single_le {d : ℕ} {C : ℝ} {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : ContDiff ℝ 2 phi) (hb : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ phi y‖ ≤ C * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 phi y‖ ≤ C)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |fderiv ℝ (fun z ↦ fderiv ℝ phi z (EuclideanSpace.single i 1)) y
      (EuclideanSpace.single i 1)| ≤ C := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb y).1) (by positivity)
  have hdiff1 := (hs.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by simp)
  have hcomp : HasFDerivAt (fun z ↦ fderiv ℝ phi z (EuclideanSpace.single i 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
        (fderiv ℝ (fderiv ℝ phi) y)) y :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt
      (x := fderiv ℝ phi y)).comp y (hdiff1 y).hasFDerivAt
  have hop : |fderiv ℝ (fun z ↦ fderiv ℝ phi z (EuclideanSpace.single i 1)) y
      (EuclideanSpace.single i 1)| ≤ ‖iteratedFDeriv ℝ 2 phi y‖ *
        ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := by
    rw [← Real.norm_eq_abs, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, show fderiv ℝ (fderiv ℝ phi) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) = iteratedFDeriv ℝ 2 phi y
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] from by
        simpa using (iteratedFDeriv_two_apply phi y
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]).symm]
    simpa [Fin.prod_univ_two, mul_assoc] using ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 2 phi y) ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]
  have h1 : ‖iteratedFDeriv ℝ 2 phi y‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ C :=
    (mul_le_mul (hb y).2.2 (norm_single_one_le i) (norm_nonneg _) hC).trans_eq (mul_one C)
  exact hop.trans ((mul_le_mul h1 (norm_single_one_le i) (norm_nonneg _) hC).trans_eq (mul_one C))

/-- Gaussian integration-by-parts identity against coordinate multiplication:
`∫ K_σ(u) u_i h(u) du = σ^2 ∫ K_σ(u) ∂_i h(u) du`. -/
lemma integral_gaussianKernel_mul_coord_mul {d : ℕ} {σ M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (i : Fin d) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 1 h)
    (hbdd : ∀ u, |h u| ≤ M * (1 + ‖u‖ ^ 3) ∧
      |fderiv ℝ h u (EuclideanSpace.single i 1)| ≤ M * (1 + ‖u‖ ^ 3)) :
    ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * u i * h u =
      σ ^ 2 * ∫ u : EuclideanSpace ℝ (Fin d),
        gaussianKernel σ u * fderiv ℝ h u (EuclideanSpace.single i 1) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hd : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    let e_i : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i 1
    have hKcont := continuous_gaussianKernel (d := n + 1) σ
    have hdhcont := ((hh.fderiv_right
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).clm_apply (continuous_const (y := e_i))
    have hdom := (((integrable_gaussianKernel (n + 1) hσ).add
      ((integrable_gaussianKernel_mul_norm_sq hσ).const_mul 2)).add
      (integrable_gaussianKernel_mul_norm_pow4 hd hσ)).const_mul M
    have hint_lhs : Integrable (fun u ↦ gaussianKernel σ u * u i * h u) volume :=
      hdom.mono' (((hKcont.mul (by fun_prop)).mul hh.continuous).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussianKernel_pos σ u), mul_assoc]
          have h2 : ‖u‖ * (1 + ‖u‖ ^ 3) ≤ 1 + 2 * ‖u‖ ^ 2 + ‖u‖ ^ 4 := by
            nlinarith [sq_nonneg (‖u‖ - 1), sq_nonneg ‖u‖]
          have h3 := (mul_le_mul (abs_coord_le_norm u i) (hbdd u).1 (abs_nonneg _)
            (norm_nonneg u)).trans ((mul_le_mul_of_nonneg_left h2 hM).trans_eq' (by ring))
          exact (mul_le_mul_of_nonneg_left h3 (gaussianKernel_pos σ u).le).trans_eq
            (by dsimp only [Pi.add_apply]; ring))
    have hint_rhs : Integrable (fun u ↦ gaussianKernel σ u * fderiv ℝ h u e_i) volume :=
      hdom.mono' ((hKcont.mul hdhcont).aestronglyMeasurable) (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos σ u)]
        have h2 : 1 + ‖u‖ ^ 3 ≤ 1 + 2 * ‖u‖ ^ 2 + ‖u‖ ^ 4 := by
          nlinarith [sq_nonneg (‖u‖ * (‖u‖ - 1)), sq_nonneg ‖u‖]
        exact (mul_le_mul_of_nonneg_left ((hbdd u).2.trans (mul_le_mul_of_nonneg_left h2 hM))
          (gaussianKernel_pos σ u).le).trans_eq (by dsimp only [Pi.add_apply]; ring))
    let mp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have hemb := (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ ℝ) i).symm.measurableEmbedding
    have hsplit_int : ∀ (G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), Integrable G volume →
        ∫ u, G u = ∫ y : Fin n → ℝ, ∫ t : ℝ, G (WithLp.toLp 2 (Fin.insertNth i t y)) := by
      intro G hG; rw [integral_euclidean_eq_pi G, ← mp.integral_comp']
      have hGpi := ((PiLp.volume_preserving_toLp (Fin (n + 1))).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding (g := G)).mpr hG
      have hprod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ G (WithLp.toLp 2
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm p))) volume :=
        (mp.integrable_comp_emb hemb (g := fun x ↦ G (WithLp.toLp 2 x))).mpr hGpi
      simpa [mp, Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Measure.volume_eq_prod] using MeasureTheory.integral_prod_symm
          (fun p : ℝ × (Fin n → ℝ) ↦ G (WithLp.toLp 2 (Fin.insertNth i p.1 p.2)))
          (by simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Measure.volume_eq_prod] using hprod)
    rw [hsplit_int _ hint_lhs, hsplit_int _ hint_rhs, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ WithLp.toLp 2 (Fin.insertNth i t y)
    let cy : ℝ := ∑ k : Fin n, y k ^ 2; let Cy : ℝ := Real.exp (-cy / (2 * σ ^ 2))
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • e_i := fun t ↦ by
      ext k; simp only [γ, e_i, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, smul_eq_mul]
      by_cases hki : k = i
      · subst hki; simp [Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simp [Fin.insertNth_apply_succAbove, hki]
    have hγ_norm : ∀ t : ℝ, ‖γ t‖ ^ 2 = t ^ 2 + cy := fun t ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, γ]
      rw [Fin.sum_univ_succAbove _ i]; simp [Fin.insertNth_apply_same, cy]
    have hγ_gauss : ∀ t : ℝ, gaussianKernel σ (γ t) = Cy * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
      fun t ↦ by rw [gaussianKernel_def, hγ_norm t]; simp only [Cy, ← Real.exp_add]; congr 1; ring
    let K1 : ℝ := 4 * M * (1 + σ ^ 2) * (1 + cy) ^ 2 * Cy
    have h1d_dom : Integrable (fun t : ℝ ↦
        K1 * ((1 + t ^ 2 + t ^ 4) * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) volume :=
      (((integrable_pow_mul_gauss_1d hσ 0).add (integrable_pow_mul_gauss_1d hσ 2)).add
        (integrable_pow_mul_gauss_1d hσ 4)).const_mul K1 |>.congr
        (Filter.Eventually.of_forall fun t ↦ by dsimp [Pi.add_apply]; ring)
    have hcy_nn : 0 ≤ cy := Finset.sum_nonneg fun k _ ↦ sq_nonneg (y k)
    have hCy_pos : 0 < Cy := Real.exp_pos _
    have hγ_c : ∀ t : ℝ, 1 + ‖γ t‖ ^ 3 ≤ 4 * (1 + cy) ^ 2 * (1 + t ^ 2 + t ^ 4) ∧
        |t| * (1 + ‖γ t‖ ^ 3) ≤ 4 * (1 + cy) ^ 2 * (1 + t ^ 2 + t ^ 4) := fun t ↦ by
      have hn3 := pow_le_one_add_pow (norm_nonneg (γ t)) (by decide : 3 ≤ 4)
      have hn4 : ‖γ t‖ ^ 4 = (t ^ 2 + cy) ^ 2 := by
        rw [show ‖γ t‖ ^ 4 = (‖γ t‖ ^ 2) ^ 2 by ring, hγ_norm t]
      have hsq : (t ^ 2 + cy) ^ 2 ≤ 2 * (1 + cy) ^ 2 * (1 + t ^ 4) := by
        have h1 : (t ^ 2 + cy) ^ 2 ≤ 2 * t ^ 4 + 2 * cy ^ 2 := by nlinarith [sq_nonneg (t ^ 2 - cy)]
        have h2 : t ^ 4 ≤ (1 + cy) ^ 2 * t ^ 4 :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
        nlinarith [show cy ^ 2 ≤ (1 + cy) ^ 2 by nlinarith]
      have ht_le : |t| ≤ ‖γ t‖ := by
        have hs : |t| ^ 2 ≤ ‖γ t‖ ^ 2 := by rw [sq_abs, hγ_norm t]; linarith
        nlinarith [abs_nonneg t, norm_nonneg (γ t)]
      have h3 : |t| * ‖γ t‖ ^ 3 ≤ ‖γ t‖ ^ 4 :=
        (mul_le_mul_of_nonneg_right ht_le (pow_nonneg (norm_nonneg _) 3)).trans_eq (by ring)
      have ht1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
      have ha : 1 + t ^ 2 ≤ (1 + cy) ^ 2 * (1 + t ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by nlinarith)
      have h0 : 0 ≤ (1 + cy) ^ 2 * t ^ 2 := by positivity
      exact ⟨by nlinarith [sq_nonneg cy], by nlinarith [sq_nonneg (1 + cy), sq_nonneg t]⟩
    have hγ_cont : Continuous γ :=
      PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ) |>.comp (by fun_prop)
    have h1d_sig : ∀ {a c t : ℝ}, 0 ≤ a → 0 ≤ c → c ≤ 1 + σ ^ 2 →
        a ≤ 4 * M * (1 + cy) ^ 2 * (1 + t ^ 2 + t ^ 4) →
        a * (c * (Cy * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) ≤
          K1 * ((1 + t ^ 2 + t ^ 4) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :=
      fun {_ c t} _ hc0 hc h1 ↦ by
        rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right (mul_le_mul h1 hc hc0 (by positivity))
          (by positivity : 0 ≤ Cy * Real.exp (-t ^ 2 / (2 * σ ^ 2)))).trans_eq
          (by dsimp only [K1]; ring)
    have hneg_dom : ∀ (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), Continuous f →
        (∀ t, |f (γ t)| ≤ M * (1 + ‖γ t‖ ^ 3)) →
        Integrable (fun t ↦ f (γ t) * (-σ ^ 2 * gaussianKernel σ (γ t))) volume :=
      fun f hf hfb ↦ h1d_dom.mono' (((hf.comp hγ_cont).mul ((continuous_const (y := -σ ^ 2)).mul
        (hKcont.comp hγ_cont))).aestronglyMeasurable) (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hσ),
          abs_of_pos (gaussianKernel_pos σ (γ t)), hγ_gauss t]
        exact h1d_sig (abs_nonneg _) (sq_nonneg σ) (by linarith) ((hfb t).trans
          ((mul_le_mul_of_nonneg_left (hγ_c t).1 hM).trans_eq (by ring))))
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun t ↦ h (γ t)) (u' := fun t ↦ fderiv ℝ h (γ t) e_i)
      (v := fun t ↦ -σ ^ 2 * gaussianKernel σ (γ t)) (v' := fun t ↦ t * gaussianKernel σ (γ t))
      (fun t _ ↦ (hh.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (by
        simpa [← hγ_eq] using ((hasDerivAt_id t).smul_const e_i).const_add (γ 0)))
      (fun t _ ↦ by
        convert (hasDerivAt_neg_gauss_1d hσ t).mul_const Cy using 1
        all_goals try ext s
        all_goals simp [hγ_gauss, mul_comm, mul_assoc])
      (h1d_dom.mono' (((hh.continuous.comp hγ_cont).mul (continuous_id.mul
        (hKcont.comp hγ_cont)) : Continuous fun t ↦
          h (γ t) * (t * gaussianKernel σ (γ t))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ↦ by
          dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (gaussianKernel_pos σ (γ t)), hγ_gauss t]
          have h1 : |h (γ t)| * |t| ≤ 4 * M * (1 + cy) ^ 2 * (1 + t ^ 2 + t ^ 4) :=
            ((mul_le_mul_of_nonneg_right (hbdd (γ t)).1 (abs_nonneg t)).trans_eq (by ring)).trans
              ((mul_le_mul_of_nonneg_left (hγ_c t).2 hM).trans_eq (by ring))
          simpa [mul_assoc] using h1d_sig (mul_nonneg (abs_nonneg _) (abs_nonneg t)) zero_le_one
            (by nlinarith [sq_nonneg σ]) h1))
      (hneg_dom (fun u ↦ fderiv ℝ h u e_i) hdhcont (fun t ↦ (hbdd (γ t)).2))
      (hneg_dom h hh.continuous (fun t ↦ (hbdd (γ t)).1))
    rw [show (∫ t : ℝ, gaussianKernel σ (γ t) * (γ t) i * h (γ t)) =
        ∫ t : ℝ, h (γ t) * (t * gaussianKernel σ (γ t)) from integral_congr_ae
      (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [show (γ t) i = t by simp [γ]]; ring),
      hibp, ← integral_neg, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)

private lemma integral_gaussianKernel_mul_coord_fderiv_sub {d : ℕ} {σ C : ℝ} (hσ : 0 < σ)
    (hC : 0 ≤ C) {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi : ContDiff ℝ 2 phi)
    (hb : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ phi y‖ ≤ C * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 phi y‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    ∫ u, gaussianKernel σ u * u i * fderiv ℝ phi (x - t • u) (EuclideanSpace.single i 1) =
      -t * σ ^ 2 * ∫ u, gaussianKernel σ u *
        fderiv ℝ (fun z ↦ fderiv ℝ phi z (EuclideanSpace.single i 1)) (x - t • u)
          (EuclideanSpace.single i 1) := by
  let e_i := EuclideanSpace.single i (1 : ℝ)
  have hdiff1_phi := hphi.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  let hi : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ fderiv ℝ phi (x - t • u) e_i
  have hhi_smooth : ContDiff ℝ 1 hi :=
    (hdiff1_phi.comp (contDiff_const.sub (contDiff_id.const_smul t))).clm_apply contDiff_const
  have hhi_fderiv : ∀ u, fderiv ℝ hi u e_i =
      -t * fderiv ℝ (fun z ↦ fderiv ℝ phi z e_i) (x - t • u) e_i := fun u ↦ by
    have hdiff1 := (hdiff1_phi.differentiable (by simp)).clm_apply (differentiable_const e_i)
    have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ x - t • w)
        (-(t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) u := by
      simpa using ((hasFDerivAt_id u).const_smul t).const_sub x
    have hcomp := (hdiff1 (x - t • u)).hasFDerivAt.comp u hsub
    change HasFDerivAt hi _ u at hcomp; rw [hcomp.fderiv]; simp [smul_eq_mul]
  have ht2 : 1 + |t| ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  have hibp := integral_gaussianKernel_mul_coord_mul hσ
    (by positivity : 0 ≤ 2 * C * (1 + ‖x‖) * (1 + |t|) ^ 2) i hhi_smooth (fun u ↦ ⟨by
      have h1 := (abs_fderiv_single_le hb (x - t • u) i).trans
        (mul_le_mul_of_nonneg_left (one_add_norm_sub_smul_le x u t) hC)
      have h4 := pow_le_one_add_pow (norm_nonneg u) (by decide : 1 ≤ 3); simp only [pow_one] at h4
      have hu : 1 + ‖u‖ ≤ 2 * (1 + ‖u‖ ^ 3) := by linarith [pow_nonneg (norm_nonneg u) 3]
      have h2 := (mul_le_mul (mul_le_mul_of_nonneg_left ht2 (by positivity)) hu
        (by positivity) (by positivity)).trans_eq (by ring :
          (1 + ‖x‖) * (1 + |t|) ^ 2 * (2 * (1 + ‖u‖ ^ 3)) =
            2 * (1 + ‖x‖) * (1 + |t|) ^ 2 * (1 + ‖u‖ ^ 3))
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hC).trans_eq (by ring)), by
      rw [hhi_fderiv u, abs_mul, abs_neg]
      have h2 : |t| ≤ 2 * (1 + ‖x‖) * (1 + |t|) ^ 2 * (1 + ‖u‖ ^ 3) := by
        calc |t| = 1 * 1 * |t| * 1 := by ring
          _ ≤ 2 * (1 + ‖x‖) * (1 + |t|) ^ 2 * (1 + ‖u‖ ^ 3) := by
            have ht_le : |t| ≤ (1 + |t|) ^ 2 := (le_add_of_nonneg_left zero_le_one).trans ht2
            gcongr <;> linarith [norm_nonneg x, pow_nonneg (norm_nonneg u) 3]
      exact (mul_le_mul_of_nonneg_left (abs_fderiv2_single_le hphi hb (x - t • u) i)
        (abs_nonneg t)).trans ((mul_le_mul_of_nonneg_right h2 hC).trans_eq (by ring))⟩)
  have hint_eq : (∫ u, gaussianKernel σ u * fderiv ℝ hi u e_i) = -t * ∫ u, gaussianKernel σ u *
      fderiv ℝ (fun z ↦ fderiv ℝ phi z (EuclideanSpace.single i 1)) (x - t • u)
        (EuclideanSpace.single i 1) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      change gaussianKernel σ u * fderiv ℝ hi u e_i = _; rw [hhi_fderiv u]; ring)
  rw [hibp, hint_eq]; ring

private lemma sum_integral_gaussianKernel_mul_fderiv2_zero {d : ℕ} {σ C : ℝ} (hσ : 0 < σ)
    {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi : ContDiff ℝ 2 phi)
    (hb : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ phi y‖ ≤ C * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 phi y‖ ≤ C)
    (hharm : ∀ y, spatialLaplacian phi y = 0) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (∑ i : Fin d, ∫ u, gaussianKernel σ u * fderiv ℝ
      (fun z ↦ fderiv ℝ phi z (EuclideanSpace.single i 1)) (x - t • u)
        (EuclideanSpace.single i 1)) = 0 := by
  have hdiff := hphi.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hint_li : ∀ i : Fin d, Integrable (fun u ↦ gaussianKernel σ u * fderiv ℝ
      (fun z ↦ fderiv ℝ phi z (EuclideanSpace.single i 1)) (x - t • u)
        (EuclideanSpace.single i 1)) volume := fun i ↦
    ((integrable_gaussianKernel d hσ).const_mul C).mono'
      (((continuous_gaussianKernel σ).mul ((((hdiff.clm_apply (contDiff_const
        (c := EuclideanSpace.single i (1 : ℝ)))).fderiv_right
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.comp (by fun_prop)).clm_apply
        continuous_const)).aestronglyMeasurable) (Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos σ u), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_fderiv2_single_le hphi hb (x - t • u) i)
        (gaussianKernel_pos σ u).le)
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_li i,
    show (fun u ↦ ∑ i : Fin d, gaussianKernel σ u * fderiv ℝ (fun z ↦ fderiv ℝ phi z
      (EuclideanSpace.single i 1)) (x - t • u) (EuclideanSpace.single i 1)) = fun _ ↦ 0 from
    funext fun u ↦ by rw [← Finset.mul_sum, ← spatialLaplacian_def, hharm (x - t • u), mul_zero],
    integral_zero]

/-- Integrability of `u ↦ K_σ(u) φ(x - u)` under quadratic growth of `φ`. -/
lemma integrable_gaussianKernel_mul_phi_sub {d : ℕ} {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi_cont : Continuous phi)
    (hphi_bdd : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ u * phi (x - u)) volume :=
  integrable_gauss_poly (4 * C * (1 + ‖x‖ ^ 2)) hσ 0 2
    (hphi_cont.comp (by fun_prop)).aestronglyMeasurable
    fun u ↦ by simpa only [pow_zero] using abs_phi_sub_le hC hphi_bdd x u

private lemma integrable_gaussianKernel_mul_coord_fderiv_sub {d : ℕ} {σ C : ℝ} (hσ : 0 < σ)
    (hC : 0 ≤ C) {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi : ContDiff ℝ 2 phi)
    (hb : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ phi y‖ ≤ C * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 phi y‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      gaussianKernel σ u * u i * fderiv ℝ phi (x - t • u) (EuclideanSpace.single i 1)) volume := by
  have h1 : (fun u : EuclideanSpace ℝ (Fin d) ↦
      gaussianKernel σ u * u i * fderiv ℝ phi (x - t • u) (EuclideanSpace.single i 1)) =
      fun u ↦ gaussianKernel σ u * (u i * fderiv ℝ phi (x - t • u) (EuclideanSpace.single i 1)) :=
    funext fun u ↦ mul_assoc _ _ _
  rw [h1]
  exact integrable_gauss_poly (C * (1 + ‖x‖) * (1 + |t|)) hσ 1 2
    ((by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u i).mul
      (((hphi.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.comp
        (by fun_prop)).clm_apply continuous_const)).aestronglyMeasurable
    fun u ↦ by
      rw [abs_mul, pow_one]
      exact (mul_le_mul (abs_coord_le_norm u i) ((abs_fderiv_single_le hb (x - t • u) i).trans
        (mul_le_mul_of_nonneg_left (one_add_norm_sub_smul_le x u t) hC)) (abs_nonneg _)
        (norm_nonneg u)).trans_eq (by ring)

/-- Mean-value property of harmonic functions with quadratic growth against the isotropic
Gaussian kernel: `∫ K_σ(u) ψ(x - u) du = (∫ K_σ(u) du) ψ(x)`. -/
theorem gaussian_harmonic_mean_value {d : ℕ} {σ C : ℝ} (hσ : 0 < σ)
    {psi : EuclideanSpace ℝ (Fin d) → ℝ} (hpsi : ContDiff ℝ 2 psi)
    (hbdd : ∀ y, ‖psi y‖ ≤ C * (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ psi y‖ ≤ C * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 psi y‖ ≤ C)
    (hharm : ∀ y, spatialLaplacian psi y = 0) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * psi (x - u) =
      (∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u) * psi x := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hbdd x).1) (by positivity)
  have hKcont := continuous_gaussianKernel (d := d) σ
  have hdiff_psi := hpsi.differentiable (by norm_num)
  have hdiff1_psi := hpsi.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  let F : ℝ → ℝ := fun t ↦ ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * psi (x - t • u)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F
      (-∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * fderiv ℝ psi (x - t • u) u) t := by
    intro t; let M0 : ℝ := C * (1 + ‖x‖) ^ 2 * (1 + |t|) ^ 2
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s (u : EuclideanSpace ℝ (Fin d)) ↦ gaussianKernel σ u * psi (x - s • u))
      (F' := fun s u ↦ -(gaussianKernel σ u * fderiv ℝ psi (x - s • u) u))
      (Metric.ball_mem_nhds t zero_lt_one)
      (Filter.Eventually.of_forall fun s ↦
        (hKcont.mul (hpsi.continuous.comp (by fun_prop))).aestronglyMeasurable)
      ((((integrable_gaussianKernel d hσ).add ((integrable_gaussianKernel_mul_norm hσ).const_mul
        2)).add (integrable_gaussianKernel_mul_norm_sq hσ)).const_mul M0 |>.mono'
        (hKcont.mul (hpsi.continuous.comp (by fun_prop))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos σ u)]
          have hp : (1 + ‖x - t • u‖) ^ 2 ≤ (1 + ‖x‖) ^ 2 * (1 + |t|) ^ 2 * (1 + ‖u‖) ^ 2 :=
            (pow_le_pow_left₀ (by positivity) (one_add_norm_sub_smul_le x u t) 2).trans_eq (by ring)
          have h3 : |psi (x - t • u)| ≤ M0 * (1 + 2 * ‖u‖ + ‖u‖ ^ 2) := by
            rw [← Real.norm_eq_abs]; exact (hbdd _).1.trans
              ((mul_le_mul_of_nonneg_left hp hC).trans_eq (by dsimp [M0]; ring))
          exact (mul_le_mul_of_nonneg_left h3 (gaussianKernel_pos σ u).le).trans_eq
            (by dsimp only [Pi.add_apply]; ring)))
      ((hKcont.mul ((hdiff1_psi.continuous.comp (by fun_prop)).clm_apply
        continuous_id)).neg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u s hs ↦ by
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (gaussianKernel_pos σ u)]
        have hs_le : |s| ≤ |t| + 1 := by
          have := Metric.mem_ball.mp hs; rw [Real.dist_eq] at this
          linarith [abs_sub_abs_le_abs_sub s t]
        have h1 : 1 + ‖x - s • u‖ ≤ (1 + ‖x‖) * (1 + (|t| + 1)) * (1 + ‖u‖) :=
          (one_add_norm_sub_smul_le x u s).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity))
        have hle : |fderiv ℝ psi (x - s • u) u| ≤
            C * (1 + ‖x‖) * (1 + (|t| + 1)) * (‖u‖ + ‖u‖ ^ 2) :=
          (ContinuousLinearMap.le_opNorm (fderiv ℝ psi (x - s • u)) u).trans
            ((mul_le_mul_of_nonneg_right ((hbdd (x - s • u)).2.1.trans
              (mul_le_mul_of_nonneg_left h1 hC)) (norm_nonneg u)).trans_eq (by ring))
        exact (mul_le_mul_of_nonneg_left hle (gaussianKernel_pos σ u).le).trans_eq
          (by dsimp only [Pi.add_apply]; ring))
      (((integrable_gaussianKernel_mul_norm hσ).add
        (integrable_gaussianKernel_mul_norm_sq hσ)).const_mul (C * (1 + ‖x‖) * (1 + (|t| + 1))))
      (Filter.Eventually.of_forall fun u s _ ↦ by
        have hsub : HasDerivAt (fun r : ℝ ↦ x - r • u) (-u) s := by
          simpa using ((hasDerivAt_id s).smul_const u).const_sub x
        have hcomp : HasDerivAt (fun r : ℝ ↦ psi (x - r • u)) (fderiv ℝ psi (x - s • u) (-u)) s :=
          (hdiff_psi (x - s • u)).hasFDerivAt.comp_hasDerivAt s hsub
        convert hcomp.const_mul (gaussianKernel σ u) using 1; rw [map_neg]; ring)
    convert hdom.2 using 1; rw [integral_neg]
  have hF_zero : ∀ t : ℝ, deriv F t = 0 := by
    intro t; rw [(hF_deriv t).deriv]
    have hdecomp : ∀ u : EuclideanSpace ℝ (Fin d),
        gaussianKernel σ u * fderiv ℝ psi (x - t • u) u = ∑ i : Fin d,
          gaussianKernel σ u * u i * fderiv ℝ psi (x - t • u) (EuclideanSpace.single i 1) :=
      fun u ↦ by
        have hu_eq : u = ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) := by
          ext k; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
        conv_lhs => arg 2; arg 2; rw [hu_eq]
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; ring
    rw [show (∫ u, gaussianKernel σ u * fderiv ℝ psi (x - t • u) u) = ∑ i : Fin d, ∫ u,
        gaussianKernel σ u * u i * fderiv ℝ psi (x - t • u) (EuclideanSpace.single i 1) by
      simp_rw [hdecomp]
      exact integral_finsetSum Finset.univ fun i _ ↦
        integrable_gaussianKernel_mul_coord_fderiv_sub hσ hC hpsi hbdd x t i]
    simp_rw [integral_gaussianKernel_mul_coord_fderiv_sub hσ hC hpsi hbdd x t, ← Finset.mul_sum,
      sum_integral_gaussianKernel_mul_fderiv2_zero hσ hpsi hbdd hharm x t, mul_zero, neg_zero]
  simpa [F, integral_mul_const] using
    is_const_of_deriv_eq_zero (fun t ↦ (hF_deriv t).differentiableAt) hF_zero 1 0

/-- Second-moment identity for harmonic functions with quadratic growth against the isotropic
Gaussian kernel: `∫ K_σ(u) ‖u‖^2 φ(x - u) du = d σ^2 (∫ K_σ(u) du) φ(x)`. -/
theorem gaussian_harmonic_sq_moment {d : ℕ} {σ C : ℝ} (hσ : 0 < σ)
    {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi_smooth : ContDiff ℝ 2 phi)
    (hphi_bdd : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ phi y‖ ≤ C * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 phi y‖ ≤ C)
    (hphi_harm : ∀ y, spatialLaplacian phi y = 0) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * ‖u‖ ^ 2 * phi (x - u) =
      (d : ℝ) * σ ^ 2 * ((∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u) * phi x) := by
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hphi_bdd x).1) (by positivity)
  have hKcont := continuous_gaussianKernel (d := d) σ
  have hdiff_phi := hphi_smooth.differentiable (by norm_num)
  have hm0 := gaussian_harmonic_mean_value hσ hphi_smooth hphi_bdd hphi_harm x
  have hcoord : ∀ i : Fin d,
      ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * u i ^ 2 * phi (x - u) =
        σ ^ 2 * ((∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u) * phi x) -
        σ ^ 2 * ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * u i *
          fderiv ℝ phi (x - u) (EuclideanSpace.single i 1) := by
    intro i; let e_i := EuclideanSpace.single i (1 : ℝ)
    let hi : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ u i * phi (x - u)
    have hhi_smooth : ContDiff ℝ 1 hi :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.mul
        ((hphi_smooth.of_le (by norm_num)).comp (contDiff_const.sub contDiff_id))
    have hhi_fderiv : ∀ u, fderiv ℝ hi u e_i = phi (x - u) - u i * fderiv ℝ phi (x - u) e_i :=
      fun u ↦ by
        have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ x - w)
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) u := by
          simpa using (hasFDerivAt_id u).const_sub x
        have hprod := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.mul
          ((hdiff_phi (x - u)).hasFDerivAt.comp u hsub)
        change HasFDerivAt hi _ u at hprod
        rw [hprod.fderiv]; simp [e_i, EuclideanSpace.single, sub_eq_add_neg]; ring
    have hibp := integral_gaussianKernel_mul_coord_mul hσ
      (by positivity : 0 ≤ 10 * C * (1 + ‖x‖) ^ 2) i hhi_smooth (fun u ↦ ⟨by
      dsimp [hi]; rw [abs_mul]
      have hu1 := pow_le_one_add_pow (norm_nonneg u) (by decide : 1 ≤ 3)
      have h4 : ‖u‖ * (4 * (1 + ‖x‖ ^ 2) + 4 * ‖u‖ ^ 2) ≤ 10 * (1 + ‖x‖) ^ 2 * (1 + ‖u‖ ^ 3) := by
        have hx1 : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
        nlinarith [norm_nonneg u, pow_nonneg (norm_nonneg u) 3]
      exact (mul_le_mul (abs_coord_le_norm u i) ((hphi_bdd (x - u)).1.trans
        (mul_le_mul_of_nonneg_left (norm_sub_sq_le x u) hC)) (abs_nonneg _) (norm_nonneg u)).trans
        (by rw [mul_left_comm]; exact (mul_le_mul_of_nonneg_left h4 hC).trans_eq (by ring)), by
      rw [hhi_fderiv u]
      have hprod1 : |u i| * |fderiv ℝ phi (x - u) e_i| ≤ C * (1 + ‖x‖) * (‖u‖ + ‖u‖ ^ 2) :=
        (mul_le_mul (abs_coord_le_norm u i) ((abs_fderiv_single_le hphi_bdd (x - u) i).trans
          (mul_le_mul_of_nonneg_left (one_add_norm_sub_le x u) hC)) (abs_nonneg _)
          (norm_nonneg u)).trans_eq (by ring)
      have hphi_abs := abs_phi_sub_le hC (fun y ↦ (hphi_bdd y).1) x u
      have hu1 := pow_le_one_add_pow (norm_nonneg u) (by decide : 1 ≤ 3)
      have hu2 := pow_le_one_add_pow (norm_nonneg u) (by decide : 2 ≤ 3)
      have h4 : 4 * (1 + ‖x‖ ^ 2) * (1 + ‖u‖ ^ 2) + (1 + ‖x‖) * (‖u‖ + ‖u‖ ^ 2) ≤
          10 * (1 + ‖x‖) ^ 2 * (1 + ‖u‖ ^ 3) := by
        have hx1 : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
        have hx2 : 1 + ‖x‖ ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
        have h0 : 0 ≤ (1 + ‖x‖) ^ 2 * (‖u‖ + ‖u‖ ^ 2) := by positivity
        nlinarith [sq_nonneg ‖u‖, pow_nonneg (norm_nonneg u) 3]
      exact ((abs_sub _ _).trans_eq (by rw [abs_mul])).trans ((add_le_add hphi_abs hprod1).trans
        (by nlinarith))⟩)
    have hlhs : (∫ u, gaussianKernel σ u * u i * hi u) =
        ∫ u, gaussianKernel σ u * u i ^ 2 * phi (x - u) :=
      integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by dsimp [hi]; ring)
    have hint_a := integrable_gaussianKernel_mul_phi_sub hσ hC hphi_smooth.continuous
      (fun y ↦ (hphi_bdd y).1) x
    have hint_b : Integrable (fun u ↦ gaussianKernel σ u * (u i * fderiv ℝ phi (x - u) e_i))
        volume := by
      simpa [mul_assoc, e_i] using
        integrable_gaussianKernel_mul_coord_fderiv_sub hσ hC hphi_smooth hphi_bdd x 1 i
    have hrhs : (∫ u, gaussianKernel σ u * fderiv ℝ hi u e_i) =
        (∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u) * phi x -
          ∫ u, gaussianKernel σ u * u i * fderiv ℝ phi (x - u) e_i := by
      rw [show (fun u ↦ gaussianKernel σ u * fderiv ℝ hi u e_i) = fun u ↦
          gaussianKernel σ u * phi (x - u) - gaussianKernel σ u * (u i * fderiv ℝ phi (x - u) e_i)
        from funext fun u ↦ by rw [hhi_fderiv u]; ring, integral_sub hint_a hint_b, hm0]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring)
    rw [← hlhs, hibp, hrhs]; ring
  have hsum_nn : ∀ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * ‖u‖ ^ 2 * phi (x - u) =
      ∑ i : Fin d, gaussianKernel σ u * u i ^ 2 * phi (x - u) := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hint_sq_i : ∀ i : Fin d, Integrable (fun u ↦ gaussianKernel σ u * u i ^ 2 * phi (x - u))
      volume := fun i ↦ by
    rw [show (fun u : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ u * u i ^ 2 * phi (x - u)) =
        fun u ↦ gaussianKernel σ u * (u i ^ 2 * phi (x - u)) from funext fun u ↦ mul_assoc _ _ _]
    exact integrable_gauss_poly (4 * C * (1 + ‖x‖ ^ 2)) hσ 2 4
      (((by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ u i ^ 2).mul
        (hphi_smooth.continuous.comp (by fun_prop))).aestronglyMeasurable)
      fun u ↦ by
        rw [abs_mul, abs_sq]
        have hsq : u i ^ 2 ≤ ‖u‖ ^ 2 := by
          have := abs_coord_le_norm u i; nlinarith [abs_nonneg (u i), norm_nonneg u, sq_abs (u i)]
        have h4 : u i ^ 2 * (4 * C * (1 + ‖x‖ ^ 2) * (1 + ‖u‖ ^ 2)) ≤
            4 * C * (1 + ‖x‖ ^ 2) * (‖u‖ ^ 2 + ‖u‖ ^ 4) :=
          (mul_le_mul_of_nonneg_right hsq (by positivity)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left (abs_phi_sub_le hC (fun y ↦ (hphi_bdd y).1) x u)
          (sq_nonneg _)).trans h4
  have hgrad_sum_zero : ∑ i : Fin d, ∫ u, gaussianKernel σ u * u i *
      fderiv ℝ phi (x - u) (EuclideanSpace.single i 1) = 0 := by
    simp_rw [show ∀ i : Fin d, (∫ u, gaussianKernel σ u * u i *
        fderiv ℝ phi (x - u) (EuclideanSpace.single i 1)) = -(σ ^ 2 * ∫ u, gaussianKernel σ u *
          fderiv ℝ (fun z ↦ fderiv ℝ phi z (EuclideanSpace.single i 1)) (x - u)
            (EuclideanSpace.single i 1)) from fun i ↦ by
      simpa [neg_mul] using
        integral_gaussianKernel_mul_coord_fderiv_sub hσ hC hphi_smooth hphi_bdd x 1 i]
    have hsum0 := sum_integral_gaussianKernel_mul_fderiv2_zero hσ hphi_smooth hphi_bdd hphi_harm x 1
    simp only [one_smul] at hsum0
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hsum0, mul_zero, neg_zero]
  rw [show (∫ u, gaussianKernel σ u * ‖u‖ ^ 2 * phi (x - u)) =
      ∑ i : Fin d, ∫ u, gaussianKernel σ u * u i ^ 2 * phi (x - u) by
    simp_rw [hsum_nn]; exact integral_finsetSum Finset.univ fun i _ ↦ hint_sq_i i]
  simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, hgrad_sum_zero, mul_zero, sub_zero, mul_assoc]

/-- Parametric derivative at `ε = 0` of `∫ exp(ε φ(x - u)) • g(u) du` under quadratic growth
of `φ` and Gaussian-polynomial domination of `g`. -/
lemma hasDerivAt_integral_exp_phi {d : ℕ} {σ C : ℝ} (hσ : 0 < σ)
    {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi_cont : Continuous phi)
    (hphi_bdd : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2) (x : EuclideanSpace ℝ (Fin d))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin d) → E} (hg_meas : AEStronglyMeasurable g volume)
    (k : ℕ) (hg_le : ∀ u, ‖g u‖ ≤ gaussianKernel σ u * ‖u‖ ^ k) :
    HasDerivAt (fun eps : ℝ ↦ ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (eps * phi (x - u)) • g u)
      (∫ u : EuclideanSpace ℝ (Fin d), phi (x - u) • g u) 0 := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hphi_bdd x)) (by positivity)
  have hphi_sub := hphi_cont.comp (continuous_const.sub continuous_id :
    Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ x - u)
  let r : ℝ := 1 / (16 * max C 1 * σ ^ 2)
  have hr_le : 4 * r * C ≤ 1 / (4 * σ ^ 2) := by
    have hCmax := le_max_left C 1; have hmax_pos : 0 < max C 1 := by positivity
    rw [show 4 * r * C = C / (4 * max C 1 * σ ^ 2) by dsimp [r]; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hσ]
  have hσ2 : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun eps u ↦ Real.exp (eps * phi (x - u)) • g u)
    (F' := fun eps u ↦ (phi (x - u) * Real.exp (eps * phi (x - u))) • g u)
    (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < r))
    (Filter.Eventually.of_forall fun eps ↦ ((Real.continuous_exp.comp
      (continuous_const.mul hphi_sub)).aestronglyMeasurable).smul hg_meas)
    (((integrable_gaussianKernel_mul_norm_pow d hσ k).mono' hg_meas
      (Filter.Eventually.of_forall hg_le)).congr (Filter.Eventually.of_forall fun u ↦ by simp))
    ((hphi_sub.mul (Real.continuous_exp.comp
      (continuous_const.mul hphi_sub))).aestronglyMeasurable.smul hg_meas)
    (Filter.Eventually.of_forall fun u eps heps ↦ by
      have heps_r : |eps| ≤ r := by simpa [Real.dist_eq] using (Metric.mem_ball.mp heps).le
      have hkle : gaussianKernel σ u * Real.exp (eps * phi (x - u)) ≤
          Real.exp (4 * r * C * (1 + ‖x‖ ^ 2)) * gaussianKernel (Real.sqrt 2 * σ) u :=
        (gaussianKernel_mul_exp_quad_le hσ hC ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left heps_r zero_le_four) hC).trans hr_le) hphi_bdd x u).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by gcongr)) (gaussianKernel_pos _ _).le)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
      have h1 := (mul_le_mul (mul_le_mul_of_nonneg_right (abs_phi_sub_le hC hphi_bdd x u)
        (Real.exp_pos _).le) (hg_le u) (norm_nonneg _) (by positivity)).trans_eq (by ring :
          _ = 4 * C * (1 + ‖x‖ ^ 2) * (1 + ‖u‖ ^ 2) *
            (gaussianKernel σ u * Real.exp (eps * phi (x - u)) * ‖u‖ ^ k))
      exact h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkle
        (pow_nonneg (norm_nonneg u) k)) (by positivity)).trans_eq
        (by dsimp only [Pi.add_apply]; rw [pow_add]; ring)))
    (((integrable_gaussianKernel_mul_norm_pow d hσ2 k).add (integrable_gaussianKernel_mul_norm_pow d
      hσ2 (k + 2))).const_mul (4 * C * (1 + ‖x‖ ^ 2) * Real.exp (4 * r * C * (1 + ‖x‖ ^ 2))))
    (Filter.Eventually.of_forall fun u eps _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s * phi (x - u)) (phi (x - u)) eps := by
        simpa using (hasDerivAt_id eps).mul_const (phi (x - u))
      exact (by convert hd1.exp using 1; ring : HasDerivAt
        (fun s : ℝ ↦ Real.exp (s * phi (x - u)))
        (phi (x - u) * Real.exp (eps * phi (x - u))) eps).smul_const (g u))
  simpa using hdom.2

private lemma measurable_exp_phi {d : ℕ} (eps : ℝ) {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphi : Continuous phi) :
    Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (Real.exp (eps * phi y))) :=
  (Real.continuous_exp.comp (continuous_const.mul hphi)).measurable.ennreal_ofReal

/-- Change of variables `u = x - y` for integrals against `volume.withDensity (exp(ε φ))`. -/
lemma integral_withDensity_exp_sub {d : ℕ} (eps : ℝ) {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphi_cont : Continuous phi) (x : EuclideanSpace ℝ (Fin d)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : EuclideanSpace ℝ (Fin d) → E) :
    (∫ y, g (x - y) ∂volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (eps * phi y)))) =
      ∫ u, Real.exp (eps * phi (x - u)) • g u := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_exp_phi eps hphi_cont)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simpa [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
    (fun u ↦ Real.exp (eps * phi (x - u)) • g u) volume x

/-- Change of variables `u = x - y` for integrability against `volume.withDensity (exp(ε φ))`. -/
lemma integrable_withDensity_exp_sub {d : ℕ} (eps : ℝ) {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphi_cont : Continuous phi) (x : EuclideanSpace ℝ (Fin d)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : EuclideanSpace ℝ (Fin d) → E) :
    Integrable (fun y ↦ g (x - y))
      (volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (eps * phi y)))) ↔
      Integrable (fun u ↦ Real.exp (eps * phi (x - u)) • g u) volume := by
  rw [integrable_withDensity_iff_integrable_smul' (measurable_exp_phi eps hphi_cont)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_sub_left x
  simpa [Function.comp_def, sub_sub_cancel] using (hmp.integrable_comp_emb
    (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding
    (g := fun u ↦ Real.exp (eps * phi u) • g (x - u))).symm

/-- Integrability of `exp(ε φ(x - u)) • g(u)` for small `ε` under quadratic growth of `φ`. -/
lemma integrable_exp_phi_smul {d : ℕ} {σ C : ℝ} (hσ : 0 < σ)
    {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi_cont : Continuous phi)
    (hphi_bdd : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2) {eps : ℝ}
    (heps : 4 * |eps| * C ≤ 1 / (4 * σ ^ 2)) (x : EuclideanSpace ℝ (Fin d))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin d) → E} (hg_meas : AEStronglyMeasurable g volume)
    (k : ℕ) (hg_le : ∀ u, ‖g u‖ ≤ gaussianKernel σ u * ‖u‖ ^ k) :
    Integrable (fun u ↦ Real.exp (eps * phi (x - u)) • g u) volume := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hphi_bdd x)) (by positivity)
  refine ((integrable_gaussianKernel_mul_exp_quad hσ hC hphi_cont hphi_bdd heps x k).mono'
    (((Real.continuous_exp.comp (continuous_const.mul
      (hphi_cont.comp (by fun_prop)))).aestronglyMeasurable).smul hg_meas)
    (Filter.Eventually.of_forall fun u ↦ ?_))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (hg_le u) (Real.exp_pos _).le).trans_eq (by ring)

/-- Integrability of `y ↦ g(x - y)` against `perturbedMeasure d lam0 eps phi` for small `ε`. -/
lemma integrable_perturbedMeasure_sub {d : ℕ} {lam0 σ C : ℝ} (hσ : 0 < σ)
    {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi_cont : Continuous phi)
    (hphi_bdd : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2) {eps : ℝ}
    (heps : 4 * |eps| * C ≤ 1 / (4 * σ ^ 2)) (x : EuclideanSpace ℝ (Fin d))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin d) → E} (hg_meas : AEStronglyMeasurable g volume)
    (k : ℕ) (hg_le : ∀ u, ‖g u‖ ≤ gaussianKernel σ u * ‖u‖ ^ k) :
    Integrable (fun y ↦ g (x - y)) (perturbedMeasure d lam0 eps phi) := by
  rw [perturbedMeasure_def]
  exact ((integrable_withDensity_exp_sub eps hphi_cont x g).mpr
    (integrable_exp_phi_smul hσ hphi_cont hphi_bdd heps x hg_meas k hg_le)).smul_measure
    ENNReal.ofReal_ne_top

/-- Change of variables `u = x - y` for real-valued integrals against `perturbedMeasure`. -/
lemma integral_perturbedMeasure_sub {d : ℕ} {lam0 : ℝ} (hlam : 0 < lam0) (eps : ℝ)
    {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi_cont : Continuous phi)
    (x : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ y, g (x - y) ∂perturbedMeasure d lam0 eps phi) =
      lam0 * ∫ u, Real.exp (eps * phi (x - u)) • g u := by
  rw [perturbedMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal hlam.le, smul_eq_mul,
    integral_withDensity_exp_sub eps hphi_cont x g]

/-- Smoothed intensity of `perturbedMeasure d lam0 eps phi` as a Gaussian-tilted integral. -/
lemma smoothedIntensity_perturbedMeasure_eq {d : ℕ} {lam0 : ℝ} (hlam : 0 < lam0)
    {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi_cont : Continuous phi)
    (σ eps : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    smoothedIntensity (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) z =
      lam0 * ∫ u, Real.exp (eps * phi (z - u)) • gaussianKernel σ u := by
  rw [perturbedMeasure_def, smoothedIntensity_smul_measure _ _ _ hlam, smoothedIntensity_def,
    integral_withDensity_exp_sub eps hphi_cont z (gaussianKernel σ)]

/-- Positivity of the smoothed intensity of `perturbedMeasure d lam0 eps phi` for small `ε`. -/
lemma smoothedIntensity_perturbedMeasure_pos {d : ℕ} {lam0 σ C : ℝ}
    (hlam : 0 < lam0) (hσ : 0 < σ) {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphi_cont : Continuous phi) (hphi_bdd : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2)
    {eps : ℝ} (heps : 4 * |eps| * C ≤ 1 / (4 * σ ^ 2)) (z : EuclideanSpace ℝ (Fin d)) :
    0 < smoothedIntensity (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) z := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hphi_bdd z)) (by positivity)
  rw [smoothedIntensity_perturbedMeasure_eq hlam hphi_cont σ eps z]
  let σ' : ℝ := 1 / Real.sqrt (1 / σ ^ 2 + 1 / (2 * σ ^ 2))
  have hσ' : 0 < σ' := by positivity
  have hlow : ∀ u, Real.exp (-4 * |eps| * C * (1 + ‖z‖ ^ 2)) * gaussianKernel σ' u ≤
      Real.exp (eps * phi (z - u)) • gaussianKernel σ u := fun u ↦ by
    rw [smul_eq_mul, gaussianKernel_def, gaussianKernel_def, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have habs := abs_eps_mul_phi_sub_le (eps := eps) hC hphi_bdd z u
    have hquad : 4 * |eps| * C * ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 / (4 * σ ^ 2) :=
      (mul_le_mul_of_nonneg_right heps (sq_nonneg ‖u‖)).trans_eq (by ring)
    have hlow_arg := neg_abs_le (eps * phi (z - u))
    have hsig_eq : -‖u‖ ^ 2 / (2 * σ' ^ 2) = -‖u‖ ^ 2 / (2 * σ ^ 2) - ‖u‖ ^ 2 / (4 * σ ^ 2) := by
      dsimp only [σ']; rw [one_div_pow, Real.sq_sqrt (by positivity)]
      have hσne : σ ≠ 0 := hσ.ne'; field_simp; ring
    linarith
  have hint_rhs := integrable_exp_phi_smul hσ hphi_cont hphi_bdd heps z
    (continuous_gaussianKernel σ).aestronglyMeasurable
    0 (fun u ↦ by rw [Real.norm_of_nonneg (gaussianKernel_pos σ u).le, pow_zero, mul_one])
  have hmono := integral_mono ((integrable_gaussianKernel d hσ').const_mul _) hint_rhs hlow
  rw [integral_const_mul, integral_gaussianKernel hσ'] at hmono
  exact mul_pos hlam (lt_of_lt_of_le (by positivity) hmono)

/-- Ratio representation of the local mean shift `μ_σ(x) - x` for
`perturbedMeasure d lam0 eps phi` when `4 |ε| C ≤ 1 / (4 σ^2)`. -/
lemma localMean_perturbedMeasure_sub_eq {d : ℕ} {lam0 σ C : ℝ}
    (hlam : 0 < lam0) (hσ : 0 < σ) {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphi_cont : Continuous phi) (hphi_bdd : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2)
    {eps : ℝ} (heps : 4 * |eps| * C ≤ 1 / (4 * σ ^ 2)) (x : EuclideanSpace ℝ (Fin d)) :
    localMean (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) x - x =
      -((∫ u : EuclideanSpace ℝ (Fin d), Real.exp (eps * phi (x - u)) • gaussianKernel σ u)⁻¹ •
        (∫ u : EuclideanSpace ℝ (Fin d),
          Real.exp (eps * phi (x - u)) • (gaussianKernel σ u • u))) := by
  let I0 := ∫ u, Real.exp (eps * phi (x - u)) • gaussianKernel σ u
  let J1 := ∫ u, Real.exp (eps * phi (x - u)) • (gaussianKernel σ u • u)
  rw [perturbedMeasure_def, localMean_smul_measure _ _ _ hlam, localMean_def, smoothedIntensity_def,
    show (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ (x - y) • y) =
      fun y ↦ gaussianKernel σ (x - y) • (x - (x - y)) from funext fun y ↦ by rw [sub_sub_cancel],
    integral_withDensity_exp_sub eps hphi_cont x (gaussianKernel σ),
    integral_withDensity_exp_sub eps hphi_cont x (fun u ↦ gaussianKernel σ u • (x - u))]
  have hL_pos : 0 < I0 := by
    have hpos := smoothedIntensity_perturbedMeasure_pos hlam hσ hphi_cont hphi_bdd heps x
    rw [smoothedIntensity_perturbedMeasure_eq hlam hphi_cont σ eps x] at hpos
    exact pos_of_mul_pos_right hpos hlam.le
  have hKcont := continuous_gaussianKernel (d := d) σ
  have hint0 := integrable_exp_phi_smul hσ hphi_cont hphi_bdd heps x hKcont.aestronglyMeasurable
    0 (fun u ↦ by rw [Real.norm_of_nonneg (gaussianKernel_pos σ u).le, pow_zero, mul_one])
  have hint1 := integrable_exp_phi_smul (g := fun u ↦ gaussianKernel σ u • u)
    hσ hphi_cont hphi_bdd heps x (hKcont.smul continuous_id).aestronglyMeasurable 1 (fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_pos σ u).le, pow_one])
  have hsplit : (∫ u, Real.exp (eps * phi (x - u)) • (gaussianKernel σ u • (x - u))) =
      I0 • x - J1 := by
    rw [show (fun u ↦ Real.exp (eps * phi (x - u)) • (gaussianKernel σ u • (x - u))) = fun u ↦
        (Real.exp (eps * phi (x - u)) • gaussianKernel σ u) • x -
          Real.exp (eps * phi (x - u)) • (gaussianKernel σ u • u)
      from funext fun u ↦ by simp only [smul_sub, smul_smul, smul_eq_mul],
      integral_sub (hint0.smul_const x) hint1, integral_smul_const]
  rw [hsplit, smul_sub, smul_smul, inv_mul_cancel₀ hL_pos.ne', one_smul, sub_sub_cancel_left]

end HarmonicMeanValue

end Papers.arxiv_2609_16497
