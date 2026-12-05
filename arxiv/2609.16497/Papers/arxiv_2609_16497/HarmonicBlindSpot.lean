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

public import Papers.arxiv_2609_16497.HarmonicMeanValue
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# First-Order Harmonic Blind Spot and Mean-Shift Recovery

Formalizes Proposition 3.2 of Lubukayi and Ntolo (`arXiv:2609.16497v1`):
1. First-order recovery of `σ^2 ∇φ(x)` via the locally weighted mean shift `μ_σ(x) - x`
   (`harmonic_perturbation_localMean_hasDerivAt`).
2. First-order vanishing at `ε = 0` of the total local variance `V_σ(x)`
   (`harmonic_perturbation_localTrace_deriv_zero`), the inter-scale contrast `M(x; σ_S, σ_L)`
   (`harmonic_perturbation_contrast_deriv_zero`), and `Δ log L(x)`
   (`harmonic_perturbation_laplacian_log_deriv_zero`) under quadratic/polynomial growth bounds.
3. Unconditional non-degenerate linear witness `harmonic_perturbation_linear_witness` in dimension
   `1 ≤ d` with `φ(y) = y_0` and `C = 1`.
-/

public section

noncomputable section

open Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16497

section HarmonicBlindSpot

private lemma small_eps_bound {σ C eps : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (heps : |eps| < 1 / (16 * max C 1 * σ ^ 2)) :
    4 * |eps| * C ≤ 1 / (4 * σ ^ 2) := by
  have hCmax : C ≤ max C 1 := le_max_left C 1
  have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have h1 : 4 * (1 / (16 * max C 1 * σ ^ 2)) * C ≤ 1 / (4 * σ ^ 2) := by
    rw [show 4 * (1 / (16 * max C 1 * σ ^ 2)) * C = C / (4 * max C 1 * σ ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hσ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heps.le zero_le_four) hC).trans h1

private lemma abs_coord_le_norm' {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i

private lemma one_add_norm_sub_le' {d : ℕ} (w u : EuclideanSpace ℝ (Fin d)) :
    1 + ‖w - u‖ ≤ (1 + ‖w‖) * (1 + ‖u‖) := by
  nlinarith [norm_sub_le w u, norm_nonneg w, norm_nonneg u]

private lemma abs_phi_sub_le' {d : ℕ} {C : ℝ} (hC : 0 ≤ C) {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphi : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2) (x u : EuclideanSpace ℝ (Fin d)) :
    |phi (x - u)| ≤ 4 * C * (1 + ‖x‖ ^ 2) * (1 + ‖u‖ ^ 2) := by
  have h0 : 0 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by positivity
  have hle : 4 * (1 + ‖x‖ ^ 2) + 4 * ‖u‖ ^ 2 ≤ 4 * (1 + ‖x‖ ^ 2) * (1 + ‖u‖ ^ 2) := by linarith
  rw [← Real.norm_eq_abs]
  exact (hphi (x - u)).trans ((mul_le_mul_of_nonneg_left ((norm_sub_sq_le x u).trans hle)
    hC).trans_eq (by ring))

/-- Under a harmonic log-intensity perturbation `λ_ε = λ_0 exp(ε φ)` with quadratic growth,
the first-order variation of the locally weighted mean shift `μ_σ(x) - x` at `ε = 0` equals
`σ^2 ∇φ(x)` (Proposition 3.2). -/
theorem harmonic_perturbation_localMean_hasDerivAt {d : ℕ} {lam0 σ C : ℝ}
    (hlam : 0 < lam0) (hσ : 0 < σ) {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphi_smooth : ContDiff ℝ 2 phi)
    (hphi_growth : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ phi y‖ ≤ C * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 phi y‖ ≤ C)
    (hphi_harm : ∀ y, spatialLaplacian phi y = 0) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun eps ↦ localMean (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) x - x)
      (σ ^ 2 • gradient phi x) 0 := by
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (phi x)).trans (hphi_growth x).1) (by positivity)
  have hKcont : Continuous (gaussianKernel (d := d) σ) := continuous_gaussianKernel σ
  have hphi_quad : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 := fun y ↦ (hphi_growth y).1
  let r : ℝ := 1 / (16 * max C 1 * σ ^ 2)
  have hev : (fun eps ↦ localMean (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) x -
      x) =ᶠ[𝓝 0] fun eps ↦
        -((∫ u : EuclideanSpace ℝ (Fin d), Real.exp (eps * phi (x - u)) • gaussianKernel σ u)⁻¹ •
          (∫ u : EuclideanSpace ℝ (Fin d),
            Real.exp (eps * phi (x - u)) • (gaussianKernel σ u • u))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < r)] with eps heps
    have heps_r : |eps| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp heps
    exact localMean_perturbedMeasure_sub_eq hlam hσ hphi_smooth.continuous hphi_quad
      (small_eps_bound hσ hC heps_r) x
  have hI0_d := hasDerivAt_integral_exp_phi hσ hphi_smooth.continuous hphi_quad x
    (g := gaussianKernel σ) hKcont.aestronglyMeasurable 0
    (fun u ↦ by rw [Real.norm_of_nonneg (gaussianKernel_pos σ u).le, pow_zero, mul_one])
  have hJ1_d := hasDerivAt_integral_exp_phi hσ hphi_smooth.continuous hphi_quad x
    (g := fun u ↦ gaussianKernel σ u • u) (hKcont.smul continuous_id).aestronglyMeasurable 1
    (fun u ↦ by rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_pos σ u).le, pow_one])
  have hI0_0 : (∫ u : EuclideanSpace ℝ (Fin d), Real.exp ((0 : ℝ) * phi (x - u)) •
      gaussianKernel σ u) = (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) := by
    simp [integral_gaussianKernel hσ]
  have hJ1_0 : (∫ u : EuclideanSpace ℝ (Fin d), Real.exp ((0 : ℝ) * phi (x - u)) •
      (gaussianKernel σ u • u)) = 0 := by
    have hm0 := localMean_perturbedMeasure_sub_eq hlam hσ hphi_smooth.continuous hphi_quad
      (by simp [sq_nonneg σ] : 4 * |(0 : ℝ)| * C ≤ 1 / (4 * σ ^ 2)) x
    rw [perturbedMeasure_zero, localMean_gaussianKernel_csr (d := d) hlam hσ x, sub_self] at hm0
    have hI0_ne : (∫ u : EuclideanSpace ℝ (Fin d),
        Real.exp ((0 : ℝ) * phi (x - u)) • gaussianKernel σ u)⁻¹ ≠ 0 := by rw [hI0_0]; positivity
    exact (smul_eq_zero.mp (neg_eq_zero.mp hm0.symm)).resolve_left hI0_ne
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  convert ((hI0_d.inv (by rw [hI0_0]; positivity)).smul hJ1_d).neg using 1
  dsimp only [Pi.inv_apply]; rw [hJ1_0, smul_zero, add_zero, hI0_0]
  ext i
  have hfd_eq : ∀ u, fderiv ℝ (fun w ↦ phi (x - w)) u =
      (fderiv ℝ phi (x - u)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) :=
    fun u ↦ ((hphi_smooth.differentiable (by norm_num) (x - u)).hasFDerivAt.comp u (by
      simpa using (hasFDerivAt_id u).const_sub x)).fderiv
  have hibp := integral_gaussianKernel_mul_coord_mul hσ
    (by positivity : 0 ≤ 8 * C * (1 + ‖x‖ ^ 2)) i (h := fun w ↦ phi (x - w))
    ((hphi_smooth.of_le (by norm_num)).comp (contDiff_const.sub contDiff_id)) (fun u ↦ ⟨by
      have hu2 : ‖u‖ ^ 2 ≤ 1 + ‖u‖ ^ 3 := by
        rcases le_total ‖u‖ 1 with hu | hu
        · linarith [sq_le_one_iff₀ (norm_nonneg u) |>.mpr hu, pow_nonneg (norm_nonneg u) 3]
        · linarith [pow_le_pow_right₀ hu (by decide : 2 ≤ 3)]
      have h0x : 0 ≤ ‖x‖ ^ 2 * (1 + ‖u‖ ^ 3) := by positivity
      have h0u : 0 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 3 := by positivity
      have h4 : 4 * (1 + ‖x‖ ^ 2) + 4 * ‖u‖ ^ 2 ≤ 8 * (1 + ‖x‖ ^ 2) * (1 + ‖u‖ ^ 3) := by
        nlinarith [sq_nonneg ‖x‖, pow_nonneg (norm_nonneg u) 3]
      exact ((hphi_growth (x -
        u)).1.trans (mul_le_mul_of_nonneg_left (norm_sub_sq_le x u) hC)).trans
        ((mul_le_mul_of_nonneg_left h4 hC).trans_eq (by ring)), by
      rw [hfd_eq u]; have hfd := abs_fderiv_single_le hphi_growth (x - u) i
      simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.coe_id', id_eq,
        map_neg, abs_neg] at hfd ⊢
      have hu1 : ‖u‖ ≤ 1 + ‖u‖ ^ 3 := by
        rcases le_total ‖u‖ 1 with hu | hu
        · linarith [pow_nonneg (norm_nonneg u) 3]
        · linarith [pow_le_pow_right₀ hu (by decide : 1 ≤ 3)]
      have h4 : (1 + ‖x‖) * (1 + ‖u‖) ≤ 8 * (1 + ‖x‖ ^ 2) * (1 + ‖u‖ ^ 3) := by
        have h0 : 0 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 3 := by positivity
        nlinarith [norm_nonneg x, pow_nonneg (norm_nonneg u) 3]
      exact (hfd.trans (mul_le_mul_of_nonneg_left (one_add_norm_sub_le' x u) hC)).trans
        ((mul_le_mul_of_nonneg_left h4 hC).trans_eq (by ring))⟩)
  have hcoord_eval : (∫ u : EuclideanSpace ℝ (Fin d),
      phi (x - u) • (gaussianKernel σ u • u)) i =
      ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * u i * phi (x - u) := by
    have hint_smul : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        phi (x - u) • (gaussianKernel σ u • u)) volume :=
      (((integrable_gaussianKernel_mul_norm hσ).add
        (integrable_gaussianKernel_mul_norm_pow d hσ 3)).const_mul
          (4 * C * (1 + ‖x‖ ^ 2))).mono'
        (((hphi_smooth.continuous.comp (by fun_prop)).smul
          (hKcont.smul continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u ↦ by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (gaussianKernel_pos σ u)]
          have h4 : 4 * C * (1 + ‖x‖ ^ 2) * (1 + ‖u‖ ^ 2) * (gaussianKernel σ u * ‖u‖) ≤
              4 * C * (1 + ‖x‖ ^ 2) * (gaussianKernel σ u * ‖u‖ +
                gaussianKernel σ u * ‖u‖ ^ 3) := by
            have hK : 0 ≤ gaussianKernel σ u := (gaussianKernel_pos σ u).le
            have hx0 : 0 ≤ 4 * C * (1 + ‖x‖ ^ 2) := by positivity
            nlinarith [mul_nonneg hx0 hK, norm_nonneg u]
          exact ((mul_le_mul_of_nonneg_right (abs_phi_sub_le' hC hphi_quad x u)
            (mul_nonneg (gaussianKernel_pos σ u).le (norm_nonneg u))).trans h4).trans_eq
            (by dsimp only [Pi.add_apply]))
    rw [integral_coord_apply i hint_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hcoord_eval, hibp]
  have hneg_int : (∫ u, gaussianKernel σ u *
      fderiv ℝ (fun w ↦ phi (x - w)) u (EuclideanSpace.single i 1)) =
      -(∫ u, gaussianKernel σ u * fderiv ℝ phi (x - u) (EuclideanSpace.single i 1)) := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      dsimp only; rw [hfd_eq u]; simp)
  have hgrad_m : ∫ u, gaussianKernel σ u * fderiv ℝ phi (x - u) (EuclideanSpace.single i 1) =
      (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) * (gradient phi x).ofLp i := by
    have hdiff1 : ContDiff ℝ 1 (fderiv ℝ phi) :=
      hphi_smooth.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hdom := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z (u : EuclideanSpace ℝ (Fin d)) ↦ gaussianKernel σ u * phi (z - u))
      (F' := fun z (u : EuclideanSpace ℝ (Fin d)) ↦ gaussianKernel σ u • fderiv ℝ phi (z - u))
      (Metric.ball_mem_nhds x zero_lt_one)
      (Filter.Eventually.of_forall fun z ↦
        (hKcont.mul (hphi_smooth.continuous.comp (by fun_prop))).aestronglyMeasurable)
      (integrable_gaussianKernel_mul_phi_sub hσ hC hphi_smooth.continuous hphi_quad x)
      (hKcont.aestronglyMeasurable.smul
        ((hdiff1.continuous.comp (by fun_prop)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun u z hz ↦ by
        rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_pos σ u).le]
        have hz_le : ‖z‖ ≤ ‖x‖ + 1 := by
          have := Metric.mem_ball.mp hz; rw [dist_eq_norm] at this; linarith [norm_sub_norm_le z x]
        have h4 : 1 + ‖z - u‖ ≤ (1 + (‖x‖ + 1)) * (1 + ‖u‖) :=
          (one_add_norm_sub_le' z u).trans
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        exact (mul_le_mul_of_nonneg_left ((hphi_growth (z - u)).2.1.trans
          (mul_le_mul_of_nonneg_left h4 hC)) (gaussianKernel_pos σ u).le).trans_eq
          (by dsimp only [Pi.add_apply]; ring))
      (((integrable_gaussianKernel d hσ).add
        (integrable_gaussianKernel_mul_norm hσ)).const_mul (C * (1 + (‖x‖ + 1))))
      (Filter.Eventually.of_forall fun u z _ ↦ by
        have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w - u)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z := by
          simpa using (hasFDerivAt_id z).sub_const u
        have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ phi (w - u))
            ((fderiv ℝ phi (z - u)).comp
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) z :=
          (hphi_smooth.differentiable (by norm_num) (z - u)).hasFDerivAt.comp z hsub
        rw [ContinuousLinearMap.comp_id] at hcomp; exact hcomp.const_mul (gaussianKernel σ u))
    have hrhs : HasFDerivAt (fun z ↦ (∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u) * phi z)
        ((∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u) • fderiv ℝ phi x) x :=
      ((hphi_smooth.differentiable (by norm_num) x).hasFDerivAt).const_mul _
    rw [funext (gaussian_harmonic_mean_value hσ hphi_smooth hphi_growth hphi_harm)] at hdom
    have huniq := DFunLike.congr_fun (hdom.unique hrhs) (EuclideanSpace.single i 1)
    have hint_L : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        gaussianKernel σ u • fderiv ℝ phi (x - u)) volume :=
      (((integrable_gaussianKernel d hσ).add
        (integrable_gaussianKernel_mul_norm hσ)).const_mul (C * (1 + ‖x‖))).mono'
        (hKcont.aestronglyMeasurable.smul
          ((hdiff1.continuous.comp (by fun_prop)).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun u ↦ by
          rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_pos σ u).le]
          exact (mul_le_mul_of_nonneg_left ((hphi_growth (x - u)).2.1.trans
            (mul_le_mul_of_nonneg_left (one_add_norm_sub_le' x u) hC))
            (gaussianKernel_pos σ u).le).trans_eq (by dsimp only [Pi.add_apply]; ring))
    have happ := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).integral_comp_comm
      hint_L).symm
    dsimp only [ContinuousLinearMap.apply_apply] at happ
    rw [happ, integral_gaussianKernel hσ] at huniq
    have h1 := EuclideanSpace.inner_single_right i (1 : ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ phi x))
    rw [InnerProductSpace.toDual_symm_apply] at h1; rw [gradient]
    simp only [smul_apply, smul_eq_mul, one_mul, starRingEnd_apply, star_trivial] at huniq h1 ⊢
    rw [← h1, huniq]
  rw [hneg_int, hgrad_m]
  have hZ_ne : (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  field_simp

private lemma localTrace_perturbedMeasure_eq {d : ℕ} {lam0 σ C : ℝ}
    (hlam : 0 < lam0) (hσ : 0 < σ) {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphi_cont : Continuous phi) (hphi_bdd : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2)
    {eps : ℝ} (heps : 4 * |eps| * C ≤ 1 / (4 * σ ^ 2)) (x : EuclideanSpace ℝ (Fin d)) :
    localTrace (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) x =
      (∫ u : EuclideanSpace ℝ (Fin d),
          Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * ‖u‖ ^ 2)) /
        (∫ u : EuclideanSpace ℝ (Fin d), Real.exp (eps * phi (x - u)) • gaussianKernel σ u) -
        ‖localMean (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) x - x‖ ^ 2 := by
  let lam := perturbedMeasure d lam0 eps phi
  let μ := localMean (gaussianKernel σ) lam x
  let L := smoothedIntensity (gaussianKernel σ) lam x
  let I0 := ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (eps * phi (x - u)) • gaussianKernel σ u
  have hL_eq : L = lam0 * I0 := smoothedIntensity_perturbedMeasure_eq hlam hphi_cont σ eps x
  have hL_pos : 0 < L := smoothedIntensity_perturbedMeasure_pos hlam hσ hphi_cont hphi_bdd heps x
  have hI0_pos : 0 < I0 := pos_of_mul_pos_right (hL_eq ▸ hL_pos) hlam.le
  have hKcont : Continuous (gaussianKernel (d := d) σ) := continuous_gaussianKernel σ
  have hint_lam0 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ (x - y)) lam :=
    integrable_perturbedMeasure_sub hσ hphi_cont hphi_bdd heps x hKcont.aestronglyMeasurable 0
      (fun u ↦ by rw [Real.norm_of_nonneg (gaussianKernel_pos σ u).le, pow_zero, mul_one])
  have hint_lam1 : ∀ i : Fin d,
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ (x - y) * (x - y) i) lam :=
    fun i ↦ integrable_perturbedMeasure_sub hσ hphi_cont hphi_bdd heps x
      (hKcont.mul (EuclideanSpace.proj i :
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous).aestronglyMeasurable
      1 (fun u ↦ by
        dsimp only [Pi.mul_apply, ContinuousLinearMap.coe_coe]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos σ u), pow_one]
        exact mul_le_mul_of_nonneg_left (abs_coord_le_norm' u i) (gaussianKernel_pos σ u).le)
  have hint_lam2 : ∀ i : Fin d, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      gaussianKernel σ (x - y) * ((x - y) i) ^ 2) lam :=
    fun i ↦ integrable_perturbedMeasure_sub hσ hphi_cont hphi_bdd heps x
      (hKcont.mul ((EuclideanSpace.proj i :
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.pow 2)).aestronglyMeasurable
      2 (fun u ↦ by
        dsimp only [Pi.mul_apply, Pi.pow_apply, ContinuousLinearMap.coe_coe]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos σ u), abs_sq]
        have hsq : u i ^ 2 ≤ ‖u‖ ^ 2 := by
          have := abs_coord_le_norm' u i; nlinarith [abs_nonneg (u i), norm_nonneg u, sq_abs (u i)]
        exact mul_le_mul_of_nonneg_left hsq (gaussianKernel_pos σ u).le)
  have hint_vol1 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (eps * phi (x - u)) • (gaussianKernel σ u • u)) volume :=
    integrable_exp_phi_smul hσ hphi_cont hphi_bdd heps x
      (hKcont.smul continuous_id).aestronglyMeasurable 1 (fun u ↦ by
        rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_pos σ u).le, pow_one])
  have hint_vol2 : ∀ i : Fin d, Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * u i ^ 2)) volume :=
    fun i ↦ integrable_exp_phi_smul hσ hphi_cont hphi_bdd heps x
      (hKcont.mul ((EuclideanSpace.proj i :
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.pow 2)).aestronglyMeasurable
      2 (fun u ↦ by
        dsimp only [Pi.mul_apply, Pi.pow_apply, ContinuousLinearMap.coe_coe]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos σ u), abs_sq]
        have hsq : u i ^ 2 ≤ ‖u‖ ^ 2 := by
          have := abs_coord_le_norm' u i; nlinarith [abs_nonneg (u i), norm_nonneg u, sq_abs (u i)]
        exact mul_le_mul_of_nonneg_left hsq (gaussianKernel_pos σ u).le)
  have hmean_coord : ∀ i : Fin d,
      (∫ u : EuclideanSpace ℝ (Fin d),
          Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * u i)) = -I0 * (μ i - x i) := by
    intro i
    have hμ := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (localMean_perturbedMeasure_sub_eq hlam hσ hphi_cont hphi_bdd heps x)
    dsimp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hμ
    rw [integral_coord_apply i hint_vol1] at hμ
    have h1 : (∫ u : EuclideanSpace ℝ (Fin d),
        (Real.exp (eps * phi (x - u)) • (gaussianKernel σ u • u)) i) =
        ∫ u : EuclideanSpace ℝ (Fin d),
          Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * u i) :=
      integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul])
    rw [h1] at hμ
    have hI0_ne : I0 ≠ 0 := hI0_pos.ne'
    change μ i - x i = -(I0⁻¹ * ∫ u : EuclideanSpace ℝ (Fin d),
        Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * u i)) at hμ
    have hμ' : I0⁻¹ * ∫ u : EuclideanSpace ℝ (Fin d),
        Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * u i) = -(μ i - x i) := by
      linarith
    calc (∫ u : EuclideanSpace ℝ (Fin d),
            Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * u i))
        = I0 * (I0⁻¹ * ∫ u : EuclideanSpace ℝ (Fin d),
            Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * u i)) := by field_simp
      _ = I0 * -(μ i - x i) := by rw [hμ']
      _ = -I0 * (μ i - x i) := by ring
  have hdiag : ∀ i : Fin d, localCov (gaussianKernel σ) lam x i i =
      (∫ u : EuclideanSpace ℝ (Fin d),
        Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * u i ^ 2)) / I0 - (μ i - x i) ^ 2 := by
    intro i; let δ := μ i - x i
    have hexpand : (fun y : EuclideanSpace ℝ (Fin d) ↦
        gaussianKernel σ (x - y) * (y i - μ i) * (y i - μ i)) =
        fun y ↦ gaussianKernel σ (x - y) * ((x - y) i) ^ 2 +
          2 * δ * (gaussianKernel σ (x - y) * (x - y) i) + δ ^ 2 * gaussianKernel σ (x - y) := by
      ext y; dsimp only [δ, PiLp.sub_apply]; ring
    have h12 : Integrable (fun y ↦ gaussianKernel σ (x - y) * ((x - y) i) ^ 2 +
        2 * δ * (gaussianKernel σ (x - y) * (x - y) i)) lam :=
      (hint_lam2 i).add ((hint_lam1 i).const_mul (2 * δ))
    rw [localCov_apply, hexpand,
      integral_add h12 (hint_lam0.const_mul (δ ^ 2)),
      integral_add (hint_lam2 i) ((hint_lam1 i).const_mul (2 * δ)),
      integral_const_mul, integral_const_mul,
      integral_perturbedMeasure_sub hlam eps hphi_cont x (fun u ↦ gaussianKernel σ u * u i ^ 2),
      integral_perturbedMeasure_sub hlam eps hphi_cont x (fun u ↦ gaussianKernel σ u * u i),
      hmean_coord i, ← smoothedIntensity_def (gaussianKernel σ) lam x]
    change L⁻¹ * (lam0 * _ + _ + δ ^ 2 * L) = _
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hlam_ne : lam0 ≠ 0 := hlam.ne'
    have hI0_ne : I0 ≠ 0 := hI0_pos.ne'
    rw [hL_eq]; field_simp; ring
  rw [localTrace_def]
  change (∑ i : Fin d, localCov (gaussianKernel σ) lam x i i) = _
  simp_rw [hdiag, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← integral_finsetSum Finset.univ fun i _ ↦ hint_vol2 i]
  have hnum : (∫ u : EuclideanSpace ℝ (Fin d), ∑ i : Fin d,
      Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * u i ^ 2)) =
      ∫ u : EuclideanSpace ℝ (Fin d),
        Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * ‖u‖ ^ 2) :=
    integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      simp only [smul_eq_mul, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
        sq_abs])
  have hnorm_sq : (∑ i : Fin d, (μ i - x i) ^ 2) = ‖μ - x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hnum, hnorm_sq]

/-- Under a harmonic log-intensity perturbation `λ_ε = λ_0 exp(ε φ)` with quadratic growth,
the first-order variation of the total local variance `V_σ(x)` at `ε = 0` vanishes
(Proposition 3.2). -/
theorem harmonic_perturbation_localTrace_deriv_zero {d : ℕ} {lam0 σ C : ℝ}
    (hlam : 0 < lam0) (hσ : 0 < σ) {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphi_smooth : ContDiff ℝ 2 phi)
    (hphi_growth : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ phi y‖ ≤ C * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 phi y‖ ≤ C)
    (hphi_harm : ∀ y, spatialLaplacian phi y = 0) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun eps ↦ localTrace (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) x)
      0 0 := by
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (phi x)).trans (hphi_growth x).1) (by positivity)
  have hKcont : Continuous (gaussianKernel (d := d) σ) := continuous_gaussianKernel σ
  have hphi_quad : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 := fun y ↦ (hphi_growth y).1
  let r : ℝ := 1 / (16 * max C 1 * σ ^ 2)
  have hev : (fun eps ↦ localTrace (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) x) =ᶠ[𝓝 0]
      fun eps ↦ (∫ u : EuclideanSpace ℝ (Fin d),
          Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * ‖u‖ ^ 2)) /
        (∫ u : EuclideanSpace ℝ (Fin d), Real.exp (eps * phi (x - u)) • gaussianKernel σ u) -
        ‖localMean (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) x - x‖ ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < r)] with eps heps
    have heps_r : |eps| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp heps
    exact localTrace_perturbedMeasure_eq hlam hσ hphi_smooth.continuous hphi_quad
      (small_eps_bound hσ hC heps_r) x
  let Z : ℝ := (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2)
  have hZ_pos : 0 < Z := by positivity
  have hI2_d := hasDerivAt_integral_exp_phi hσ hphi_smooth.continuous hphi_quad x
    (g := fun u ↦ gaussianKernel σ u * ‖u‖ ^ 2)
    (hKcont.mul (continuous_norm.pow 2)).aestronglyMeasurable 2
    (fun u ↦ by rw [Real.norm_of_nonneg (mul_nonneg (gaussianKernel_pos σ u).le (sq_nonneg _))])
  have hI0_d := hasDerivAt_integral_exp_phi hσ hphi_smooth.continuous hphi_quad x
    (g := gaussianKernel σ) hKcont.aestronglyMeasurable 0
    (fun u ↦ by rw [Real.norm_of_nonneg (gaussianKernel_pos σ u).le, pow_zero, mul_one])
  have hI2_0 : (∫ u : EuclideanSpace ℝ (Fin d),
      Real.exp ((0 : ℝ) * phi (x - u)) • (gaussianKernel σ u * ‖u‖ ^ 2)) =
      (d : ℝ) * σ ^ 2 * Z := by
    simp [integral_gaussianKernel_mul_norm_sq hσ, Z]
  have hI0_0 : (∫ u : EuclideanSpace ℝ (Fin d),
      Real.exp ((0 : ℝ) * phi (x - u)) • gaussianKernel σ u) = Z := by
    simp [integral_gaussianKernel hσ, Z]
  have hI2_deriv : (∫ u : EuclideanSpace ℝ (Fin d),
      phi (x - u) • (gaussianKernel σ u * ‖u‖ ^ 2)) = (d : ℝ) * σ ^ 2 * (Z * phi x) := by
    have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦
        phi (x - u) • (gaussianKernel σ u * ‖u‖ ^ 2)) =
        fun u ↦ gaussianKernel σ u * ‖u‖ ^ 2 * phi (x - u) := by
      ext u; simp only [smul_eq_mul]; ring
    rw [heq, gaussian_harmonic_sq_moment hσ hphi_smooth hphi_growth hphi_harm x,
      integral_gaussianKernel hσ]
  have hI0_deriv : (∫ u : EuclideanSpace ℝ (Fin d), phi (x - u) • gaussianKernel σ u) =
      Z * phi x := by
    have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ phi (x - u) • gaussianKernel σ u) =
        fun u ↦ gaussianKernel σ u * phi (x - u) := by ext u; simp only [smul_eq_mul]; ring
    rw [heq, gaussian_harmonic_mean_value hσ hphi_smooth hphi_growth hphi_harm x,
      integral_gaussianKernel hσ]
  have hquot : HasDerivAt (fun eps ↦
      (∫ u : EuclideanSpace ℝ (Fin d),
          Real.exp (eps * phi (x - u)) • (gaussianKernel σ u * ‖u‖ ^ 2)) /
        (∫ u : EuclideanSpace ℝ (Fin d), Real.exp (eps * phi (x - u)) • gaussianKernel σ u))
      0 0 := by
    convert hI2_d.div hI0_d (by rw [hI0_0]; exact hZ_pos.ne') using 1
    rw [hI2_deriv, hI0_deriv, hI2_0, hI0_0]; ring
  have hnorm : HasDerivAt (fun eps ↦
      ‖localMean (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) x - x‖ ^ 2) 0 0 := by
    have hμ := (harmonic_perturbation_localMean_hasDerivAt hlam hσ hphi_smooth hphi_growth
      hphi_harm x).norm_sq
    have hμ0 : localMean (gaussianKernel σ) (perturbedMeasure d lam0 0 phi) x - x = 0 := by
      rw [perturbedMeasure_zero, localMean_gaussianKernel_csr hlam hσ x, sub_self]
    rw [hμ0, inner_zero_left, mul_zero] at hμ
    exact hμ
  exact (hquot.sub hnorm |>.congr_deriv (sub_zero 0)).congr_of_eventuallyEq hev

/-- Under a harmonic log-intensity perturbation `λ_ε = λ_0 exp(ε φ)` with quadratic growth in
dimension `1 ≤ d`, the first-order variation of the inter-scale contrast `M(x; σ_S, σ_L)` at
`ε = 0` vanishes (Proposition 3.2). -/
theorem harmonic_perturbation_contrast_deriv_zero {d : ℕ} (hd : 1 ≤ d) {lam0 σ_S σ_L C : ℝ}
    (hlam : 0 < lam0) (hσ_S : 0 < σ_S) (hσ_L : 0 < σ_L)
    {phi : EuclideanSpace ℝ (Fin d) → ℝ} (hphi_smooth : ContDiff ℝ 2 phi)
    (hphi_growth : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ phi y‖ ≤ C * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 phi y‖ ≤ C)
    (hphi_harm : ∀ y, spatialLaplacian phi y = 0) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun eps ↦ interScaleContrast
        (localTrace (gaussianKernel σ_S) (perturbedMeasure d lam0 eps phi) x)
        (localTrace (gaussianKernel σ_L) (perturbedMeasure d lam0 eps phi) x))
      0 0 := by
  have hVS := harmonic_perturbation_localTrace_deriv_zero hlam hσ_S hphi_smooth hphi_growth
    hphi_harm x
  have hVL := harmonic_perturbation_localTrace_deriv_zero hlam hσ_L hphi_smooth hphi_growth
    hphi_harm x
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hVS0 : localTrace (gaussianKernel σ_S) (perturbedMeasure d lam0 0 phi) x =
      (d : ℝ) * σ_S ^ 2 := by
    rw [perturbedMeasure_zero, localTrace_gaussianKernel_csr hlam hσ_S x]
  have hVL0 : localTrace (gaussianKernel σ_L) (perturbedMeasure d lam0 0 phi) x =
      (d : ℝ) * σ_L ^ 2 := by
    rw [perturbedMeasure_zero, localTrace_gaussianKernel_csr hlam hσ_L x]
  have hVS_ne : localTrace (gaussianKernel σ_S) (perturbedMeasure d lam0 0 phi) x ≠ 0 := by
    rw [hVS0]; positivity
  have hratio_ne :
      localTrace (gaussianKernel σ_L) (perturbedMeasure d lam0 0 phi) x /
        localTrace (gaussianKernel σ_S) (perturbedMeasure d lam0 0 phi) x ≠ 0 := by
    rw [hVS0, hVL0]; positivity
  have hdiv := hVL.div hVS hVS_ne
  have hlog := (hdiv.log hratio_ne).const_mul (1 / 2 : ℝ)
  have htanh := (Real.hasDerivAt_tanh _).comp 0 hlog
  simp only [Function.comp_def, mul_zero, zero_mul, sub_zero, zero_div] at htanh
  exact htanh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun eps ↦ by
    dsimp only [Pi.div_apply]; exact interScaleContrast_def _ _)

/-- Under a harmonic log-intensity perturbation `λ_ε = λ_0 exp(ε φ)` with quadratic growth,
the first-order variation of `Δ log L(x, σ)` at `ε = 0` vanishes (Proposition 3.2). -/
theorem harmonic_perturbation_laplacian_log_deriv_zero {d : ℕ} {lam0 σ C : ℝ}
    (hlam : 0 < lam0) (hσ : 0 < σ) {phi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphi_smooth : ContDiff ℝ 2 phi)
    (hphi_growth : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ phi y‖ ≤ C * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 phi y‖ ≤ C)
    (hphi_harm : ∀ y, spatialLaplacian phi y = 0) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun eps ↦ spatialLaplacian
        (fun z ↦ Real.log
          (smoothedIntensity (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) z)) x)
      0 0 := by
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (phi x)).trans (hphi_growth x).1) (by positivity)
  have hphi_quad : ∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 := fun y ↦ (hphi_growth y).1
  let r₂ : ℝ := 1 / (64 * max C 1 * σ ^ 2)
  have hev : (fun eps ↦ spatialLaplacian
      (fun z ↦ Real.log
        (smoothedIntensity (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) z)) x) =ᶠ[𝓝 0]
      fun eps ↦ (σ ^ 4)⁻¹ *
        (localTrace (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) x - (d : ℝ) * σ ^ 2) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < r₂)] with eps heps
    have heps_r : |eps| < r₂ := by simpa [Real.dist_eq] using Metric.mem_ball.mp heps
    have heps2 : 4 * |eps| * C ≤ 1 / (4 * (2 * σ) ^ 2) := by
      have h1 : |eps| < 1 / (16 * max C 1 * (2 * σ) ^ 2) := by
        rw [show (1 : ℝ) / (16 * max C 1 * (2 * σ) ^ 2) = r₂ by dsimp [r₂]; ring]
        exact heps_r
      exact small_eps_bound (by positivity : 0 < 2 * σ) hC h1
    have heps1 : 4 * |eps| * C ≤ 1 / (4 * σ ^ 2) :=
      heps2.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_pos_of_pos hσ]))
    have hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y))
        (perturbedMeasure d lam0 eps phi) :=
      integrable_perturbedMeasure_sub (by positivity : 0 < 2 * σ) hphi_smooth.continuous hphi_quad
        heps2 x (continuous_gaussianKernel (2 * σ)).aestronglyMeasurable 0
        (fun u ↦ by rw [Real.norm_of_nonneg (gaussianKernel_pos (2 * σ) u).le, pow_zero, mul_one])
    have hL : 0 < smoothedIntensity (gaussianKernel σ) (perturbedMeasure d lam0 eps phi) x :=
      smoothedIntensity_perturbedMeasure_pos hlam hσ hphi_smooth.continuous hphi_quad heps1 x
    have hcov := congrArg Matrix.trace (localCov_eq_smul_one_add_smul_spatialHessian hσ hint hL)
    rw [← localTrace_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, smul_eq_mul, ← spatialLaplacian_eq_trace] at hcov
    have hσne : σ ≠ 0 := hσ.ne'
    rw [hcov]; field_simp; ring
  have htr := ((harmonic_perturbation_localTrace_deriv_zero hlam hσ hphi_smooth hphi_growth
    hphi_harm x).sub_const ((d : ℝ) * σ ^ 2)).const_mul ((σ ^ 4)⁻¹)
  rw [mul_zero] at htr
  exact htr.congr_of_eventuallyEq hev

/-- Unconditional non-degenerate linear witness in dimension `1 ≤ d`: `φ(y) = y_0` with
`C = 1` satisfies all hypotheses of Proposition 3.2, has `∇φ(x) = e_0 ≠ 0`, and exhibits
strictly nonzero mean-shift variation alongside vanishing first-order variations of `V_σ`,
`M`, and `Δ log L`. -/
theorem harmonic_perturbation_linear_witness {d : ℕ} (hd : 1 ≤ d) {lam0 σ_S σ_L : ℝ}
    (hlam : 0 < lam0) (hσ_S : 0 < σ_S) (hσ_L : 0 < σ_L)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ (phi : EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ),
      ContDiff ℝ 2 phi ∧
      (∀ y, ‖phi y‖ ≤ C * (1 + ‖y‖) ^ 2 ∧
        ‖fderiv ℝ phi y‖ ≤ C * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 phi y‖ ≤ C) ∧
      (∀ y, spatialLaplacian phi y = 0) ∧
      gradient phi x = EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) ∧
      gradient phi x ≠ 0 ∧
      HasDerivAt
        (fun eps ↦ localMean (gaussianKernel σ_S) (perturbedMeasure d lam0 eps phi) x - x)
        (σ_S ^ 2 • gradient phi x) 0 ∧
      σ_S ^ 2 • gradient phi x ≠ 0 ∧
      HasDerivAt
        (fun eps ↦ localTrace (gaussianKernel σ_S) (perturbedMeasure d lam0 eps phi) x) 0 0 ∧
      HasDerivAt
        (fun eps ↦ interScaleContrast
          (localTrace (gaussianKernel σ_S) (perturbedMeasure d lam0 eps phi) x)
          (localTrace (gaussianKernel σ_L) (perturbedMeasure d lam0 eps phi) x)) 0 0 ∧
      HasDerivAt
        (fun eps ↦ spatialLaplacian
          (fun z ↦ Real.log
            (smoothedIntensity (gaussianKernel σ_S) (perturbedMeasure d lam0 eps phi) z)) x)
        0 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let L₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  let phi : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ y i₀
  have hphi_eq : phi = ⇑L₀ := rfl
  have hphi_smooth : ContDiff ℝ 2 phi := L₀.contDiff
  have hgrowth : ∀ y, ‖phi y‖ ≤ 1 * (1 + ‖y‖) ^ 2 ∧
      ‖fderiv ℝ phi y‖ ≤ 1 * (1 + ‖y‖) ∧ ‖iteratedFDeriv ℝ 2 phi y‖ ≤ 1 := fun y ↦ ⟨by
    have h1 := abs_coord_le_norm' y i₀; rw [Real.norm_eq_abs]; dsimp only [phi]
    nlinarith [norm_nonneg y], by
    have hL₀_le : ‖L₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L₀ zero_le_one fun v ↦ by
      simpa [L₀, Real.norm_eq_abs, one_mul] using abs_coord_le_norm' v i₀
    rw [hphi_eq, L₀.fderiv]; linarith [norm_nonneg y], by
    refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m ↦ ?_
    rw [iteratedFDeriv_two_apply,
      show fderiv ℝ phi = fun _ ↦ L₀ from funext fun _ ↦ by rw [hphi_eq, L₀.fderiv],
      (hasFDerivAt_const L₀ y).fderiv]
    simp only [zero_apply, norm_zero]
    positivity⟩
  have hharm : ∀ y, spatialLaplacian phi y = 0 := fun y ↦ by
    rw [spatialLaplacian_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show (fun z ↦ fderiv ℝ phi z (EuclideanSpace.single i 1)) =
      fun _ ↦ L₀ (EuclideanSpace.single i 1) from funext fun _ ↦ by rw [hphi_eq, L₀.fderiv],
      (hasFDerivAt_const (L₀ (EuclideanSpace.single i 1)) y).fderiv]
    simp
  have hgrad : gradient phi x = EuclideanSpace.single i₀ (1 : ℝ) := by
    apply ext_inner_right ℝ; intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hphi_eq, L₀.fderiv,
      EuclideanSpace.inner_single_left]
    simp [L₀]
  have hgrad_ne : gradient phi x ≠ 0 := by
    rw [hgrad]; intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) h0
    simp [EuclideanSpace.single] at hcoord
  exact ⟨phi, 1, hphi_smooth, hgrowth, hharm, hgrad, hgrad_ne,
    harmonic_perturbation_localMean_hasDerivAt hlam hσ_S hphi_smooth hgrowth hharm x,
    smul_ne_zero (by positivity) hgrad_ne,
    harmonic_perturbation_localTrace_deriv_zero hlam hσ_S hphi_smooth hgrowth hharm x,
    harmonic_perturbation_contrast_deriv_zero hd hlam hσ_S hσ_L hphi_smooth hgrowth hharm x,
    harmonic_perturbation_laplacian_log_deriv_zero hlam hσ_S hphi_smooth hgrowth hharm x⟩

end HarmonicBlindSpot

end Papers.arxiv_2609_16497
