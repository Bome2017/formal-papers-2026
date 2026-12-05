module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Ben Basat, Michael Mitzenmacher, Shay
   Vargaftik, "TORQUE: Optimizing What (not) to Quantize Before and After Rotation",
   arXiv:2609.36032, https://arxiv.org/abs/2609.36032. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ran Ben Basat, Michael Mitzenmacher,
Shay Vargaftik, "TORQUE: Optimizing What (not) to Quantize Before and After Rotation",
arXiv:2609.36032 (v1), https://arxiv.org/abs/2609.36032.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.36032/README.md.
-/
public import Papers.arxiv_2609_36032.PreRotation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Rotation, Post-Rotation Retention, Reconstruction Error Bound, and Unbiasedness

This module formalizes the post-rotation outlier retention stage, isometric error preservation under
rotation, the intermediate and final decoder reconstructions, the NMSE upper bound factorization
(Equation 6), unbiasedness preservation, and the unbiased squared Euclidean distance estimator in
TORQUE (arXiv:2609.36032v1, Section 1, Section 2.1, Section 2.2, Section 2.3, Appendix A, and
Appendix C).

* `postRotationScalar` and `scalarModelError` formalize post-rotation threshold retention and
  inlier quantization in the scalar Gaussian model (Section 2.2).
* `postRotationBlock` and `blockModelError` formalize $q$-dimensional block threshold retention and
  Equation (2) (`\label{eq:dist_nmse}`, Section 2.2).
* `rotatedVec`, `inverseRotatedVec`, and `rotatedNormalizedMSE` formalize rotation $U = R z$,
  inverse rotation $\widehat{z} = R^{-1} \widehat{U}$, and isometric preservation of expected
  normalized squared error $\epsilon_d(c,s)$ (Section 2.3 and Appendix A).
* `intermediateReconstruct` ($\widetilde{x}$) and `finalReconstruct` ($\widehat{x}$) formalize the
  rescaled pre-overwrite reconstruction and the final decoder reconstruction that overrides retained
  positions $\mathcal{I}$ with $h_{\mathcal{I}}$, establishing the exact noise-removal identity and
  Equation (6) (`\label{eq:head-error-factorization}`, `nmse_finalReconstruct_le` and
  `nmse_topK_finalReconstruct_le`).
* `integral_intermediateReconstruct_eq_self` and `integral_finalReconstruct_eq_self` prove that
  both $\widetilde{x}$ and $\widehat{x}$ preserve unbiasedness whenever the post-rotation estimate
  is unbiased (Section 1 and Section 2.1).
* `unbiasedSqDistEst` and `integral_unbiasedSqDistEst_eq` formalize the unbiased squared Euclidean
  distance estimator $\|y\|_2^2 + \|x\|_2^2 - 2\langle y, \widehat{x}\rangle$ used for nearest
  neighbor retrieval (Appendix C, `\label{app:retrieval}`).

## Main declarations

* `Papers.«arxiv-2609.36032».postRotationScalar`,
  `Papers.«arxiv-2609.36032».scalarModelError`: post-rotation scalar threshold retention
  and Gaussian-model expected squared error.
* `Papers.«arxiv-2609.36032».postRotationBlock`,
  `Papers.«arxiv-2609.36032».blockModelError`: post-rotation $q$-block threshold retention
  and normalized block quantization error (Equation 2).
* `Papers.«arxiv-2609.36032».rotatedVec`, `Papers.«arxiv-2609.36032».inverseRotatedVec`,
  `Papers.«arxiv-2609.36032».rotatedNormalizedMSE`,
  `Papers.«arxiv-2609.36032».rotatedNormalizedMSE_inverseRotatedVec`: rotation, inverse rotation,
  and isometric normalized MSE preservation.
* `Papers.«arxiv-2609.36032».intermediateReconstruct`,
  `Papers.«arxiv-2609.36032».nmse_intermediateReconstruct`: intermediate reconstruction
  $\widetilde{x} = h_{\mathcal{I}} + (\|x - h_{\mathcal{I}}\|_2 / \sqrt{d})
  \widehat{z}_{\mathcal{I}}$ and its exact NMSE factorization $\rho_{\mathcal{I}}\,\epsilon_d(c,s)$.
* `Papers.«arxiv-2609.36032».finalReconstruct`,
  `Papers.«arxiv-2609.36032».norm_finalReconstruct_sub_self_sq_add`,
  `Papers.«arxiv-2609.36032».nmse_finalReconstruct_le`,
  `Papers.«arxiv-2609.36032».nmse_topK_finalReconstruct_le`: final overwritten reconstruction
  $\widehat{x}$, exact noise-removal identity, and Equation (6) NMSE upper bound.
* `Papers.«arxiv-2609.36032».twoStageReconstruct`,
  `Papers.«arxiv-2609.36032».nmse_twoStageReconstruct_le`,
  `Papers.«arxiv-2609.36032».integral_twoStageReconstruct_eq_self`: end-to-end two-stage encoder
  and decoder pipeline (`\label{fig:pipeline}`).
* `Papers.«arxiv-2609.36032».integral_intermediateReconstruct_eq_self`,
  `Papers.«arxiv-2609.36032».integral_finalReconstruct_eq_self`: unbiasedness preservation of
  intermediate and final reconstructions.
* `Papers.«arxiv-2609.36032».unbiasedSqDistEst`, `Papers.«arxiv-2609.36032».unbiasedSqDistEst_self`,
  `Papers.«arxiv-2609.36032».integral_unbiasedSqDistEst_eq`: unbiased squared Euclidean distance
  estimator for retrieval.

## Source correspondence

* `\label{fig:pipeline}` (Section 2, Figure 1, end-to-end encoder-decoder pipeline):
  `Papers.«arxiv-2609.36032».twoStageReconstruct`,
  `Papers.«arxiv-2609.36032».nmse_twoStageReconstruct_le`,
  `Papers.«arxiv-2609.36032».integral_twoStageReconstruct_eq_self`.
* `\label{sec:Torque:subsec:Formulation}` and `\label{eq:dist_nmse}` (Section 2.2, Equation 2):
  `Papers.«arxiv-2609.36032».postRotationScalar`,
  `Papers.«arxiv-2609.36032».postRotationScalar_sub_sq`,
  `Papers.«arxiv-2609.36032».scalarModelError`,
  `Papers.«arxiv-2609.36032».scalarModelError_eq_integral_postRotationScalar`,
  `Papers.«arxiv-2609.36032».postRotationBlock`,
  `Papers.«arxiv-2609.36032».postRotationBlock_fin1_apply`,
  `Papers.«arxiv-2609.36032».norm_postRotationBlock_sub_sq`,
  `Papers.«arxiv-2609.36032».blockModelError`,
  `Papers.«arxiv-2609.36032».blockModelError_eq_integral_postRotationBlock`.
* `\label{sec:torque:subsec:opt_sol}` and `\label{eq:head-error-factorization}` (Section 2.3 and
  Appendix A, Equation 6): `Papers.«arxiv-2609.36032».rotatedVec`,
  `Papers.«arxiv-2609.36032».inverseRotatedVec`,
  `Papers.«arxiv-2609.36032».norm_inverseRotatedVec_sub_sq`,
  `Papers.«arxiv-2609.36032».rotatedNormalizedMSE`,
  `Papers.«arxiv-2609.36032».rotatedNormalizedMSE_inverseRotatedVec`,
  `Papers.«arxiv-2609.36032».intermediateReconstruct`,
  `Papers.«arxiv-2609.36032».intermediateReconstruct_normalizedResidual`,
  `Papers.«arxiv-2609.36032».intermediateReconstruct_sub_self`,
  `Papers.«arxiv-2609.36032».nmse_intermediateReconstruct`,
  `Papers.«arxiv-2609.36032».finalReconstruct`,
  `Papers.«arxiv-2609.36032».norm_finalReconstruct_sub_self_sq_add`,
  `Papers.«arxiv-2609.36032».norm_finalReconstruct_sub_self_sq_le`,
  `Papers.«arxiv-2609.36032».nmse_finalReconstruct_le_intermediate`,
  `Papers.«arxiv-2609.36032».nmse_finalReconstruct_le`,
  `Papers.«arxiv-2609.36032».nmse_topK_finalReconstruct_le`.
* Section 1 (line 99) and Section 2.1 (line 265, unbiasedness preservation):
  `Papers.«arxiv-2609.36032».integral_intermediateReconstruct_apply_eq`,
  `Papers.«arxiv-2609.36032».integral_intermediateReconstruct_eq_self`,
  `Papers.«arxiv-2609.36032».integral_finalReconstruct_apply_eq`,
  `Papers.«arxiv-2609.36032».integral_finalReconstruct_eq_self`.
* `\label{app:retrieval}` (Appendix C, lines 803–810, retrieval distance estimate):
  `Papers.«arxiv-2609.36032».unbiasedSqDistEst`,
  `Papers.«arxiv-2609.36032».unbiasedSqDistEst_self`,
  `Papers.«arxiv-2609.36032».integral_unbiasedSqDistEst_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_36032

/-! ### Post-Rotation Scalar and Block Retention & Equation (2) -/

section PostRotationRetention

variable {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)

/-- Post-rotation scalar retention and quantization with threshold $c$ and scalar quantizer
$Q : \mathbb{R} \to \mathbb{R}$: coordinates with $|u| \le c$ (inliers) are quantized to $Q(u)$,
while coordinates with $|u| > c$ (outliers) are retained exactly as $u$ (Section 2.2). -/
noncomputable def postRotationScalar (c : ℝ) (Q : ℝ → ℝ) (u : ℝ) : ℝ :=
  if |u| ≤ c then Q u else u

theorem postRotationScalar_def (c : ℝ) (Q : ℝ → ℝ) (u : ℝ) :
    postRotationScalar c Q u = if |u| ≤ c then Q u else u := by
  rfl

@[simp, grind =]
theorem postRotationScalar_of_abs_le {c : ℝ} (Q : ℝ → ℝ) {u : ℝ} (hu : |u| ≤ c) :
    postRotationScalar c Q u = Q u := by
  simp [postRotationScalar_def, hu]

@[simp, grind =]
theorem postRotationScalar_of_lt_abs {c : ℝ} (Q : ℝ → ℝ) {u : ℝ} (hu : c < |u|) :
    postRotationScalar c Q u = u := by
  simp [postRotationScalar_def, not_le_of_gt hu]

/-- Pointwise squared error of scalar post-rotation retention and quantization: only inliers
($|u| \le c$) contribute squared error $(Q(u) - u)^2$, while retained outliers ($|u| > c$)
contribute zero error. -/
theorem postRotationScalar_sub_sq (c : ℝ) (Q : ℝ → ℝ) (u : ℝ) :
    (postRotationScalar c Q u - u) ^ 2 =
      {g : ℝ | |g| ≤ c}.indicator (fun g ↦ (Q g - g) ^ 2) u := by
  by_cases hu : |u| ≤ c <;> simp [postRotationScalar_def, hu]

/-- Pointwise squared error of scalar post-rotation retention expressed using the closed interval
$[-c, c]$. -/
theorem postRotationScalar_sub_sq_Icc (c : ℝ) (Q : ℝ → ℝ) (u : ℝ) :
    (postRotationScalar c Q u - u) ^ 2 =
      (Set.Icc (-c) c).indicator (fun g ↦ (Q g - g) ^ 2) u := by
  rw [postRotationScalar_sub_sq]
  congr 1
  ext g
  simp [abs_le]

/-- Expected scalar quantization error
$\epsilon(c,s) = \mathbb{E}[(Q(G) - G)^2 \mathbf{1}_{|G| \le c}]$ under a random scalar input
$G : \Omega \to \mathbb{R}$ (Section 2.2). -/
noncomputable def scalarModelError (c : ℝ) (Q : ℝ → ℝ) (G : Ω → ℝ) : ℝ :=
  ∫ ω, {g : ℝ | |g| ≤ c}.indicator (fun g ↦ (Q g - g) ^ 2) (G ω) ∂μ

theorem scalarModelError_def (c : ℝ) (Q : ℝ → ℝ) (G : Ω → ℝ) :
    scalarModelError μ c Q G =
      ∫ ω, {g : ℝ | |g| ≤ c}.indicator (fun g ↦ (Q g - g) ^ 2) (G ω) ∂μ := by
  rfl

/-- The scalar model quantization error $\epsilon(c,s)$ is always nonnegative. -/
theorem scalarModelError_nonneg (c : ℝ) (Q : ℝ → ℝ) (G : Ω → ℝ) :
    0 ≤ scalarModelError μ c Q G := by
  rw [scalarModelError_def]
  exact MeasureTheory.integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _

/-- The indicator formula for `scalarModelError` coincides with the expected squared error of
`postRotationScalar` ("Namely, only inliers contribute error", Section 2.2). -/
theorem scalarModelError_eq_integral_postRotationScalar (c : ℝ) (Q : ℝ → ℝ) (G : Ω → ℝ) :
    scalarModelError μ c Q G = ∫ ω, (postRotationScalar c Q (G ω) - G ω) ^ 2 ∂μ := by
  simp_rw [scalarModelError_def, postRotationScalar_sub_sq]

/-- Post-rotation $q$-block retention and vector quantization with threshold $c$ and block quantizer
$Q : \mathbb{R}^q \to \mathbb{R}^q$: blocks with $\|u\|_2 \le c$ are quantized to $Q(u)$, while
blocks with $\|u\|_2 > c$ are retained exactly as $u$ (Section 2.2). -/
noncomputable def postRotationBlock {q : ℕ} (c : ℝ)
    (Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  if ‖u‖ ≤ c then Q u else u

theorem postRotationBlock_def {q : ℕ} (c : ℝ)
    (Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin q)) :
    postRotationBlock c Q u = if ‖u‖ ≤ c then Q u else u := by
  rfl

@[simp, grind =]
theorem postRotationBlock_of_norm_le {q : ℕ} {c : ℝ}
    (Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    {u : EuclideanSpace ℝ (Fin q)} (hu : ‖u‖ ≤ c) :
    postRotationBlock c Q u = Q u := by
  simp [postRotationBlock_def, hu]

@[simp, grind =]
theorem postRotationBlock_of_lt_norm {q : ℕ} {c : ℝ}
    (Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    {u : EuclideanSpace ℝ (Fin q)} (hu : c < ‖u‖) :
    postRotationBlock c Q u = u := by
  simp [postRotationBlock_def, not_le_of_gt hu]

/-- Pointwise squared Euclidean error of $q$-block post-rotation retention and quantization: only
inlier blocks ($\|u\|_2 \le c$) contribute squared error $\|Q(u) - u\|_2^2$. -/
theorem norm_postRotationBlock_sub_sq {q : ℕ} (c : ℝ)
    (Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin q)) :
    ‖postRotationBlock c Q u - u‖ ^ 2 =
      {g : EuclideanSpace ℝ (Fin q) | ‖g‖ ≤ c}.indicator (fun g ↦ ‖Q g - g‖ ^ 2) u := by
  by_cases hu : ‖u‖ ≤ c <;> simp [postRotationBlock_def, hu]

/-- **Equation (2)** (`\label{eq:dist_nmse}`, Section 2.2): normalized expected block quantization
error $\epsilon(c,s) = \frac{1}{q} \mathbb{E}[\|Q(G) - G\|_2^2 \mathbf{1}_{\|G\|_2 \le c}]$ for a
$q$-dimensional random block $G : \Omega \to \mathbb{R}^q$. -/
noncomputable def blockModelError {q : ℕ} (c : ℝ)
    (Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (G : Ω → EuclideanSpace ℝ (Fin q)) : ℝ :=
  (1 / (q : ℝ)) *
    ∫ ω, {g : EuclideanSpace ℝ (Fin q) | ‖g‖ ≤ c}.indicator (fun g ↦ ‖Q g - g‖ ^ 2) (G ω) ∂μ

theorem blockModelError_def {q : ℕ} (c : ℝ)
    (Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (G : Ω → EuclideanSpace ℝ (Fin q)) :
    blockModelError μ c Q G =
      (1 / (q : ℝ)) *
        ∫ ω,
          {g : EuclideanSpace ℝ (Fin q) | ‖g‖ ≤ c}.indicator
            (fun g ↦ ‖Q g - g‖ ^ 2) (G ω) ∂μ := by
  rfl

/-- The normalized block quantization error $\epsilon(c,s)$ is always nonnegative. -/
theorem blockModelError_nonneg {q : ℕ} (c : ℝ)
    (Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (G : Ω → EuclideanSpace ℝ (Fin q)) :
    0 ≤ blockModelError μ c Q G := by
  rw [blockModelError_def]
  exact mul_nonneg (by positivity)
    (MeasureTheory.integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)

/-- The indicator formula for `blockModelError` in Equation (2) coincides with the normalized
expected squared Euclidean error of `postRotationBlock`. -/
theorem blockModelError_eq_integral_postRotationBlock {q : ℕ} (c : ℝ)
    (Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (G : Ω → EuclideanSpace ℝ (Fin q)) :
    blockModelError μ c Q G =
      (1 / (q : ℝ)) * ∫ ω, ‖postRotationBlock c Q (G ω) - G ω‖ ^ 2 ∂μ := by
  simp_rw [blockModelError_def, norm_postRotationBlock_sub_sq]

end PostRotationRetention

/-! ### Rotation Isometric Error Preservation -/

section RotationIsometry

variable {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {d : ℕ}

/-- The rotated vector $U = R z \in \mathbb{R}^d$ under an orthogonal transformation / linear
isometry equivalence $R$ on $\mathbb{R}^d$ (Section 2.2 and Section 2.3). -/
noncomputable def rotatedVec
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  R z

theorem rotatedVec_def
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    rotatedVec R z = R z := by
  rfl

/-- The inverse-rotated estimate $\widehat{z} = R^{-1} \widehat{U} = R^\top \widehat{U} \in
\mathbb{R}^d$ reconstructed from a post-rotation estimate $\widehat{U}$ (Section 2.3). -/
noncomputable def inverseRotatedVec
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (uHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  R.symm uHat

theorem inverseRotatedVec_def
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (uHat : EuclideanSpace ℝ (Fin d)) :
    inverseRotatedVec R uHat = R.symm uHat := by
  rfl

@[simp, grind =]
theorem inverseRotatedVec_rotatedVec
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    inverseRotatedVec R (rotatedVec R z) = z :=
  R.symm_apply_apply z

@[simp, grind =]
theorem rotatedVec_inverseRotatedVec
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (uHat : EuclideanSpace ℝ (Fin d)) :
    rotatedVec R (inverseRotatedVec R uHat) = uHat :=
  R.apply_symm_apply uHat

/-- Rotation preserves squared Euclidean distances between the post-rotation estimate $\widehat{U}$
and the rotated vector $U = R z$: $\|\widehat{z} - z\|_2^2 = \|\widehat{U} - U\|_2^2$
(Section 2.3). -/
theorem norm_inverseRotatedVec_sub_sq
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (uHat z : EuclideanSpace ℝ (Fin d)) :
    ‖inverseRotatedVec R uHat - z‖ ^ 2 = ‖uHat - rotatedVec R z‖ ^ 2 := by
  rw [inverseRotatedVec_def, rotatedVec_def]
  have h_sub : R.symm uHat - z = R.symm (uHat - R z) := by
    rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
  rw [h_sub, LinearIsometryEquiv.norm_map]

/-- Whenever the residual vector $x - h_{\mathcal{I}}$ is nonzero, the rotated normalized residual
$U = R z_{\mathcal{I}}$ lies on the sphere of squared radius $\|U\|_2^2 = d$ (Section 2.3). -/
theorem norm_rotatedVec_normalizedResidual_sq
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} {I : Finset (Fin d)} (h : residualVec x I ≠ 0) :
    ‖rotatedVec R (normalizedResidual x I)‖ ^ 2 = (d : ℝ) := by
  rw [rotatedVec_def, LinearIsometryEquiv.norm_map, norm_normalizedResidual_sq h]

/-- Expected normalized mean squared error
$\epsilon_d(c,s) = \frac{1}{d} \mathbb{E}\|\widehat{z} - z\|_2^2$ of an estimate
$\widehat{z} : \Omega \to \mathbb{R}^d$ of a normalized vector $z \in \mathbb{R}^d$ with
$\|z\|_2^2 = d$ (Section 2.3 and Appendix A). -/
noncomputable def rotatedNormalizedMSE
    (z : EuclideanSpace ℝ (Fin d)) (zHat : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (d : ℝ)) * ∫ ω, ‖zHat ω - z‖ ^ 2 ∂μ

theorem rotatedNormalizedMSE_def
    (z : EuclideanSpace ℝ (Fin d)) (zHat : Ω → EuclideanSpace ℝ (Fin d)) :
    rotatedNormalizedMSE μ z zHat = (1 / (d : ℝ)) * ∫ ω, ‖zHat ω - z‖ ^ 2 ∂μ := by
  rfl

/-- The expected normalized squared error $\epsilon_d(c,s)$ is always nonnegative. -/
theorem rotatedNormalizedMSE_nonneg
    (z : EuclideanSpace ℝ (Fin d)) (zHat : Ω → EuclideanSpace ℝ (Fin d)) :
    0 ≤ rotatedNormalizedMSE μ z zHat := by
  rw [rotatedNormalizedMSE_def]
  exact mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

/-- Isometric invariance of expected normalized MSE under random rotation (Section 2.3):
$\frac{1}{d} \mathbb{E}\|R(\omega)^{-1}\widehat{U}(\omega) - z\|_2^2 =
\frac{1}{d} \mathbb{E}\|\widehat{U}(\omega) - R(\omega)z\|_2^2$. -/
theorem rotatedNormalizedMSE_inverseRotatedVec
    (z : EuclideanSpace ℝ (Fin d))
    (R : Ω → EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (uHat : Ω → EuclideanSpace ℝ (Fin d)) :
    rotatedNormalizedMSE μ z (fun ω ↦ inverseRotatedVec (R ω) (uHat ω)) =
      (1 / (d : ℝ)) * ∫ ω, ‖uHat ω - rotatedVec (R ω) z‖ ^ 2 ∂μ := by
  simp_rw [rotatedNormalizedMSE_def, norm_inverseRotatedVec_sub_sq]

end RotationIsometry

/-! ### Intermediate and Final Reconstructions & Equation (6) -/

section ReconstructionErrorBound

variable {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {d : ℕ}

/-- The intermediate reconstruction
$\widetilde{x} = h_{\mathcal{I}} + \frac{\|x - h_{\mathcal{I}}\|_2}{\sqrt{d}}
\widehat{z}_{\mathcal{I}}$
obtained after inverse rotation and denormalization, before overwriting the retained coordinate
positions $\mathcal{I}$ (Section 2.3 and Appendix A). -/
noncomputable def intermediateReconstruct
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  retainedVec x I + (‖residualVec x I‖ / Real.sqrt (d : ℝ)) • zHat

theorem intermediateReconstruct_def
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) :
    intermediateReconstruct x I zHat =
      retainedVec x I + (‖residualVec x I‖ / Real.sqrt (d : ℝ)) • zHat := by
  rfl

@[simp, grind =]
theorem intermediateReconstruct_apply
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    intermediateReconstruct x I zHat i =
      retainedVec x I i + (‖residualVec x I‖ / Real.sqrt (d : ℝ)) * zHat i := by
  rfl

/-- When the residual vector $x - h_{\mathcal{I}}$ is zero, the intermediate reconstruction recovers
$x$ exactly for any $\widehat{z}$. -/
theorem intermediateReconstruct_of_residualVec_eq_zero
    {x : EuclideanSpace ℝ (Fin d)} {I : Finset (Fin d)}
    (h : residualVec x I = 0) (zHat : EuclideanSpace ℝ (Fin d)) :
    intermediateReconstruct x I zHat = x := by
  have h_ret : retainedVec x I = x := by
    have h_add := retainedVec_add_residualVec x I
    rw [h, add_zero] at h_add
    exact h_add
  rw [intermediateReconstruct_def, h, norm_zero, zero_div, zero_smul, add_zero, h_ret]

/-- Exact input decomposition identity (Section 2.3, line 378 and Appendix A, line 680):
$x = h_{\mathcal{I}} + \frac{\|x - h_{\mathcal{I}}\|_2}{\sqrt{d}} z_{\mathcal{I}}$ whenever
$d > 0$. -/
theorem intermediateReconstruct_normalizedResidual
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d)) (hd : 0 < d) :
    intermediateReconstruct x I (normalizedResidual x I) = x := by
  rw [intermediateReconstruct_def, residualVec_eq_smul_normalizedResidual x I hd,
    retainedVec_add_residualVec]

/-- Cancellation of the retained coordinates $h_{\mathcal{I}}$ in the intermediate reconstruction
error (Section 2.3, line 380 and Appendix A, line 680):
$\widetilde{x} - x = \frac{\|x - h_{\mathcal{I}}\|_2}{\sqrt{d}}
(\widehat{z}_{\mathcal{I}} - z_{\mathcal{I}})$. -/
theorem intermediateReconstruct_sub_self
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) (hd : 0 < d) :
    intermediateReconstruct x I zHat - x =
      (‖residualVec x I‖ / Real.sqrt (d : ℝ)) • (zHat - normalizedResidual x I) := by
  conv_lhs =>
    rhs
    rw [← intermediateReconstruct_normalizedResidual x I hd]
  rw [intermediateReconstruct_def, intermediateReconstruct_def, add_sub_add_left_eq_sub, ← smul_sub]

/-- Pointwise squared Euclidean error of the intermediate reconstruction $\widetilde{x}$:
$\|\widetilde{x} - x\|_2^2 = \frac{\|x - h_{\mathcal{I}}\|_2^2}{d}
\|\widehat{z}_{\mathcal{I}} - z_{\mathcal{I}}\|_2^2$. -/
theorem norm_intermediateReconstruct_sub_self_sq
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) (hd : 0 < d) :
    ‖intermediateReconstruct x I zHat - x‖ ^ 2 =
      (‖residualVec x I‖ ^ 2 / (d : ℝ)) * ‖zHat - normalizedResidual x I‖ ^ 2 := by
  rw [intermediateReconstruct_sub_self x I zHat hd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- Intermediate reconstruction NMSE factorization (Section 2.3, line 383 and Appendix A,
Equation 6): $\frac{\mathbb{E}\|\widetilde{x} - x\|_2^2}{\|x\|_2^2} =
\rho_{\mathcal{I}}\,\epsilon_d(c,s)$. -/
theorem nmse_intermediateReconstruct
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : Ω → EuclideanSpace ℝ (Fin d)) (hd : 0 < d) :
    nmse μ x (fun ω ↦ intermediateReconstruct x I (zHat ω)) =
      residualNormFrac x I * rotatedNormalizedMSE μ (normalizedResidual x I) zHat := by
  rw [nmse_def, residualNormFrac_def, rotatedNormalizedMSE_def]
  simp_rw [norm_intermediateReconstruct_sub_self_sq x I _ hd]
  rw [MeasureTheory.integral_const_mul]
  ring

/-- The final decoder reconstruction
$\widehat{x} = h_{\mathcal{I}} + \frac{\|x - h_{\mathcal{I}}\|_2}{\sqrt{d}}
(\widehat{z}_{\mathcal{I}} - h_{\mathcal{I}}(\widehat{z}_{\mathcal{I}}))$
that sets the retained positions $\mathcal{I}$ of $\widehat{z}_{\mathcal{I}}$ to zero before adding
$h_{\mathcal{I}}$, equivalently overriding the entries of $\widetilde{x}$ at positions in
$\mathcal{I}$ with the exact retained input values (Section 2.1, Section 2.3, Appendix A, and
Appendix B). -/
noncomputable def finalReconstruct
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  retainedVec x I + (‖residualVec x I‖ / Real.sqrt (d : ℝ)) • residualVec zHat I

theorem finalReconstruct_def
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) :
    finalReconstruct x I zHat =
      retainedVec x I + (‖residualVec x I‖ / Real.sqrt (d : ℝ)) • residualVec zHat I := by
  rfl

@[simp, grind =]
theorem finalReconstruct_apply
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    finalReconstruct x I zHat i =
      if i ∈ I then x i else (‖residualVec x I‖ / Real.sqrt (d : ℝ)) * zHat i := by
  rw [finalReconstruct_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, retainedVec_apply,
    residualVec_apply]
  split_ifs <;> ring

/-- At every retained coordinate position $i \in \mathcal{I}$, the final reconstruction
$\widehat{x}$ equals the exact input coordinate $x_i$. -/
@[grind =]
theorem finalReconstruct_apply_of_mem
    (x : EuclideanSpace ℝ (Fin d)) {I : Finset (Fin d)}
    (zHat : EuclideanSpace ℝ (Fin d)) {i : Fin d} (hi : i ∈ I) :
    finalReconstruct x I zHat i = x i := by
  simp [hi]

/-- At every unretained coordinate position $i \notin \mathcal{I}$, the final reconstruction
$\widehat{x}$ coincides with the intermediate reconstruction $\widetilde{x}$. -/
@[grind =]
theorem finalReconstruct_apply_of_notMem
    (x : EuclideanSpace ℝ (Fin d)) {I : Finset (Fin d)}
    (zHat : EuclideanSpace ℝ (Fin d)) {i : Fin d} (hi : i ∉ I) :
    finalReconstruct x I zHat i = intermediateReconstruct x I zHat i := by
  simp [hi]

/-- When the residual vector $x - h_{\mathcal{I}}$ is zero ($\rho_{\mathcal{I}} = 0$), the final
reconstruction recovers $x$ with zero error (Section 2.2, line 292 and Appendix A, line 688). -/
theorem finalReconstruct_of_residualVec_eq_zero
    {x : EuclideanSpace ℝ (Fin d)} {I : Finset (Fin d)}
    (h : residualVec x I = 0) (zHat : EuclideanSpace ℝ (Fin d)) :
    finalReconstruct x I zHat = x := by
  ext i
  by_cases hi : i ∈ I
  · simp [hi]
  · have h_zero : x i = 0 := by
      have hi_res : residualVec x I i = 0 := by rw [h, PiLp.zero_apply]
      simpa [hi] using hi_res
    simp [hi, h, h_zero]

/-- On the retained positions $\mathcal{I}$, the normalized residual $z_{\mathcal{I}}$ is already
zero, so its retained part vanishes. -/
@[simp, grind =]
theorem retainedVec_normalizedResidual
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d)) :
    retainedVec (normalizedResidual x I) I = 0 := by
  ext i
  by_cases hi : i ∈ I
  · simp [hi, normalizedResidual_apply_of_mem x hi]
  · simp [hi]

/-- On the unretained positions $\mathcal{I}^c$, the normalized residual $z_{\mathcal{I}}$ is
unchanged by `residualVec`. -/
@[simp, grind =]
theorem residualVec_normalizedResidual
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d)) :
    residualVec (normalizedResidual x I) I = normalizedResidual x I := by
  have h := retainedVec_add_residualVec (normalizedResidual x I) I
  rwa [retainedVec_normalizedResidual, zero_add] at h

/-- Error vector of the final reconstruction $\widehat{x}$:
$\widehat{x} - x = \frac{\|x - h_{\mathcal{I}}\|_2}{\sqrt{d}}
(\text{residualVec}(\widehat{z}_{\mathcal{I}} - z_{\mathcal{I}}, \mathcal{I}))$. -/
theorem finalReconstruct_sub_self
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) (hd : 0 < d) :
    finalReconstruct x I zHat - x =
      (‖residualVec x I‖ / Real.sqrt (d : ℝ)) •
        residualVec (zHat - normalizedResidual x I) I := by
  conv_lhs =>
    rhs
    rw [← intermediateReconstruct_normalizedResidual x I hd]
  rw [finalReconstruct_def, intermediateReconstruct_def, add_sub_add_left_eq_sub, ← smul_sub]
  congr 1
  ext i
  by_cases hi : i ∈ I
  · simp [hi, normalizedResidual_apply_of_mem x hi]
  · simp [hi]

/-- Exact Pythagorean noise-removal identity (Section 2.3, line 385 and Appendix B, line 732):
setting the retained positions $\mathcal{I}$ of $\widehat{z}_{\mathcal{I}}$ to zero removes the
squared reconstruction noise
$\frac{\|x - h_{\mathcal{I}}\|_2^2}{d} \|h_{\mathcal{I}}(\widehat{z}_{\mathcal{I}})\|_2^2$ from
$\|\widetilde{x} - x\|_2^2$. -/
theorem norm_finalReconstruct_sub_self_sq_add
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) (hd : 0 < d) :
    ‖finalReconstruct x I zHat - x‖ ^ 2 +
        (‖residualVec x I‖ ^ 2 / (d : ℝ)) * ‖retainedVec zHat I‖ ^ 2 =
      ‖intermediateReconstruct x I zHat - x‖ ^ 2 := by
  have h_ret : retainedVec (zHat - normalizedResidual x I) I = retainedVec zHat I := by
    ext i
    by_cases hi : i ∈ I
    · simp [hi, normalizedResidual_apply_of_mem x hi]
    · simp [hi]
  have h_pyth := norm_retainedVec_sq_add_norm_residualVec_sq (zHat - normalizedResidual x I) I
  rw [h_ret] at h_pyth
  rw [finalReconstruct_sub_self x I zHat hd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg d), norm_intermediateReconstruct_sub_self_sq x I zHat hd,
    ← h_pyth]
  ring

/-- Overwriting the retained positions $\mathcal{I}$ with their exact input values can only
decrease the pointwise squared reconstruction error:
$\|\widehat{x} - x\|_2^2 \le \|\widetilde{x} - x\|_2^2$ (Section 2.3 and Appendix A). -/
theorem norm_finalReconstruct_sub_self_sq_le
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : EuclideanSpace ℝ (Fin d)) (hd : 0 < d) :
    ‖finalReconstruct x I zHat - x‖ ^ 2 ≤
      ‖intermediateReconstruct x I zHat - x‖ ^ 2 := by
  have h_nonneg : 0 ≤ (‖residualVec x I‖ ^ 2 / (d : ℝ)) * ‖retainedVec zHat I‖ ^ 2 :=
    mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg d)) (sq_nonneg _)
  linarith [norm_finalReconstruct_sub_self_sq_add x I zHat hd]

/-- When the residual vector $x - h_{\mathcal{I}}$ is zero, the final reconstruction has zero
NMSE. -/
theorem nmse_finalReconstruct_of_residualVec_eq_zero
    {x : EuclideanSpace ℝ (Fin d)} {I : Finset (Fin d)}
    (h : residualVec x I = 0) (zHat : Ω → EuclideanSpace ℝ (Fin d)) :
    nmse μ x (fun ω ↦ finalReconstruct x I (zHat ω)) = 0 := by
  simp_rw [finalReconstruct_of_residualVec_eq_zero h]
  exact nmse_self μ x

/-- The final reconstruction NMSE is at most the intermediate reconstruction NMSE
(Section 2.3, line 389 and Appendix A, Equation 6). -/
theorem nmse_finalReconstruct_le_intermediate
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : Ω → EuclideanSpace ℝ (Fin d)) (hd : 0 < d)
    (h_int : MeasureTheory.Integrable (fun ω ↦ ‖zHat ω - normalizedResidual x I‖ ^ 2) μ) :
    nmse μ x (fun ω ↦ finalReconstruct x I (zHat ω)) ≤
      nmse μ x (fun ω ↦ intermediateReconstruct x I (zHat ω)) := by
  rw [nmse_def, nmse_def]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h_int_inter :
      MeasureTheory.Integrable (fun ω ↦ ‖intermediateReconstruct x I (zHat ω) - x‖ ^ 2) μ := by
    simp_rw [norm_intermediateReconstruct_sub_self_sq x I _ hd]
    exact h_int.const_mul _
  exact MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    h_int_inter
    (Filter.Eventually.of_forall fun ω ↦ norm_finalReconstruct_sub_self_sq_le x I (zHat ω) hd)

/-- **Equation (6)** (`\label{eq:head-error-factorization}`, Appendix A, line 686): for any set of
retained coordinate positions $\mathcal{I}$, the NMSE of the final reconstruction $\widehat{x}$ is
bounded above by $\rho_{\mathcal{I}}\,\epsilon_d(c,s)$. -/
theorem nmse_finalReconstruct_le
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : Ω → EuclideanSpace ℝ (Fin d)) (hd : 0 < d)
    (h_int : MeasureTheory.Integrable (fun ω ↦ ‖zHat ω - normalizedResidual x I‖ ^ 2) μ) :
    nmse μ x (fun ω ↦ finalReconstruct x I (zHat ω)) ≤
      residualNormFrac x I * rotatedNormalizedMSE μ (normalizedResidual x I) zHat := by
  rw [← nmse_intermediateReconstruct μ x I zHat hd]
  exact nmse_finalReconstruct_le_intermediate μ x I zHat hd h_int

/-- Top-$k$ specialization of **Equation (6)** (Section 2.3, line 389): retaining the $k$
largest-magnitude coordinates $\mathcal{I} = \text{topKSet}(x, k)$ yields
$\mathrm{NMSE}(\widehat{x}) \le \rho_k\,\epsilon_d(c,s)$. -/
theorem nmse_topK_finalReconstruct_le
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (zHat : Ω → EuclideanSpace ℝ (Fin d)) (hd : 0 < d)
    (h_int : MeasureTheory.Integrable (fun ω ↦ ‖zHat ω - topKNormalizedResidual x k‖ ^ 2) μ) :
    nmse μ x (fun ω ↦ finalReconstruct x (topKSet x k) (zHat ω)) ≤
      topKResidualNormFrac x k * rotatedNormalizedMSE μ (topKNormalizedResidual x k) zHat := by
  rw [topKResidualNormFrac_def, topKNormalizedResidual_def]
  rw [topKNormalizedResidual_def] at h_int
  exact nmse_finalReconstruct_le μ x (topKSet x k) zHat hd h_int

end ReconstructionErrorBound

/-! ### Unbiasedness Preservation and Squared Euclidean Distance Estimator -/

section UnbiasednessAndRetrieval

variable {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] {d : ℕ}

/-- Coordinatewise unbiasedness of the intermediate reconstruction $\widetilde{x}$: if the $i$-th
coordinate of $\widehat{z}_{\mathcal{I}}$ has expectation $z_{\mathcal{I}, i}$, then
$\mathbb{E}[\widetilde{x}_i] = x_i$. -/
theorem integral_intermediateReconstruct_apply_eq
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : Ω → EuclideanSpace ℝ (Fin d)) (hd : 0 < d) (i : Fin d)
    (h_int : MeasureTheory.Integrable (fun ω ↦ zHat ω i) μ)
    (h_unbiased : ∫ ω, zHat ω i ∂μ = normalizedResidual x I i) :
    ∫ ω, intermediateReconstruct x I (zHat ω) i ∂μ = x i := by
  simp_rw [intermediateReconstruct_apply]
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _) (h_int.const_mul _),
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
    MeasureTheory.integral_const_mul, h_unbiased, ← intermediateReconstruct_apply,
    intermediateReconstruct_normalizedResidual x I hd]

/-- Coordinatewise unbiasedness of the final overwritten reconstruction $\widehat{x}$
(Section 1, line 99 and Section 2.1, line 265): for $i \in \mathcal{I}$, $\widehat{x}_i = x_i$
deterministically, and for $i \notin \mathcal{I}$, $\widehat{x}_i = \widetilde{x}_i$ has expectation
$x_i$. -/
theorem integral_finalReconstruct_apply_eq
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : Ω → EuclideanSpace ℝ (Fin d)) (hd : 0 < d) (i : Fin d)
    (h_int : MeasureTheory.Integrable (fun ω ↦ zHat ω i) μ)
    (h_unbiased : ∫ ω, zHat ω i ∂μ = normalizedResidual x I i) :
    ∫ ω, finalReconstruct x I (zHat ω) i ∂μ = x i := by
  by_cases hi : i ∈ I
  · simp_rw [finalReconstruct_apply_of_mem x _ hi, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul]
  · simp_rw [finalReconstruct_apply_of_notMem x _ hi]
    exact integral_intermediateReconstruct_apply_eq μ x I zHat hd i h_int h_unbiased

/-- Vector Bochner integral unbiasedness of the intermediate reconstruction $\widetilde{x}$: if
$\mathbb{E}[\widehat{z}_{\mathcal{I}}] = z_{\mathcal{I}}$, then
$\mathbb{E}[\widetilde{x}] = x$. -/
theorem integral_intermediateReconstruct_eq_self
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : Ω → EuclideanSpace ℝ (Fin d)) (hd : 0 < d)
    (h_int : MeasureTheory.Integrable zHat μ)
    (h_unbiased : ∫ ω, zHat ω ∂μ = normalizedResidual x I) :
    ∫ ω, intermediateReconstruct x I (zHat ω) ∂μ = x := by
  have h_smul_int :
      MeasureTheory.Integrable
        (fun ω ↦ (‖residualVec x I‖ / Real.sqrt (d : ℝ)) • zHat ω) μ :=
    h_int.smul (‖residualVec x I‖ / Real.sqrt (d : ℝ))
  simp_rw [intermediateReconstruct_def]
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _) h_smul_int,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
    MeasureTheory.integral_smul, h_unbiased, ← intermediateReconstruct_def,
    intermediateReconstruct_normalizedResidual x I hd]

/-- The coordinate zeroing operator `residualVec · I` as a continuous linear map on
$\mathbb{R}^d$. -/
noncomputable def residualVecCLM (I : Finset (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ residualVec z I
      map_add' := fun u v ↦ by
        ext i
        simp only [PiLp.add_apply, residualVec_apply]
        split_ifs <;> ring
      map_smul' := fun c u ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, residualVec_apply]
        split_ifs <;> ring }

@[simp, grind =]
theorem residualVecCLM_apply (I : Finset (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    residualVecCLM I z = residualVec z I := by
  rfl

/-- Vector Bochner integral unbiasedness of the final overwritten reconstruction $\widehat{x}$
(Section 1, line 99 and Section 2.1, line 265): if
$\mathbb{E}[\widehat{z}_{\mathcal{I}}] = z_{\mathcal{I}}$, then $\mathbb{E}[\widehat{x}] = x$. -/
theorem integral_finalReconstruct_eq_self
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (zHat : Ω → EuclideanSpace ℝ (Fin d)) (hd : 0 < d)
    (h_int : MeasureTheory.Integrable zHat μ)
    (h_unbiased : ∫ ω, zHat ω ∂μ = normalizedResidual x I) :
    ∫ ω, finalReconstruct x I (zHat ω) ∂μ = x := by
  have h_res_int : MeasureTheory.Integrable (fun ω ↦ residualVec (zHat ω) I) μ :=
    (residualVecCLM I).integrable_comp h_int
  have h_smul_int :
      MeasureTheory.Integrable
        (fun ω ↦ (‖residualVec x I‖ / Real.sqrt (d : ℝ)) • residualVec (zHat ω) I) μ :=
    h_res_int.smul (‖residualVec x I‖ / Real.sqrt (d : ℝ))
  have h_res_integral : ∫ ω, residualVec (zHat ω) I ∂μ = normalizedResidual x I := by
    change ∫ ω, residualVecCLM I (zHat ω) ∂μ = normalizedResidual x I
    rw [(residualVecCLM I).integral_comp_comm h_int, residualVecCLM_apply, h_unbiased,
      residualVec_normalizedResidual]
  simp_rw [finalReconstruct_def]
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _) h_smul_int,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
    MeasureTheory.integral_smul, h_res_integral, ← intermediateReconstruct_def,
    intermediateReconstruct_normalizedResidual x I hd]

/-- The squared Euclidean distance estimator
$\|y\|_2^2 + \|x\|_2^2 - 2\langle y, \widehat{x}\rangle$ for a query $y \in \mathbb{R}^d$, an index
vector $x \in \mathbb{R}^d$ with stored squared norm $\|x\|_2^2$, and a reconstruction
$\widehat{x} \in \mathbb{R}^d$ (Appendix C, `\label{app:retrieval}`, lines 803–810). -/
noncomputable def unbiasedSqDistEst
    (y x xHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖y‖ ^ 2 + ‖x‖ ^ 2 - 2 * inner ℝ y xHat

theorem unbiasedSqDistEst_def
    (y x xHat : EuclideanSpace ℝ (Fin d)) :
    unbiasedSqDistEst y x xHat = ‖y‖ ^ 2 + ‖x‖ ^ 2 - 2 * inner ℝ y xHat := by
  rfl

/-- Evaluated at the exact vector $\widehat{x} = x$, the distance estimator equals the exact
squared Euclidean distance $\|y - x\|_2^2$. -/
@[simp, grind =]
theorem unbiasedSqDistEst_self (y x : EuclideanSpace ℝ (Fin d)) :
    unbiasedSqDistEst y x x = ‖y - x‖ ^ 2 := by
  rw [unbiasedSqDistEst_def, norm_sub_sq_real]
  ring

/-- Unbiasedness of the retrieval squared Euclidean distance estimator (Appendix C,
`\label{app:retrieval}`, lines 803–810): when $\widehat{x}$ is an unbiased reconstruction of $x$
($\mathbb{E}[\widehat{x}] = x$), the estimator
$\|y\|_2^2 + \|x\|_2^2 - 2\langle y, \widehat{x}\rangle$ has expectation $\|y - x\|_2^2$. -/
theorem integral_unbiasedSqDistEst_eq
    (y x : EuclideanSpace ℝ (Fin d))
    (xHat : Ω → EuclideanSpace ℝ (Fin d))
    (h_int : MeasureTheory.Integrable xHat μ)
    (h_unbiased : ∫ ω, xHat ω ∂μ = x) :
    ∫ ω, unbiasedSqDistEst y x (xHat ω) ∂μ = ‖y - x‖ ^ 2 := by
  have h_inner_int : MeasureTheory.Integrable (fun ω ↦ inner ℝ y (xHat ω)) μ :=
    (innerSL ℝ y).integrable_comp h_int
  have h_inner_eq : ∫ ω, inner ℝ y (xHat ω) ∂μ = inner ℝ y x := by
    change ∫ ω, innerSL ℝ y (xHat ω) ∂μ = inner ℝ y x
    rw [(innerSL ℝ y).integral_comp_comm h_int, innerSL_apply_apply, h_unbiased]
  simp_rw [unbiasedSqDistEst_def]
  rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const _) (h_inner_int.const_mul 2),
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
    MeasureTheory.integral_const_mul, h_inner_eq, ← unbiasedSqDistEst_def, unbiasedSqDistEst_self]

end UnbiasednessAndRetrieval

/-! ### End-to-End Two-Stage Pipeline and $q = 1$ Scalar Reduction (Figure 1, Section 2) -/

section EndToEndPipeline

variable {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {d : ℕ}

/-- For $q = 1$, $q$-block post-rotation threshold retention on coordinate $0$ coincides with
scalar post-rotation threshold retention (Section 2.2, line 304). -/
theorem postRotationBlock_fin1_apply (c : ℝ)
    (Q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (u : EuclideanSpace ℝ (Fin 1)) :
    postRotationBlock c Q u 0 =
      postRotationScalar c (fun t ↦ Q ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ t) 0) (u 0) := by
  have hu_norm : ‖u‖ = |u 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  have hu_vec : ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ u 0) = u := by
    ext i
    fin_cases i
    rfl
  rw [postRotationBlock_def, postRotationScalar_def, hu_norm, hu_vec]
  split_ifs <;> rfl

/-- End-to-end two-stage TORQUE reconstruction pipeline (Figure 1, `\label{fig:pipeline}`,
Section 2.1): given an input $x \in \mathbb{R}^d$, pre-rotation retained coordinate set
$\mathcal{I}$, rotation $R$, and post-rotation retention/quantization map $\widehat{U}$ acting on
$U = R z_{\mathcal{I}}$, the decoder inverse-rotates $\widehat{z}_{\mathcal{I}} =
R^{-1}\widehat{U}(R z_{\mathcal{I}})$, denormalizes, and overwrites the retained coordinates
$\mathcal{I}$ with $h_{\mathcal{I}}$. -/
noncomputable def twoStageReconstruct
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (postQuant : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  finalReconstruct x I (inverseRotatedVec R (postQuant (rotatedVec R (normalizedResidual x I))))

theorem twoStageReconstruct_def
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (postQuant : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    twoStageReconstruct x I R postQuant =
      finalReconstruct x I
        (inverseRotatedVec R (postQuant (rotatedVec R (normalizedResidual x I)))) := by
  rfl

/-- End-to-end NMSE bound for the two-stage pipeline (`\label{fig:pipeline}`, Equation 6):
under a random rotation $R(\omega)$ and post-rotation quantizer $\widehat{U}(\omega, \cdot)$,
the final NMSE is at most $\rho_{\mathcal{I}}\,\epsilon_d(c,s)$, where $\epsilon_d(c,s)$ is the
post-rotation normalized squared error on $U(\omega) = R(\omega) z_{\mathcal{I}}$. -/
theorem nmse_twoStageReconstruct_le
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (R : Ω → EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (postQuant : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hd : 0 < d)
    (h_int : MeasureTheory.Integrable
      (fun ω ↦ ‖postQuant ω (rotatedVec (R ω) (normalizedResidual x I)) -
        rotatedVec (R ω) (normalizedResidual x I)‖ ^ 2) μ) :
    nmse μ x (fun ω ↦ twoStageReconstruct x I (R ω) (postQuant ω)) ≤
      residualNormFrac x I *
        ((1 / (d : ℝ)) * ∫ ω,
          ‖postQuant ω (rotatedVec (R ω) (normalizedResidual x I)) -
            rotatedVec (R ω) (normalizedResidual x I)‖ ^ 2 ∂μ) := by
  have h_int_z : MeasureTheory.Integrable
      (fun ω ↦ ‖inverseRotatedVec (R ω)
        (postQuant ω (rotatedVec (R ω) (normalizedResidual x I))) -
        normalizedResidual x I‖ ^ 2) μ := by
    simpa [norm_inverseRotatedVec_sub_sq] using h_int
  rw [← rotatedNormalizedMSE_inverseRotatedVec μ (normalizedResidual x I) R
    (fun ω ↦ postQuant ω (rotatedVec (R ω) (normalizedResidual x I)))]
  exact nmse_finalReconstruct_le μ x I
    (fun ω ↦ inverseRotatedVec (R ω) (postQuant ω (rotatedVec (R ω) (normalizedResidual x I))))
    hd h_int_z

/-- End-to-end unbiasedness of the two-stage pipeline (Section 1, line 99 and Section 2.1,
line 265): if the inverse-rotated post-rotation estimate $\widehat{z}_{\mathcal{I}}(\omega) =
R(\omega)^{-1}\widehat{U}(\omega, R(\omega) z_{\mathcal{I}})$ is unbiased for
$z_{\mathcal{I}}$, then $\mathbb{E}[\widehat{x}] = x$. -/
theorem integral_twoStageReconstruct_eq_self
    [MeasureTheory.IsProbabilityMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (R : Ω → EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (postQuant : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hd : 0 < d)
    (h_int : MeasureTheory.Integrable
      (fun ω ↦ inverseRotatedVec (R ω)
        (postQuant ω (rotatedVec (R ω) (normalizedResidual x I)))) μ)
    (h_unbiased : ∫ ω, inverseRotatedVec (R ω)
      (postQuant ω (rotatedVec (R ω) (normalizedResidual x I))) ∂μ =
        normalizedResidual x I) :
    ∫ ω, twoStageReconstruct x I (R ω) (postQuant ω) ∂μ = x :=
  integral_finalReconstruct_eq_self μ x I
    (fun ω ↦ inverseRotatedVec (R ω) (postQuant ω (rotatedVec (R ω) (normalizedResidual x I))))
    hd h_int h_unbiased

end EndToEndPipeline

end Papers.arxiv_2609_36032

end
