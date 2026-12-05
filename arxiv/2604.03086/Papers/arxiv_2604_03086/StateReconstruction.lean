module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santosh Mohan Rajkumar, Dibyasri Barman,
   Kumar Vikram Singh, Debdipta Goswami, "On Data-Driven Koopman Representations of Nonlinear
   Delay Differential Equations", arXiv:2604.03086 (v2), https://arxiv.org/abs/2604.03086v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03086.SurrogateError

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Kernel State Reconstruction, One-Step Error (Proposition 1), and Multi-Step Propagation

Formalization of Section III-B (Proposition 1 `\label{prop1}`, Eq. (23) `\label{eq:prop3}`,
Remark 2, `main.tex:1048–1075`) and Appendix V-C (Eqs. (43)–(44), `main.tex:1523–1550`) of
`arXiv:2604.03086v2`. General-kernel results use only
standard Lean axioms; the Wendland specialization uses
`RadialBasis.isStrictlyPosDefKernel_wendlandC2Kernel`:

1. **Kernel state reconstruction & one-step prediction (`main.tex:1048–1063, 1523–1536`)**:
   `centerCoordMatrix`, `reconstructedStateVec`, `reconstructedStateVec_eq_nodalProjection_coords`,
   `reconstructedStateVec_center`, `predictedNextStateVec`, `statePredictionError_eq_sum`.
2. **Proposition 1 (`\label{prop1}`, `main.tex:1048–1063, 1537–1550`)**:
   `stateReconstructionLipschitzConst`, `norm_reconstructedStateVec_sub_le`,
   `norm_sub_reconstructedStateVec_le_infDist`, `norm_sub_reconstructedStateVec_le`,
   `norm_exactDiscretizedStep_sub_predictedNextStateVec_le_of_mapsTo`,
   `norm_exactDiscretizedStep_sub_predictedNextStateVec_le`,
   `norm_exactDiscretizedStep_sub_predictedNextStateVec_combined_le`,
   `norm_exactDiscretizedStep_sub_predictedNextStateVec_wendlandKernel1_le`.
3. **Remark 2 (`main.tex:1073–1075`)**: `multiStepPredictedStateVec`,
   `liftedFeatureVec_iter_sub_matPow_mulVec_eq_sum`, `norm_liftedFeatureVec_sub_matPow_mulVec_le`,
   `norm_iter_sub_multiStepPredictedStateVec_le`,
   `norm_iter_sub_multiStepPredictedStateVec_combined_le`.

## Main declarations

* `Papers.arxiv_2604_03086.centerCoordMatrix`,
  `Papers.arxiv_2604_03086.reconstructedStateVec`,
  `Papers.arxiv_2604_03086.reconstructedStateVec_center`,
  `Papers.arxiv_2604_03086.predictedNextStateVec`,
  `Papers.arxiv_2604_03086.stateReconstructionLipschitzConst`,
  `Papers.arxiv_2604_03086.statePredictionError_eq_sum`,
  `Papers.arxiv_2604_03086.norm_sub_reconstructedStateVec_le`,
  `Papers.arxiv_2604_03086.norm_exactDiscretizedStep_sub_predictedNextStateVec_le`,
  `Papers.arxiv_2604_03086.norm_exactDiscretizedStep_sub_predictedNextStateVec_combined_le`,
  `Papers.arxiv_2604_03086.norm_exactDiscretizedStep_sub_predictedNextStateVec_wendlandKernel1_le`
* `Papers.arxiv_2604_03086.multiStepPredictedStateVec`,
  `Papers.arxiv_2604_03086.norm_liftedFeatureVec_sub_matPow_mulVec_le`,
  `Papers.arxiv_2604_03086.norm_iter_sub_multiStepPredictedStateVec_le`,
  `Papers.arxiv_2604_03086.norm_iter_sub_multiStepPredictedStateVec_combined_le`

## Source correspondence

* Section III-B, Proposition 1 (`\label{prop1}`, Eq. (23) `\label{eq:prop3}`,
  `main.tex:1048–1063`): `centerCoordMatrix`, `reconstructedStateVec`, `predictedNextStateVec`,
  `stateReconstructionLipschitzConst`,
  `norm_exactDiscretizedStep_sub_predictedNextStateVec_le`,
  `norm_exactDiscretizedStep_sub_predictedNextStateVec_combined_le`,
  `norm_exactDiscretizedStep_sub_predictedNextStateVec_wendlandKernel1_le`.
* Appendix V-C (Eqs. (43)–(44), `main.tex:1523–1550`):
  `reconstructedStateVec_eq_nodalProjection_coords`, `reconstructedStateVec_center`,
  `statePredictionError_eq_sum`, `norm_reconstructedStateVec_sub_le`,
  `norm_sub_reconstructedStateVec_le_infDist`, `norm_sub_reconstructedStateVec_le`.
* Section III-B, Remark 2 (`main.tex:1073–1075`): `multiStepPredictedStateVec`,
  `liftedFeatureVec_iter_sub_matPow_mulVec_eq_sum`, `norm_liftedFeatureVec_sub_matPow_mulVec_le`,
  `norm_iter_sub_multiStepPredictedStateVec_le`,
  `norm_iter_sub_multiStepPredictedStateVec_combined_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03086

open Set Function Filter ContinuousMap ContinuousLinearMap InnerProductSpace
open scoped Topology InnerProductSpace Matrix Matrix.Norms.L2Operator
open scoped Papers.arxiv_2604_03086

private lemma rkhs_kernel_comm {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H α ℝ] (x y : α) :
    RKHS.kernel H x y 1 = RKHS.kernel H y x 1 := by
  have h1 : RKHS.kernel H x y 1 = ⟪RKHS.kernel H x y 1, (1 : ℝ)⟫_ℝ := by simp
  have h2 : RKHS.kernel H y x 1 = ⟪RKHS.kernel H y x 1, (1 : ℝ)⟫_ℝ := by simp
  rw [h1, h2, RKHS.kernel_inner, RKHS.kernel_inner, real_inner_comm]

/-! ### 1. Kernel State Reconstruction and One-Step Prediction (`main.tex:1048–1063, 1523–1550`) -/

/-- Center coordinate matrix $\mathbf{C} := [z_1 \ \cdots \ z_p] \in \mathbb{R}^{nM \times p}$
(`main.tex:1053`). -/
def centerCoordMatrix {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n) :
    Matrix (Fin M × Fin n) (Fin p) ℝ := fun idx ℓ ↦ zCenter ℓ idx

theorem centerCoordMatrix_def {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n) :
    centerCoordMatrix zCenter = fun idx ℓ ↦ zCenter ℓ idx := by rfl

@[simp, grind =]
theorem centerCoordMatrix_apply {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (idx : Fin M × Fin n) (ℓ : Fin p) : centerCoordMatrix zCenter idx ℓ = zCenter ℓ idx := by rfl

/-- Reconstructed discretized state vector
$\hat{z} := \mathbf{C} K_{\mathds{X}}^{-1} \boldsymbol{\Psi}(z) \in \mathbb{R}^{nM}$
(Proposition 1, `main.tex:1051, 1534`). -/
noncomputable def reconstructedStateVec {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (z : DiscretizedSpace M n) : DiscretizedSpace M n :=
  WithLp.toLp 2 ((centerCoordMatrix zCenter * Kinv).mulVec (liftedFeatureVec Ψ z).ofLp)

theorem reconstructedStateVec_def {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (z : DiscretizedSpace M n) :
    reconstructedStateVec zCenter Kinv Ψ z =
      WithLp.toLp 2 ((centerCoordMatrix zCenter * Kinv).mulVec (liftedFeatureVec Ψ z).ofLp) := by
  rfl

@[simp, grind =]
theorem reconstructedStateVec_apply {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (z : DiscretizedSpace M n) (idx : Fin M × Fin n) :
    reconstructedStateVec zCenter Kinv Ψ z idx =
      ((centerCoordMatrix zCenter * Kinv).mulVec (liftedFeatureVec Ψ z).ofLp) idx := by rfl

/-- **Appendix V-C (`main.tex:1524–1536`)**: When $K_{\mathds{X}}^{-1}$ is symmetric, the $r$-th
coordinate of $\hat{z}$ equals $(\mathcal{I}_{\mathds{X}} g_r)(z)$ for $g_r(w) = w_r$. -/
theorem reconstructedStateVec_eq_nodalProjection_coords {M n p : ℕ} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (hKsymm : Kinv.IsSymm) (z : DiscretizedSpace M n)
    (idx : Fin M × Fin n) :
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    reconstructedStateVec zCenter Kinv (fun ℓ ζ ↦ Ψ ℓ ζ) z idx =
      nodalProjectionElem H zCenter Kinv (fun w ↦ w idx) z := by
  intro Ψ
  rw [reconstructedStateVec_apply, nodalProjectionElem_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.mul_apply]
  have hcoeff : (∑ m : Fin p, centerCoordMatrix zCenter idx m * Kinv m ℓ) =
      Kinv.mulVec (fun r ↦ zCenter r idx) ℓ := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsym : Kinv m ℓ = Kinv ℓ m := congrFun (congrFun hKsymm ℓ) m
    rw [centerCoordMatrix_apply, hsym, mul_comm]
  have hfeat :
      (liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) z).ofLp ℓ = RKHS.kernel H z (zCenter ℓ) 1 := by
    rw [liftedFeatureVec_apply]; dsimp [Ψ]; rw [RKHS.kerFun_apply]
  rw [hcoeff, hfeat]

/-- **Exact center interpolation (`main.tex:1537`)**: If $K_{\mathds{X}} K_{\mathds{X}}^{-1} = I_p$,
then $\hat{z}(z_m) = z_m$ at every center $z_m \in \mathds{X}$. -/
theorem reconstructedStateVec_center {M n p : ℕ}
    (k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ)
    (zCenter : Fin p → DiscretizedSpace M n) (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hKinv : kernelMatrix k zCenter * Kinv = 1) (m : Fin p) :
    let Ψ : Fin p → DiscretizedSpace M n → ℝ := fun ℓ ζ ↦ k ζ (zCenter ℓ)
    reconstructedStateVec zCenter Kinv Ψ (zCenter m) = zCenter m := by
  intro Ψ
  have hKcol : Kinv.mulVec (liftedFeatureVec Ψ (zCenter m)).ofLp =
      fun ℓ ↦ (Kinv * kernelMatrix k zCenter) ℓ m := by
    ext ℓ; rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [liftedFeatureVec_apply, kernelMatrix_apply]
  have hleft : Kinv * kernelMatrix k zCenter = 1 := mul_eq_one_comm.mp hKinv
  ext idx
  rw [reconstructedStateVec_apply, ← Matrix.mulVec_mulVec, hKcol, hleft, Matrix.mulVec, dotProduct]
  simp [Matrix.one_apply, centerCoordMatrix_apply]

/-- One-step predicted state vector
$\hat{z}^+ := \mathbf{C} K_{\mathds{X}}^{-1} \mathbf{A} \boldsymbol{\Psi}(z) \in \mathbb{R}^{nM}$
(Proposition 1, `main.tex:1056`). -/
noncomputable def predictedNextStateVec {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv A : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (z : DiscretizedSpace M n) : DiscretizedSpace M n :=
  WithLp.toLp 2 ((centerCoordMatrix zCenter * Kinv).mulVec (A.mulVec (liftedFeatureVec Ψ z).ofLp))

theorem predictedNextStateVec_def {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv A : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (z : DiscretizedSpace M n) :
    predictedNextStateVec zCenter Kinv A Ψ z =
      WithLp.toLp 2
        ((centerCoordMatrix zCenter * Kinv).mulVec (A.mulVec (liftedFeatureVec Ψ z).ofLp)) := by
  rfl

@[simp, grind =]
theorem predictedNextStateVec_apply {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv A : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (z : DiscretizedSpace M n) (idx : Fin M × Fin n) :
    predictedNextStateVec zCenter Kinv A Ψ z idx =
      ((centerCoordMatrix zCenter * Kinv).mulVec (A.mulVec (liftedFeatureVec Ψ z).ofLp)) idx := by
  rfl

/-- **Appendix V-C (`\label{eq:zp_hatz}`, `main.tex:1544–1549`)**: Two-term decomposition
$z^+ - \hat{z}^+ = (z^+ - \mathbf{C} K_{\mathds{X}}^{-1} \boldsymbol{\Psi}(z^+)) +
\mathbf{C} K_{\mathds{X}}^{-1} \mathbf{r}_\phi$. -/
theorem statePredictionError_eq_sum (τd : ℝ) (M n : ℕ) {p : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv A : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (φ : HistorySpace τd n) :
    let z := samplingCLM τd M n hτ hM φ; let zSucc := exactDiscretizedStep τd M n hτ hM F φ
    zSucc - predictedNextStateVec zCenter Kinv A Ψ z =
      (zSucc - reconstructedStateVec zCenter Kinv Ψ zSucc) +
        WithLp.toLp 2 ((centerCoordMatrix zCenter * Kinv).mulVec
          (surrogateResidualVec τd M n hτ hM F Ψ A φ).ofLp) := by
  intro z zSucc
  rw [predictedNextStateVec_def, reconstructedStateVec_def, surrogateResidualVec_def,
    WithLp.ofLp_sub, WithLp.ofLp_toLp, Matrix.mulVec_sub, WithLp.toLp_sub]; abel

/-! ### 2. Proposition 1: State Reconstruction and One-Step Error (`main.tex:1048–1063`) -/

/-- State reconstruction Lipschitz constant
$B_p := 1 + C_1\,\|\mathbf{C} K_{\mathds{X}}^{-1}\|\,\|\boldsymbol{\Psi}\|_{\mathcal{H}}$
(Proposition 1, `main.tex:1062, 1542`). -/
noncomputable def stateReconstructionLipschitzConst {p M n : ℕ} {H : Type*}
    [NormedAddCommGroup H] (C₁ : ℝ) (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → H) : ℝ :=
  1 + C₁ * ‖centerCoordMatrix zCenter * Kinv‖ * liftedFeatureRkhsNorm Ψ

theorem stateReconstructionLipschitzConst_def {p M n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (C₁ : ℝ) (zCenter : Fin p → DiscretizedSpace M n) (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (Ψ : Fin p → H) :
    stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ =
      1 + C₁ * ‖centerCoordMatrix zCenter * Kinv‖ * liftedFeatureRkhsNorm Ψ := by rfl

theorem stateReconstructionLipschitzConst_nonneg {p M n : ℕ} {H : Type*} [NormedAddCommGroup H]
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → H) :
    0 ≤ stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ := by
  rw [stateReconstructionLipschitzConst_def]
  have hnorm : 0 ≤ liftedFeatureRkhsNorm Ψ := liftedFeatureRkhsNorm_nonneg Ψ; positivity

/-- Lipschitz continuity of $\mathcal{G}(\zeta) = \mathbf{C} K_{\mathds{X}}^{-1}
\boldsymbol{\Psi}(\zeta)$ on $\mathcal{Z}$ (`main.tex:1537–1542`). -/
theorem norm_reconstructedStateVec_sub_le {τd : ℝ} {M n p : ℕ} {γ Lθ C₀ C₁ : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    (zCenter : Fin p → DiscretizedSpace M n) (Kinv : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → H)
    {z₁ z₂ : DiscretizedSpace M n} (hz₁ : z₁ ∈ discretizedDomain τd M n γ Lθ)
    (hz₂ : z₂ ∈ discretizedDomain τd M n γ Lθ) :
    ‖reconstructedStateVec zCenter Kinv (fun ℓ ζ ↦ Ψ ℓ ζ) z₁ -
        reconstructedStateVec zCenter Kinv (fun ℓ ζ ↦ Ψ ℓ ζ) z₂‖ ≤
      C₁ * ‖centerCoordMatrix zCenter * Kinv‖ * liftedFeatureRkhsNorm Ψ * ‖z₁ - z₂‖ := by
  have hsub : reconstructedStateVec zCenter Kinv (fun ℓ ζ ↦ Ψ ℓ ζ) z₁ -
        reconstructedStateVec zCenter Kinv (fun ℓ ζ ↦ Ψ ℓ ζ) z₂ =
      WithLp.toLp 2 ((centerCoordMatrix zCenter * Kinv).mulVec
        (liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) z₁ -
          liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) z₂).ofLp) := by
    rw [reconstructedStateVec_def, reconstructedStateVec_def, WithLp.ofLp_sub, Matrix.mulVec_sub,
      WithLp.toLp_sub]
  have hcomp : ∀ ℓ : Fin p,
      |(liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) z₁ - liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) z₂) ℓ| ≤
        (C₁ * ‖z₁ - z₂‖) * ‖Ψ ℓ‖ := fun ℓ ↦ by
    rw [PiLp.sub_apply, liftedFeatureVec_apply, liftedFeatureVec_apply]
    calc |Ψ ℓ z₁ - Ψ ℓ z₂| ≤ C₁ * ‖Ψ ℓ‖ * blockSupNorm (z₁ - z₂) :=
          abs_rkhs_sub_le_C₁_mul_norm_mul_blockSupNorm hK (Ψ ℓ) hz₁ hz₂
      _ ≤ C₁ * ‖Ψ ℓ‖ * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_left (blockSupNorm_le_norm (z₁ - z₂))
          (mul_nonneg hK.C₁_pos.le (norm_nonneg (Ψ ℓ)))
      _ = (C₁ * ‖z₁ - z₂‖) * ‖Ψ ℓ‖ := by ring
  have hfeat := norm_vec_le_mul_liftedFeatureRkhsNorm Ψ
    (mul_nonneg hK.C₁_pos.le (norm_nonneg (z₁ - z₂))) hcomp
  rw [hsub]
  calc ‖(WithLp.toLp 2 ((centerCoordMatrix zCenter * Kinv).mulVec
          (liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) z₁ -
            liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) z₂).ofLp) : DiscretizedSpace M n)‖
      ≤ ‖centerCoordMatrix zCenter * Kinv‖ * ‖liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) z₁ -
          liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) z₂‖ := Matrix.l2_opNorm_mulVec _ _
    _ ≤ ‖centerCoordMatrix zCenter * Kinv‖ * (C₁ * ‖z₁ - z₂‖ * liftedFeatureRkhsNorm Ψ) :=
        mul_le_mul_of_nonneg_left hfeat (norm_nonneg _)
    _ = C₁ * ‖centerCoordMatrix zCenter * Kinv‖ * liftedFeatureRkhsNorm Ψ * ‖z₁ - z₂‖ := by ring

/-- Pointwise kernel state reconstruction error in terms of $\mathrm{dist}(\zeta, \mathds{X})$
(`main.tex:1537–1542`). -/
theorem norm_sub_reconstructedStateVec_le_infDist {τd : ℝ} {M n p : ℕ} [NeZero p]
    {γ Lθ C₀ C₁ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {zCenter : Fin p → DiscretizedSpace M n}
    (hzCenter : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ)
    (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hKinv : kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter * Kinv = 1)
    {ζ : DiscretizedSpace M n} (hζ : ζ ∈ discretizedDomain τd M n γ Lθ) :
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    ‖ζ - reconstructedStateVec zCenter Kinv (fun ℓ w ↦ Ψ ℓ w) ζ‖ ≤
      stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ *
        Metric.infDist ζ (centerSet zCenter) := by
  intro Ψ
  let k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ := fun x y ↦ RKHS.kernel H y x 1
  have hΨ_eq : (fun ℓ w ↦ Ψ ℓ w) = fun ℓ w ↦ k w (zCenter ℓ) := by
    funext ℓ w; dsimp [Ψ, k]; rw [RKHS.kerFun_apply, rkhs_kernel_comm]
  have hB_pos : 0 < stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ := by
    rw [stateReconstructionLipschitzConst_def]
    have h1 := hK.C₁_pos.le; have h2 := liftedFeatureRkhsNorm_nonneg Ψ; positivity
  have hpt : ∀ ℓ : Fin p, ‖ζ - reconstructedStateVec zCenter Kinv (fun ℓ w ↦ Ψ ℓ w) ζ‖ ≤
      stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ * dist ζ (zCenter ℓ) := fun ℓ ↦ by
    have hcenter : reconstructedStateVec zCenter Kinv (fun m w ↦ Ψ m w) (zCenter ℓ) = zCenter ℓ :=
      hΨ_eq ▸ reconstructedStateVec_center k zCenter Kinv hKinv ℓ
    calc ‖ζ - reconstructedStateVec zCenter Kinv (fun m w ↦ Ψ m w) ζ‖
        = ‖(ζ - zCenter ℓ) + (reconstructedStateVec zCenter Kinv (fun m w ↦ Ψ m w) (zCenter ℓ) -
            reconstructedStateVec zCenter Kinv (fun m w ↦ Ψ m w) ζ)‖ := by
          rw [hcenter, sub_add_sub_cancel]
      _ ≤ ‖ζ - zCenter ℓ‖ + ‖reconstructedStateVec zCenter Kinv (fun m w ↦ Ψ m w) (zCenter ℓ) -
            reconstructedStateVec zCenter Kinv (fun m w ↦ Ψ m w) ζ‖ := norm_add_le _ _
      _ ≤ ‖ζ - zCenter ℓ‖ +
            C₁ * ‖centerCoordMatrix zCenter * Kinv‖ * liftedFeatureRkhsNorm Ψ * ‖zCenter ℓ - ζ‖ :=
          add_le_add le_rfl (norm_reconstructedStateVec_sub_le hK zCenter Kinv Ψ (hzCenter ℓ) hζ)
      _ = stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ * dist ζ (zCenter ℓ) := by
          rw [norm_sub_rev (zCenter ℓ) ζ, ← dist_eq_norm, stateReconstructionLipschitzConst_def]
          ring
  rw [← div_le_iff₀' hB_pos, Metric.le_infDist]
  · intro w hw; rw [centerSet_def] at hw; obtain ⟨ℓ, rfl⟩ := hw
    exact (div_le_iff₀' hB_pos).mpr (hpt ℓ)
  · rw [centerSet_def]; exact Set.range_nonempty zCenter

/-- **Eq. (43) (`\label{eq:Bp}`, `main.tex:1538–1542`)**: Kernel state reconstruction error on
$\mathcal{Z}$ in terms of $h_{\mathds{X}}$:
$\|\zeta - \mathbf{C} K_{\mathds{X}}^{-1} \boldsymbol{\Psi}(\zeta)\| \le B_p\,h_{\mathds{X}}$. -/
theorem norm_sub_reconstructedStateVec_le {τd : ℝ} {M n p : ℕ} [NeZero p] (hM : 2 ≤ M)
    {γ Lθ C₀ C₁ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {zCenter : Fin p → DiscretizedSpace M n}
    (hzCenter : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ)
    (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hKinv : kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter * Kinv = 1)
    {ζ : DiscretizedSpace M n} (hζ : ζ ∈ discretizedDomain τd M n γ Lθ) :
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    ‖ζ - reconstructedStateVec zCenter Kinv (fun ℓ w ↦ Ψ ℓ w) ζ‖ ≤
      stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ *
        centerFillDistance τd M n p γ Lθ zCenter := by
  intro Ψ; have : NeZero M := ⟨by omega⟩
  exact (norm_sub_reconstructedStateVec_le_infDist hK hzCenter Kinv hKinv hζ).trans
    (mul_le_mul_of_nonneg_left (infDist_le_centerFillDistance zCenter hζ)
      (stateReconstructionLipschitzConst_nonneg hK.C₁_pos.le zCenter Kinv Ψ))

/-- **Proposition 1 (General Forward-Invariant Form, Eq. (23) `\label{eq:prop3}`,
`main.tex:1048–1063, 1537–1550`)**. -/
theorem norm_exactDiscretizedStep_sub_predictedNextStateVec_le_of_mapsTo (τd : ℝ) (M n : ℕ)
    {p : ℕ} [NeZero p] (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ C₀ C₁ : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n}
    (hFW : Set.MapsTo F (operationalDomain τd n γ Lθ) (operationalDomain τd n γ Lθ))
    {zCenter : Fin p → DiscretizedSpace M n}
    (hzCenter : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ)
    (Kinv A : Matrix (Fin p) (Fin p) ℝ)
    (hKinv : kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter * Kinv = 1)
    {φ : HistorySpace τd n} (hφ : φ ∈ operationalDomain τd n γ Lθ) :
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let z := samplingCLM τd M n hτ hM φ; let zSucc := exactDiscretizedStep τd M n hτ hM F φ
    ‖zSucc - predictedNextStateVec zCenter Kinv A (fun ℓ w ↦ Ψ ℓ w) z‖ ≤
      stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ *
          centerFillDistance τd M n p γ Lθ zCenter +
        ‖centerCoordMatrix zCenter * Kinv‖ *
          ‖surrogateResidualVec τd M n hτ hM F (fun ℓ w ↦ Ψ ℓ w) A φ‖ := by
  intro Ψ z zSucc
  have hzSucc : zSucc ∈ discretizedDomain τd M n γ Lθ := by
    dsimp [zSucc]; rw [exactDiscretizedStep_def]
    exact samplingCLM_mem_discretizedDomain hτ hM (hFW hφ)
  rw [statePredictionError_eq_sum τd M n hτ hM F zCenter Kinv A (fun ℓ w ↦ Ψ ℓ w) φ]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_sub_reconstructedStateVec_le hM hK hzCenter Kinv hKinv hzSucc)
    (Matrix.l2_opNorm_mulVec _ _))

/-- **Proposition 1 (`\label{prop1}`, Eq. (23) `\label{eq:prop3}`, `main.tex:1048–1063`)**:
Under Assumption 1 and nonsingularity of $K_{\mathds{X}}$,
$\|z^+ - \hat{z}^+\| \le B_p\,h_{\mathds{X}} +
  \|\mathbf{C} K_{\mathds{X}}^{-1}\|\,\|\mathbf{r}_\phi\|$. -/
theorem norm_exactDiscretizedStep_sub_predictedNextStateVec_le {τd : ℝ} {M n p : ℕ} [NeZero p]
    (hM : 2 ≤ M) {Ω : Set (HistorySpace τd n)} {γ Lθ tf tW Δ C₀ C₁ : ℝ}
    {Φ : ℝ → HistorySpace τd n → HistorySpace τd n} (hΦ : IsForwardInvariantSemiflow Ω γ Lθ tf tW Φ)
    (hΔ : Δ ∈ Set.Ioc 0 tf) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n} (hF_eq : F = Φ Δ)
    {zCenter : Fin p → DiscretizedSpace M n}
    (hzCenter : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ)
    (hKunit : IsUnit (kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter))
    (A : Matrix (Fin p) (Fin p) ℝ) {φ : HistorySpace τd n}
    (hφ : φ ∈ operationalDomain τd n γ Lθ) :
    let k := fun x y ↦ RKHS.kernel H y x 1; let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let Kinv := (kernelMatrix k zCenter)⁻¹; let z := samplingCLM τd M n hΦ.τd_pos hM φ
    let zSucc := exactDiscretizedStep τd M n hΦ.τd_pos hM F φ
    ‖zSucc - predictedNextStateVec zCenter Kinv A (fun ℓ w ↦ Ψ ℓ w) z‖ ≤
      stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ *
          centerFillDistance τd M n p γ Lθ zCenter +
        ‖centerCoordMatrix zCenter * Kinv‖ *
          ‖surrogateResidualVec τd M n hΦ.τd_pos hM F (fun ℓ w ↦ Ψ ℓ w) A φ‖ :=
  norm_exactDiscretizedStep_sub_predictedNextStateVec_le_of_mapsTo τd M n hΦ.τd_pos hM hK
    (hF_eq ▸ hΦ.mapsTo_step ⟨hΔ.1.le, hΔ.2⟩) hzCenter _ _
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hKunit)) hφ

/-- **Combined Proposition 1 + Theorem 1 State-Space Error Bound (`main.tex:1060–1072`)**. -/
theorem norm_exactDiscretizedStep_sub_predictedNextStateVec_combined_le {τd : ℝ} {M n p d : ℕ}
    [NeZero p] (hM : 2 ≤ M) {Ω : Set (HistorySpace τd n)} {γ Lθ tf tW Δ LF DbarF ρ Lk C₀ C₁ : ℝ}
    (hLk : 0 ≤ Lk) {Φ : ℝ → HistorySpace τd n → HistorySpace τd n}
    (hΦ : IsForwardInvariantSemiflow Ω γ Lθ tf tW Φ) (hΔ : Δ ∈ Set.Ioc 0 tf) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n} (hF_eq : F = Φ Δ)
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F) {zCenter : Fin p → DiscretizedSpace M n}
    {φNbr : Fin p → Fin d → HistorySpace τd n}
    (hφNbr : ∀ ℓ : Fin p, ∀ j : Fin d, φNbr ℓ j ∈ operationalDomain τd n γ Lθ)
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter
      (fun ℓ j ↦ samplingCLM τd M n hΦ.τd_pos hM (φNbr ℓ j)))
    (hKunit : IsUnit (kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter))
    (hkLip : ∀ ζ ∈ discretizedDomain τd M n γ Lθ, ∀ y₁ y₂ : DiscretizedSpace M n,
      |RKHS.kernel H y₁ ζ 1 - RKHS.kernel H y₂ ζ 1| ≤ Lk * ‖y₁ - y₂‖)
    {φ : HistorySpace τd n} (hφ : φ ∈ operationalDomain τd n γ Lθ) :
    let k := fun x y ↦ RKHS.kernel H y x 1; let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let zNbr := fun ℓ j ↦ samplingCLM τd M n hΦ.τd_pos hM (φNbr ℓ j)
    let Fhat := fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ)
      (fun j ↦ exactDiscretizedStep τd M n hΦ.τd_pos hM F (φNbr ℓ j))
    let Kinv := (kernelMatrix k zCenter)⁻¹; let Zbar := maxDesignPinvNorm zCenter zNbr
    let A := dataSurrogateMatrix k zCenter Fhat Kinv
    let z := samplingCLM τd M n hΦ.τd_pos hM φ
    let zSucc := exactDiscretizedStep τd M n hΦ.τd_pos hM F φ
    ‖zSucc - predictedNextStateVec zCenter Kinv A (fun ℓ w ↦ Ψ ℓ w) z‖ ≤
      stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ *
          centerFillDistance τd M n p γ Lθ zCenter +
        ‖centerCoordMatrix zCenter * Kinv‖ *
          (totalDiscretizationErrorConst C₀ C₁ d M p Lk LF Lθ Zbar Ψ Kinv * gridSpacing τd M +
            interpolationErrorConst C₀ C₁ LF p Ψ Kinv * centerFillDistance τd M n p γ Lθ zCenter +
            regressionErrorConst C₀ d p Lk Zbar (inducedFlowHessianBound M DbarF) Ψ Kinv *
              ρ ^ 2) := by
  intro k Ψ zNbr Fhat Kinv Zbar A z zSucc
  have hprop := norm_exactDiscretizedStep_sub_predictedNextStateVec_le hM hΦ hΔ hK hF_eq
    hDesign.centers_mem hKunit A hφ
  have hthm := norm_surrogateResidualVec_le hM hLk hΦ hΔ hK hF_eq hF hφNbr hDesign hKunit hkLip hφ
  dsimp only at hprop hthm
  exact hprop.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hthm (norm_nonneg _)))

/-- **Proposition 1 + Theorem 1 specialized to `wendlandKernel1 M n` on `WendlandRKHS`
(`main.tex:621–627, 1001–1072`)**. -/
theorem norm_exactDiscretizedStep_sub_predictedNextStateVec_wendlandKernel1_le {τd : ℝ}
    {M n p d : ℕ} [NeZero p] (hM : 2 ≤ M) (hn : 1 ≤ n) {Ω : Set (HistorySpace τd n)}
    {γ Lθ tf tW Δ LF DbarF ρ : ℝ} {Φ : ℝ → HistorySpace τd n → HistorySpace τd n}
    (hΦ : IsForwardInvariantSemiflow Ω γ Lθ tf tW Φ) (hΔ : Δ ∈ Set.Ioc 0 tf)
    {F : HistorySpace τd n → HistorySpace τd n} (hF_eq : F = Φ Δ)
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F) {zCenter : Fin p → DiscretizedSpace M n}
    {φNbr : Fin p → Fin d → HistorySpace τd n}
    (hφNbr : ∀ ℓ : Fin p, ∀ j : Fin d, φNbr ℓ j ∈ operationalDomain τd n γ Lθ)
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter
      (fun ℓ j ↦ samplingCLM τd M n hΦ.τd_pos hM (φNbr ℓ j)))
    {φ : HistorySpace τd n} (hφ : φ ∈ operationalDomain τd n γ Lθ) :
    let H := WendlandRKHS M n (Nat.le_of_succ_le hM) hn
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let zNbr := fun ℓ j ↦ samplingCLM τd M n hΦ.τd_pos hM (φNbr ℓ j)
    let Fhat := fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ)
      (fun j ↦ exactDiscretizedStep τd M n hΦ.τd_pos hM F (φNbr ℓ j))
    let Kinv := (kernelMatrix (wendlandKernel1 M n) zCenter)⁻¹
    let Zbar := maxDesignPinvNorm zCenter zNbr
    let A := dataSurrogateMatrix (wendlandKernel1 M n) zCenter Fhat Kinv
    let z := samplingCLM τd M n hΦ.τd_pos hM φ
    let zSucc := exactDiscretizedStep τd M n hΦ.τd_pos hM F φ
    ‖zSucc - predictedNextStateVec zCenter Kinv A
        (fun ℓ ζ ↦ wendlandKernel1 M n (zCenter ℓ) ζ) z‖ ≤
      stateReconstructionLipschitzConst (wendlandLipConst M n) zCenter Kinv Ψ *
          centerFillDistance τd M n p γ Lθ zCenter +
        ‖centerCoordMatrix zCenter * Kinv‖ *
          (totalDiscretizationErrorConst 1 (wendlandLipConst M n) d M p
              (wendlandKernelLipConst M n) LF Lθ Zbar Ψ Kinv * gridSpacing τd M +
            interpolationErrorConst 1 (wendlandLipConst M n) LF p Ψ Kinv *
              centerFillDistance τd M n p γ Lθ zCenter +
            regressionErrorConst 1 d p (wendlandKernelLipConst M n) Zbar
              (inducedFlowHessianBound M DbarF) Ψ Kinv * ρ ^ 2) := by
  intro H Ψ zNbr Fhat Kinv Zbar A z zSucc
  have hM₁ : 1 ≤ M := Nat.le_of_succ_le hM
  have hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ 1 (wendlandLipConst M n) H :=
    hasBoundedLipschitzKernelFeatures_wendlandKernel1 hM₁ (wendlandRKHS_kernel hM₁ hn)
  have hk_eq : (fun x y ↦ RKHS.kernel H y x 1) = wendlandKernel1 M n := by
    funext x y; rw [wendlandRKHS_kernel hM₁ hn, wendlandKernel1_comm]
  have hΨ_eq : (fun ℓ ζ ↦ Ψ ℓ ζ) = fun ℓ ζ ↦ wendlandKernel1 M n (zCenter ℓ) ζ := by
    funext ℓ ζ; dsimp [Ψ]; rw [RKHS.kerFun_apply, wendlandRKHS_kernel hM₁ hn, wendlandKernel1_comm]
  have hKunit : IsUnit (kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter) := by
    rw [hk_eq]; exact isUnit_kernelMatrix_wendlandKernel1 hM₁ hn hDesign.centers_injective
  have hprop := norm_exactDiscretizedStep_sub_predictedNextStateVec_le hM hΦ hΔ hK hF_eq
    hDesign.centers_mem hKunit A hφ
  have hthm := norm_surrogateResidualVec_wendlandKernel1_le hM hn hΦ hΔ hF_eq hF hφNbr hDesign hφ
  dsimp only at hprop hthm; rw [hk_eq, hΨ_eq] at hprop
  exact hprop.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hthm (norm_nonneg _)))

/-! ### 3. Remark 2: Multi-Step Lifted & State-Space Propagation (`main.tex:1073–1075`) -/

/-- $k$-step predicted discretized state vector
$\hat{z}_k := \mathbf{C} K_{\mathds{X}}^{-1} \mathbf{A}^k \boldsymbol{\Psi}(z_0) \in
\mathbb{R}^{nM}$ (Remark 2, `main.tex:1073–1075, 1196`). -/
noncomputable def multiStepPredictedStateVec {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv A : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ) (k : ℕ)
    (z₀ : DiscretizedSpace M n) : DiscretizedSpace M n :=
  WithLp.toLp 2
    ((centerCoordMatrix zCenter * Kinv).mulVec ((A ^ k).mulVec (liftedFeatureVec Ψ z₀).ofLp))

theorem multiStepPredictedStateVec_def {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv A : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ) (k : ℕ)
    (z₀ : DiscretizedSpace M n) :
    multiStepPredictedStateVec zCenter Kinv A Ψ k z₀ =
      WithLp.toLp 2 ((centerCoordMatrix zCenter * Kinv).mulVec
        ((A ^ k).mulVec (liftedFeatureVec Ψ z₀).ofLp)) := by rfl

@[simp, grind =]
theorem multiStepPredictedStateVec_apply {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv A : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ) (k : ℕ)
    (z₀ : DiscretizedSpace M n) (idx : Fin M × Fin n) :
    multiStepPredictedStateVec zCenter Kinv A Ψ k z₀ idx =
      ((centerCoordMatrix zCenter * Kinv).mulVec
        ((A ^ k).mulVec (liftedFeatureVec Ψ z₀).ofLp)) idx := by rfl

@[simp, grind =]
theorem multiStepPredictedStateVec_zero {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv A : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (z₀ : DiscretizedSpace M n) :
    multiStepPredictedStateVec zCenter Kinv A Ψ 0 z₀ = reconstructedStateVec zCenter Kinv Ψ z₀ := by
  ext idx; simp [multiStepPredictedStateVec_apply, reconstructedStateVec_apply]

@[simp, grind =]
theorem multiStepPredictedStateVec_one {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv A : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (z₀ : DiscretizedSpace M n) :
    multiStepPredictedStateVec zCenter Kinv A Ψ 1 z₀ =
      predictedNextStateVec zCenter Kinv A Ψ z₀ := by
  ext idx; simp [multiStepPredictedStateVec_apply, predictedNextStateVec_apply]

theorem multiStepPredictedStateVec_succ {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (Kinv A : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → DiscretizedSpace M n → ℝ) (k : ℕ)
    (z₀ : DiscretizedSpace M n) :
    multiStepPredictedStateVec zCenter Kinv A Ψ (k + 1) z₀ =
      WithLp.toLp 2 ((centerCoordMatrix zCenter * Kinv).mulVec
        (A.mulVec ((A ^ k).mulVec (liftedFeatureVec Ψ z₀).ofLp))) := by
  rw [multiStepPredictedStateVec_def, pow_succ']; congr 2; exact (Matrix.mulVec_mulVec _ _ _).symm

/-- **Remark 2 (`main.tex:1073–1075`)**: Multi-step lifted error telescoping identity
$\boldsymbol{\Psi}(z_k) - \mathbf{A}^k \boldsymbol{\Psi}(z_0) =
\sum_{m=0}^{k-1} \mathbf{A}^{k-1-m} \mathbf{r}_{\phi_m}$. -/
theorem liftedFeatureVec_iter_sub_matPow_mulVec_eq_sum (τd : ℝ) (M n : ℕ) {p : ℕ}
    (hτ : 0 < τd) (hM : 2 ≤ M) (F : HistorySpace τd n → HistorySpace τd n)
    (Ψ : Fin p → DiscretizedSpace M n → ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (k : ℕ) (φ₀ : HistorySpace τd n) :
    liftedFeatureVec Ψ (samplingCLM τd M n hτ hM (F^[k] φ₀)) -
        WithLp.toLp 2 ((A ^ k).mulVec (liftedFeatureVec Ψ (samplingCLM τd M n hτ hM φ₀)).ofLp) =
      ∑ m : Fin k, WithLp.toLp 2 ((A ^ (k - 1 - m.1)).mulVec
        (surrogateResidualVec τd M n hτ hM F Ψ A (F^[m.1] φ₀)).ofLp) := by
  induction k with
  | zero => ext ℓ; simp
  | succ k ih =>
    let v : ℕ → EuclideanSpace ℝ (Fin p) :=
      fun j ↦ liftedFeatureVec Ψ (samplingCLM τd M n hτ hM (F^[j] φ₀))
    let r : ℕ → EuclideanSpace ℝ (Fin p) :=
      fun j ↦ surrogateResidualVec τd M n hτ hM F Ψ A (F^[j] φ₀)
    have hrk : r k = v (k + 1) - WithLp.toLp 2 (A.mulVec (v k).ofLp) := by
      simp only [r, v, surrogateResidualVec_def, exactDiscretizedStep_def,
        Function.iterate_succ_apply']
    have hsplit : v (k + 1) - WithLp.toLp 2 ((A ^ (k + 1)).mulVec (v 0).ofLp) =
        WithLp.toLp 2 (A.mulVec (v k - WithLp.toLp 2 ((A ^ k).mulVec (v 0).ofLp)).ofLp) + r k := by
      rw [hrk, WithLp.ofLp_sub, WithLp.ofLp_toLp, Matrix.mulVec_sub, WithLp.toLp_sub, pow_succ',
        ← Matrix.mulVec_mulVec]; abel
    have hih : v k - WithLp.toLp 2 ((A ^ k).mulVec (v 0).ofLp) =
        ∑ m : Fin k, WithLp.toLp 2 ((A ^ (k - 1 - m.1)).mulVec (r m.1).ofLp) := ih
    have hmul_sum : WithLp.toLp 2 (A.mulVec (∑ m : Fin k,
          WithLp.toLp 2 ((A ^ (k - 1 - m.1)).mulVec (r m.1).ofLp)).ofLp) =
        ∑ m : Fin k, WithLp.toLp 2 ((A ^ (k + 1 - 1 - m.1)).mulVec (r m.1).ofLp) := by
      rw [WithLp.ofLp_sum, Matrix.mulVec_sum, WithLp.toLp_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, ← pow_succ',
        show (k - 1 - m.1) + 1 = k + 1 - 1 - m.1 by omega]
    have hlast : r k = WithLp.toLp 2
        ((A ^ (k + 1 - 1 - (Fin.last k).1)).mulVec (r (Fin.last k).1).ofLp) := by
      have h0 : k + 1 - 1 - (Fin.last k).1 = 0 := by simp
      rw [h0, pow_zero, Matrix.one_mulVec, WithLp.toLp_ofLp]; rfl
    change v (k + 1) - WithLp.toLp 2 ((A ^ (k + 1)).mulVec (v 0).ofLp) =
      ∑ m : Fin (k + 1), WithLp.toLp 2 ((A ^ (k + 1 - 1 - m.1)).mulVec (r m.1).ofLp)
    rw [Fin.sum_univ_castSucc, hsplit, hih, hmul_sum, hlast]; rfl

/-- **Remark 2 (`main.tex:1073–1075`)**: Multi-step lifted surrogate norm bound
$\|\boldsymbol{\Psi}(z_k) - \mathbf{A}^k \boldsymbol{\Psi}(z_0)\| \le
\sum_{m=0}^{k-1} \|\mathbf{A}^{k-1-m}\|\,\|\mathbf{r}_{\phi_m}\|$. -/
theorem norm_liftedFeatureVec_sub_matPow_mulVec_le (τd : ℝ) (M n : ℕ) {p : ℕ}
    (hτ : 0 < τd) (hM : 2 ≤ M) (F : HistorySpace τd n → HistorySpace τd n)
    (Ψ : Fin p → DiscretizedSpace M n → ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (k : ℕ) (φ₀ : HistorySpace τd n) :
    ‖liftedFeatureVec Ψ (samplingCLM τd M n hτ hM (F^[k] φ₀)) -
        WithLp.toLp 2 ((A ^ k).mulVec (liftedFeatureVec Ψ (samplingCLM τd M n hτ hM φ₀)).ofLp)‖ ≤
      ∑ m : Fin k,
        ‖A ^ (k - 1 - m.1)‖ * ‖surrogateResidualVec τd M n hτ hM F Ψ A (F^[m.1] φ₀)‖ := by
  rw [liftedFeatureVec_iter_sub_matPow_mulVec_eq_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ Matrix.l2_opNorm_mulVec _ _)

/-- **Remark 2 (`main.tex:1073–1075`)**: Multi-step state prediction error bound
$\|z_k - \hat{z}_k\| \le B_p\,h_{\mathds{X}} + \|\mathbf{C} K_{\mathds{X}}^{-1}\|
\sum_{m=0}^{k-1} \|\mathbf{A}^{k-1-m}\|\,\|\mathbf{r}_{\phi_m}\|$. -/
theorem norm_iter_sub_multiStepPredictedStateVec_le {τd : ℝ} {M n p : ℕ} [NeZero p]
    (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ C₀ C₁ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n}
    (hFW : Set.MapsTo F (operationalDomain τd n γ Lθ) (operationalDomain τd n γ Lθ))
    {zCenter : Fin p → DiscretizedSpace M n}
    (hzCenter : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ)
    (Kinv A : Matrix (Fin p) (Fin p) ℝ)
    (hKinv : kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter * Kinv = 1)
    (k : ℕ) {φ₀ : HistorySpace τd n} (hφ₀ : φ₀ ∈ operationalDomain τd n γ Lθ) :
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let z₀ := samplingCLM τd M n hτ hM φ₀; let zk := samplingCLM τd M n hτ hM (F^[k] φ₀)
    ‖zk - multiStepPredictedStateVec zCenter Kinv A (fun ℓ w ↦ Ψ ℓ w) k z₀‖ ≤
      stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ *
          centerFillDistance τd M n p γ Lθ zCenter +
        ‖centerCoordMatrix zCenter * Kinv‖ *
          ∑ m : Fin k, ‖A ^ (k - 1 - m.1)‖ *
            ‖surrogateResidualVec τd M n hτ hM F (fun ℓ w ↦ Ψ ℓ w) A (F^[m.1] φ₀)‖ := by
  intro Ψ z₀ zk
  let Ψf : Fin p → DiscretizedSpace M n → ℝ := fun ℓ w ↦ Ψ ℓ w
  have hzk : zk ∈ discretizedDomain τd M n γ Lθ :=
    samplingCLM_mem_discretizedDomain hτ hM (hFW.iterate k hφ₀)
  have hdecomp : zk - multiStepPredictedStateVec zCenter Kinv A Ψf k z₀ =
      (zk - reconstructedStateVec zCenter Kinv Ψf zk) +
        WithLp.toLp 2 ((centerCoordMatrix zCenter * Kinv).mulVec
          (liftedFeatureVec Ψf zk -
            WithLp.toLp 2 ((A ^ k).mulVec (liftedFeatureVec Ψf z₀).ofLp)).ofLp) := by
    rw [multiStepPredictedStateVec_def, reconstructedStateVec_def, WithLp.ofLp_sub,
      WithLp.ofLp_toLp, Matrix.mulVec_sub, WithLp.toLp_sub]; abel
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_sub_reconstructedStateVec_le hM hK hzCenter Kinv hKinv hzk)
    ((Matrix.l2_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_left
      (norm_liftedFeatureVec_sub_matPow_mulVec_le τd M n hτ hM F Ψf A k φ₀) (norm_nonneg _))))

/-- **Remark 2 (Combined Multi-Step State-Space Bound, `main.tex:1073–1075`)**:
combining `norm_iter_sub_multiStepPredictedStateVec_le` with Theorem 1 under Assumptions 1–3. -/
theorem norm_iter_sub_multiStepPredictedStateVec_combined_le {τd : ℝ} {M n p d : ℕ} [NeZero p]
    (hM : 2 ≤ M) {Ω : Set (HistorySpace τd n)} {γ Lθ tf tW Δ LF DbarF ρ Lk C₀ C₁ : ℝ}
    (hLk : 0 ≤ Lk) {Φ : ℝ → HistorySpace τd n → HistorySpace τd n}
    (hΦ : IsForwardInvariantSemiflow Ω γ Lθ tf tW Φ) (hΔ : Δ ∈ Set.Ioc 0 tf) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n} (hF_eq : F = Φ Δ)
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F) {zCenter : Fin p → DiscretizedSpace M n}
    {φNbr : Fin p → Fin d → HistorySpace τd n}
    (hφNbr : ∀ ℓ : Fin p, ∀ j : Fin d, φNbr ℓ j ∈ operationalDomain τd n γ Lθ)
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter
      (fun ℓ j ↦ samplingCLM τd M n hΦ.τd_pos hM (φNbr ℓ j)))
    (hKunit : IsUnit (kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter))
    (hkLip : ∀ ζ ∈ discretizedDomain τd M n γ Lθ, ∀ y₁ y₂ : DiscretizedSpace M n,
      |RKHS.kernel H y₁ ζ 1 - RKHS.kernel H y₂ ζ 1| ≤ Lk * ‖y₁ - y₂‖)
    (k : ℕ) {φ₀ : HistorySpace τd n} (hφ₀ : φ₀ ∈ operationalDomain τd n γ Lθ) :
    let kFn := fun x y ↦ RKHS.kernel H y x 1
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let zNbr := fun ℓ j ↦ samplingCLM τd M n hΦ.τd_pos hM (φNbr ℓ j)
    let Fhat := fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ)
      (fun j ↦ exactDiscretizedStep τd M n hΦ.τd_pos hM F (φNbr ℓ j))
    let Kinv := (kernelMatrix kFn zCenter)⁻¹; let Zbar := maxDesignPinvNorm zCenter zNbr
    let A := dataSurrogateMatrix kFn zCenter Fhat Kinv
    ‖samplingCLM τd M n hΦ.τd_pos hM (F^[k] φ₀) -
        multiStepPredictedStateVec zCenter Kinv A (fun ℓ w ↦ Ψ ℓ w) k
          (samplingCLM τd M n hΦ.τd_pos hM φ₀)‖ ≤
      stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ *
          centerFillDistance τd M n p γ Lθ zCenter +
        ‖centerCoordMatrix zCenter * Kinv‖ *
          ((∑ m : Fin k, ‖A ^ (k - 1 - m.1)‖) *
            (totalDiscretizationErrorConst C₀ C₁ d M p Lk LF Lθ Zbar Ψ Kinv * gridSpacing τd M +
              interpolationErrorConst C₀ C₁ LF p Ψ Kinv * centerFillDistance τd M n p γ Lθ zCenter +
              regressionErrorConst C₀ d p Lk Zbar (inducedFlowHessianBound M DbarF) Ψ Kinv *
                ρ ^ 2)) := by
  intro kFn Ψ zNbr Fhat Kinv Zbar A
  have hFW : Set.MapsTo F (operationalDomain τd n γ Lθ) (operationalDomain τd n γ Lθ) :=
    hF_eq ▸ hΦ.mapsTo_step ⟨hΔ.1.le, hΔ.2⟩
  have hKinv : kernelMatrix kFn zCenter * Kinv = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hKunit)
  have hprop := norm_iter_sub_multiStepPredictedStateVec_le hΦ.τd_pos hM hK hFW
    hDesign.centers_mem Kinv A hKinv k hφ₀
  dsimp only at hprop
  refine hprop.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
    (norm_surrogateResidualVec_le hM hLk hΦ hΔ hK hF_eq hF hφNbr hDesign hKunit hkLip
      (hFW.iterate m.1 hφ₀)) (norm_nonneg _)

end Papers.arxiv_2604_03086
