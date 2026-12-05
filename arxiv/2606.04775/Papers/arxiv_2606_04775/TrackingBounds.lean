module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihoon Hong, Alice Chan, Qiyue Dai, Julian
   Skifstad, Glen Chou, "Activation Steering of Video Generation Models via Reduced-Order Linear
   Optimal Control", arXiv:2606.04775 (v1), https://arxiv.org/abs/2606.04775. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.NonlinearTracking
public import Papers.arxiv_2606_04775.LatentReduction

/-!
# Projection-Calibrated Setpoint and Closed-Loop LA-LQR Tracking Bounds

Theoretical tracking analysis for Latent Activation Linear-Quadratic Regulation (LA-LQR) under
row-orthonormal dimensionality reduction (`arXiv:2606.04775v1`), proved under standard Lean
axioms:

1. **Projection-calibrated linear feature setpoints**: symmetry of `retainedProjector`, identities
   relating `projectionRetentionFactor` to retained-subspace norms and square-root captured
   mean-contrast energy, exact decomposition of raw feature strength into latent feature strength
   plus discarded null-space loss, calibrated latent setpoint error bounds, and empirical
   null-calibration dataset bounds.
2. **Latent closed-loop tracking under projection loss**: exact decomposition of projected raw
   dynamics via `projectedStepMap` and `projectedNullDiscrepancy`, intermediate unrolled remainder
   bounds, trajectory-in-neighborhood quadratic Taylor tracking bounds, and inductive closed-ball
   invariance bounds from local derivative Lipschitzness.
3. **Raw linear feature setpoint tracking by LA-LQR**: sharp directional raw-space tracking bounds
   in row-matrix operator-norm and transpose-vector Euclidean-norm forms, inductive closed-ball
   invariance corollaries, and exact-subspace specialization when the raw feature direction lies
   in the projection row space and projected dynamics are exact.

## Main declarations

- `Papers.arxiv_2606_04775.retainedProjector_isSymm`,
  `Papers.arxiv_2606_04775.projectionRetentionFactor_eq_norm_retainedProjector`,
  `Papers.arxiv_2606_04775.projection_calibrated_latent_mul_eq`,
  `Papers.arxiv_2606_04775.projection_calibrated_strength_eq`,
  `Papers.arxiv_2606_04775.calibratedLatentSetpoint_unitDirection_eq`,
  `Papers.arxiv_2606_04775.projection_calibrated_setpoint_bound`,
  `Papers.arxiv_2606_04775.empiricalNullCalibration_of_const`,
  `Papers.arxiv_2606_04775.abs_nullFeatureLoss_sub_empiricalNullCalibration_le`.
- `Papers.arxiv_2606_04775.projected_exact_dynamics_eq`,
  `Papers.arxiv_2606_04775.latent_tracking_unrolled_remainder_le`,
  `Papers.arxiv_2606_04775.latent_tracking_projection_loss_of_mem`,
  `Papers.arxiv_2606_04775.latent_tracking_projection_loss_of_lipschitz`.
- `Papers.arxiv_2606_04775.raw_lfs_tracking_latent_lqr_of_mem`,
  `Papers.arxiv_2606_04775.raw_lfs_tracking_latent_lqr_transpose_of_mem`,
  `Papers.arxiv_2606_04775.raw_lfs_tracking_latent_lqr_of_lipschitz`,
  `Papers.arxiv_2606_04775.projectionRetentionFactor_eq_one_of_mem_range_transpose`,
  `Papers.arxiv_2606_04775.nullFeatureLoss_eq_zero_of_mem_range_transpose`,
  `Papers.arxiv_2606_04775.raw_lfs_tracking_exact_subspace`.

## Source correspondence

Compiled `arxiv.tex` (`arXiv:2606.04775v1`):
- `\label{sec:theory}` (L512--528): `retainedProjector_isSymm`,
  `projectionRetentionFactor_eq_norm_retainedProjector` (together with
  `retainedProjector_mul_self`, `norm_toLp_unitDirection`,
  `projectionRetentionFactor_eq_sqrt_capturedMeanEnergy`, and
  `norm_toLp_projectedFeatureDirection` in `LatentReduction.lean`).
- Lemma 4.1 (`\label{lem:projection_calibrated_lfs}`, L530--571) and Lemma A.1
  (`\label{lem:projection_calibrated_lfs_app}`, L872--931):
  `projection_calibrated_latent_mul_eq`, `projection_calibrated_strength_eq`,
  `calibratedLatentSetpoint_unitDirection_eq`, `projection_calibrated_setpoint_bound`,
  `empiricalNullCalibration_of_const`, `abs_nullFeatureLoss_sub_empiricalNullCalibration_le`.
- Equation (22) (`\label{eq:projected_exact_dynamics}`, L576--586), Theorem 4.2
  (`\label{thm:latent_tracking_projection_loss}`,
  L575--642), and Theorem A.2 (`\label{thm:app_latent_tracking_projection_loss}`, L934--1034):
  `projected_exact_dynamics_eq`, `latent_tracking_unrolled_remainder_le`,
  `latent_tracking_projection_loss_of_mem`, `latent_tracking_projection_loss_of_lipschitz`.
- Corollary 4.3 (`\label{cor:raw_lfs_tracking_latent_lqr}`,
  L645--696) and Corollary A.3 (`\label{cor:app_raw_lfs_tracking_latent_lqr}`, L1036--1103):
  `raw_lfs_tracking_latent_lqr_of_mem`, `raw_lfs_tracking_latent_lqr_transpose_of_mem`,
  `raw_lfs_tracking_latent_lqr_of_lipschitz`,
  `projectionRetentionFactor_eq_one_of_mem_range_transpose`,
  `nullFeatureLoss_eq_zero_of_mem_range_transpose`, `raw_lfs_tracking_exact_subspace`.

## Formalization Notes

Theorem 4.2 and Corollary 4.3 assume the quadratic Taylor remainder bound only in a
local neighborhood of the nominal trajectory (L602--611) without requiring the perturbed
closed-loop trajectory to remain inside that neighborhood across `1 ≤ i < s`. Both sharp repairs
(explicit neighborhood membership across `1 ≤ i < s` and inductive closed-ball invariance under
local derivative Lipschitzness) are proved here, and the counterexample is formalized in
`TrackingExamples.lean`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_04775

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Projection-Calibrated Linear Feature Setpoints -/

section ProjectionCalibration

/-- The retained-subspace projector `Π = Pᵀ P` is symmetric for any matrix `P`. -/
theorem retainedProjector_isSymm {dLat dAct : Type*} [Fintype dLat]
    (P : Matrix dLat dAct ℝ) : (retainedProjector P).IsSymm :=
  retainedProjector_transpose P

/-- Under row-orthonormality `P Pᵀ = I`, the projection retention factor `‖P v‖₂` equals the
Euclidean norm `‖Π v‖₂` of the orthogonal projection onto the retained subspace. -/
theorem projectionRetentionFactor_eq_norm_retainedProjector
    {dLat dAct : Type*} [Fintype dLat] [DecidableEq dLat] [Fintype dAct]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) (vx : dAct → ℝ) :
    projectionRetentionFactor P vx = ‖WithLp.toLp 2 (retainedProjector P *ᵥ vx)‖ := by
  rw [norm_toLp_retainedProjector_mulVec hP, projectionRetentionFactor_def]

private lemma retainedProjector_dotProduct_comm {dLat dAct : Type*} [Fintype dLat]
    [Fintype dAct] (P : Matrix dLat dAct ℝ) (u v : dAct → ℝ) :
    (retainedProjector P *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (retainedProjector P *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (retainedProjector_isSymm P).eq, dotProduct_comm]

/-- Scaling the latent feature strength along `projectedFeatureDirection P vx` by
`projectionRetentionFactor P vx` recovers the retained raw inner product `vx ⬝ᵥ (Π x)`. -/
theorem projection_calibrated_latent_mul_eq {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    {P : Matrix dLat dAct ℝ} {vx : dAct → ℝ} (x : dAct → ℝ)
    (hγ : 0 < projectionRetentionFactor P vx) :
    projectionRetentionFactor P vx *
        featureStrength (projectedFeatureDirection P vx) (latentActivation P x) =
      vx ⬝ᵥ (retainedProjector P *ᵥ x) := by
  rw [featureStrength_apply, projectedFeatureDirection_def, latentActivation_eq_mulVec,
    smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← retainedProjector_mulVec,
    retainedProjector_dotProduct_comm]

/-- Exact raw-versus-latent linear feature strength decomposition: for any raw activation `x` and
retained direction `vx` (`0 < projectionRetentionFactor P vx`), the raw feature strength equals
`γ * β^z + η(x)`. -/
theorem projection_calibrated_strength_eq {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    [DecidableEq dAct] {P : Matrix dLat dAct ℝ} {vx : dAct → ℝ} (x : dAct → ℝ)
    (hγ : 0 < projectionRetentionFactor P vx) :
    featureStrength vx x =
      projectionRetentionFactor P vx *
          featureStrength (projectedFeatureDirection P vx) (latentActivation P x) +
        nullFeatureLoss P vx x := by
  rw [projection_calibrated_latent_mul_eq x hγ, featureStrength_apply, nullFeatureLoss_apply,
    ← retainedProjector_mulVec, sub_dotProduct, retainedProjector_dotProduct_comm]
  ring

/-- For `vx = unitDirection μ` (`μ ≠ 0`), the projection-calibrated latent setpoint equals
`(betaXStar - etaBar) / √(capturedMeanEnergy P μ)`. -/
theorem calibratedLatentSetpoint_unitDirection_eq {dLat dAct : Type*} [Fintype dLat]
    [Fintype dAct] (P : Matrix dLat dAct ℝ) {μ : dAct → ℝ} (hμ : μ ≠ 0)
    (betaXStar etaBar : ℝ) :
    calibratedLatentSetpoint betaXStar etaBar
        (projectionRetentionFactor P (unitDirection μ)) =
      (betaXStar - etaBar) / Real.sqrt (capturedMeanEnergy P μ) := by
  rw [projectionRetentionFactor_eq_sqrt_capturedMeanEnergy P hμ, calibratedLatentSetpoint_eq]

/-- Projection-calibrated setpoint error bound: tracking the calibrated latent setpoint
`calibratedLatentSetpoint betaXStar etaBar (projectionRetentionFactor P vx)` bounds the raw-space
setpoint error up to the null-space discrepancy `|nullFeatureLoss P vx x - etaBar|`. -/
theorem projection_calibrated_setpoint_bound {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    [DecidableEq dAct] {P : Matrix dLat dAct ℝ} {vx : dAct → ℝ} (x : dAct → ℝ)
    (betaXStar etaBar : ℝ) (hγ : 0 < projectionRetentionFactor P vx) :
    |featureStrength vx x - betaXStar| ≤
      projectionRetentionFactor P vx *
          |featureStrength (projectedFeatureDirection P vx) (latentActivation P x) -
            calibratedLatentSetpoint betaXStar etaBar (projectionRetentionFactor P vx)| +
        |nullFeatureLoss P vx x - etaBar| := by
  set γ := projectionRetentionFactor P vx
  set βz := featureStrength (projectedFeatureDirection P vx) (latentActivation P x)
  have hdecomp : featureStrength vx x - betaXStar =
      γ * (βz - calibratedLatentSetpoint betaXStar etaBar γ) +
        (nullFeatureLoss P vx x - etaBar) := by
    rw [projection_calibrated_strength_eq x hγ, calibratedLatentSetpoint_eq]
    field_simp [hγ.ne']
    ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul, abs_of_pos hγ]

/-- If the discarded feature component `nullFeatureLoss P vx (xCal p)` equals `c` across a
nonempty calibration dataset (`0 < M`), its empirical average equals `c`. -/
theorem empiricalNullCalibration_of_const {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    [DecidableEq dAct] {M : ℕ} (hM : 0 < M) (P : Matrix dLat dAct ℝ) (vx : dAct → ℝ)
    {xCal : Fin M → dAct → ℝ} {c : ℝ} (hconst : ∀ p : Fin M, nullFeatureLoss P vx (xCal p) = c) :
    empiricalNullCalibration P vx xCal = c := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [empiricalNullCalibration_def, Finset.sum_congr rfl fun p _ ↦ hconst p, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]

/-- Deviation of `nullFeatureLoss P vx x` from the empirical calibration average is bounded by the
mean absolute calibration discrepancy across the `M` calibration samples (`0 < M`). -/
theorem abs_nullFeatureLoss_sub_empiricalNullCalibration_le
    {dLat dAct : Type*} [Fintype dLat] [Fintype dAct] [DecidableEq dAct]
    {M : ℕ} (hM : 0 < M) (P : Matrix dLat dAct ℝ) (vx x : dAct → ℝ)
    (xCal : Fin M → dAct → ℝ) :
    |nullFeatureLoss P vx x - empiricalNullCalibration P vx xCal| ≤
      (M : ℝ)⁻¹ * ∑ p : Fin M, |nullFeatureLoss P vx x - nullFeatureLoss P vx (xCal p)| := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hdiff : nullFeatureLoss P vx x - empiricalNullCalibration P vx xCal =
      (M : ℝ)⁻¹ * ∑ p : Fin M, (nullFeatureLoss P vx x - nullFeatureLoss P vx (xCal p)) := by
    rw [empiricalNullCalibration_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg M))

end ProjectionCalibration

/-! ### Latent Closed-Loop Tracking Under Projection Loss -/

section LatentTracking

/-- Exact projected raw-dynamics decomposition: projecting `x (i + 1) = f i (x i) (u i)` onto
`P (i + 1)` splits into `projectedStepMap` applied to `latentActivation (P i) (x i)` plus
`projectedNullDiscrepancy`. -/
theorem projected_exact_dynamics_eq {dAct dLat dCtrl : Type*} [Fintype dAct] [Fintype dLat]
    (P : ℕ → Matrix dLat dAct ℝ) (f : ℕ → (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ))
    (nBar : ℕ → dAct → ℝ) {x : ℕ → dAct → ℝ} {u : ℕ → dCtrl → ℝ} {i : ℕ}
    (hx : x (i + 1) = f i (x i) (u i)) :
    latentActivation (P (i + 1)) (x (i + 1)) =
      projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (latentActivation (P i) (x i)) (u i) +
        projectedNullDiscrepancy (P (i + 1)) (P i) (f i) (nBar i) (x i) (u i) := by
  ext j
  simp [hx, projectedNullDiscrepancy_apply, latentActivation_eq_mulVec]

/-- Intermediate unrolled closed-loop latent deviation bound in terms of the step-wise Taylor
linearization remainders `Dynamics.nonlinearStepRemainder` and null-space disturbance bounds `ξ i`
over `1 ≤ i < s`. -/
theorem latent_tracking_unrolled_remainder_le
    {dAct dLat dCtrl : Type*} [Fintype dAct] [Fintype dLat] [DecidableEq dLat] [Fintype dCtrl]
    {P : ℕ → Matrix dLat dAct ℝ} {f : ℕ → (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)}
    {nBar : ℕ → dAct → ℝ} {Atilde : ℕ → Matrix dLat dLat ℝ} {Btilde : ℕ → Matrix dLat dCtrl ℝ}
    {K : ℕ → Matrix dCtrl dLat ℝ} {zBar z ω : ℕ → dLat → ℝ} {uBar u : ℕ → dCtrl → ℝ}
    {ξ : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hzBar : ∀ i ∈ Finset.Ico 1 s,
      zBar (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (zBar i) (uBar i))
    (hz : ∀ i ∈ Finset.Ico 1 s,
      z (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (z i) (u i) + ω i)
    (hctrl : ∀ i ∈ Finset.Ico 1 s, u i - uBar i = -(K i *ᵥ (z i - zBar i)))
    (hω : ∀ i ∈ Finset.Ico 1 s, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i) :
    let g := fun i ↦ projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
    let Ahat := fun i ↦ Atilde i - Btilde i * K i
    ‖WithLp.toLp 2 (z s - zBar s)‖ ≤
      ‖Matrix.ltvStateTransition Ahat s 1‖ * ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
        ∑ i ∈ Finset.Ico 1 s,
          ‖Matrix.ltvStateTransition Ahat s (i + 1)‖ *
            (‖WithLp.toLp 2 (Dynamics.nonlinearStepRemainder g Atilde Btilde zBar uBar i
              (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ + ξ i) := by
  intro g Ahat
  let δz : ℕ → dLat → ℝ := fun i ↦ z i - zBar i
  let d : ℕ → dLat → ℝ := fun i ↦
    Dynamics.nonlinearStepRemainder g Atilde Btilde zBar uBar i (δz i) (-(K i *ᵥ δz i)) + ω i
  have hstep : ∀ i ∈ Finset.Ico 1 s, δz (i + 1) = Ahat i *ᵥ δz i + d i := fun i hi ↦
    Dynamics.nonlinearTracking_step_eq (hzBar i hi) (hz i hi) (hctrl i hi)
  refine (Dynamics.norm_toLp_ltvPerturbed_le hs hstep).trans (add_le_add le_rfl ?_)
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [show d i = Dynamics.nonlinearStepRemainder g Atilde Btilde zBar uBar i
    (δz i) (-(K i *ᵥ δz i)) + ω i from rfl, WithLp.toLp_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (hω i hi))

/-- **Latent closed-loop tracking bound under projection loss (trajectory-in-neighborhood form)**:
if the quadratic Taylor remainder bound holds on sets `U i` and each closed-loop state-control
perturbation `(z i - zBar i, -K i *ᵥ (z i - zBar i))` remains in `U i` across `1 ≤ i < s`, then
the Euclidean tracking error `‖z s - zBar s‖₂` satisfies the unrolled closed-loop bound. -/
theorem latent_tracking_projection_loss_of_mem
    {dAct dLat dCtrl : Type*} [Fintype dAct] [Fintype dLat] [DecidableEq dLat] [Fintype dCtrl]
    {P : ℕ → Matrix dLat dAct ℝ} {f : ℕ → (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)}
    {nBar : ℕ → dAct → ℝ} {Atilde : ℕ → Matrix dLat dLat ℝ} {Btilde : ℕ → Matrix dLat dCtrl ℝ}
    {K : ℕ → Matrix dCtrl dLat ℝ} {zBar z ω : ℕ → dLat → ℝ} {uBar u : ℕ → dCtrl → ℝ}
    {L ξ : ℕ → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (dLat ⊕ dCtrl))} {s : ℕ} (hs : 1 ≤ s)
    (hzBar : ∀ i ∈ Finset.Ico 1 s,
      zBar (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (zBar i) (uBar i))
    (hz : ∀ i ∈ Finset.Ico 1 s,
      z (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (z i) (u i) + ω i)
    (hctrl : ∀ i ∈ Finset.Ico 1 s, u i - uBar i = -(K i *ᵥ (z i - zBar i)))
    (hω : ∀ i ∈ Finset.Ico 1 s, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i)
    (hrem : ∀ i ∈ Finset.Ico 1 s, ∀ (dz : dLat → ℝ) (du : dCtrl → ℝ),
      WithLp.toLp 2 (Sum.elim dz du) ∈ U i →
        ‖WithLp.toLp 2
          (Dynamics.nonlinearStepRemainder
            (fun k ↦ projectedStepMap (P (k + 1)) (P k) (f k) (nBar k))
            Atilde Btilde zBar uBar i dz du)‖ ≤
          (L i / 2) * ‖WithLp.toLp 2 (Sum.elim dz du)‖ ^ 2)
    (hmem : ∀ i ∈ Finset.Ico 1 s,
      WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i)))) ∈ U i) :
    let Ahat := fun i ↦ Atilde i - Btilde i * K i
    ‖WithLp.toLp 2 (z s - zBar s)‖ ≤
      ‖Matrix.ltvStateTransition Ahat s 1‖ * ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
        ∑ i ∈ Finset.Ico 1 s,
          ‖Matrix.ltvStateTransition Ahat s (i + 1)‖ *
            (ξ i + (L i / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) := by
  intro Ahat
  refine (latent_tracking_unrolled_remainder_le hs hzBar hz hctrl hω).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_))
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [add_comm (ξ i)]
  exact add_le_add (hrem i hi _ _ (hmem i hi)) le_rfl

/-- **Latent closed-loop tracking bound under projection loss (inductive ball-invariance form)**:
under local Fréchet differentiability and `L i`-Lipschitz derivatives of the lifted latent
transition map on `Metric.closedBall 0 ρ` (`0 < ρ`), together with the closed-loop smallness
condition across `t ∈ [1, s]`, every closed-loop perturbation remains inside
`Metric.closedBall 0 ρ` and the quadratic Taylor tracking bound holds without assuming trajectory
containment a priori. -/
theorem latent_tracking_projection_loss_of_lipschitz
    {dAct dLat dCtrl : Type*} [Fintype dAct] [Fintype dLat] [DecidableEq dLat] [Fintype dCtrl]
    {P : ℕ → Matrix dLat dAct ℝ} {f : ℕ → (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)}
    {nBar : ℕ → dAct → ℝ} {Atilde : ℕ → Matrix dLat dLat ℝ} {Btilde : ℕ → Matrix dLat dCtrl ℝ}
    {K : ℕ → Matrix dCtrl dLat ℝ} {zBar z ω : ℕ → dLat → ℝ} {uBar u : ℕ → dCtrl → ℝ}
    {L : ℕ → NNReal} {ξ : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {s : ℕ} (hs : 1 ≤ s)
    (hzBar : ∀ i ∈ Finset.Ico 1 s,
      zBar (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (zBar i) (uBar i))
    (hz : ∀ i ∈ Finset.Ico 1 s,
      z (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (z i) (u i) + ω i)
    (hctrl : ∀ i ∈ Finset.Ico 1 s, u i - uBar i = -(K i *ᵥ (z i - zBar i)))
    (hω : ∀ i ∈ Finset.Ico 1 s, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i)
    (hdiff : ∀ i ∈ Finset.Ico 1 s,
      ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (dLat ⊕ dCtrl)) ρ,
        DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (dLat ⊕ dCtrl) ↦
            WithLp.toLp 2
              (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
                (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))) w)
    (hderiv_zero : ∀ i ∈ Finset.Ico 1 s, ∀ (dz : dLat → ℝ) (du : dCtrl → ℝ),
      fderiv ℝ
        (fun y : EuclideanSpace ℝ (dLat ⊕ dCtrl) ↦
          WithLp.toLp 2
            (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
              (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr)))
        0 (WithLp.toLp 2 (Sum.elim dz du)) =
          WithLp.toLp 2 (Atilde i *ᵥ dz + Btilde i *ᵥ du))
    (hlip : ∀ i ∈ Finset.Ico 1 s,
      LipschitzOnWith (L i)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (dLat ⊕ dCtrl) ↦
          WithLp.toLp 2
            (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
              (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))))
        (Metric.closedBall (0 : EuclideanSpace ℝ (dLat ⊕ dCtrl)) ρ))
    (hsmall : ∀ t ∈ Finset.Icc 1 s,
      Real.sqrt (1 + ‖K t‖ ^ 2) *
        (‖Matrix.ltvStateTransition (fun i ↦ Atilde i - Btilde i * K i) t 1‖ *
            ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
          ∑ i ∈ Finset.Ico 1 t,
            ‖Matrix.ltvStateTransition (fun i ↦ Atilde i - Btilde i * K i) t (i + 1)‖ *
              (ξ i + ((L i : ℝ) / 2) * ρ ^ 2)) ≤ ρ) :
    let Ahat := fun i ↦ Atilde i - Btilde i * K i
    (∀ t ∈ Finset.Icc 1 s,
      WithLp.toLp 2 (Sum.elim (z t - zBar t) (-(K t *ᵥ (z t - zBar t)))) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (dLat ⊕ dCtrl)) ρ) ∧
    ‖WithLp.toLp 2 (z s - zBar s)‖ ≤
      ‖Matrix.ltvStateTransition Ahat s 1‖ * ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
        ∑ i ∈ Finset.Ico 1 s,
          ‖Matrix.ltvStateTransition Ahat s (i + 1)‖ *
            (ξ i + ((L i : ℝ) / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) := by
  intro Ahat
  have hsmall' : ∀ t ∈ Finset.Icc 1 s,
      Real.sqrt (1 + ‖K t‖ ^ 2) *
        (‖Matrix.ltvStateTransition Ahat t 1‖ * ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
          ∑ i ∈ Finset.Ico 1 t,
            ‖Matrix.ltvStateTransition Ahat t (i + 1)‖ *
              (((L i : ℝ) / 2) * ρ ^ 2 + ξ i)) ≤ ρ := fun t ht ↦ by
    simpa only [add_comm (((L _ : ℝ) / 2) * ρ ^ 2)] using hsmall t ht
  obtain ⟨hinv, hbound⟩ := Dynamics.norm_toLp_nonlinearTracking_le_of_lipschitzOnWith
    hρ hs hzBar hz hctrl hω hdiff hderiv_zero hlip hsmall'
  exact ⟨hinv, by simpa only [add_comm (((L _ : ℝ) / 2) * _)] using hbound⟩

end LatentTracking

/-! ### Raw LFS Tracking by LA-LQR and Exact-Subspace Specialization -/

section RawLfsTracking

/-- **Raw linear feature setpoint tracking bound under LA-LQR (row-matrix operator-norm form)**:
if the nominal trajectory satisfies `(v_s^z)ᵀ zBar_s = β_s^{z,⋆}` at the calibrated latent
setpoint and the closed-loop trajectory stays in `U i` across `1 ≤ i < s`, then the raw tracking
error `|rawTrackingError (vx s) (x s) betaXStar|` satisfies the sharp directional bound in terms
of `|v_s^z ⬝ᵥ (Φ̂_{s,1} δz_1)|`, `‖replicateRow (Fin 1) v_s^z * Φ̂_{s,i+1}‖`, and
`|nullFeatureLoss (P s) (vx s) (x s) - etaBar|`. -/
theorem raw_lfs_tracking_latent_lqr_of_mem
    {dAct dLat dCtrl : Type*} [Fintype dAct] [DecidableEq dAct] [Fintype dLat]
    [DecidableEq dLat] [Fintype dCtrl]
    {P : ℕ → Matrix dLat dAct ℝ} {f : ℕ → (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)}
    {nBar vx x : ℕ → dAct → ℝ} {Atilde : ℕ → Matrix dLat dLat ℝ}
    {Btilde : ℕ → Matrix dLat dCtrl ℝ} {K : ℕ → Matrix dCtrl dLat ℝ}
    {zBar z ω : ℕ → dLat → ℝ} {uBar u : ℕ → dCtrl → ℝ} {L ξ : ℕ → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (dLat ⊕ dCtrl))} {betaXStar etaBar : ℝ}
    {s : ℕ} (hs : 1 ≤ s) (hγ : 0 < projectionRetentionFactor (P s) (vx s))
    (hzs : z s = latentActivation (P s) (x s))
    (hcal : featureStrength (projectedFeatureDirection (P s) (vx s)) (zBar s) =
      calibratedLatentSetpoint betaXStar etaBar (projectionRetentionFactor (P s) (vx s)))
    (hzBar : ∀ i ∈ Finset.Ico 1 s,
      zBar (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (zBar i) (uBar i))
    (hz : ∀ i ∈ Finset.Ico 1 s,
      z (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (z i) (u i) + ω i)
    (hctrl : ∀ i ∈ Finset.Ico 1 s, u i - uBar i = -(K i *ᵥ (z i - zBar i)))
    (hω : ∀ i ∈ Finset.Ico 1 s, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i)
    (hrem : ∀ i ∈ Finset.Ico 1 s, ∀ (dz : dLat → ℝ) (du : dCtrl → ℝ),
      WithLp.toLp 2 (Sum.elim dz du) ∈ U i →
        ‖WithLp.toLp 2
          (Dynamics.nonlinearStepRemainder
            (fun k ↦ projectedStepMap (P (k + 1)) (P k) (f k) (nBar k))
            Atilde Btilde zBar uBar i dz du)‖ ≤
          (L i / 2) * ‖WithLp.toLp 2 (Sum.elim dz du)‖ ^ 2)
    (hmem : ∀ i ∈ Finset.Ico 1 s,
      WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i)))) ∈ U i) :
    let γs := projectionRetentionFactor (P s) (vx s)
    let vzs := projectedFeatureDirection (P s) (vx s)
    let Ahat := fun i ↦ Atilde i - Btilde i * K i
    |rawTrackingError (vx s) (x s) betaXStar| ≤
      γs * |vzs ⬝ᵥ (Matrix.ltvStateTransition Ahat s 1 *ᵥ (z 1 - zBar 1))| +
        γs * ∑ i ∈ Finset.Ico 1 s,
          ‖Matrix.replicateRow (Fin 1) vzs * Matrix.ltvStateTransition Ahat s (i + 1)‖ *
            (ξ i + (L i / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) +
        |nullFeatureLoss (P s) (vx s) (x s) - etaBar| := by
  intro γs vzs Ahat
  let g := fun k ↦ projectedStepMap (P (k + 1)) (P k) (f k) (nBar k)
  let δz : ℕ → dLat → ℝ := fun i ↦ z i - zBar i
  let d : ℕ → dLat → ℝ := fun i ↦
    Dynamics.nonlinearStepRemainder g Atilde Btilde zBar uBar i (δz i) (-(K i *ᵥ δz i)) + ω i
  have hstep : ∀ i ∈ Finset.Ico 1 s, δz (i + 1) = Ahat i *ᵥ δz i + d i := fun i hi ↦
    Dynamics.nonlinearTracking_step_eq (hzBar i hi) (hz i hi) (hctrl i hi)
  have hunroll := Dynamics.ltvPerturbed_eq_sum δz Ahat d hs hstep
  have hcal_bound := projection_calibrated_setpoint_bound (x s) betaXStar etaBar hγ
  rw [← hzs, ← hcal] at hcal_bound
  simp only [featureStrength_apply, ← dotProduct_sub] at hcal_bound
  have hlat : |vzs ⬝ᵥ δz s| ≤
      |vzs ⬝ᵥ (Matrix.ltvStateTransition Ahat s 1 *ᵥ δz 1)| +
        ∑ i ∈ Finset.Ico 1 s,
          ‖Matrix.replicateRow (Fin 1) vzs * Matrix.ltvStateTransition Ahat s (i + 1)‖ *
            (ξ i + (L i / 2) *
              ‖WithLp.toLp 2 (Sum.elim (δz i) (-(K i *ᵥ δz i)))‖ ^ 2) := by
    rw [hunroll, dotProduct_add, dotProduct_sum]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    refine (Matrix.abs_dotProduct_le_norm_row_mul_norm vzs _ (d i)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [show d i = Dynamics.nonlinearStepRemainder g Atilde Btilde zBar uBar i
      (δz i) (-(K i *ᵥ δz i)) + ω i from rfl, WithLp.toLp_add, add_comm (ξ i)]
    exact (norm_add_le _ _).trans (add_le_add (hrem i hi _ _ (hmem i hi)) (hω i hi))
  rw [rawTrackingError_eq]
  calc |vx s ⬝ᵥ x s - betaXStar|
      ≤ γs * |vzs ⬝ᵥ δz s| + |nullFeatureLoss (P s) (vx s) (x s) - etaBar| := hcal_bound
    _ ≤ γs * (|vzs ⬝ᵥ (Matrix.ltvStateTransition Ahat s 1 *ᵥ δz 1)| +
          ∑ i ∈ Finset.Ico 1 s,
            ‖Matrix.replicateRow (Fin 1) vzs * Matrix.ltvStateTransition Ahat s (i + 1)‖ *
              (ξ i + (L i / 2) *
                ‖WithLp.toLp 2 (Sum.elim (δz i) (-(K i *ᵥ δz i)))‖ ^ 2)) +
          |nullFeatureLoss (P s) (vx s) (x s) - etaBar| :=
        add_le_add (mul_le_mul_of_nonneg_left hlat hγ.le) le_rfl
    _ = _ := by ring

/-- **Raw linear feature setpoint tracking bound under LA-LQR (transpose-vector norm form)**:
equivalent formulation of `raw_lfs_tracking_latent_lqr_of_mem` expressing the sensitivity weights
via `‖WithLp.toLp 2 ((Matrix.ltvStateTransition Ahat s (i + 1))ᵀ *ᵥ vzs)‖`. -/
theorem raw_lfs_tracking_latent_lqr_transpose_of_mem
    {dAct dLat dCtrl : Type*} [Fintype dAct] [DecidableEq dAct] [Fintype dLat]
    [DecidableEq dLat] [Fintype dCtrl]
    {P : ℕ → Matrix dLat dAct ℝ} {f : ℕ → (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)}
    {nBar vx x : ℕ → dAct → ℝ} {Atilde : ℕ → Matrix dLat dLat ℝ}
    {Btilde : ℕ → Matrix dLat dCtrl ℝ} {K : ℕ → Matrix dCtrl dLat ℝ}
    {zBar z ω : ℕ → dLat → ℝ} {uBar u : ℕ → dCtrl → ℝ} {L ξ : ℕ → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (dLat ⊕ dCtrl))} {betaXStar etaBar : ℝ}
    {s : ℕ} (hs : 1 ≤ s) (hγ : 0 < projectionRetentionFactor (P s) (vx s))
    (hzs : z s = latentActivation (P s) (x s))
    (hcal : featureStrength (projectedFeatureDirection (P s) (vx s)) (zBar s) =
      calibratedLatentSetpoint betaXStar etaBar (projectionRetentionFactor (P s) (vx s)))
    (hzBar : ∀ i ∈ Finset.Ico 1 s,
      zBar (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (zBar i) (uBar i))
    (hz : ∀ i ∈ Finset.Ico 1 s,
      z (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (z i) (u i) + ω i)
    (hctrl : ∀ i ∈ Finset.Ico 1 s, u i - uBar i = -(K i *ᵥ (z i - zBar i)))
    (hω : ∀ i ∈ Finset.Ico 1 s, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i)
    (hrem : ∀ i ∈ Finset.Ico 1 s, ∀ (dz : dLat → ℝ) (du : dCtrl → ℝ),
      WithLp.toLp 2 (Sum.elim dz du) ∈ U i →
        ‖WithLp.toLp 2
          (Dynamics.nonlinearStepRemainder
            (fun k ↦ projectedStepMap (P (k + 1)) (P k) (f k) (nBar k))
            Atilde Btilde zBar uBar i dz du)‖ ≤
          (L i / 2) * ‖WithLp.toLp 2 (Sum.elim dz du)‖ ^ 2)
    (hmem : ∀ i ∈ Finset.Ico 1 s,
      WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i)))) ∈ U i) :
    let γs := projectionRetentionFactor (P s) (vx s)
    let vzs := projectedFeatureDirection (P s) (vx s)
    let Ahat := fun i ↦ Atilde i - Btilde i * K i
    |rawTrackingError (vx s) (x s) betaXStar| ≤
      γs * |vzs ⬝ᵥ (Matrix.ltvStateTransition Ahat s 1 *ᵥ (z 1 - zBar 1))| +
        γs * ∑ i ∈ Finset.Ico 1 s,
          ‖WithLp.toLp 2 ((Matrix.ltvStateTransition Ahat s (i + 1))ᵀ *ᵥ vzs)‖ *
            (ξ i + (L i / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) +
        |nullFeatureLoss (P s) (vx s) (x s) - etaBar| := by
  simpa only [Matrix.l2_opNorm_row_mul_eq_norm_toLp] using
    raw_lfs_tracking_latent_lqr_of_mem hs hγ hzs hcal hzBar hz hctrl hω hrem hmem

/-- **Raw linear feature setpoint tracking bound under LA-LQR (inductive ball-invariance form)**:
under `L i`-Lipschitz Fréchet derivatives of the lifted latent transitions on
`Metric.closedBall 0 ρ` and the explicit closed-loop smallness bound across `t ∈ [1, s]`, every
closed-loop perturbation stays in `Metric.closedBall 0 ρ` and the sharp raw-space tracking bound
holds without assuming trajectory containment a priori. -/
theorem raw_lfs_tracking_latent_lqr_of_lipschitz
    {dAct dLat dCtrl : Type*} [Fintype dAct] [DecidableEq dAct] [Fintype dLat]
    [DecidableEq dLat] [Fintype dCtrl]
    {P : ℕ → Matrix dLat dAct ℝ} {f : ℕ → (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)}
    {nBar vx x : ℕ → dAct → ℝ} {Atilde : ℕ → Matrix dLat dLat ℝ}
    {Btilde : ℕ → Matrix dLat dCtrl ℝ} {K : ℕ → Matrix dCtrl dLat ℝ}
    {zBar z ω : ℕ → dLat → ℝ} {uBar u : ℕ → dCtrl → ℝ} {L : ℕ → NNReal} {ξ : ℕ → ℝ}
    {betaXStar etaBar ρ : ℝ} (hρ : 0 < ρ) {s : ℕ} (hs : 1 ≤ s)
    (hγ : 0 < projectionRetentionFactor (P s) (vx s))
    (hzs : z s = latentActivation (P s) (x s))
    (hcal : featureStrength (projectedFeatureDirection (P s) (vx s)) (zBar s) =
      calibratedLatentSetpoint betaXStar etaBar (projectionRetentionFactor (P s) (vx s)))
    (hzBar : ∀ i ∈ Finset.Ico 1 s,
      zBar (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (zBar i) (uBar i))
    (hz : ∀ i ∈ Finset.Ico 1 s,
      z (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (z i) (u i) + ω i)
    (hctrl : ∀ i ∈ Finset.Ico 1 s, u i - uBar i = -(K i *ᵥ (z i - zBar i)))
    (hω : ∀ i ∈ Finset.Ico 1 s, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i)
    (hdiff : ∀ i ∈ Finset.Ico 1 s,
      ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (dLat ⊕ dCtrl)) ρ,
        DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (dLat ⊕ dCtrl) ↦
            WithLp.toLp 2
              (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
                (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))) w)
    (hderiv_zero : ∀ i ∈ Finset.Ico 1 s, ∀ (dz : dLat → ℝ) (du : dCtrl → ℝ),
      fderiv ℝ
        (fun y : EuclideanSpace ℝ (dLat ⊕ dCtrl) ↦
          WithLp.toLp 2
            (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
              (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr)))
        0 (WithLp.toLp 2 (Sum.elim dz du)) =
          WithLp.toLp 2 (Atilde i *ᵥ dz + Btilde i *ᵥ du))
    (hlip : ∀ i ∈ Finset.Ico 1 s,
      LipschitzOnWith (L i)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (dLat ⊕ dCtrl) ↦
          WithLp.toLp 2
            (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
              (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))))
        (Metric.closedBall (0 : EuclideanSpace ℝ (dLat ⊕ dCtrl)) ρ))
    (hsmall : ∀ t ∈ Finset.Icc 1 s,
      Real.sqrt (1 + ‖K t‖ ^ 2) *
        (‖Matrix.ltvStateTransition (fun i ↦ Atilde i - Btilde i * K i) t 1‖ *
            ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
          ∑ i ∈ Finset.Ico 1 t,
            ‖Matrix.ltvStateTransition (fun i ↦ Atilde i - Btilde i * K i) t (i + 1)‖ *
              (ξ i + ((L i : ℝ) / 2) * ρ ^ 2)) ≤ ρ) :
    let γs := projectionRetentionFactor (P s) (vx s)
    let vzs := projectedFeatureDirection (P s) (vx s)
    let Ahat := fun i ↦ Atilde i - Btilde i * K i
    (∀ t ∈ Finset.Icc 1 s,
      WithLp.toLp 2 (Sum.elim (z t - zBar t) (-(K t *ᵥ (z t - zBar t)))) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (dLat ⊕ dCtrl)) ρ) ∧
    |rawTrackingError (vx s) (x s) betaXStar| ≤
      γs * |vzs ⬝ᵥ (Matrix.ltvStateTransition Ahat s 1 *ᵥ (z 1 - zBar 1))| +
        γs * ∑ i ∈ Finset.Ico 1 s,
          ‖Matrix.replicateRow (Fin 1) vzs * Matrix.ltvStateTransition Ahat s (i + 1)‖ *
            (ξ i + ((L i : ℝ) / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) +
        |nullFeatureLoss (P s) (vx s) (x s) - etaBar| := by
  intro γs vzs Ahat
  obtain ⟨hinv, _⟩ := latent_tracking_projection_loss_of_lipschitz
    hρ hs hzBar hz hctrl hω hdiff hderiv_zero hlip hsmall
  let G : ℕ → EuclideanSpace ℝ (dLat ⊕ dCtrl) → EuclideanSpace ℝ dLat := fun i y ↦
    WithLp.toLp 2
      (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
        (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))
  have h0_mem : (0 : EuclideanSpace ℝ (dLat ⊕ dCtrl)) ∈ Metric.closedBall 0 ρ :=
    Metric.mem_closedBall_self hρ.le
  have hrem : ∀ i ∈ Finset.Ico 1 s, ∀ (dz : dLat → ℝ) (du : dCtrl → ℝ),
      WithLp.toLp 2 (Sum.elim dz du) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (dLat ⊕ dCtrl)) ρ →
      ‖WithLp.toLp 2
        (Dynamics.nonlinearStepRemainder
          (fun k ↦ projectedStepMap (P (k + 1)) (P k) (f k) (nBar k))
          Atilde Btilde zBar uBar i dz du)‖ ≤
        ((L i : ℝ) / 2) * ‖WithLp.toLp 2 (Sum.elim dz du)‖ ^ 2 := by
    intro i hi dz du hw
    set w := WithLp.toLp 2 (Sum.elim dz du)
    have h0w : (0 : EuclideanSpace ℝ (dLat ⊕ dCtrl)) + w ∈ Metric.closedBall 0 ρ := by
      simpa only [zero_add] using hw
    have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (G i) ((0 : EuclideanSpace ℝ (dLat ⊕ dCtrl)) + τ • w) := fun τ hτ ↦ by
      refine hdiff i hi _ ?_
      simpa only [smul_zero, zero_add] using
        convex_closedBall (0 : EuclideanSpace ℝ (dLat ⊕ dCtrl)) ρ h0_mem h0w
          (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)
    have htay := Optimization.norm_sub_fderiv_self_le_half_mul_sq_of_lipschitzOnWith
      (convex_closedBall 0 ρ) h0_mem h0w (hlip i hi) hseg
    have hG_eq : G i (0 + w) - G i 0 - fderiv ℝ (G i) 0 w =
        WithLp.toLp 2 (Dynamics.nonlinearStepRemainder
          (fun k ↦ projectedStepMap (P (k + 1)) (P k) (f k) (nBar k))
          Atilde Btilde zBar uBar i dz du) := by
      rw [zero_add, hderiv_zero i hi dz du]
      ext j
      simp only [G, WithLp.ofLp_zero, Pi.zero_comp, add_zero, WithLp.ofLp_sub, Pi.sub_apply,
        Pi.add_apply, Dynamics.nonlinearStepRemainder_apply]
      change (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (zBar i + dz) (uBar i + du)) j -
          (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (zBar i) (uBar i)) j -
          ((Atilde i *ᵥ dz) j + (Btilde i *ᵥ du) j) = _
      ring
    rwa [hG_eq] at htay
  have hmem : ∀ i ∈ Finset.Ico 1 s,
      WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i)))) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (dLat ⊕ dCtrl)) ρ := fun i hi ↦
    hinv i (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩)
  exact ⟨hinv, raw_lfs_tracking_latent_lqr_of_mem hs hγ hzs hcal hzBar hz hctrl hω hrem hmem⟩

/-- When `P` is row-orthonormal and a unit vector `vx` lies in `Set.range Pᵀ.mulVec`, its
projection retention factor equals `1`. -/
theorem projectionRetentionFactor_eq_one_of_mem_range_transpose
    {dLat dAct : Type*} [Fintype dLat] [DecidableEq dLat] [Fintype dAct]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) {vx : dAct → ℝ}
    (hv_unit : ‖WithLp.toLp 2 vx‖ = 1) (hv_row : vx ∈ Set.range P.transpose.mulVec) :
    projectionRetentionFactor P vx = 1 := by
  rcases hv_row with ⟨w, rfl⟩
  rw [projectionRetentionFactor_def, Matrix.mulVec_mulVec, (isRowOrthonormal_iff P).mp hP,
    Matrix.one_mulVec, ← norm_toLp_transpose_mulVec hP w, hv_unit]

/-- When `P` is row-orthonormal and `vx` lies in the row space `Set.range Pᵀ.mulVec`, the
discarded feature component `nullFeatureLoss P vx x` vanishes for all `x`. -/
theorem nullFeatureLoss_eq_zero_of_mem_range_transpose
    {dLat dAct : Type*} [Fintype dLat] [DecidableEq dLat] [Fintype dAct] [DecidableEq dAct]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) {vx : dAct → ℝ}
    (hv_row : vx ∈ Set.range P.transpose.mulVec) (x : dAct → ℝ) :
    nullFeatureLoss P vx x = 0 := by
  rcases hv_row with ⟨w, rfl⟩
  have hPw : P *ᵥ (Pᵀ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, (isRowOrthonormal_iff P).mp hP, Matrix.one_mulVec]
  rw [nullFeatureLoss_apply, hPw, sub_self, zero_dotProduct]

/-- **Exact-subspace and exact-dynamics specialization**: if `P s` is row-orthonormal, the unit
feature direction `vx s` lies in the row space of `P s`, and the projected dynamics are exact
(`ξ i = 0`), then `projectionRetentionFactor (P s) (vx s) = 1`,
`nullFeatureLoss (P s) (vx s) (x s) = 0`, the uncalibrated latent setpoint (`etaBar = 0`) equals
`betaXStar`, and the raw tracking bound simplifies to the unprojected latent feature bound. -/
theorem raw_lfs_tracking_exact_subspace
    {dAct dLat dCtrl : Type*} [Fintype dAct] [DecidableEq dAct] [Fintype dLat]
    [DecidableEq dLat] [Fintype dCtrl]
    {P : ℕ → Matrix dLat dAct ℝ} {f : ℕ → (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)}
    {nBar vx x : ℕ → dAct → ℝ} {Atilde : ℕ → Matrix dLat dLat ℝ}
    {Btilde : ℕ → Matrix dLat dCtrl ℝ} {K : ℕ → Matrix dCtrl dLat ℝ}
    {zBar z ω : ℕ → dLat → ℝ} {uBar u : ℕ → dCtrl → ℝ} {L ξ : ℕ → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (dLat ⊕ dCtrl))} {betaXStar : ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hPs : IsRowOrthonormal (P s)) (hv_unit : ‖WithLp.toLp 2 (vx s)‖ = 1)
    (hv_row : vx s ∈ Set.range (P s).transpose.mulVec)
    (hzs : z s = latentActivation (P s) (x s))
    (hcal : featureStrength (projectedFeatureDirection (P s) (vx s)) (zBar s) =
      calibratedLatentSetpoint betaXStar 0 (projectionRetentionFactor (P s) (vx s)))
    (hzBar : ∀ i ∈ Finset.Ico 1 s,
      zBar (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (zBar i) (uBar i))
    (hz : ∀ i ∈ Finset.Ico 1 s,
      z (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (z i) (u i) + ω i)
    (hctrl : ∀ i ∈ Finset.Ico 1 s, u i - uBar i = -(K i *ᵥ (z i - zBar i)))
    (hω : ∀ i ∈ Finset.Ico 1 s, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i)
    (hξ0 : ∀ i ∈ Finset.Ico 1 s, ξ i = 0)
    (hrem : ∀ i ∈ Finset.Ico 1 s, ∀ (dz : dLat → ℝ) (du : dCtrl → ℝ),
      WithLp.toLp 2 (Sum.elim dz du) ∈ U i →
        ‖WithLp.toLp 2
          (Dynamics.nonlinearStepRemainder
            (fun k ↦ projectedStepMap (P (k + 1)) (P k) (f k) (nBar k))
            Atilde Btilde zBar uBar i dz du)‖ ≤
          (L i / 2) * ‖WithLp.toLp 2 (Sum.elim dz du)‖ ^ 2)
    (hmem : ∀ i ∈ Finset.Ico 1 s,
      WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i)))) ∈ U i) :
    let vzs := projectedFeatureDirection (P s) (vx s)
    let Ahat := fun i ↦ Atilde i - Btilde i * K i
    projectionRetentionFactor (P s) (vx s) = 1 ∧
      nullFeatureLoss (P s) (vx s) (x s) = 0 ∧
      calibratedLatentSetpoint betaXStar 0 (projectionRetentionFactor (P s) (vx s)) =
        betaXStar ∧
      |rawTrackingError (vx s) (x s) betaXStar| ≤
        |vzs ⬝ᵥ (Matrix.ltvStateTransition Ahat s 1 *ᵥ (z 1 - zBar 1))| +
          ∑ i ∈ Finset.Ico 1 s,
            ‖Matrix.replicateRow (Fin 1) vzs * Matrix.ltvStateTransition Ahat s (i + 1)‖ *
              ((L i / 2) *
                ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) := by
  intro vzs Ahat
  have hγ1 : projectionRetentionFactor (P s) (vx s) = 1 :=
    projectionRetentionFactor_eq_one_of_mem_range_transpose hPs hv_unit hv_row
  have hη0 : nullFeatureLoss (P s) (vx s) (x s) = 0 :=
    nullFeatureLoss_eq_zero_of_mem_range_transpose hPs hv_row (x s)
  have hset : calibratedLatentSetpoint betaXStar 0 (projectionRetentionFactor (P s) (vx s)) =
      betaXStar := by
    rw [calibratedLatentSetpoint_eq, hγ1, sub_zero, div_one]
  have hbound := raw_lfs_tracking_latent_lqr_of_mem hs
    (by rw [hγ1]; exact zero_lt_one) hzs hcal hzBar hz hctrl hω hrem hmem
  dsimp only at hbound
  rw [hγ1, hη0, sub_zero, abs_zero, add_zero, one_mul, one_mul] at hbound
  refine ⟨hγ1, hη0, hset, hbound.trans_eq ?_⟩
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hξ0 i hi, zero_add]

end RawLfsTracking

end Papers.arxiv_2606_04775
