module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pipi Hu, "Drifting to Boltzmann:
   Million-Fold Acceleration in Boltzmann Sampling with Force-Guided Drifting", arXiv:2603.05527
   (v1), https://arxiv.org/abs/2603.05527. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05527.FeatureSpaceDrifting
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Metric Correction for Pushforward Boltzmann Densities (Remark 3.2)

Formalizes Remark 3.2 (`rem:metric`, `eq:metric-correction`) of Pipi Hu, *Drifting to Boltzmann:
Million-Fold Acceleration in Boltzmann Sampling with Force-Guided Drifting* (`arXiv:2603.05527v1`),
establishing both the repaired change-of-variables score identity and two concrete disproofs of the
formula as printed in `eq:metric-correction`, together with a non-degenerate three-atom witness for
the feature-space framework of Section 3.4.

## Main declarations

- `det_distanceJacobian_transpose_mul_self_eq_zero`: for any `n > 0` and any `n`-atom
  configuration `x`, `((distanceJacobianMatrix x)ᵀ * distanceJacobianMatrix x).det = 0` due to
  translational zero modes, showing `log det (Jᵀ J)` in `eq:metric-correction` is singular for the
  pairwise-distance Jacobian `J` of `eq:feature-map`.
- `pushforwardBoltzmannDensity`, `pushforwardBoltzmannDensity_eq_inv_abs_det`,
  `pushforwardBoltzmannDensity_eq_comp_inv_fderiv`, `gradient_log_pushforwardBoltzmannDensity`,
  `gradient_log_pushforwardBoltzmannDensity_invJac`: canonical change-of-variables pushforward
  Boltzmann density `q_Boltz(u) = p_Boltz(U_tilde; u) * (√(det (J(u)ᵀ J(u))))⁻¹`, its Fréchet
  derivative bridge `p_Boltz(U ∘ ψ; u) * |(fderiv ℝ ψ u).det| = q_Boltz(u)`, and its score
  identity with the corrected `-1 / 2` sign for the forward Jacobian `J = ∂φ/∂x` (and
  equivalently `+1 / 2` for the inverse Jacobian `J⁻¹ = ∂x/∂φ`).
- `metricCorrectedFeatureScore_sign_counterexample`, `jacobianMatrix_exp_log`: concrete 1D
  diffeomorphism counterexample (`φ(x) = exp x`, `ψ(u) = log u` on `u > 0`, `U_tilde = 0`,
  `kBT = 1`, `Z = 1`) with coordinate Jacobian `Matrix.of ![![u 0]]` refuting the printed `+1 / 2`
  sign in `eq:metric-correction` under standard Lean axioms.
- `threeAtomConfig`, `threeAtom_featureSpace_nonvacuous`: concrete non-degenerate 3-atom right
  triangle witnessing positive pairwise distances, Fréchet differentiability, nonzero exact
  feature-space force recovery `Jᵀ *ᵥ exactFeatureForce J F = F`, and `det (Jᵀ J) = 0`.

## Source correspondence

- `sec:feature-drift`, Remark `rem:metric`, Eq. (`eq:metric-correction`).

## Formalization notes

1. For the pairwise-distance feature map `φ` of Eq. (`eq:feature-map`), the `3n × 3n` Gram matrix
   `J(x)ᵀ J(x)` is always singular for `n > 0` (`det_distanceJacobian_transpose_mul_self_eq_zero`),
   so `log det (Jᵀ J)` is undefined without quotienting out rigid-body zero modes.
2. Even for a local diffeomorphism `φ` with nonsingular forward Jacobian `J = ∂φ/∂x`, the
   pushforward density carries `|det J|⁻¹ = (det (Jᵀ J))^{-1/2}`, yielding the score correction
   `-(1 / 2) • ∇_φ log det (Jᵀ J)` (`gradient_log_pushforwardBoltzmannDensity`) rather than the
   printed `+(1 / 2) • ∇_φ log det (Jᵀ J)` (`metricCorrectedFeatureScore_sign_counterexample`). The
   `+1 / 2` sign holds instead for the inverse Jacobian `J⁻¹ = ∂x/∂φ`
   (`gradient_log_pushforwardBoltzmannDensity_invJac`).
-/

public section

namespace Papers.arxiv_2603_05527

open scoped Matrix Topology

section GramSingularity

/-- **Singularity of the distance-Jacobian Gram matrix** (`rem:metric`, `eq:metric-correction`):
for any `n > 0` and any `n`-atom configuration `x`, the `3n × 3n` Gram matrix `J(x)ᵀ * J(x)` of
`distanceJacobianMatrix x` has determinant `0`, because uniform 3D translations lie in `ker J(x)`.
-/
theorem det_distanceJacobian_transpose_mul_self_eq_zero {n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    ((distanceJacobianMatrix x)ᵀ * distanceJacobianMatrix x).det = 0 := by
  let t : Fin 3 → ℝ := fun α ↦ if α = 0 then 1 else 0
  let v : Fin n × Fin 3 → ℝ := fun c ↦ t c.2
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : v (⟨0, hn⟩, 0) = 0 := congrFun hv0 (⟨0, hn⟩, 0)
    simp [v, t] at h0
  have hJv : distanceJacobianMatrix x *ᵥ v = 0 :=
    distanceJacobianMatrix_mulVec_translation_eq_zero x t
  have hgram_v : ((distanceJacobianMatrix x)ᵀ * distanceJacobianMatrix x) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hJv, Matrix.mulVec_zero]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hgram_v⟩

end GramSingularity

section PushforwardBoltzmann

/-- Change-of-variables pushforward Boltzmann density on `EuclideanSpace ℝ (Fin d)` under a
diffeomorphic coordinate change with pullback potential `U_tilde` and forward Jacobian matrix
`J(u) = (∂φ/∂x)(φ⁻¹(u))`:
`q_Boltz(u) = boltzmannDensity U_tilde kBT Z u * (√(det (J(u)ᵀ J(u))))⁻¹` (`rem:metric`). -/
noncomputable def pushforwardBoltzmannDensity {d : ℕ}
    (U_tilde : EuclideanSpace ℝ (Fin d) → ℝ) (kBT Z : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  boltzmannDensity U_tilde kBT Z u * (Real.sqrt ((J u)ᵀ * J u).det)⁻¹

/-- Definitional unfolding lemma for `pushforwardBoltzmannDensity`. -/
theorem pushforwardBoltzmannDensity_def {d : ℕ}
    (U_tilde : EuclideanSpace ℝ (Fin d) → ℝ) (kBT Z : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    pushforwardBoltzmannDensity U_tilde kBT Z J u =
      boltzmannDensity U_tilde kBT Z u * (Real.sqrt ((J u)ᵀ * J u).det)⁻¹ := by rfl

private lemma det_transpose_mul_self_eq_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (Aᵀ * A).det = A.det ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_transpose, sq]

/-- The change-of-variables factor `(√(det (J(u)ᵀ J(u))))⁻¹` equals `|det (J u)|⁻¹`, yielding
`pushforwardBoltzmannDensity U_tilde kBT Z J u = boltzmannDensity U_tilde kBT Z u * |(J u).det|⁻¹`
(`rem:metric`). -/
theorem pushforwardBoltzmannDensity_eq_inv_abs_det {d : ℕ}
    (U_tilde : EuclideanSpace ℝ (Fin d) → ℝ) (kBT Z : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    pushforwardBoltzmannDensity U_tilde kBT Z J u =
      boltzmannDensity U_tilde kBT Z u * |(J u).det|⁻¹ := by
  rw [pushforwardBoltzmannDensity_def, det_transpose_mul_self_eq_sq, Real.sqrt_sq_eq_abs]

/-- **Change-of-variables density from inverse Fréchet derivative** (`rem:metric`): if
`φ, ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` satisfy
`(fderiv ℝ φ (ψ u)).comp (fderiv ℝ ψ u) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))`
and `J u` is the coordinate Jacobian matrix of `fderiv ℝ φ (ψ u)` in the standard basis
`EuclideanSpace.basisFun (Fin d) ℝ`, then `(J u).det ≠ 0` and
`boltzmannDensity (U ∘ ψ) kBT Z u * |(fderiv ℝ ψ u).det| =`
`pushforwardBoltzmannDensity (U ∘ ψ) kBT Z J u`. -/
theorem pushforwardBoltzmannDensity_eq_comp_inv_fderiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (kBT Z : ℝ)
    (φ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (J : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d))
    (hinv : (fderiv ℝ φ (ψ u)).comp (fderiv ℝ ψ u) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    (hJ : J u = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fderiv ℝ φ (ψ u)).toLinearMap) :
    (J u).det ≠ 0 ∧
      boltzmannDensity (U ∘ ψ) kBT Z u * |(fderiv ℝ ψ u).det| =
        pushforwardBoltzmannDensity (U ∘ ψ) kBT Z J u := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b (fderiv ℝ ψ u).toLinearMap
  have hcomp : (fderiv ℝ φ (ψ u)).toLinearMap ∘ₗ (fderiv ℝ ψ u).toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ DFunLike.congr_fun hinv x
  have hJM : J u * M = 1 := by
    rw [hJ, ← LinearMap.toMatrix_comp b b b, hcomp, LinearMap.toMatrix_id]
  have hdet_mul : (J u).det * M.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hJM
  have hJu_ne : (J u).det ≠ 0 := left_ne_zero_of_mul_eq_one hdet_mul
  have hM_inv : M.det = ((J u).det)⁻¹ := eq_inv_of_mul_eq_one_right hdet_mul
  have hpsi_det : (fderiv ℝ ψ u).det = ((J u).det)⁻¹ := by
    change LinearMap.det (fderiv ℝ ψ u).toLinearMap = ((J u).det)⁻¹
    rw [← LinearMap.det_toMatrix b (fderiv ℝ ψ u).toLinearMap]
    exact hM_inv
  refine ⟨hJu_ne, ?_⟩
  rw [pushforwardBoltzmannDensity_eq_inv_abs_det, hpsi_det, abs_inv]

/-- **Repaired metric-corrected Boltzmann score identity** (`rem:metric`, `eq:metric-correction`):
for a differentiable pullback potential `U_tilde`, positive partition function `Z`, and forward
Jacobian `J = ∂φ/∂x` with `(J u).det ≠ 0` and differentiable Gram determinant at `u`, the score of
the pushforward Boltzmann density satisfies
`∇ log q_Boltz(u) = kBT⁻¹ • F(u) - (1 / 2) • ∇ log det (Jᵀ J)(u)`. -/
theorem gradient_log_pushforwardBoltzmannDensity {d : ℕ}
    {U_tilde : EuclideanSpace ℝ (Fin d) → ℝ} {kBT Z : ℝ}
    {J : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U_tilde u) (hZ : 0 < Z) (hdet : (J u).det ≠ 0)
    (hgram : DifferentiableAt ℝ (fun w ↦ ((J w)ᵀ * J w).det) u) :
    gradient (fun w ↦ Real.log (pushforwardBoltzmannDensity U_tilde kBT Z J w)) u =
      kBT⁻¹ • molecularForce U_tilde u -
        (1 / 2 : ℝ) • gradient (fun w ↦ Real.log (((J w)ᵀ * J w).det)) u := by
  have hgram_pos : 0 < ((J u)ᵀ * J u).det := by
    rw [det_transpose_mul_self_eq_sq]
    exact sq_pos_of_ne_zero hdet
  have hev_pos : ∀ᶠ w in 𝓝 u, 0 < ((J w)ᵀ * J w).det :=
    hgram.continuousAt.eventually (Ioi_mem_nhds hgram_pos)
  have hev_eq :
      (fun w ↦ Real.log (pushforwardBoltzmannDensity U_tilde kBT Z J w)) =ᶠ[𝓝 u]
        fun w ↦ Real.log (boltzmannDensity U_tilde kBT Z w) -
          (1 / 2 : ℝ) * Real.log (((J w)ᵀ * J w).det) := by
    filter_upwards [hev_pos] with w hw
    have hB : boltzmannDensity U_tilde kBT Z w ≠ 0 := (boltzmannDensity_pos hZ w).ne'
    have hsq : Real.sqrt (((J w)ᵀ * J w).det) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
    rw [pushforwardBoltzmannDensity_def, Real.log_mul hB (inv_ne_zero hsq), Real.log_inv,
      Real.log_sqrt hw.le]
    ring
  have hfB_diff : DifferentiableAt ℝ (fun w ↦ Real.log (boltzmannDensity U_tilde kBT Z w)) u := by
    have hfn :
        (fun w ↦ Real.log (boltzmannDensity U_tilde kBT Z w)) =
          fun w ↦ -Real.log Z - kBT⁻¹ * U_tilde w := by
      ext w
      rw [log_boltzmannDensity hZ w, div_eq_inv_mul, mul_comm]
    rw [hfn]
    exact (differentiableAt_const (-Real.log Z)).sub (hU.const_mul kBT⁻¹)
  have hlog_gram : DifferentiableAt ℝ (fun w ↦ Real.log (((J w)ᵀ * J w).det)) u :=
    hgram.log hgram_pos.ne'
  have hf₂_diff :
      DifferentiableAt ℝ
        (fun w ↦ Real.log (boltzmannDensity U_tilde kBT Z w) -
          (1 / 2 : ℝ) * Real.log (((J w)ᵀ * J w).det)) u :=
    hfB_diff.sub (hlog_gram.const_mul (1 / 2 : ℝ))
  have hgrad_eq :
      gradient (fun w ↦ Real.log (pushforwardBoltzmannDensity U_tilde kBT Z J w)) u =
        gradient (fun w ↦ Real.log (boltzmannDensity U_tilde kBT Z w) -
          (1 / 2 : ℝ) * Real.log (((J w)ᵀ * J w).det)) u := by
    have h1 :
        HasGradientAt (fun w ↦ Real.log (pushforwardBoltzmannDensity U_tilde kBT Z J w))
          (gradient (fun w ↦ Real.log (boltzmannDensity U_tilde kBT Z w) -
            (1 / 2 : ℝ) * Real.log (((J w)ᵀ * J w).det)) u) u := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (hasGradientAt_iff_hasFDerivAt.mp hf₂_diff.hasGradientAt).congr_of_eventuallyEq hev_eq
    exact h1.gradient
  rw [hgrad_eq]
  have hsub :
      gradient (fun w ↦ Real.log (boltzmannDensity U_tilde kBT Z w) -
          (1 / 2 : ℝ) * Real.log (((J w)ᵀ * J w).det)) u =
        gradient (fun w ↦ Real.log (boltzmannDensity U_tilde kBT Z w)) u -
          gradient (fun w ↦ (1 / 2 : ℝ) * Real.log (((J w)ᵀ * J w).det)) u :=
    TauCeti.gradient_sub hfB_diff (hlog_gram.const_mul (1 / 2 : ℝ))
  have hsmul :
      gradient (fun w ↦ (1 / 2 : ℝ) * Real.log (((J w)ᵀ * J w).det)) u =
        (1 / 2 : ℝ) • gradient (fun w ↦ Real.log (((J w)ᵀ * J w).det)) u := by
    change gradient ((1 / 2 : ℝ) • fun w ↦ Real.log (((J w)ᵀ * J w).det)) u = _
    rw [TauCeti.gradient_const_smul (1 / 2 : ℝ), RCLike.conj_to_real]
  rw [hsub, gradient_log_boltzmannDensity hU hZ, hsmul]

/-- **Inverse-Jacobian `+1 / 2` form of the metric correction** (`rem:metric`): expressed in terms
of the inverse Jacobian `J⁻¹ = ∂x/∂φ`, `det ((J⁻¹)ᵀ J⁻¹) = (det (Jᵀ J))⁻¹`, so the pushforward
Boltzmann score carries the `+1 / 2` sign:
`∇ log q_Boltz(u) = kBT⁻¹ • F(u) + (1 / 2) • ∇ log det ((J⁻¹)ᵀ J⁻¹)(u)`. -/
theorem gradient_log_pushforwardBoltzmannDensity_invJac {d : ℕ}
    {U_tilde : EuclideanSpace ℝ (Fin d) → ℝ} {kBT Z : ℝ}
    {J : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U_tilde u) (hZ : 0 < Z) (hdet : (J u).det ≠ 0)
    (hgram : DifferentiableAt ℝ (fun w ↦ ((J w)ᵀ * J w).det) u) :
    gradient (fun w ↦ Real.log (pushforwardBoltzmannDensity U_tilde kBT Z J w)) u =
      kBT⁻¹ • molecularForce U_tilde u +
        (1 / 2 : ℝ) • gradient (fun w ↦ Real.log ((((J w)⁻¹)ᵀ * (J w)⁻¹).det)) u := by
  have hgram_pos : 0 < ((J u)ᵀ * J u).det := by
    rw [det_transpose_mul_self_eq_sq]
    exact sq_pos_of_ne_zero hdet
  have hev_pos : ∀ᶠ w in 𝓝 u, 0 < ((J w)ᵀ * J w).det :=
    hgram.continuousAt.eventually (Ioi_mem_nhds hgram_pos)
  have hev_log :
      (fun w ↦ Real.log ((((J w)⁻¹)ᵀ * (J w)⁻¹).det)) =ᶠ[𝓝 u]
        fun w ↦ -Real.log (((J w)ᵀ * J w).det) := by
    filter_upwards [hev_pos] with w _
    rw [det_transpose_mul_self_eq_sq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      inv_pow, ← det_transpose_mul_self_eq_sq, Real.log_inv]
  have hlog_gram : DifferentiableAt ℝ (fun w ↦ Real.log (((J w)ᵀ * J w).det)) u :=
    hgram.log hgram_pos.ne'
  have hneg_grad :
      gradient (fun w ↦ Real.log ((((J w)⁻¹)ᵀ * (J w)⁻¹).det)) u =
        -gradient (fun w ↦ Real.log (((J w)ᵀ * J w).det)) u := by
    have hneg_has :
        HasGradientAt (fun w ↦ -Real.log (((J w)ᵀ * J w).det))
          (-gradient (fun w ↦ Real.log (((J w)ᵀ * J w).det)) u) u := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 := (hasGradientAt_iff_hasFDerivAt.mp hlog_gram.hasGradientAt).neg
      refine h1.congr_fderiv ?_
      ext v
      simp
    have h2 :
        HasGradientAt (fun w ↦ Real.log ((((J w)⁻¹)ᵀ * (J w)⁻¹).det))
          (-gradient (fun w ↦ Real.log (((J w)ᵀ * J w).det)) u) u := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (hasGradientAt_iff_hasFDerivAt.mp hneg_has).congr_of_eventuallyEq hev_log
    exact h2.gradient
  rw [gradient_log_pushforwardBoltzmannDensity hU hZ hdet hgram, hneg_grad, smul_neg,
    sub_eq_add_neg]

end PushforwardBoltzmann

section CounterexampleAndWitness

/-- **Sign counterexample to Eq. (`eq:metric-correction`)** (`rem:metric`): for the 1D
diffeomorphism `φ(x) = exp x` with inverse `ψ(u) = log u` on `u > 0`, forward Jacobian
`J(u) = (∂φ/∂x)(ψ(u)) = !![u 0]`, flat potential `U_tilde = 0`, `kBT = 1`, and `Z = 1`, the true
pushforward Boltzmann score has 0th coordinate `-(u 0)⁻¹`, whereas the printed `+1 / 2` formula in
`eq:metric-correction` gives `+(u 0)⁻¹`. -/
theorem metricCorrectedFeatureScore_sign_counterexample
    (u : EuclideanSpace ℝ (Fin 1)) (hu : 0 < u 0) :
    gradient
        (fun w : EuclideanSpace ℝ (Fin 1) ↦
          Real.log (pushforwardBoltzmannDensity (fun _ ↦ 0) 1 1
            (fun v ↦ Matrix.of ![![v 0]]) w)) u ≠
      (1 : ℝ)⁻¹ • molecularForce (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) u +
        (1 / 2 : ℝ) • gradient
          (fun w : EuclideanSpace ℝ (Fin 1) ↦
            Real.log (((Matrix.of ![![w 0]])ᵀ * Matrix.of ![![w 0]]).det)) u := by
  let J : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun v ↦ Matrix.of ![![v 0]]
  have hdet_eq : ∀ w : EuclideanSpace ℝ (Fin 1), ((J w)ᵀ * J w).det = (w 0) ^ 2 := by
    intro w
    rw [det_transpose_mul_self_eq_sq, Matrix.det_fin_one]
    rfl
  have hcoord_fderiv :
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace.single 0 (1 : ℝ))) u := by
    have hfn :
        (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace.single 0 (1 : ℝ)) := by
      ext w
      simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [hfn]
    exact ContinuousLinearMap.hasFDerivAt _
  have hsq_fderiv :
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ ((J w)ᵀ * J w).det)
        ((2 * (u 0) ^ 1) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace.single 0 (1 : ℝ))) u := by
    simp_rw [hdet_eq]
    simpa [Nat.cast_ofNat] using hcoord_fderiv.pow 2
  have hlog_grad :
      HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.log (((J w)ᵀ * J w).det))
        ((2 * (u 0)⁻¹) • EuclideanSpace.single 0 (1 : ℝ)) u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hne : ((J u)ᵀ * J u).det ≠ 0 := by
      rw [hdet_eq]
      exact pow_ne_zero 2 hu.ne'
    refine (hsq_fderiv.log hne).congr_fderiv ?_
    ext v
    rw [hdet_eq]
    simp only [InnerProductSpace.toDual_apply_apply, _root_.smul_apply, smul_eq_mul,
      inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left, one_mul, pow_one]
    have hu_ne : u 0 ≠ 0 := hu.ne'
    field_simp [hu_ne]
  have hdet_u : (J u).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    exact hu.ne'
  have htrue :=
    gradient_log_pushforwardBoltzmannDensity
      (U_tilde := fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
      (kBT := 1) (Z := 1) (J := J)
      (differentiableAt_const (0 : ℝ)) zero_lt_one hdet_u hsq_fderiv.differentiableAt
  intro heq
  rw [htrue] at heq
  have hforce : molecularForce (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) u = 0 := by
    rw [molecularForce_def, gradient_fun_const, neg_zero]
  rw [hforce, smul_zero, zero_sub, zero_add, hlog_grad.gradient] at heq
  have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦
    inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) v) heq
  have hself : inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.orthonormal_single.1 0, one_pow]
  simp only [inner_neg_right, inner_smul_right, hself, mul_one] at hinner
  have hinv_pos : 0 < (u 0)⁻¹ := inv_pos.mpr hu
  linarith

/-- For the 1D diffeomorphism `φ(x) = exp x` with inverse `ψ(u) = log u` (`0 < u 0`), the
coordinate Jacobian matrix of `fderiv ℝ φ (ψ u)` in `EuclideanSpace.basisFun (Fin 1) ℝ` is
`Matrix.of ![![u 0]]`, matching the forward Jacobian in
`metricCorrectedFeatureScore_sign_counterexample`. -/
theorem jacobianMatrix_exp_log (u : EuclideanSpace ℝ (Fin 1)) (hu : 0 < u 0) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![Real.exp (x 0)])
        (WithLp.toLp 2 ![Real.log (u 0)])).toLinearMap =
      Matrix.of ![![u 0]] := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let c₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.log (u 0)]
  have hfn :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![Real.exp (x 0)]) =
        fun x ↦ Real.exp (c₀ x) • e₀ := by
    ext x i
    fin_cases i
    simp [c₀, e₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hf :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![Real.exp (x 0)])
        ((Real.exp (c₀ x₀) • c₀).smulRight e₀) x₀ := by
    rw [hfn]
    exact ((Real.hasDerivAt_exp (c₀ x₀)).comp_hasFDerivAt x₀ c₀.hasFDerivAt).smul_const e₀
  ext i j
  fin_cases i
  fin_cases j
  rw [LinearMap.toMatrix_apply, hf.fderiv]
  have hb0 : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0 = e₀ := by
    simp [e₀, EuclideanSpace.basisFun_apply]
  have hc₀_e₀ : c₀ e₀ = 1 := by
    simp [c₀, e₀, InnerProductSpace.toDual_apply_apply]
  have hx₀_val : Real.exp (c₀ x₀) = u 0 := by
    have hcx : c₀ x₀ = Real.log (u 0) := by
      simp [c₀, e₀, x₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [hcx, Real.exp_log hu]
  simp [hb0, hc₀_e₀, hx₀_val, e₀]

/-- Non-degenerate 3-atom right-triangle configuration `(0,0,0), (1,0,0), (0,1,0)` in `ℝ³`. -/
noncomputable def threeAtomConfig : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 0, 0]
  | 1 => WithLp.toLp 2 ![1, 0, 0]
  | 2 => WithLp.toLp 2 ![0, 1, 0]

private lemma threeAtomConfig_ne {p : AtomPair 3} :
    threeAtomConfig p.1.1 ≠ threeAtomConfig p.1.2 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j
  · exact absurd hij (by decide)
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [threeAtomConfig] at h0
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    norm_num [threeAtomConfig] at h1
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [threeAtomConfig] at h0
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)

private lemma norm_threeAtomConfig_zero_sub_one :
    ‖threeAtomConfig 0 - threeAtomConfig 1‖ = 1 := by
  have hsq : ‖threeAtomConfig 0 - threeAtomConfig 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, threeAtomConfig]
  nlinarith [norm_nonneg (threeAtomConfig 0 - threeAtomConfig 1)]

/-- **Non-vacuity witness for 3-atom feature-space drifting** (`sec:feature-drift`, `rem:metric`):
the right-triangle configuration `threeAtomConfig` has strictly positive pairwise distances,
analytical Fréchet differentiability of every pairwise distance, exact normal-equation recovery
`Jᵀ *ᵥ exactFeatureForce J F = F` for a concrete nonzero force `F = Jᵀ *ᵥ G₀`, and singular Gram
matrix `det (Jᵀ J) = 0`. -/
theorem threeAtom_featureSpace_nonvacuous :
    (∀ p : AtomPair 3, 0 < pairwiseDistanceMap threeAtomConfig p) ∧
    (∀ p : AtomPair 3,
      HasFDerivAt (fun z ↦ pairwiseDistanceMap z p)
        (distanceJacobianRowCLM threeAtomConfig p) threeAtomConfig) ∧
    (∃ F : Fin 3 × Fin 3 → ℝ, F ≠ 0 ∧
      (distanceJacobianMatrix threeAtomConfig)ᵀ *ᵥ
        exactFeatureForce (distanceJacobianMatrix threeAtomConfig) F = F) ∧
    ((distanceJacobianMatrix threeAtomConfig)ᵀ * distanceJacobianMatrix threeAtomConfig).det =
      0 := by
  refine ⟨?_, ?_, ?_, det_distanceJacobian_transpose_mul_self_eq_zero (by norm_num) threeAtomConfig⟩
  · intro p
    rw [pairwiseDistanceMap_def]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr threeAtomConfig_ne)
  · intro p
    exact hasFDerivAt_pairwiseDistanceMap_coord p threeAtomConfig_ne
  · let G₀ : AtomPair 3 → ℝ := fun _ ↦ 1
    let F : Fin 3 × Fin 3 → ℝ := (distanceJacobianMatrix threeAtomConfig)ᵀ *ᵥ G₀
    refine ⟨F, ?_, transpose_mulVec_exactFeatureForce_of_mem_range _ rfl⟩
    intro hF0
    have hcoord : F (0, 0) = 0 := congrFun hF0 (0, 0)
    have hval : F (0, 0) = -1 := by
      simp only [F, G₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
      let p01 : AtomPair 3 := ⟨(0, 1), by decide⟩
      rw [Finset.sum_eq_single p01]
      · rw [distanceJacobianMatrix_apply]
        simp only [p01, ite_true, unitBondVector_def, norm_threeAtomConfig_zero_sub_one, inv_one,
          one_smul, PiLp.sub_apply]
        norm_num [threeAtomConfig]
      · intro p _ hp
        rcases p with ⟨⟨i, j⟩, hij⟩
        fin_cases i <;> fin_cases j
        · exact absurd hij (by decide)
        · exact absurd rfl hp
        · rw [distanceJacobianMatrix_apply]
          simp only [unitBondVector_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          norm_num [threeAtomConfig]
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · rw [distanceJacobianMatrix_apply]
          simp
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    linarith

end CounterexampleAndWitness

end Papers.arxiv_2603_05527
