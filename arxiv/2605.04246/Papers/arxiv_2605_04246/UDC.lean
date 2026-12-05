module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian
   Distributions", arXiv:2605.04246, https://arxiv.org/abs/2605.04246. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2605_04246.UDCKernel

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Empirical Moments, Moment Matching, and Gaussian Reduction for Unbalanced Density Control

Formalizes the normalized empirical state-control moments, generalized Schur-complement regression
gain and conditional control covariance, moment-matching affine-Gaussian Markov policy, and the
variational Gaussian reduction theorem for unbalanced density control (UDC) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2605_04246.covMatrix_map_sumEquivProd_symm`.
* `Papers.arxiv_2605_04246.udcNormJointLaw`, `Papers.arxiv_2605_04246.udcStateMean`,
  `Papers.arxiv_2605_04246.udcStateCov`, `Papers.arxiv_2605_04246.udcControlMean`,
  `Papers.arxiv_2605_04246.udcControlCov`, `Papers.arxiv_2605_04246.udcCrossCov`,
  `Papers.arxiv_2605_04246.udcRegressionGain`, `Papers.arxiv_2605_04246.udcCondControlCov`.
* `Papers.arxiv_2605_04246.udcGaussianInit`, `Papers.arxiv_2605_04246.udcGaussianPolicy`.
* `Papers.arxiv_2605_04246.posSemidef_udcCondControlCov`,
  `Papers.arxiv_2605_04246.udcRegressionGain_mul_udcStateCov`,
  `Papers.arxiv_2605_04246.covMatrix_map_residual_udcNormJointLaw`,
  `Papers.arxiv_2605_04246.udcStateMean_stepNextIdx`,
  `Papers.arxiv_2605_04246.udcStateCov_stepNextIdx`,
  `Papers.arxiv_2605_04246.udcStateCov_stepNextIdx_feedback`,
  `Papers.arxiv_2605_04246.integral_norm_snd_sq_stateTrajectory`,
  `Papers.arxiv_2605_04246.stateTrajectory_udcGaussian`,
  `Papers.arxiv_2605_04246.isAdmissibleUDC_udcGaussian`,
  `Papers.arxiv_2605_04246.udcNormJointLaw_udcGaussian`,
  `Papers.arxiv_2605_04246.udc_moment_match`,
  `Papers.arxiv_2605_04246.udcObjective_udcGaussian_le`.

## Source correspondence

* `\label{lemma:udc:moment-match}`, `\label{thm:udc_gaussian_restriction}` in
  `sections/4-Glob_Sol_UDC.tex` (`arXiv:2605.04246`): `udcNormJointLaw`, `udcGaussianInit`,
  `udcGaussianPolicy`, `udcNormJointLaw_udcGaussian`, `udc_moment_match`,
  `integral_norm_snd_sq_stateTrajectory`, `udcObjective_udcGaussian_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Matrix Real Set Topology
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2605_04246

section EmpiricalMomentsAndGaussianReduction

private lemma toEuclideanLin_mul_apply {m n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  change ((A * B).toEuclideanLin x).ofLp i = (A.toEuclideanLin (B.toEuclideanLin x)).ofLp i
  rw [ofLp_toEuclideanLin, ofLp_toEuclideanLin, ofLp_toEuclideanLin, Matrix.mulVec_mulVec]

private lemma covMatrix_map_toEuclideanLin {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι]
    (q : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure q] (hq : MemLp id 2 q)
    (L : Matrix κ ι ℝ) :
    TauCeti.covMatrix (q.map L.toEuclideanLin) = L * TauCeti.covMatrix q * Lᵀ := by
  classical
  let _ := Fintype.ofFinite κ
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := L.toEuclideanLin.toContinuousLinearMap
  have hmem_map : MemLp id 2 (q.map T) :=
    (memLp_map_measure_iff aestronglyMeasurable_id T.measurable.aemeasurable).mpr
      (T.comp_memLp' hq)
  have hLadj : L.toEuclideanLin.adjoint = Lᵀ.toEuclideanLin := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint L).symm
  have hadj : ∀ u : EuclideanSpace ℝ κ, T.adjoint u = Lᵀ.toEuclideanLin u := fun u ↦ by
    change L.toEuclideanLin.adjoint u = Lᵀ.toEuclideanLin u; rw [hLadj]
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  change ⟪u, (TauCeti.covMatrix (q.map T)).toEuclideanLin v⟫ =
    ⟪u, (L * TauCeti.covMatrix q * Lᵀ).toEuclideanLin v⟫
  rw [← TauCeti.covarianceBilin_eq_covMatrix (q.map T) hmem_map u v,
    covarianceBilin_map hq T u v, hadj u, hadj v, TauCeti.covarianceBilin_eq_covMatrix q hq,
    toEuclideanLin_mul_apply (L * TauCeti.covMatrix q) Lᵀ v,
    toEuclideanLin_mul_apply L (TauCeti.covMatrix q) (Lᵀ.toEuclideanLin v),
    ← hLadj, LinearMap.adjoint_inner_left]

/-- Block decomposition of `TauCeti.covMatrix` on `p.map EuclideanSpace.sumEquivProd.symm`. -/
theorem covMatrix_map_sumEquivProd_symm {d d' : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d'))) :
    TauCeti.covMatrix (p.map EuclideanSpace.sumEquivProd.symm) =
      Matrix.fromBlocks (TauCeti.covMatrix p.fst) (crossCovMatrix p Prod.snd Prod.fst)ᵀ
        (crossCovMatrix p Prod.snd Prod.fst) (TauCeti.covMatrix p.snd) := by
  ext (i | i) (j | j)
  · rw [TauCeti.covMatrix_apply, Matrix.fromBlocks_apply₁₁, TauCeti.covMatrix_apply,
      covariance_map (by fun_prop) (by fun_prop) (by fun_prop),
      Measure.fst, covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]; rfl
  · rw [TauCeti.covMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply,
      crossCovMatrix_apply, covariance_map (by fun_prop) (by fun_prop) (by fun_prop),
      covariance_comm]; rfl
  · rw [TauCeti.covMatrix_apply, Matrix.fromBlocks_apply₂₁, crossCovMatrix_apply,
      covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]; rfl
  · rw [TauCeti.covMatrix_apply, Matrix.fromBlocks_apply₂₂, TauCeti.covMatrix_apply,
      covariance_map (by fun_prop) (by fun_prop) (by fun_prop),
      Measure.snd, covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]; rfl

private lemma normalizeMeasure_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) :
    normalizeMeasure (μ.map f) = (normalizeMeasure μ).map f := by
  by_cases h0 : μ = 0
  · subst h0; simp
  · rw [normalizeMeasure_def, normalizeMeasure_def, Measure.map_apply hf MeasurableSet.univ,
      Set.preimage_univ, Measure.map_smul]; exact hf.aemeasurable

section MomentDefs

variable {d d' T : ℕ} (sys : LinearControlSystem d d')
  (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T)

/-- Normalized empirical joint state-control distribution `normalizeMeasure (π_s ⊗ₘ U_s)`. -/
noncomputable def udcNormJointLaw (s : Fin (T - 1)) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d')) :=
  normalizeMeasure (stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s)

/-- Definitional unfolding of `udcNormJointLaw`. -/
theorem udcNormJointLaw_def (s : Fin (T - 1)) :
    udcNormJointLaw sys p1 U s =
      normalizeMeasure (stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s) := by rfl

/-- Empirical normalized state mean `m_t = ∫ x, x ∂normalizeMeasure π_t`. -/
noncomputable def udcStateMean (t : Fin T) : EuclideanSpace ℝ (Fin d) :=
  ∫ x, x ∂normalizeMeasure (stateTrajectory sys p1 U t)

/-- Definitional unfolding of `udcStateMean`. -/
theorem udcStateMean_def (t : Fin T) :
    udcStateMean sys p1 U t = ∫ x, x ∂normalizeMeasure (stateTrajectory sys p1 U t) := by rfl

/-- Empirical normalized state covariance `Σ_t = covMatrix (normalizeMeasure π_t)`. -/
noncomputable def udcStateCov (t : Fin T) : Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.covMatrix (normalizeMeasure (stateTrajectory sys p1 U t))

/-- Definitional unfolding of `udcStateCov`. -/
theorem udcStateCov_def (t : Fin T) :
    udcStateCov sys p1 U t =
      TauCeti.covMatrix (normalizeMeasure (stateTrajectory sys p1 U t)) := by rfl

/-- Empirical normalized control mean `ū_s = ∫ p, p.2 ∂p_s`. -/
noncomputable def udcControlMean (s : Fin (T - 1)) : EuclideanSpace ℝ (Fin d') :=
  ∫ p, p.2 ∂udcNormJointLaw sys p1 U s

/-- Definitional unfolding of `udcControlMean`. -/
theorem udcControlMean_def (s : Fin (T - 1)) :
    udcControlMean sys p1 U s = ∫ p, p.2 ∂udcNormJointLaw sys p1 U s := by rfl

/-- Empirical normalized control covariance `Σ_s^u = covMatrix (p_s.map Prod.snd)`. -/
noncomputable def udcControlCov (s : Fin (T - 1)) : Matrix (Fin d') (Fin d') ℝ :=
  TauCeti.covMatrix ((udcNormJointLaw sys p1 U s).map Prod.snd)

/-- Definitional unfolding of `udcControlCov`. -/
theorem udcControlCov_def (s : Fin (T - 1)) :
    udcControlCov sys p1 U s = TauCeti.covMatrix ((udcNormJointLaw sys p1 U s).map Prod.snd) := by
  rfl

/-- Empirical normalized control-state cross-covariance `Λ_s = crossCovMatrix p_s snd fst`. -/
noncomputable def udcCrossCov (s : Fin (T - 1)) : Matrix (Fin d') (Fin d) ℝ :=
  crossCovMatrix (udcNormJointLaw sys p1 U s) Prod.snd Prod.fst

/-- Definitional unfolding of `udcCrossCov`. -/
theorem udcCrossCov_def (s : Fin (T - 1)) :
    udcCrossCov sys p1 U s = crossCovMatrix (udcNormJointLaw sys p1 U s) Prod.snd Prod.fst := by
  rfl

/-- Generalized Schur-complement regression gain `Λ_s * (Σ_s)⁺`. -/
noncomputable def udcRegressionGain (s : Fin (T - 1)) : Matrix (Fin d') (Fin d) ℝ :=
  udcCrossCov sys p1 U s * (udcStateCov sys p1 U (stepCurrIdx s)).hermitianPseudoInverse

/-- Definitional unfolding of `udcRegressionGain`. -/
theorem udcRegressionGain_def (s : Fin (T - 1)) :
    udcRegressionGain sys p1 U s =
      udcCrossCov sys p1 U s * (udcStateCov sys p1 U (stepCurrIdx s)).hermitianPseudoInverse := by
  rfl

/-- Generalized Schur-complement conditional control covariance `Σ_s^u - Λ_s * (Σ_s)⁺ * Λ_sᵀ`. -/
noncomputable def udcCondControlCov (s : Fin (T - 1)) : Matrix (Fin d') (Fin d') ℝ :=
  udcControlCov sys p1 U s -
    udcCrossCov sys p1 U s * (udcStateCov sys p1 U (stepCurrIdx s)).hermitianPseudoInverse *
      (udcCrossCov sys p1 U s)ᵀ

/-- Definitional unfolding of `udcCondControlCov`. -/
theorem udcCondControlCov_def (s : Fin (T - 1)) :
    udcCondControlCov sys p1 U s =
      udcControlCov sys p1 U s -
        udcCrossCov sys p1 U s * (udcStateCov sys p1 U (stepCurrIdx s)).hermitianPseudoInverse *
          (udcCrossCov sys p1 U s)ᵀ := by rfl

/-- Moment-matched unbalanced Gaussian initial state measure
`π_1^G = unbalancedGaussian (totalMass p1) m_1 Σ_1`. -/
noncomputable def udcGaussianInit : Measure (EuclideanSpace ℝ (Fin d)) :=
  unbalancedGaussian (totalMass p1) (∫ x, x ∂normalizeMeasure p1)
    (TauCeti.covMatrix (normalizeMeasure p1))

/-- Definitional unfolding of `udcGaussianInit`. -/
theorem udcGaussianInit_def :
    udcGaussianInit p1 =
      unbalancedGaussian (totalMass p1) (∫ x, x ∂normalizeMeasure p1)
        (TauCeti.covMatrix (normalizeMeasure p1)) := by rfl

/-- Zero-measure behavior of `udcGaussianInit`. -/
@[simp, grind =]
theorem udcGaussianInit_zero :
    udcGaussianInit (0 : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [udcGaussianInit_def]; simp

/-- Moment-matched affine-Gaussian Markov control policy
`U_s^G(· | x) = N(ū_s + Λ_s Σ_s⁺ (x - m_s), Σ_s^u - Λ_s Σ_s⁺ Λ_sᵀ)`. -/
noncomputable def udcGaussianPolicy : ControlPolicy d d' T :=
  fun s ↦ affineGaussianKernel (udcStateMean sys p1 U (stepCurrIdx s)) (udcControlMean sys p1 U s)
    (udcRegressionGain sys p1 U s) (udcCondControlCov sys p1 U s)

/-- Definitional unfolding of `udcGaussianPolicy`. -/
theorem udcGaussianPolicy_def :
    udcGaussianPolicy sys p1 U =
      fun s ↦ affineGaussianKernel (udcStateMean sys p1 U (stepCurrIdx s))
        (udcControlMean sys p1 U s) (udcRegressionGain sys p1 U s)
        (udcCondControlCov sys p1 U s) := by rfl

/-- Evaluation of `udcGaussianPolicy` at step `s`. -/
@[simp, grind =]
theorem udcGaussianPolicy_apply (s : Fin (T - 1)) :
    udcGaussianPolicy sys p1 U s =
      affineGaussianKernel (udcStateMean sys p1 U (stepCurrIdx s)) (udcControlMean sys p1 U s)
        (udcRegressionGain sys p1 U s) (udcCondControlCov sys p1 U s) := by rfl

end MomentDefs

section MomentProperties

variable {d d' T : ℕ} {sys : LinearControlSystem d d'}
  {p1 : Measure (EuclideanSpace ℝ (Fin d))} {U : ControlPolicy d d' T}

/-- First marginal of `udcNormJointLaw` equals the normalized current state distribution. -/
@[simp]
theorem fst_udcNormJointLaw (hadm : IsAdmissibleUDC sys p1 U) (s : Fin (T - 1)) :
    (udcNormJointLaw sys p1 U s).fst =
      normalizeMeasure (stateTrajectory sys p1 U (stepCurrIdx s)) := by
  have := (hadm.state_mem (stepCurrIdx s)).isFiniteMeasure; have := hadm.markov s
  rw [udcNormJointLaw_def, ← normalizeMeasure_fst, Measure.fst_compProd]

/-- For an admissible UDC pair with positive mass, `udcNormJointLaw` is a probability measure. -/
theorem isProbabilityMeasure_udcNormJointLaw [NeZero T] (hadm : IsAdmissibleUDC sys p1 U)
    (hc : 0 < totalMass p1) (s : Fin (T - 1)) :
    IsProbabilityMeasure (udcNormJointLaw sys p1 U s) := by
  have hp1_fin : IsFiniteMeasure p1 := by
    simpa only [stateTrajectory_initialIdx] using (hadm.state_mem (initialIdx T)).isFiniteMeasure
  have := (hadm.state_mem (stepCurrIdx s)).isFiniteMeasure; have := hadm.markov s
  have hmass : totalMass (stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s) = totalMass p1 := by
    rw [← totalMass_fst, Measure.fst_compProd,
      totalMass_stateTrajectory sys p1 U hadm.markov (stepCurrIdx s)]
  exact isProbabilityMeasure_normalizeMeasure (hmass ▸ hc)

/-- Every `udcNormJointLaw` of an admissible UDC pair has finite second moment. -/
theorem hasFiniteSecondMoment_udcNormJointLaw (hadm : IsAdmissibleUDC sys p1 U)
    (s : Fin (T - 1)) : HasFiniteSecondMoment (udcNormJointLaw sys p1 U s) := by
  have hcurr := hadm.state_mem (stepCurrIdx s)
  have := hcurr.isFiniteMeasure; have := hadm.markov s
  set μs := stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s
  have hmem₁ : MemLp Prod.fst 2 μs := by
    have h := hcurr.memLp_two
    rw [← Measure.fst_compProd (μ := stateTrajectory sys p1 U (stepCurrIdx s)) (κ := U s)] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp h
  have hmem₂ : MemLp Prod.snd 2 μs :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr (hadm.control_integrable s)
  have hsum := ((ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d'))).comp_memLp' hmem₁).add
    ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d'))).comp_memLp' hmem₂)
  exact HasFiniteSecondMoment.normalizeMeasure
    ⟨inferInstance, hsum.ae_eq (.of_forall fun p ↦ by ext <;> simp)⟩

/-- Joint `2 × 2` block covariance identity of `udcNormJointLaw` under `sumEquivProd.symm`. -/
theorem covMatrix_udcNormJointLaw_sumEquivProd_symm (hadm : IsAdmissibleUDC sys p1 U)
    (s : Fin (T - 1)) :
    TauCeti.covMatrix ((udcNormJointLaw sys p1 U s).map EuclideanSpace.sumEquivProd.symm) =
      Matrix.fromBlocks (udcStateCov sys p1 U (stepCurrIdx s)) (udcCrossCov sys p1 U s)ᵀ
        (udcCrossCov sys p1 U s) (udcControlCov sys p1 U s) := by
  rw [covMatrix_map_sumEquivProd_symm, fst_udcNormJointLaw hadm s, udcStateCov_def,
    udcCrossCov_def, udcControlCov_def, Measure.snd]

/-- Joint positive-semidefiniteness of the empirical state-control covariance block matrix. -/
theorem posSemidef_fromBlocks_udcMoments (hadm : IsAdmissibleUDC sys p1 U) (s : Fin (T - 1)) :
    (Matrix.fromBlocks (udcStateCov sys p1 U (stepCurrIdx s)) (udcCrossCov sys p1 U s)ᵀ
      (udcCrossCov sys p1 U s) (udcControlCov sys p1 U s)).PosSemidef := by
  have := (hasFiniteSecondMoment_udcNormJointLaw hadm s).isFiniteMeasure
  have hq := (hasFiniteSecondMoment_udcNormJointLaw hadm s).map_continuousLinearMap
    EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap
  rw [← covMatrix_udcNormJointLaw_sumEquivProd_symm hadm s]
  exact TauCeti.posSemidef_covMatrix _ hq.memLp_two

/-- Every empirical state covariance `udcStateCov sys p1 U t` is positive semidefinite. -/
theorem posSemidef_udcStateCov (hadm : IsAdmissibleUDC sys p1 U) (t : Fin T) :
    (udcStateCov sys p1 U t).PosSemidef := by
  have h := (hadm.state_mem t).normalizeMeasure; have := h.isFiniteMeasure
  exact TauCeti.posSemidef_covMatrix _ h.memLp_two

/-- By Albert's generalized Schur complement theorem, `udcCondControlCov` is positive semidefinite
and `udcRegressionGain` satisfies `Λ_s * Σ_s⁺ * Σ_s = Λ_s`. -/
theorem posSemidef_udcCondControlCov_and_mul_stateCov (hadm : IsAdmissibleUDC sys p1 U)
    (s : Fin (T - 1)) :
    (udcCondControlCov sys p1 U s).PosSemidef ∧
      udcRegressionGain sys p1 U s * udcStateCov sys p1 U (stepCurrIdx s) =
        udcCrossCov sys p1 U s := by
  have hblk' : (Matrix.fromBlocks (udcStateCov sys p1 U (stepCurrIdx s))
      (udcCrossCov sys p1 U s)ᵀ ((udcCrossCov sys p1 U s)ᵀ)ᵀ
      (udcControlCov sys p1 U s)).PosSemidef := by
    simpa only [Matrix.transpose_transpose] using posSemidef_fromBlocks_udcMoments hadm s
  obtain ⟨hS, hker, hschur⟩ :=
    Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁.mp hblk'
  rw [Matrix.transpose_transpose] at hschur
  refine ⟨by simpa only [udcCondControlCov_def] using hschur, ?_⟩
  have htr := congrArg Matrix.transpose hker
  have hsymS := (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq
  have hsymP := (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_hermitianPseudoInverse
    (udcStateCov sys p1 U (stepCurrIdx s)))).eq
  simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_transpose, Matrix.transpose_zero, hsymS, hsymP, Matrix.mul_sub,
    Matrix.mul_one, sub_eq_zero] at htr
  rw [udcRegressionGain_def, Matrix.mul_assoc]; exact htr.symm

/-- Positive-semidefiniteness of `udcCondControlCov`. -/
theorem posSemidef_udcCondControlCov (hadm : IsAdmissibleUDC sys p1 U) (s : Fin (T - 1)) :
    (udcCondControlCov sys p1 U s).PosSemidef :=
  (posSemidef_udcCondControlCov_and_mul_stateCov hadm s).1

/-- Albert range-absorption identity `udcRegressionGain * udcStateCov = udcCrossCov`. -/
theorem udcRegressionGain_mul_udcStateCov (hadm : IsAdmissibleUDC sys p1 U) (s : Fin (T - 1)) :
    udcRegressionGain sys p1 U s * udcStateCov sys p1 U (stepCurrIdx s) =
      udcCrossCov sys p1 U s :=
  (posSemidef_udcCondControlCov_and_mul_stateCov hadm s).2

private lemma udcRegression_algebra (hadm : IsAdmissibleUDC sys p1 U) (s : Fin (T - 1)) :
    udcStateCov sys p1 U (stepCurrIdx s) * (udcRegressionGain sys p1 U s)ᵀ =
        (udcCrossCov sys p1 U s)ᵀ ∧
      udcRegressionGain sys p1 U s * udcStateCov sys p1 U (stepCurrIdx s) *
          (udcRegressionGain sys p1 U s)ᵀ + udcCondControlCov sys p1 U s =
        udcControlCov sys p1 U s := by
  have habs := udcRegressionGain_mul_udcStateCov hadm s
  have hsymS := (Matrix.isHermitian_iff_isSymm.mp
    (posSemidef_udcStateCov hadm (stepCurrIdx s)).isHermitian).eq
  have hsymP := (Matrix.isHermitian_iff_isSymm.mp
    (Matrix.isHermitian_hermitianPseudoInverse (udcStateCov sys p1 U (stepCurrIdx s)))).eq
  refine ⟨?_, ?_⟩
  · have h := congrArg Matrix.transpose habs; rwa [Matrix.transpose_mul, hsymS] at h
  · rw [habs, udcRegressionGain_def, Matrix.transpose_mul, hsymP, udcCondControlCov_def,
      Matrix.mul_assoc, add_sub_cancel]

/-- Covariance of the regression residual `p.2 - (udcRegressionGain s) p.1` under
`udcNormJointLaw` equals `udcCondControlCov`. -/
theorem covMatrix_map_residual_udcNormJointLaw (hadm : IsAdmissibleUDC sys p1 U)
    (s : Fin (T - 1)) :
    TauCeti.covMatrix ((udcNormJointLaw sys p1 U s).map
        (fun p ↦ p.2 - (udcRegressionGain sys p1 U s).toEuclideanLin p.1)) =
      udcCondControlCov sys p1 U s := by
  have := (hasFiniteSecondMoment_udcNormJointLaw hadm s).isFiniteMeasure
  set K := udcRegressionGain sys p1 U s
  let R := rowPair (-K) (1 : Matrix (Fin d') (Fin d') ℝ)
  let q := (udcNormJointLaw sys p1 U s).map EuclideanSpace.sumEquivProd.symm
  have hq : HasFiniteSecondMoment q :=
    (hasFiniteSecondMoment_udcNormJointLaw hadm s).map_continuousLinearMap
      EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap
  have hfn : ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') ↦
        p.2 - K.toEuclideanLin p.1) ∘
        (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (Fin d ⊕ Fin d') →
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d'))) = R.toEuclideanLin := by
    funext z; simp only [R, Function.comp_apply, rowPair_toEuclideanLin_apply]
    have hneg : (-K).toEuclideanLin = -K.toEuclideanLin := map_neg _ _
    rw [hneg]; simp [sub_eq_neg_add]
  have hmap_eq : (udcNormJointLaw sys p1 U s).map (fun p ↦ p.2 - K.toEuclideanLin p.1) =
      q.map R.toEuclideanLin := by
    have hsymm : q.map EuclideanSpace.sumEquivProd = udcNormJointLaw sys p1 U s := by
      dsimp only [q]; rw [Measure.map_map (by fun_prop) (by fun_prop)]; simp
    rw [← hsymm, Measure.map_map (by fun_prop) (by fun_prop), hfn]
  have habs := udcRegressionGain_mul_udcStateCov hadm s
  have hsymP := (Matrix.isHermitian_iff_isSymm.mp
    (Matrix.isHermitian_hermitianPseudoInverse (udcStateCov sys p1 U (stepCurrIdx s)))).eq
  have hKT : Kᵀ = (udcStateCov sys p1 U (stepCurrIdx s)).hermitianPseudoInverse *
      (udcCrossCov sys p1 U s)ᵀ := by
    simp only [K, udcRegressionGain_def, Matrix.transpose_mul]; rw [hsymP]
  rw [hmap_eq, covMatrix_map_toEuclideanLin q hq.memLp_two R,
    covMatrix_udcNormJointLaw_sumEquivProd_symm hadm s, rowPair_mul_fromBlocks_mul_transpose]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_neg,
    Matrix.transpose_one, neg_neg, K, habs, hKT, udcCondControlCov_def, Matrix.mul_assoc]
  rw [udcRegressionGain_def, Matrix.mul_assoc]; abel

/-- Empirical one-step state mean recursion `m_{s+1} = A m_s + B ū_s` along any admissible UDC
pair. -/
theorem udcStateMean_stepNextIdx (hadm : IsAdmissibleUDC sys p1 U) (s : Fin (T - 1)) :
    udcStateMean sys p1 U (stepNextIdx s) =
      sys.A.toEuclideanLin (udcStateMean sys p1 U (stepCurrIdx s)) +
        sys.B.toEuclideanLin (udcControlMean sys p1 U s) := by
  have := (hasFiniteSecondMoment_udcNormJointLaw hadm s).isFiniteMeasure
  have hint : Integrable id (udcNormJointLaw sys p1 U s) :=
    (hasFiniteSecondMoment_udcNormJointLaw hadm s).memLp_two.integrable one_le_two
  have hfst : Integrable Prod.fst (udcNormJointLaw sys p1 U s) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d'))).integrable_comp hint
  have hsnd : Integrable Prod.snd (udcNormJointLaw sys p1 U s) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d'))).integrable_comp hint
  have hA : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') ↦
      sys.A.toEuclideanLin p.1) (udcNormJointLaw sys p1 U s) :=
    sys.A.toEuclideanLin.toContinuousLinearMap.integrable_comp hfst
  have hB : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') ↦
      sys.B.toEuclideanLin p.2) (udcNormJointLaw sys p1 U s) :=
    sys.B.toEuclideanLin.toContinuousLinearMap.integrable_comp hsnd
  rw [udcStateMean_def, stateTrajectory_succ, normalizeMeasure_map _ sys.measurable_stepMap,
    ← udcNormJointLaw_def]
  change ∫ x, id x ∂(Measure.map sys.stepMap (udcNormJointLaw sys p1 U s)) = _
  rw [integral_map sys.measurable_stepMap.aemeasurable aestronglyMeasurable_id]
  simp_rw [id_eq, LinearControlSystem.stepMap_apply]
  rw [integral_add hA hB]
  change (∫ p, sys.A.toEuclideanLin.toContinuousLinearMap p.1 ∂udcNormJointLaw sys p1 U s) +
      (∫ p, sys.B.toEuclideanLin.toContinuousLinearMap p.2 ∂udcNormJointLaw sys p1 U s) = _
  rw [sys.A.toEuclideanLin.toContinuousLinearMap.integral_comp_comm hfst,
    sys.B.toEuclideanLin.toContinuousLinearMap.integral_comp_comm hsnd]
  have h1 : ∫ x, x.1 ∂udcNormJointLaw sys p1 U s = udcStateMean sys p1 U (stepCurrIdx s) := by
    rw [udcStateMean_def, ← fst_udcNormJointLaw hadm s, Measure.fst]
    exact (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
  rw [h1, ← udcControlMean_def]
  rfl

/-- Empirical one-step state covariance recursion
`Σ_{s+1} = A Σ_s Aᵀ + A Λ_sᵀ Bᵀ + B Λ_s Aᵀ + B Σ_s^u Bᵀ` along any admissible UDC pair. -/
theorem udcStateCov_stepNextIdx (hadm : IsAdmissibleUDC sys p1 U) (s : Fin (T - 1)) :
    udcStateCov sys p1 U (stepNextIdx s) =
      sys.A * udcStateCov sys p1 U (stepCurrIdx s) * sys.Aᵀ +
        sys.A * (udcCrossCov sys p1 U s)ᵀ * sys.Bᵀ +
        sys.B * udcCrossCov sys p1 U s * sys.Aᵀ +
        sys.B * udcControlCov sys p1 U s * sys.Bᵀ := by
  have := (hasFiniteSecondMoment_udcNormJointLaw hadm s).isFiniteMeasure
  let F := rowPair sys.A sys.B
  let q := (udcNormJointLaw sys p1 U s).map EuclideanSpace.sumEquivProd.symm
  have hq : HasFiniteSecondMoment q :=
    (hasFiniteSecondMoment_udcNormJointLaw hadm s).map_continuousLinearMap
      EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap
  have hstep : (sys.stepMap ∘ (EuclideanSpace.sumEquivProd :
        EuclideanSpace ℝ (Fin d ⊕ Fin d') →
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d'))) = F.toEuclideanLin := by
    funext z; simp only [F, Function.comp_apply, LinearControlSystem.stepMap_apply,
      rowPair_toEuclideanLin_apply]
  have hmap_eq : normalizeMeasure (stateTrajectory sys p1 U (stepNextIdx s)) =
      q.map F.toEuclideanLin := by
    have hsymm : q.map EuclideanSpace.sumEquivProd = udcNormJointLaw sys p1 U s := by
      dsimp only [q]; rw [Measure.map_map (by fun_prop) (by fun_prop)]; simp
    rw [stateTrajectory_succ, normalizeMeasure_map _ sys.measurable_stepMap,
      ← udcNormJointLaw_def, ← hsymm, Measure.map_map sys.measurable_stepMap (by fun_prop), hstep]
  rw [udcStateCov_def, hmap_eq, covMatrix_map_toEuclideanLin q hq.memLp_two F,
    covMatrix_udcNormJointLaw_sumEquivProd_symm hadm s, rowPair_mul_fromBlocks_mul_transpose]
  abel

/-- Closed-loop feedback form `(A + B K_s) Σ_s (A + B K_s)ᵀ + B Σ_s^u Bᵀ = Σ_{s+1}` of the
empirical state covariance recursion along any admissible UDC pair. -/
theorem udcStateCov_stepNextIdx_feedback (hadm : IsAdmissibleUDC sys p1 U)
    (s : Fin (T - 1)) :
    (sys.A + sys.B * udcRegressionGain sys p1 U s) * udcStateCov sys p1 U (stepCurrIdx s) *
        (sys.A + sys.B * udcRegressionGain sys p1 U s)ᵀ +
      sys.B * udcCondControlCov sys p1 U s * sys.Bᵀ =
      udcStateCov sys p1 U (stepNextIdx s) := by
  have habs := udcRegressionGain_mul_udcStateCov hadm s
  obtain ⟨habsT, hKSKQ⟩ := udcRegression_algebra hadm s
  calc (sys.A + sys.B * udcRegressionGain sys p1 U s) * udcStateCov sys p1 U (stepCurrIdx s) *
        (sys.A + sys.B * udcRegressionGain sys p1 U s)ᵀ +
        sys.B * udcCondControlCov sys p1 U s * sys.Bᵀ
      = sys.A * udcStateCov sys p1 U (stepCurrIdx s) * sys.Aᵀ +
          sys.A * (udcStateCov sys p1 U (stepCurrIdx s) * (udcRegressionGain sys p1 U s)ᵀ) *
            sys.Bᵀ +
          sys.B * (udcRegressionGain sys p1 U s * udcStateCov sys p1 U (stepCurrIdx s)) * sys.Aᵀ +
          sys.B * (udcRegressionGain sys p1 U s * udcStateCov sys p1 U (stepCurrIdx s) *
            (udcRegressionGain sys p1 U s)ᵀ + udcCondControlCov sys p1 U s) * sys.Bᵀ := by
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_assoc]; abel
    _ = udcStateCov sys p1 U (stepNextIdx s) := by
        rw [hKSKQ, habs, habsT, udcStateCov_stepNextIdx hadm s]

/-- Empirical quadratic control effort decomposition
`∫ p, ‖p.2‖ ^ 2 ∂(π_s ⊗ₘ U_s) = totalMass p1 * (tr Σ_s^u + ‖ū_s‖ ^ 2)`. -/
theorem integral_norm_snd_sq_stateTrajectory [NeZero T] (hadm : IsAdmissibleUDC sys p1 U)
    (s : Fin (T - 1)) :
    ∫ p, ‖p.2‖ ^ 2 ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s) =
      totalMass p1 * ((udcControlCov sys p1 U s).trace + ‖udcControlMean sys p1 U s‖ ^ 2) := by
  have hp1_fin : IsFiniteMeasure p1 := by
    simpa only [stateTrajectory_initialIdx] using (hadm.state_mem (initialIdx T)).isFiniteMeasure
  rcases (totalMass_nonneg p1).eq_or_lt with h0 | hc
  · have hp0 : p1 = 0 := (totalMass_eq_zero_iff p1).mp h0.symm; subst hp0; simp
  · have := (hadm.state_mem (stepCurrIdx s)).isFiniteMeasure; have := hadm.markov s
    set μs := stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s
    have hmass : totalMass μs = totalMass p1 := by
      rw [← totalMass_fst, Measure.fst_compProd,
        totalMass_stateTrajectory sys p1 U hadm.markov (stepCurrIdx s)]
    have := isProbabilityMeasure_udcNormJointLaw hadm hc s
    let νs := (udcNormJointLaw sys p1 U s).map Prod.snd
    have : IsProbabilityMeasure νs :=
      ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; simp⟩
    have hmean_ν : ∫ u, u ∂νs = udcControlMean sys p1 U s := by
      change ∫ u, id u ∂νs = _
      rw [udcControlMean_def, integral_map measurable_snd.aemeasurable aestronglyMeasurable_id]
      rfl
    have hprob_int : ∫ p, ‖p.2‖ ^ 2 ∂udcNormJointLaw sys p1 U s =
        (udcControlCov sys p1 U s).trace + ‖udcControlMean sys p1 U s‖ ^ 2 := by
      calc ∫ p, ‖p.2‖ ^ 2 ∂udcNormJointLaw sys p1 U s
          = ∫ u, ‖u - 0‖ ^ 2 ∂νs := by
            rw [integral_map measurable_snd.aemeasurable (by fun_prop)]; simp only [sub_zero]
        _ = ‖∫ u, u ∂νs - 0‖ ^ 2 + (TauCeti.covMatrix νs).trace :=
            TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
              νs (hasFiniteSecondMoment_udcNormJointLaw hadm s).snd.memLp_two 0
        _ = (udcControlCov sys p1 U s).trace + ‖udcControlMean sys p1 U s‖ ^ 2 := by
            rw [hmean_ν, sub_zero, udcControlCov_def, add_comm]
    conv_lhs => rw [← ofReal_smul_normalizeMeasure μs, hmass, ← udcNormJointLaw_def]
    rw [integral_smul_measure, hprob_int, ENNReal.toReal_ofReal hc.le, smul_eq_mul]

/-- Exact state-measure trajectory induced by `(udcGaussianInit p1, udcGaussianPolicy sys p1 U)`:
at every time `t : Fin T`, `π_t^G` equals `unbalancedGaussian (totalMass p1) m_t Σ_t`. -/
theorem stateTrajectory_udcGaussian (hadm : IsAdmissibleUDC sys p1 U) (t : Fin T) :
    stateTrajectory sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) t =
      unbalancedGaussian (totalMass p1) (udcStateMean sys p1 U t) (udcStateCov sys p1 U t) := by
  rcases t with ⟨n, hn⟩
  induction n with
  | zero =>
    rw [stateTrajectory_zero, udcGaussianInit_def, udcStateMean_def, udcStateCov_def,
      stateTrajectory_zero]
  | succ n ih =>
    let s : Fin (T - 1) := ⟨n, by omega⟩
    have hcurr : stateTrajectory sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U)
        (stepCurrIdx s) = unbalancedGaussian (totalMass p1)
          (udcStateMean sys p1 U (stepCurrIdx s)) (udcStateCov sys p1 U (stepCurrIdx s)) :=
      ih (by omega)
    rw [stateTrajectory_succ_mk sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) s hn
      (by omega)]
    change (stateTrajectory sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) (stepCurrIdx s)
        ⊗ₘ udcGaussianPolicy sys p1 U s).map sys.stepMap =
      unbalancedGaussian (totalMass p1) (udcStateMean sys p1 U (stepNextIdx s))
        (udcStateCov sys p1 U (stepNextIdx s))
    rw [hcurr, udcGaussianPolicy_apply,
      map_stepMap_compProd_affineGaussianKernel sys (totalMass p1) _ _ _
        (posSemidef_udcStateCov hadm (stepCurrIdx s)) (posSemidef_udcCondControlCov hadm s),
      ← udcStateMean_stepNextIdx hadm s, udcStateCov_stepNextIdx_feedback hadm s]

/-- The moment-matched Gaussian replacement `(udcGaussianInit p1, udcGaussianPolicy sys p1 U)` of
any admissible UDC pair is admissible. -/
theorem isAdmissibleUDC_udcGaussian (hadm : IsAdmissibleUDC sys p1 U) :
    IsAdmissibleUDC sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) := by
  refine IsAdmissibleUDC.of_init ?_ (fun s ↦ by rw [udcGaussianPolicy_apply]; infer_instance)
    fun s ↦ ?_
  · rw [udcGaussianInit_def]; exact hasFiniteSecondMoment_unbalancedGaussian _ _ _
  · rw [stateTrajectory_udcGaussian hadm (stepCurrIdx s), udcGaussianPolicy_apply]
    exact integrable_norm_snd_sq_compProd_affineGaussianKernel _ _ _ _
      (posSemidef_udcStateCov hadm (stepCurrIdx s)) (posSemidef_udcCondControlCov hadm s)

/-- Exact Gaussian joint law `p_s^G` at step `s` when `0 < totalMass p1`. -/
theorem udcNormJointLaw_udcGaussian (hadm : IsAdmissibleUDC sys p1 U) (hc : 0 < totalMass p1)
    (s : Fin (T - 1)) :
    udcNormJointLaw sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) s =
      (multivariateGaussian
        (WithLp.toLp 2 (Sum.elim (udcStateMean sys p1 U (stepCurrIdx s)).ofLp
          (udcControlMean sys p1 U s).ofLp))
        (Matrix.fromBlocks (udcStateCov sys p1 U (stepCurrIdx s)) (udcCrossCov sys p1 U s)ᵀ
          (udcCrossCov sys p1 U s) (udcControlCov sys p1 U s))).map
        EuclideanSpace.sumEquivProd := by
  have habs := udcRegressionGain_mul_udcStateCov hadm s
  obtain ⟨habsT, hKSKQ⟩ := udcRegression_algebra hadm s
  set P := multivariateGaussian (udcStateMean sys p1 U (stepCurrIdx s))
      (udcStateCov sys p1 U (stepCurrIdx s)) ⊗ₘ
    affineGaussianKernel (udcStateMean sys p1 U (stepCurrIdx s)) (udcControlMean sys p1 U s)
      (udcRegressionGain sys p1 U s) (udcCondControlCov sys p1 U s)
  have hnorm : normalizeMeasure (ENNReal.ofReal (totalMass p1) • P) = P := by
    rw [normalizeMeasure_def, smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_smul]
  rw [udcNormJointLaw_def, stateTrajectory_udcGaussian hadm (stepCurrIdx s),
    udcGaussianPolicy_apply, unbalancedGaussian_def,
    compProd_smul_left_ennreal _ ENNReal.ofReal_ne_top, hnorm]
  dsimp only [P]
  rw [compProd_affineGaussianKernel _ _ _ (posSemidef_udcStateCov hadm (stepCurrIdx s))
    (posSemidef_udcCondControlCov hadm s), hKSKQ, habs, habsT]

/-- **Moment matching for the Gaussian-affine UDC policy**: for any admissible UDC pair `(p1, U)`
with `0 < totalMass p1`, the induced Gaussian laws preserve total mass, all state means and
covariances across `t : Fin T`, and at every step `s : Fin (T - 1)` match the joint mean, joint
`2 × 2` block covariance, control mean, control covariance, and cross-covariance. -/
theorem udc_moment_match (hadm : IsAdmissibleUDC sys p1 U) (hc : 0 < totalMass p1) :
    (∀ t : Fin T,
      udcStateMean sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) t =
        udcStateMean sys p1 U t ∧
      udcStateCov sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) t =
        udcStateCov sys p1 U t) ∧
    (∀ s : Fin (T - 1),
      ∫ z, z ∂((udcNormJointLaw sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) s).map
          EuclideanSpace.sumEquivProd.symm) =
        WithLp.toLp 2 (Sum.elim (udcStateMean sys p1 U (stepCurrIdx s)).ofLp
          (udcControlMean sys p1 U s).ofLp) ∧
      TauCeti.covMatrix
          ((udcNormJointLaw sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) s).map
            EuclideanSpace.sumEquivProd.symm) =
        Matrix.fromBlocks (udcStateCov sys p1 U (stepCurrIdx s)) (udcCrossCov sys p1 U s)ᵀ
          (udcCrossCov sys p1 U s) (udcControlCov sys p1 U s) ∧
      udcControlMean sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) s =
        udcControlMean sys p1 U s ∧
      udcControlCov sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) s =
        udcControlCov sys p1 U s ∧
      udcCrossCov sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) s =
        udcCrossCov sys p1 U s) := by
  have hadmG := isAdmissibleUDC_udcGaussian hadm
  refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩
  · rw [udcStateMean_def, udcStateCov_def, stateTrajectory_udcGaussian hadm t,
      normalizeMeasure_unbalancedGaussian hc, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian _ (posSemidef_udcStateCov hadm t)]
    exact ⟨rfl, rfl⟩
  · set μJ : EuclideanSpace ℝ (Fin d ⊕ Fin d') :=
      WithLp.toLp 2 (Sum.elim (udcStateMean sys p1 U (stepCurrIdx s)).ofLp
        (udcControlMean sys p1 U s).ofLp)
    set MJ := Matrix.fromBlocks (udcStateCov sys p1 U (stepCurrIdx s)) (udcCrossCov sys p1 U s)ᵀ
      (udcCrossCov sys p1 U s) (udcControlCov sys p1 U s)
    have hMJ : MJ.PosSemidef := posSemidef_fromBlocks_udcMoments hadm s
    have hmap_symm : (udcNormJointLaw sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) s).map
        EuclideanSpace.sumEquivProd.symm = multivariateGaussian μJ MJ := by
      rw [udcNormJointLaw_udcGaussian hadm hc s, Measure.map_map (by fun_prop) (by fun_prop)]
      simp [μJ, MJ]
    have hjcov : TauCeti.covMatrix ((udcNormJointLaw sys (udcGaussianInit p1)
        (udcGaussianPolicy sys p1 U) s).map EuclideanSpace.sumEquivProd.symm) = MJ := by
      rw [hmap_symm, TauCeti.Probability.covMatrix_multivariateGaussian μJ hMJ]
    have hblk_eq : Matrix.fromBlocks
        (udcStateCov sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) (stepCurrIdx s))
        (udcCrossCov sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) s)ᵀ
        (udcCrossCov sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) s)
        (udcControlCov sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) s) = MJ := by
      rw [← covMatrix_udcNormJointLaw_sumEquivProd_symm hadmG s, hjcov]
    have hmean_u : udcControlMean sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) s =
        udcControlMean sys p1 U s := by
      rw [udcControlMean_def, udcNormJointLaw_udcGaussian hadm hc s]
      have hlaw : ((multivariateGaussian μJ MJ).map EuclideanSpace.sumEquivProd).map Prod.snd =
          multivariateGaussian (udcControlMean sys p1 U s) (udcControlCov sys p1 U s) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        have hfn : (Prod.snd ∘ (EuclideanSpace.sumEquivProd :
              EuclideanSpace ℝ (Fin d ⊕ Fin d') →
                EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d'))) =
            fun z ↦ WithLp.toLp 2 fun j ↦ z (Sum.inr j) := by funext z; ext j; rfl
        rw [hfn, TauCeti.Probability.map_comp_multivariateGaussian μJ hMJ Sum.inr]; congr 1
      have hint2 : ∫ y, id y ∂(((multivariateGaussian μJ MJ).map
          EuclideanSpace.sumEquivProd).map Prod.snd) =
          ∫ p, id p.2 ∂((multivariateGaussian μJ MJ).map EuclideanSpace.sumEquivProd) :=
        integral_map measurable_snd.aemeasurable aestronglyMeasurable_id
      rw [hlaw] at hint2
      change ∫ y, y ∂multivariateGaussian (udcControlMean sys p1 U s)
        (udcControlCov sys p1 U s) = _ at hint2
      rw [integral_id_multivariateGaussian] at hint2; exact hint2.symm
    exact ⟨by rw [hmap_symm, integral_id_multivariateGaussian], hjcov, hmean_u,
      by simpa only [MJ, Matrix.toBlocks_fromBlocks₂₂] using congrArg Matrix.toBlocks₂₂ hblk_eq,
      by simpa only [MJ, Matrix.toBlocks_fromBlocks₂₁] using congrArg Matrix.toBlocks₂₁ hblk_eq⟩

/-- **Gaussian reduction for unbalanced density control**: for every admissible solution `(p1, U)`
(including `totalMass p1 = 0` as well as `0 < totalMass p1`), the moment-matched Gaussian pair
`(udcGaussianInit p1, udcGaussianPolicy sys p1 U)` attains equal or lower `udcObjective`. -/
theorem udcObjective_udcGaussian_le [NeZero T] (ref : ReferenceGaussianPair d) (γ : ℝ)
    (hadm : IsAdmissibleUDC sys p1 U) :
    udcObjective ref sys γ (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) ≤
      udcObjective ref sys γ p1 U := by
  have hp1_mem : HasFiniteSecondMoment p1 := by
    simpa only [stateTrajectory_initialIdx] using hadm.state_mem (initialIdx T)
  have := hp1_mem.isFiniteMeasure
  rcases (totalMass_nonneg p1).eq_or_lt with h0 | hc
  · have hp0 : p1 = 0 := (totalMass_eq_zero_iff p1).mp h0.symm; subst hp0; simp
  · have hadmG := isAdmissibleUDC_udcGaussian hadm
    have hmassG : totalMass (udcGaussianInit p1) = totalMass p1 := by
      rw [udcGaussianInit_def, totalMass_unbalancedGaussian hc.le]
    obtain ⟨_, hstep_match⟩ := udc_moment_match hadm hc
    have hctrl_eq : ∀ s : Fin (T - 1),
        ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2)
            ∂(stateTrajectory sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U)
              (stepCurrIdx s) ⊗ₘ udcGaussianPolicy sys p1 U s) =
          ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2)
            ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s) := fun s ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hadmG.control_integrable s)
          (.of_forall fun _ ↦ sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal (hadm.control_integrable s)
          (.of_forall fun _ ↦ sq_nonneg _),
        integral_norm_snd_sq_stateTrajectory hadmG s,
        integral_norm_snd_sq_stateTrajectory hadm s, hmassG,
        (hstep_match s).2.2.1, (hstep_match s).2.2.2.1]
    have hkl₁ : klDiv (udcGaussianInit p1) ref.α ≤ klDiv p1 ref.α := by
      rw [udcGaussianInit_def, ReferenceGaussianPair.α_def]
      exact klDiv_unbalancedGaussian_covMatrix_le_klDiv hp1_mem ref.hcα ref.mα ref.hcovα
    have hklT : klDiv (stateTrajectory sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U)
          (terminalIdx T)) ref.β ≤
        klDiv (stateTrajectory sys p1 U (terminalIdx T)) ref.β := by
      rw [stateTrajectory_udcGaussian hadm (terminalIdx T),
        ← totalMass_stateTrajectory sys p1 U hadm.markov (terminalIdx T),
        udcStateMean_def, udcStateCov_def, ReferenceGaussianPair.β_def]
      exact klDiv_unbalancedGaussian_covMatrix_le_klDiv (hadm.state_mem (terminalIdx T))
        ref.hcβ ref.mβ ref.hcovβ
    rw [udcObjective_def, udcObjective_def]
    exact add_le_add (add_le_add (Finset.sum_le_sum fun s _ ↦ (hctrl_eq s).le)
      (mul_le_mul_of_nonneg_left hkl₁ bot_le)) (mul_le_mul_of_nonneg_left hklT bot_le)

end MomentProperties

end EmpiricalMomentsAndGaussianReduction

end Papers.arxiv_2605_04246
