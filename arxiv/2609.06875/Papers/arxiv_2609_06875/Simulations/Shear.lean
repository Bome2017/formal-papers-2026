module

/-
Source paper attribution (adapted work):
This Lean 4 module is an AI-generated formalization adapted from
Sarang Sutavani and Umesh Vaidya,
"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems",
arXiv:2609.06875 (v1, 2026), https://arxiv.org/abs/2609.06875v1.
Copyright © 2026 Sarang Sutavani, Umesh Vaidya; licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2609_06875/README.md.
-/

public import Papers.arxiv_2609_06875.Invariance.Pullback

/-!
# Simulation Benchmark — Example 1: Nonlinear Coordinate Shear (Section IV-A)

This module formalizes Subsection IV-A (Example 1: Nonlinear Coordinate Shear, Eqs.
`\label{eq:z_linear_system}` and `\label{eq:shear_map}`, lines 511–537) of `arXiv:2609.06875v1`,
*"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems"* by Sarang Sutavani
and Umesh Vaidya:

* The stable linear stochastic system $z_{t+1} = A z_t + \eta_t$ on $\mathbb{R}^2$ with
  $A = \mathrm{diag}(0.95, 0.55)$ and $\sigma = 0.07$ (`shearLinearMatrix`, `shearLinearMap`,
  `shearNoiseStd`, `shearLinearStep`), including eigenvalue bounds inside $(0, 1)$, explicit
  eigenvector/eigenvalue witnesses, and Euclidean norm contraction and coercivity bounds
  (`norm_shearLinearMap_le`, `le_norm_shearLinearMap`, `norm_iterate_shearLinearMap_le`).
* The nonlinear polynomial shear $h_c(z) = [z_1, z_2 + c z_1^2]^\top$, its inverse
  $h_c^{-1}(x) = [x_1, x_2 - c x_1^2]^\top$, the bundled equivalence `shearEquiv c`, smooth
  $C^\infty$ regularity proofs (`contDiff_shearTransform`, `contDiff_shearTransformInv`), and
  nonlinearity for $c \ne 0$ (`shearTransform_not_linear`).
* The identity dictionary $\psi_z(z) = z$ (`shearObsZ`), pullback dictionary
  $\psi_x(x) = h_c^{-1}(x)$ (`shearObsPullback`), and raw-state dictionary
  $\psi_x^{\mathrm{raw}}(x) = x$ (`shearObsRaw`), together with exact pathwise pullback invariance
  of lifted Hankel operators, empirical behaviors, dominant behaviors, energy-threshold behaviors,
  and vanishing Koopman-behavioral distances (derived via `Invariance.Pullback`), contrasted with
  strictly positive raw-coordinate bias for every $c \ne 0$
  (`shear_raw_koopmanBehavioralDistance_pos_of_ne_zero`).

All declarations reside in `namespace Papers.arxiv_2609_06875`.
-/

public section

namespace Papers.arxiv_2609_06875

/-! ### 1. Stable Linear Stochastic Dynamics (Eq. `\label{eq:z_linear_system}`) -/

section LinearSystem

/-- The diagonal state matrix $A = \mathrm{diag}(0.95, 0.55)$ of the linear system
$z_{t+1} = A z_t + \eta_t$ (Eq. `\label{eq:z_linear_system}`). -/
def shearLinearMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![0.95, 0.55]

/-- Unfolding lemma for `shearLinearMatrix`. -/
theorem shearLinearMatrix_def :
    shearLinearMatrix = Matrix.diagonal ![0.95, 0.55] :=
  (rfl)

@[simp, grind =]
theorem shearLinearMatrix_zero_zero : shearLinearMatrix 0 0 = 0.95 := by
  simp [shearLinearMatrix]

@[simp, grind =]
theorem shearLinearMatrix_one_one : shearLinearMatrix 1 1 = 0.55 := by
  simp [shearLinearMatrix]

@[simp, grind =]
theorem shearLinearMatrix_zero_one : shearLinearMatrix 0 1 = 0 := by
  simp [shearLinearMatrix]

@[simp, grind =]
theorem shearLinearMatrix_one_zero : shearLinearMatrix 1 0 = 0 := by
  simp [shearLinearMatrix]

/-- Both diagonal eigenvalues $0.95$ and $0.55$ of `shearLinearMatrix` lie strictly inside $(0, 1)$.
-/
theorem shearLinearMatrix_diag_mem_Ioo (i : Fin 2) :
    shearLinearMatrix i i ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases i <;> simp <;> norm_num

/-- The linear operator $A = \mathrm{diag}(0.95, 0.55)$ acting on `EuclideanSpace ℝ (Fin 2)`
(Eq. `\label{eq:z_linear_system}`). -/
noncomputable def shearLinearMap :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin shearLinearMatrix

/-- Unfolding lemma for `shearLinearMap`. -/
theorem shearLinearMap_def :
    shearLinearMap = Matrix.toEuclideanLin shearLinearMatrix :=
  (rfl)

@[simp, grind =]
theorem shearLinearMap_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    shearLinearMap z 0 = 0.95 * z 0 := by
  rw [shearLinearMap_def, Matrix.toLpLin_apply]
  simp [shearLinearMatrix, Matrix.mulVec_diagonal]

@[simp, grind =]
theorem shearLinearMap_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    shearLinearMap z 1 = 0.55 * z 1 := by
  rw [shearLinearMap_def, Matrix.toLpLin_apply]
  simp [shearLinearMatrix, Matrix.mulVec_diagonal]

/-- Componentwise diagonal formula for `shearLinearMap`. -/
theorem shearLinearMap_apply (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    shearLinearMap z i = ![0.95, 0.55] i * z i := by
  fin_cases i <;> simp

/-- The first standard basis direction is an eigenvector of `shearLinearMap` with eigenvalue `0.95`.
-/
theorem shearLinearMap_single_zero (c : ℝ) :
    shearLinearMap (EuclideanSpace.single 0 c) = (0.95 : ℝ) • EuclideanSpace.single 0 c := by
  ext i
  fin_cases i <;> simp

/-- The second standard basis direction is an eigenvector of `shearLinearMap` with eigenvalue
`0.55`. -/
theorem shearLinearMap_single_one (c : ℝ) :
    shearLinearMap (EuclideanSpace.single 1 c) = (0.55 : ℝ) • EuclideanSpace.single 1 c := by
  ext i
  fin_cases i <;> simp

/-- `0.95` is an eigenvalue of `shearLinearMap`. -/
theorem hasEigenvalue_shearLinearMap_095 :
    Module.End.HasEigenvalue shearLinearMap 0.95 := by
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ⟨?_, ?_⟩
  · change EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      Module.End.eigenspace shearLinearMap (0.95 : ℝ)
    rw [Module.End.mem_eigenspace_iff]
    exact shearLinearMap_single_zero 1
  · intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp at h

/-- `0.55` is an eigenvalue of `shearLinearMap`. -/
theorem hasEigenvalue_shearLinearMap_055 :
    Module.End.HasEigenvalue shearLinearMap 0.55 := by
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ⟨?_, ?_⟩
  · change EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      Module.End.eigenspace shearLinearMap (0.55 : ℝ)
    rw [Module.End.mem_eigenspace_iff]
    exact shearLinearMap_single_one 1
  · intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp at h

/-- Noise standard deviation parameter $\sigma = 0.07$ in the shear benchmark
(Eq. `\label{eq:z_linear_system}`). -/
def shearNoiseStd : ℝ := 0.07

/-- Unfolding lemma for `shearNoiseStd`. -/
theorem shearNoiseStd_def : shearNoiseStd = 0.07 :=
  (rfl)

/-- The shear benchmark noise standard deviation $\sigma = 0.07$ is strictly positive. -/
theorem shearNoiseStd_pos : 0 < shearNoiseStd := by
  rw [shearNoiseStd_def]
  norm_num

/-- One-step stochastic transition $z_{t+1} = A z_t + \eta_t$ of the linear system
(Eq. `\label{eq:z_linear_system}`). -/
noncomputable def shearLinearStep (z η : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  shearLinearMap z + η

/-- Unfolding lemma for `shearLinearStep`. -/
theorem shearLinearStep_def (z η : EuclideanSpace ℝ (Fin 2)) :
    shearLinearStep z η = shearLinearMap z + η :=
  (rfl)

@[simp, grind =]
theorem shearLinearStep_apply (z η : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    shearLinearStep z η i = shearLinearMap z i + η i :=
  (rfl)

/-- Upper Euclidean-norm contraction bound `‖shearLinearMap z‖ ≤ 0.95 * ‖z‖`. -/
theorem norm_shearLinearMap_le (z : EuclideanSpace ℝ (Fin 2)) :
    ‖shearLinearMap z‖ ≤ 0.95 * ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [shearLinearMap_apply_zero, shearLinearMap_apply_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (z 1)]

/-- Lower Euclidean-norm coercivity bound `0.55 * ‖z‖ ≤ ‖shearLinearMap z‖`. -/
theorem le_norm_shearLinearMap (z : EuclideanSpace ℝ (Fin 2)) :
    0.55 * ‖z‖ ≤ ‖shearLinearMap z‖ := by
  rw [← sq_le_sq₀ (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [shearLinearMap_apply_zero, shearLinearMap_apply_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (z 0)]

/-- Exponential norm contraction `‖(shearLinearMap ^ t) z‖ ≤ 0.95 ^ t * ‖z‖` along deterministic
trajectories $z_{t+1} = A z_t$. -/
theorem norm_iterate_shearLinearMap_le (z : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    ‖(shearLinearMap ^ t) z‖ ≤ 0.95 ^ t * ‖z‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    calc ‖shearLinearMap ((shearLinearMap ^ t) z)‖
        ≤ 0.95 * ‖(shearLinearMap ^ t) z‖ := norm_shearLinearMap_le _
      _ ≤ 0.95 * (0.95 ^ t * ‖z‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 0.95 ^ (t + 1) * ‖z‖ := by ring

end LinearSystem

/-! ### 2. Nonlinear Polynomial Coordinate Shear Diffeomorphism (Eq. `\label{eq:shear_map}`) -/

section ShearDiffeomorphism

/-- Nonlinear polynomial coordinate shear $h_c(z) = [z_1, z_2 + c z_1^2]^\top$
(Eq. `\label{eq:shear_map}`). -/
def shearTransform (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z 0, z 1 + c * (z 0) ^ 2]

/-- Unfolding lemma for `shearTransform`. -/
theorem shearTransform_def (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    shearTransform c z = WithLp.toLp 2 ![z 0, z 1 + c * (z 0) ^ 2] :=
  (rfl)

@[simp, grind =]
theorem shearTransform_apply_zero (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    shearTransform c z 0 = z 0 :=
  (rfl)

@[simp, grind =]
theorem shearTransform_apply_one (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    shearTransform c z 1 = z 1 + c * (z 0) ^ 2 :=
  (rfl)

@[simp, grind =]
theorem shearTransform_zero (z : EuclideanSpace ℝ (Fin 2)) :
    shearTransform 0 z = z := by
  ext i
  fin_cases i <;> simp

/-- Inverse nonlinear polynomial shear $h_c^{-1}(x) = [x_1, x_2 - c x_1^2]^\top$
(Eq. `\label{eq:shear_map}`). -/
def shearTransformInv (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, x 1 - c * (x 0) ^ 2]

/-- Unfolding lemma for `shearTransformInv`. -/
theorem shearTransformInv_def (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearTransformInv c x = WithLp.toLp 2 ![x 0, x 1 - c * (x 0) ^ 2] :=
  (rfl)

@[simp, grind =]
theorem shearTransformInv_apply_zero (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearTransformInv c x 0 = x 0 :=
  (rfl)

@[simp, grind =]
theorem shearTransformInv_apply_one (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearTransformInv c x 1 = x 1 - c * (x 0) ^ 2 :=
  (rfl)

@[simp, grind =]
theorem shearTransformInv_zero (x : EuclideanSpace ℝ (Fin 2)) :
    shearTransformInv 0 x = x := by
  ext i
  fin_cases i <;> simp

/-- Left-inverse identity $h_c^{-1}(h_c(z)) = z$ for the polynomial coordinate shear. -/
@[simp, grind =]
theorem shearTransformInv_shearTransform (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    shearTransformInv c (shearTransform c z) = z := by
  ext i
  fin_cases i <;> simp

/-- Right-inverse identity $h_c(h_c^{-1}(x)) = x$ for the polynomial coordinate shear. -/
@[simp, grind =]
theorem shearTransform_shearTransformInv (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearTransform c (shearTransformInv c x) = x := by
  ext i
  fin_cases i <;> simp

/-- Smoothness ($C^\infty$) of the polynomial coordinate shear $h_c$
(Eq. `\label{eq:shear_map}`). -/
theorem contDiff_shearTransform (c : ℝ) : ContDiff ℝ ⊤ (shearTransform c) := by
  refine (contDiff_piLp 2).mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_piLp_apply (p := 2) (i := 0)
  · exact (contDiff_piLp_apply (p := 2) (i := 1)).add
      (contDiff_const.mul ((contDiff_piLp_apply (p := 2) (i := 0)).pow 2))

/-- Smoothness ($C^\infty$) of the inverse polynomial coordinate shear $h_c^{-1}$
(Eq. `\label{eq:shear_map}`). -/
theorem contDiff_shearTransformInv (c : ℝ) : ContDiff ℝ ⊤ (shearTransformInv c) := by
  refine (contDiff_piLp 2).mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_piLp_apply (p := 2) (i := 0)
  · exact (contDiff_piLp_apply (p := 2) (i := 1)).sub
      (contDiff_const.mul ((contDiff_piLp_apply (p := 2) (i := 0)).pow 2))

/-- For every nonzero shear strength $c \ne 0$, the coordinate shear $h_c$ is genuinely nonlinear.
-/
theorem shearTransform_not_linear {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      shearTransform c = T := by
  rintro ⟨T, hT⟩
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have h1 := congrFun hT ((2 : ℝ) • e0)
  have h2 := congrFun hT e0
  have hlin : T ((2 : ℝ) • e0) = (2 : ℝ) • T e0 := map_smul T (2 : ℝ) e0
  have hcoord : shearTransform c ((2 : ℝ) • e0) 1 = 2 * shearTransform c e0 1 := by
    rw [h1, h2, hlin]; simp
  have hv1 : shearTransform c ((2 : ℝ) • e0) 1 = 4 * c := by
    simp [shearTransform_apply_one, e0]; ring
  have hv2 : shearTransform c e0 1 = c := by simp [shearTransform_apply_one, e0]
  rw [hv1, hv2] at hcoord
  exact hc (by linarith)

/-- The bundled smooth bijection `EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2)` induced by
the nonlinear coordinate shear $h_c$ and its inverse $h_c^{-1}$ (Eq. `\label{eq:shear_map}`). -/
def shearEquiv (c : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) where
  toFun := shearTransform c
  invFun := shearTransformInv c
  left_inv := shearTransformInv_shearTransform c
  right_inv := shearTransform_shearTransformInv c

@[simp, grind =]
theorem shearEquiv_apply (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    shearEquiv c z = shearTransform c z :=
  (rfl)

@[simp, grind =]
theorem shearEquiv_symm_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (shearEquiv c).symm x = shearTransformInv c x :=
  (rfl)

@[simp]
theorem shearEquiv_zero : shearEquiv 0 = Equiv.refl _ := by
  ext z i
  fin_cases i <;> simp

/-- `shearEquiv c` is a $C^\infty$ map in the forward direction. -/
theorem contDiff_shearEquiv (c : ℝ) :
    ContDiff ℝ ⊤ (shearEquiv c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
  contDiff_shearTransform c

/-- `(shearEquiv c).symm` is a $C^\infty$ map in the inverse direction. -/
theorem contDiff_shearEquiv_symm (c : ℝ) :
    ContDiff ℝ ⊤ ((shearEquiv c).symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
  contDiff_shearTransformInv c

end ShearDiffeomorphism

/-! ### 3. Pullback Invariance and Raw-Coordinate Bias in the Shear Benchmark -/

section ShearObservablesAndDistances

/-- The identity observable dictionary $\psi_z(z) = z$ on the linear coordinates. -/
def shearObsZ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  id

/-- Unfolding lemma for `shearObsZ`. -/
theorem shearObsZ_def : shearObsZ = id :=
  (rfl)

@[simp, grind =]
theorem shearObsZ_apply (z : EuclideanSpace ℝ (Fin 2)) : shearObsZ z = z :=
  (rfl)

/-- The pullback observable dictionary $\psi_x(x) = h_c^{-1}(x)$ on sheared coordinates. -/
def shearObsPullback (c : ℝ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  shearTransformInv c

/-- Unfolding lemma for `shearObsPullback`. -/
theorem shearObsPullback_def (c : ℝ) : shearObsPullback c = shearTransformInv c :=
  (rfl)

@[simp, grind =]
theorem shearObsPullback_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearObsPullback c x = shearTransformInv c x :=
  (rfl)

/-- `shearObsPullback c` coincides with the general pullback dictionary
`pullbackObservable shearObsZ (shearEquiv c)`. -/
theorem shearObsPullback_eq_pullbackObservable (c : ℝ) :
    shearObsPullback c = pullbackObservable shearObsZ (shearEquiv c) := by
  rw [shearObsPullback_def, pullbackObservable_def]
  rfl

/-- The raw-state observable dictionary $\psi_x^{\mathrm{raw}}(x) = x$ on sheared coordinates. -/
def shearObsRaw : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  id

/-- Unfolding lemma for `shearObsRaw`. -/
theorem shearObsRaw_def : shearObsRaw = id :=
  (rfl)

@[simp, grind =]
theorem shearObsRaw_apply (x : EuclideanSpace ℝ (Fin 2)) : shearObsRaw x = x :=
  (rfl)

/-- Pathwise recovery $\psi_x(h_c(z)) = \psi_z(z)$ under pullback lifting. -/
theorem shearObsPullback_shearTransform (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    shearObsPullback c (shearTransform c z) = shearObsZ z := by
  simp

/-- For paired linear and sheared datasets, the pullback-lifted Hankel operator equals the
original linear-coordinate Hankel operator. -/
theorem shear_liftedHankelMap_pullback_eq {ι : Type*} [Fintype ι]
    (c : ℝ) (D_z : RolloutDataset 2 ι) (L : ℕ) :
    liftedHankelMap (D_z.map (shearEquiv c)) (shearObsPullback c) L =
      liftedHankelMap D_z shearObsZ L := by
  rw [shearObsPullback_eq_pullbackObservable]
  exact liftedHankelMap_pullback D_z shearObsZ (shearEquiv c) L

/-- For paired linear and sheared datasets, the pullback empirical behavior coincides with the
original linear-coordinate empirical behavior. -/
theorem shear_empiricalBehavior_pullback_eq {ι : Type*} [Fintype ι]
    (c : ℝ) (D_z : RolloutDataset 2 ι) (L : ℕ) :
    empiricalBehavior (D_z.map (shearEquiv c)) (shearObsPullback c) L =
      empiricalBehavior D_z shearObsZ L := by
  rw [shearObsPullback_eq_pullbackObservable]
  exact empiricalBehavior_pullback D_z shearObsZ (shearEquiv c) L

/-- For paired linear and sheared datasets, the pullback dominant rank-$r$ behavior coincides
with the original linear-coordinate dominant rank-$r$ behavior. -/
theorem shear_dominantBehavior_pullback_eq {ι : Type*} [Fintype ι]
    (c : ℝ) (D_z : RolloutDataset 2 ι) (L r : ℕ) :
    dominantBehavior (D_z.map (shearEquiv c)) (shearObsPullback c) L r =
      dominantBehavior D_z shearObsZ L r := by
  rw [shearObsPullback_eq_pullbackObservable]
  exact dominantBehavior_pullback D_z shearObsZ (shearEquiv c) L r

/-- For paired linear and sheared datasets, the full Koopman-behavioral distance under pullback
lifting vanishes identically for every shear strength $c$ and distance kind. -/
theorem shear_koopmanBehavioralDistance_pullback_eq_zero {ι : Type*} [Fintype ι]
    (kind : GrassmannDistanceKind) (c : ℝ) (D_z : RolloutDataset 2 ι) (L : ℕ) :
    koopmanBehavioralDistance kind D_z shearObsZ
        (D_z.map (shearEquiv c)) (shearObsPullback c) L = 0 := by
  rw [shearObsPullback_eq_pullbackObservable]
  exact koopmanBehavioralDistance_pullback_self_eq_zero kind D_z shearObsZ (shearEquiv c) L

/-- For paired linear and sheared datasets, the rank-$r$ truncated Koopman-behavioral distance
under pullback lifting vanishes identically for every shear strength $c$ and distance kind. -/
theorem shear_truncatedKoopmanBehavioralDistance_pullback_eq_zero {ι : Type*} [Fintype ι]
    (kind : GrassmannDistanceKind) (c : ℝ) (D_z : RolloutDataset 2 ι) (L r : ℕ) :
    truncatedKoopmanBehavioralDistance kind D_z shearObsZ
        (D_z.map (shearEquiv c)) (shearObsPullback c) L r = 0 := by
  rw [shearObsPullback_eq_pullbackObservable]
  exact truncatedKoopmanBehavioralDistance_pullback_self_eq_zero
    kind D_z shearObsZ (shearEquiv c) L r

/-- For paired linear and sheared datasets, the energy-threshold Koopman-behavioral distance
under pullback lifting vanishes identically for every shear strength $c$ and distance kind. -/
theorem shear_energyThresholdKoopmanBehavioralDistance_pullback_eq_zero {ι : Type*} [Fintype ι]
    (kind : GrassmannDistanceKind) (c : ℝ) (D_z : RolloutDataset 2 ι) (L : ℕ) (ρ : ℝ) :
    energyThresholdKoopmanBehavioralDistance kind D_z shearObsZ
        (D_z.map (shearEquiv c)) (shearObsPullback c) L ρ = 0 := by
  rw [shearObsPullback_eq_pullbackObservable]
  exact energyThresholdKoopmanBehavioralDistance_pullback_self_eq_zero
    kind D_z shearObsZ (shearEquiv c) L ρ

/-- Raw-coordinate bias for $c \ne 0$: for any positive horizon $L$ and any Grassmannian distance
kind, there exists a trajectory dataset `D_z` of the linear system $z_{t+1} = A z_t$ whose sheared
dataset `D_z.map (shearEquiv c)` has a strictly different raw-coordinate empirical behavior and
strictly positive Koopman-behavioral distance from `D_z`. -/
theorem shear_raw_koopmanBehavioralDistance_pos_of_ne_zero {c : ℝ} (hc : c ≠ 0)
    (kind : GrassmannDistanceKind) {L : ℕ} (hL : 0 < L) :
    ∃ D_z : RolloutDataset 2 (Fin 1),
      (∀ s k, D_z.segment s (k + 1) = shearLinearMap (D_z.segment s k)) ∧
      empiricalBehavior (D_z.map (shearEquiv c)) shearObsRaw L ≠
        empiricalBehavior D_z shearObsZ L ∧
      0 < koopmanBehavioralDistance kind D_z shearObsZ
        (D_z.map (shearEquiv c)) shearObsRaw L := by
  let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let D_z : RolloutDataset 2 (Fin 1) := ⟨fun _ k ↦ (shearLinearMap ^ k) z₀⟩
  let D_x : RolloutDataset 2 (Fin 1) := D_z.map (shearEquiv c)
  have hneq : empiricalBehavior D_x shearObsRaw L ≠ empiricalBehavior D_z shearObsZ L := by
    intro heq
    have hmem : stackedSegment shearObsRaw L (D_x.segment 0) 0 ∈
        empiricalBehavior D_z shearObsZ L := by
      rw [← heq]
      exact stackedSegment_mem_empiricalBehavior D_x shearObsRaw L 0
    rw [empiricalBehavior_eq_span_segments] at hmem
    have hcoord0 : ∀ v ∈ Submodule.span ℝ
        (Set.range fun s : Fin 1 ↦ stackedSegment shearObsZ L (D_z.segment s) 0),
        v (⟨0, hL⟩, 1) = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨s, rfl⟩
        rw [stackedSegment_apply, shearObsZ_apply]
        simp [D_z, z₀]
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx]
    have hval := hcoord0 _ hmem
    rw [stackedSegment_apply, shearObsRaw_apply] at hval
    simp only [D_x, D_z, RolloutDataset.map_segment, shearEquiv_apply, add_zero, pow_zero,
      one_apply_eq_self, shearTransform_apply_one, z₀, PiLp.single_apply] at hval
    have hnorm : (0 : ℝ) = c := by simpa using hval.symm
    exact hc hnorm.symm
  refine ⟨D_z, ?_, hneq, ?_⟩
  · intro s k
    simp only [D_z]
    rw [pow_succ', mul_apply_eq_comp]
  · rw [koopmanBehavioralDistance_def]
    refine lt_of_le_of_ne (grassmannDistance_nonneg kind _ _) (fun h0 ↦ ?_)
    exact hneq ((grassmannDistance_eq_zero_iff kind).mp h0.symm).symm

end ShearObservablesAndDistances

end Papers.arxiv_2609_06875
