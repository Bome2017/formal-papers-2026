module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Zolman, Sajeda Mokbel, Samuel E.
   Otto, Steven L. Brunton, "Uncovering Extreme Event Mechanisms for Prediction and Control with
   Sensitivity-Balanced Projections", arXiv:2606.05618 (v1), https://arxiv.org/abs/2606.05618v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2606_05618.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Kernel CoBRAS, RBF-SVM Event Prediction, and Feedback Event Suppression

This module formalizes the nonlinear reproducing-kernel CoBRAS formulation (together with its
closed-form specializations to linear and Gaussian radial-basis kernels), radial-basis-function
support vector machine (RBF-SVM) extreme-event prediction and closed-form Euclidean gradients, and
projected latent feedback control laws (sparse normalized SVM gradient controllers in latent and
full state spaces, as well as the reference-circle proportional controller and its closed-form
exponential trajectory) from `arXiv:2606.05618v1`.

## Main declarations

- `Papers.arxiv_2606_05618.kernelGradFirst`, `kernelMixedDerivGram`, `kernelCobrasPairing`,
  `kernelCobrasSampleVec`, `kernelCobrasMatrix`, `kernelCobrasEmbed`: nonlinear Kernel CoBRAS
  derivative Gram matrix, scalar pairing, sample feature map, balanced kernel matrix, and centered
  truncated SVD embedding.
- `Papers.arxiv_2606_05618.linearKernel`, `gaussianLengthKernel`,
  `kernelCobrasMatrix_linearKernel`, `kernelCobrasEmbed_linearKernel`,
  `kernelMixedDerivGram_gaussianLengthKernel_inv`, `kernelCobrasPairing_gaussianLengthKernel`:
  exact recovery of linear CoBRAS for the Euclidean inner-product kernel and analytical diagonal
  derivative Gram inversion `(G x)⁻¹ = σ² • 1` for the Gaussian RBF kernel with length scale `σ`.
- `Papers.arxiv_2606_05618.rbfKernel`, `svmDecision`, `hasGradientAt_rbfKernel`,
  `hasGradientAt_svmDecision`, `gradient_svmDecision`, `HasHorizonEvent`,
  `hasHorizonEvent_iff_sSup_pos`: RBF-SVM decision function, closed-form Euclidean gradient, and
  continuous horizon excursion characterization.
- `Papers.arxiv_2606_05618.projectedFeedbackControl`, `svmSparseLatentControl`,
  `svmSparseStateControl`, `circleRefPoint`, `circlePropControl`, `circlePropTrajectory`:
  biorthogonal projected feedback actuation, sparse constant-norm SVM gradient descent controllers,
  closest-point optimality on the reference circle, and exact ODE solution and asymptotic radial
  convergence of the proportional circle controller.

## Source correspondence

- `arXiv:2606.05618v1`, Supplementary Section S-1A (`app.tex:5-42`, Eqs. (S-1)–(S-4)):
  `kernelGradFirst`, `kernelMixedDerivGram`, `kernelCobrasPairing`, `kernelCobrasSampleVec`,
  `kernelCobrasMatrix`, `kernelCobrasEmbed`, `linearKernel`, `gaussianLengthKernel`, and their
  exact specialization theorems.
- `arXiv:2606.05618v1`, Section 2.2 (`main.tex:380-392`, Eq. (7)) and Supplementary Sections
  S-3C and S-4 (`app.tex:259-270, 389-398`): `rbfKernel`, `svmDecision`,
  `hasGradientAt_rbfKernel`, `hasGradientAt_svmDecision`, `gradient_svmDecision`,
  `HasHorizonEvent`, `hasHorizonEvent_iff_sSup_pos`.
- `arXiv:2606.05618v1`, Section 2.3 (`main.tex:393-416`, Eqs. (8), (10)), Section 3.1
  (`main.tex:479-488`), and Supplementary Sections S-3B, S-4, and S-5C
  (`app.tex:226-245, 399-415, 603-618`): `projectedFeedbackControl`,
  `cobrasProject_add_projectedFeedbackControl`, `svmSparseLatentControl`,
  `svmSparseStateControl`, `circleRefPoint`, `circleRefPoint_dist_le`,
  `circleRefPoint_dist_eq_iff`, `circlePropControl`, `circlePropTrajectory`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_05618

/-! ### 1. Nonlinear Kernel CoBRAS and Analytical Kernel Specializations -/

section KernelCoBRAS

/-- First-argument Euclidean coordinate gradient `∇_x K(x, y)` of a kernel
`K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ` evaluated at `x` with second argument `y` held fixed. -/
noncomputable def kernelGradFirst {m : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (y x : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ fderiv ℝ (fun z ↦ K z y) x (Pi.single i 1)

/-- Definitional expansion of `kernelGradFirst`. -/
theorem kernelGradFirst_def {m : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) (y x : Fin m → ℝ) :
    kernelGradFirst K y x = fun i ↦ fderiv ℝ (fun z ↦ K z y) x (Pi.single i 1) := rfl

@[simp, grind =]
theorem kernelGradFirst_apply {m : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (y x : Fin m → ℝ) (i : Fin m) :
    kernelGradFirst K y x i = fderiv ℝ (fun z ↦ K z y) x (Pi.single i 1) := rfl

/-- Diagonal mixed-partial derivative Gram matrix `G(x)_{i,j} = ∂^{(e_i, e_j)} K(x, x)` obtained
by differentiating the first-slot partial derivative with respect to the second argument at `x`. -/
noncomputable def kernelMixedDerivGram {m : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ K z y) x (Pi.single i 1)) x (Pi.single j 1)

/-- Definitional expansion of `kernelMixedDerivGram`. -/
theorem kernelMixedDerivGram_def {m : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) :
    kernelMixedDerivGram K x = Matrix.of fun i j ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ K z y) x (Pi.single i 1)) x (Pi.single j 1) := rfl

@[simp, grind =]
theorem kernelMixedDerivGram_apply {m : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) (i j : Fin m) :
    kernelMixedDerivGram K x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ K z y) x (Pi.single i 1)) x (Pi.single j 1) := rfl

/-- Kernel CoBRAS scalar pairing `gᵀ G(x)⁻¹ ∇ K_x(x̃)` coupling a sampled gradient `g` at `x̃`
with an evaluation state `x`. -/
noncomputable def kernelCobrasPairing {m : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x_tilde g x : Fin m → ℝ) : ℝ :=
  dotProduct g ((kernelMixedDerivGram K x)⁻¹ *ᵥ kernelGradFirst K x x_tilde)

/-- Definitional expansion of `kernelCobrasPairing`. -/
theorem kernelCobrasPairing_def {m : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x_tilde g x : Fin m → ℝ) :
    kernelCobrasPairing K x_tilde g x =
      dotProduct g ((kernelMixedDerivGram K x)⁻¹ *ᵥ kernelGradFirst K x x_tilde) := rfl

/-- Empirical Kernel CoBRAS sample feature vector with `i`-th entry
`(Real.sqrt n_g)⁻¹ * kernelCobrasPairing K (X_tilde · i) (G_raw · i) x`. -/
noncomputable def kernelCobrasSampleVec {m n_g : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (x : Fin m → ℝ) : Fin n_g → ℝ :=
  fun i ↦
    (Real.sqrt n_g)⁻¹ *
      kernelCobrasPairing K (fun k ↦ X_tilde k i) (fun k ↦ G_raw k i) x

/-- Definitional expansion of `kernelCobrasSampleVec`. -/
theorem kernelCobrasSampleVec_def {m n_g : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (x : Fin m → ℝ) :
    kernelCobrasSampleVec K X_tilde G_raw x = fun i ↦
      (Real.sqrt n_g)⁻¹ *
        kernelCobrasPairing K (fun k ↦ X_tilde k i) (fun k ↦ G_raw k i) x := rfl

@[simp, grind =]
theorem kernelCobrasSampleVec_apply {m n_g : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (x : Fin m → ℝ) (i : Fin n_g) :
    kernelCobrasSampleVec K X_tilde G_raw x i =
      (Real.sqrt n_g)⁻¹ *
        kernelCobrasPairing K (fun k ↦ X_tilde k i) (fun k ↦ G_raw k i) x := rfl

/-- Balanced Kernel CoBRAS Gram matrix evaluating `kernelCobrasPairing` across `n_g` gradient
samples and `n_x` state snapshots, normalized by `(√n_x * √n_g)⁻¹`. -/
noncomputable def kernelCobrasMatrix {m n_g n_x : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (X_raw : Matrix (Fin m) (Fin n_x) ℝ) :
    Matrix (Fin n_g) (Fin n_x) ℝ :=
  Matrix.of fun i j ↦
    (Real.sqrt (n_x : ℝ) * Real.sqrt (n_g : ℝ))⁻¹ *
      kernelCobrasPairing K (fun k ↦ X_tilde k i) (fun k ↦ G_raw k i) (fun k ↦ X_raw k j)

/-- Definitional expansion of `kernelCobrasMatrix`. -/
theorem kernelCobrasMatrix_def {m n_g n_x : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (X_raw : Matrix (Fin m) (Fin n_x) ℝ) :
    kernelCobrasMatrix K X_tilde G_raw X_raw = Matrix.of fun i j ↦
      (Real.sqrt (n_x : ℝ) * Real.sqrt (n_g : ℝ))⁻¹ *
        kernelCobrasPairing K (fun k ↦ X_tilde k i) (fun k ↦ G_raw k i)
          (fun k ↦ X_raw k j) := rfl

@[simp, grind =]
theorem kernelCobrasMatrix_apply {m n_g n_x : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (X_raw : Matrix (Fin m) (Fin n_x) ℝ)
    (i : Fin n_g) (j : Fin n_x) :
    kernelCobrasMatrix K X_tilde G_raw X_raw i j =
      (Real.sqrt (n_x : ℝ) * Real.sqrt (n_g : ℝ))⁻¹ *
        kernelCobrasPairing K (fun k ↦ X_tilde k i) (fun k ↦ G_raw k i)
          (fun k ↦ X_raw k j) := rfl

/-- Equivalent single-radical normalization `(√(n_x * n_g))⁻¹` for entries of
`kernelCobrasMatrix`. -/
theorem kernelCobrasMatrix_apply_sqrt_mul {m n_g n_x : ℕ}
    (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (X_raw : Matrix (Fin m) (Fin n_x) ℝ)
    (i : Fin n_g) (j : Fin n_x) :
    kernelCobrasMatrix K X_tilde G_raw X_raw i j =
      (Real.sqrt ((n_x : ℝ) * (n_g : ℝ)))⁻¹ *
        kernelCobrasPairing K (fun k ↦ X_tilde k i) (fun k ↦ G_raw k i)
          (fun k ↦ X_raw k j) := by
  rw [kernelCobrasMatrix_apply, Real.sqrt_mul (Nat.cast_nonneg n_x)]

/-- Each column `j` of `kernelCobrasMatrix` equals `(√n_x)⁻¹` times `kernelCobrasSampleVec`
evaluated at the `j`-th state snapshot. -/
theorem kernelCobrasMatrix_eq_sampleVec {m n_g n_x : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (X_raw : Matrix (Fin m) (Fin n_x) ℝ)
    (i : Fin n_g) (j : Fin n_x) :
    kernelCobrasMatrix K X_tilde G_raw X_raw i j =
      (Real.sqrt (n_x : ℝ))⁻¹ *
        kernelCobrasSampleVec K X_tilde G_raw (fun k ↦ X_raw k j) i := by
  rw [kernelCobrasMatrix_apply, kernelCobrasSampleVec_apply, mul_inv, mul_assoc]

/-- Nonlinear Kernel CoBRAS reduced embedding `Σ_r^{-1/2} U_rᵀ (C̃(x) - C̃(0))` centered at the
origin. -/
noncomputable def kernelCobrasEmbed {m n_g r : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (U_r : Matrix (Fin n_g) (Fin r) ℝ)
    (σ : Fin r → ℝ) (x : Fin m → ℝ) : Fin r → ℝ :=
  (invSqrtDiag σ * U_rᵀ) *ᵥ
    (kernelCobrasSampleVec K X_tilde G_raw x - kernelCobrasSampleVec K X_tilde G_raw 0)

/-- Definitional expansion of `kernelCobrasEmbed`. -/
theorem kernelCobrasEmbed_def {m n_g r : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (U_r : Matrix (Fin n_g) (Fin r) ℝ)
    (σ : Fin r → ℝ) (x : Fin m → ℝ) :
    kernelCobrasEmbed K X_tilde G_raw U_r σ x =
      (invSqrtDiag σ * U_rᵀ) *ᵥ
        (kernelCobrasSampleVec K X_tilde G_raw x - kernelCobrasSampleVec K X_tilde G_raw 0) := rfl

/-- The nonlinear Kernel CoBRAS embedding maps the origin `0` to `0`. -/
@[simp]
theorem kernelCobrasEmbed_zero {m n_g r : ℕ} (K : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (U_r : Matrix (Fin n_g) (Fin r) ℝ)
    (σ : Fin r → ℝ) :
    kernelCobrasEmbed K X_tilde G_raw U_r σ 0 = 0 := by
  rw [kernelCobrasEmbed_def, sub_self, Matrix.mulVec_zero]

/-! #### Analytical Specialization 1: Linear Inner-Product Kernel -/

/-- Standard Euclidean dot-product kernel `K(x, y) = x ⬝ᵥ y` on `Fin m → ℝ`. -/
def linearKernel {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  dotProduct x y

/-- Definitional expansion of `linearKernel`. -/
theorem linearKernel_def {m : ℕ} (x y : Fin m → ℝ) :
    linearKernel x y = dotProduct x y := rfl

/-- For `linearKernel`, the first-slot gradient `∇_x (x ⬝ᵥ y)` equals `y` everywhere. -/
theorem kernelGradFirst_linearKernel {m : ℕ} (y x : Fin m → ℝ) :
    kernelGradFirst linearKernel y x = y := by
  ext i
  rw [kernelGradFirst_apply]
  have hf : HasFDerivAt (fun z : Fin m → ℝ ↦ linearKernel z y)
      (∑ k : Fin m, (y k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) x := by
    have hsum : (fun z : Fin m → ℝ ↦ linearKernel z y) =
        ∑ k : Fin m, fun z : Fin m → ℝ ↦ y k * z k := by
      ext z
      simp [linearKernel_def, dotProduct, mul_comm]
    rw [hsum]
    exact HasFDerivAt.sum fun k _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).hasFDerivAt
        (x := x)).const_mul (y k)
  rw [hf.fderiv]
  simp [sum_apply, Pi.single_apply]

/-- For `linearKernel`, the diagonal mixed-partial derivative Gram matrix is the identity `1`. -/
theorem kernelMixedDerivGram_linearKernel {m : ℕ} (x : Fin m → ℝ) :
    kernelMixedDerivGram linearKernel x = 1 := by
  ext i j
  rw [kernelMixedDerivGram_apply]
  have hinner : (fun y : Fin m → ℝ ↦ fderiv ℝ (fun z ↦ linearKernel z y) x (Pi.single i 1)) =
      fun y ↦ y i := by
    funext y
    exact congrFun (kernelGradFirst_linearKernel y x) i
  rw [hinner]
  have hf : HasFDerivAt (fun y : Fin m → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt
  rw [hf.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply, Matrix.one_apply]

/-- For `linearKernel`, the Kernel CoBRAS scalar pairing reduces to `g ⬝ᵥ x`. -/
theorem kernelCobrasPairing_linearKernel {m : ℕ} (x_tilde g x : Fin m → ℝ) :
    kernelCobrasPairing linearKernel x_tilde g x = dotProduct g x := by
  have hinv1 : (1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  rw [kernelCobrasPairing_def, kernelMixedDerivGram_linearKernel, hinv1,
    Matrix.one_mulVec, kernelGradFirst_linearKernel]

/-- For `linearKernel`, `kernelCobrasMatrix` coincides with the linear CoBRAS balanced inner-product
matrix `balancedInnerProduct (normalizedSnapshots G_raw) (normalizedSnapshots X_raw)`. -/
theorem kernelCobrasMatrix_linearKernel {m n_g n_x : ℕ}
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (X_raw : Matrix (Fin m) (Fin n_x) ℝ) :
    kernelCobrasMatrix linearKernel X_tilde G_raw X_raw =
      balancedInnerProduct (normalizedSnapshots G_raw) (normalizedSnapshots X_raw) := by
  ext i j
  rw [kernelCobrasMatrix_apply, kernelCobrasPairing_linearKernel, balancedInnerProduct_apply,
    dotProduct, mul_inv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [normalizedSnapshots_apply, normalizedSnapshots_apply]
  ring

/-- For `linearKernel`, `kernelCobrasEmbed` recovers the linear CoBRAS projection
`cobrasProject (cobrasPsi (normalizedSnapshots G_raw) U_r σ) x`. -/
theorem kernelCobrasEmbed_linearKernel {m n_g r : ℕ}
    (X_tilde G_raw : Matrix (Fin m) (Fin n_g) ℝ) (U_r : Matrix (Fin n_g) (Fin r) ℝ)
    (σ : Fin r → ℝ) (x : Fin m → ℝ) :
    kernelCobrasEmbed linearKernel X_tilde G_raw U_r σ x =
      cobrasProject (cobrasPsi (normalizedSnapshots G_raw) U_r σ) x := by
  have hvec : kernelCobrasSampleVec linearKernel X_tilde G_raw x -
      kernelCobrasSampleVec linearKernel X_tilde G_raw 0 =
        (normalizedSnapshots G_raw)ᵀ *ᵥ x := by
    ext i
    rw [Pi.sub_apply, kernelCobrasSampleVec_apply, kernelCobrasSampleVec_apply,
      kernelCobrasPairing_linearKernel, kernelCobrasPairing_linearKernel, dotProduct_zero,
      mul_zero, sub_zero, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_apply, normalizedSnapshots_apply]
    ring
  rw [kernelCobrasEmbed_def, hvec, Matrix.mulVec_mulVec, cobrasProject_def, cobrasPsi_def,
    Matrix.transpose_mul, Matrix.transpose_mul, invSqrtDiag_transpose, Matrix.mul_assoc]

/-! #### Analytical Specialization 2: Gaussian RBF Kernel with Length Scale `σ` -/

/-- Gaussian radial-basis-function kernel `exp (-∑_k (x_k - y_k)² / (2 σ²))` parameterized by
length scale `σ_len`. -/
noncomputable def gaussianLengthKernel {m : ℕ} (σ_len : ℝ) (x y : Fin m → ℝ) : ℝ :=
  Real.exp (-(∑ k : Fin m, (x k - y k) ^ 2) / (2 * σ_len ^ 2))

/-- Definitional expansion of `gaussianLengthKernel`. -/
theorem gaussianLengthKernel_def {m : ℕ} (σ_len : ℝ) (x y : Fin m → ℝ) :
    gaussianLengthKernel σ_len x y =
      Real.exp (-(∑ k : Fin m, (x k - y k) ^ 2) / (2 * σ_len ^ 2)) := rfl

/-- Symmetry of `gaussianLengthKernel`. -/
theorem gaussianLengthKernel_comm {m : ℕ} (σ_len : ℝ) (x y : Fin m → ℝ) :
    gaussianLengthKernel σ_len x y = gaussianLengthKernel σ_len y x := by
  rw [gaussianLengthKernel_def, gaussianLengthKernel_def]
  congr 3
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Diagonal evaluation `gaussianLengthKernel σ_len x x = 1`. -/
@[simp]
theorem gaussianLengthKernel_self {m : ℕ} (σ_len : ℝ) (x : Fin m → ℝ) :
    gaussianLengthKernel σ_len x x = 1 := by
  simp [gaussianLengthKernel_def]

private lemma hasFDerivAt_gaussianLengthKernel_left {m : ℕ} (σ_len : ℝ) (y x : Fin m → ℝ) :
    HasFDerivAt (fun z : Fin m → ℝ ↦ gaussianLengthKernel σ_len z y)
      (gaussianLengthKernel σ_len x y •
        ((-(2 * σ_len ^ 2)⁻¹) •
          ∑ k : Fin m, (2 * (x k - y k)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k)) x := by
  have hsq : ∀ k : Fin m, HasFDerivAt (fun z : Fin m → ℝ ↦ (z k - y k) ^ 2)
      ((2 * (x k - y k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) x := by
    intro k
    have hlin : HasFDerivAt (fun z : Fin m → ℝ ↦ z k - y k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).hasFDerivAt).sub_const (y k)
    have hmul : HasFDerivAt (fun z : Fin m → ℝ ↦ (z k - y k) * (z k - y k))
        ((x k - y k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k +
          (x k - y k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) x :=
      hlin.mul hlin
    have hfn : (fun z : Fin m → ℝ ↦ (z k - y k) ^ 2) =
        fun z ↦ (z k - y k) * (z k - y k) := by
      funext z
      exact sq _
    rw [hfn]
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt (fun z : Fin m → ℝ ↦ ∑ k : Fin m, (z k - y k) ^ 2)
      (∑ k : Fin m, (2 * (x k - y k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) x := by
    have hfn : (fun z : Fin m → ℝ ↦ ∑ k : Fin m, (z k - y k) ^ 2) =
        ∑ k : Fin m, fun z : Fin m → ℝ ↦ (z k - y k) ^ 2 := by
      ext z
      simp
    rw [hfn]
    exact HasFDerivAt.sum fun k _ ↦ hsq k
  have harg : (fun z : Fin m → ℝ ↦ -(∑ k : Fin m, (z k - y k) ^ 2) / (2 * σ_len ^ 2)) =
      fun z ↦ (-(2 * σ_len ^ 2)⁻¹) * ∑ k : Fin m, (z k - y k) ^ 2 := by
    funext z
    ring
  have hexp_in : HasFDerivAt
      (fun z : Fin m → ℝ ↦ -(∑ k : Fin m, (z k - y k) ^ 2) / (2 * σ_len ^ 2))
      ((-(2 * σ_len ^ 2)⁻¹) •
        ∑ k : Fin m, (2 * (x k - y k)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) x := by
    rw [harg]
    exact hsum.const_mul (-(2 * σ_len ^ 2)⁻¹)
  simpa only [gaussianLengthKernel_def] using hexp_in.exp

/-- First-slot gradient of `gaussianLengthKernel σ_len`:
`∇_x K(x, y) = -((σ_len ^ 2)⁻¹ * K(x, y)) • (x - y)`. -/
theorem kernelGradFirst_gaussianLengthKernel {m : ℕ} (σ_len : ℝ) (y x : Fin m → ℝ) :
    kernelGradFirst (gaussianLengthKernel σ_len) y x =
      -((σ_len ^ 2)⁻¹ * gaussianLengthKernel σ_len x y) • (x - y) := by
  ext i
  rw [kernelGradFirst_apply, (hasFDerivAt_gaussianLengthKernel_left σ_len y x).fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
    Pi.sub_apply]
  have h2 : (2 * σ_len ^ 2)⁻¹ * (2 : ℝ) = (σ_len ^ 2)⁻¹ := by
    rw [mul_inv]
    ring
  calc gaussianLengthKernel σ_len x y * (-(2 * σ_len ^ 2)⁻¹ * (2 * (x i - y i)))
      = -(gaussianLengthKernel σ_len x y * ((2 * σ_len ^ 2)⁻¹ * 2) * (x i - y i)) := by ring
    _ = -((σ_len ^ 2)⁻¹ * gaussianLengthKernel σ_len x y) * (x i - y i) := by rw [h2]; ring

/-- Diagonal mixed-partial derivative Gram matrix of `gaussianLengthKernel σ_len`:
`G(x) = (σ_len ^ 2)⁻¹ • 1`. -/
theorem kernelMixedDerivGram_gaussianLengthKernel {m : ℕ} (σ_len : ℝ) (x : Fin m → ℝ) :
    kernelMixedDerivGram (gaussianLengthKernel σ_len) x =
      (σ_len ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  rw [kernelMixedDerivGram_apply]
  have hinner : (fun y : Fin m → ℝ ↦
      fderiv ℝ (fun z ↦ gaussianLengthKernel σ_len z y) x (Pi.single i 1)) =
        fun y ↦ -((σ_len ^ 2)⁻¹ * (gaussianLengthKernel σ_len x y * (x i - y i))) := by
    funext y
    have hgrad := congrFun (kernelGradFirst_gaussianLengthKernel σ_len y x) i
    simp only [kernelGradFirst_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hgrad
    linarith
  rw [hinner]
  have hK_symm : (fun y : Fin m → ℝ ↦ gaussianLengthKernel σ_len x y) =
      fun y ↦ gaussianLengthKernel σ_len y x := by
    funext y
    exact gaussianLengthKernel_comm σ_len x y
  have hK_diff : DifferentiableAt ℝ (fun y : Fin m → ℝ ↦ gaussianLengthKernel σ_len x y) x := by
    rw [hK_symm]
    exact (hasFDerivAt_gaussianLengthKernel_left σ_len x x).differentiableAt
  have hlin : HasFDerivAt (fun y : Fin m → ℝ ↦ x i - y i)
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) x := by
    simpa using
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt).const_sub (x i)
  have hprod : HasFDerivAt
      (fun y : Fin m → ℝ ↦ gaussianLengthKernel σ_len x y * (x i - y i))
      (gaussianLengthKernel σ_len x x •
          (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) +
        (x i - x i) • fderiv ℝ (fun y ↦ gaussianLengthKernel σ_len x y) x) x :=
    (hK_diff.hasFDerivAt.mul hlin)
  have hscaled : HasFDerivAt
      (fun y : Fin m → ℝ ↦ -((σ_len ^ 2)⁻¹ * (gaussianLengthKernel σ_len x y * (x i - y i))))
      (-((σ_len ^ 2)⁻¹ •
        (gaussianLengthKernel σ_len x x •
            (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) +
          (x i - x i) • fderiv ℝ (fun y ↦ gaussianLengthKernel σ_len x y) x))) x :=
    (hprod.const_mul (σ_len ^ 2)⁻¹).neg
  rw [hscaled.fderiv]
  simp only [gaussianLengthKernel_self, one_smul, sub_self, zero_smul, add_zero, smul_neg,
    neg_neg, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul, Matrix.smul_apply, Matrix.one_apply]

/-- Analytical inverse of the derivative Gram matrix for a Gaussian RBF kernel with nonzero length
scale `σ_len ≠ 0`: `(G(x))⁻¹ = σ_len ^ 2 • 1`. -/
theorem kernelMixedDerivGram_gaussianLengthKernel_inv {m : ℕ} {σ_len : ℝ} (hσ : σ_len ≠ 0)
    (x : Fin m → ℝ) :
    (kernelMixedDerivGram (gaussianLengthKernel σ_len) x)⁻¹ =
      (σ_len ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [kernelMixedDerivGram_gaussianLengthKernel]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hσ),
    one_smul]

/-- Closed-form Kernel CoBRAS scalar pairing for `gaussianLengthKernel σ_len` (`σ_len ≠ 0`),
eliminating numerical matrix inversion:
`C(x̃, g, x) = -K(x̃, x) * (g ⬝ᵥ (x̃ - x))`. -/
theorem kernelCobrasPairing_gaussianLengthKernel {m : ℕ} {σ_len : ℝ} (hσ : σ_len ≠ 0)
    (x_tilde g x : Fin m → ℝ) :
    kernelCobrasPairing (gaussianLengthKernel σ_len) x_tilde g x =
      -gaussianLengthKernel σ_len x_tilde x * dotProduct g (x_tilde - x) := by
  have hcoef : σ_len ^ 2 * -((σ_len ^ 2)⁻¹ * gaussianLengthKernel σ_len x_tilde x) =
      -gaussianLengthKernel σ_len x_tilde x := by
    calc σ_len ^ 2 * -((σ_len ^ 2)⁻¹ * gaussianLengthKernel σ_len x_tilde x)
        = -(σ_len ^ 2 * (σ_len ^ 2)⁻¹ * gaussianLengthKernel σ_len x_tilde x) := by ring
      _ = -gaussianLengthKernel σ_len x_tilde x := by
          rw [mul_inv_cancel₀ (pow_ne_zero 2 hσ), one_mul]
  rw [kernelCobrasPairing_def, kernelMixedDerivGram_gaussianLengthKernel_inv hσ,
    kernelGradFirst_gaussianLengthKernel, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
    hcoef, dotProduct_smul, smul_eq_mul]

end KernelCoBRAS

/-! ### 2. RBF-SVM Event Prediction and Closed-Form Euclidean Gradient -/

section RBFSVM

/-- Radial basis function (RBF) kernel `exp (-γ ‖z - z'‖²)` on `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def rbfKernel {r : ℕ} (γ : ℝ) (z z' : EuclideanSpace ℝ (Fin r)) : ℝ :=
  Real.exp (-γ * ‖z - z'‖ ^ 2)

/-- Definitional expansion of `rbfKernel`. -/
theorem rbfKernel_def {r : ℕ} (γ : ℝ) (z z' : EuclideanSpace ℝ (Fin r)) :
    rbfKernel γ z z' = Real.exp (-γ * ‖z - z'‖ ^ 2) := rfl

/-- Symmetry `rbfKernel γ z z' = rbfKernel γ z' z`. -/
theorem rbfKernel_comm {r : ℕ} (γ : ℝ) (z z' : EuclideanSpace ℝ (Fin r)) :
    rbfKernel γ z z' = rbfKernel γ z' z := by
  rw [rbfKernel_def, rbfKernel_def, norm_sub_rev]

/-- Strict positivity `0 < rbfKernel γ z z'`. -/
theorem rbfKernel_pos {r : ℕ} (γ : ℝ) (z z' : EuclideanSpace ℝ (Fin r)) :
    0 < rbfKernel γ z z' :=
  Real.exp_pos _

/-- Diagonal normalization `rbfKernel γ z z = 1`. -/
@[simp]
theorem rbfKernel_self {r : ℕ} (γ : ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    rbfKernel γ z z = 1 := by
  simp [rbfKernel_def]

/-- Upper bound `rbfKernel γ z z' ≤ 1` for nonnegative scale parameter `0 ≤ γ`. -/
theorem rbfKernel_le_one {r : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (z z' : EuclideanSpace ℝ (Fin r)) :
    rbfKernel γ z z' ≤ 1 := by
  rw [rbfKernel_def, Real.exp_le_one_iff]
  nlinarith [sq_nonneg ‖z - z'‖]

/-- Equivalence between `rbfKernel` with `γ = (2 * σ_len ^ 2)⁻¹` and `gaussianLengthKernel σ_len`
under `WithLp.ofLp`. -/
theorem rbfKernel_eq_gaussianLengthKernel {r : ℕ} (σ_len : ℝ)
    (z z' : EuclideanSpace ℝ (Fin r)) :
    rbfKernel (2 * σ_len ^ 2)⁻¹ z z' = gaussianLengthKernel σ_len z.ofLp z'.ofLp := by
  rw [rbfKernel_def, gaussianLengthKernel_def, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
  congr 1
  have hsum : (∑ k : Fin r, ‖(z - z').ofLp k‖ ^ 2) = ∑ k : Fin r, (z.ofLp k - z'.ofLp k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub, Pi.sub_apply]
  rw [hsum]
  ring

/-- RBF-SVM decision function `d(z) = (∑ i, α_i * ℓ_i * rbfKernel γ z (z_sv i)) + β` on
`EuclideanSpace ℝ (Fin r)`. -/
noncomputable def svmDecision {r n_sv : ℕ} (γ : ℝ)
    (z_sv : Fin n_sv → EuclideanSpace ℝ (Fin r)) (α ℓ : Fin n_sv → ℝ) (β : ℝ)
    (z : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (∑ i : Fin n_sv, α i * ℓ i * rbfKernel γ z (z_sv i)) + β

/-- Definitional expansion of `svmDecision`. -/
theorem svmDecision_def {r n_sv : ℕ} (γ : ℝ)
    (z_sv : Fin n_sv → EuclideanSpace ℝ (Fin r)) (α ℓ : Fin n_sv → ℝ) (β : ℝ)
    (z : EuclideanSpace ℝ (Fin r)) :
    svmDecision γ z_sv α ℓ β z =
      (∑ i : Fin n_sv, α i * ℓ i * rbfKernel γ z (z_sv i)) + β := rfl

private lemma hasFDerivAt_rbfKernel_aux {r : ℕ} (γ : ℝ) (z z' : EuclideanSpace ℝ (Fin r)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin r) ↦ rbfKernel γ w z')
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin r))
        ((-2 * γ * rbfKernel γ z z') • (z - z'))) z := by
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin r) ↦ w - z')
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))) z :=
    (hasFDerivAt_id z).sub_const z'
  have hnsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin r) ↦ ‖w - z'‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (z - z')).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r)))) z :=
    hsub.norm_sq
  have hexp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin r) ↦ Real.exp (-γ * ‖w - z'‖ ^ 2))
      (Real.exp (-γ * ‖z - z'‖ ^ 2) •
        ((-γ) • ((2 : ℕ) • (innerSL ℝ (z - z')).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r)))))) z :=
    (hnsq.const_mul (-γ)).exp
  refine hexp.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_id, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, rbfKernel_def, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Closed-form Euclidean gradient derivative of `w ↦ rbfKernel γ w z'` at `z`:
`(-2 * γ * rbfKernel γ z z') • (z - z')`. -/
theorem hasGradientAt_rbfKernel {r : ℕ} (γ : ℝ) (z z' : EuclideanSpace ℝ (Fin r)) :
    HasGradientAt (fun w ↦ rbfKernel γ w z')
      ((-2 * γ * rbfKernel γ z z') • (z - z')) z :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_rbfKernel_aux γ z z')

/-- Closed-form Euclidean `gradient` of `w ↦ rbfKernel γ w z'` at `z`. -/
theorem gradient_rbfKernel {r : ℕ} (γ : ℝ) (z z' : EuclideanSpace ℝ (Fin r)) :
    gradient (fun w ↦ rbfKernel γ w z') z =
      ((-2 * γ * rbfKernel γ z z') • (z - z')) :=
  (hasGradientAt_rbfKernel γ z z').gradient

/-- Closed-form `HasGradientAt` for the RBF-SVM decision function `svmDecision`:
`∑ i, (-2 * γ * (α i * ℓ i) * rbfKernel γ z (z_sv i)) • (z - z_sv i)`. -/
theorem hasGradientAt_svmDecision {r n_sv : ℕ} (γ : ℝ)
    (z_sv : Fin n_sv → EuclideanSpace ℝ (Fin r)) (α ℓ : Fin n_sv → ℝ) (β : ℝ)
    (z : EuclideanSpace ℝ (Fin r)) :
    HasGradientAt (svmDecision γ z_sv α ℓ β)
      (∑ i : Fin n_sv, (-2 * γ * (α i * ℓ i) * rbfKernel γ z (z_sv i)) • (z - z_sv i)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin r) ↦ ∑ i : Fin n_sv, α i * ℓ i * rbfKernel γ w (z_sv i))
      (∑ i : Fin n_sv, (α i * ℓ i) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin r))
          ((-2 * γ * rbfKernel γ z (z_sv i)) • (z - z_sv i))) z := by
    have hfn :
        (fun w : EuclideanSpace ℝ (Fin r) ↦ ∑ i : Fin n_sv, α i * ℓ i * rbfKernel γ w (z_sv i)) =
          ∑ i : Fin n_sv, fun w : EuclideanSpace ℝ (Fin r) ↦
            α i * ℓ i * rbfKernel γ w (z_sv i) := by
      ext w
      simp
    rw [hfn]
    exact HasFDerivAt.sum fun i _ ↦
      (hasFDerivAt_rbfKernel_aux γ z (z_sv i)).const_mul (α i * ℓ i)
  have hfull : HasFDerivAt (svmDecision γ z_sv α ℓ β)
      (∑ i : Fin n_sv, (α i * ℓ i) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin r))
          ((-2 * γ * rbfKernel γ z (z_sv i)) • (z - z_sv i))) z :=
    hsum.add_const β
  refine hfull.congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, InnerProductSpace.toDual_apply_apply, sum_inner,
    real_inner_smul_left, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Closed-form Euclidean `gradient` of the RBF-SVM decision function `svmDecision`. -/
theorem gradient_svmDecision {r n_sv : ℕ} (γ : ℝ)
    (z_sv : Fin n_sv → EuclideanSpace ℝ (Fin r)) (α ℓ : Fin n_sv → ℝ) (β : ℝ)
    (z : EuclideanSpace ℝ (Fin r)) :
    gradient (svmDecision γ z_sv α ℓ β) z =
      ∑ i : Fin n_sv, (-2 * γ * (α i * ℓ i) * rbfKernel γ z (z_sv i)) • (z - z_sv i) :=
  (hasGradientAt_svmDecision γ z_sv α ℓ β z).gradient

/-- Horizon extreme-event excursion predicate asserting that `q` strictly exceeds the threshold
`q_star` at some time `τ ∈ [t, t + t_pred]`. -/
def HasHorizonEvent (q : ℝ → ℝ) (q_star t t_pred : ℝ) : Prop :=
  ∃ τ ∈ Set.Icc t (t + t_pred), q_star < q τ

/-- Definitional characterization of `HasHorizonEvent`. -/
@[simp, grind =]
theorem hasHorizonEvent_iff (q : ℝ → ℝ) (q_star t t_pred : ℝ) :
    HasHorizonEvent q q_star t t_pred ↔ ∃ τ ∈ Set.Icc t (t + t_pred), q_star < q τ :=
  Iff.rfl

/-- For a nonnegative prediction horizon `0 ≤ t_pred` and a quantity of interest `q` continuous on
`[t, t + t_pred]`, an extreme event occurs on `[t, t + t_pred]` if and only if the supremum of
`τ ↦ q τ - q_star` over `[t, t + t_pred]` is strictly positive. -/
theorem hasHorizonEvent_iff_sSup_pos {q : ℝ → ℝ} {q_star t t_pred : ℝ}
    (ht : 0 ≤ t_pred) (hq : ContinuousOn q (Set.Icc t (t + t_pred))) :
    HasHorizonEvent q q_star t t_pred ↔
      0 < sSup ((fun τ ↦ q τ - q_star) '' Set.Icc t (t + t_pred)) := by
  have hne : (Set.Icc t (t + t_pred)).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  have hcomp : IsCompact ((fun τ ↦ q τ - q_star) '' Set.Icc t (t + t_pred)) :=
    isCompact_Icc.image_of_continuousOn (hq.sub continuousOn_const)
  constructor
  · rintro ⟨τ, hτ, hgt⟩
    have hpos : 0 < q τ - q_star := sub_pos.mpr hgt
    exact lt_of_lt_of_le hpos (le_csSup hcomp.bddAbove ⟨τ, hτ, rfl⟩)
  · intro hsup
    obtain ⟨τ, hτ, hEq⟩ := hcomp.sSup_mem (hne.image _)
    refine ⟨τ, hτ, ?_⟩
    linarith

end RBFSVM

/-! ### 3. Projected Feedback Control, Sparse SVM Gradient Controllers, and Circle Control -/

section FeedbackControl

/-- Full-state feedback control law `Φ *ᵥ u_z (Ψᵀ *ᵥ x)` lifting a latent-space controller `u_z`
via CoBRAS projection `Ψ` and reconstruction `Φ`. -/
def projectedFeedbackControl {m r : ℕ} (Φ Ψ : Matrix (Fin m) (Fin r) ℝ)
    (u_z : (Fin r → ℝ) → Fin r → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  cobrasReconstruct Φ (u_z (cobrasProject Ψ x))

/-- Definitional expansion of `projectedFeedbackControl`. -/
theorem projectedFeedbackControl_def {m r : ℕ} (Φ Ψ : Matrix (Fin m) (Fin r) ℝ)
    (u_z : (Fin r → ℝ) → Fin r → ℝ) (x : Fin m → ℝ) :
    projectedFeedbackControl Φ Ψ u_z x = cobrasReconstruct Φ (u_z (cobrasProject Ψ x)) := rfl

@[simp, grind =]
theorem projectedFeedbackControl_apply {m r : ℕ} (Φ Ψ : Matrix (Fin m) (Fin r) ℝ)
    (u_z : (Fin r → ℝ) → Fin r → ℝ) (x : Fin m → ℝ) (i : Fin m) :
    projectedFeedbackControl Φ Ψ u_z x i =
      ∑ k : Fin r, Φ i k * u_z (cobrasProject Ψ x) k := rfl

/-- Projecting `projectedFeedbackControl Φ Ψ u_z x` onto a biorthogonal test basis `Ψ` recovers
the exact latent control input `u_z (cobrasProject Ψ x)`. -/
theorem cobrasProject_projectedFeedbackControl {m r : ℕ}
    {Φ Ψ : Matrix (Fin m) (Fin r) ℝ} (h : Matrix.IsBiorthogonalPair Φ Ψ)
    (u_z : (Fin r → ℝ) → Fin r → ℝ) (x : Fin m → ℝ) :
    cobrasProject Ψ (projectedFeedbackControl Φ Ψ u_z x) = u_z (cobrasProject Ψ x) :=
  cobrasProject_cobrasReconstruct_of_isBiorthogonalPair Φ Ψ h (u_z (cobrasProject Ψ x))

/-- Under biorthogonality `Matrix.IsBiorthogonalPair Φ Ψ`, adding `projectedFeedbackControl` to the
full-state vector field `F x` acts additively as `u_z (cobrasProject Ψ x)` on the projected latent
dynamics. -/
theorem cobrasProject_add_projectedFeedbackControl {m r : ℕ}
    {Φ Ψ : Matrix (Fin m) (Fin r) ℝ} (h : Matrix.IsBiorthogonalPair Φ Ψ)
    (F : (Fin m → ℝ) → Fin m → ℝ) (u_z : (Fin r → ℝ) → Fin r → ℝ) (x : Fin m → ℝ) :
    cobrasProject Ψ (F x + projectedFeedbackControl Φ Ψ u_z x) =
      cobrasProject Ψ (F x) + u_z (cobrasProject Ψ x) := by
  have hlin : cobrasProject Ψ (F x + projectedFeedbackControl Φ Ψ u_z x) =
      cobrasProject Ψ (F x) + cobrasProject Ψ (projectedFeedbackControl Φ Ψ u_z x) := by
    rw [cobrasProject_def, cobrasProject_def, cobrasProject_def, Matrix.mulVec_add]
  rw [hlin, cobrasProject_projectedFeedbackControl h]

/-! #### Sparse Normalized SVM Gradient Controllers -/

/-- Sparse latent-space normalized gradient controller
`if 0 < d z then -(k_gain / ‖∇ d(z)‖) • ∇ d(z) else 0`, actuating with constant gain `k_gain`
strictly when the decision function predicts an upcoming extreme event (`0 < d z`). -/
noncomputable def svmSparseLatentControl {r : ℕ}
    (d : EuclideanSpace ℝ (Fin r) → ℝ) (k_gain : ℝ)
    (z : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  if 0 < d z then -(k_gain / ‖gradient d z‖) • gradient d z else 0

/-- Definitional expansion of `svmSparseLatentControl`. -/
theorem svmSparseLatentControl_def {r : ℕ}
    (d : EuclideanSpace ℝ (Fin r) → ℝ) (k_gain : ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    svmSparseLatentControl d k_gain z =
      if 0 < d z then -(k_gain / ‖gradient d z‖) • gradient d z else 0 := rfl

/-- Active-branch formula for `svmSparseLatentControl` when `0 < d z`. -/
theorem svmSparseLatentControl_of_pos {r : ℕ}
    {d : EuclideanSpace ℝ (Fin r) → ℝ} {k_gain : ℝ} {z : EuclideanSpace ℝ (Fin r)}
    (hd : 0 < d z) :
    svmSparseLatentControl d k_gain z = -(k_gain / ‖gradient d z‖) • gradient d z := by
  rw [svmSparseLatentControl_def, ite_eq_left_iff.mpr fun h ↦ absurd hd h]

/-- Sparsity property: `svmSparseLatentControl` vanishes identically in the nominal region
`d z ≤ 0`. -/
theorem svmSparseLatentControl_of_nonpos {r : ℕ}
    {d : EuclideanSpace ℝ (Fin r) → ℝ} {k_gain : ℝ} {z : EuclideanSpace ℝ (Fin r)}
    (hd : d z ≤ 0) :
    svmSparseLatentControl d k_gain z = 0 := by
  rw [svmSparseLatentControl_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hd)]

/-- Constant actuation norm `‖svmSparseLatentControl d k_gain z‖ = k_gain` when `0 < d z`,
`gradient d z ≠ 0`, and `0 ≤ k_gain`. -/
theorem norm_svmSparseLatentControl {r : ℕ}
    {d : EuclideanSpace ℝ (Fin r) → ℝ} {k_gain : ℝ} {z : EuclideanSpace ℝ (Fin r)}
    (hd : 0 < d z) (hg : gradient d z ≠ 0) (hk : 0 ≤ k_gain) :
    ‖svmSparseLatentControl d k_gain z‖ = k_gain := by
  have hgn : ‖gradient d z‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [svmSparseLatentControl_of_pos hd, norm_smul, norm_neg, Real.norm_eq_abs, abs_div,
    abs_of_nonneg hk, abs_norm, div_mul_cancel₀ _ hgn]

/-- Exact directional inner product `⟪∇ d(z), u_z(z)⟫ = -k_gain * ‖∇ d(z)‖` in the active region
`0 < d z` when `gradient d z ≠ 0`. -/
theorem inner_gradient_svmSparseLatentControl {r : ℕ}
    {d : EuclideanSpace ℝ (Fin r) → ℝ} {k_gain : ℝ} {z : EuclideanSpace ℝ (Fin r)}
    (hd : 0 < d z) (hg : gradient d z ≠ 0) :
    @inner ℝ (EuclideanSpace ℝ (Fin r)) _ (gradient d z)
      (svmSparseLatentControl d k_gain z) = -k_gain * ‖gradient d z‖ := by
  have hgn : ‖gradient d z‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [svmSparseLatentControl_of_pos hd, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hgn]

/-- Strict descent of the decision function along `svmSparseLatentControl`:
`⟪∇ d(z), svmSparseLatentControl d k_gain z⟫ < 0` whenever `0 < d z`, `gradient d z ≠ 0`, and
`0 < k_gain`. -/
theorem inner_gradient_svmSparseLatentControl_neg {r : ℕ}
    {d : EuclideanSpace ℝ (Fin r) → ℝ} {k_gain : ℝ} {z : EuclideanSpace ℝ (Fin r)}
    (hd : 0 < d z) (hg : gradient d z ≠ 0) (hk : 0 < k_gain) :
    @inner ℝ (EuclideanSpace ℝ (Fin r)) _ (gradient d z)
      (svmSparseLatentControl d k_gain z) < 0 := by
  rw [inner_gradient_svmSparseLatentControl hd hg]
  have hpos : 0 < k_gain * ‖gradient d z‖ := mul_pos hk (norm_pos_iff.mpr hg)
  linarith

/-- Sparse full-state-normalized SVM gradient controller
`if 0 < d z then -(k_gain / ‖Φ (∇ d(z))‖) • Φ (∇ d(z)) else 0` normalizing the lifted actuation
vector in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def svmSparseStateControl {m r : ℕ} (Φ : Matrix (Fin m) (Fin r) ℝ)
    (d : EuclideanSpace ℝ (Fin r) → ℝ) (k_gain : ℝ)
    (z : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin m) :=
  if 0 < d z then
    -(k_gain / ‖Φ.toEuclideanLin (gradient d z)‖) • Φ.toEuclideanLin (gradient d z)
  else 0

/-- Definitional expansion of `svmSparseStateControl`. -/
theorem svmSparseStateControl_def {m r : ℕ} (Φ : Matrix (Fin m) (Fin r) ℝ)
    (d : EuclideanSpace ℝ (Fin r) → ℝ) (k_gain : ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    svmSparseStateControl Φ d k_gain z =
      if 0 < d z then
        -(k_gain / ‖Φ.toEuclideanLin (gradient d z)‖) • Φ.toEuclideanLin (gradient d z)
      else 0 := rfl

/-- Sparsity property: `svmSparseStateControl` vanishes when `d z ≤ 0`. -/
theorem svmSparseStateControl_of_nonpos {m r : ℕ} (Φ : Matrix (Fin m) (Fin r) ℝ)
    {d : EuclideanSpace ℝ (Fin r) → ℝ} {k_gain : ℝ} {z : EuclideanSpace ℝ (Fin r)}
    (hd : d z ≤ 0) :
    svmSparseStateControl Φ d k_gain z = 0 := by
  rw [svmSparseStateControl_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hd)]

/-- Constant full-state Euclidean norm `‖svmSparseStateControl Φ d k_gain z‖ = k_gain` when
`0 < d z`, `Φ.toEuclideanLin (gradient d z) ≠ 0`, and `0 ≤ k_gain`. -/
theorem norm_svmSparseStateControl {m r : ℕ} {Φ : Matrix (Fin m) (Fin r) ℝ}
    {d : EuclideanSpace ℝ (Fin r) → ℝ} {k_gain : ℝ} {z : EuclideanSpace ℝ (Fin r)}
    (hd : 0 < d z) (hΦg : Φ.toEuclideanLin (gradient d z) ≠ 0) (hk : 0 ≤ k_gain) :
    ‖svmSparseStateControl Φ d k_gain z‖ = k_gain := by
  have hn : ‖Φ.toEuclideanLin (gradient d z)‖ ≠ 0 := norm_ne_zero_iff.mpr hΦg
  rw [svmSparseStateControl_def, ite_eq_left_iff.mpr fun h ↦ absurd hd h, norm_smul, norm_neg,
    Real.norm_eq_abs, abs_div, abs_of_nonneg hk, abs_norm, div_mul_cancel₀ _ hn]

/-- Under biorthogonality `Matrix.IsBiorthogonalPair Φ Ψ`, projecting the full-state-normalized
controller `svmSparseStateControl Φ d k_gain z` back onto latent coordinates via `Ψᵀ` yields strict
descent of the SVM decision function (`⟪∇ d(z), Ψᵀ u(z)⟫ < 0`). -/
theorem inner_gradient_project_svmSparseStateControl_neg {m r : ℕ}
    {Φ Ψ : Matrix (Fin m) (Fin r) ℝ} (hbio : Matrix.IsBiorthogonalPair Φ Ψ)
    {d : EuclideanSpace ℝ (Fin r) → ℝ} {k_gain : ℝ} {z : EuclideanSpace ℝ (Fin r)}
    (hd : 0 < d z) (hΦg : Φ.toEuclideanLin (gradient d z) ≠ 0) (hk : 0 < k_gain) :
    @inner ℝ (EuclideanSpace ℝ (Fin r)) _ (gradient d z)
      (Ψᵀ.toEuclideanLin (svmSparseStateControl Φ d k_gain z)) < 0 := by
  have hg : gradient d z ≠ 0 := fun h0 ↦ hΦg (by rw [h0, map_zero])
  have hproj : Ψᵀ.toEuclideanLin (Φ.toEuclideanLin (gradient d z)) = gradient d z := by
    rw [← cobrasProject_euclidean Ψ, ← cobrasReconstruct_euclidean Φ, WithLp.ofLp_toLp,
      cobrasProject_cobrasReconstruct_of_isBiorthogonalPair Φ Ψ hbio, WithLp.toLp_ofLp]
  have hact : svmSparseStateControl Φ d k_gain z =
      -(k_gain / ‖Φ.toEuclideanLin (gradient d z)‖) • Φ.toEuclideanLin (gradient d z) := by
    rw [svmSparseStateControl_def, ite_eq_left_iff.mpr fun h ↦ absurd hd h]
  rw [hact, map_smul, hproj, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hpos_num : 0 < k_gain / ‖Φ.toEuclideanLin (gradient d z)‖ :=
    div_pos hk (norm_pos_iff.mpr hΦg)
  have hpos_sq : 0 < ‖gradient d z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hprod : 0 < k_gain / ‖Φ.toEuclideanLin (gradient d z)‖ * ‖gradient d z‖ ^ 2 :=
    mul_pos hpos_num hpos_sq
  linarith

/-! #### Reference-Circle Proportional Controller and Closed-Form Trajectory -/

/-- Radial projection `(R_ref / ‖z‖) • z` of a latent state `z` onto the reference sphere of
radius `R_ref`. -/
noncomputable def circleRefPoint {r : ℕ} (R_ref : ℝ)
    (z : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  (R_ref / ‖z‖) • z

/-- Definitional expansion of `circleRefPoint`. -/
theorem circleRefPoint_def {r : ℕ} (R_ref : ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    circleRefPoint R_ref z = (R_ref / ‖z‖) • z := rfl

/-- Proportional latent controller `-k_gain • (z - circleRefPoint R_ref z)` steering `z` radially
toward the reference circle of radius `R_ref`. -/
noncomputable def circlePropControl {r : ℕ} (k_gain R_ref : ℝ)
    (z : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  -k_gain • (z - circleRefPoint R_ref z)

/-- Definitional expansion of `circlePropControl`. -/
theorem circlePropControl_def {r : ℕ} (k_gain R_ref : ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    circlePropControl k_gain R_ref z = -k_gain • (z - circleRefPoint R_ref z) := rfl

/-- For `0 < R_ref` and `z ≠ 0`, `circleRefPoint R_ref z` lies on the sphere of radius `R_ref`. -/
theorem norm_circleRefPoint {r : ℕ} {R_ref : ℝ} (hR : 0 < R_ref)
    {z : EuclideanSpace ℝ (Fin r)} (hz : z ≠ 0) :
    ‖circleRefPoint R_ref z‖ = R_ref := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [circleRefPoint_def, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hR, abs_norm,
    div_mul_cancel₀ _ hzn]

/-- Distance from any nonzero `z` to `circleRefPoint R_ref z` equals the radial residual
`|‖z‖ - R_ref|`. -/
theorem norm_sub_circleRefPoint {r : ℕ} (R_ref : ℝ)
    {z : EuclideanSpace ℝ (Fin r)} (hz : z ≠ 0) :
    ‖z - circleRefPoint R_ref z‖ = |‖z‖ - R_ref| := by
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hzn : ‖z‖ ≠ 0 := hzn_pos.ne'
  have hsub : z - circleRefPoint R_ref z = ((‖z‖ - R_ref) / ‖z‖) • z := by
    rw [circleRefPoint_def, sub_div, div_self hzn, sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hzn_pos, div_mul_cancel₀ _ hzn]

private lemma norm_sub_sq_sub_circleRefPoint_sq {r : ℕ} {R_ref : ℝ} (hR : 0 < R_ref)
    {z w : EuclideanSpace ℝ (Fin r)} (hz : z ≠ 0) (hw : ‖w‖ = R_ref) :
    ‖z - w‖ ^ 2 - ‖z - circleRefPoint R_ref z‖ ^ 2 =
      (‖z‖ / R_ref) * ‖w - circleRefPoint R_ref z‖ ^ 2 := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hRn : R_ref ≠ 0 := hR.ne'
  have href_norm : ‖circleRefPoint R_ref z‖ = R_ref := norm_circleRefPoint hR hz
  have h1 : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * @inner ℝ _ _ z w + R_ref ^ 2 := by
    rw [norm_sub_sq_real, hw]
  have h2 : ‖z - circleRefPoint R_ref z‖ ^ 2 = ‖z‖ ^ 2 - 2 * ‖z‖ * R_ref + R_ref ^ 2 := by
    rw [norm_sub_circleRefPoint R_ref hz, sq_abs]
    ring
  have h3 : ‖w - circleRefPoint R_ref z‖ ^ 2 =
      2 * R_ref ^ 2 - 2 * (R_ref / ‖z‖) * @inner ℝ _ _ z w := by
    rw [norm_sub_sq_real, hw, href_norm, circleRefPoint_def, real_inner_smul_right,
      real_inner_comm]
    ring
  rw [h1, h2, h3]
  field_simp [hzn, hRn]
  ring

/-- Closest-point optimality: for `0 < R_ref` and `z ≠ 0`, `circleRefPoint R_ref z` minimizes the
Euclidean distance to `z` over all points `w` with `‖w‖ = R_ref`. -/
theorem circleRefPoint_dist_le {r : ℕ} {R_ref : ℝ} (hR : 0 < R_ref)
    {z w : EuclideanSpace ℝ (Fin r)} (hz : z ≠ 0) (hw : ‖w‖ = R_ref) :
    ‖z - circleRefPoint R_ref z‖ ≤ ‖z - w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_nonneg,
    norm_sub_sq_sub_circleRefPoint_sq hR hz hw]
  exact mul_nonneg (div_nonneg (norm_nonneg z) hR.le) (sq_nonneg _)

/-- Uniqueness of the closest point on the reference sphere: for `0 < R_ref`, `z ≠ 0`, and
`‖w‖ = R_ref`, `‖z - circleRefPoint R_ref z‖ = ‖z - w‖` holds if and only if
`w = circleRefPoint R_ref z`. -/
theorem circleRefPoint_dist_eq_iff {r : ℕ} {R_ref : ℝ} (hR : 0 < R_ref)
    {z w : EuclideanSpace ℝ (Fin r)} (hz : z ≠ 0) (hw : ‖w‖ = R_ref) :
    ‖z - circleRefPoint R_ref z‖ = ‖z - w‖ ↔ w = circleRefPoint R_ref z := by
  have hcoef : 0 < ‖z‖ / R_ref := div_pos (norm_pos_iff.mpr hz) hR
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), eq_comm, ← sub_eq_zero,
    norm_sub_sq_sub_circleRefPoint_sq hR hz hw, mul_eq_zero,
    or_iff_right hcoef.ne', sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Closed-form trajectory `((R_ref + (‖z₀‖ - R_ref) * exp (-k_gain * t)) / ‖z₀‖) • z₀` of the
latent ODE `ż = circlePropControl k_gain R_ref z` starting from `z₀`. -/
noncomputable def circlePropTrajectory {r : ℕ} (k_gain R_ref : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin r)) (t : ℝ) : EuclideanSpace ℝ (Fin r) :=
  ((R_ref + (‖z₀‖ - R_ref) * Real.exp (-k_gain * t)) / ‖z₀‖) • z₀

/-- Definitional expansion of `circlePropTrajectory`. -/
theorem circlePropTrajectory_def {r : ℕ} (k_gain R_ref : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin r)) (t : ℝ) :
    circlePropTrajectory k_gain R_ref z₀ t =
      ((R_ref + (‖z₀‖ - R_ref) * Real.exp (-k_gain * t)) / ‖z₀‖) • z₀ := rfl

private lemma circlePropRadius_pos {r : ℕ} {k_gain R_ref : ℝ}
    (hk : 0 < k_gain) (hR : 0 < R_ref) {z₀ : EuclideanSpace ℝ (Fin r)} (hz₀ : z₀ ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < R_ref + (‖z₀‖ - R_ref) * Real.exp (-k_gain * t) := by
  have hexp_pos : 0 < Real.exp (-k_gain * t) := Real.exp_pos _
  have hexp_le : Real.exp (-k_gain * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hconv : R_ref + (‖z₀‖ - R_ref) * Real.exp (-k_gain * t) =
      (1 - Real.exp (-k_gain * t)) * R_ref + Real.exp (-k_gain * t) * ‖z₀‖ := by ring
  rw [hconv]
  have h1 : 0 ≤ (1 - Real.exp (-k_gain * t)) * R_ref :=
    mul_nonneg (sub_nonneg.mpr hexp_le) hR.le
  have h2 : 0 < Real.exp (-k_gain * t) * ‖z₀‖ := mul_pos hexp_pos (norm_pos_iff.mpr hz₀)
  linarith

/-- Initial value `circlePropTrajectory k_gain R_ref z₀ 0 = z₀` for `z₀ ≠ 0`. -/
theorem circlePropTrajectory_zero {r : ℕ} (k_gain R_ref : ℝ)
    {z₀ : EuclideanSpace ℝ (Fin r)} (hz₀ : z₀ ≠ 0) :
    circlePropTrajectory k_gain R_ref z₀ 0 = z₀ := by
  have hzn : ‖z₀‖ ≠ 0 := norm_ne_zero_iff.mpr hz₀
  rw [circlePropTrajectory_def, mul_zero, Real.exp_zero, mul_one, add_sub_cancel,
    div_self hzn, one_smul]

/-- Exact radial evolution `‖circlePropTrajectory k_gain R_ref z₀ t‖ =
R_ref + (‖z₀‖ - R_ref) * exp (-k_gain * t)` for `0 < R_ref`, `0 < k_gain`, `z₀ ≠ 0`, and
`0 ≤ t`. -/
theorem norm_circlePropTrajectory {r : ℕ} {k_gain R_ref : ℝ}
    (hk : 0 < k_gain) (hR : 0 < R_ref) {z₀ : EuclideanSpace ℝ (Fin r)} (hz₀ : z₀ ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖circlePropTrajectory k_gain R_ref z₀ t‖ =
      R_ref + (‖z₀‖ - R_ref) * Real.exp (-k_gain * t) := by
  have hzn_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have hrad_pos : 0 < R_ref + (‖z₀‖ - R_ref) * Real.exp (-k_gain * t) :=
    circlePropRadius_pos hk hR hz₀ ht
  rw [circlePropTrajectory_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hrad_pos hzn_pos), div_mul_cancel₀ _ hzn_pos.ne']

/-- `circlePropTrajectory k_gain R_ref z₀` solves the autonomous proportional feedback ODE
`ż(t) = circlePropControl k_gain R_ref (z(t))` for all `t ≥ 0`. -/
theorem hasDerivAt_circlePropTrajectory {r : ℕ} {k_gain R_ref : ℝ}
    (hk : 0 < k_gain) (hR : 0 < R_ref) {z₀ : EuclideanSpace ℝ (Fin r)} (hz₀ : z₀ ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (circlePropTrajectory k_gain R_ref z₀)
      (circlePropControl k_gain R_ref (circlePropTrajectory k_gain R_ref z₀ t)) t := by
  have hzn_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have hrad_pos : 0 < R_ref + (‖z₀‖ - R_ref) * Real.exp (-k_gain * t) :=
    circlePropRadius_pos hk hR hz₀ ht
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-k_gain * s))
      (Real.exp (-k_gain * t) * (-k_gain)) t := by
    simpa using (((hasDerivAt_id t).const_mul (-k_gain)).exp)
  have hcoef : HasDerivAt
      (fun s : ℝ ↦ (R_ref + (‖z₀‖ - R_ref) * Real.exp (-k_gain * s)) / ‖z₀‖)
      (((‖z₀‖ - R_ref) * (Real.exp (-k_gain * t) * (-k_gain))) / ‖z₀‖) t := by
    simpa using ((hexp.const_mul (‖z₀‖ - R_ref)).const_add R_ref).div_const ‖z₀‖
  have htraj : HasDerivAt (circlePropTrajectory k_gain R_ref z₀)
      ((((‖z₀‖ - R_ref) * (Real.exp (-k_gain * t) * (-k_gain))) / ‖z₀‖) • z₀) t :=
    hcoef.smul_const z₀
  refine htraj.congr_deriv ?_
  have hnorm_t : ‖circlePropTrajectory k_gain R_ref z₀ t‖ =
      R_ref + (‖z₀‖ - R_ref) * Real.exp (-k_gain * t) :=
    norm_circlePropTrajectory hk hR hz₀ ht
  have href_t : circleRefPoint R_ref (circlePropTrajectory k_gain R_ref z₀ t) =
      (R_ref / ‖z₀‖) • z₀ := by
    rw [circleRefPoint_def, hnorm_t, circlePropTrajectory_def, smul_smul,
      div_mul_div_cancel₀ hrad_pos.ne']
  rw [circlePropControl_def, href_t, circlePropTrajectory_def, ← sub_smul, smul_smul]
  congr 1
  field_simp [hzn_pos.ne']
  ring

/-- Asymptotic convergence of `circlePropTrajectory k_gain R_ref z₀ t` to `circleRefPoint R_ref z₀`
as `t → ∞` when `0 < k_gain`. -/
theorem tendsto_circlePropTrajectory {r : ℕ} {k_gain : ℝ} (hk : 0 < k_gain) (R_ref : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin r)) :
    Filter.Tendsto (circlePropTrajectory k_gain R_ref z₀) Filter.atTop
      (nhds (circleRefPoint R_ref z₀)) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-k_gain * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
  have hcoef : Filter.Tendsto
      (fun t : ℝ ↦ (R_ref + (‖z₀‖ - R_ref) * Real.exp (-k_gain * t)) / ‖z₀‖)
      Filter.atTop (nhds (R_ref / ‖z₀‖)) := by
    simpa using ((hexp.const_mul (‖z₀‖ - R_ref)).const_add R_ref).div_const ‖z₀‖
  exact hcoef.smul_const z₀

/-- Asymptotic radial convergence `‖circlePropTrajectory k_gain R_ref z₀ t‖ → R_ref` as `t → ∞`
when `0 < R_ref`, `0 < k_gain`, and `z₀ ≠ 0`. -/
theorem tendsto_norm_circlePropTrajectory {r : ℕ} {k_gain R_ref : ℝ}
    (hk : 0 < k_gain) (hR : 0 < R_ref) {z₀ : EuclideanSpace ℝ (Fin r)} (hz₀ : z₀ ≠ 0) :
    Filter.Tendsto (fun t ↦ ‖circlePropTrajectory k_gain R_ref z₀ t‖) Filter.atTop
      (nhds R_ref) := by
  have hlim := (continuous_norm.tendsto _).comp (tendsto_circlePropTrajectory hk R_ref z₀)
  simpa only [Function.comp_def, norm_circleRefPoint hR hz₀] using hlim

end FeedbackControl

/-! ### 4. Concrete Non-Vacuity Witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete two-dimensional (`EuclideanSpace ℝ (Fin 2)`) non-vacuity witness for a
1-support-vector RBF-SVM decision function and `svmSparseLatentControl`: at `z = ![1, 0]` with
support vector `0`, `0 < d(z)`, `∇ d(z) ≠ 0`, `‖u_z(z)‖ = k_gain`, and `⟪∇ d(z), u_z(z)⟫ < 0`. -/
theorem rbf_svm_sparse_control_witness_fin_two :
    let z_sv : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let α : Fin 1 → ℝ := ![2]
    let ℓ : Fin 1 → ℝ := ![1]
    let d := svmDecision (1 / 2) z_sv α ℓ 0
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    0 < d z ∧
      gradient d z ≠ 0 ∧
      ‖svmSparseLatentControl d (1 / 10) z‖ = 1 / 10 ∧
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (gradient d z)
        (svmSparseLatentControl d (1 / 10) z) < 0 := by
  intro z_sv α ℓ d z
  have hz_ne : z ≠ 0 := by
    intro h0
    have h00 : z.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h0) 0
    norm_num [z] at h00
  have hd_pos : 0 < d z := by
    have hrbf : 0 < rbfKernel (1 / 2) z 0 := rbfKernel_pos (1 / 2) z 0
    simp only [d, svmDecision_def, Fin.sum_univ_one, α, ℓ, z_sv, Matrix.cons_val_fin_one,
      mul_one, add_zero]
    linarith
  have hgrad_eq : gradient d z = (-2 * rbfKernel (1 / 2) z 0) • z := by
    rw [gradient_svmDecision]
    simp only [Fin.sum_univ_one, α, ℓ, z_sv, Matrix.cons_val_fin_one, sub_zero]
    congr 1
    ring
  have hgrad_ne : gradient d z ≠ 0 := by
    rw [hgrad_eq]
    refine smul_ne_zero ?_ hz_ne
    linarith [rbfKernel_pos (1 / 2) z 0]
  refine ⟨hd_pos, hgrad_ne,
    norm_svmSparseLatentControl hd_pos hgrad_ne (by norm_num),
    inner_gradient_svmSparseLatentControl_neg hd_pos hgrad_ne (by norm_num)⟩

/-- Concrete two-dimensional (`EuclideanSpace ℝ (Fin 2)`) non-vacuity witness for `circleRefPoint`,
closest-point optimality, and `circlePropTrajectory` from `z₀ = ![3, 4]` (`‖z₀‖ = 5`) toward
`R_ref = 2`. -/
theorem circle_control_witness_fin_two :
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    ‖z₀‖ = 5 ∧
      ‖circleRefPoint 2 z₀‖ = 2 ∧
      ‖z₀ - circleRefPoint 2 z₀‖ = 3 ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 2 → ‖z₀ - circleRefPoint 2 z₀‖ ≤ ‖z₀ - w‖) ∧
      circlePropTrajectory 1 2 z₀ 0 = z₀ ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt (circlePropTrajectory 1 2 z₀)
          (circlePropControl 1 2 (circlePropTrajectory 1 2 z₀ t)) t) ∧
      Filter.Tendsto (fun t ↦ ‖circlePropTrajectory 1 2 z₀ t‖) Filter.atTop (nhds 2) := by
  intro z₀
  have hz_norm : ‖z₀‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin 2, ‖z₀.ofLp i‖ ^ 2) = 25 := by
      simp [z₀, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hsum, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hz_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hdist : ‖z₀ - circleRefPoint 2 z₀‖ = 3 := by
    rw [norm_sub_circleRefPoint 2 hz_ne, hz_norm]
    norm_num
  exact ⟨hz_norm, norm_circleRefPoint (by norm_num) hz_ne, hdist,
    fun w hw ↦ circleRefPoint_dist_le (by norm_num) hz_ne hw,
    circlePropTrajectory_zero 1 2 hz_ne,
    fun t ht ↦ hasDerivAt_circlePropTrajectory (by norm_num) (by norm_num) hz_ne ht,
    tendsto_norm_circlePropTrajectory (by norm_num) (by norm_num) hz_ne⟩

end Witnesses

end Papers.arxiv_2606_05618
