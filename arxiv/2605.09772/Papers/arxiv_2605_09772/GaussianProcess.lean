module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefano Tonini, Soroush Rastegarpour,
Hamid Reza Feyzmahdavian, Nicola Bastianello, Karl Henrik Johansson, "Safe Exploration for
Nonlinear Processes Using Online Gaussian Process Learning", arXiv:2605.09772 (v1),
https://arxiv.org/abs/2605.09772. Original paper copyright (c) 2026 the author(s), licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2605_09772/README.md.
-/

public import Papers.arxiv_2605_09772.Defs
public import PaperLib.Statistics.GaussianProcess.Defs
public import PaperLib.Statistics.GaussianProcess.Concentration
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import PaperLib.Statistics.Bayesian.OrdinaryKriging

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact

/-!
# Gaussian Process Posterior Calculus, Kernel Families, Schedules, and Lyapunov Systems

Formalization of the Gaussian process (GP) posterior regression identities, standard covariance
kernel families, GP-UCB confidence schedules, coverage calibration, and control-affine quadratic
Lyapunov calculus from Sections 2, 3, and 6.2 of S. Tonini, S. Rastegarpour,
H. R. Feyzmahdavian, N. Bastianello, and K. H. Johansson, *Safe Exploration for Nonlinear
Processes Using Online Gaussian Process Learning* (`arXiv:2605.09772v1`):

1. **GP posterior predictive calculus (`main.tex:128-148`,
   `\eqref{eq:gp_mean}`–`\eqref{eq:gp_var}`)**:
   symmetric kernels `IsSymmetricKernel`, symmetry and positive definiteness of the noisy Gram
   matrix $K(X, X) + \sigma_n^2 I_n$, joint $(n+1)$-dimensional observation-target Gaussian prior
   law (`gpJointObservation_hasLaw`), simple-kriging mean bridge, Schur-complement variance
   nonnegativity, and exact noiseless training-point interpolation.
2. **Standard covariance kernel families (`\label{sec:kernel-comparison}`, Table 1)**:
   feature (`featureKernel`), linear (`linearKernel`), inhomogeneous quadratic polynomial
   (`polyDeg2Kernel`), isotropic RBF (`rbfKernel`), Matérn-$3/2$ (`matern32Kernel`),
   Matérn-$5/2$ (`matern52Kernel`), and ARD-RBF (`ardRbfKernel`) kernels with symmetry, diagonal
   values, and positive semidefiniteness.
3. **GP-UCB confidence schedule, calibration, and exploration objective**:
   monotonicity and antotonicity of `gpUcbBeta`, anytime finite-sample RKHS confidence envelope
   (`prob_forall_abs_sub_gpPostMean_le_gpUcbBeta`), coverage calibration `calibratedStd`, and
   decision invariance of `explorationObjective`.
4. **Control-affine plant, quadratic Lyapunov chain rule, and box sets**:
   zero-residual plant reduction, nominal closed-loop matrix form, positive-definite zero
   characterizations, second-order Taylor expansion, directional and chain-rule derivatives
   (`hasDerivAt_quadLyapunov_line`, `hasDerivAt_quadLyapunov_comp`), and convexity and compactness
   of box constraint sets.
-/

namespace Papers.arxiv_2605_09772

open MeasureTheory
open scoped Matrix Real

public section

/-! ### Section 2.1: GP Posterior Predictive Mean, Variance, and Kernel Gram Matrices -/

section GPPosteriorCalculus

variable {X n : Type*}

/-- A real-valued kernel $k : X \to X \to \mathbb{R}$ is symmetric if $k(x, y) = k(y, x)$ for all
$x, y \in X$. -/
def IsSymmetricKernel (k : X → X → ℝ) : Prop :=
  ∀ x y, k x y = k y x

/-- Definitional expansion of `IsSymmetricKernel`. -/
theorem isSymmetricKernel_def (k : X → X → ℝ) :
    IsSymmetricKernel k = ∀ x y, k x y = k y x := by rfl

/-- Characterization of `IsSymmetricKernel`. -/
@[simp, grind =]
lemma isSymmetricKernel_iff {k : X → X → ℝ} :
    IsSymmetricKernel k ↔ ∀ x y, k x y = k y x := by rfl

/-- Symmetry of the kernel Gram matrix $K(X, X)$ for a symmetric kernel $k$. -/
theorem isSymm_gpKernelMatrix {k : X → X → ℝ} (hk : IsSymmetricKernel k) (x : n → X) :
    (gpKernelMatrix k x).IsSymm :=
  ProbabilityTheory.isSymm_gpGramMatrix hk x

/-- Symmetry of the noisy Gram matrix $K(X, X) + \sigma_n^2 I_n$ for a symmetric kernel $k$. -/
theorem isSymm_gpNoisyGram [DecidableEq n] {k : X → X → ℝ} (hk : IsSymmetricKernel k)
    (x : n → X) (σn : ℝ) :
    (gpNoisyGram k x σn).IsSymm := by
  rw [gpNoisyGram_def]
  exact ProbabilityTheory.isSymm_nuggetMatrix (isSymm_gpKernelMatrix hk x) (σn ^ 2)

/-- Strict positive definiteness of $K(X, X) + \sigma_n^2 I_n$ when $K(X, X)$ is positive
semidefinite and $\sigma_n \neq 0$. -/
theorem posDef_gpNoisyGram_of_posSemidef [DecidableEq n] {k : X → X → ℝ} {x : n → X}
    (hK : (gpKernelMatrix k x).PosSemidef) {σn : ℝ} (hσ : σn ≠ 0) :
    (gpNoisyGram k x σn).PosDef := by
  rw [gpNoisyGram_def]
  exact ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef hK (sq_pos_of_ne_zero hσ)

/-- Strict positive definiteness of $K(X, X) + \sigma_n^2 I_n$ when $K(X, X)$ is positive
definite. -/
theorem posDef_gpNoisyGram_of_posDef [DecidableEq n] {k : X → X → ℝ} {x : n → X}
    (hK : (gpKernelMatrix k x).PosDef) (σn : ℝ) :
    (gpNoisyGram k x σn).PosDef := by
  rw [gpNoisyGram_def]
  exact ProbabilityTheory.posDef_nuggetMatrix_of_posDef hK (sq_nonneg σn)

/-- Joint $(n + 1)$-dimensional Gaussian marginal law of noisy training observations
$y = f(X) + \eta$ and target evaluation $f(x_\ast)$ for $f \sim \mathcal{GP}(m, k)$ under
independent isotropic noise $\eta \sim \mathcal{N}(0, \sigma_n^2 I_n)$. -/
theorem gpJointObservation_hasLaw {Ω : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {P : Measure Ω} {f : X → Ω → ℝ} {m : X → ℝ} {k : X → X → ℝ} {x : n → X}
    {xStar : X} {η : n → Ω → ℝ} {σn : ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f m k P)
    (hη : ProbabilityTheory.HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ η i ω)
      (ProbabilityTheory.multivariateGaussian 0 (σn ^ 2 • (1 : Matrix n n ℝ))) P)
    (hindep : ProbabilityTheory.IndepFun
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ f (x i) ω) (fun _ : Fin 1 ↦ f xStar ω)))
      (fun ω ↦ WithLp.toLp 2 fun i ↦ η i ω) P) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ f (x i) ω + η i ω) (fun _ : Fin 1 ↦ f xStar ω)))
      (ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (Sum.elim (fun i ↦ m (x i)) (fun _ : Fin 1 ↦ m xStar)))
        (Matrix.fromBlocks (gpNoisyGram k x σn)
          (Matrix.replicateCol (Fin 1) (gpCrossCov k x xStar))
          (Matrix.replicateRow (Fin 1) (gpCrossCov k x xStar))
          (Matrix.of fun _ _ : Fin 1 ↦ k xStar xStar))) P := by
  rw [gpNoisyGram_def]
  exact ProbabilityTheory.gpJointObservation_hasLaw hf hη hindep

section FintypeGPTheorems

variable [Fintype n] [DecidableEq n]

/-- When $y_i = m(x_i)$ for all $i$, the GP posterior predictive mean equals $m(x_\ast)$. -/
theorem gpPosteriorMean_prior_obs (m : X → ℝ) (k : X → X → ℝ) (x : n → X) (σn : ℝ) (xStar : X) :
    gpPosteriorMean m k x (fun i ↦ m (x i)) σn xStar = m xStar := by
  simp [ProbabilityTheory.gpPosteriorMean_apply]

/-- For symmetric $k$ and constant prior mean $m(x) = \mu_0$, `gpPosteriorMean` coincides with
`ProbabilityTheory.simpleKrigingMean`. -/
theorem gpPosteriorMean_const_eq_simpleKrigingMean {k : X → X → ℝ} (hk : IsSymmetricKernel k)
    (x : n → X) (y : n → ℝ) (μ₀ σn : ℝ) (xStar : X) :
    gpPosteriorMean (fun _ ↦ μ₀) k x y σn xStar =
      ProbabilityTheory.simpleKrigingMean (gpNoisyGram k x σn) (gpCrossCov k x xStar) y μ₀ := by
  have hsymm : ((gpNoisyGram k x σn)⁻¹)ᵀ = (gpNoisyGram k x σn)⁻¹ :=
    (isSymm_gpNoisyGram hk x σn).inv.eq
  have hsub : (y - fun _ : n ↦ μ₀) = y - μ₀ • (fun _ : n ↦ (1 : ℝ)) := by ext i; simp
  simp only [ProbabilityTheory.gpPosteriorMean_apply, ProbabilityTheory.simpleKrigingMean_def,
    gpNoisyGram_def, hsub]
  congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← gpNoisyGram_def, hsymm,
    dotProduct_comm]

/-- Posterior predictive variance contraction $\sigma^2(x_\ast) \le k(x_\ast, x_\ast)$ when the
noisy Gram matrix is positive semidefinite. -/
theorem gpPosteriorVar_le_self {k : X → X → ℝ} {x : n → X} {σn : ℝ}
    (hG : (gpNoisyGram k x σn).PosSemidef) (xStar : X) :
    gpPosteriorVar k x σn xStar ≤ k xStar xStar := by
  simp only [ProbabilityTheory.gpPosteriorVar_apply, ProbabilityTheory.gpPosteriorCov_apply]
  have hnn : 0 ≤ gpCrossCov k x xStar ⬝ᵥ ((gpNoisyGram k x σn)⁻¹ *ᵥ gpCrossCov k x xStar) := by
    simpa [gpNoisyGram_def] using hG.inv.dotProduct_mulVec_nonneg (gpCrossCov k x xStar)
  rw [gpNoisyGram_def] at hnn
  linarith

/-- Nonnegativity of `gpPosteriorVar` for any covariance kernel $k$ and $\sigma_n \neq 0$. -/
theorem gpPosteriorVar_nonneg {k : X → X → ℝ} (hk : ProbabilityTheory.IsCovarianceKernel k)
    (x : n → X) {σn : ℝ} (hσ : σn ≠ 0) (xStar : X) :
    0 ≤ gpPosteriorVar k x σn xStar :=
  ProbabilityTheory.gpPosteriorVar_nonneg hk x hσ xStar

/-- Schur-complement nonnegativity of the GP posterior predictive variance $0 \le \sigma^2(x_\ast)$
from positive definiteness of $\Psi = K(X, X) + \sigma_n^2 I_n$ and positive semidefiniteness of
the bordered $(n + 1) \times (n + 1)$ covariance matrix. -/
theorem gpPosteriorVar_nonneg_of_fromBlocks_posSemidef {k : X → X → ℝ} {x : n → X} {σn : ℝ}
    (hG : (gpNoisyGram k x σn).PosDef) {xStar : X}
    (hblock : (Matrix.fromBlocks (gpNoisyGram k x σn)
      (Matrix.of fun i (_ : Fin 1) ↦ gpCrossCov k x xStar i)
      (Matrix.of fun (_ : Fin 1) j ↦ gpCrossCov k x xStar j)
      (Matrix.of fun _ _ : Fin 1 ↦ k xStar xStar)).PosSemidef) :
    0 ≤ gpPosteriorVar k x σn xStar := by
  rw [gpNoisyGram_def] at hG hblock
  simp only [ProbabilityTheory.gpPosteriorVar_apply, ProbabilityTheory.gpPosteriorCov_apply]
  exact ProbabilityTheory.schurComplement_nonneg_of_fromBlocks_posSemidef hG hblock

/-- Identity $\sigma(x_\ast)^2 = \sigma^2(x_\ast)$ under the bordered Schur-complement hypotheses.
-/
theorem sq_gpPosteriorStd_of_fromBlocks_posSemidef {k : X → X → ℝ} {x : n → X} {σn : ℝ}
    (hG : (gpNoisyGram k x σn).PosDef) {xStar : X}
    (hblock : (Matrix.fromBlocks (gpNoisyGram k x σn)
      (Matrix.of fun i (_ : Fin 1) ↦ gpCrossCov k x xStar i)
      (Matrix.of fun (_ : Fin 1) j ↦ gpCrossCov k x xStar j)
      (Matrix.of fun _ _ : Fin 1 ↦ k xStar xStar)).PosSemidef) :
    (gpPosteriorStd k x σn xStar) ^ 2 = gpPosteriorVar k x σn xStar :=
  ProbabilityTheory.sq_gpPosteriorStd (gpPosteriorVar_nonneg_of_fromBlocks_posSemidef hG hblock)

/-- Exact noiseless GP posterior mean interpolation $\mu(x_i) = y_i$ at $\sigma_n = 0$ when
$K(X, X)$ is positive definite. -/
theorem gpPosteriorMean_apply_zero_noise (m : X → ℝ) {k : X → X → ℝ} {x : n → X}
    (hK : (gpKernelMatrix k x).PosDef) (y : n → ℝ) (i : n) :
    gpPosteriorMean m k x y 0 (x i) = y i :=
  ProbabilityTheory.gpPosteriorMean_eval_of_posDef m hK y i

/-- Exact vanishing of noiseless GP posterior variance $\sigma^2(x_i) = 0$ at $\sigma_n = 0$ when
$K(X, X)$ is positive definite. -/
theorem gpPosteriorVar_apply_zero_noise {k : X → X → ℝ} {x : n → X}
    (hK : (gpKernelMatrix k x).PosDef) (i : n) :
    gpPosteriorVar k x 0 (x i) = 0 :=
  ProbabilityTheory.gpPosteriorVar_eval_of_posDef hK i

/-- Exact vanishing of noiseless GP posterior standard deviation $\sigma(x_i) = 0$ at
$\sigma_n = 0$ when $K(X, X)$ is positive definite. -/
theorem gpPosteriorStd_apply_zero_noise {k : X → X → ℝ} {x : n → X}
    (hK : (gpKernelMatrix k x).PosDef) (i : n) :
    gpPosteriorStd k x 0 (x i) = 0 := by
  have h0 : ProbabilityTheory.gpPosteriorVar k x 0 (x i) = 0 :=
    gpPosteriorVar_apply_zero_noise hK i
  simp only [ProbabilityTheory.gpPosteriorStd_apply, h0, Real.sqrt_zero]

end FintypeGPTheorems

end GPPosteriorCalculus

/-! ### Section 6.2: Standard Covariance Kernel Families -/

section KernelFamilies

variable {X n p ι : Type*}

/-- Finite-dimensional feature-map inner-product kernel
$k_\varphi(x, y) = \varphi(x)^\top \varphi(y)$. -/
def featureKernel [Fintype p] (φ : X → (p → ℝ)) (x y : X) : ℝ :=
  φ x ⬝ᵥ φ y

/-- Definitional expansion of `featureKernel`. -/
theorem featureKernel_def [Fintype p] (φ : X → (p → ℝ)) (x y : X) :
    featureKernel φ x y = φ x ⬝ᵥ φ y := by rfl

/-- Symmetry of `featureKernel`. -/
theorem isSymmetricKernel_featureKernel [Fintype p] (φ : X → (p → ℝ)) :
    IsSymmetricKernel (featureKernel φ) := fun x y ↦ dotProduct_comm (φ x) (φ y)

/-- Positive semidefiniteness of the Gram matrix of `featureKernel`. -/
theorem posSemidef_gpKernelMatrix_featureKernel [Fintype p] [Finite n]
    (φ : X → (p → ℝ)) (x : n → X) :
    (gpKernelMatrix (featureKernel φ) x).PosSemidef := by
  let Φ : Matrix p n ℝ := Matrix.of fun l i ↦ φ (x i) l
  have hΦ : gpKernelMatrix (featureKernel φ) x = Φᴴ * Φ := by
    ext i j
    simp [ProbabilityTheory.gpGramMatrix_apply, featureKernel_def, Φ, Matrix.mul_apply, dotProduct]
  rw [hΦ]
  exact Matrix.posSemidef_conjTranspose_mul_self Φ

/-- Linear inner-product kernel $k_{\mathrm{lin}}(x, y) = x^\top y$ on $\mathbb{R}^\iota$. -/
def linearKernel [Fintype ι] (x y : ι → ℝ) : ℝ :=
  x ⬝ᵥ y

/-- Definitional expansion of `linearKernel`. -/
theorem linearKernel_def [Fintype ι] (x y : ι → ℝ) :
    linearKernel x y = x ⬝ᵥ y := by rfl

/-- The linear kernel coincides with `featureKernel id`. -/
theorem linearKernel_eq_featureKernel [Fintype ι] :
    (linearKernel : (ι → ℝ) → (ι → ℝ) → ℝ) = featureKernel id := by rfl

/-- Symmetry of `linearKernel`. -/
theorem isSymmetricKernel_linearKernel [Fintype ι] :
    IsSymmetricKernel (linearKernel : (ι → ℝ) → (ι → ℝ) → ℝ) :=
  isSymmetricKernel_featureKernel id

/-- Positive semidefiniteness of the Gram matrix of `linearKernel`. -/
theorem posSemidef_gpKernelMatrix_linearKernel [Fintype ι] [Finite n] (x : n → (ι → ℝ)) :
    (gpKernelMatrix linearKernel x).PosSemidef :=
  posSemidef_gpKernelMatrix_featureKernel id x

/-- Quadratic polynomial kernel $k_{\mathrm{poly}, 2}(x, y) = (x^\top y + c)^2$ with
inhomogeneity parameter $c \in \mathbb{R}$. -/
def polyDeg2Kernel [Fintype ι] (c : ℝ) (x y : ι → ℝ) : ℝ :=
  (x ⬝ᵥ y + c) ^ 2

/-- Definitional expansion of `polyDeg2Kernel`. -/
theorem polyDeg2Kernel_def [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    polyDeg2Kernel c x y = (x ⬝ᵥ y + c) ^ 2 := by rfl

/-- Symmetry of `polyDeg2Kernel`. -/
theorem isSymmetricKernel_polyDeg2Kernel [Fintype ι] (c : ℝ) :
    IsSymmetricKernel (polyDeg2Kernel c : (ι → ℝ) → (ι → ℝ) → ℝ) := fun x y ↦ by
  simp [polyDeg2Kernel_def, dotProduct_comm]

private noncomputable def polyDeg2Feature (c : ℝ) (x : ι → ℝ) : (ι × ι) ⊕ ι ⊕ Unit → ℝ
  | Sum.inl p => x p.1 * x p.2
  | Sum.inr (Sum.inl i) => √(2 * c) * x i
  | Sum.inr (Sum.inr ()) => c

private lemma polyDeg2Kernel_eq_featureKernel [Fintype ι] {c : ℝ} (hc : 0 ≤ c) :
    (polyDeg2Kernel c : (ι → ℝ) → (ι → ℝ) → ℝ) = featureKernel (polyDeg2Feature c) := by
  ext x y
  have hsqrt : √(2 * c) * √(2 * c) = 2 * c := Real.mul_self_sqrt (by positivity)
  have hquad : (∑ p : ι × ι, (x p.1 * x p.2) * (y p.1 * y p.2)) = (x ⬝ᵥ y) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin : (∑ i : ι, (√(2 * c) * x i) * (√(2 * c) * y i)) = 2 * c * (x ⬝ᵥ y) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc (√(2 * c) * x i) * (√(2 * c) * y i) = (√(2 * c) * √(2 * c)) * (x i * y i) := by ring
      _ = 2 * c * (x i * y i) := by rw [hsqrt]
  change (x ⬝ᵥ y + c) ^ 2 = ∑ a, polyDeg2Feature c x a * polyDeg2Feature c y a
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [polyDeg2Feature, Finset.univ_unique, Finset.sum_singleton]
  rw [hquad, hlin]
  ring

/-- Positive semidefiniteness of the Gram matrix of `polyDeg2Kernel c` for $c \ge 0$. -/
theorem posSemidef_gpKernelMatrix_polyDeg2Kernel [Fintype ι] [Finite n] {c : ℝ} (hc : 0 ≤ c)
    (x : n → (ι → ℝ)) :
    (gpKernelMatrix (polyDeg2Kernel c) x).PosSemidef := by
  rw [polyDeg2Kernel_eq_featureKernel hc]
  exact posSemidef_gpKernelMatrix_featureKernel (polyDeg2Feature c) x

private lemma sub_dotProduct_sub_comm [Fintype ι] (x y : ι → ℝ) :
    (x - y) ⬝ᵥ (x - y) = (y - x) ⬝ᵥ (y - x) := by
  rw [show x - y = -(y - x) from (neg_sub y x).symm, neg_dotProduct_neg]

private lemma euclidean_norm_sq_toLp [Fintype ι] (x y : ι → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι) - WithLp.toLp 2 y‖ ^ 2 = (x - y) ⬝ᵥ (x - y) := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma euclidean_norm_toLp [Fintype ι] (x y : ι → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι) - WithLp.toLp 2 y‖ = √((x - y) ⬝ᵥ (x - y)) := by
  rw [← euclidean_norm_sq_toLp, Real.sqrt_sq (norm_nonneg _)]

/-- Squared-exponential radial basis function (RBF) kernel
$k_{\mathrm{RBF}}(x, y) = \sigma_f^2 \exp\bigl(-\|x - y\|_2^2 / (2 \ell^2)\bigr)$. -/
noncomputable def rbfKernel [Fintype ι] (σf l : ℝ) (x y : ι → ℝ) : ℝ :=
  σf ^ 2 * Real.exp (-((x - y) ⬝ᵥ (x - y)) / (2 * l ^ 2))

/-- Definitional expansion of `rbfKernel`. -/
theorem rbfKernel_def [Fintype ι] (σf l : ℝ) (x y : ι → ℝ) :
    rbfKernel σf l x y = σf ^ 2 * Real.exp (-((x - y) ⬝ᵥ (x - y)) / (2 * l ^ 2)) := by rfl

/-- Symmetry of `rbfKernel`. -/
theorem isSymmetricKernel_rbfKernel [Fintype ι] (σf l : ℝ) :
    IsSymmetricKernel (rbfKernel σf l : (ι → ℝ) → (ι → ℝ) → ℝ) := fun x y ↦ by
  simp only [rbfKernel_def, sub_dotProduct_sub_comm x y]

/-- Diagonal evaluation $k_{\mathrm{RBF}}(x, x) = \sigma_f^2$. -/
@[simp, grind =]
lemma rbfKernel_self [Fintype ι] (σf l : ℝ) (x : ι → ℝ) :
    rbfKernel σf l x x = σf ^ 2 := by simp [rbfKernel_def]

/-- Positive semidefiniteness of `rbfKernel σf l` on $\mathbb{R}^\iota$. -/
theorem posSemidef_rbfKernel [Fintype ι] (σf l : ℝ) :
    Matrix.PosSemidef (rbfKernel σf l : (ι → ℝ) → (ι → ℝ) → ℝ) := by
  let emb : (ι → ℝ) → EuclideanSpace ℝ ι := fun x ↦ WithLp.toLp 2 x
  have hbase := (ProbabilityTheory.posSemidef_rbfKernel (V := EuclideanSpace ℝ ι)
    (c := 1 / (2 * l ^ 2)) (by positivity)).submatrix emb
  have heq : (rbfKernel σf l : (ι → ℝ) → (ι → ℝ) → ℝ) = fun x y ↦
      σf ^ 2 * ProbabilityTheory.rbfKernel (V := EuclideanSpace ℝ ι)
        (1 / (2 * l ^ 2)) (emb x) (emb y) := by
    ext x y
    simp only [rbfKernel_def, ProbabilityTheory.rbfKernel_def, emb, euclidean_norm_sq_toLp]
    congr 2; ring
  rw [heq]; exact hbase.smul (sq_nonneg σf)

/-- Isotropic Matérn-$3/2$ covariance kernel
$k_{3/2}(x, y) = \sigma_f^2 \bigl(1 + \frac{\sqrt{3}\,\|x - y\|_2}{\ell}\bigr)
\exp\bigl(-\frac{\sqrt{3}\,\|x - y\|_2}{\ell}\bigr)$. -/
noncomputable def matern32Kernel [Fintype ι] (σf l : ℝ) (x y : ι → ℝ) : ℝ :=
  σf ^ 2 * (1 + √3 * √((x - y) ⬝ᵥ (x - y)) / l) *
    Real.exp (-√3 * √((x - y) ⬝ᵥ (x - y)) / l)

/-- Definitional expansion of `matern32Kernel`. -/
theorem matern32Kernel_def [Fintype ι] (σf l : ℝ) (x y : ι → ℝ) :
    matern32Kernel σf l x y =
      σf ^ 2 * (1 + √3 * √((x - y) ⬝ᵥ (x - y)) / l) *
        Real.exp (-√3 * √((x - y) ⬝ᵥ (x - y)) / l) := by rfl

/-- Symmetry of `matern32Kernel`. -/
theorem isSymmetricKernel_matern32Kernel [Fintype ι] (σf l : ℝ) :
    IsSymmetricKernel (matern32Kernel σf l : (ι → ℝ) → (ι → ℝ) → ℝ) := fun x y ↦ by
  simp only [matern32Kernel_def, sub_dotProduct_sub_comm x y]

/-- Diagonal evaluation $k_{3/2}(x, x) = \sigma_f^2$. -/
@[simp, grind =]
lemma matern32Kernel_self [Fintype ι] (σf l : ℝ) (x : ι → ℝ) :
    matern32Kernel σf l x x = σf ^ 2 := by simp [matern32Kernel_def]

/-- Positive semidefiniteness of `matern32Kernel σf l` for $0 < \ell$. -/
theorem posSemidef_matern32Kernel [Fintype ι] (σf : ℝ) {l : ℝ} (hl : 0 < l) :
    Matrix.PosSemidef (matern32Kernel σf l : (ι → ℝ) → (ι → ℝ) → ℝ) := by
  let emb : (ι → ℝ) → EuclideanSpace ℝ ι := fun x ↦ WithLp.toLp 2 x
  have hbase := (RadialBasis.posSemidef_maternC2Kernel (V := EuclideanSpace ℝ ι)
    (c := √3 / l) (by positivity)).submatrix emb
  have heq : (matern32Kernel σf l : (ι → ℝ) → (ι → ℝ) → ℝ) = fun x y ↦
      σf ^ 2 * RadialBasis.maternC2Kernel (E := EuclideanSpace ℝ ι)
        (√3 / l) (emb x) (emb y) := by
    ext x y
    simp only [matern32Kernel_def, RadialBasis.maternC2Kernel_def, RadialBasis.maternC2Profile_def,
      emb, euclidean_norm_toLp]
    rw [← mul_assoc]; congr 1
    · congr 1; ring
    · congr 1; ring
  rw [heq]; exact hbase.smul (sq_nonneg σf)

/-- Isotropic Matérn-$5/2$ covariance kernel
$k_{5/2}(x, y) = \sigma_f^2 \bigl(1 + \frac{\sqrt{5}\,\|x - y\|_2}{\ell} +
\frac{5 \|x - y\|_2^2}{3 \ell^2}\bigr) \exp\bigl(-\frac{\sqrt{5}\,\|x - y\|_2}{\ell}\bigr)$. -/
noncomputable def matern52Kernel [Fintype ι] (σf l : ℝ) (x y : ι → ℝ) : ℝ :=
  σf ^ 2 * (1 + √5 * √((x - y) ⬝ᵥ (x - y)) / l + 5 * ((x - y) ⬝ᵥ (x - y)) / (3 * l ^ 2)) *
    Real.exp (-√5 * √((x - y) ⬝ᵥ (x - y)) / l)

/-- Definitional expansion of `matern52Kernel`. -/
theorem matern52Kernel_def [Fintype ι] (σf l : ℝ) (x y : ι → ℝ) :
    matern52Kernel σf l x y =
      σf ^ 2 * (1 + √5 * √((x - y) ⬝ᵥ (x - y)) / l +
        5 * ((x - y) ⬝ᵥ (x - y)) / (3 * l ^ 2)) *
        Real.exp (-√5 * √((x - y) ⬝ᵥ (x - y)) / l) := by rfl

/-- Symmetry of `matern52Kernel`. -/
theorem isSymmetricKernel_matern52Kernel [Fintype ι] (σf l : ℝ) :
    IsSymmetricKernel (matern52Kernel σf l : (ι → ℝ) → (ι → ℝ) → ℝ) := fun x y ↦ by
  simp only [matern52Kernel_def, sub_dotProduct_sub_comm x y]

/-- Diagonal evaluation $k_{5/2}(x, x) = \sigma_f^2$. -/
@[simp, grind =]
lemma matern52Kernel_self [Fintype ι] (σf l : ℝ) (x : ι → ℝ) :
    matern52Kernel σf l x x = σf ^ 2 := by simp [matern52Kernel_def]

/-- Automatic relevance determination (ARD) squared-exponential RBF kernel
$k_{\mathrm{ARD}}(x, y) = \sigma_f^2 \exp\bigl(-\frac{1}{2} \sum_i (x_i - y_i)^2 / \ell_i^2\bigr)$.
-/
noncomputable def ardRbfKernel [Fintype ι] (σf : ℝ) (l : ι → ℝ) (x y : ι → ℝ) : ℝ :=
  σf ^ 2 * Real.exp (-(∑ i, (x i - y i) ^ 2 / l i ^ 2) / 2)

/-- Definitional expansion of `ardRbfKernel`. -/
theorem ardRbfKernel_def [Fintype ι] (σf : ℝ) (l : ι → ℝ) (x y : ι → ℝ) :
    ardRbfKernel σf l x y = σf ^ 2 * Real.exp (-(∑ i, (x i - y i) ^ 2 / l i ^ 2) / 2) := by rfl

/-- Symmetry of `ardRbfKernel`. -/
theorem isSymmetricKernel_ardRbfKernel [Fintype ι] (σf : ℝ) (l : ι → ℝ) :
    IsSymmetricKernel (ardRbfKernel σf l) := fun x y ↦ by
  have hsum : (∑ i, (x i - y i) ^ 2 / l i ^ 2) = ∑ i, (y i - x i) ^ 2 / l i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [sub_sq_comm]
  simp only [ardRbfKernel_def, hsum]

/-- Diagonal evaluation $k_{\mathrm{ARD}}(x, x) = \sigma_f^2$. -/
@[simp, grind =]
lemma ardRbfKernel_self [Fintype ι] (σf : ℝ) (l : ι → ℝ) (x : ι → ℝ) :
    ardRbfKernel σf l x x = σf ^ 2 := by simp [ardRbfKernel_def]

/-- Positive semidefiniteness of `ardRbfKernel σf l` on $\mathbb{R}^\iota$. -/
theorem posSemidef_ardRbfKernel [Fintype ι] (σf : ℝ) (l : ι → ℝ) :
    Matrix.PosSemidef (ardRbfKernel σf l) := by
  let scale : (ι → ℝ) → EuclideanSpace ℝ ι := fun x ↦ WithLp.toLp 2 fun i ↦ x i / l i
  have hbase := (ProbabilityTheory.posSemidef_rbfKernel (V := EuclideanSpace ℝ ι)
    (c := 1 / 2) (by positivity)).submatrix scale
  have heq : ardRbfKernel σf l = fun x y ↦
      σf ^ 2 * ProbabilityTheory.rbfKernel (V := EuclideanSpace ℝ ι)
        (1 / 2) (scale x) (scale y) := by
    ext x y
    have hnorm : ‖scale x - scale y‖ ^ 2 = ∑ i, (x i - y i) ^ 2 / l i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [scale, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [div_sub_div_same, div_pow]
    simp only [ardRbfKernel_def, ProbabilityTheory.rbfKernel_def, hnorm]
    congr 2; ring
  rw [heq]; exact hbase.smul (sq_nonneg σf)

end KernelFamilies

/-! ### Section 2.3: GP-UCB Confidence Schedule, Coverage Calibration, and Exploration Objective -/

section ConfidenceAndCalibration

/-- Nonnegativity of `gpUcbBeta` for $\sigma_n \ge 0$ and $B \ge 0$. -/
theorem gpUcbBeta_nonneg {σn B : ℝ} (hσ : 0 ≤ σn) (hB : 0 ≤ B) (γ δ : ℝ) :
    0 ≤ gpUcbBeta σn γ δ B := by rw [gpUcbBeta_def]; positivity

/-- Strict positivity of `gpUcbBeta` for $\sigma_n \ge 0$ and $B > 0$. -/
theorem gpUcbBeta_pos {σn B : ℝ} (hσ : 0 ≤ σn) (hB : 0 < B) (γ δ : ℝ) :
    0 < gpUcbBeta σn γ δ B := by rw [gpUcbBeta_def]; positivity

/-- Monotonicity of `gpUcbBeta` in the maximum information gain bound $\gamma$ for
$\sigma_n \ge 0$. -/
theorem gpUcbBeta_mono_gamma {σn γ₁ γ₂ : ℝ} (hσ : 0 ≤ σn) (hγ : γ₁ ≤ γ₂) (δ B : ℝ) :
    gpUcbBeta σn γ₁ δ B ≤ gpUcbBeta σn γ₂ δ B := by rw [gpUcbBeta_def, gpUcbBeta_def]; gcongr

/-- Monotonicity of `gpUcbBeta` in the RKHS norm bound $B$. -/
theorem gpUcbBeta_mono_B (σn γ δ : ℝ) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    gpUcbBeta σn γ δ B₁ ≤ gpUcbBeta σn γ δ B₂ := by rw [gpUcbBeta_def, gpUcbBeta_def]; linarith

/-- Antotonicity of `gpUcbBeta` in the failure probability $\delta$ for $\sigma_n \ge 0$ and
$0 < \delta_1 \le \delta_2$. -/
theorem gpUcbBeta_anti_delta {σn δ₁ δ₂ : ℝ} (hσ : 0 ≤ σn) (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂)
    (γ B : ℝ) :
    gpUcbBeta σn γ δ₂ B ≤ gpUcbBeta σn γ δ₁ B := by
  rw [gpUcbBeta_def, gpUcbBeta_def]
  have hlog : Real.log (1 / δ₂) ≤ Real.log (1 / δ₁) :=
    Real.log_le_log (one_div_pos.mpr (hδ₁.trans_le hδ)) (one_div_le_one_div_of_le hδ₁ hδ)
  have hsqrt : √(2 * (γ + 1 + Real.log (1 / δ₂))) ≤ √(2 * (γ + 1 + Real.log (1 / δ₁))) :=
    Real.sqrt_le_sqrt (by linarith)
  nlinarith

/-- Finite-sample anytime GP-UCB RKHS confidence envelope: for $f \in \mathcal{H}_k$ with
$\|f\|_{\mathcal{H}_k} \le B$, noise scale $\sigma \ge 1$, conditionally $R$-sub-Gaussian noise
$\varepsilon_n$, and risk $\delta \in (0, 1)$, the zero-prior GP posterior satisfies
$|f(z) - \mu_n(z)| \le \beta_n \sigma_n(z)$ uniformly for all $n \in \mathbb{N}$ and $z \in X$
with probability at least $1 - \delta$, where $\beta_n = \mathrm{gpUcbBeta}(R, \gamma_n, \delta,
B)$.
-/
theorem prob_forall_abs_sub_gpPostMean_le_gpUcbBeta {Ω X H : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {C : ℝ} (hC : ∀ z, k z z ≤ C)
    {f : H} {B σ R : ℝ} (hf : ‖f‖ ≤ B) (hσ : 1 ≤ σ) (hR : 0 ≤ R)
    {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ} (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω)
    (hk_meas : ∀ i j, Measurable[ℱ (max i j)] (fun ω ↦ k (x i ω) (x j ω)))
    (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
    (hsubG : ∀ n, ProbabilityTheory.HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPosteriorMean (fun _ ↦ 0) k (fun i : Fin n ↦ x i ω)
          (fun i : Fin n ↦ y i ω) σ z| ≤
        gpUcbBeta R (ProbabilityTheory.gpMaxInfoGain k σ n) δ B *
          gpPosteriorStd k (fun i : Fin n ↦ x i ω) σ z} := by
  have h := ProbabilityTheory.measureReal_forall_abs_sub_gpPostMean_le_of_one_le_sigma
    hker hC hf hσ hR hy hk_meas hε_meas hsubG hδ
  have hk_symm : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1.isHermitian.apply b a
  have hev :
      {ω | ∀ (n : ℕ) (z : X),
        |f z - ProbabilityTheory.gpPostMean k σ (fun i : Fin n ↦ x i ω)
            (fun i : Fin n ↦ y i ω) z| ≤
          (B + R * Real.sqrt
            (2 * (ProbabilityTheory.gpMaxInfoGain k σ n + 1 + Real.log (1 / δ)))) *
            ProbabilityTheory.gpPostStd k σ (fun i : Fin n ↦ x i ω) z} =
      {ω | ∀ (n : ℕ) (z : X),
        |f z - gpPosteriorMean (fun _ ↦ 0) k (fun i : Fin n ↦ x i ω)
            (fun i : Fin n ↦ y i ω) σ z| ≤
          gpUcbBeta R (ProbabilityTheory.gpMaxInfoGain k σ n) δ B *
            gpPosteriorStd k (fun i : Fin n ↦ x i ω) σ z} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    refine forall₂_congr fun n z ↦ ?_
    have hvec : (fun i : Fin n ↦ k z (x i ω)) = fun i : Fin n ↦ k (x i ω) z :=
      funext fun i ↦ hk_symm z (x i ω)
    have hmean : ProbabilityTheory.gpPostMean k σ (fun i : Fin n ↦ x i ω)
        (fun i : Fin n ↦ y i ω) z =
        gpPosteriorMean (fun _ ↦ 0) k (fun i : Fin n ↦ x i ω)
          (fun i : Fin n ↦ y i ω) σ z := by
      have hy0 : ((fun i : Fin n ↦ y i ω) - fun _ ↦ (0 : ℝ)) = fun i : Fin n ↦ y i ω := by
        ext i; simp
      simp only [ProbabilityTheory.gpPostMean_def, ProbabilityTheory.gpPosteriorMean_apply,
        RKHS.kernelVec_def, ProbabilityTheory.gpCrossCov_def, RKHS.gramMatrix_def,
        ProbabilityTheory.gpGramMatrix_def, zero_add, hy0, hvec]
    have hbeta : B + R * Real.sqrt
        (2 * (ProbabilityTheory.gpMaxInfoGain k σ n + 1 + Real.log (1 / δ))) =
        gpUcbBeta R (ProbabilityTheory.gpMaxInfoGain k σ n) δ B := by
      rw [gpUcbBeta_def, add_comm]
    have hstd : ProbabilityTheory.gpPostStd k σ (fun i : Fin n ↦ x i ω) z =
        gpPosteriorStd k (fun i : Fin n ↦ x i ω) σ z := by
      simp only [ProbabilityTheory.gpPostStd_def, ProbabilityTheory.gpPostVar_def,
        ProbabilityTheory.gpPosteriorStd_apply, ProbabilityTheory.gpPosteriorVar_apply,
        ProbabilityTheory.gpPosteriorCov_apply, RKHS.kernelVec_def,
        ProbabilityTheory.gpCrossCov_def, RKHS.gramMatrix_def,
        ProbabilityTheory.gpGramMatrix_def, hvec]
    rw [hmean, hbeta, hstd]
  rwa [hev] at h

variable {X : Type*}

/-- At unit calibration factor $\gamma^\star = 1$, `calibratedStd` coincides with $\sigma$. -/
@[simp, grind =]
lemma calibratedStd_one (σ : X → ℝ) :
    calibratedStd 1 σ = σ := by ext x; simp

/-- Coverage calibration does not decrease predictive standard deviation for $\gamma^\star \ge 1$
and $\sigma(x) \ge 0$. -/
theorem le_calibratedStd_of_one_le {γStar : ℝ} (hγ : 1 ≤ γStar) {σ : X → ℝ} {x : X}
    (hσ : 0 ≤ σ x) :
    σ x ≤ calibratedStd γStar σ x := by
  rw [calibratedStd_apply]
  have h1 : (1 : ℝ) ≤ √γStar := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hγ
  nlinarith

/-- Coverage calibration preserves $|g(x) - \mu(x)| \le z \sigma(x)$ when $\gamma^\star \ge 1$,
$z \ge 0$, and $\sigma(x) \ge 0$. -/
theorem abs_sub_le_calibratedStd_of_le {γStar z : ℝ} (hγ : 1 ≤ γStar) (hz : 0 ≤ z)
    {g μ σ : X → ℝ} {x : X} (hσ : 0 ≤ σ x) (h : |g x - μ x| ≤ z * σ x) :
    |g x - μ x| ≤ z * calibratedStd γStar σ x :=
  h.trans (mul_le_mul_of_nonneg_left (le_calibratedStd_of_one_le hγ hσ) hz)

variable {m n : Type*} [Fintype m] [Fintype n]

/-- At fixed current state $x_k$, comparing two candidate pairs $(u_1, s_1)$ and $(u_2, s_2)$
under `explorationObjective` reduces to comparing their quadratic-plus-slack costs. -/
theorem explorationObjective_le_iff (Rs : Matrix m m ℝ) (uLin u₁ u₂ : m → ℝ) (ρ s₁ s₂ α : ℝ)
    (w σx : n → ℝ) :
    explorationObjective Rs uLin u₁ ρ s₁ α w σx ≤
      explorationObjective Rs uLin u₂ ρ s₂ α w σx ↔
      (u₁ - uLin) ⬝ᵥ (Rs *ᵥ (u₁ - uLin)) + ρ * s₁ ≤
        (u₂ - uLin) ⬝ᵥ (Rs *ᵥ (u₂ - uLin)) + ρ * s₂ := by
  simp only [explorationObjective_def, sub_le_sub_iff_right]

end ConfidenceAndCalibration

/-! ### Section 3: Control-Affine System, Quadratic Lyapunov Calculus, and Box Constraints -/

section ControlAffineAndLyapunov

variable {n m : Type*} [Fintype n]

/-- At zero unmodeled residual $g = 0$, `controlAffinePlant` reduces to $A x + B u$. -/
@[simp, grind =]
lemma controlAffinePlant_zero_residual [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    controlAffinePlant A B 0 x u = A *ᵥ x + B *ᵥ u := by ext i; simp

/-- The nominal linear feedback control law vanishes at the origin $x = 0$. -/
@[simp, grind =]
lemma nominalLinearFeedback_zero (K : Matrix m n ℝ) :
    nominalLinearFeedback K 0 = 0 := by ext j; simp

/-- Matrix-vector product form $A_d x + B_d (-K x) = (A_d - B_d K) x$ of `nominalClosedLoopMap`.
-/
theorem nominalClosedLoopMap_eq_sub_mulVec [Fintype m] (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x : n → ℝ) :
    nominalClosedLoopMap Ad Bd K x = (Ad - Bd * K) *ᵥ x := by
  rw [nominalClosedLoopMap_def, nominalLinearFeedback_def, Matrix.mulVec_neg,
    Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]

/-- For positive definite $P$, $V(x) = x^\top P x = 0$ if and only if $x = 0$. -/
theorem quadLyapunov_eq_zero_iff {P : Matrix n n ℝ} (hP : P.PosDef) (x : n → ℝ) :
    quadLyapunov P x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hne
  exact (quadLyapunov_pos hP hne).ne' h0

/-- For positive definite $P$, $\nabla V(x) = 2 P x = 0$ if and only if $x = 0$. -/
theorem quadLyapunovGrad_eq_zero_iff {P : Matrix n n ℝ} (hP : P.PosDef) (x : n → ℝ) :
    quadLyapunovGrad P x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by simp [hx]⟩
  have hPx : P *ᵥ x = 0 := by
    ext i
    have hi := congrFun h0 i
    simp only [quadLyapunovGrad_apply, Pi.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or] at hi
    exact hi
  exact (quadLyapunov_eq_zero_iff hP x).mp (by rw [quadLyapunov_def, hPx, dotProduct_zero])

/-- Exact quadratic expansion $V(x + e) = V(x) + \nabla V(x)^\top e + V(e)$ for symmetric $P$. -/
theorem quadLyapunov_add_eq {P : Matrix n n ℝ} (hP : P.IsSymm) (x e : n → ℝ) :
    quadLyapunov P (x + e) =
      quadLyapunov P x + quadLyapunovGrad P x ⬝ᵥ e + quadLyapunov P e := by
  have hsymm : e ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ e := dotProduct_comm e (P *ᵥ x)
  have hcross : x ⬝ᵥ (P *ᵥ e) = (P *ᵥ x) ⬝ᵥ e := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq]
  simp only [quadLyapunov_def, quadLyapunovGrad_def, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct, smul_dotProduct, smul_eq_mul, hsymm, hcross]
  ring

/-- Chain rule for $V(x) = x^\top P x$ with symmetric $P$: if each coordinate $t \mapsto x_i(t)$
has derivative $v_i$ at $t_0$, then $\frac{d}{dt}\big|_{t = t_0} V(x(t)) = \nabla V(x(t_0))^\top v$.
-/
theorem hasDerivAt_quadLyapunov_comp {P : Matrix n n ℝ} (hP : P.IsSymm)
    {x : ℝ → n → ℝ} {v : n → ℝ} {t₀ : ℝ}
    (hx : ∀ i, HasDerivAt (fun t ↦ x t i) (v i) t₀) :
    HasDerivAt (fun t ↦ quadLyapunov P (x t)) (quadLyapunovGrad P (x t₀) ⬝ᵥ v) t₀ := by
  have hexp : (fun t ↦ quadLyapunov P (x t)) =
      fun t ↦ ∑ i : n, ∑ j : n, x t i * (P i j * x t j) := by
    ext t
    simp only [quadLyapunov_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hinner (i : n) :
      HasDerivAt (fun t : ℝ ↦ ∑ j : n, x t i * (P i j * x t j))
        (∑ j : n, (v i * (P i j * x t₀ j) + x t₀ i * (P i j * v j))) t₀ :=
    HasDerivAt.fun_sum fun j _ ↦ (hx i).mul ((hx j).const_mul (P i j))
  have hsum :
      HasDerivAt (fun t : ℝ ↦ ∑ i : n, ∑ j : n, x t i * (P i j * x t j))
        (∑ i : n, ∑ j : n, (v i * (P i j * x t₀ j) + x t₀ i * (P i j * v j))) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ hinner i
  have hderiv :
      (∑ i : n, ∑ j : n, (v i * (P i j * x t₀ j) + x t₀ i * (P i j * v j))) =
        quadLyapunovGrad P (x t₀) ⬝ᵥ v := by
    simp only [Finset.sum_add_distrib]
    have hswap : (∑ i : n, ∑ j : n, x t₀ i * (P i j * v j)) =
        ∑ i : n, ∑ j : n, v i * (P i j * x t₀ j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : P i j = P j i := by simpa [Matrix.IsSymm] using congrFun (congrFun hP j) i
      rw [hij]; ring
    rw [hswap]
    simp only [quadLyapunovGrad_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
      ← two_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, ← hderiv]
  exact hsum

/-- Directional derivative $\frac{d}{dt}\big|_{t = 0} V(x + t v) = \nabla V(x)^\top v$ along a line
for symmetric $P$. -/
theorem hasDerivAt_quadLyapunov_line {P : Matrix n n ℝ} (hP : P.IsSymm) (x v : n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ quadLyapunov P (x + t • v)) (quadLyapunovGrad P x ⬝ᵥ v) 0 := by
  have h := hasDerivAt_quadLyapunov_comp hP (x := fun t : ℝ ↦ x + t • v) (t₀ := 0) fun i ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
  simpa using h

/-- The origin belongs to `lyapunovSublevelSet P α` if and only if $0 \le \alpha$. -/
theorem zero_mem_lyapunovSublevelSet_iff (P : Matrix n n ℝ) (α : ℝ) :
    (0 : n → ℝ) ∈ lyapunovSublevelSet P α ↔ 0 ≤ α := by simp

end ControlAffineAndLyapunov

section BoxConstraints

variable {ι : Type*}

/-- Nonemptiness characterization `(boxSet low high).Nonempty ↔ ∀ i, low i ≤ high i`. -/
theorem boxSet_nonempty_iff (low high : ι → ℝ) :
    (boxSet low high).Nonempty ↔ ∀ i, low i ≤ high i := by
  rw [boxSet_def, Set.nonempty_Icc, Pi.le_def]

/-- Convexity of `boxSet low high`. -/
theorem convex_boxSet (low high : ι → ℝ) :
    Convex ℝ (boxSet low high) := by
  rw [boxSet_def]; exact convex_Icc low high

/-- Compactness of `boxSet low high` in the product topology. -/
theorem isCompact_boxSet (low high : ι → ℝ) :
    IsCompact (boxSet low high) := by
  rw [boxSet_def]; exact isCompact_Icc

end BoxConstraints

end

end Papers.arxiv_2605_09772
