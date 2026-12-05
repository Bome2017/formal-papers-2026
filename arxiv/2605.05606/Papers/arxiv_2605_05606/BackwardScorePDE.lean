module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Wang, Arnab Ganguly, "Variational
   Smoothing and Inference for SDEs from Sparse Data with Dynamic Neural Flows",
   arXiv:2605.05606 (v1), https://arxiv.org/abs/2605.05606. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Backward Conditional Score, Log-Message Kolmogorov PDE, and PINN Smoothing Loss

Formalizes Section 3.1 (Approximation of smoothing distribution, Proposition 1: backward PDE and
jump conditions for $h = \ln w$, the physics-informed smoothing loss
$\mathcal{L}_{\mathrm{smooth}}$, and the Remark on multiplicative constant invariance), Appendix A
(Kolmogorov forward and backward operators $\mathcal{A}$ and $\mathcal{A}^*$), and the proof of
Proposition 1 in Appendix B of Yu Wang and Arnab Ganguly, *Variational Smoothing and Inference for
SDEs from Sparse Data with Dynamic Neural Flows* (`arXiv:2605.05606v1`).

## Main declarations

* `Papers.arxiv_2605_05606.diffusionMatrix`,
  `Papers.arxiv_2605_05606.diffusionQuadForm`,
  `Papers.arxiv_2605_05606.diffusionQuadForm_diffusionMatrix`,
  `Papers.arxiv_2605_05606.diffusionQuadForm_diffusionMatrix_nonneg`: the diffusion covariance
  matrix $a(x) = \sigma(x)\sigma(x)^\top$ (Eq. (7)) and its quadratic form
  $v^\top a(x) v = \|\sigma(x)^\top v\|_2^2 \ge 0$.
* `Papers.arxiv_2605_05606.spatialPartial`,
  `Papers.arxiv_2605_05606.spatialGrad`,
  `Papers.arxiv_2605_05606.spatialPartial2`,
  `Papers.arxiv_2605_05606.timePartial`,
  `Papers.arxiv_2605_05606.diffusionGenerator`,
  `Papers.arxiv_2605_05606.dualDiffusionGenerator`,
  `Papers.arxiv_2605_05606.fokkerPlanckResidual`,
  `Papers.arxiv_2605_05606.backwardKolmogorovResidual`: the infinitesimal generator
  $\mathcal{A}^{(\kappa)}$ (Eq. (18)), formal adjoint $\mathcal{A}^*$
  (Eq. (19)), Fokker–Planck residual, and backward Kolmogorov operator
  $\partial_t u + \mathcal{A}^{(\kappa)} u$ (Eq. (20)).
* `Papers.arxiv_2605_05606.backwardConditionalScore`,
  `Papers.arxiv_2605_05606.posteriorDrift`,
  `Papers.arxiv_2605_05606.controlledPosteriorDrift`: the backward conditional score
  $s(\kappa, x, t) = \nabla_x \ln w(\kappa, x, t)$, posterior drift
  $\bar{b}(\kappa, t, x) = b(\kappa, x) + a(x)\nabla_x \ln w(\kappa, x, t)$
  (Eq. (8)), and controlled posterior drift
  $\widetilde{b}(\kappa, t, x) = b(\kappa, x) + a(x)\widetilde{s}(\kappa, x, t)$
  (Eq. (11)).
* `Papers.arxiv_2605_05606.logMessage`,
  `Papers.arxiv_2605_05606.logBackwardPDEResidual`,
  `Papers.arxiv_2605_05606.timePartial_logMessage`,
  `Papers.arxiv_2605_05606.diffusionGenerator_log`,
  `Papers.arxiv_2605_05606.logBackwardPDEResidual_logMessage`,
  `Papers.arxiv_2605_05606.logBackwardPDEResidual_logMessage_eq_zero`,
  `Papers.arxiv_2605_05606.logBackwardPDEResidual_logMessage_eq_zero_iff`,
  `Papers.arxiv_2605_05606.logMessage_jump_obs`: Proposition 1 (Eqs. (12)–(13)) and its
  Appendix B proof (Eq. (23)).
* `Papers.arxiv_2605_05606.jumpResidual`,
  `Papers.arxiv_2605_05606.smoothingLoss`,
  `Papers.arxiv_2605_05606.learnedConditionalScore`,
  `Papers.arxiv_2605_05606.cumLogConstShift`,
  `Papers.arxiv_2605_05606.logBackwardPDEResidual_add_const`,
  `Papers.arxiv_2605_05606.jumpResidual_mul_const_shift`,
  `Papers.arxiv_2605_05606.smoothingLoss_mul_const_shift`,
  `Papers.arxiv_2605_05606.learnedConditionalScore_add_const`: the physics-informed smoothing
  loss $\mathcal{L}_{\mathrm{smooth}}(\kappa, \bm{\theta})$, learned conditional score
  (Eq. (14)), and the Remark on invariance under unknown multiplicative
  observation-density constants $C_m > 0$ (Section 3.1).

## Source correspondence

* `main.tex` (`arXiv:2605.05606v1`):
  * Section 3.1, Eqs. (7)–(8), (10)–(11): `diffusionMatrix`, `backwardConditionalScore`,
    `posteriorDrift`, `controlledPosteriorDrift`.
  * Section 3.1, Proposition 1 (Eqs. (12)–(13)) and Appendix B (Proof of Proposition 1,
    Eq. (23)): `logMessage`, `logBackwardPDEResidual`,
    `timePartial_logMessage`, `diffusionGenerator_log`, `logBackwardPDEResidual_logMessage`,
    `logBackwardPDEResidual_logMessage_eq_zero`, `logBackwardPDEResidual_logMessage_eq_zero_iff`,
    `logMessage_jump_obs`.
  * Section 3.1, Smoothing loss, Eq. (14), and Remark on multiplicative
    constants: `jumpResidual`, `smoothingLoss`, `learnedConditionalScore`,
    `cumLogConstShift`, `logBackwardPDEResidual_add_const`, `jumpResidual_mul_const_shift`,
    `smoothingLoss_mul_const_shift`, `learnedConditionalScore_add_const`.
  * Appendix A, Eqs. (18)–(20): `diffusionGenerator`, `dualDiffusionGenerator`,
    `fokkerPlanckResidual`, `backwardKolmogorovResidual`.
-/

@[expose] public section

open Finset Matrix MeasureTheory Real
open scoped Topology

namespace Papers.arxiv_2605_05606

/-! ### Section 1: Diffusion Matrix $a(x) = \sigma(x)\sigma(x)^\top$ and Quadratic Form -/

section DiffusionMatrix

variable {d : ℕ}

/-- The diffusion covariance matrix $a(x) = \sigma(x)\sigma(x)^\top$ (Eq. (7),
line 296). -/
def diffusionMatrix (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  σ x * (σ x).transpose

/-- Unfolding equation for `diffusionMatrix`. -/
theorem diffusionMatrix_def (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    diffusionMatrix σ = fun x ↦ σ x * (σ x).transpose := rfl

/-- Pointwise evaluation of `diffusionMatrix`. -/
@[simp, grind =]
theorem diffusionMatrix_apply (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    diffusionMatrix σ x = σ x * (σ x).transpose := rfl

/-- Coordinate entry formula $a_{ij}(x) = \sum_{k=1}^d \sigma_{ik}(x)\sigma_{jk}(x)$ for
`diffusionMatrix`. -/
theorem diffusionMatrix_entry (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ)
    (i j : Fin d) :
    diffusionMatrix σ x i j = ∑ k : Fin d, σ x i k * σ x j k := by
  simp [diffusionMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Symmetry $a(x)^\top = a(x)$ of `diffusionMatrix`. -/
theorem transpose_diffusionMatrix (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    (diffusionMatrix σ x).transpose = diffusionMatrix σ x := by
  rw [diffusionMatrix_apply, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry entry identity $a_{ji}(x) = a_{ij}(x)$ for `diffusionMatrix`. -/
theorem diffusionMatrix_symm (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ)
    (i j : Fin d) :
    diffusionMatrix σ x j i = diffusionMatrix σ x i j := by
  simpa only [Matrix.transpose_apply] using
    congrFun (congrFun (transpose_diffusionMatrix σ x) i) j

/-- The quadratic form $v^\top A v = \sum_{i, j=1}^d v_i A_{ij} v_j$ associated with a matrix
$A \in \mathbb{R}^{d \times d}$ and vector $v \in \mathbb{R}^d$. -/
def diffusionQuadForm (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, v i * A i j * v j

/-- Unfolding equation for `diffusionQuadForm`. -/
theorem diffusionQuadForm_def (A : Matrix (Fin d) (Fin d) ℝ) :
    diffusionQuadForm A = fun v ↦ ∑ i : Fin d, ∑ j : Fin d, v i * A i j * v j := rfl

/-- Pointwise evaluation of `diffusionQuadForm`. -/
@[simp, grind =]
theorem diffusionQuadForm_apply (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    diffusionQuadForm A v = ∑ i : Fin d, ∑ j : Fin d, v i * A i j * v j := rfl

/-- Equivalence between `diffusionQuadForm A v` and `dotProduct v (A *ᵥ v)`. -/
theorem diffusionQuadForm_eq_dotProduct (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    diffusionQuadForm A v = dotProduct v (A *ᵥ v) := by
  simp only [diffusionQuadForm_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For $a(x) = \sigma(x)\sigma(x)^\top$, the quadratic form $v^\top a(x) v$ equals the squared
Euclidean norm $\|\sigma(x)^\top v\|_2^2 = \sum_{k=1}^d ((\sigma(x)^\top v)_k)^2$. -/
theorem diffusionQuadForm_diffusionMatrix (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x v : Fin d → ℝ) :
    diffusionQuadForm (diffusionMatrix σ x) v =
      ∑ k : Fin d, (((σ x).transpose *ᵥ v) k) ^ 2 := by
  rw [diffusionQuadForm_eq_dotProduct, diffusionMatrix_apply, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, sq]

/-- Nonnegativity $v^\top a(x) v \ge 0$ of the diffusion quadratic form for every vector
$v \in \mathbb{R}^d$. -/
theorem diffusionQuadForm_diffusionMatrix_nonneg (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x v : Fin d → ℝ) :
    0 ≤ diffusionQuadForm (diffusionMatrix σ x) v := by
  rw [diffusionQuadForm_diffusionMatrix]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end DiffusionMatrix

/-! ### Section 2: Spatial Partial Derivatives, Gradient, Time Derivative, and Generators
(Eqs. (18)–(20)) -/

section DerivativesAndGenerators

variable {K₀ : Type*} {d : ℕ}

/-- First spatial partial derivative $\partial_{x_i} f(x)$ along coordinate $i \in \mathrm{Fin}\,d$,
defined as the Fréchet derivative of $f$ at $x$ evaluated on the $i$-th standard basis vector
$e_i$. -/
noncomputable def spatialPartial (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Unfolding equation for `spatialPartial`. -/
theorem spatialPartial_def (i : Fin d) (f : (Fin d → ℝ) → ℝ) :
    spatialPartial i f = fun x ↦ fderiv ℝ f x (Pi.single i 1) := rfl

/-- Pointwise evaluation of `spatialPartial`. -/
@[simp, grind =]
theorem spatialPartial_apply (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    spatialPartial i f x = fderiv ℝ f x (Pi.single i 1) := rfl

/-- Spatial gradient $\nabla_x f(x) = (\partial_{x_1} f(x), \dots, \partial_{x_d} f(x))^\top$. -/
noncomputable def spatialGrad (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ spatialPartial i f x

/-- Unfolding equation for `spatialGrad`. -/
theorem spatialGrad_def (f : (Fin d → ℝ) → ℝ) :
    spatialGrad f = fun x i ↦ spatialPartial i f x := rfl

/-- Coordinate evaluation of `spatialGrad`. -/
@[simp, grind =]
theorem spatialGrad_apply (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    spatialGrad f x i = spatialPartial i f x := rfl

/-- Second spatial partial derivative $\partial_{x_i} \partial_{x_j} f(x)$. -/
noncomputable def spatialPartial2 (i j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  spatialPartial i (spatialPartial j f) x

/-- Unfolding equation for `spatialPartial2`. -/
theorem spatialPartial2_def (i j : Fin d) (f : (Fin d → ℝ) → ℝ) :
    spatialPartial2 i j f = spatialPartial i (spatialPartial j f) := rfl

/-- Pointwise evaluation of `spatialPartial2`. -/
@[simp, grind =]
theorem spatialPartial2_apply (i j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    spatialPartial2 i j f x = spatialPartial i (spatialPartial j f) x := rfl

/-- Partial derivative with respect to time $\partial_t u(\kappa, x, t)$. -/
noncomputable def timePartial (u : K₀ → (Fin d → ℝ) → ℝ → ℝ) (κ : K₀) (x : Fin d → ℝ) (t : ℝ) :
    ℝ :=
  deriv (fun s ↦ u κ x s) t

/-- Unfolding equation for `timePartial`. -/
theorem timePartial_def (u : K₀ → (Fin d → ℝ) → ℝ → ℝ) :
    timePartial u = fun κ x t ↦ deriv (fun s ↦ u κ x s) t := rfl

/-- Pointwise evaluation of `timePartial`. -/
@[simp, grind =]
theorem timePartial_apply (u : K₀ → (Fin d → ℝ) → ℝ → ℝ) (κ : K₀) (x : Fin d → ℝ) (t : ℝ) :
    timePartial u κ x t = deriv (fun s ↦ u κ x s) t := rfl

/-- Adding a constant $c$ does not change `spatialPartial`. -/
@[simp]
theorem spatialPartial_add_const (i : Fin d) (f : (Fin d → ℝ) → ℝ) (c : ℝ) :
    spatialPartial i (fun x ↦ f x + c) = spatialPartial i f := by
  ext x
  simp [spatialPartial_apply, fderiv_add_const]

/-- Adding a constant $c$ does not change `spatialGrad`. -/
@[simp]
theorem spatialGrad_add_const (f : (Fin d → ℝ) → ℝ) (c : ℝ) :
    spatialGrad (fun x ↦ f x + c) = spatialGrad f := by
  ext x i
  simp

/-- Adding a constant $c$ does not change `spatialPartial2`. -/
@[simp]
theorem spatialPartial2_add_const (i j : Fin d) (f : (Fin d → ℝ) → ℝ) (c : ℝ) :
    spatialPartial2 i j (fun x ↦ f x + c) = spatialPartial2 i j f := by
  ext x
  simp [spatialPartial2_apply]

/-- Adding a time-independent constant $c$ does not change `timePartial`. -/
theorem timePartial_add_const (u : K₀ → (Fin d → ℝ) → ℝ → ℝ) (c : ℝ) (κ : K₀)
    (x : Fin d → ℝ) (t : ℝ) :
    timePartial (fun κ' x' s ↦ u κ' x' s + c) κ x t = timePartial u κ x t := by
  simp [timePartial_apply, deriv_add_const]

/-- The infinitesimal generator $\mathcal{A}^{(\kappa)}$ (Eq. (18), Section 3.1 line 319
and Appendix A line 756) of the latent SDE $dX(t) = b(\kappa, X(t))\,dt + \sigma(X(t))\,dW(t)$:
$$\mathcal{A}^{(\kappa)} f(x) =
\sum_{i=1}^d b_i(\kappa, x) \frac{\partial f(x)}{\partial x_i} +
\frac{1}{2} \sum_{i, j=1}^d a_{ij}(x) \frac{\partial^2 f(x)}{\partial x_i \partial x_j}.$$ -/
noncomputable def diffusionGenerator (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (κ : K₀) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, b κ x i * spatialPartial i f x) +
    (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * spatialPartial2 i j f x

/-- Unfolding equation for `diffusionGenerator`. -/
theorem diffusionGenerator_def (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (κ : K₀) (f : (Fin d → ℝ) → ℝ) :
    diffusionGenerator b σ κ f = fun x ↦
      (∑ i : Fin d, b κ x i * spatialPartial i f x) +
        (1 / 2 : ℝ) *
          ∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * spatialPartial2 i j f x := rfl

/-- Pointwise evaluation of `diffusionGenerator`. -/
@[simp, grind =]
theorem diffusionGenerator_apply (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (κ : K₀) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    diffusionGenerator b σ κ f x =
      (∑ i : Fin d, b κ x i * spatialPartial i f x) +
        (1 / 2 : ℝ) *
          ∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * spatialPartial2 i j f x := rfl

/-- Adding a constant $c$ leaves `diffusionGenerator` invariant. -/
theorem diffusionGenerator_add_const (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (κ : K₀) (f : (Fin d → ℝ) → ℝ) (c : ℝ)
    (x : Fin d → ℝ) :
    diffusionGenerator b σ κ (fun y ↦ f y + c) x = diffusionGenerator b σ κ f x := by
  simp [diffusionGenerator_apply]

/-- The formal dual / Fokker–Planck operator $\mathcal{A}^*$ (Eq. (19),
Appendix A line 762):
$$\mathcal{A}^* p(x) = -\sum_{i=1}^d \frac{\partial}{\partial x_i}\big(b_i(\kappa, x) p(x)\big) +
\frac{1}{2} \sum_{i, j=1}^d \frac{\partial^2}{\partial x_i \partial x_j}
\big(a_{ij}(x) p(x)\big).$$ -/
noncomputable def dualDiffusionGenerator (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (κ : K₀) (p : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  -(∑ i : Fin d, spatialPartial i (fun y ↦ b κ y i * p y) x) +
    (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      spatialPartial2 i j (fun y ↦ diffusionMatrix σ y i j * p y) x

/-- Unfolding equation for `dualDiffusionGenerator`. -/
theorem dualDiffusionGenerator_def (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (κ : K₀) (p : (Fin d → ℝ) → ℝ) :
    dualDiffusionGenerator b σ κ p = fun x ↦
      -(∑ i : Fin d, spatialPartial i (fun y ↦ b κ y i * p y) x) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          spatialPartial2 i j (fun y ↦ diffusionMatrix σ y i j * p y) x := rfl

/-- Pointwise evaluation of `dualDiffusionGenerator`. -/
@[simp, grind =]
theorem dualDiffusionGenerator_apply (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (κ : K₀) (p : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    dualDiffusionGenerator b σ κ p x =
      -(∑ i : Fin d, spatialPartial i (fun y ↦ b κ y i * p y) x) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          spatialPartial2 i j (fun y ↦ diffusionMatrix σ y i j * p y) x := rfl

/-- The Kolmogorov forward (Fokker–Planck) PDE residual $\partial_t p - \mathcal{A}^* p$
(Appendix A, line 769). -/
noncomputable def fokkerPlanckResidual (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (p : K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (κ : K₀) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  timePartial p κ x t - dualDiffusionGenerator b σ κ (fun y ↦ p κ y t) x

/-- Unfolding equation for `fokkerPlanckResidual`. -/
theorem fokkerPlanckResidual_def (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (p : K₀ → (Fin d → ℝ) → ℝ → ℝ) :
    fokkerPlanckResidual b σ p = fun κ x t ↦
      timePartial p κ x t - dualDiffusionGenerator b σ κ (fun y ↦ p κ y t) x := rfl

/-- Pointwise evaluation of `fokkerPlanckResidual`. -/
@[simp, grind =]
theorem fokkerPlanckResidual_apply (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (p : K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (κ : K₀) (x : Fin d → ℝ) (t : ℝ) :
    fokkerPlanckResidual b σ p κ x t =
      timePartial p κ x t - dualDiffusionGenerator b σ κ (fun y ↦ p κ y t) x := rfl

/-- The Kolmogorov backward PDE residual $\partial_t w(\kappa, x, t) +
\mathcal{A}^{(\kappa)} w(\kappa, x, t)$ (Eq. (20), Section 3.1 line 314 and
Appendix A line 779). -/
noncomputable def backwardKolmogorovResidual (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (w : K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (κ : K₀) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  timePartial w κ x t + diffusionGenerator b σ κ (fun y ↦ w κ y t) x

/-- Unfolding equation for `backwardKolmogorovResidual`. -/
theorem backwardKolmogorovResidual_def (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (w : K₀ → (Fin d → ℝ) → ℝ → ℝ) :
    backwardKolmogorovResidual b σ w = fun κ x t ↦
      timePartial w κ x t + diffusionGenerator b σ κ (fun y ↦ w κ y t) x := rfl

/-- Pointwise evaluation of `backwardKolmogorovResidual`. -/
@[simp, grind =]
theorem backwardKolmogorovResidual_apply (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (w : K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (κ : K₀) (x : Fin d → ℝ) (t : ℝ) :
    backwardKolmogorovResidual b σ w κ x t =
      timePartial w κ x t + diffusionGenerator b σ κ (fun y ↦ w κ y t) x := rfl

end DerivativesAndGenerators

/-! ### Section 3: Posterior Drift, Backward Conditional Score, and Proposition 1
(Eqs. (12)–(13)) -/

section LogMessagePDE

variable {K₀ : Type*} {d d₀ : ℕ}

/-- The log-message function $h(\kappa, x, t) = \ln w(\kappa, x, t)$ (Section 3.1, line 355). -/
noncomputable def logMessage (w : K₀ → (Fin d → ℝ) → ℝ → ℝ) (κ : K₀) (x : Fin d → ℝ) (t : ℝ) :
    ℝ :=
  Real.log (w κ x t)

/-- Unfolding equation for `logMessage`. -/
theorem logMessage_def (w : K₀ → (Fin d → ℝ) → ℝ → ℝ) :
    logMessage w = fun κ x t ↦ Real.log (w κ x t) := rfl

/-- Pointwise evaluation of `logMessage`. -/
@[simp, grind =]
theorem logMessage_apply (w : K₀ → (Fin d → ℝ) → ℝ → ℝ) (κ : K₀) (x : Fin d → ℝ) (t : ℝ) :
    logMessage w κ x t = Real.log (w κ x t) := rfl

/-- The backward conditional score $s(\kappa, x, t) = \nabla_x \ln w(\kappa, x, t)$
(Section 3.1, line 348). -/
noncomputable def backwardConditionalScore (w : K₀ → (Fin d → ℝ) → ℝ → ℝ) (κ : K₀)
    (x : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  spatialGrad (fun y ↦ logMessage w κ y t) x

/-- Unfolding equation for `backwardConditionalScore`. -/
theorem backwardConditionalScore_def (w : K₀ → (Fin d → ℝ) → ℝ → ℝ) :
    backwardConditionalScore w = fun κ x t ↦ spatialGrad (fun y ↦ logMessage w κ y t) x := rfl

/-- Pointwise evaluation of `backwardConditionalScore`. -/
@[simp, grind =]
theorem backwardConditionalScore_apply (w : K₀ → (Fin d → ℝ) → ℝ → ℝ) (κ : K₀)
    (x : Fin d → ℝ) (t : ℝ) :
    backwardConditionalScore w κ x t = spatialGrad (fun y ↦ logMessage w κ y t) x := rfl

/-- The exact posterior SDE drift (Eq. (8))
$$\bar{b}(\kappa, t, x) = b(\kappa, x) + a(x)\nabla_x \ln w(\kappa, x, t).$$ -/
noncomputable def posteriorDrift (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (w : K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (κ : K₀) (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  b κ x + diffusionMatrix σ x *ᵥ backwardConditionalScore w κ x t

/-- Unfolding equation for `posteriorDrift`. -/
theorem posteriorDrift_def (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (w : K₀ → (Fin d → ℝ) → ℝ → ℝ) :
    posteriorDrift b σ w =
      fun κ t x ↦ b κ x + diffusionMatrix σ x *ᵥ backwardConditionalScore w κ x t := rfl

/-- Pointwise evaluation of `posteriorDrift`. -/
@[simp, grind =]
theorem posteriorDrift_apply (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (w : K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (κ : K₀) (t : ℝ) (x : Fin d → ℝ) :
    posteriorDrift b σ w κ t x =
      b κ x + diffusionMatrix σ x *ᵥ backwardConditionalScore w κ x t := rfl

/-- The controlled / approximate posterior SDE drift (Eq. (11))
$$\widetilde{b}(\kappa, t, x) = b(\kappa, x) + a(x)\widetilde{s}(\kappa, x, t).$$ -/
def controlledPosteriorDrift (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (κ : K₀) (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  b κ x + diffusionMatrix σ x *ᵥ s_tilde κ x t

/-- Unfolding equation for `controlledPosteriorDrift`. -/
theorem controlledPosteriorDrift_def (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ) :
    controlledPosteriorDrift b σ s_tilde =
      fun κ t x ↦ b κ x + diffusionMatrix σ x *ᵥ s_tilde κ x t := rfl

/-- Pointwise evaluation of `controlledPosteriorDrift`. -/
@[simp, grind =]
theorem controlledPosteriorDrift_apply (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (s_tilde : K₀ → (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (κ : K₀) (t : ℝ) (x : Fin d → ℝ) :
    controlledPosteriorDrift b σ s_tilde κ t x =
      b κ x + diffusionMatrix σ x *ᵥ s_tilde κ x t := rfl

/-- When the approximate conditional score $\widetilde{s}$ equals the exact backward conditional
score $s(\kappa, x, t) = \nabla_x \ln w(\kappa, x, t)$, `controlledPosteriorDrift` coincides with
`posteriorDrift`. -/
@[simp]
theorem controlledPosteriorDrift_backwardConditionalScore (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (w : K₀ → (Fin d → ℝ) → ℝ → ℝ) :
    controlledPosteriorDrift b σ (backwardConditionalScore w) = posteriorDrift b σ w := rfl

/-- The nonlinear backward PDE residual for the log-message function $h(\kappa, x, t)$
(Eq. (12), Proposition 1):
$$\partial_t h(\kappa, x, t) + \mathcal{A}^{(\kappa)} h(\kappa, x, t) +
\frac{1}{2} \nabla_x^\top h(\kappa, x, t)\, a(x)\, \nabla_x h(\kappa, x, t).$$ -/
noncomputable def logBackwardPDEResidual (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (h : K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (κ : K₀) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  timePartial h κ x t + diffusionGenerator b σ κ (fun y ↦ h κ y t) x +
    (1 / 2 : ℝ) * diffusionQuadForm (diffusionMatrix σ x) (spatialGrad (fun y ↦ h κ y t) x)

/-- Unfolding equation for `logBackwardPDEResidual`. -/
theorem logBackwardPDEResidual_def (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (h : K₀ → (Fin d → ℝ) → ℝ → ℝ) :
    logBackwardPDEResidual b σ h = fun κ x t ↦
      timePartial h κ x t + diffusionGenerator b σ κ (fun y ↦ h κ y t) x +
        (1 / 2 : ℝ) *
          diffusionQuadForm (diffusionMatrix σ x) (spatialGrad (fun y ↦ h κ y t) x) := rfl

/-- Pointwise evaluation of `logBackwardPDEResidual`. -/
@[simp, grind =]
theorem logBackwardPDEResidual_apply (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (h : K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (κ : K₀) (x : Fin d → ℝ) (t : ℝ) :
    logBackwardPDEResidual b σ h κ x t =
      timePartial h κ x t + diffusionGenerator b σ κ (fun y ↦ h κ y t) x +
        (1 / 2 : ℝ) *
          diffusionQuadForm (diffusionMatrix σ x) (spatialGrad (fun y ↦ h κ y t) x) := rfl

/-- Adding a space-time constant $c$ to $h$ leaves `logBackwardPDEResidual` invariant. -/
theorem logBackwardPDEResidual_add_const (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (h : K₀ → (Fin d → ℝ) → ℝ → ℝ) (c : ℝ)
    (κ : K₀) (x : Fin d → ℝ) (t : ℝ) :
    logBackwardPDEResidual b σ (fun κ' x' s ↦ h κ' x' s + c) κ x t =
      logBackwardPDEResidual b σ h κ x t := by
  simp [logBackwardPDEResidual_apply]

/-- **Time derivative chain rule for $h = \ln w$ (Eq. (23), Appendix B line
894)**:
$$\partial_t \ln w(\kappa, x, t) = \frac{\partial_t w(\kappa, x, t)}{w(\kappa, x, t)}.$$ -/
theorem timePartial_logMessage {w : K₀ → (Fin d → ℝ) → ℝ → ℝ} {κ : K₀} {x : Fin d → ℝ} {t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ w κ x s) t) (hw : w κ x t ≠ 0) :
    timePartial (logMessage w) κ x t = timePartial w κ x t / w κ x t := by
  simp only [timePartial_apply, logMessage_apply]
  exact ht.hasDerivAt.log hw |>.deriv

/-- First spatial partial derivative chain rule for $\ln f$:
$$\partial_{x_i} (\ln f)(x) = \frac{\partial_{x_i} f(x)}{f(x)}.$$ -/
theorem spatialPartial_log {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i : Fin d)
    (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) :
    spatialPartial i (fun y ↦ Real.log (f y)) x = spatialPartial i f x / f x := by
  simp only [spatialPartial_apply]
  rw [(hf.hasFDerivAt.log hfx).fderiv, smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Spatial gradient chain rule for $\ln f$:
$$\nabla_x (\ln f)(x) = \frac{\nabla_x f(x)}{f(x)}.$$ -/
theorem spatialGrad_log {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) :
    spatialGrad (fun y ↦ Real.log (f y)) x = fun i ↦ spatialPartial i f x / f x := by
  ext i
  exact spatialPartial_log i hf hfx

/-- Second spatial partial derivative chain rule for $\ln f$ (Appendix B, lines 898–899):
$$\partial_{x_i}\partial_{x_j}(\ln f)(x) =
\frac{\partial_{x_i}\partial_{x_j} f(x)}{f(x)} -
\partial_{x_i}(\ln f)(x)\,\partial_{x_j}(\ln f)(x).$$ -/
theorem spatialPartial2_log {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i j : Fin d)
    (hf : Differentiable ℝ f) (hnz : ∀ y, f y ≠ 0)
    (hfj : DifferentiableAt ℝ (spatialPartial j f) x) :
    spatialPartial2 i j (fun y ↦ Real.log (f y)) x =
      spatialPartial2 i j f x / f x -
        spatialPartial i (fun y ↦ Real.log (f y)) x *
          spatialPartial j (fun y ↦ Real.log (f y)) x := by
  have hfun : spatialPartial j (fun y ↦ Real.log (f y)) =
      fun y ↦ spatialPartial j f y * (f y)⁻¹ := by
    ext y
    rw [spatialPartial_log j (hf y) (hnz y), div_eq_mul_inv]
  rw [spatialPartial_log i (hf x) (hnz x), spatialPartial_log j (hf x) (hnz x),
    spatialPartial2_apply, hfun]
  have hinv : HasFDerivAt (fun y ↦ (f y)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (f x)⁻¹ (f x)⁻¹).comp (fderiv ℝ f x)) x :=
    (hasFDerivAt_inv' (hnz x)).comp x (hf x).hasFDerivAt
  have hmul := (hfj.hasFDerivAt.fun_mul hinv).fderiv
  rw [spatialPartial_apply, hmul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul,
    spatialPartial2_apply, spatialPartial_apply]
  have hfx : f x ≠ 0 := hnz x
  field_simp [hfx]
  ring

/-- **Generator chain rule for $h = \ln f$ (Appendix B, Proof of Proposition 1, lines 898–900)**:
$$\mathcal{A}^{(\kappa)}(\ln f)(x) =
\frac{\mathcal{A}^{(\kappa)} f(x)}{f(x)} -
\frac{1}{2} \nabla_x^\top (\ln f)(x)\, a(x)\, \nabla_x (\ln f)(x).$$ -/
theorem diffusionGenerator_log (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (κ : K₀)
    {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : Differentiable ℝ f) (hnz : ∀ y, f y ≠ 0)
    (hf2 : ∀ j : Fin d, DifferentiableAt ℝ (spatialPartial j f) x) :
    diffusionGenerator b σ κ (fun y ↦ Real.log (f y)) x =
      diffusionGenerator b σ κ f x / f x -
        (1 / 2 : ℝ) *
           diffusionQuadForm (diffusionMatrix σ x) (spatialGrad (fun y ↦ Real.log (f y)) x) := by
  simp only [diffusionGenerator_apply, diffusionQuadForm_apply, spatialGrad_apply]
  have h1 : (∑ i : Fin d, b κ x i * spatialPartial i (fun y ↦ Real.log (f y)) x) =
      (∑ i : Fin d, b κ x i * spatialPartial i f x) / f x := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spatialPartial_log i (hf x) (hnz x), mul_div_assoc]
  have h2 : (∑ i : Fin d, ∑ j : Fin d,
        diffusionMatrix σ x i j * spatialPartial2 i j (fun y ↦ Real.log (f y)) x) =
      (∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * spatialPartial2 i j f x) / f x -
        ∑ i : Fin d, ∑ j : Fin d,
          spatialPartial i (fun y ↦ Real.log (f y)) x *
            diffusionMatrix σ x i j *
            spatialPartial j (fun y ↦ Real.log (f y)) x := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [spatialPartial2_log i j hf hnz (hf2 j)]
    ring
  rw [h1, h2]
  ring

/-- **Exact ratio identity connecting the nonlinear log-backward PDE residual to the linear
backward Kolmogorov residual (Appendix B, Proof of Proposition 1, lines 893–905)**:
for $h(\kappa, x, t) = \ln w(\kappa, x, t)$,
$$\partial_t h + \mathcal{A}^{(\kappa)} h + \frac{1}{2}\nabla_x^\top h\, a(x)\, \nabla_x h =
\frac{\partial_t w + \mathcal{A}^{(\kappa)} w}{w}.$$ -/
theorem logBackwardPDEResidual_logMessage (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {w : K₀ → (Fin d → ℝ) → ℝ → ℝ} {κ : K₀} {x : Fin d → ℝ} {t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ w κ x s) t)
    (hx : Differentiable ℝ (fun y ↦ w κ y t))
    (hnz : ∀ y, w κ y t ≠ 0)
    (hx2 : ∀ j : Fin d, DifferentiableAt ℝ (spatialPartial j (fun y ↦ w κ y t)) x) :
    logBackwardPDEResidual b σ (logMessage w) κ x t =
      backwardKolmogorovResidual b σ w κ x t / w κ x t := by
  rw [logBackwardPDEResidual_apply, backwardKolmogorovResidual_apply,
    timePartial_logMessage ht (hnz x)]
  have hgen := diffusionGenerator_log b σ κ hx hnz hx2
  simp only [logMessage_apply] at hgen ⊢
  rw [hgen]
  ring

/-- **Proposition 1 (Log-backward Kolmogorov PDE for $h = \ln w$, Eq. (12))**:
if the backward message function $w(\kappa, \cdot, \cdot)$ is nonzero at time $t$ and satisfies
the backward Kolmogorov equation
$\partial_t w(\kappa, x, t) + \mathcal{A}^{(\kappa)} w(\kappa, x, t) = 0$, then
$h(\kappa, x, t) = \ln w(\kappa, x, t)$ satisfies
$$\partial_t h(\kappa, x, t) + \mathcal{A}^{(\kappa)} h(\kappa, x, t) +
\frac{1}{2} \nabla_x^\top h(\kappa, x, t)\, a(x)\, \nabla_x h(\kappa, x, t) = 0.$$ -/
theorem logBackwardPDEResidual_logMessage_eq_zero (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {w : K₀ → (Fin d → ℝ) → ℝ → ℝ} {κ : K₀} {x : Fin d → ℝ} {t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ w κ x s) t)
    (hx : Differentiable ℝ (fun y ↦ w κ y t))
    (hnz : ∀ y, w κ y t ≠ 0)
    (hx2 : ∀ j : Fin d, DifferentiableAt ℝ (spatialPartial j (fun y ↦ w κ y t)) x)
    (hpde : backwardKolmogorovResidual b σ w κ x t = 0) :
    logBackwardPDEResidual b σ (logMessage w) κ x t = 0 := by
  rw [logBackwardPDEResidual_logMessage b σ ht hx hnz hx2, hpde, zero_div]

/-- **Equivalence between the linear backward Kolmogorov equation for $w$ and the nonlinear
backward PDE for $h = \ln w$ (Proposition 1, Eq. (12))**:
when $w(\kappa, y, t) \ne 0$, $h = \ln w$ satisfies Eq. (12) at $(x, t)$
if and only if $w$ satisfies $\partial_t w + \mathcal{A}^{(\kappa)} w = 0$ at $(x, t)$. -/
theorem logBackwardPDEResidual_logMessage_eq_zero_iff (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {w : K₀ → (Fin d → ℝ) → ℝ → ℝ} {κ : K₀} {x : Fin d → ℝ} {t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ w κ x s) t)
    (hx : Differentiable ℝ (fun y ↦ w κ y t))
    (hnz : ∀ y, w κ y t ≠ 0)
    (hx2 : ∀ j : Fin d, DifferentiableAt ℝ (spatialPartial j (fun y ↦ w κ y t)) x) :
    logBackwardPDEResidual b σ (logMessage w) κ x t = 0 ↔
      backwardKolmogorovResidual b σ w κ x t = 0 := by
  rw [logBackwardPDEResidual_logMessage b σ ht hx hnz hx2, div_eq_zero_iff,
    or_iff_left (hnz x)]

/-- **Proposition 1 (Observation jump condition in log-scale, Eq. (13))**:
if $w$ satisfies the multiplicative Bayesian observation update (Eq. (10))
$$w(\kappa, x, t_m) = \rho_{\mathrm{obs}}(y_m \mid x)\, w^+(\kappa, x, t_m)$$
with $\rho_{\mathrm{obs}}(y_m \mid x) > 0$ and $w^+(\kappa, x, t_m) > 0$, then
$h = \ln w$ and $h^+ = \ln w^+$ satisfy the additive jump boundary condition (Eq. (13))
$$h(\kappa, x, t_m) = \ln \rho_{\mathrm{obs}}(y_m \mid x) + h^+(\kappa, x, t_m).$$ -/
theorem logMessage_jump_obs {w w_plus : K₀ → (Fin d → ℝ) → ℝ → ℝ}
    {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ} {y_m : Fin d₀ → ℝ}
    {κ : K₀} {x : Fin d → ℝ} {t_m : ℝ}
    (hρ : 0 < ρ_obs y_m x) (hw_plus : 0 < w_plus κ x t_m)
    (hjump : w κ x t_m = ρ_obs y_m x * w_plus κ x t_m) :
    logMessage w κ x t_m = Real.log (ρ_obs y_m x) + logMessage w_plus κ x t_m := by
  simp only [logMessage_apply, hjump]
  exact Real.log_mul hρ.ne' hw_plus.ne'

end LogMessagePDE

/-! ### Section 4: PINN Smoothing Loss $\mathcal{L}_{\mathrm{smooth}}$, Learned Score
(Eq. (14)), and Multiplicative Constant Invariance (Section 3.1 Remark) -/

section SmoothingLossAndInvariance

variable {K₀ : Type*} {d d₀ M₀ : ℕ}

/-- The observation jump residual at time $t_m$ (Section 3.1, line 386):
$$\widetilde{h}_{\theta_m}(\kappa, x, t_m) - \ln \rho_{\mathrm{obs}}(y_m \mid x) -
\widetilde{h}_{\theta_{m+1}}(\kappa, x, t_m^+).$$ -/
noncomputable def jumpResidual (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (y_m : Fin d₀ → ℝ) (h_curr h_next : K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (κ : K₀) (t_m : ℝ) (x : Fin d → ℝ) : ℝ :=
  h_curr κ x t_m - Real.log (ρ_obs y_m x) - h_next κ x t_m

/-- Unfolding equation for `jumpResidual`. -/
theorem jumpResidual_def (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (y_m : Fin d₀ → ℝ) (h_curr h_next : K₀ → (Fin d → ℝ) → ℝ → ℝ) :
    jumpResidual ρ_obs y_m h_curr h_next =
      fun κ t_m x ↦ h_curr κ x t_m - Real.log (ρ_obs y_m x) - h_next κ x t_m := rfl

/-- Pointwise evaluation of `jumpResidual`. -/
@[simp, grind =]
theorem jumpResidual_apply (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (y_m : Fin d₀ → ℝ) (h_curr h_next : K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (κ : K₀) (t_m : ℝ) (x : Fin d → ℝ) :
    jumpResidual ρ_obs y_m h_curr h_next κ t_m x =
      h_curr κ x t_m - Real.log (ρ_obs y_m x) - h_next κ x t_m := rfl

/-- The physics-informed neural smoothing loss $\mathcal{L}_{\mathrm{smooth}}(\kappa, \bm{\theta})$
(Section 3.1, lines 377–390):
$$\mathcal{L}_{\mathrm{smooth}}(\kappa, \widetilde{h}) =
\sum_{m=1}^{M_0} \left(
\mathbb{E}_{x \sim p_{\mathrm{ref}},\, t \sim \nu_m}\!\left[
\left|\partial_t \widetilde{h}_m + \mathcal{A}^{(\kappa)} \widetilde{h}_m +
\frac{1}{2}\nabla_x^\top \widetilde{h}_m\, a(x)\, \nabla_x \widetilde{h}_m\right|^2\right] +
\mathbb{E}_{x \sim p_{\mathrm{ref}}}\!\left[
\left|\widetilde{h}_m(\kappa, x, t_m) - \ln \rho_{\mathrm{obs}}(y_m \mid x) -
\widetilde{h}_{m+1}(\kappa, x, t_m^+)\right|^2\right]\right).$$
Here `h_tilde : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ` indexes the $M_0$ interval networks
`h_tilde m.castSucc` ($m \in \mathrm{Fin}\,M_0$) together with the terminal post-horizon boundary
`h_tilde (Fin.last M₀)` (typically $0$, corresponding to $w(\kappa, x, T^+) = 1$). -/
noncomputable def smoothingLoss (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (p_ref : Measure (Fin d → ℝ)) (ν_time : Fin M₀ → Measure ℝ)
    (t : Fin M₀ → ℝ) (y : Fin M₀ → Fin d₀ → ℝ)
    (h_tilde : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ) (κ : K₀) : ℝ :=
  ∑ m : Fin M₀,
    ((∫ p : (Fin d → ℝ) × ℝ,
        (logBackwardPDEResidual b σ (h_tilde m.castSucc) κ p.1 p.2) ^ 2
        ∂(p_ref.prod (ν_time m))) +
      (∫ x : Fin d → ℝ,
        (jumpResidual ρ_obs (y m) (h_tilde m.castSucc) (h_tilde m.succ) κ (t m) x) ^ 2
        ∂p_ref))

/-- Unfolding equation for `smoothingLoss`. -/
theorem smoothingLoss_def (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (p_ref : Measure (Fin d → ℝ)) (ν_time : Fin M₀ → Measure ℝ)
    (t : Fin M₀ → ℝ) (y : Fin M₀ → Fin d₀ → ℝ)
    (h_tilde : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ) (κ : K₀) :
    smoothingLoss b σ ρ_obs p_ref ν_time t y h_tilde κ =
      ∑ m : Fin M₀,
        ((∫ p : (Fin d → ℝ) × ℝ,
            (logBackwardPDEResidual b σ (h_tilde m.castSucc) κ p.1 p.2) ^ 2
            ∂(p_ref.prod (ν_time m))) +
          (∫ x : Fin d → ℝ,
            (jumpResidual ρ_obs (y m) (h_tilde m.castSucc) (h_tilde m.succ) κ (t m) x) ^ 2
            ∂p_ref)) := rfl

/-- Nonnegativity $\mathcal{L}_{\mathrm{smooth}}(\kappa, \widetilde{h}) \ge 0$ of the smoothing
loss. -/
theorem smoothingLoss_nonneg (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (p_ref : Measure (Fin d → ℝ)) (ν_time : Fin M₀ → Measure ℝ)
    (t : Fin M₀ → ℝ) (y : Fin M₀ → Fin d₀ → ℝ)
    (h_tilde : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ) (κ : K₀) :
    0 ≤ smoothingLoss b σ ρ_obs p_ref ν_time t y h_tilde κ :=
  Finset.sum_nonneg fun _ _ ↦
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- When $\widetilde{h}$ satisfies the log-backward PDE and jump conditions on every interval,
$\mathcal{L}_{\mathrm{smooth}}(\kappa, \widetilde{h}) = 0$. -/
theorem smoothingLoss_eq_zero_of_exact (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (p_ref : Measure (Fin d → ℝ)) (ν_time : Fin M₀ → Measure ℝ)
    (t : Fin M₀ → ℝ) (y : Fin M₀ → Fin d₀ → ℝ)
    (h_tilde : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ) (κ : K₀)
    (hpde : ∀ (m : Fin M₀) (x : Fin d → ℝ) (s : ℝ),
      logBackwardPDEResidual b σ (h_tilde m.castSucc) κ x s = 0)
    (hjump : ∀ (m : Fin M₀) (x : Fin d → ℝ),
      jumpResidual ρ_obs (y m) (h_tilde m.castSucc) (h_tilde m.succ) κ (t m) x = 0) :
    smoothingLoss b σ ρ_obs p_ref ν_time t y h_tilde κ = 0 := by
  rw [smoothingLoss_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  simp only [hpde m, hjump m, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, add_zero]

/-- The learned approximate conditional score function on the $m$-th observation interval
$(t_{m-1}, t_m]$ (Eq. (14), Section 3.1 line 393):
$$\widetilde{s}_{\bm{\theta}^*}(\kappa, x, t) =
\nabla_x \widetilde{h}_{\theta_m^*}(\kappa, x, t).$$ -/
noncomputable def learnedConditionalScore
    (h_tilde : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (m : Fin M₀) (κ : K₀) (x : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  spatialGrad (fun y ↦ h_tilde m.castSucc κ y t) x

/-- Unfolding equation for `learnedConditionalScore`. -/
theorem learnedConditionalScore_def
    (h_tilde : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ) (m : Fin M₀) :
    learnedConditionalScore h_tilde m =
      fun κ x t ↦ spatialGrad (fun y ↦ h_tilde m.castSucc κ y t) x := rfl

/-- Pointwise evaluation of `learnedConditionalScore`. -/
@[simp, grind =]
theorem learnedConditionalScore_apply
    (h_tilde : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (m : Fin M₀) (κ : K₀) (x : Fin d → ℝ) (t : ℝ) :
    learnedConditionalScore h_tilde m κ x t =
      spatialGrad (fun y ↦ h_tilde m.castSucc κ y t) x := rfl

/-- The cumulative tail sum of log normalizing constants
$$c_m = \sum_{k \ge m} \ln C_k$$
for $m \in \mathrm{Fin}(M_0 + 1)$ (with $c_{M_0} = 0$) from the Remark in Section 3.1
(lines 401–414). -/
noncomputable def cumLogConstShift (C : Fin M₀ → ℝ) (m : Fin (M₀ + 1)) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin M₀ ↦ m.val ≤ k.val), Real.log (C k)

/-- Unfolding equation for `cumLogConstShift`. -/
theorem cumLogConstShift_def (C : Fin M₀ → ℝ) (m : Fin (M₀ + 1)) :
    cumLogConstShift C m =
      ∑ k ∈ Finset.univ.filter (fun k : Fin M₀ ↦ m.val ≤ k.val), Real.log (C k) := rfl

/-- At the terminal index `Fin.last M₀`, `cumLogConstShift C (Fin.last M₀) = 0`. -/
@[simp]
theorem cumLogConstShift_last (C : Fin M₀ → ℝ) :
    cumLogConstShift C (Fin.last M₀) = 0 := by
  rw [cumLogConstShift_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  exact absurd hk.2 (not_le_of_gt k.isLt)

/-- Step difference identity $c_m - c_{m+1} = \ln C_m$ for `cumLogConstShift`. -/
theorem cumLogConstShift_castSucc_sub_succ (C : Fin M₀ → ℝ) (m : Fin M₀) :
    cumLogConstShift C m.castSucc - cumLogConstShift C m.succ = Real.log (C m) := by
  rw [cumLogConstShift_def, cumLogConstShift_def]
  have hfilter : Finset.univ.filter (fun k : Fin M₀ ↦ m.castSucc.val ≤ k.val) =
      insert m (Finset.univ.filter (fun k : Fin M₀ ↦ m.succ.val ≤ k.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  have hnotMem : m ∉ Finset.univ.filter (fun k : Fin M₀ ↦ m.succ.val ≤ k.val) := by
    simp [Fin.val_succ]
  rw [hfilter, Finset.sum_insert hnotMem, add_sub_cancel_right]

/-- Shifting a network family $\breve{h}_m$ by cumulative constants
$c_m = \sum_{k=m}^{M_0} \ln C_k$:
$\widetilde{h}_m(\kappa, x, t) = \breve{h}_m(\kappa, x, t) + c_m$ (Section 3.1, line 407). -/
noncomputable def shiftedLogMessageFamily (C : Fin M₀ → ℝ)
    (h_breve : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (m : Fin (M₀ + 1)) (κ : K₀) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  h_breve m κ x t + cumLogConstShift C m

/-- Pointwise evaluation of `shiftedLogMessageFamily`. -/
@[simp, grind =]
theorem shiftedLogMessageFamily_apply (C : Fin M₀ → ℝ)
    (h_breve : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (m : Fin (M₀ + 1)) (κ : K₀) (x : Fin d → ℝ) (t : ℝ) :
    shiftedLogMessageFamily C h_breve m κ x t = h_breve m κ x t + cumLogConstShift C m := rfl

/-- **Jump residual invariance under unknown multiplicative observation constants (Section 3.1
Remark, lines 401–408)**:
if $\rho_{\mathrm{obs}}(y_m \mid x) = C_m\, q_{\mathrm{obs}}(y_m \mid x)$ with $C_m > 0$ and
$q_{\mathrm{obs}}(y_m \mid x) > 0$, then shifting $\breve{h}_m$ by
$c_m = \sum_{k=m}^{M_0} \ln C_k$ leaves the jump residual at every observation time $t_m$
identically unchanged. -/
theorem jumpResidual_mul_const_shift {C : Fin M₀ → ℝ}
    {ρ_obs q_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {y : Fin M₀ → Fin d₀ → ℝ}
    (h_breve : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (m : Fin M₀) (κ : K₀) (t_m : ℝ) (x : Fin d → ℝ)
    (hC : 0 < C m) (hq : 0 < q_obs (y m) x)
    (hρ : ρ_obs (y m) x = C m * q_obs (y m) x) :
    jumpResidual ρ_obs (y m)
        (shiftedLogMessageFamily C h_breve m.castSucc)
        (shiftedLogMessageFamily C h_breve m.succ) κ t_m x =
      jumpResidual q_obs (y m) (h_breve m.castSucc) (h_breve m.succ) κ t_m x := by
  simp only [jumpResidual_apply, shiftedLogMessageFamily_apply, hρ,
    Real.log_mul hC.ne' hq.ne']
  have hdiff := cumLogConstShift_castSucc_sub_succ C m
  linarith

/-- **Smoothing loss invariance under unknown multiplicative observation constants (Section 3.1
Remark, lines 401–408)**:
if $\rho_{\mathrm{obs}}(y_m \mid x) = C_m\, q_{\mathrm{obs}}(y_m \mid x)$ with $C_m > 0$ and
$q_{\mathrm{obs}}(y_m \mid x) > 0$, then the total smoothing loss $\mathcal{L}_{\mathrm{smooth}}$
evaluated on the shifted network family $\widetilde{h}_m = \breve{h}_m + c_m$ with
$\rho_{\mathrm{obs}}$ equals the smoothing loss evaluated on $\breve{h}_m$ with $q_{\mathrm{obs}}$.
-/
theorem smoothingLoss_mul_const_shift (b : K₀ → (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {C : Fin M₀ → ℝ} {ρ_obs q_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    (p_ref : Measure (Fin d → ℝ)) (ν_time : Fin M₀ → Measure ℝ)
    (t : Fin M₀ → ℝ) (y : Fin M₀ → Fin d₀ → ℝ)
    (h_breve : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ) (κ : K₀)
    (hC : ∀ m : Fin M₀, 0 < C m)
    (hq : ∀ (m : Fin M₀) (x : Fin d → ℝ), 0 < q_obs (y m) x)
    (hρ : ∀ (m : Fin M₀) (x : Fin d → ℝ), ρ_obs (y m) x = C m * q_obs (y m) x) :
    smoothingLoss b σ ρ_obs p_ref ν_time t y (shiftedLogMessageFamily C h_breve) κ =
      smoothingLoss b σ q_obs p_ref ν_time t y h_breve κ := by
  simp only [smoothingLoss_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hsh : shiftedLogMessageFamily C h_breve m.castSucc =
        fun κ' x' s ↦ h_breve m.castSucc κ' x' s + cumLogConstShift C m.castSucc := rfl
    dsimp only
    rw [hsh, logBackwardPDEResidual_add_const]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [jumpResidual_mul_const_shift h_breve m κ (t m) x (hC m) (hq m x) (hρ m x)]

/-- **Invariance of the learned conditional score field under additive log-constant shifts
(Section 3.1 Remark, lines 408–414)**:
for every interval $m \in \mathrm{Fin}\,M_0$, state $x \in \mathbb{R}^d$, and time $t$,
$$\nabla_x \widetilde{h}_{\theta_m^*}(\kappa, x, t) =
\nabla_x \breve{h}_{\breve{\theta}_m^*}(\kappa, x, t).$$ -/
theorem learnedConditionalScore_add_const (C : Fin M₀ → ℝ)
    (h_breve : Fin (M₀ + 1) → K₀ → (Fin d → ℝ) → ℝ → ℝ)
    (m : Fin M₀) (κ : K₀) (x : Fin d → ℝ) (t : ℝ) :
    learnedConditionalScore (shiftedLogMessageFamily C h_breve) m κ x t =
      learnedConditionalScore h_breve m κ x t := by
  simp [learnedConditionalScore_apply, shiftedLogMessageFamily_apply]

end SmoothingLossAndInvariance

end Papers.arxiv_2605_05606
