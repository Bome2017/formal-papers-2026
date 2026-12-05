module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Ting Chiu, Siu Wun Cheung, Ulisses
   Braga-Neto, Chak Shing Lee, Rui Peng Li, "Free-RBF-KAN: Kolmogorov-Arnold Networks with
   Adaptive Radial Basis Functions for Efficient Function Learning", arXiv:2601.07760 (v3),
   https://arxiv.org/abs/2601.07760. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2601_07760.Architecture
public import Papers.arxiv_2601_07760.RbfKanUniversal

/-!
# Benchmark Target Functions, Empirical Losses, and Exact PDE Solutions

This module formalizes the mathematical benchmark targets, empirical training losses (on the
canonical `NeuralNetwork.dataLoss` and `NeuralNetwork.pinnLoss` functionals from
`PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed`), empirical Neural Tangent Kernel
(NTK) Gram matrix (as a `Matrix (Fin n) (Fin n) ℝ` with `Matrix.IsSymm` and `Matrix.PosSemidef`),
exact analytical PDE solutions, and DeepONet operator smoothness studied in Section 5 (`arxiv.tex`)
of Chiu et al. (`arXiv:2601.07760v3`) under standard Lean axioms:

1. **Function approximation benchmarks (Sections 5.1–5.2)**:
   - Nonsmooth 2D target function `nonsmoothTarget2D` (defined on $(0, 1)^2$, `arxiv.tex:416-420`)
     and its continuity on $\mathbb{R}^2$ and $[0, 1]^2$ (covering $(0, 1)^2$).
   - Multiscale 1D target function `multiscaleTarget1D` (Section 5.2 Eq. (10)),
     its $C^n$ smoothness, continuity, and homogeneous endpoint values at $x = 0$ and $x = 1$.
   - Empirical mean squared error (MSE) regression loss `mseLoss` (`arxiv.tex:514`, canonical
     `NeuralNetwork.dataLoss`), its nonnegativity, and its exact vanishing characterization.
2. **Spectral bias / Neural Tangent Kernel (Section 5.2)**:
   - Empirical NTK Gram matrix `empiricalNtkMatrix` ($J J^\top$), symmetry (`Matrix.IsSymm`),
     sum-of-squares quadratic-form identity, and positive semidefiniteness (`Matrix.PosSemidef`).
3. **Physics-Informed Neural Network (PINN) loss and PDE benchmarks (Section 5.4)**:
   - Strong-form empirical PINN composite residual loss `pinnLoss` (`arxiv.tex:726`, canonical
     `NeuralNetwork.pinnLoss`), its nonnegativity, and its exact vanishing characterization.
   - 1D space-time heat conduction PDE exact analytical solution `heatExactSol` (Section 5.4.1,
     generalized from $K = 50$), time and second-order spatial derivatives, PDE residual vanishing
     (`heatPdeResidual_heatExactSol`, `heatPdeResidual_50`), initial/Dirichlet boundary
     conditions, and vanishing PINN loss (`pinnLoss_heatExactSol_eq_zero`).
   - 2D Helmholtz PDE exact analytical solution `helmholtzExactSol` (Section 5.4.2, generalized
     from $a_1 = a_2 = k = 1$ on $\Omega = (-3, 3)^2$), sinusoidal forcing `helmholtzForcing`,
     second-order partial derivatives, PDE residual vanishing
     (`helmholtzPdeResidual_helmholtzExactSol`), homogeneous Dirichlet boundary conditions on
     $\partial([-3, 3]^2)$ (`helmholtzExactSol_boundary_eq_zero`), and vanishing PINN loss
     (`pinnLoss_helmholtzExactSol_eq_zero`).
4. **DeepONet Reaction-Diffusion operator learning (Section 5.5, Eq. (13) `\label{eq:rd}`)**:
   - 1D nonlinear reaction-diffusion PDE residual `reactionDiffusionResidual`, exact solution
     verification (`reactionDiffusionResidual_exact` and `reactionDiffusionResidual_exact_v3`
     for $D = 1/100, k = 1/100$), and $C^n$ spatiotemporal smoothness of `RbfKanDeepONet.eval`
     (`contDiff_rbfKanDeepONet_eval`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_07760

/-! ### 1. Sections 5.1–5.2: Function Approximation Benchmarks -/

/-- The nonsmooth 2D benchmark function from Section 5.1 (`arxiv.tex:416-420`), defined for
$(x_0, x_1) \in (0, 1)^2$:
$f(x_0, x_1) = \cos(4\pi x_0) + \sin(\pi x_1) + \sin(2\pi x_1) + |\sin(3\pi x_1^2)|$. -/
noncomputable def nonsmoothTarget2D (x : Fin 2 → ℝ) : ℝ :=
  Real.cos (4 * Real.pi * x 0) + Real.sin (Real.pi * x 1) + Real.sin (2 * Real.pi * x 1) +
    |Real.sin (3 * Real.pi * (x 1) ^ 2)|

lemma nonsmoothTarget2D_apply (x : Fin 2 → ℝ) :
    nonsmoothTarget2D x =
      Real.cos (4 * Real.pi * x 0) + Real.sin (Real.pi * x 1) + Real.sin (2 * Real.pi * x 1) +
        |Real.sin (3 * Real.pi * (x 1) ^ 2)| := by
  rfl

/-- `nonsmoothTarget2D` is continuous on $\mathbb{R}^2$. -/
theorem continuous_nonsmoothTarget2D : Continuous nonsmoothTarget2D := by
  unfold nonsmoothTarget2D
  fun_prop

/-- `nonsmoothTarget2D` is continuous on $[0, 1]^2$ (covering $(0, 1)^2$ in Section 5.1,
`arxiv.tex:416-420`). -/
theorem continuousOn_nonsmoothTarget2D_Icc :
    ContinuousOn nonsmoothTarget2D {x : Fin 2 → ℝ | ∀ p, x p ∈ Set.Icc (0 : ℝ) 1} :=
  continuous_nonsmoothTarget2D.continuousOn

/-- The multiscale 1D benchmark function from Section 5.2 Eq. (10) (`\label{eq:f}`,
`arxiv.tex:502-505`):
$f(x) = \frac{1}{10} \sin(50\pi x) + \sin(2\pi x)$. -/
noncomputable def multiscaleTarget1D (x : ℝ) : ℝ :=
  (1 / 10 : ℝ) * Real.sin (50 * Real.pi * x) + Real.sin (2 * Real.pi * x)

lemma multiscaleTarget1D_apply (x : ℝ) :
    multiscaleTarget1D x =
      (1 / 10 : ℝ) * Real.sin (50 * Real.pi * x) + Real.sin (2 * Real.pi * x) := by
  rfl

/-- Vector-input wrapper for `multiscaleTarget1D` on `Fin 1 → ℝ`. -/
noncomputable def multiscaleTarget1DVec (x : Fin 1 → ℝ) : ℝ :=
  multiscaleTarget1D (x 0)

@[simp, grind =]
lemma multiscaleTarget1DVec_apply (x : Fin 1 → ℝ) :
    multiscaleTarget1DVec x = multiscaleTarget1D (x 0) := by
  rfl

/-- `multiscaleTarget1D` is $C^n$-smooth for every regularity order $n$. -/
theorem contDiff_multiscaleTarget1D {n : WithTop ℕ∞} : ContDiff ℝ n multiscaleTarget1D := by
  unfold multiscaleTarget1D
  fun_prop

/-- `multiscaleTarget1D` is continuous on $\mathbb{R}$. -/
theorem continuous_multiscaleTarget1D : Continuous multiscaleTarget1D :=
  (contDiff_multiscaleTarget1D (n := 1)).continuous

/-- `multiscaleTarget1DVec` is continuous on `Fin 1 → ℝ`. -/
theorem continuous_multiscaleTarget1DVec : Continuous multiscaleTarget1DVec :=
  continuous_multiscaleTarget1D.comp (continuous_apply 0)

/-- `multiscaleTarget1D` vanishes at $x = 0$. -/
@[simp]
theorem multiscaleTarget1D_zero : multiscaleTarget1D 0 = 0 := by
  simp [multiscaleTarget1D]

/-- `multiscaleTarget1D` vanishes at $x = 1$. -/
@[simp]
theorem multiscaleTarget1D_one : multiscaleTarget1D 1 = 0 := by
  unfold multiscaleTarget1D
  have h50 : Real.sin (50 * Real.pi * 1) = 0 := by
    simpa using Real.sin_int_mul_pi (50 : ℤ)
  have h2 : Real.sin (2 * Real.pi * 1) = 0 := by
    simp
  rw [h50, h2]
  ring

/-- Empirical mean squared error (MSE) regression loss from Section 5.2 (`arxiv.tex:514`) via
the canonical `NeuralNetwork.dataLoss` functional:
$\mathcal{L}(\hat{u}) = \frac{1}{N_d} \sum_{i=1}^{N_d} (\hat{u}(x_i) - y_i)^2$. -/
noncomputable abbrev mseLoss {α : Type*} {N_d : ℕ}
    (u_hat : α → ℝ) (x : Fin N_d → α) (y : Fin N_d → ℝ) : ℝ :=
  NeuralNetwork.dataLoss x y u_hat

/-- Explicit sum-of-squares expansion of `mseLoss` matching the Section 5.2 MSE training loss
(`arxiv.tex:514`). -/
theorem mseLoss_eq_sum_sq {α : Type*} {N_d : ℕ}
    (u_hat : α → ℝ) (x : Fin N_d → α) (y : Fin N_d → ℝ) :
    mseLoss u_hat x y = (N_d : ℝ)⁻¹ * ∑ i : Fin N_d, (u_hat (x i) - y i) ^ 2 := by
  rw [mseLoss, NeuralNetwork.dataLoss_def, Fintype.card_fin, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- `mseLoss` is always nonnegative. -/
theorem mseLoss_nonneg {α : Type*} {N_d : ℕ}
    (u_hat : α → ℝ) (x : Fin N_d → α) (y : Fin N_d → ℝ) :
    0 ≤ mseLoss u_hat x y :=
  NeuralNetwork.dataLoss_nonneg x y u_hat

/-- For $N_d > 0$, `mseLoss` vanishes iff $\hat{u}(x_i) = y_i$ for all $i$. -/
theorem mseLoss_eq_zero_iff {α : Type*} {N_d : ℕ} (hN : 0 < N_d)
    (u_hat : α → ℝ) (x : Fin N_d → α) (y : Fin N_d → ℝ) :
    mseLoss u_hat x y = 0 ↔ ∀ i : Fin N_d, u_hat (x i) = y i := by
  have : Nonempty (Fin N_d) := ⟨⟨0, hN⟩⟩
  exact NeuralNetwork.dataLoss_eq_zero_iff x y u_hat

/-! ### 2. Section 5.2: Empirical Neural Tangent Kernel (NTK) Spectral Analysis -/

/-- Empirical Neural Tangent Kernel (NTK) Gram matrix
$\Theta = J J^\top \in \mathbb{R}^{n \times n}$, with entries
$\Theta_{i,j} = \sum_{p=1}^P J_{i,p} J_{j,p}$ for the parameter Jacobian
$J_{i,p} = \frac{\partial f(x_i; \theta)}{\partial \theta_p}$ across $n$ sample points and $P$
trainable parameters (Section 5.2, `arxiv.tex:498-525`). -/
def empiricalNtkMatrix {n P : ℕ} (J : Matrix (Fin n) (Fin P) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  J * J.transpose

lemma empiricalNtkMatrix_def {n P : ℕ} (J : Matrix (Fin n) (Fin P) ℝ) :
    empiricalNtkMatrix J = J * J.transpose := by
  rfl

/-- Entrywise expansion $\Theta_{i,j} = \sum_{p=1}^P J_{i,p} J_{j,p}$. -/
lemma empiricalNtkMatrix_apply {n P : ℕ} (J : Matrix (Fin n) (Fin P) ℝ) (i j : Fin n) :
    empiricalNtkMatrix J i j = ∑ p : Fin P, J i p * J j p := by
  simp [empiricalNtkMatrix, Matrix.mul_apply]

/-- The empirical NTK Gram matrix is symmetric in Mathlib's `Matrix.IsSymm` sense:
$(J J^\top)^\top = J J^\top$. -/
theorem empiricalNtkMatrix_isSymm {n P : ℕ} (J : Matrix (Fin n) (Fin P) ℝ) :
    (empiricalNtkMatrix J).IsSymm := by
  rw [Matrix.IsSymm, empiricalNtkMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Entrywise symmetry of the empirical NTK Gram matrix: $\Theta_{i,j} = \Theta_{j,i}$. -/
theorem empiricalNtkMatrix_symm {n P : ℕ} (J : Matrix (Fin n) (Fin P) ℝ) (i j : Fin n) :
    empiricalNtkMatrix J i j = empiricalNtkMatrix J j i := by
  simpa [Matrix.transpose_apply] using
    congrFun (congrFun (empiricalNtkMatrix_isSymm J) j) i

/-- Algebraic factorization of the empirical NTK quadratic form:
$\sum_{i,j=1}^n v_i \Theta_{i,j} v_j = \sum_{p=1}^P (\sum_{i=1}^n v_i J_{i,p})^2$. -/
theorem empiricalNtkMatrix_quadForm_eq_sum_sq {n P : ℕ} (J : Matrix (Fin n) (Fin P) ℝ)
    (v : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, v i * empiricalNtkMatrix J i j * v j) =
      ∑ p : Fin P, (∑ i : Fin n, v i * J i p) ^ 2 := by
  simp_rw [empiricalNtkMatrix_apply]
  calc
    (∑ i : Fin n, ∑ j : Fin n, v i * (∑ p : Fin P, J i p * J j p) * v j)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin P, (v i * J i p) * (v j * J j p) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ = ∑ i : Fin n, ∑ p : Fin P, ∑ j : Fin n, (v i * J i p) * (v j * J j p) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ p : Fin P, ∑ i : Fin n, ∑ j : Fin n, (v i * J i p) * (v j * J j p) :=
        Finset.sum_comm
    _ = ∑ p : Fin P, (∑ i : Fin n, v i * J i p) ^ 2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- The empirical NTK Gram matrix is positive semidefinite as a quadratic form:
$\sum_{i,j=1}^n v_i \Theta_{i,j} v_j \ge 0$ for every vector $v \in \mathbb{R}^n$
(Section 5.2, `arxiv.tex:498-525`). -/
theorem empiricalNtkMatrix_quadForm_nonneg {n P : ℕ} (J : Matrix (Fin n) (Fin P) ℝ)
    (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * empiricalNtkMatrix J i j * v j := by
  rw [empiricalNtkMatrix_quadForm_eq_sum_sq]
  exact Finset.sum_nonneg fun p _ ↦ sq_nonneg _

/-- The empirical NTK Gram matrix `empiricalNtkMatrix J` is positive semidefinite in Mathlib's
canonical `Matrix.PosSemidef` sense (Section 5.2, `arxiv.tex:498-525`). -/
theorem empiricalNtkMatrix_posSemidef {n P : ℕ} (J : Matrix (Fin n) (Fin P) ℝ) :
    (empiricalNtkMatrix J).PosSemidef := by
  rw [empiricalNtkMatrix_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    Matrix.posSemidef_conjTranspose_mul_self J.transpose

/-! ### 3. Section 5.4: Physics-Informed Neural Networks (PINNs) and Exact PDE Solutions -/

/-- Strong-form empirical Physics-Informed Neural Network (PINN) composite residual loss from
Section 5.4 (`arxiv.tex:726`) for $\mathcal{N}[u] = f$ in $\Omega$ and $\mathcal{B}[u] = g$ on
$\partial\Omega$, via the canonical `NeuralNetwork.pinnLoss` functional:
$\mathcal{L}_{\mathrm{PINN}}(u) = \frac{\lambda_r}{N_r} \sum_{n=1}^{N_r}
  (\mathcal{N}[u](x_{r,n}) - f(x_{r,n}))^2 + \frac{\lambda_b}{N_b} \sum_{n=1}^{N_b}
  (\mathcal{B}[u](x_{b,n}) - g(x_{b,n}))^2$. -/
noncomputable abbrev pinnLoss {D : Type*} {N_r N_b : ℕ}
    (lam_r lam_b : ℝ) (N_op : (D → ℝ) → D → ℝ) (f : D → ℝ)
    (B_op : (D → ℝ) → D → ℝ) (g : D → ℝ)
    (x_r : Fin N_r → D) (x_b : Fin N_b → D) (u : D → ℝ) : ℝ :=
  NeuralNetwork.pinnLoss lam_r lam_b N_op f B_op g x_r x_b u

/-- Explicit sum-of-squares expansion of `pinnLoss` for the Section 5.4 composite residual loss
(`arxiv.tex:726`, $\mathcal{N}[u] = f$ in $\Omega$, $\mathcal{B}[u] = g$ on $\partial\Omega$). -/
theorem pinnLoss_eq_sum_sq {D : Type*} {N_r N_b : ℕ}
    (lam_r lam_b : ℝ) (N_op : (D → ℝ) → D → ℝ) (f : D → ℝ)
    (B_op : (D → ℝ) → D → ℝ) (g : D → ℝ)
    (x_r : Fin N_r → D) (x_b : Fin N_b → D) (u : D → ℝ) :
    pinnLoss lam_r lam_b N_op f B_op g x_r x_b u =
      (lam_r / (N_r : ℝ)) * ∑ n : Fin N_r, (N_op u (x_r n) - f (x_r n)) ^ 2 +
        (lam_b / (N_b : ℝ)) * ∑ n : Fin N_b, (B_op u (x_b n) - g (x_b n)) ^ 2 := by
  rw [pinnLoss, NeuralNetwork.pinnLoss_def, NeuralNetwork.physicsLoss_def,
    NeuralNetwork.boundaryLoss_def, Fintype.card_fin, Fintype.card_fin]
  have h1 : ∑ n : Fin N_r, ‖NeuralNetwork.physicsResidual N_op f u (x_r n)‖ ^ 2 =
      ∑ n : Fin N_r, (N_op u (x_r n) - f (x_r n)) ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs, sq_abs]
  have h2 : ∑ n : Fin N_b, ‖B_op u (x_b n) - g (x_b n)‖ ^ 2 =
      ∑ n : Fin N_b, (B_op u (x_b n) - g (x_b n)) ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [h1, h2]
  ring

/-- For $\lambda_r, \lambda_b \ge 0$, `pinnLoss` is nonnegative. -/
theorem pinnLoss_nonneg {D : Type*} {N_r N_b : ℕ}
    {lam_r lam_b : ℝ} (hlam_r : 0 ≤ lam_r) (hlam_b : 0 ≤ lam_b)
    (N_op : (D → ℝ) → D → ℝ) (f : D → ℝ) (B_op : (D → ℝ) → D → ℝ) (g : D → ℝ)
    (x_r : Fin N_r → D) (x_b : Fin N_b → D) (u : D → ℝ) :
    0 ≤ pinnLoss lam_r lam_b N_op f B_op g x_r x_b u :=
  NeuralNetwork.pinnLoss_nonneg hlam_r hlam_b N_op f B_op g x_r x_b u

/-- For $\lambda_r, \lambda_b > 0$ and $N_r, N_b > 0$, `pinnLoss` vanishes iff all interior
residuals and boundary errors vanish. -/
theorem pinnLoss_eq_zero_iff {D : Type*} {N_r N_b : ℕ}
    {lam_r lam_b : ℝ} (hlam_r : 0 < lam_r) (hlam_b : 0 < lam_b)
    (hN_r : 0 < N_r) (hN_b : 0 < N_b)
    (N_op : (D → ℝ) → D → ℝ) (f : D → ℝ) (B_op : (D → ℝ) → D → ℝ) (g : D → ℝ)
    (x_r : Fin N_r → D) (x_b : Fin N_b → D) (u : D → ℝ) :
    pinnLoss lam_r lam_b N_op f B_op g x_r x_b u = 0 ↔
      (∀ n : Fin N_r, N_op u (x_r n) = f (x_r n)) ∧
        (∀ n : Fin N_b, B_op u (x_b n) = g (x_b n)) := by
  have : Nonempty (Fin N_r) := ⟨⟨0, hN_r⟩⟩
  have : Nonempty (Fin N_b) := ⟨⟨0, hN_b⟩⟩
  exact NeuralNetwork.pinnLoss_eq_zero_iff hlam_r hlam_b N_op f B_op g x_r x_b u

/-- Exact PDE and boundary satisfaction implies vanishing `pinnLoss`. -/
theorem pinnLoss_eq_zero_of_exact {D : Type*} {N_r N_b : ℕ}
    (lam_r lam_b : ℝ) (N_op : (D → ℝ) → D → ℝ) (f : D → ℝ)
    (B_op : (D → ℝ) → D → ℝ) (g : D → ℝ)
    (x_r : Fin N_r → D) (x_b : Fin N_b → D) (u : D → ℝ)
    (hres : ∀ n : Fin N_r, N_op u (x_r n) = f (x_r n))
    (hbnd : ∀ n : Fin N_b, B_op u (x_b n) = g (x_b n)) :
    pinnLoss lam_r lam_b N_op f B_op g x_r x_b u = 0 := by
  rw [pinnLoss, NeuralNetwork.pinnLoss_def,
    NeuralNetwork.physicsLoss_eq_zero_of_exact N_op f x_r hres,
    NeuralNetwork.boundaryLoss_eq_zero_of_exact B_op g x_b hbnd]
  ring

/-- Exact analytical solution to the multiscale heat conduction problem in Section 5.4.1
(`arxiv.tex:832-844`, generalized from the paper's specialization $K = 50$):
$u(x, t) = e^{-t} \sin(K \pi x)$. -/
noncomputable def heatExactSol (K : ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-t) * Real.sin (K * Real.pi * x)

lemma heatExactSol_apply (K x t : ℝ) :
    heatExactSol K x t = Real.exp (-t) * Real.sin (K * Real.pi * x) := by
  rfl

/-- Pointwise strong-form PDE residual for the 1D heat conduction equation in Section 5.4.1
(`arxiv.tex:832-844`, specializing to the paper's PDE when $K = 50$):
$\mathcal{R}_{\mathrm{heat}}(u)(x, t) = u_t(x, t) - \frac{1}{(K\pi)^2} u_{xx}(x, t)$. -/
noncomputable def heatPdeResidual (K : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (u x) t -
    (1 / (K * Real.pi) ^ 2) * deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x

lemma heatPdeResidual_apply (K : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    heatPdeResidual K u x t =
      deriv (u x) t -
        (1 / (K * Real.pi) ^ 2) * deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x := by
  rfl

/-- Time derivative of `heatExactSol` via `HasDerivAt`. -/
theorem hasDerivAt_heatExactSol_time (K x t : ℝ) :
    HasDerivAt (heatExactSol K x) (-heatExactSol K x t) t := by
  unfold heatExactSol
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    convert (hasDerivAt_neg t).exp using 1
    ring
  simpa [neg_mul] using hexp.mul_const (Real.sin (K * Real.pi * x))

@[simp]
theorem deriv_heatExactSol_time (K x t : ℝ) :
    deriv (heatExactSol K x) t = -heatExactSol K x t :=
  (hasDerivAt_heatExactSol_time K x t).deriv

/-- First spatial derivative of `heatExactSol` via `HasDerivAt`. -/
theorem hasDerivAt_heatExactSol_space (K x t : ℝ) :
    HasDerivAt (fun x' ↦ heatExactSol K x' t)
      ((K * Real.pi) * Real.exp (-t) * Real.cos (K * Real.pi * x)) x := by
  unfold heatExactSol
  have hlin : HasDerivAt (fun x' : ℝ ↦ K * Real.pi * x') (K * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (K * Real.pi)
  have hsin :
      HasDerivAt (fun x' : ℝ ↦ Real.sin (K * Real.pi * x'))
        (Real.cos (K * Real.pi * x) * (K * Real.pi)) x :=
    (Real.hasDerivAt_sin (K * Real.pi * x)).comp x hlin
  have hmul := hsin.const_mul (Real.exp (-t))
  convert hmul using 1
  ring

@[simp]
theorem deriv_heatExactSol_space (K x t : ℝ) :
    deriv (fun x' ↦ heatExactSol K x' t) x =
      (K * Real.pi) * Real.exp (-t) * Real.cos (K * Real.pi * x) :=
  (hasDerivAt_heatExactSol_space K x t).deriv

/-- Second spatial derivative of `heatExactSol`: $u_{xx}(x, t) = -(K\pi)^2 u(x, t)$. -/
theorem deriv2_heatExactSol_space (K x t : ℝ) :
    deriv (fun x' ↦ deriv (fun x'' ↦ heatExactSol K x'' t) x') x =
      -(K * Real.pi) ^ 2 * heatExactSol K x t := by
  have hfun :
      (fun x' ↦ deriv (fun x'' ↦ heatExactSol K x'' t) x') =
        fun x' ↦ (K * Real.pi) * Real.exp (-t) * Real.cos (K * Real.pi * x') :=
    funext fun x' ↦ deriv_heatExactSol_space K x' t
  rw [hfun]
  have hlin : HasDerivAt (fun x' : ℝ ↦ K * Real.pi * x') (K * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (K * Real.pi)
  have hcos :
      HasDerivAt (fun x' : ℝ ↦ Real.cos (K * Real.pi * x'))
        (-Real.sin (K * Real.pi * x) * (K * Real.pi)) x :=
    (Real.hasDerivAt_cos (K * Real.pi * x)).comp x hlin
  have hmul := hcos.const_mul ((K * Real.pi) * Real.exp (-t))
  rw [hmul.deriv]
  unfold heatExactSol
  ring

/-- For $K \neq 0$, $u(x, t) = e^{-t} \sin(K\pi x)$ identically satisfies the heat conduction PDE
$u_t - \frac{1}{(K\pi)^2} u_{xx} = 0$. -/
theorem heatPdeResidual_heatExactSol {K : ℝ} (hK : K ≠ 0) (x t : ℝ) :
    heatPdeResidual K (heatExactSol K) x t = 0 := by
  unfold heatPdeResidual
  rw [deriv_heatExactSol_time, deriv2_heatExactSol_space]
  have hKpi : (K * Real.pi) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero hK Real.pi_ne_zero)
  field_simp [hKpi]
  ring

@[simp]
theorem heatExactSol_init (K x : ℝ) :
    heatExactSol K x 0 = Real.sin (K * Real.pi * x) := by
  simp [heatExactSol]

@[simp]
theorem heatExactSol_zero_left (K t : ℝ) :
    heatExactSol K 0 t = 0 := by
  simp [heatExactSol]

@[simp]
theorem heatExactSol_one_right (m : ℤ) (t : ℝ) :
    heatExactSol (m : ℝ) 1 t = 0 := by
  unfold heatExactSol
  have hsin : Real.sin ((m : ℝ) * Real.pi * 1) = 0 := by simp
  rw [hsin, mul_zero]

theorem heatExactSol_50_one_right (t : ℝ) :
    heatExactSol 50 1 t = 0 := by
  simpa using heatExactSol_one_right 50 t

theorem heatPdeResidual_50 (x t : ℝ) :
    heatPdeResidual 50 (heatExactSol 50) x t = 0 :=
  heatPdeResidual_heatExactSol (by norm_num) x t

/-- Exact analytical solution to the 2D Helmholtz problem in Section 5.4.2 (`arxiv.tex:899-918`,
generalized from $a_1 = a_2 = k = 1$ on $\Omega = (-3, 3)^2$):
$u(x, y) = \sin(a_1 \pi x) \sin(a_2 \pi y)$. -/
noncomputable def helmholtzExactSol (a₁ a₂ : ℝ) (x y : ℝ) : ℝ :=
  Real.sin (a₁ * Real.pi * x) * Real.sin (a₂ * Real.pi * y)

lemma helmholtzExactSol_apply (a₁ a₂ x y : ℝ) :
    helmholtzExactSol a₁ a₂ x y = Real.sin (a₁ * Real.pi * x) * Real.sin (a₂ * Real.pi * y) := by
  rfl

/-- Sinusoidal forcing term $q(x, y)$ for the 2D Helmholtz problem in Section 5.4.2
(`arxiv.tex:899-918`, specializing to $a_1 = a_2 = k = 1$ on
$\Omega = (-3, 3)^2$):
$q(x, y) = (k^2 - (a_1\pi)^2 - (a_2\pi)^2) \sin(a_1 \pi x) \sin(a_2 \pi y)$. -/
noncomputable def helmholtzForcing (a₁ a₂ k : ℝ) (x y : ℝ) : ℝ :=
  (k ^ 2 - (a₁ * Real.pi) ^ 2 - (a₂ * Real.pi) ^ 2) *
    Real.sin (a₁ * Real.pi * x) * Real.sin (a₂ * Real.pi * y)

lemma helmholtzForcing_apply (a₁ a₂ k x y : ℝ) :
    helmholtzForcing a₁ a₂ k x y =
      (k ^ 2 - (a₁ * Real.pi) ^ 2 - (a₂ * Real.pi) ^ 2) *
        Real.sin (a₁ * Real.pi * x) * Real.sin (a₂ * Real.pi * y) := by
  rfl

/-- Algebraic equivalence of `helmholtzForcing` with its unfactored three-term expansion
(Section 5.4.2, `arxiv.tex:899-918`). -/
theorem helmholtzForcing_eq_expanded (a₁ a₂ k x y : ℝ) :
    helmholtzForcing a₁ a₂ k x y =
      -(a₁ * Real.pi) ^ 2 * Real.sin (a₁ * Real.pi * x) * Real.sin (a₂ * Real.pi * y) -
        (a₂ * Real.pi) ^ 2 * Real.sin (a₁ * Real.pi * x) * Real.sin (a₂ * Real.pi * y) +
        k ^ 2 * Real.sin (a₁ * Real.pi * x) * Real.sin (a₂ * Real.pi * y) := by
  unfold helmholtzForcing
  ring

/-- Pointwise strong-form PDE residual for the 2D Helmholtz equation in Section 5.4.2
(`arxiv.tex:899-918`, specializing to $a_1 = a_2 = k = 1$ on
$\Omega = (-3, 3)^2$):
$\mathcal{R}_{\mathrm{Helmholtz}}(u)(x, y) =
  u_{xx}(x, y) + u_{yy}(x, y) + k^2 u(x, y) - q(x, y)$. -/
noncomputable def helmholtzPdeResidual (a₁ a₂ k : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' ↦ deriv (fun x'' ↦ u x'' y) x') x +
    deriv (fun y' ↦ deriv (fun y'' ↦ u x y'') y') y +
    k ^ 2 * u x y - helmholtzForcing a₁ a₂ k x y

lemma helmholtzPdeResidual_apply (a₁ a₂ k : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    helmholtzPdeResidual a₁ a₂ k u x y =
      deriv (fun x' ↦ deriv (fun x'' ↦ u x'' y) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ u x y'') y') y +
        k ^ 2 * u x y - helmholtzForcing a₁ a₂ k x y := by
  rfl

@[simp]
theorem deriv_helmholtzExactSol_x (a₁ a₂ x y : ℝ) :
    deriv (fun x' ↦ helmholtzExactSol a₁ a₂ x' y) x =
      (a₁ * Real.pi) * Real.cos (a₁ * Real.pi * x) * Real.sin (a₂ * Real.pi * y) := by
  unfold helmholtzExactSol
  have hlin : HasDerivAt (fun x' : ℝ ↦ a₁ * Real.pi * x') (a₁ * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (a₁ * Real.pi)
  have hsin :
      HasDerivAt (fun x' : ℝ ↦ Real.sin (a₁ * Real.pi * x'))
        (Real.cos (a₁ * Real.pi * x) * (a₁ * Real.pi)) x :=
    (Real.hasDerivAt_sin (a₁ * Real.pi * x)).comp x hlin
  have hmul := hsin.mul_const (Real.sin (a₂ * Real.pi * y))
  rw [hmul.deriv]
  ring

theorem deriv2_helmholtzExactSol_x (a₁ a₂ x y : ℝ) :
    deriv (fun x' ↦ deriv (fun x'' ↦ helmholtzExactSol a₁ a₂ x'' y) x') x =
      -(a₁ * Real.pi) ^ 2 * helmholtzExactSol a₁ a₂ x y := by
  have hfun :
      (fun x' ↦ deriv (fun x'' ↦ helmholtzExactSol a₁ a₂ x'' y) x') =
        fun x' ↦ (a₁ * Real.pi) * Real.cos (a₁ * Real.pi * x') * Real.sin (a₂ * Real.pi * y) :=
    funext fun x' ↦ deriv_helmholtzExactSol_x a₁ a₂ x' y
  rw [hfun]
  have hlin : HasDerivAt (fun x' : ℝ ↦ a₁ * Real.pi * x') (a₁ * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (a₁ * Real.pi)
  have hcos :
      HasDerivAt (fun x' : ℝ ↦ Real.cos (a₁ * Real.pi * x'))
        (-Real.sin (a₁ * Real.pi * x) * (a₁ * Real.pi)) x :=
    (Real.hasDerivAt_cos (a₁ * Real.pi * x)).comp x hlin
  have hmul := (hcos.const_mul (a₁ * Real.pi)).mul_const (Real.sin (a₂ * Real.pi * y))
  rw [hmul.deriv]
  unfold helmholtzExactSol
  ring

@[simp]
theorem deriv_helmholtzExactSol_y (a₁ a₂ x y : ℝ) :
    deriv (fun y' ↦ helmholtzExactSol a₁ a₂ x y') y =
      (a₂ * Real.pi) * Real.sin (a₁ * Real.pi * x) * Real.cos (a₂ * Real.pi * y) := by
  unfold helmholtzExactSol
  have hlin : HasDerivAt (fun y' : ℝ ↦ a₂ * Real.pi * y') (a₂ * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul (a₂ * Real.pi)
  have hsin :
      HasDerivAt (fun y' : ℝ ↦ Real.sin (a₂ * Real.pi * y'))
        (Real.cos (a₂ * Real.pi * y) * (a₂ * Real.pi)) y :=
    (Real.hasDerivAt_sin (a₂ * Real.pi * y)).comp y hlin
  have hmul := hsin.const_mul (Real.sin (a₁ * Real.pi * x))
  rw [hmul.deriv]
  ring

theorem deriv2_helmholtzExactSol_y (a₁ a₂ x y : ℝ) :
    deriv (fun y' ↦ deriv (fun y'' ↦ helmholtzExactSol a₁ a₂ x y'') y') y =
      -(a₂ * Real.pi) ^ 2 * helmholtzExactSol a₁ a₂ x y := by
  have hfun :
      (fun y' ↦ deriv (fun y'' ↦ helmholtzExactSol a₁ a₂ x y'') y') =
        fun y' ↦ (a₂ * Real.pi) * Real.sin (a₁ * Real.pi * x) * Real.cos (a₂ * Real.pi * y') :=
    funext fun y' ↦ deriv_helmholtzExactSol_y a₁ a₂ x y'
  rw [hfun]
  have hlin : HasDerivAt (fun y' : ℝ ↦ a₂ * Real.pi * y') (a₂ * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul (a₂ * Real.pi)
  have hcos :
      HasDerivAt (fun y' : ℝ ↦ Real.cos (a₂ * Real.pi * y'))
        (-Real.sin (a₂ * Real.pi * y) * (a₂ * Real.pi)) y :=
    (Real.hasDerivAt_cos (a₂ * Real.pi * y)).comp y hlin
  have hmul := hcos.const_mul ((a₂ * Real.pi) * Real.sin (a₁ * Real.pi * x))
  rw [hmul.deriv]
  unfold helmholtzExactSol
  ring

/-- `helmholtzExactSol` identically satisfies $u_{xx} + u_{yy} + k^2 u - q = 0$ on
$\mathbb{R}^2$. -/
@[simp]
theorem helmholtzPdeResidual_helmholtzExactSol (a₁ a₂ k x y : ℝ) :
    helmholtzPdeResidual a₁ a₂ k (helmholtzExactSol a₁ a₂) x y = 0 := by
  unfold helmholtzPdeResidual
  rw [deriv2_helmholtzExactSol_x, deriv2_helmholtzExactSol_y]
  unfold helmholtzExactSol helmholtzForcing
  ring

/-- Homogeneous Dirichlet boundary condition on $\partial([-3, 3]^2)$ for integer mode numbers
$m_1, m_2 \in \mathbb{Z}$. -/
theorem helmholtzExactSol_boundary_eq_zero (m₁ m₂ : ℤ) {x y : ℝ}
    (hxy : x = -3 ∨ x = 3 ∨ y = -3 ∨ y = 3) :
    helmholtzExactSol (m₁ : ℝ) (m₂ : ℝ) x y = 0 := by
  unfold helmholtzExactSol
  rcases hxy with rfl | rfl | rfl | rfl
  · have hsin : Real.sin ((m₁ : ℝ) * Real.pi * (-3)) = 0 := by
      have harg : (m₁ : ℝ) * Real.pi * (-3) = ((-3 * m₁ : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg]
      exact Real.sin_int_mul_pi (-3 * m₁)
    rw [hsin, zero_mul]
  · have hsin : Real.sin ((m₁ : ℝ) * Real.pi * 3) = 0 := by
      have harg : (m₁ : ℝ) * Real.pi * 3 = ((3 * m₁ : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg]
      exact Real.sin_int_mul_pi (3 * m₁)
    rw [hsin, zero_mul]
  · have hsin : Real.sin ((m₂ : ℝ) * Real.pi * (-3)) = 0 := by
      have harg : (m₂ : ℝ) * Real.pi * (-3) = ((-3 * m₂ : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg]
      exact Real.sin_int_mul_pi (-3 * m₂)
    rw [hsin, mul_zero]
  · have hsin : Real.sin ((m₂ : ℝ) * Real.pi * 3) = 0 := by
      have harg : (m₂ : ℝ) * Real.pi * 3 = ((3 * m₂ : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg]
      exact Real.sin_int_mul_pi (3 * m₂)
    rw [hsin, mul_zero]

theorem helmholtzPdeResidual_one (x y : ℝ) :
    helmholtzPdeResidual 1 1 1 (helmholtzExactSol 1 1) x y = 0 :=
  helmholtzPdeResidual_helmholtzExactSol 1 1 1 x y

theorem helmholtzExactSol_one_boundary_eq_zero {x y : ℝ}
    (hxy : x = -3 ∨ x = 3 ∨ y = -3 ∨ y = 3) :
    helmholtzExactSol 1 1 x y = 0 := by
  simpa using helmholtzExactSol_boundary_eq_zero 1 1 hxy

/-- The exact 1D space-time heat solution `Function.uncurry (heatExactSol m)` ($m \in \mathbb{Z}
\setminus \{0\}$) achieves zero canonical `pinnLoss` on any interior collocation grid `x_r` and
any Dirichlet/initial boundary grid `x_b` with boundary/initial trace `g(x, t) = sin(m π x)` on
`t = 0` and `0` on `x ∈ {0, 1}` (Section 5.4.1, `arxiv.tex:832-844`, specializing at
$m = K = 50$ to the paper's benchmark). -/
theorem pinnLoss_heatExactSol_eq_zero {N_r N_b : ℕ} (lam_r lam_b : ℝ) {m : ℤ} (hm : m ≠ 0)
    (x_r : Fin N_r → ℝ × ℝ) (x_b : Fin N_b → ℝ × ℝ)
    (hb : ∀ n, (x_b n).1 = 0 ∨ (x_b n).1 = 1 ∨ (x_b n).2 = 0) :
    pinnLoss lam_r lam_b
      (fun u p ↦ heatPdeResidual (m : ℝ) (Function.curry u) p.1 p.2) 0
      id (fun p ↦ if p.2 = 0 then Real.sin ((m : ℝ) * Real.pi * p.1) else 0)
      x_r x_b (Function.uncurry (heatExactSol (m : ℝ))) = 0 := by
  refine pinnLoss_eq_zero_of_exact lam_r lam_b _ _ _ _ _ _ _ (fun n ↦ ?_) (fun n ↦ ?_)
  · exact heatPdeResidual_heatExactSol (Int.cast_ne_zero.mpr hm) (x_r n).1 (x_r n).2
  · change heatExactSol (m : ℝ) (x_b n).1 (x_b n).2 =
      if (x_b n).2 = 0 then Real.sin ((m : ℝ) * Real.pi * (x_b n).1) else 0
    rcases hb n with h0 | h1 | ht
    · by_cases ht0 : (x_b n).2 = 0 <;> simp [h0, ht0]
    · by_cases ht0 : (x_b n).2 = 0
      · simp [h1, ht0, Real.sin_int_mul_pi m]
      · simp [h1, ht0]
    · simp [ht]

/-- The exact 2D Helmholtz solution `Function.uncurry (helmholtzExactSol m₁ m₂)`
($m_1, m_2 \in \mathbb{Z}$) achieves zero canonical `pinnLoss` on any interior collocation grid
`x_r` and any boundary grid `x_b` on $\partial([-3, 3]^2)$ (Section 5.4.2, `arxiv.tex:899-918`,
specializing at $m_1 = m_2 = k = 1$ on $\Omega = (-3, 3)^2$). -/
theorem pinnLoss_helmholtzExactSol_eq_zero {N_r N_b : ℕ} (lam_r lam_b : ℝ) (m₁ m₂ : ℤ) (k : ℝ)
    (x_r : Fin N_r → ℝ × ℝ) (x_b : Fin N_b → ℝ × ℝ)
    (hb : ∀ n, (x_b n).1 = -3 ∨ (x_b n).1 = 3 ∨ (x_b n).2 = -3 ∨ (x_b n).2 = 3) :
    pinnLoss lam_r lam_b
      (fun u p ↦ helmholtzPdeResidual (m₁ : ℝ) (m₂ : ℝ) k (Function.curry u) p.1 p.2) 0
      id 0 x_r x_b (Function.uncurry (helmholtzExactSol (m₁ : ℝ) (m₂ : ℝ))) = 0 := by
  refine pinnLoss_eq_zero_of_exact lam_r lam_b _ _ _ _ _ _ _ (fun n ↦ ?_) (fun n ↦ ?_)
  · exact helmholtzPdeResidual_helmholtzExactSol (m₁ : ℝ) (m₂ : ℝ) k (x_r n).1 (x_r n).2
  · exact helmholtzExactSol_boundary_eq_zero m₁ m₂ (hb n)

/-! ### 4. Section 5.5: DeepONet with RBF-KAN Trunk and 1D Reaction-Diffusion PDE (`arxiv.tex`) -/

/-- Pointwise strong-form PDE residual for the 1D nonlinear reaction-diffusion equation in
Section 5.5 (`arxiv.tex:973-987`, Eq. (13) `\label{eq:rd}`, where `v3` sets $D = 1/100$ and
$k = 1/100$):
$\mathcal{R}_{\mathrm{RD}}(u)(x, t) = u_t(x, t) - (D u_{xx}(x, t) + k u(x, t)^2 + f(x))$. -/
noncomputable def reactionDiffusionResidual (D k : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  deriv (u x) t -
    (D * deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x + k * (u x t) ^ 2 + f x)

lemma reactionDiffusionResidual_def (D k : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    reactionDiffusionResidual D k f u x t =
      deriv (u x) t -
        (D * deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x + k * (u x t) ^ 2 + f x) := by
  rfl

/-- Exact solution verification for the 1D nonlinear reaction-diffusion equation in Section 5.5
(`arxiv.tex:973-987`, Eq. (13) `\label{eq:rd}`, generalized from $D = 1/100, k = 1/100$ in `v3`):
for $u(x, t) = \sin(\pi x)$ and $f(x) = D \pi^2 \sin(\pi x) - k \sin^2(\pi x)$, the PDE residual
vanishes identically across all $(x, t) \in \mathbb{R}^2$. -/
theorem reactionDiffusionResidual_exact (D k x t : ℝ) :
    reactionDiffusionResidual D k
      (fun s ↦ D * Real.pi ^ 2 * Real.sin (Real.pi * s) - k * (Real.sin (Real.pi * s)) ^ 2)
      (fun s _ ↦ Real.sin (Real.pi * s)) x t = 0 := by
  unfold reactionDiffusionResidual
  have ht : deriv (fun _ : ℝ ↦ Real.sin (Real.pi * x)) t = 0 := deriv_const t _
  have hheat : (fun s : ℝ ↦ Real.sin (Real.pi * s)) = fun s ↦ heatExactSol 1 s 0 := by
    ext s
    simp [heatExactSol]
  have hx2 :
      deriv (fun x' : ℝ ↦ deriv (fun x'' : ℝ ↦ Real.sin (Real.pi * x'')) x') x =
        -Real.pi ^ 2 * Real.sin (Real.pi * x) := by
    simpa [hheat, heatExactSol] using deriv2_heatExactSol_space 1 x 0
  rw [ht, hx2]
  ring

/-- Specialization of `reactionDiffusionResidual_exact` to the `arXiv:2601.07760v3` parameters
$D = 1/100, k = 1/100$ (`arxiv.tex:980`, Eq. (13) `\label{eq:rd}`) with homogeneous Dirichlet
boundary traces at $x = 0$ and $x = 1$. -/
theorem reactionDiffusionResidual_exact_v3 (x t : ℝ) :
    reactionDiffusionResidual (1 / 100) (1 / 100)
      (fun s ↦ (1 / 100) * Real.pi ^ 2 * Real.sin (Real.pi * s) -
        (1 / 100) * (Real.sin (Real.pi * s)) ^ 2)
      (fun s _ ↦ Real.sin (Real.pi * s)) x t = 0 ∧
    Real.sin (Real.pi * 0) = 0 ∧ Real.sin (Real.pi * 1) = 0 :=
  ⟨reactionDiffusionResidual_exact (1 / 100) (1 / 100) x t, by simp, by simp⟩

/-- For every sensor observation vector $v \in \mathbb{R}^m$ and every $C^n$ radial basis kernel
$K$, the learned solution function $y \mapsto \mathcal{G}(v)(y)$ produced by `RbfKanDeepONet` is
$C^n$ in the spatiotemporal coordinates $y$ (Section 5.5, `arxiv.tex:973-987`). -/
theorem contDiff_rbfKanDeepONet_eval {m : ℕ} {trunkDims : List ℕ} {N : ℕ} {n : WithTop ℕ∞}
    (net : RbfKanDeepONet m trunkDims N) {K : ℝ → ℝ} (hK : ContDiff ℝ n K)
    (v : Fin m → ℝ) :
    ContDiff ℝ n (net.eval K v) := by
  rw [RbfKanDeepONet.eval_def]
  refine ContDiff.sum fun r _ ↦ contDiff_const.mul ?_
  exact (contDiff_apply ℝ (fun _ ↦ ℝ) r).comp (contDiff_rbfKanNetwork_eval net.trunk hK)

/-- Joint $C^n$ classical smoothness of `heatExactSol K` on $\mathbb{R}^2$. -/
theorem contDiff_heatExactSol {n : WithTop ℕ∞} (K : ℝ) :
    ContDiff ℝ n (Function.uncurry (heatExactSol K)) := by
  have heq : Function.uncurry (heatExactSol K) =
      fun p : ℝ × ℝ ↦ Real.exp (-p.2) * Real.sin (K * Real.pi * p.1) := rfl
  rw [heq]
  exact (Real.contDiff_exp.comp contDiff_snd.neg).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))

/-- Joint $C^n$ classical smoothness of `helmholtzExactSol a₁ a₂` on $\mathbb{R}^2$. -/
theorem contDiff_helmholtzExactSol {n : WithTop ℕ∞} (a₁ a₂ : ℝ) :
    ContDiff ℝ n (Function.uncurry (helmholtzExactSol a₁ a₂)) := by
  have heq : Function.uncurry (helmholtzExactSol a₁ a₂) =
      fun p : ℝ × ℝ ↦ Real.sin (a₁ * Real.pi * p.1) * Real.sin (a₂ * Real.pi * p.2) := rfl
  rw [heq]
  exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))

/-! ### 5. Intended-Domain Corollary 4.6 Instantiations on Section 5 Benchmarks -/

/-- **Intended-domain instantiation of Corollary 4.6 on the Section 5.1 2D non-smooth benchmark
target** (`arxiv.tex:416-420`, `nonsmoothTarget2D`, defined on $(0, 1)^2$ and covered by
$[0, 1]^2$): for every tolerance $\varepsilon > 0$, there exists a two-layer Gaussian
`FreeRbfKanLayer` network $(F_1, F_2)$ on $\mathbb{R}^2$ uniformly approximating
`nonsmoothTarget2D` on $[0, 1]^2$ within $\varepsilon$. -/
theorem exists_gaussian_freeRbfKanLayer_approx_nonsmoothTarget2D {ε : ℝ} (hε : 0 < ε) :
    ∃ (G₁ G₂ : ℕ) (F₁ : FreeRbfKanLayer 2 5 G₁)
      (F₂ : FreeRbfKanLayer 5 1 G₂),
      0 < G₁ ∧ 0 < G₂ ∧ F₁.x_l < F₁.x_r ∧ F₂.x_l < F₂.x_r ∧
      ∀ x : Fin 2 → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        |nonsmoothTarget2D x -
          F₂.eval gaussianKernel (F₁.eval gaussianKernel x) 0| < ε :=
  exists_gaussian_freeRbfKanLayer_uniform_approx (d := 2)
    continuousOn_nonsmoothTarget2D_Icc hε

/-- **Intended-domain instantiation of Corollary 4.6 on the Section 5.2 1D multi-scale benchmark
target** (Section 5.2 Eq. (10), `arxiv.tex:502-505`, `multiscaleTarget1DVec`):
for every tolerance $\varepsilon > 0$, there exists a two-layer Gaussian `FreeRbfKanLayer` network
$(F_1, F_2)$ on $\mathbb{R}^1$ uniformly approximating
$f(x) = \frac{1}{10}\sin(50\pi x) + \sin(2\pi x)$ on $[0, 1]^1$ within $\varepsilon$. -/
theorem exists_gaussian_freeRbfKanLayer_approx_multiscaleTarget1DVec {ε : ℝ} (hε : 0 < ε) :
    ∃ (G₁ G₂ : ℕ) (F₁ : FreeRbfKanLayer 1 3 G₁)
      (F₂ : FreeRbfKanLayer 3 1 G₂),
      0 < G₁ ∧ 0 < G₂ ∧ F₁.x_l < F₁.x_r ∧ F₂.x_l < F₂.x_r ∧
      ∀ x : Fin 1 → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        |multiscaleTarget1DVec x -
          F₂.eval gaussianKernel (F₁.eval gaussianKernel x) 0| < ε :=
  exists_gaussian_freeRbfKanLayer_uniform_approx (d := 1)
    continuous_multiscaleTarget1DVec.continuousOn hε

/-- **DeepONet Gaussian RBF-KAN Trunk Approximation** (Section 5.5, `arxiv.tex:973-987`,
Eq. (13) `\label{eq:rd}`):
given any bounded branch functional `b : (Fin m → ℝ) → (Fin 1 → ℝ)` (`|b v 0| ≤ B` on a sensor
set `V`) and any continuous spatiotemporal trunk mode `τ : (Fin d → ℝ) → ℝ` on $[0, 1]^d$, for
every $\varepsilon > 0$ there exist $N \ge 1$ and an `RbfKanDeepONet m [d, 2 * d + 1, 1] N` with
`net.branch = b` and `net.trunk.posSmoothness` uniformly approximating
$(v, y) \mapsto b(v)_0 \tau(y)$ across all $v \in V$ and $y \in [0, 1]^d$ within
$\varepsilon$. -/
theorem exists_gaussian_rbfKanDeepONet_trunk_approx {m d : ℕ}
    {b : (Fin m → ℝ) → (Fin 1 → ℝ)} {V : Set (Fin m → ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ v ∈ V, |b v ⟨0, Nat.one_pos⟩| ≤ B)
    {τ : (Fin d → ℝ) → ℝ} (hτ : ContinuousOn τ {y : Fin d → ℝ | ∀ p, y p ∈ Set.Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (net : RbfKanDeepONet m [d, 2 * d + 1, 1] N),
      0 < N ∧ net.branch = b ∧ net.trunk.posSmoothness ∧
      ∀ v ∈ V, ∀ y : Fin d → ℝ, (∀ p, y p ∈ Set.Icc (0 : ℝ) 1) →
        |b v ⟨0, Nat.one_pos⟩ * τ y - net.eval gaussianKernel v y| < ε := by
  have hB1 : 0 < B + 1 := by linarith
  obtain ⟨N, trunk, hN, hpos, happrox⟩ :=
    exists_gaussian_rbfKanNetwork_uniform_approx hτ (div_pos hε hB1)
  let net : RbfKanDeepONet m [d, 2 * d + 1, 1] N := { branch := b, trunk := trunk }
  refine ⟨N, net, hN, rfl, hpos, fun v hv y hy ↦ ?_⟩
  have heval : net.eval gaussianKernel v y =
      b v ⟨0, Nat.one_pos⟩ * trunk.eval gaussianKernel y ⟨0, Nat.one_pos⟩ :=
    (net.eval_apply gaussianKernel v y).trans (Fin.sum_univ_one _)
  rw [heval, ← mul_sub, abs_mul]
  calc
    |b v ⟨0, Nat.one_pos⟩| * |τ y - trunk.eval gaussianKernel y ⟨0, Nat.one_pos⟩|
      ≤ B * (ε / (B + 1)) :=
        mul_le_mul (hb v hv) (happrox y hy).le (abs_nonneg _) hB
    _ < (B + 1) * (ε / (B + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one B) (div_pos hε hB1)
    _ = ε := mul_div_cancel₀ ε hB1.ne'

end Papers.arxiv_2601_07760
