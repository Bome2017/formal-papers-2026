module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amon Lahr, Anna Scampicchio, Johannes
   Köhler, Melanie N. Zeilinger, "Optimal uncertainty bounds for multivariate kernel regression
   under bounded noise: A Gaussian process-based dual function", arXiv:2603.16481 (v3),
   https://arxiv.org/abs/2603.16481. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.TopologicalMountainPass
public import Papers.arxiv_2603_16481.GeneralizedInvex
public import Papers.arxiv_2603_16481.MainResults

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Special Case: Recovering Theorem 1 from Theorems 2 and 3 (Appendix E.4)

This module formalizes Appendix E.4 (`\label{sec:app_general_examples_recover_main_paper_result}`,
`main.tex:1582–1802`) of Lahr et al. (2026), *Optimal uncertainty bounds for multivariate kernel
regression under bounded noise: A Gaussian process-based dual function* (`arXiv:2603.16481v3`),
under standard Lean axioms:

- **Convex formulation recovering Theorem 1**
  (`\label{thm:app_general_examples_recover_convex}`, `main.tex:1628–1643`):
  `ex1WorstCaseBound_eq_sInf_ex1ConvexDualObj`, `convexOn_ex1ConvexDualObj`, and
  `differentiableAt_ex1ConvexDualObj`.
- **Invex formulation recovering Theorem 1** (`\label{thm:app_optimal_invex_ex_1_recover}`,
  `main.tex:1768–1785`): `ex1InvexDualObj_eq_dualBound`,
  `ex1WorstCaseBound_eq_sInf_ex1InvexDualObj`, `ex1InvexDualObj_invex_iff`, and
  `ex1InvexDualObj_isDiffInvexOn`.

By factoring `K^f_{1:N+1,1:N+1} = Φ Φᵀ` via `exists_isFeatureFactorization` and applying the
generalized convex and invex dual frameworks (`GeneralizedConvex` and `GeneralizedInvex` with
`thm1Trafo n_con`) to `α = [θ, w] ∈ ℝ^{r + N}`, both corollaries hold for arbitrary
positive-semidefinite matrix-valued kernels `k` without requiring positive definiteness of `k`.
-/

public section

open Filter InnerProductSpace Matrix Set
open scoped ComplexOrder Topology

namespace Papers.arxiv_2603_16481

/-! ### Scaled GP Definitions for Appendix E.4 -/

section Ex1Definitions

variable {N n_con : ℕ}

/-- Weighted noise precision matrix `∑_{j=1}^{n_con} λ_j P^w_j` (`main.tex:1599–1601`). -/
@[expose] def ex1NoisePrecMat (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_con + 1) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ j : Fin n_con, lam j.succ • P_w j

/-- Definitional unfolding of `ex1NoisePrecMat`. -/
theorem ex1NoisePrecMat_def (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_con + 1) → ℝ) :
    ex1NoisePrecMat P_w lam = ∑ j : Fin n_con, lam j.succ • P_w j :=
  rfl

/-- Inverse weighted noise covariance `(∑_{j=1}^{n_con} λ_j P^w_j)⁻¹` (`main.tex:1599–1601`). -/
@[expose] noncomputable def ex1NoiseCovMat (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_con + 1) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (ex1NoisePrecMat P_w lam)⁻¹

/-- Definitional unfolding of `ex1NoiseCovMat`. -/
theorem ex1NoiseCovMat_def (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_con + 1) → ℝ) :
    ex1NoiseCovMat P_w lam = (ex1NoisePrecMat P_w lam)⁻¹ :=
  rfl

/-- Weighted squared constraint radius `λ₀ Γ_f² + ∑_{j=1}^{n_con} λ_j Γ_{w,j}²`
(`main.tex:1596`). -/
@[expose] def ex1GammaSq (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (lam : Fin (n_con + 1) → ℝ) : ℝ :=
  lam 0 * Γ_f ^ 2 + ∑ j : Fin n_con, lam j.succ * (Γ_w j) ^ 2

/-- Definitional unfolding of `ex1GammaSq`. -/
theorem ex1GammaSq_def (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ) (lam : Fin (n_con + 1) → ℝ) :
    ex1GammaSq Γ_w Γ_f lam = lam 0 * Γ_f ^ 2 + ∑ j : Fin n_con, lam j.succ * (Γ_w j) ^ 2 :=
  rfl

end Ex1Definitions

section Ex1GPDefinitions

variable {X : Type*} {N n_f n_con : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

/-- Scaled kernel block matrix `K^{f,λ}_{z₁,z₂} = λ₀⁻¹ K^f_{z₁,z₂}`
(`\label{eq:app_kernel_lambda_ex_1}`, `main.tex:1606`). -/
@[expose] noncomputable def ex1ScaledKernelBlockMat {m₁ m₂ : ℕ} (z₁ : Fin m₁ → X)
    (z₂ : Fin m₂ → X) (lam : Fin (n_con + 1) → ℝ) :
    Matrix (Fin m₁ × Fin n_f) (Fin m₂ × Fin n_f) ℝ :=
  (lam 0)⁻¹ • kernelBlockMat H z₁ z₂

/-- Definitional unfolding of `ex1ScaledKernelBlockMat`. -/
theorem ex1ScaledKernelBlockMat_def {m₁ m₂ : ℕ} (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X)
    (lam : Fin (n_con + 1) → ℝ) :
    ex1ScaledKernelBlockMat H z₁ z₂ lam = (lam 0)⁻¹ • kernelBlockMat H z₁ z₂ :=
  rfl

/-- Projected Gram matrix `\hat{K}_λ = Cᵀ K^{f,λ}_{1:N,1:N} C + (∑_{j=1}^{n_con} λ_j P^w_j)⁻¹`
(`main.tex:1598–1602`). -/
@[expose] noncomputable def ex1GramMat (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_con + 1) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (measBlockMat c)ᵀ * ex1ScaledKernelBlockMat H x x lam * measBlockMat c +
    ex1NoiseCovMat P_w lam

/-- Definitional unfolding of `ex1GramMat`. -/
theorem ex1GramMat_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (lam : Fin (n_con + 1) → ℝ) :
    ex1GramMat H x c P_w lam =
      (measBlockMat c)ᵀ * ex1ScaledKernelBlockMat H x x lam * measBlockMat c +
        ex1NoiseCovMat P_w lam :=
  rfl

/-- Scaled GP posterior mean `μ_λ = K^{f,λ}_{N+1,1:N} C \hat{K}_λ⁻¹ y` (`main.tex:1594`). -/
@[expose] noncomputable def ex1PosteriorMean (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (lam : Fin (n_con + 1) → ℝ)
    (x_test : X) : EuclideanSpace ℝ (Fin n_f) :=
  WithLp.toLp 2 fun a : Fin n_f ↦
    ((ex1ScaledKernelBlockMat H (fun _ : Fin 1 ↦ x_test) x lam * measBlockMat c *
      (ex1GramMat H x c P_w lam)⁻¹) *ᵥ y) (0, a)

/-- Definitional unfolding of `ex1PosteriorMean`. -/
theorem ex1PosteriorMean_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_con + 1) → ℝ) (x_test : X) :
    ex1PosteriorMean H x c y P_w lam x_test =
      WithLp.toLp 2 fun a : Fin n_f ↦
        ((ex1ScaledKernelBlockMat H (fun _ : Fin 1 ↦ x_test) x lam * measBlockMat c *
          (ex1GramMat H x c P_w lam)⁻¹) *ᵥ y) (0, a) :=
  rfl

/-- Scaled GP posterior covariance
`Σ_λ = K^{f,λ}_{N+1,N+1} - K^{f,λ}_{N+1,1:N} C \hat{K}_λ⁻¹ Cᵀ K^{f,λ}_{1:N,N+1}`
(`main.tex:1595`). -/
@[expose] noncomputable def ex1PosteriorCov (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_con + 1) → ℝ) (x_test : X) : Matrix (Fin n_f) (Fin n_f) ℝ :=
  let K_tt := ex1ScaledKernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) lam
  let K_tx := ex1ScaledKernelBlockMat H (fun _ : Fin 1 ↦ x_test) x lam
  let K_xt := ex1ScaledKernelBlockMat H x (fun _ : Fin 1 ↦ x_test) lam
  let M := K_tt - K_tx * measBlockMat c * (ex1GramMat H x c P_w lam)⁻¹ *
    (measBlockMat c)ᵀ * K_xt
  Matrix.of fun a b ↦ M (0, a) (0, b)

/-- Definitional unfolding of `ex1PosteriorCov`. -/
theorem ex1PosteriorCov_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (lam : Fin (n_con + 1) → ℝ)
    (x_test : X) :
    ex1PosteriorCov H x c P_w lam x_test =
      let K_tt := ex1ScaledKernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) lam
      let K_tx := ex1ScaledKernelBlockMat H (fun _ : Fin 1 ↦ x_test) x lam
      let K_xt := ex1ScaledKernelBlockMat H x (fun _ : Fin 1 ↦ x_test) lam
      let M := K_tt - K_tx * measBlockMat c * (ex1GramMat H x c P_w lam)⁻¹ *
        (measBlockMat c)ᵀ * K_xt
      Matrix.of fun a b ↦ M (0, a) (0, b) :=
  rfl

/-- Scaled dual radius factor `β_λ = √(Γ_λ² - ‖y‖_{\hat{K}_λ⁻¹}²)` (`main.tex:1596`). -/
@[expose] noncomputable def ex1Beta (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (lam : Fin (n_con + 1) → ℝ) : ℝ :=
  Real.sqrt (ex1GammaSq Γ_w Γ_f lam - y ⬝ᵥ ((ex1GramMat H x c P_w lam)⁻¹ *ᵥ y))

/-- Definitional unfolding of `ex1Beta`. -/
theorem ex1Beta_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ)
    (Γ_f : ℝ) (lam : Fin (n_con + 1) → ℝ) :
    ex1Beta H x c y P_w Γ_w Γ_f lam =
      Real.sqrt (ex1GammaSq Γ_w Γ_f lam - y ⬝ᵥ ((ex1GramMat H x c P_w lam)⁻¹ *ᵥ y)) :=
  rfl

/-- Convex dual objective `\overline{f}^λ_h(x_{N+1}) = hᵀ μ_λ + (‖h‖_{Σ_λ}² + β_λ²) / 2`
(`\label{eq:app_general_examples_recover_convex}`, `main.tex:1632–1633`). -/
@[expose] noncomputable def ex1ConvexDualObj (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) (lam : Fin (n_con + 1) → ℝ) : ℝ :=
  ⟪h, ex1PosteriorMean H x c y P_w lam x_test⟫_ℝ +
    (h.ofLp ⬝ᵥ (ex1PosteriorCov H x c P_w lam x_test *ᵥ h.ofLp) +
      (ex1Beta H x c y P_w Γ_w Γ_f lam) ^ 2) / 2

/-- Definitional unfolding of `ex1ConvexDualObj`. -/
theorem ex1ConvexDualObj_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ)
    (Γ_f : ℝ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) (lam : Fin (n_con + 1) → ℝ) :
    ex1ConvexDualObj H x c y P_w Γ_w Γ_f h x_test lam =
      ⟪h, ex1PosteriorMean H x c y P_w lam x_test⟫_ℝ +
        (h.ofLp ⬝ᵥ (ex1PosteriorCov H x c P_w lam x_test *ᵥ h.ofLp) +
          (ex1Beta H x c y P_w Γ_w Γ_f lam) ^ 2) / 2 :=
  rfl

/-- Invex dual objective
`\overline{f}^φ_h(x_{N+1}) = hᵀ μ_{ρ(φ)} + β_{ρ(φ)} √(hᵀ Σ_{ρ(φ)} h)`
evaluated at `ρ(φ) = (thm1Trafo n_con).ρ φ = [1, φ₁⁻², ..., φ_{n_con}⁻²]ᵀ`
(`main.tex:1776`). -/
@[expose] noncomputable def ex1InvexDualObj (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) (φ : Fin n_con → ℝ) : ℝ :=
  let lam := (thm1Trafo n_con).ρ φ
  ⟪h, ex1PosteriorMean H x c y P_w lam x_test⟫_ℝ +
    ex1Beta H x c y P_w Γ_w Γ_f lam *
      Real.sqrt (h.ofLp ⬝ᵥ (ex1PosteriorCov H x c P_w lam x_test *ᵥ h.ofLp))

/-- Definitional unfolding of `ex1InvexDualObj`. -/
theorem ex1InvexDualObj_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ)
    (Γ_f : ℝ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) (φ : Fin n_con → ℝ) :
    ex1InvexDualObj H x c y P_w Γ_w Γ_f h x_test φ =
      let lam := (thm1Trafo n_con).ρ φ
      ⟪h, ex1PosteriorMean H x c y P_w lam x_test⟫_ℝ +
        ex1Beta H x c y P_w Γ_w Γ_f lam *
          Real.sqrt (h.ofLp ⬝ᵥ (ex1PosteriorCov H x c P_w lam x_test *ᵥ h.ofLp)) :=
  rfl

end Ex1GPDefinitions

/-! ### Positivity and Parameter Equivalence Lemmas -/

section PositivityAndEquivalence

variable {X : Type*} {N n_f n_con : ℕ}

/-- `ex1NoisePrecMat P_w lam` is positive definite for every `lam ∈ ℝ_{>0}^{n_con + 1}`. -/
theorem ex1NoisePrecMat_posDef {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {lam : Fin (n_con + 1) → ℝ} (hlam : lam ∈ genPosOrthant (n_con + 1)) :
    (ex1NoisePrecMat P_w lam).PosDef := by
  let σ : Fin n_con → ℝ := fun j ↦ Real.sqrt (1 / lam j.succ)
  have hσ : PosNoiseParams σ := fun j ↦ Real.sqrt_pos.mpr (one_div_pos.mpr (hlam j.succ))
  have heq : ex1NoisePrecMat P_w lam = noisePrecMat P_w σ := by
    simp only [ex1NoisePrecMat_def, noisePrecMat_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inv_pow, Real.sq_sqrt (one_div_pos.mpr (hlam j.succ)).le, one_div, inv_inv]
  rw [heq]; exact noisePrecMat_posDef hpsd hpd hσ

/-- `ex1NoiseCovMat P_w lam` is positive definite for every `lam ∈ ℝ_{>0}^{n_con + 1}`. -/
theorem ex1NoiseCovMat_posDef {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {lam : Fin (n_con + 1) → ℝ} (hlam : lam ∈ genPosOrthant (n_con + 1)) :
    (ex1NoiseCovMat P_w lam).PosDef :=
  (ex1NoisePrecMat_posDef hpsd hpd hlam).inv

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

/-- `ex1GramMat H x c P_w lam` is positive definite for every `lam ∈ ℝ_{>0}^{n_con + 1}`
(`main.tex:1598–1602`). -/
theorem ex1GramMat_posDef (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {lam : Fin (n_con + 1) → ℝ} (hlam : lam ∈ genPosOrthant (n_con + 1)) :
    (ex1GramMat H x c P_w lam).PosDef := by
  have hK_psd :
      ((measBlockMat c)ᵀ * ex1ScaledKernelBlockMat H x x lam * measBlockMat c).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [ex1ScaledKernelBlockMat_def, transpose_mul, transpose_smul, transpose_transpose]
      have hh := kernelBlockMat_isHermitian H x
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
      rw [hh, Matrix.mul_assoc]
    · simp only [star_trivial, ex1ScaledKernelBlockMat_def, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      have hnn := (kernelBlockMat_posSemidef H x).dotProduct_mulVec_nonneg (measBlockMat c *ᵥ v)
      simp only [star_trivial] at hnn
      exact mul_nonneg (inv_nonneg.mpr (hlam 0).le) hnn
  exact Matrix.PosDef.posSemidef_add hK_psd (ex1NoiseCovMat_posDef hpsd hpd hlam)

/-- Under `λ = (thm1Trafo n_con).ρ σ = [1, σ₁⁻², ..., σ_{n_con}⁻²]`, `ex1InvexDualObj`
coincides identically with `dualBound` (`main.tex:1614–1620`). -/
theorem ex1InvexDualObj_eq_dualBound (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) (σ : Fin n_con → ℝ) :
    ex1InvexDualObj H x c y P_w Γ_w Γ_f h x_test σ =
      dualBound H x c y P_w Γ_w Γ_f h x_test σ := by
  have hK : ∀ {m₁ m₂ : ℕ} (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X),
      ex1ScaledKernelBlockMat H z₁ z₂ ((thm1Trafo n_con).ρ σ) = kernelBlockMat H z₁ z₂ := by
    intro m₁ m₂ z₁ z₂; simp [ex1ScaledKernelBlockMat_def, thm1Trafo_ρ]
  have hprec : ex1NoisePrecMat P_w ((thm1Trafo n_con).ρ σ) = noisePrecMat P_w σ := by
    simp [ex1NoisePrecMat_def, noisePrecMat_def, thm1Trafo_ρ]
  have hcov : ex1NoiseCovMat P_w ((thm1Trafo n_con).ρ σ) = noiseCovMat P_w σ := by
    rw [ex1NoiseCovMat_def, noiseCovMat_def, hprec]
  have hgram : ex1GramMat H x c P_w ((thm1Trafo n_con).ρ σ) = gramMat H x c P_w σ := by
    rw [ex1GramMat_def, gramMat_def, hK, hcov]
  have hgamma : ex1GammaSq Γ_w Γ_f ((thm1Trafo n_con).ρ σ) =
      Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 := by
    simp only [ex1GammaSq_def, thm1Trafo_ρ, Fin.cons_zero, Fin.cons_succ, one_mul,
      inv_pow, div_eq_mul_inv]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hmean : ex1PosteriorMean H x c y P_w ((thm1Trafo n_con).ρ σ) x_test =
      gpPosteriorMean H x c y P_w σ x_test := by
    rw [ex1PosteriorMean_def, gpPosteriorMean_def, hK, hgram]
  have hcov_mat : ex1PosteriorCov H x c P_w ((thm1Trafo n_con).ρ σ) x_test =
      gpPosteriorCov H x c P_w σ x_test := by
    simp only [ex1PosteriorCov_def, gpPosteriorCov_def, hK, hgram]
  have hbeta : ex1Beta H x c y P_w Γ_w Γ_f ((thm1Trafo n_con).ρ σ) =
      dualBeta H x c y P_w Γ_w Γ_f σ := by
    rw [ex1Beta_def, dualBeta_def, hgamma, hgram]
  rw [ex1InvexDualObj_def, dualBound_def]; dsimp only
  rw [hmean, hcov_mat, hbeta]

end PositivityAndEquivalence

/-! ### Block-System Reduction to Generalized Convex and Invex Problems -/

section PrivateBlockReduction

variable {X : Type*} {N n_f n_con r : ℕ}

private def ex1Q (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (r : ℕ) :
    Fin (n_con + 1) → Matrix (Fin (r + N)) (Fin (r + N)) ℝ :=
  Fin.cons (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 0 0))
    fun j ↦ Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 0 0 (P_w j))

private def ex1A (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) :
    Matrix (Fin (r + N)) (Fin N) ℝ :=
  Matrix.reindex finSumFinEquiv (Equiv.refl (Fin N))
    (Matrix.fromRows ((trainFeatureMat Φ)ᵀ * measBlockMat c) 1)

private def ex1Gamma (Γ_f : ℝ) (Γ_w : Fin n_con → ℝ) : Fin (n_con + 1) → ℝ :=
  Fin.cons Γ_f Γ_w

private def ex1P (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) : Fin (r + N) → ℝ :=
  Sum.elim ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp) 0 ∘ finSumFinEquiv.symm

private theorem eq_sumElim_comp_symm {ι₁ ι₂ κ : Type*} (e : ι₁ ⊕ ι₂ ≃ κ) (v : κ → ℝ) :
    v = Sum.elim (v ∘ e ∘ Sum.inl) (v ∘ e ∘ Sum.inr) ∘ e.symm := by
  ext a
  have ha := e.apply_symm_apply a
  cases h : e.symm a with
  | inl x => simp only [Function.comp_apply, h, Sum.elim_inl]; rw [← h, ha]
  | inr x => simp only [Function.comp_apply, h, Sum.elim_inr]; rw [← h, ha]

private theorem sumElim_comp_symm_comp {ι₁ ι₂ κ : Type*} (e : ι₁ ⊕ ι₂ ≃ κ)
    (u : ι₁ → ℝ) (v : ι₂ → ℝ) : (Sum.elim u v ∘ e.symm) ∘ e = Sum.elim u v := by
  ext s; simp

private theorem dotProduct_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (u v : κ → ℝ) : u ⬝ᵥ v = (u ∘ e) ⬝ᵥ (v ∘ e) :=
  (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

private theorem reindex_mulVec {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
    (e₁ : ι₁ ≃ κ₁) (e₂ : ι₂ ≃ κ₂) (M : Matrix ι₁ ι₂ ℝ) (v : κ₂ → ℝ) :
    Matrix.reindex e₁ e₂ M *ᵥ v = (M *ᵥ (v ∘ e₂)) ∘ e₁.symm := by
  ext k; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, mulVec, dotProduct,
    Function.comp_apply]
  exact (Fintype.sum_equiv e₂ _ _ fun _ ↦ by simp).symm

private theorem dotProduct_reindex_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℝ) (u v : κ → ℝ) :
    u ⬝ᵥ (Matrix.reindex e e M *ᵥ v) = (u ∘ e) ⬝ᵥ (M *ᵥ (v ∘ e)) := by
  rw [reindex_mulVec, dotProduct_reindex e]; simp only [Function.comp_def, Equiv.symm_apply_apply]

private theorem reindex_mul {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*} [Fintype ι₂] [Fintype κ₂]
    (e₁ : ι₁ ≃ κ₁) (e₂ : ι₂ ≃ κ₂) (e₃ : ι₃ ≃ κ₃)
    (M : Matrix ι₁ ι₂ ℝ) (N : Matrix ι₂ ι₃ ℝ) :
    Matrix.reindex e₁ e₂ M * Matrix.reindex e₂ e₃ N = Matrix.reindex e₁ e₃ (M * N) := by
  ext i k; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv e₂ _ _ fun _ ↦ by simp).symm

private theorem fromBlocks_diag_mulVec {m n : ℕ} (M₁ : Matrix (Fin m) (Fin m) ℝ)
    (M₂ : Matrix (Fin n) (Fin n) ℝ) (u₁ : Fin m → ℝ) (u₂ : Fin n → ℝ) :
    Matrix.fromBlocks M₁ 0 0 M₂ *ᵥ Sum.elim u₁ u₂ = Sum.elim (M₁ *ᵥ u₁) (M₂ *ᵥ u₂) := by
  rw [Matrix.fromBlocks_mulVec]; simp

private theorem ex1Q_eval_quad {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (θ : Fin r → ℝ) (w' : Fin N → ℝ) :
    let α := Sum.elim θ w' ∘ finSumFinEquiv.symm
    α ⬝ᵥ (ex1Q P_w r 0 *ᵥ α) = θ ⬝ᵥ θ ∧
      ∀ j : Fin n_con, α ⬝ᵥ (ex1Q P_w r j.succ *ᵥ α) = w' ⬝ᵥ (P_w j *ᵥ w') := by
  intro α; constructor
  · simp only [ex1Q, Fin.cons_zero]
    rw [dotProduct_reindex_mulVec, sumElim_comp_symm_comp, fromBlocks_diag_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec, sumElim_dotProduct_sumElim, dotProduct_zero, add_zero]
  · intro j; simp only [ex1Q, Fin.cons_succ]
    rw [dotProduct_reindex_mulVec, sumElim_comp_symm_comp, fromBlocks_diag_mulVec,
      Matrix.zero_mulVec, sumElim_dotProduct_sumElim, dotProduct_zero, zero_add]

private theorem ex1A_mulVec (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (u : Fin N → ℝ) :
    ex1A c Φ *ᵥ u =
      Sum.elim (((trainFeatureMat Φ)ᵀ * measBlockMat c) *ᵥ u) u ∘ finSumFinEquiv.symm := by
  rw [ex1A, reindex_mulVec]
  ext a; rcases finSumFinEquiv.symm a with k | i <;> simp [Matrix.fromRows_mulVec]

private theorem ex1A_transpose_eq (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) :
    (ex1A c Φ)ᵀ = Matrix.reindex (Equiv.refl (Fin N)) finSumFinEquiv
      (Matrix.fromCols ((measBlockMat c)ᵀ * trainFeatureMat Φ) 1) := by
  ext i a
  simp only [ex1A, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply]
  rcases finSumFinEquiv.symm a with k | j
  · simp only [Matrix.fromRows_apply_inl, Matrix.fromCols_apply_inl, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  · simp [Matrix.one_apply, eq_comm]

private theorem ex1A_transpose_mulVec {c : Fin N → EuclideanSpace ℝ (Fin n_f)}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ} (θ : Fin r → ℝ) (w' : Fin N → ℝ) :
    (ex1A c Φ)ᵀ *ᵥ (Sum.elim θ w' ∘ finSumFinEquiv.symm) =
      (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ) + w' := by
  rw [ex1A_transpose_eq, reindex_mulVec, sumElim_comp_symm_comp, Matrix.fromCols_mulVec]
  ext i; simp [Matrix.mulVec_mulVec]

private theorem ex1P_dotProduct (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) (θ : Fin r → ℝ) (w' : Fin N → ℝ) :
    ex1P Φ h ⬝ᵥ (Sum.elim θ w' ∘ finSumFinEquiv.symm) = h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) := by
  have hp : ex1P Φ h ∘ finSumFinEquiv = Sum.elim ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp) 0 := by
    ext s; simp [ex1P]
  rw [dotProduct_reindex finSumFinEquiv, hp, sumElim_comp_symm_comp, sumElim_dotProduct_sumElim,
    zero_dotProduct, add_zero, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private theorem reindex_fromBlocks_isHermitian {m n : ℕ} (e : Fin m ⊕ Fin n ≃ Fin (m + n))
    {M₁ : Matrix (Fin m) (Fin m) ℝ} {M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : M₁ᵀ = M₁) (h₂ : M₂ᵀ = M₂) :
    (Matrix.reindex e e (Matrix.fromBlocks M₁ 0 0 M₂)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hre : ∀ M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ,
      (Matrix.reindex e e M)ᵀ = Matrix.reindex e e Mᵀ := fun _ ↦ rfl
  simp only [hre, Matrix.fromBlocks_transpose, Matrix.transpose_zero, h₁, h₂]

private theorem ex1Q_genNoiseAssump {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef) :
    GenNoiseAssump (ex1Q P_w r) := by
  have hsum_eq : ∑ j : Fin (n_con + 1), ex1Q P_w r j =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 (∑ j : Fin n_con, P_w j)) := by
    rw [Fin.sum_univ_succ]; ext a b
    simp only [Matrix.add_apply, Matrix.sum_apply, ex1Q, Fin.cons_zero, Fin.cons_succ,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm a with i | i <;> rcases finSumFinEquiv.symm b with j | j <;> simp
  constructor
  · intro j; refine Fin.cases ?_ ?_ j
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨reindex_fromBlocks_isHermitian finSumFinEquiv Matrix.transpose_one
        Matrix.transpose_zero, fun v ↦ ?_⟩
      obtain ⟨θ, w', rfl⟩ : ∃ θ w', v = Sum.elim θ w' ∘ finSumFinEquiv.symm :=
        ⟨_, _, eq_sumElim_comp_symm finSumFinEquiv v⟩
      rw [star_trivial, (ex1Q_eval_quad θ w').1]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    · intro k; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hkT : (P_w k)ᵀ = P_w k := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, (hpsd k).isHermitian.eq]
      refine ⟨reindex_fromBlocks_isHermitian finSumFinEquiv Matrix.transpose_zero hkT, fun v ↦ ?_⟩
      obtain ⟨θ, w', rfl⟩ : ∃ θ w', v = Sum.elim θ w' ∘ finSumFinEquiv.symm :=
        ⟨_, _, eq_sumElim_comp_symm finSumFinEquiv v⟩
      rw [star_trivial, (ex1Q_eval_quad θ w').2 k]
      simpa using (hpsd k).dotProduct_mulVec_nonneg w'
  · rw [hsum_eq, Matrix.posDef_iff_dotProduct_mulVec]
    have hpdT : (∑ j, P_w j)ᵀ = ∑ j, P_w j := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hpd.isHermitian.eq]
    refine ⟨reindex_fromBlocks_isHermitian finSumFinEquiv Matrix.transpose_one hpdT,
      fun v hv ↦ ?_⟩
    obtain ⟨θ, w', rfl⟩ : ∃ θ w', v = Sum.elim θ w' ∘ finSumFinEquiv.symm :=
      ⟨_, _, eq_sumElim_comp_symm finSumFinEquiv v⟩
    have hquad : star (Sum.elim θ w' ∘ finSumFinEquiv.symm) ⬝ᵥ
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks 1 0 0 (∑ j, P_w j)) *ᵥ (Sum.elim θ w' ∘ finSumFinEquiv.symm)) =
        θ ⬝ᵥ θ + w' ⬝ᵥ ((∑ j, P_w j) *ᵥ w') := by
      rw [star_trivial, dotProduct_reindex_mulVec, sumElim_comp_symm_comp,
        fromBlocks_diag_mulVec, Matrix.one_mulVec, sumElim_dotProduct_sumElim]
    rw [hquad]
    have hne : θ ≠ 0 ∨ w' ≠ 0 := by
      by_contra! hall; apply hv; rw [hall.1, hall.2]
      ext a; rcases finSumFinEquiv.symm a with i | i <;> simp
    have h1 : 0 ≤ θ ⬝ᵥ θ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h2 : 0 ≤ w' ⬝ᵥ ((∑ j, P_w j) *ᵥ w') := by
      simpa using hpd.posSemidef.dotProduct_mulVec_nonneg w'
    rcases hne with hθ | hw'
    · have hpos : 0 < θ ⬝ᵥ θ := lt_of_le_of_ne h1 (Ne.symm (mt dotProduct_self_eq_zero.mp hθ))
      linarith
    · have hpos : 0 < w' ⬝ᵥ ((∑ j, P_w j) *ᵥ w') := by
        simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hw'
      linarith

private theorem ex1A_injective (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) :
    Function.Injective (ex1A c Φ).mulVec := by
  intro u v huv; ext i
  simpa [ex1A_mulVec] using congr_fun huv (finSumFinEquiv (Sum.inr i))

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

private theorem ex1_genSlaterAssump {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)}
    {y : Fin N → ℝ} {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ} (x_test : X)
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    GenSlaterAssump (ex1A c Φ) y (ex1Q P_w r) (ex1Gamma Γ_f Γ_w) := by
  obtain ⟨θ_tr, hθ_norm, hθ_noise⟩ :=
    exists_strictly_feasible_finDim H x_test hw hf hdata hPhi
  let res := y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_tr)
  refine ⟨Sum.elim θ_tr res ∘ finSumFinEquiv.symm, ?_, Fin.cases ?_ ?_⟩
  · rw [ex1A_transpose_mulVec]; dsimp only [res]; abel
  · rw [(ex1Q_eval_quad θ_tr res).1]; exact hθ_norm
  · intro j; rw [(ex1Q_eval_quad θ_tr res).2 j]; exact hθ_noise j

private theorem genWorstCaseBound_ex1_eq_infDimWorstCaseBound
    (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    genWorstCaseBound (ex1P Φ h) (ex1A c Φ) y (ex1Q P_w r) (ex1Gamma Γ_f Γ_w) =
      infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test := by
  have himg :
      ((fun α : Fin (r + N) → ℝ ↦ ex1P Φ h ⬝ᵥ α) ''
        genFeasibleSet (ex1A c Φ) y (ex1Q P_w r) (ex1Gamma Γ_f Γ_w)) =
      ((fun θ : Fin r → ℝ ↦ h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ)) ''
        finDimFeasibleSet c y P_w Γ_w Γ_f Φ) := by
    ext val; constructor
    · rintro ⟨α, hα, rfl⟩
      rw [mem_genFeasibleSet_iff] at hα
      obtain ⟨θ, w', rfl⟩ : ∃ θ w', α = Sum.elim θ w' ∘ finSumFinEquiv.symm :=
        ⟨_, _, eq_sumElim_comp_symm finSumFinEquiv α⟩
      have hdata_eq := hα.1; rw [ex1A_transpose_mulVec] at hdata_eq
      have hw'_eq : w' = y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ) :=
        eq_sub_of_add_eq' hdata_eq
      refine ⟨θ, ⟨?_, fun j ↦ ?_⟩, (ex1P_dotProduct Φ h θ w').symm⟩
      · have h0 := hα.2 0; rw [(ex1Q_eval_quad θ w').1] at h0; exact h0
      · have hj := hα.2 j.succ; rw [(ex1Q_eval_quad θ w').2 j, hw'_eq] at hj; exact hj
    · rintro ⟨θ, hθ, rfl⟩
      rw [mem_finDimFeasibleSet_iff] at hθ
      let w' := y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)
      refine ⟨Sum.elim θ w' ∘ finSumFinEquiv.symm, ⟨?_, Fin.cases ?_ ?_⟩,
        ex1P_dotProduct Φ h θ w'⟩
      · rw [ex1A_transpose_mulVec]; dsimp only [w']; abel
      · rw [(ex1Q_eval_quad θ w').1]; exact hθ.1
      · intro j; rw [(ex1Q_eval_quad θ w').2 j]; exact hθ.2 j
  rw [genWorstCaseBound_def, himg, ← finDimWorstCaseBound_def,
    finDimWorstCaseBound_eq_infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test hPhi]

private theorem kernelBlockMat_train_eq_feature {x : Fin N → X} {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    kernelBlockMat H x x = trainFeatureMat Φ * (trainFeatureMat Φ)ᵀ := by
  ext p q
  have hentry : kernelBlockMat H x x p q =
      kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)
        (p.1.castSucc, p.2) (q.1.castSucc, q.2) := by
    simp only [kernelBlockMat_apply, Fin.snoc_castSucc]
  rw [hentry, hPhi.1]; simp only [Matrix.mul_apply, transpose_apply, trainFeatureMat_apply]

private theorem kernelBlockMat_test_train_apply {x : Fin N → X} {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    (a : Fin n_f) (q : Fin N × Fin n_f) :
    kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x (0, a) q =
      (testFeatureMat Φ * (trainFeatureMat Φ)ᵀ) a q := by
  have hentry : kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x (0, a) q =
      kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)
        (Fin.last N, a) (q.1.castSucc, q.2) := by
    simp only [kernelBlockMat_apply, Fin.snoc_last, Fin.snoc_castSucc]
  rw [hentry, hPhi.1]
  simp only [Matrix.mul_apply, transpose_apply, testFeatureMat_apply, trainFeatureMat_apply]

private theorem kernelBlockMat_train_test_apply {x : Fin N → X} {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    (p : Fin N × Fin n_f) (b : Fin n_f) :
    kernelBlockMat H x (fun _ : Fin 1 ↦ x_test) p (0, b) =
      (trainFeatureMat Φ * (testFeatureMat Φ)ᵀ) p b := by
  have htr : kernelBlockMat H x (fun _ : Fin 1 ↦ x_test) p (0, b) =
      kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x (0, b) p := by
    rw [← kernelBlockMat_transpose H (fun _ : Fin 1 ↦ x_test) x, transpose_apply]
  rw [htr, kernelBlockMat_test_train_apply H hPhi]
  simp only [Matrix.mul_apply, transpose_apply]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private theorem kernelBlockMat_test_test_apply {x : Fin N → X} {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    (a b : Fin n_f) :
    kernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) (0, a) (0, b) =
      (testFeatureMat Φ * (testFeatureMat Φ)ᵀ) a b := by
  have hentry :
      kernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) (0, a) (0, b) =
        kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)
          (Fin.last N, a) (Fin.last N, b) := by
    simp only [kernelBlockMat_apply, Fin.snoc_last]
  rw [hentry, hPhi.1]; simp only [Matrix.mul_apply, transpose_apply, testFeatureMat_apply]

private theorem genQMat_ex1_inv {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {lam : Fin (n_con + 1) → ℝ} (hlam : lam ∈ genPosOrthant (n_con + 1)) :
    (genQMat (ex1Q P_w r) lam)⁻¹ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((lam 0)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)) 0 0
          (ex1NoiseCovMat P_w lam)) := by
  have hQ_eq : genQMat (ex1Q P_w r) lam =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (lam 0 • (1 : Matrix (Fin r) (Fin r) ℝ)) 0 0
          (ex1NoisePrecMat P_w lam)) := by
    rw [genQMat_def, Fin.sum_univ_succ]; ext a b
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ex1Q,
      Fin.cons_zero, Fin.cons_succ, Matrix.reindex_apply, Matrix.submatrix_apply,
      ex1NoisePrecMat_def]
    rcases finSumFinEquiv.symm a with i | i <;> rcases finSumFinEquiv.symm b with j | j <;> simp
  rw [hQ_eq]; refine Matrix.inv_eq_right_inv ?_; rw [reindex_mul]
  have hPinv : ex1NoisePrecMat P_w lam * ex1NoiseCovMat P_w lam = 1 :=
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (ex1NoisePrecMat_posDef hpsd hpd hlam).isUnit)
  have hprod :
      Matrix.fromBlocks (lam 0 • (1 : Matrix (Fin r) (Fin r) ℝ)) 0 0 (ex1NoisePrecMat P_w lam) *
        Matrix.fromBlocks ((lam 0)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)) 0 0
          (ex1NoiseCovMat P_w lam) =
      (1 : Matrix (Fin r ⊕ Fin N) (Fin r ⊕ Fin N) ℝ) := by
    rw [Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;>
      simp [Matrix.mul_smul, hPinv, (hlam 0).ne', Matrix.one_apply]
  rw [hprod]; ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq]

private theorem fromCols_mul_fromBlocks_mul_fromRows {m₁ r₁ n₁ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin r₁) ℝ) (B₂ : Matrix (Fin m₁) (Fin n₁) ℝ)
    (D₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (D₂ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (R₁ : Matrix (Fin r₁) (Fin m₁) ℝ) (R₂ : Matrix (Fin n₁) (Fin m₁) ℝ) :
    Matrix.fromCols B₁ B₂ * Matrix.fromBlocks D₁ 0 0 D₂ * Matrix.fromRows R₁ R₂ =
      B₁ * D₁ * R₁ + B₂ * D₂ * R₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, Finset.sum_mul]

private theorem genMMat_ex1_eq {x : Fin N → X} (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} (hpsd : ∀ j, (P_w j).PosSemidef)
    (hpd : (∑ j, P_w j).PosDef) {x_test : X} {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {lam : Fin (n_con + 1) → ℝ} (hlam : lam ∈ genPosOrthant (n_con + 1)) :
    genMMat (ex1A c Φ) (ex1Q P_w r) lam = ex1GramMat H x c P_w lam := by
  rw [genMMat_def, ex1A_transpose_eq, genQMat_ex1_inv hpsd hpd hlam]
  change Matrix.reindex (Equiv.refl (Fin N)) finSumFinEquiv _ *
    Matrix.reindex finSumFinEquiv finSumFinEquiv _ *
    Matrix.reindex finSumFinEquiv (Equiv.refl (Fin N)) _ = _
  rw [reindex_mul, reindex_mul, fromCols_mul_fromBlocks_mul_fromRows]
  have hrefl : ∀ M : Matrix (Fin N) (Fin N) ℝ,
      Matrix.reindex (Equiv.refl (Fin N)) (Equiv.refl (Fin N)) M = M := fun _ ↦ rfl
  rw [hrefl, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, ex1GramMat_def, ex1ScaledKernelBlockMat_def,
    kernelBlockMat_train_eq_feature H hPhi]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private theorem genMeanVec_ex1_dot {x : Fin N → X} (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {lam : Fin (n_con + 1) → ℝ} (hlam : lam ∈ genPosOrthant (n_con + 1)) :
    ex1P Φ h ⬝ᵥ genMeanVec (ex1A c Φ) y (ex1Q P_w r) lam =
      ⟪h, ex1PosteriorMean H x c y P_w lam x_test⟫_ℝ := by
  rw [genMeanVec_def, genQMat_ex1_inv hpsd hpd hlam, genMMat_ex1_eq H c hpsd hpd hPhi hlam,
    ex1PosteriorMean_def, PiLp.inner_apply, ex1A_mulVec]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  rw [← Matrix.mulVec_mulVec y
    (ex1ScaledKernelBlockMat H (fun _ : Fin 1 ↦ x_test) x lam * measBlockMat c)]
  set u := (ex1GramMat H x c P_w lam)⁻¹ *ᵥ y
  have hp : ex1P Φ h ∘ finSumFinEquiv = Sum.elim ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp) 0 := by
    ext s; simp [ex1P]
  have hKC : ∀ a j, (ex1ScaledKernelBlockMat H (fun _ : Fin 1 ↦ x_test) x lam * measBlockMat c)
      (0, a) j =
      (lam 0)⁻¹ * (testFeatureMat Φ * ((trainFeatureMat Φ)ᵀ * measBlockMat c)) a j := by
    intro a j
    rw [ex1ScaledKernelBlockMat_def, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      ← Matrix.mul_assoc]
    congr 1
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [kernelBlockMat_test_train_apply H hPhi a p, Matrix.mul_apply]
  rw [dotProduct_reindex_mulVec, hp, sumElim_comp_symm_comp, fromBlocks_diag_mulVec,
    sumElim_dotProduct_sumElim, zero_dotProduct, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.mulVec_transpose (testFeatureMat Φ) h.ofLp,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp only [dotProduct, mulVec, hKC, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem quadForm_conj {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (v : Fin m → ℝ) :
    v ⬝ᵥ ((M * G * Mᵀ) *ᵥ v) = (Mᵀ *ᵥ v) ⬝ᵥ (G *ᵥ (Mᵀ *ᵥ v)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

private theorem genCovMat_ex1_quad {x : Fin N → X} (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} (hpsd : ∀ j, (P_w j).PosSemidef)
    (hpd : (∑ j, P_w j).PosDef) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {lam : Fin (n_con + 1) → ℝ} (hlam : lam ∈ genPosOrthant (n_con + 1)) :
    ex1P Φ h ⬝ᵥ (genCovMat (ex1A c Φ) (ex1Q P_w r) lam *ᵥ ex1P Φ h) =
      h.ofLp ⬝ᵥ (ex1PosteriorCov H x c P_w lam x_test *ᵥ h.ofLp) := by
  rw [genCovMat_def, Matrix.sub_mulVec, dotProduct_sub]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [genQMat_ex1_inv hpsd hpd hlam, genMMat_ex1_eq H c hpsd hpd hPhi hlam]
  set q := (testFeatureMat Φ)ᵀ *ᵥ h.ofLp
  set Qinv := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((lam 0)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)) 0 0 (ex1NoiseCovMat P_w lam))
  have hp : ex1P Φ h ∘ finSumFinEquiv = Sum.elim q 0 := by ext s; simp [ex1P, q]
  have hQinv_p : Qinv *ᵥ ex1P Φ h =
      Sum.elim ((lam 0)⁻¹ • q) (0 : Fin N → ℝ) ∘ finSumFinEquiv.symm := by
    dsimp only [Qinv]; rw [reindex_mulVec, hp, fromBlocks_diag_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero]
  have hterm1 : ex1P Φ h ⬝ᵥ (Qinv *ᵥ ex1P Φ h) = (lam 0)⁻¹ * (q ⬝ᵥ q) := by
    rw [hQinv_p, dotProduct_reindex finSumFinEquiv, hp, sumElim_comp_symm_comp,
      sumElim_dotProduct_sumElim, dotProduct_zero, add_zero, dotProduct_smul, smul_eq_mul]
  have hv : (ex1A c Φ)ᵀ *ᵥ (Qinv *ᵥ ex1P Φ h) =
      (lam 0)⁻¹ • ((measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ q)) := by
    rw [hQinv_p, ex1A_transpose_eq, reindex_mulVec, sumElim_comp_symm_comp, Matrix.fromCols_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Equiv.refl_symm, Equiv.coe_refl,
      Function.comp_id]
  have hterm2 :
      ex1P Φ h ⬝ᵥ (Qinv *ᵥ (ex1A c Φ *ᵥ ((ex1GramMat H x c P_w lam)⁻¹ *ᵥ
        ((ex1A c Φ)ᵀ *ᵥ (Qinv *ᵥ ex1P Φ h))))) =
      ((lam 0)⁻¹ • ((measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ q))) ⬝ᵥ
        ((ex1GramMat H x c P_w lam)⁻¹ *ᵥ
          ((lam 0)⁻¹ • ((measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ q)))) := by
    rw [hv, ex1A_mulVec, dotProduct_reindex_mulVec, hp, sumElim_comp_symm_comp,
      fromBlocks_diag_mulVec, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
    rw [← smul_dotProduct]
  have hcov_eq : ex1PosteriorCov H x c P_w lam x_test =
      (lam 0)⁻¹ • (testFeatureMat Φ * (testFeatureMat Φ)ᵀ) -
        (((lam 0)⁻¹ • (testFeatureMat Φ * (trainFeatureMat Φ)ᵀ)) * measBlockMat c) *
          (ex1GramMat H x c P_w lam)⁻¹ *
          (((lam 0)⁻¹ • (testFeatureMat Φ * (trainFeatureMat Φ)ᵀ)) * measBlockMat c)ᵀ := by
    rw [ex1PosteriorCov_def, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    ext a b
    have h1 : ex1ScaledKernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) lam
        (0, a) (0, b) = ((lam 0)⁻¹ • (testFeatureMat Φ * (testFeatureMat Φ)ᵀ)) a b := by
      rw [ex1ScaledKernelBlockMat_def, Matrix.smul_apply, Matrix.smul_apply,
        kernelBlockMat_test_test_apply H hPhi a b]
    have h2 : ∀ p, ex1ScaledKernelBlockMat H (fun _ : Fin 1 ↦ x_test) x lam (0, a) p =
        ((lam 0)⁻¹ • (testFeatureMat Φ * (trainFeatureMat Φ)ᵀ)) a p := fun p ↦ by
      rw [ex1ScaledKernelBlockMat_def, Matrix.smul_apply, Matrix.smul_apply,
        kernelBlockMat_test_train_apply H hPhi a p]
    have h3 : ∀ p, ex1ScaledKernelBlockMat H x (fun _ : Fin 1 ↦ x_test) lam p (0, b) =
        ((lam 0)⁻¹ • (trainFeatureMat Φ * (testFeatureMat Φ)ᵀ)) p b := fun p ↦ by
      rw [ex1ScaledKernelBlockMat_def, Matrix.smul_apply, Matrix.smul_apply,
        kernelBlockMat_train_test_apply H hPhi p b]
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, h1, h2, h3, Matrix.mul_assoc]
  rw [hterm1, hterm2, hcov_eq, Matrix.sub_mulVec, dotProduct_sub]
  have h1 : (lam 0)⁻¹ * (q ⬝ᵥ q) =
      h.ofLp ⬝ᵥ (((lam 0)⁻¹ • (testFeatureMat Φ * (testFeatureMat Φ)ᵀ)) *ᵥ h.ofLp) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
    dsimp only [q]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, dotProduct_comm]
  have h2 :
      ((lam 0)⁻¹ • ((measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ q))) ⬝ᵥ
        ((ex1GramMat H x c P_w lam)⁻¹ *ᵥ
          ((lam 0)⁻¹ • ((measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ q)))) =
      h.ofLp ⬝ᵥ (((((lam 0)⁻¹ • (testFeatureMat Φ * (trainFeatureMat Φ)ᵀ)) * measBlockMat c) *
        (ex1GramMat H x c P_w lam)⁻¹ *
        (((lam 0)⁻¹ • (testFeatureMat Φ * (trainFeatureMat Φ)ᵀ)) * measBlockMat c)ᵀ) *ᵥ h.ofLp)
          := by
    rw [quadForm_conj]
    have hL : ((((lam 0)⁻¹ • (testFeatureMat Φ * (trainFeatureMat Φ)ᵀ)) * measBlockMat c)ᵀ *ᵥ
        h.ofLp) = (lam 0)⁻¹ • ((measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ q)) := by
      rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mulVec]
      dsimp only [q]; simp only [Matrix.mulVec_mulVec]
    rw [hL]
  rw [h1, h2]

private theorem genBeta_ex1_eq {x : Fin N → X} (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} (hpsd : ∀ j, (P_w j).PosSemidef)
    (hpd : (∑ j, P_w j).PosDef) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ) {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {lam : Fin (n_con + 1) → ℝ} (hlam : lam ∈ genPosOrthant (n_con + 1)) :
    genBeta (ex1A c Φ) y (ex1Q P_w r) (ex1Gamma Γ_f Γ_w) lam =
      ex1Beta H x c y P_w Γ_w Γ_f lam := by
  have hgam : genGammaSq (ex1Gamma Γ_f Γ_w) lam = ex1GammaSq Γ_w Γ_f lam := by
    rw [genGammaSq_def, Fin.sum_univ_succ, ex1GammaSq_def]; simp [ex1Gamma]
  rw [genBeta_def, ex1Beta_def, hgam, genMMat_ex1_eq H c hpsd hpd hPhi hlam]

private theorem genConvexDualObj_ex1_eq {x : Fin N → X} (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} (hpsd : ∀ j, (P_w j).PosSemidef)
    (hpd : (∑ j, P_w j).PosDef) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {lam : Fin (n_con + 1) → ℝ} (hlam : lam ∈ genPosOrthant (n_con + 1)) :
    genConvexDualObj (ex1P Φ h) (ex1A c Φ) y (ex1Q P_w r) (ex1Gamma Γ_f Γ_w) lam =
      ex1ConvexDualObj H x c y P_w Γ_w Γ_f h x_test lam := by
  rw [genConvexDualObj_def, ex1ConvexDualObj_def, genMeanVec_ex1_dot H c y hpsd hpd h x_test hPhi
    hlam, genCovMat_ex1_quad H c hpsd hpd h x_test hPhi hlam,
    genBeta_ex1_eq H c y hpsd hpd Γ_w Γ_f hPhi hlam]

private theorem genInvexDualObj_ex1_eq {x : Fin N → X} (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} (hpsd : ∀ j, (P_w j).PosSemidef)
    (hpd : (∑ j, P_w j).PosDef) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {φ : Fin n_con → ℝ} (hφ : φ ∈ genPosOrthant n_con) :
    genInvexDualObj (ex1P Φ h) (ex1A c Φ) y (ex1Q P_w r) (ex1Gamma Γ_f Γ_w)
        ((thm1Trafo n_con).ρ φ) =
      ex1InvexDualObj H x c y P_w Γ_w Γ_f h x_test φ := by
  have hlam : (thm1Trafo n_con).ρ φ ∈ genPosOrthant (n_con + 1) :=
    (thm1Trafo n_con).rho_pos φ hφ
  rw [genInvexDualObj_def, ex1InvexDualObj_def]; dsimp only
  rw [genMeanVec_ex1_dot H c y hpsd hpd h x_test hPhi hlam,
    genCovMat_ex1_quad H c hpsd hpd h x_test hPhi hlam,
    genBeta_ex1_eq H c y hpsd hpd Γ_w Γ_f hPhi hlam]

end PrivateBlockReduction

/-! ### Recovering Theorem 1 from Theorems 2 and 3 (Corollaries in Appendix E.4) -/

section MainCorollaries

variable {X : Type*} {N n_f n_con : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

/-- **Convex formulation of Theorem 1 — Strong Duality**
(`\label{thm:app_general_examples_recover_convex}`, `main.tex:1628–1643`):
Under Assumptions 1 and 2 (`BoundedNoiseAssump`, `RKHSNormAssump`) and measurement consistency
(`DataConsistent`), for any positive-semidefinite matrix-valued kernel `k`,
`\overline{f}_h(x_{N+1})` equals `\inf_{λ ∈ ℝ_{>0}^{n_con + 1}} \overline{f}^λ_h(x_{N+1})`. -/
private theorem exists_ex1Reduction {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (x_test : X) :
    ∃ (r : ℕ) (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ),
      IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ ∧
        GenNoiseAssump (ex1Q P_w r) ∧
        GenSlaterAssump (ex1A c Φ) y (ex1Q P_w r) (ex1Gamma Γ_f Γ_w) ∧
        Function.Injective (ex1A c Φ).mulVec := by
  obtain ⟨r, Φ, _, hPhi⟩ :=
    exists_isFeatureFactorization (kernelBlockMat_posSemidef H (Fin.snoc x x_test))
  exact ⟨r, Φ, hPhi, ex1Q_genNoiseAssump (r := r) hw.2.1 hw.2.2.1,
    ex1_genSlaterAssump H x_test hw hf hdata hPhi, ex1A_injective c Φ⟩

/-- **Convex formulation of Theorem 1 — Strong Duality**
(`\label{thm:app_general_examples_recover_convex}`, `main.tex:1628–1643`):
Under Assumptions 1 and 2 (`BoundedNoiseAssump`, `RKHSNormAssump`) and measurement consistency
(`DataConsistent`), for any positive-semidefinite matrix-valued kernel `k`,
`\overline{f}_h(x_{N+1})` equals `\inf_{λ ∈ ℝ_{>0}^{n_con + 1}} \overline{f}^λ_h(x_{N+1})`. -/
theorem ex1WorstCaseBound_eq_sInf_ex1ConvexDualObj {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test =
      sInf { d : ℝ | ∃ lam ∈ genPosOrthant (n_con + 1),
        d = ex1ConvexDualObj H x c y P_w Γ_w Γ_f h x_test lam } := by
  obtain ⟨r, Φ, hPhi, hQ, hSl, hA⟩ := exists_ex1Reduction H hw hf hdata x_test
  rw [← genWorstCaseBound_ex1_eq_infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test hPhi,
    genWorstCaseBound_eq_sInf_genConvexDualObj (ex1P Φ h) hQ hSl hA]
  congr 1; ext d; constructor <;> rintro ⟨lam, hlam, rfl⟩
  · exact ⟨lam, hlam, genConvexDualObj_ex1_eq H c y hw.2.1 hw.2.2.1 Γ_w Γ_f h x_test hPhi hlam⟩
  · exact ⟨lam, hlam,
      (genConvexDualObj_ex1_eq H c y hw.2.1 hw.2.2.1 Γ_w Γ_f h x_test hPhi hlam).symm⟩

/-- **Convex formulation of Theorem 1 — Convexity**
(`\label{thm:app_general_examples_recover_convex}`, `main.tex:1642`):
For any positive-semidefinite kernel `k`, `\overline{f}^λ_h(x_{N+1})` is convex on
`ℝ_{>0}^{n_con + 1}`. -/
theorem convexOn_ex1ConvexDualObj {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    ConvexOn ℝ (genPosOrthant (n_con + 1))
      (ex1ConvexDualObj H x c y P_w Γ_w Γ_f h x_test) := by
  obtain ⟨r, Φ, hPhi, hQ, hSl, hA⟩ := exists_ex1Reduction H hw hf hdata x_test
  exact (convexOn_genConvexDualObj (ex1P Φ h) hQ hSl hA).congr fun lam hlam ↦
    genConvexDualObj_ex1_eq H c y hw.2.1 hw.2.2.1 Γ_w Γ_f h x_test hPhi hlam

/-- **Convex formulation of Theorem 1 — Smoothness**
(`\label{thm:app_general_examples_recover_convex}`, `main.tex:1628–1643`):
`\overline{f}^λ_h(x_{N+1})` is Fréchet differentiable at every `λ₀ ∈ ℝ_{>0}^{n_con + 1}`. -/
theorem differentiableAt_ex1ConvexDualObj {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {lam₀ : Fin (n_con + 1) → ℝ} (hlam₀ : lam₀ ∈ genPosOrthant (n_con + 1)) :
    DifferentiableAt ℝ (ex1ConvexDualObj H x c y P_w Γ_w Γ_f h x_test) lam₀ := by
  obtain ⟨r, Φ, hPhi, hQ, hSl, hA⟩ := exists_ex1Reduction H hw hf hdata x_test
  refine (differentiableAt_genConvexDualObj (ex1P Φ h) hQ hSl hA hlam₀).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_genPosOrthant (n_con + 1)).mem_nhds hlam₀] with lam hlam
  exact (genConvexDualObj_ex1_eq H c y hw.2.1 hw.2.2.1 Γ_w Γ_f h x_test hPhi hlam).symm

/-- **Invex formulation recovering Theorem 1 — Strong Duality**
(`\label{thm:app_optimal_invex_ex_1_recover}`, `main.tex:1768–1785`):
Under Assumptions 1 and 2 (`BoundedNoiseAssump`, `RKHSNormAssump`) and measurement consistency
(`DataConsistent`), for any positive-semidefinite kernel `k`, `\overline{f}_h(x_{N+1})` equals
`\inf_{φ ∈ ℝ_{>0}^{n_con}} \overline{f}^φ_h(x_{N+1})`. -/
theorem ex1WorstCaseBound_eq_sInf_ex1InvexDualObj {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test =
      sInf { d : ℝ | ∃ φ ∈ genPosOrthant n_con,
        d = ex1InvexDualObj H x c y P_w Γ_w Γ_f h x_test φ } := by
  obtain ⟨r, Φ, hPhi, hQ, hSl, hA⟩ := exists_ex1Reduction H hw hf hdata x_test
  rw [← genWorstCaseBound_ex1_eq_infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test hPhi,
    genWorstCaseBound_eq_sInf_genInvexDualObj (ex1P Φ h) hQ hSl hA (thm1Trafo n_con)]
  congr 1; ext d; constructor <;> rintro ⟨φ, hφ, rfl⟩
  · have hφ' : φ ∈ genPosOrthant n_con := hφ
    exact ⟨φ, hφ', genInvexDualObj_ex1_eq H c y hw.2.1 hw.2.2.1 Γ_w Γ_f h x_test hPhi hφ'⟩
  · exact ⟨φ, hφ, (genInvexDualObj_ex1_eq H c y hw.2.1 hw.2.2.1 Γ_w Γ_f h x_test hPhi hφ).symm⟩

/-- **Invex formulation recovering Theorem 1 — Invexity Equivalence**
(`\label{thm:app_optimal_invex_ex_1_recover}`, `main.tex:1768–1785`):
For any positive-semidefinite kernel `k`, `φ⋆ ∈ ℝ_{>0}^{n_con}` is a global minimizer of
`\overline{f}^φ_h(x_{N+1})` on `ℝ_{>0}^{n_con}` if and only if
`fderiv ℝ (ex1InvexDualObj ...) φ⋆ = 0`. -/
theorem ex1InvexDualObj_invex_iff {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {φ_star : Fin n_con → ℝ} (hφ_star : φ_star ∈ genPosOrthant n_con) :
    (∀ φ ∈ genPosOrthant n_con,
        ex1InvexDualObj H x c y P_w Γ_w Γ_f h x_test φ_star ≤
          ex1InvexDualObj H x c y P_w Γ_w Γ_f h x_test φ) ↔
      fderiv ℝ (ex1InvexDualObj H x c y P_w Γ_w Γ_f h x_test) φ_star = 0 := by
  obtain ⟨r, Φ, hPhi, hQ, hSl, hA⟩ := exists_ex1Reduction H hw hf hdata x_test
  have heq : ∀ {φ : Fin n_con → ℝ}, φ ∈ genPosOrthant n_con →
      ex1InvexDualObj H x c y P_w Γ_w Γ_f h x_test φ =
        genInvexDualObj (ex1P Φ h) (ex1A c Φ) y (ex1Q P_w r) (ex1Gamma Γ_f Γ_w)
          ((thm1Trafo n_con).ρ φ) :=
    fun hφ ↦ (genInvexDualObj_ex1_eq H c y hw.2.1 hw.2.2.1 Γ_w Γ_f h x_test hPhi hφ).symm
  have hev : ex1InvexDualObj H x c y P_w Γ_w Γ_f h x_test =ᶠ[𝓝 φ_star]
      fun φ ↦ genInvexDualObj (ex1P Φ h) (ex1A c Φ) y (ex1Q P_w r) (ex1Gamma Γ_f Γ_w)
        ((thm1Trafo n_con).ρ φ) := by
    filter_upwards [(isOpen_genPosOrthant n_con).mem_nhds hφ_star] with φ hφ; exact heq hφ
  have hiff := genInvexDualObj_comp_invex_iff (ex1P Φ h) hQ hSl hA (thm1Trafo n_con) hφ_star
  rw [hev.fderiv_eq]
  refine Iff.trans ?_ hiff
  constructor <;> intro hmin φ hφ
  · have hφ' : φ ∈ genPosOrthant n_con := hφ
    simpa only [heq hφ_star, heq hφ'] using hmin φ hφ'
  · simpa only [heq hφ_star, heq hφ] using hmin φ hφ

/-- **Invex formulation recovering Theorem 1 — `VariationalAnalysis.IsDiffInvexOn`**
(`\label{thm:app_optimal_invex_ex_1_recover}`, `main.tex:1784`):
For any positive-semidefinite kernel `k`, `\overline{f}^φ_h(x_{N+1})` is differentiably invex on
`ℝ_{>0}^{n_con}`. -/
theorem ex1InvexDualObj_isDiffInvexOn {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    VariationalAnalysis.IsDiffInvexOn (genPosOrthant n_con)
      (ex1InvexDualObj H x c y P_w Γ_w Γ_f h x_test) := by
  rw [VariationalAnalysis.isDiffInvexOn_iff]
  refine ⟨fun φ₀ hφ₀ ↦ ?_, fun φ_star hφ_star hcrit ↦ ?_⟩
  · obtain ⟨r, Φ, hPhi, hQ, hSl, hA⟩ := exists_ex1Reduction H hw hf hdata x_test
    have hdiff := differentiableAt_genInvexDualObj_comp (ex1P Φ h) hQ hSl hA (thm1Trafo n_con) hφ₀
    have hev : ex1InvexDualObj H x c y P_w Γ_w Γ_f h x_test =ᶠ[𝓝 φ₀]
        fun φ ↦ genInvexDualObj (ex1P Φ h) (ex1A c Φ) y (ex1Q P_w r) (ex1Gamma Γ_f Γ_w)
          ((thm1Trafo n_con).ρ φ) := by
      filter_upwards [(isOpen_genPosOrthant n_con).mem_nhds hφ₀] with φ hφ
      exact (genInvexDualObj_ex1_eq H c y hw.2.1 hw.2.2.1 Γ_w Γ_f h x_test hPhi hφ).symm
    exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt
  · exact isMinOn_iff.mpr ((ex1InvexDualObj_invex_iff H hw hf hdata h x_test hφ_star).mpr hcrit)

end MainCorollaries

end Papers.arxiv_2603_16481
