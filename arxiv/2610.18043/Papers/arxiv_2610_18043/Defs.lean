module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, Frederik Fabricius-Bjerre,
   "How to Train Your Intercept: A Comparison of Intercept Update Strategies in Coordinate
   Descent", arXiv:2610.18043 (v1), https://arxiv.org/abs/2610.18043v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

/-!
# GLM Empirical Objectives, Curvature Blocks, and Intercept Update Strategies

Formalizes the foundational definitions, generalized linear model (GLM) loss families, partial
derivative and Hessian block formulas, normalized intercept–coefficient coupling, profiled
objectives, Schur-complement curvatures, and coordinate/intercept update operators from Section 1
and Section 3 of Johan Larsson and Frederik Fabricius-Bjerre, *"How to Train Your Intercept: A
Comparison of Intercept Update Strategies in Coordinate Descent"* (`arXiv:2610.18043v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_18043.linPred`, `Papers.arxiv_2610_18043.empiricalLoss`,
  `Papers.arxiv_2610_18043.primalObjective`: linear predictor $\eta_i = x_i^\top \beta + \beta_0$,
  observation-averaged empirical GLM loss $F(\beta_0, \beta)$, and separable composite primal
  objective $P(\beta_0, \beta) = F(\beta_0, \beta) + \sum_j g_j(\beta_j)$.
- `Papers.arxiv_2610_18043.partialIntercept`, `Papers.arxiv_2610_18043.partialCoord`,
  `Papers.arxiv_2610_18043.hessian00`, `Papers.arxiv_2610_18043.hessian0j`,
  `Papers.arxiv_2610_18043.hessianjk`: partial derivatives $\partial_0 F$, $\partial_j F$ and
  second-order curvature entries $H_{00}$, $H_{0j}$, $H_{jk}$ for general smooth objectives,
  together with empirical GLM closed-form identities in terms of generalized residuals and weights
  $w_i = f''(\eta_i; y_i)$.
- `Papers.arxiv_2610_18043.normalizedCoupling`, `Papers.arxiv_2610_18043.profiledObjective`,
  `Papers.arxiv_2610_18043.schurHessian`, `Papers.arxiv_2610_18043.schurDiag`: normalized
  intercept–coefficient coupling $\rho_{0j} \in [-1, 1]$, profiled objective
  $\tilde F(\beta) = \inf_{\beta_0} F(\beta_0, \beta)$, and Schur-complement curvature blocks.
- `Papers.arxiv_2610_18043.gaussianLoss`, `Papers.arxiv_2610_18043.binomialLoss`,
  `Papers.arxiv_2610_18043.poissonLoss`, `Papers.arxiv_2610_18043.multinomialLoss`: the four
  canonical-link GLM families in Table 1, their generalized residual identities, Gaussian
  centering decoupling, binomial global curvature bound $1/4$, and unbounded Poisson curvature.
- `Papers.arxiv_2610_18043.newtonInterceptUpdate`,
  `Papers.arxiv_2610_18043.dampedNewtonInterceptUpdate`,
  `Papers.arxiv_2610_18043.gradientInterceptUpdate`,
  `Papers.arxiv_2610_18043.armijoCondition`, `Papers.arxiv_2610_18043.coordProxUpdate`: the
  intercept and proximal-coordinate update operators of Algorithm 1.

## Source correspondence

- `main.tex`, Equation `eq-primal-problem` (lines 373–392),
  Table `tbl-glm` (lines 587–651), Section `coordinate-descent` and Algorithm `algo-cd`
  (lines 653–760), Section `what-sets-the-intercept-apart` (lines 762–812), and Section
  `cross-influence-of-intercept-and-coefficients` including Equations `eq-rho`, `eq-schur`, and
  `eq-schur-diag` (lines 814–912) of `arXiv:2610.18043v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_18043

open scoped BigOperators NNReal
open Real Set Finset

/-! ### Empirical GLM objective and partial derivatives -/

section EmpiricalModel

variable {n p : ℕ}

/-- Linear predictor $\eta_i = \sum_j X_{ij} \beta_j + \beta_0$ for observation $i$. -/
def linPred (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (i : Fin n) : ℝ :=
  (∑ j : Fin p, X i j * β j) + β₀

theorem linPred_def (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    linPred X β₀ β = fun i ↦ (∑ j : Fin p, X i j * β j) + β₀ :=
  (rfl)

@[simp]
theorem linPred_apply (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    linPred X β₀ β i = (∑ j : Fin p, X i j * β j) + β₀ :=
  (rfl)

/-- Observation-averaged GLM loss $F(\beta_0, \beta) = \frac{1}{n} \sum_{i=1}^n f(\eta_i; y_i)$. -/
noncomputable def empiricalLoss (f : ℝ → ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f (linPred X β₀ β i) (y i)

theorem empiricalLoss_def (f : ℝ → ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    empiricalLoss f X y =
      fun β₀ β ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (linPred X β₀ β i) (y i) :=
  (rfl)

@[simp]
theorem empiricalLoss_apply (f : ℝ → ℝ → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    empiricalLoss f X y β₀ β =
      (n : ℝ)⁻¹ * ∑ i : Fin n, f (linPred X β₀ β i) (y i) :=
  (rfl)

/-- Primal composite objective $P(\beta_0, \beta) = F(\beta_0, \beta) + \sum_{j=1}^p g_j(\beta_j)$
with an unpenalized intercept $\beta_0$ and separable coordinate penalties $g_j$. -/
def primalObjective (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (g : Fin p → ℝ → ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  F β₀ β + ∑ j : Fin p, g j (β j)

theorem primalObjective_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (g : Fin p → ℝ → ℝ) :
    primalObjective F g = fun β₀ β ↦ F β₀ β + ∑ j : Fin p, g j (β j) :=
  (rfl)

@[simp]
theorem primalObjective_apply (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (g : Fin p → ℝ → ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    primalObjective F g β₀ β = F β₀ β + ∑ j : Fin p, g j (β j) :=
  (rfl)

/-- Generalized residual $r_i = f'(\eta_i; y_i)$ of observation $i$. -/
noncomputable def obsResidual (f : ℝ → ℝ → ℝ) (η y : ℝ) : ℝ :=
  deriv (fun t ↦ f t y) η

theorem obsResidual_def (f : ℝ → ℝ → ℝ) :
    obsResidual f = fun η y ↦ deriv (fun t ↦ f t y) η :=
  (rfl)

theorem obsResidual_apply (f : ℝ → ℝ → ℝ) (η y : ℝ) :
    obsResidual f η y = deriv (fun t ↦ f t y) η :=
  (rfl)

/-- Observation curvature weight $w_i = f''(\eta_i; y_i)$. -/
noncomputable def obsWeight (f : ℝ → ℝ → ℝ) (η y : ℝ) : ℝ :=
  deriv (deriv (fun t ↦ f t y)) η

theorem obsWeight_def (f : ℝ → ℝ → ℝ) :
    obsWeight f = fun η y ↦ deriv (deriv (fun t ↦ f t y)) η :=
  (rfl)

theorem obsWeight_apply (f : ℝ → ℝ → ℝ) (η y : ℝ) :
    obsWeight f η y = deriv (deriv (fun t ↦ f t y)) η :=
  (rfl)

/-- Intercept partial derivative $\partial_0 F(\beta_0, \beta)$. -/
noncomputable def partialIntercept (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  deriv (fun t ↦ F t β) β₀

theorem partialIntercept_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) :
    partialIntercept F = fun β₀ β ↦ deriv (fun t ↦ F t β) β₀ :=
  (rfl)

@[simp]
theorem partialIntercept_apply (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    partialIntercept F β₀ β = deriv (fun t ↦ F t β) β₀ :=
  (rfl)

/-- Coordinate partial derivative $\partial_j F(\beta_0, \beta)$ along standard basis vector
$e_j$. -/
noncomputable def partialCoord (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  deriv (fun t : ℝ ↦ F β₀ (β + t • EuclideanSpace.single j (1 : ℝ))) 0

theorem partialCoord_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p) :
    partialCoord F j =
      fun β₀ β ↦ deriv (fun t : ℝ ↦ F β₀ (β + t • EuclideanSpace.single j (1 : ℝ))) 0 :=
  (rfl)

@[simp]
theorem partialCoord_apply (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    partialCoord F j β₀ β =
      deriv (fun t : ℝ ↦ F β₀ (β + t • EuclideanSpace.single j (1 : ℝ))) 0 :=
  (rfl)

/-- Intercept second partial derivative
$H_{00}(\beta_0, \beta) = \partial_0^2 F(\beta_0, \beta)$. -/
noncomputable def hessian00 (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  deriv (fun t ↦ partialIntercept F t β) β₀

theorem hessian00_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) :
    hessian00 F = fun β₀ β ↦ deriv (fun t ↦ partialIntercept F t β) β₀ :=
  (rfl)

@[simp]
theorem hessian00_apply (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    hessian00 F β₀ β = deriv (fun t ↦ partialIntercept F t β) β₀ :=
  (rfl)

/-- Intercept–coefficient cross partial derivative
$H_{0j}(\beta_0, \beta) = \partial_0 \partial_j F(\beta_0, \beta)$ (with respect to $\beta_0$ of
$\partial_j F$, equal to $\partial_j \partial_0 F$ when $F$ is $C^2$). -/
noncomputable def hessian0j (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  deriv (fun t ↦ partialCoord F j t β) β₀

theorem hessian0j_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p) :
    hessian0j F j = fun β₀ β ↦ deriv (fun t ↦ partialCoord F j t β) β₀ :=
  (rfl)

@[simp]
theorem hessian0j_apply (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    hessian0j F j β₀ β = deriv (fun t ↦ partialCoord F j t β) β₀ :=
  (rfl)

/-- Coefficient–coefficient second partial derivative
$H_{jk}(\beta_0, \beta) = \partial_k \partial_j F(\beta_0, \beta)$. -/
noncomputable def hessianjk (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j k : Fin p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  deriv (fun t : ℝ ↦ partialCoord F j β₀ (β + t • EuclideanSpace.single k (1 : ℝ))) 0

theorem hessianjk_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j k : Fin p) :
    hessianjk F j k = fun β₀ β ↦
      deriv (fun t : ℝ ↦ partialCoord F j β₀ (β + t • EuclideanSpace.single k (1 : ℝ))) 0 :=
  (rfl)

@[simp]
theorem hessianjk_apply (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j k : Fin p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    hessianjk F j k β₀ β =
      deriv (fun t : ℝ ↦ partialCoord F j β₀ (β + t • EuclideanSpace.single k (1 : ℝ))) 0 :=
  (rfl)

/-- Diagonal coordinate curvature $H_{jj}(\beta_0, \beta) = \partial_j^2 F(\beta_0, \beta)$. -/
noncomputable def hessianDiag (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  hessianjk F j j β₀ β

theorem hessianDiag_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p) :
    hessianDiag F j = hessianjk F j j :=
  (rfl)

@[simp]
theorem hessianDiag_apply (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    hessianDiag F j β₀ β = hessianjk F j j β₀ β :=
  (rfl)

/-! ### Chain-rule identities for empirical GLM gradients and Hessian blocks -/

private lemma linPred_add_single (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) (t : ℝ) (i : Fin n) :
    linPred X β₀ (β + t • EuclideanSpace.single j (1 : ℝ)) i =
      linPred X β₀ β i + t * X i j := by
  have hsingle : ∀ k : Fin p,
      (β + t • EuclideanSpace.single j (1 : ℝ)) k =
        β k + t * ite (k = j) (1 : ℝ) 0 := by
    intro k
    simp [PiLp.single_apply]
  simp only [linPred_apply, hsingle]
  have hsum :
      (∑ k : Fin p, X i k * (β k + t * ite (k = j) (1 : ℝ) 0)) =
        (∑ k : Fin p, X i k * β k) + t * X i j := by
    calc
      (∑ k : Fin p, X i k * (β k + t * ite (k = j) (1 : ℝ) 0))
          = (∑ k : Fin p, X i k * β k) +
              ∑ k : Fin p, X i k * (t * ite (k = j) (1 : ℝ) 0) := by
            simp [mul_add, Finset.sum_add_distrib]
      _ = (∑ k : Fin p, X i k * β k) +
            ∑ k : Fin p, ite (k = j) (t * X i j) 0 := by
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs with hkj
            · subst hkj; ring
            · ring
      _ = (∑ k : Fin p, X i k * β k) + t * X i j := by
            simp
  linarith

/-- Chain-rule formula for the intercept partial derivative of an empirical GLM loss:
$\partial_0 F(\beta_0, \beta) = \frac{1}{n} \sum_{i=1}^n f'(\eta_i; y_i)$. -/
theorem partialIntercept_empiricalLoss {f : ℝ → ℝ → ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (fun η ↦ f η (y i)) (linPred X β₀ β i)) :
    partialIntercept (empiricalLoss f X y) β₀ β =
      (n : ℝ)⁻¹ * ∑ i : Fin n, obsResidual f (linPred X β₀ β i) (y i) := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ f (linPred X t β i) (y i))
        (obsResidual f (linPred X β₀ β i) (y i)) β₀ := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ ↦ (∑ j : Fin p, X i j * β j) + t) 1 β₀ := by
      simpa using (hasDerivAt_id β₀).const_add (∑ j : Fin p, X i j * β j)
    have hbase : HasDerivAt (fun η ↦ f η (y i)) (obsResidual f (linPred X β₀ β i) (y i))
        ((∑ j : Fin p, X i j * β j) + β₀) := by
      rw [obsResidual_apply, ← linPred_apply]
      exact (hf i).hasDerivAt
    have hcomp := HasDerivAt.comp β₀ hbase hlin
    simpa [Function.comp_def, linPred_apply, mul_one] using hcomp
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, f (linPred X t β i) (y i))
      (∑ i : Fin n, obsResidual f (linPred X β₀ β i) (y i)) β₀ :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  rw [partialIntercept_apply]
  have heq : (fun t : ℝ ↦ empiricalLoss f X y t β) =
      fun t : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (linPred X t β i) (y i) := by
    ext t; rfl
  rw [heq]
  exact (hsum.const_mul (n : ℝ)⁻¹).deriv

/-- Chain-rule formula for the coordinate-$j$ partial derivative of an empirical GLM loss:
$\partial_j F(\beta_0, \beta) = \frac{1}{n} \sum_{i=1}^n X_{ij} f'(\eta_i; y_i)$. -/
theorem partialCoord_empiricalLoss {f : ℝ → ℝ → ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)} (j : Fin p)
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (fun η ↦ f η (y i)) (linPred X β₀ β i)) :
    partialCoord (empiricalLoss f X y) j β₀ β =
      (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * obsResidual f (linPred X β₀ β i) (y i) := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ f (linPred X β₀ (β + t • EuclideanSpace.single j (1 : ℝ)) i) (y i))
        (X i j * obsResidual f (linPred X β₀ β i) (y i)) 0 := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ ↦ linPred X β₀ β i + t * X i j) (X i j) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * X i j) (1 * X i j) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (X i j)
      simpa [one_mul] using h1.const_add (linPred X β₀ β i)
    have hbase : HasDerivAt (fun η ↦ f η (y i))
        (obsResidual f (linPred X β₀ β i) (y i)) (linPred X β₀ β i + 0 * X i j) := by
      rw [zero_mul, add_zero, obsResidual_apply]
      exact (hf i).hasDerivAt
    have hcomp := HasDerivAt.comp (0 : ℝ) hbase hlin
    have hcomp' : HasDerivAt (fun t : ℝ ↦ f (linPred X β₀ β i + t * X i j) (y i))
        (X i j * obsResidual f (linPred X β₀ β i) (y i)) 0 := by
      simpa [Function.comp_def, mul_comm] using hcomp
    have hcongr : (fun t : ℝ ↦ f (linPred X β₀ (β + t • EuclideanSpace.single j (1 : ℝ)) i) (y i)) =
        (fun t : ℝ ↦ f (linPred X β₀ β i + t * X i j) (y i)) := by
      ext t
      rw [linPred_add_single]
    rwa [hcongr]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin n,
        f (linPred X β₀ (β + t • EuclideanSpace.single j (1 : ℝ)) i) (y i))
      (∑ i : Fin n, X i j * obsResidual f (linPred X β₀ β i) (y i)) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  rw [partialCoord_apply]
  have heq : (fun t : ℝ ↦ empiricalLoss f X y β₀ (β + t • EuclideanSpace.single j (1 : ℝ))) =
      fun t : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        f (linPred X β₀ (β + t • EuclideanSpace.single j (1 : ℝ)) i) (y i) := by
    ext t; rfl
  rw [heq]
  exact (hsum.const_mul (n : ℝ)⁻¹).deriv

/-- Empirical intercept Hessian formula $H_{00} = \frac{1}{n} \sum_{i=1}^n w_i$. -/
theorem hessian00_empiricalLoss {f : ℝ → ℝ → ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ f η (y i)))
    (hf₂ : ∀ i : Fin n, DifferentiableAt ℝ (deriv (fun η ↦ f η (y i))) (linPred X β₀ β i)) :
    hessian00 (empiricalLoss f X y) β₀ β =
      (n : ℝ)⁻¹ * ∑ i : Fin n, obsWeight f (linPred X β₀ β i) (y i) := by
  have hfun : (fun t : ℝ ↦ partialIntercept (empiricalLoss f X y) t β) =
      fun t : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, obsResidual f (linPred X t β i) (y i) := by
    ext t
    exact partialIntercept_empiricalLoss fun i ↦ (hf₁ i) _
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ obsResidual f (linPred X t β i) (y i))
        (obsWeight f (linPred X β₀ β i) (y i)) β₀ := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ ↦ (∑ j : Fin p, X i j * β j) + t) 1 β₀ := by
      simpa using (hasDerivAt_id β₀).const_add (∑ j : Fin p, X i j * β j)
    have hbase : HasDerivAt (fun η ↦ obsResidual f η (y i))
        (obsWeight f (linPred X β₀ β i) (y i)) ((∑ j : Fin p, X i j * β j) + β₀) := by
      rw [obsResidual_def, obsWeight_apply, ← linPred_apply]
      exact (hf₂ i).hasDerivAt
    have hcomp := HasDerivAt.comp β₀ hbase hlin
    simpa [Function.comp_def, linPred_apply, mul_one] using hcomp
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, obsResidual f (linPred X t β i) (y i))
      (∑ i : Fin n, obsWeight f (linPred X β₀ β i) (y i)) β₀ :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  rw [hessian00_apply, hfun]
  exact (hsum.const_mul (n : ℝ)⁻¹).deriv

/-- Empirical intercept–coefficient cross-Hessian formula
$H_{0j} = \frac{1}{n} \sum_{i=1}^n X_{ij} w_i$. -/
theorem hessian0j_empiricalLoss {f : ℝ → ℝ → ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)} (j : Fin p)
    (hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ f η (y i)))
    (hf₂ : ∀ i : Fin n, DifferentiableAt ℝ (deriv (fun η ↦ f η (y i))) (linPred X β₀ β i)) :
    hessian0j (empiricalLoss f X y) j β₀ β =
      (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * obsWeight f (linPred X β₀ β i) (y i) := by
  have hfun : (fun t : ℝ ↦ partialCoord (empiricalLoss f X y) j t β) =
      fun t : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * obsResidual f (linPred X t β i) (y i) := by
    ext t
    exact partialCoord_empiricalLoss j fun i ↦ (hf₁ i) _
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ X i j * obsResidual f (linPred X t β i) (y i))
        (X i j * obsWeight f (linPred X β₀ β i) (y i)) β₀ := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ ↦ (∑ k : Fin p, X i k * β k) + t) 1 β₀ := by
      simpa using (hasDerivAt_id β₀).const_add (∑ k : Fin p, X i k * β k)
    have hbase : HasDerivAt (fun η ↦ obsResidual f η (y i))
        (obsWeight f (linPred X β₀ β i) (y i)) ((∑ k : Fin p, X i k * β k) + β₀) := by
      rw [obsResidual_def, obsWeight_apply, ← linPred_apply]
      exact (hf₂ i).hasDerivAt
    have hcomp := HasDerivAt.comp β₀ hbase hlin
    have hcomp' : HasDerivAt (fun t : ℝ ↦ obsResidual f (linPred X t β i) (y i))
        (obsWeight f (linPred X β₀ β i) (y i)) β₀ := by
      simpa [Function.comp_def, linPred_apply, mul_one] using hcomp
    exact hcomp'.const_mul (X i j)
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, X i j * obsResidual f (linPred X t β i) (y i))
      (∑ i : Fin n, X i j * obsWeight f (linPred X β₀ β i) (y i)) β₀ :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  rw [hessian0j_apply, hfun]
  exact (hsum.const_mul (n : ℝ)⁻¹).deriv

/-- Empirical coefficient–coefficient Hessian block formula
$H_{jk} = \frac{1}{n} \sum_{i=1}^n X_{ij} X_{ik} w_i$. -/
theorem hessianjk_empiricalLoss {f : ℝ → ℝ → ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)} (j k : Fin p)
    (hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ f η (y i)))
    (hf₂ : ∀ i : Fin n, DifferentiableAt ℝ (deriv (fun η ↦ f η (y i))) (linPred X β₀ β i)) :
    hessianjk (empiricalLoss f X y) j k β₀ β =
      (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * X i k * obsWeight f (linPred X β₀ β i) (y i) := by
  have hfun :
      (fun t : ℝ ↦
        partialCoord (empiricalLoss f X y) j β₀ (β + t • EuclideanSpace.single k (1 : ℝ))) =
      fun t : ℝ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          X i j * obsResidual f (linPred X β₀ β i + t * X i k) (y i) := by
    ext t
    rw [partialCoord_empiricalLoss j (fun i ↦ (hf₁ i) _)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [linPred_add_single]
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ X i j * obsResidual f (linPred X β₀ β i + t * X i k) (y i))
        (X i j * X i k * obsWeight f (linPred X β₀ β i) (y i)) 0 := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ ↦ linPred X β₀ β i + t * X i k) (X i k) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * X i k) (1 * X i k) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (X i k)
      simpa [one_mul] using h1.const_add (linPred X β₀ β i)
    have hbase : HasDerivAt (fun η ↦ obsResidual f η (y i))
        (obsWeight f (linPred X β₀ β i) (y i)) (linPred X β₀ β i + 0 * X i k) := by
      rw [zero_mul, add_zero, obsResidual_def, obsWeight_apply]
      exact (hf₂ i).hasDerivAt
    have hcomp := HasDerivAt.comp (0 : ℝ) hbase hlin
    have hcomp' : HasDerivAt (fun t : ℝ ↦ obsResidual f (linPred X β₀ β i + t * X i k) (y i))
        (obsWeight f (linPred X β₀ β i) (y i) * X i k) 0 := by
      simpa [Function.comp_def] using hcomp
    have hmul := hcomp'.const_mul (X i j)
    have hval : X i j * (obsWeight f (linPred X β₀ β i) (y i) * X i k) =
        X i j * X i k * obsWeight f (linPred X β₀ β i) (y i) := by ring
    rwa [hval] at hmul
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin n, X i j * obsResidual f (linPred X β₀ β i + t * X i k) (y i))
      (∑ i : Fin n, X i j * X i k * obsWeight f (linPred X β₀ β i) (y i)) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  rw [hessianjk_apply, hfun]
  exact (hsum.const_mul (n : ℝ)⁻¹).deriv

/-- Empirical diagonal coordinate curvature formula
$H_{jj} = \frac{1}{n} \sum_{i=1}^n X_{ij}^2 w_i$. -/
theorem hessianDiag_empiricalLoss {f : ℝ → ℝ → ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)} (j : Fin p)
    (hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ f η (y i)))
    (hf₂ : ∀ i : Fin n, DifferentiableAt ℝ (deriv (fun η ↦ f η (y i))) (linPred X β₀ β i)) :
    hessianDiag (empiricalLoss f X y) j β₀ β =
      (n : ℝ)⁻¹ * ∑ i : Fin n, X i j ^ 2 * obsWeight f (linPred X β₀ β i) (y i) := by
  rw [hessianDiag_apply, hessianjk_empiricalLoss j j hf₁ hf₂]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end EmpiricalModel

/-! ### Normalized intercept–coefficient coupling, profiled objective, and Schur curvature -/

section CouplingAndSchur

variable {n p : ℕ}

/-- Normalized measure of intercept–coefficient coupling
$\rho_{0j} = H_{0j} / \sqrt{H_{00} H_{jj}}$ (Equation `eq-rho`). -/
noncomputable def normalizedCoupling (H00 H0j Hjj : ℝ) : ℝ :=
  H0j / Real.sqrt (H00 * Hjj)

theorem normalizedCoupling_def :
    normalizedCoupling = fun H00 H0j Hjj ↦ H0j / Real.sqrt (H00 * Hjj) :=
  (rfl)

@[simp]
theorem normalizedCoupling_apply (H00 H0j Hjj : ℝ) :
    normalizedCoupling H00 H0j Hjj = H0j / Real.sqrt (H00 * Hjj) :=
  (rfl)

/-- Cauchy–Schwarz bound $\rho_{0j} \in [-1, 1]$ for empirical curvature blocks with nonnegative
observation weights $w_i \ge 0$ and positive diagonal curvatures $H_{00} > 0$, $H_{jj} > 0$
(Equation `eq-rho`). -/
theorem abs_normalizedCoupling_le_one {X : Matrix (Fin n) (Fin p) ℝ} {w : Fin n → ℝ}
    (j : Fin p) (hw : ∀ i : Fin n, 0 ≤ w i)
    (h00 : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, w i)
    (hjj : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, X i j ^ 2 * w i) :
    |normalizedCoupling ((n : ℝ)⁻¹ * ∑ i : Fin n, w i)
        ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * w i)
        ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j ^ 2 * w i)| ≤ 1 := by
  have hcs :
      (∑ i : Fin n, Real.sqrt (w i) * (X i j * Real.sqrt (w i))) ^ 2 ≤
        (∑ i : Fin n, (Real.sqrt (w i)) ^ 2) *
          ∑ i : Fin n, (X i j * Real.sqrt (w i)) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ Real.sqrt (w i)) (fun i ↦ X i j * Real.sqrt (w i))
  have h1 : (∑ i : Fin n, Real.sqrt (w i) * (X i j * Real.sqrt (w i))) =
      ∑ i : Fin n, X i j * w i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      Real.sqrt (w i) * (X i j * Real.sqrt (w i))
          = X i j * (Real.sqrt (w i) * Real.sqrt (w i)) := by ring
      _ = X i j * w i := by rw [Real.mul_self_sqrt (hw i)]
  have h2 : (∑ i : Fin n, (Real.sqrt (w i)) ^ 2) = ∑ i : Fin n, w i := by
    refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hw i)
  have h3 : (∑ i : Fin n, (X i j * Real.sqrt (w i)) ^ 2) =
      ∑ i : Fin n, X i j ^ 2 * w i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw i)]
  rw [h1, h2, h3] at hcs
  have hsq :
      ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * w i) ^ 2 ≤
        ((n : ℝ)⁻¹ * ∑ i : Fin n, w i) * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j ^ 2 * w i) := by
    have hn2 : 0 ≤ ((n : ℝ)⁻¹) ^ 2 := sq_nonneg _
    calc
      ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * w i) ^ 2
          = ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, X i j * w i) ^ 2 := by ring
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((∑ i : Fin n, w i) * ∑ i : Fin n, X i j ^ 2 * w i) :=
        mul_le_mul_of_nonneg_left hcs hn2
      _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, w i) * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j ^ 2 * w i) := by ring
  have hprod : 0 < ((n : ℝ)⁻¹ * ∑ i : Fin n, w i) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j ^ 2 * w i) := mul_pos h00 hjj
  have hsqrt_pos : 0 < Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, w i) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j ^ 2 * w i)) := Real.sqrt_pos.mpr hprod
  rw [normalizedCoupling_apply, abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Feature rescaling $x_{ij} \mapsto c x_{ij}$ scales $\rho_{0j}$ by $c / |c|$ (Section 3.3.1). -/
theorem normalizedCoupling_scale_feature (H00 H0j Hjj c : ℝ) :
    normalizedCoupling H00 (c * H0j) (c ^ 2 * Hjj) =
      (c / |c|) * normalizedCoupling H00 H0j Hjj := by
  rw [normalizedCoupling_apply, normalizedCoupling_apply]
  have hsqrt : Real.sqrt (H00 * (c ^ 2 * Hjj)) = |c| * Real.sqrt (H00 * Hjj) := by
    calc
      Real.sqrt (H00 * (c ^ 2 * Hjj)) = Real.sqrt (c ^ 2 * (H00 * Hjj)) := by ring_nf
      _ = Real.sqrt (c ^ 2) * Real.sqrt (H00 * Hjj) := Real.sqrt_mul (sq_nonneg c) _
      _ = |c| * Real.sqrt (H00 * Hjj) := by rw [Real.sqrt_sq_eq_abs]
  rw [hsqrt]
  ring

/-- Positive feature rescaling ($c > 0$) leaves $\rho_{0j}$ strictly invariant. -/
theorem normalizedCoupling_pos_scale (H00 H0j Hjj : ℝ) {c : ℝ} (hc : 0 < c) :
    normalizedCoupling H00 (c * H0j) (c ^ 2 * Hjj) = normalizedCoupling H00 H0j Hjj := by
  rw [normalizedCoupling_scale_feature H00 H0j Hjj c, abs_of_pos hc, div_self hc.ne', one_mul]

/-- Reversing a feature's sign reverses the sign of $\rho_{0j}$. -/
theorem normalizedCoupling_neg_feature (H00 H0j Hjj : ℝ) :
    normalizedCoupling H00 (-H0j) Hjj = -normalizedCoupling H00 H0j Hjj := by
  simp [normalizedCoupling_apply, neg_div]

/-- Positive loss rescaling $F \mapsto c F$ ($c > 0$) leaves $\rho_{0j}$ invariant. -/
theorem normalizedCoupling_pos_scale_loss (H00 H0j Hjj : ℝ) {c : ℝ} (hc : 0 < c) :
    normalizedCoupling (c * H00) (c * H0j) (c * Hjj) = normalizedCoupling H00 H0j Hjj := by
  rw [normalizedCoupling_apply, normalizedCoupling_apply]
  have hsqrt : Real.sqrt (c * H00 * (c * Hjj)) = c * Real.sqrt (H00 * Hjj) := by
    calc
      Real.sqrt (c * H00 * (c * Hjj)) = Real.sqrt (c ^ 2 * (H00 * Hjj)) := by ring_nf
      _ = Real.sqrt (c ^ 2) * Real.sqrt (H00 * Hjj) := Real.sqrt_mul (sq_nonneg c) _
      _ = c * Real.sqrt (H00 * Hjj) := by rw [Real.sqrt_sq hc.le]
  rw [hsqrt, mul_div_mul_left _ _ hc.ne']

/-- Constant nonzero feature example from Section 3.3.1: when $X_{ij} = a > 0$ for all
observations $i$ and $H_{00} > 0$, the coupling equals $\rho_{0j} = 1$. -/
theorem normalizedCoupling_const_feature_eq_one {w : Fin n → ℝ} {a : ℝ} (ha : 0 < a)
    (h00 : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, w i) :
    normalizedCoupling ((n : ℝ)⁻¹ * ∑ i : Fin n, w i)
      ((n : ℝ)⁻¹ * ∑ i : Fin n, a * w i)
      ((n : ℝ)⁻¹ * ∑ i : Fin n, a ^ 2 * w i) = 1 := by
  have h1 : ((n : ℝ)⁻¹ * ∑ i : Fin n, a * w i) = a * ((n : ℝ)⁻¹ * ∑ i : Fin n, w i) := by
    rw [← Finset.mul_sum]; ring
  have h2 : ((n : ℝ)⁻¹ * ∑ i : Fin n, a ^ 2 * w i) = a ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, w i) := by
    rw [← Finset.mul_sum]; ring
  rw [h1, h2, normalizedCoupling_pos_scale _ _ _ ha, normalizedCoupling_apply,
    Real.sqrt_mul_self h00.le, div_self h00.ne']

/-- Profiled objective $\tilde F(\beta) = \inf_{\beta_0 \in \mathbb{R}} F(\beta_0, \beta)$ obtained
by minimizing out the intercept when the slice is bounded below (Section 3.3.2). -/
noncomputable def profiledObjective (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ := by
  classical
  exact if BddBelow (Set.range fun β₀ : ℝ ↦ F β₀ β) then sInf (Set.range fun β₀ : ℝ ↦ F β₀ β)
    else F 0 β

theorem profiledObjective_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) :
    profiledObjective F = fun β ↦ by
      classical
      exact if BddBelow (Set.range fun β₀ : ℝ ↦ F β₀ β) then sInf (Set.range fun β₀ : ℝ ↦ F β₀ β)
        else F 0 β :=
  (rfl)

theorem profiledObjective_of_bddBelow {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} (hbdd : BddBelow (Set.range fun β₀ : ℝ ↦ F β₀ β)) :
    profiledObjective F β = sInf (Set.range fun β₀ : ℝ ↦ F β₀ β) := by
  classical
  rw [profiledObjective_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hbdd h

/-- When $\beta_0^\star$ minimizes $\beta_0 \mapsto F(\beta_0, \beta)$ over $\mathbb{R}$, the
profiled objective evaluates to $F(\beta_0^\star, \beta)$. -/
theorem profiledObjective_eq_of_isMinOn {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {β₀Star : ℝ}
    (hmin : IsMinOn (fun β₀ : ℝ ↦ F β₀ β) Set.univ β₀Star) :
    profiledObjective F β = F β₀Star β := by
  have hbdd : BddBelow (Set.range fun β₀ : ℝ ↦ F β₀ β) :=
    ⟨F β₀Star β, by rintro _ ⟨t, rfl⟩; exact hmin (mem_univ t)⟩
  rw [profiledObjective_of_bddBelow hbdd]
  apply le_antisymm
  · exact csInf_le hbdd ⟨β₀Star, rfl⟩
  · exact le_csInf ⟨F β₀Star β, ⟨β₀Star, rfl⟩⟩ (by rintro _ ⟨t, rfl⟩; exact hmin (mem_univ t))

/-- Schur-complement Hessian entry $\tilde H_{jk} = H_{jk} - H_{0j} H_{0k} / H_{00}$ of the
profiled objective (Equation `eq-schur`). -/
noncomputable def schurHessian (H00 H0j H0k Hjk : ℝ) : ℝ :=
  Hjk - H0j * H0k / H00

theorem schurHessian_def :
    schurHessian = fun H00 H0j H0k Hjk ↦ Hjk - H0j * H0k / H00 :=
  (rfl)

@[simp]
theorem schurHessian_apply (H00 H0j H0k Hjk : ℝ) :
    schurHessian H00 H0j H0k Hjk = Hjk - H0j * H0k / H00 :=
  (rfl)

/-- Diagonal Schur-complement curvature $\tilde H_{jj} = H_{jj} - H_{0j}^2 / H_{00}$
(Equation `eq-schur-diag`). -/
noncomputable def schurDiag (H00 H0j Hjj : ℝ) : ℝ :=
  Hjj - H0j ^ 2 / H00

theorem schurDiag_def :
    schurDiag = fun H00 H0j Hjj ↦ Hjj - H0j ^ 2 / H00 :=
  (rfl)

@[simp]
theorem schurDiag_apply (H00 H0j Hjj : ℝ) :
    schurDiag H00 H0j Hjj = Hjj - H0j ^ 2 / H00 :=
  (rfl)

theorem schurHessian_diag (H00 H0j Hjj : ℝ) :
    schurHessian H00 H0j H0j Hjj = schurDiag H00 H0j Hjj := by
  simp [schurHessian_apply, schurDiag_apply, sq]

/-- Identity $\tilde H_{jj} = H_{jj}(1 - \rho_{0j}^2)$ when $H_{00} > 0$ and $H_{jj} > 0$
(Equation `eq-schur-diag`). -/
theorem schurDiag_eq_mul_one_sub_sq {H00 H0j Hjj : ℝ} (h00 : 0 < H00) (hjj : 0 < Hjj) :
    schurDiag H00 H0j Hjj = Hjj * (1 - (normalizedCoupling H00 H0j Hjj) ^ 2) := by
  rw [schurDiag_apply, normalizedCoupling_apply, div_pow, Real.sq_sqrt (mul_pos h00 hjj).le]
  field_simp [h00.ne', hjj.ne']

/-- For $H_{00} > 0$, the profiled curvature never exceeds the fixed-intercept curvature:
$\tilde H_{jj} \le H_{jj}$ (Equation `eq-schur-diag`). -/
theorem schurDiag_le (H0j Hjj : ℝ) {H00 : ℝ} (h00 : 0 < H00) :
    schurDiag H00 H0j Hjj ≤ Hjj := by
  rw [schurDiag_apply]
  have hnonneg : 0 ≤ H0j ^ 2 / H00 := div_nonneg (sq_nonneg H0j) h00.le
  linarith

end CouplingAndSchur

/-! ### Canonical-link GLM loss families (Table 1) -/

section GLMFamilies

/-- Per-observation Gaussian squared loss $f(\eta; y) = \frac{1}{2}(y - \eta)^2$ (Table 1). -/
noncomputable def gaussianLoss (η y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (y - η) ^ 2

theorem gaussianLoss_def : gaussianLoss = fun η y ↦ (1 / 2 : ℝ) * (y - η) ^ 2 := (rfl)

@[simp]
theorem gaussianLoss_apply (η y : ℝ) : gaussianLoss η y = (1 / 2 : ℝ) * (y - η) ^ 2 := (rfl)

/-- Per-observation binomial (logistic) negative log-likelihood
$f(\eta; y) = \log(1 + e^\eta) - \eta y$ (Table 1). -/
noncomputable def binomialLoss (η y : ℝ) : ℝ :=
  Real.log (1 + Real.exp η) - η * y

theorem binomialLoss_def :
    binomialLoss = fun η y ↦ Real.log (1 + Real.exp η) - η * y := (rfl)

@[simp]
theorem binomialLoss_apply (η y : ℝ) :
    binomialLoss η y = Real.log (1 + Real.exp η) - η * y := (rfl)

/-- Per-observation Poisson negative log-likelihood $f(\eta; y) = e^\eta - \eta y$ (Table 1). -/
noncomputable def poissonLoss (η y : ℝ) : ℝ :=
  Real.exp η - η * y

theorem poissonLoss_def : poissonLoss = fun η y ↦ Real.exp η - η * y := (rfl)

@[simp]
theorem poissonLoss_apply (η y : ℝ) : poissonLoss η y = Real.exp η - η * y := (rfl)

/-- Reference-class multinomial negative log-likelihood
$f(\eta; y) = \log\bigl(1 + \sum_{j=1}^q e^{\eta_j}\bigr) - \sum_{k=1}^q y_k \eta_k$ on $q = K - 1$
free classes with reference class $K$ fixed at $\eta_K = 0$ (Table 1). -/
noncomputable def multinomialLoss {q : ℕ} (η y : Fin q → ℝ) : ℝ :=
  Real.log (1 + ∑ j : Fin q, Real.exp (η j)) - ∑ k : Fin q, y k * η k

theorem multinomialLoss_def {q : ℕ} :
    multinomialLoss (q := q) =
      fun η y ↦ Real.log (1 + ∑ j : Fin q, Real.exp (η j)) - ∑ k : Fin q, y k * η k := (rfl)

@[simp]
theorem multinomialLoss_apply {q : ℕ} (η y : Fin q → ℝ) :
    multinomialLoss η y =
      Real.log (1 + ∑ j : Fin q, Real.exp (η j)) - ∑ k : Fin q, y k * η k := (rfl)

/-- Canonical-link generalized residual identity $f'(\eta; y) = \eta - y$ and constant unit weight
$f''(\eta; y) = 1$ for Gaussian loss (Section 3, Table 1). -/
theorem hasDerivAt_gaussianLoss (η y : ℝ) :
    HasDerivAt (fun t ↦ gaussianLoss t y) (η - y) η := by
  have h1 : HasDerivAt (fun t : ℝ ↦ y - t) (-1) η := by
    simpa using (hasDerivAt_id η).const_sub y
  have h2 : HasDerivAt (fun t : ℝ ↦ (y - t) * (y - t)) ((-1) * (y - η) + (y - η) * (-1)) η :=
    h1.mul h1
  have h3 := h2.const_mul (1 / 2 : ℝ)
  have hfn : (fun t : ℝ ↦ (1 / 2 : ℝ) * ((y - t) * (y - t))) = fun t ↦ gaussianLoss t y := by
    ext t; simp [gaussianLoss_apply, sq]
  have hval : (1 / 2 : ℝ) * ((-1) * (y - η) + (y - η) * (-1)) = η - y := by ring
  rwa [hfn, hval] at h3

@[simp]
theorem obsResidual_gaussianLoss (η y : ℝ) : obsResidual gaussianLoss η y = η - y :=
  (hasDerivAt_gaussianLoss η y).deriv

@[simp]
theorem obsWeight_gaussianLoss (η y : ℝ) : obsWeight gaussianLoss η y = 1 := by
  rw [obsWeight_apply]
  have hfun : deriv (fun t ↦ gaussianLoss t y) = fun t ↦ t - y := by
    ext t
    exact (hasDerivAt_gaussianLoss t y).deriv
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ t - y) 1 η := (hasDerivAt_id η).sub_const y
  exact hd.deriv

/-- Under Gaussian loss, feature centering ($\sum_i X_{ij} = 0$) decouples the intercept from
slope $j$: $H_{0j} = 0$ (Section 3.3, lines 838–840). -/
theorem hessian0j_gaussianLoss_eq_zero_of_centered {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (y : Fin n → ℝ) (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (j : Fin p)
    (hcenter : ∑ i : Fin n, X i j = 0) :
    hessian0j (empiricalLoss gaussianLoss X y) j β₀ β = 0 := by
  have hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ gaussianLoss η (y i)) := fun i η ↦
    (hasDerivAt_gaussianLoss η (y i)).differentiableAt
  have hf₂ : ∀ i : Fin n,
      DifferentiableAt ℝ (deriv (fun η ↦ gaussianLoss η (y i))) (linPred X β₀ β i) := by
    intro i
    have hfun : deriv (fun η ↦ gaussianLoss η (y i)) = fun η ↦ η - y i := by
      ext η; exact (hasDerivAt_gaussianLoss η (y i)).deriv
    rw [hfun]
    exact differentiableAt_id.sub_const (y i)
  rw [hessian0j_empiricalLoss j hf₁ hf₂]
  have hsum : (∑ i : Fin n, X i j * obsWeight gaussianLoss (linPred X β₀ β i) (y i)) =
      ∑ i : Fin n, X i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [obsWeight_gaussianLoss, mul_one]
  rw [hsum, hcenter, mul_zero]

private lemma sigmoid_eq_exp_div (η : ℝ) :
    Real.sigmoid η = Real.exp η / (1 + Real.exp η) := by
  rw [Real.sigmoid_def]
  have hpos : 0 < 1 + Real.exp η := by positivity
  have hpos' : 0 < 1 + Real.exp (-η) := by positivity
  rw [inv_eq_iff_eq_inv]
  field_simp [hpos.ne', hpos'.ne']
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero η]
  ring

/-- Canonical-link generalized residual identity $f'(\eta; y) = \mathrm{sigmoid}(\eta) - y$ for
binomial logistic loss (Section 3, Table 1). -/
theorem hasDerivAt_binomialLoss (η y : ℝ) :
    HasDerivAt (fun t ↦ binomialLoss t y) (Real.sigmoid η - y) η := by
  have hpos : 1 + Real.exp η ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp η) η := by
    simpa using (Real.hasDerivAt_exp η).const_add 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t))
      (Real.exp η / (1 + Real.exp η)) η := h1.log hpos
  have hlin : HasDerivAt (fun t : ℝ ↦ t * y) y η := by
    simpa using (hasDerivAt_id η).mul_const y
  rw [sigmoid_eq_exp_div]
  exact hlog.sub hlin

@[simp]
theorem obsResidual_binomialLoss (η y : ℝ) :
    obsResidual binomialLoss η y = Real.sigmoid η - y :=
  (hasDerivAt_binomialLoss η y).deriv

@[simp]
theorem obsWeight_binomialLoss (η y : ℝ) :
    obsWeight binomialLoss η y = Real.sigmoid η * (1 - Real.sigmoid η) := by
  rw [obsWeight_apply]
  have hfun : deriv (fun t ↦ binomialLoss t y) = fun t ↦ Real.sigmoid t - y := by
    ext t
    exact (hasDerivAt_binomialLoss t y).deriv
  rw [hfun]
  exact ((Real.hasDerivAt_sigmoid η).sub_const y).deriv

/-- Binomial curvature weight satisfies $0 < w_i \le 1/4$, yielding the global intercept Lipschitz
bound $L_0 = 1/4$ (Section 3.2 and Section 3.3). -/
theorem obsWeight_binomialLoss_pos (η y : ℝ) : 0 < obsWeight binomialLoss η y := by
  rw [obsWeight_binomialLoss]
  exact mul_pos (Real.sigmoid_pos η) (sub_pos.mpr (Real.sigmoid_lt_one η))

theorem obsWeight_binomialLoss_le_quarter (η y : ℝ) :
    obsWeight binomialLoss η y ≤ 1 / 4 := by
  rw [obsWeight_binomialLoss]
  have hsq : 0 ≤ (Real.sigmoid η - 1 / 2) ^ 2 := sq_nonneg _
  nlinarith

/-- Canonical-link generalized residual identity $f'(\eta; y) = e^\eta - y$ and weight
$f''(\eta; y) = e^\eta$ for Poisson loss (Section 3, Table 1). -/
theorem hasDerivAt_poissonLoss (η y : ℝ) :
    HasDerivAt (fun t ↦ poissonLoss t y) (Real.exp η - y) η := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t * y) y η := by
    simpa using (hasDerivAt_id η).mul_const y
  exact (Real.hasDerivAt_exp η).sub hlin

@[simp]
theorem obsResidual_poissonLoss (η y : ℝ) :
    obsResidual poissonLoss η y = Real.exp η - y :=
  (hasDerivAt_poissonLoss η y).deriv

@[simp]
theorem obsWeight_poissonLoss (η y : ℝ) :
    obsWeight poissonLoss η y = Real.exp η := by
  rw [obsWeight_apply]
  have hfun : deriv (fun t ↦ poissonLoss t y) = fun t ↦ Real.exp t - y := by
    ext t
    exact (hasDerivAt_poissonLoss t y).deriv
  rw [hfun]
  exact ((Real.hasDerivAt_exp η).sub_const y).deriv

/-- Poisson curvature $f''(\eta; y) = e^\eta$ has no finite global upper bound on $\mathbb{R}$
(Section 3.3.3, Section 3.4, and Supplement S5.1). -/
theorem poissonLoss_obsWeight_unbounded (y : ℝ) (M : ℝ) :
    ∃ η : ℝ, M < obsWeight poissonLoss η y := by
  refine ⟨max M 0 + 1, ?_⟩
  rw [obsWeight_poissonLoss]
  have h1 : M < max M 0 + 1 := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
  have h2 : max M 0 + 1 ≤ Real.exp (max M 0 + 1) := by
    linarith [Real.add_one_le_exp (max M 0 + 1)]
  linarith

end GLMFamilies

/-! ### Coordinate descent and intercept update operators (Algorithm 1) -/

section UpdateOperators

variable {p : ℕ}

/-- Full Newton intercept update $\beta_0^+ = \beta_0 - \partial_0 F(\beta_0, \beta) / H_{00}$
(Algorithm `algo-cd`, Newton branch with $\alpha = 1$). -/
noncomputable def newtonInterceptUpdate (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  β₀ - partialIntercept F β₀ β / hessian00 F β₀ β

theorem newtonInterceptUpdate_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) :
    newtonInterceptUpdate F =
      fun β₀ β ↦ β₀ - partialIntercept F β₀ β / hessian00 F β₀ β :=
  (rfl)

@[simp]
theorem newtonInterceptUpdate_apply (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    newtonInterceptUpdate F β₀ β = β₀ - partialIntercept F β₀ β / hessian00 F β₀ β :=
  (rfl)

/-- Damped (Armijo-backtracked) Newton intercept update
$\beta_0^+ = \beta_0 - \alpha \, \partial_0 F(\beta_0, \beta) / H_{00}$ with step fraction
$\alpha \in (0, 1]$ (Algorithm `algo-cd`, lines 726–732, and Equation `eq-damped-newton-error`). -/
noncomputable def dampedNewtonInterceptUpdate (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (α β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  β₀ - α * (partialIntercept F β₀ β / hessian00 F β₀ β)

theorem dampedNewtonInterceptUpdate_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) :
    dampedNewtonInterceptUpdate F =
      fun α β₀ β ↦ β₀ - α * (partialIntercept F β₀ β / hessian00 F β₀ β) :=
  (rfl)

@[simp]
theorem dampedNewtonInterceptUpdate_apply (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (α β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    dampedNewtonInterceptUpdate F α β₀ β =
      β₀ - α * (partialIntercept F β₀ β / hessian00 F β₀ β) :=
  (rfl)

theorem dampedNewtonInterceptUpdate_one (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    dampedNewtonInterceptUpdate F 1 β₀ β = newtonInterceptUpdate F β₀ β := by
  simp [dampedNewtonInterceptUpdate_apply, newtonInterceptUpdate_apply]

/-- Gradient-strategy intercept update $\beta_0^+ = \beta_0 - L_0^{-1} \partial_0 F(\beta_0, \beta)$
using global curvature bound $L_0$ (Algorithm `algo-cd`, line 734). -/
noncomputable def gradientInterceptUpdate (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (L₀ β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  β₀ - partialIntercept F β₀ β / L₀

theorem gradientInterceptUpdate_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) :
    gradientInterceptUpdate F = fun L₀ β₀ β ↦ β₀ - partialIntercept F β₀ β / L₀ :=
  (rfl)

@[simp]
theorem gradientInterceptUpdate_apply (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (L₀ β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    gradientInterceptUpdate F L₀ β₀ β = β₀ - partialIntercept F β₀ β / L₀ :=
  (rfl)

/-- Under Gaussian loss on nonempty data, $H_{00} = 1 = L_0$, so the gradient and Newton intercept
updates coincide identically (Section 2, lines 548–551). -/
theorem gradientInterceptUpdate_eq_newton_gaussian {n : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    gradientInterceptUpdate (empiricalLoss gaussianLoss X y) 1 β₀ β =
      newtonInterceptUpdate (empiricalLoss gaussianLoss X y) β₀ β := by
  have hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ gaussianLoss η (y i)) := fun i η ↦
    (hasDerivAt_gaussianLoss η (y i)).differentiableAt
  have hf₂ : ∀ i : Fin n,
      DifferentiableAt ℝ (deriv (fun η ↦ gaussianLoss η (y i))) (linPred X β₀ β i) := by
    intro i
    have hfun : deriv (fun η ↦ gaussianLoss η (y i)) = fun η ↦ η - y i := by
      ext η; exact (hasDerivAt_gaussianLoss η (y i)).deriv
    rw [hfun]
    exact differentiableAt_id.sub_const (y i)
  have h00 : hessian00 (empiricalLoss gaussianLoss X y) β₀ β = 1 := by
    rw [hessian00_empiricalLoss hf₁ hf₂]
    have hsum : (∑ i : Fin n, obsWeight gaussianLoss (linPred X β₀ β i) (y i)) = n := by
      simp only [obsWeight_gaussianLoss, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [hsum, inv_mul_cancel₀ hnR]
  rw [gradientInterceptUpdate_apply, newtonInterceptUpdate_apply, h00]

/-- Armijo sufficient-decrease condition
$F(\beta_0 + \alpha \delta, \beta) \le F(\beta_0, \beta) + c \alpha \delta \partial_0 F$
used to safeguard the Newton intercept direction (Algorithm `algo-cd`, line 729). -/
def armijoCondition (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (c α δ β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : Prop :=
  F (β₀ + α * δ) β ≤ F β₀ β + c * α * δ * partialIntercept F β₀ β

theorem armijoCondition_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) :
    armijoCondition F =
      fun c α δ β₀ β ↦ F (β₀ + α * δ) β ≤ F β₀ β + c * α * δ * partialIntercept F β₀ β :=
  (rfl)

@[simp]
theorem armijoCondition_iff (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (c α δ β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    armijoCondition F c α δ β₀ β ↔
      F (β₀ + α * δ) β ≤ F β₀ β + c * α * δ * partialIntercept F β₀ β :=
  Iff.rfl

/-- Scalar proximal-gradient coordinate update
$\beta_j^+ = \mathrm{prox}_{\gamma g}(\beta_j - \gamma \, g')$ expressed via the canonical Moreau
proximal operator `TauCeti.proximalMap` (Section 3.1, Equation on line 708). -/
noncomputable def coordProxUpdate (φ : ℝ → EReal) (γ : ℝ≥0) (βj gradj : ℝ) : ℝ :=
  TauCeti.proximalMap φ γ (βj - (γ : ℝ) * gradj)

theorem coordProxUpdate_def (φ : ℝ → EReal) (γ : ℝ≥0) :
    coordProxUpdate φ γ = fun βj gradj ↦ TauCeti.proximalMap φ γ (βj - (γ : ℝ) * gradj) :=
  (rfl)

@[simp]
theorem coordProxUpdate_apply (φ : ℝ → EReal) (γ : ℝ≥0) (βj gradj : ℝ) :
    coordProxUpdate φ γ βj gradj = TauCeti.proximalMap φ γ (βj - (γ : ℝ) * gradj) :=
  (rfl)

/-- Coordinate proximal step displacement
$d_j = \mathrm{prox}_{\gamma \varphi}(\beta_j - \gamma \, g') - \beta_j$
(Section 3.3.3, line 1155). -/
noncomputable def coordProxDisp (φ : ℝ → EReal) (γ : ℝ≥0) (βj gradj : ℝ) : ℝ :=
  coordProxUpdate φ γ βj gradj - βj

theorem coordProxDisp_def (φ : ℝ → EReal) (γ : ℝ≥0) :
    coordProxDisp φ γ = fun βj gradj ↦ coordProxUpdate φ γ βj gradj - βj :=
  (rfl)

@[simp]
theorem coordProxDisp_apply (φ : ℝ → EReal) (γ : ℝ≥0) (βj gradj : ℝ) :
    coordProxDisp φ γ βj gradj = coordProxUpdate φ γ βj gradj - βj :=
  (rfl)

/-- For the $\ell_1$ lasso penalty $\varphi(u) = \lambda |u|$ ($\lambda \ge 0$, $\gamma > 0$), the
proximal coordinate update coincides with soft-thresholding at threshold $\gamma \lambda$
(Section 3.1, lines 710–711). -/
theorem coordProxUpdate_lasso_eq_softThreshold {lam : ℝ} (hlam : 0 ≤ lam)
    {γ : ℝ≥0} (hγ : 0 < γ) (βj gradj : ℝ) :
    coordProxUpdate (fun u : ℝ ↦ ((lam * |u| : ℝ) : EReal)) γ βj gradj =
      Real.softThreshold ((γ : ℝ) * lam) (βj - (γ : ℝ) * gradj) := by
  set φ : ℝ → EReal := fun u ↦ ((lam * |u| : ℝ) : EReal)
  set v : ℝ := βj - (γ : ℝ) * gradj
  set s : ℝ := Real.softThreshold ((γ : ℝ) * lam) v
  have hγR : 0 < (γ : ℝ) := hγ
  have hγlam : 0 ≤ (γ : ℝ) * lam := mul_nonneg hγR.le hlam
  have hprop : TauCeti.IsProper φ := TauCeti.isProper_coe _
  have hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} := by
    rintro ⟨u₁, r₁⟩ hu₁ ⟨u₂, r₂⟩ hu₂ a b ha hb hab
    change ((lam * |u₁| : ℝ) : EReal) ≤ r₁ at hu₁
    change ((lam * |u₂| : ℝ) : EReal) ≤ r₂ at hu₂
    change ((lam * |a * u₁ + b * u₂| : ℝ) : EReal) ≤ (a * r₁ + b * r₂ : ℝ)
    norm_cast at hu₁ hu₂ ⊢
    have habs : |a * u₁ + b * u₂| ≤ a * |u₁| + b * |u₂| := by
      calc
        |a * u₁ + b * u₂| ≤ |a * u₁| + |b * u₂| := abs_add_le _ _
        _ = a * |u₁| + b * |u₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hmul := mul_le_mul_of_nonneg_left habs hlam
    nlinarith
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp (continuous_const.mul continuous_abs)).lowerSemicontinuous
  rw [coordProxUpdate_apply]
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hγ]
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ]
  simp only [φ, Real.dist_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hopt : (1 / 2 : ℝ) * (v - s) ^ 2 + ((γ : ℝ) * lam) * |s| ≤
      (1 / 2 : ℝ) * (v - z) ^ 2 + ((γ : ℝ) * lam) * |z| := by
    have hgap := Real.proximal_gap_softThreshold hγlam v z
    have hsq : 0 ≤ (1 / 2 : ℝ) * (z - s) ^ 2 := by positivity
    linarith
  have hdiv :
      lam * |z| + |v - z| ^ 2 / (2 * (γ : ℝ)) - (lam * |s| + |v - s| ^ 2 / (2 * (γ : ℝ))) =
        (((1 / 2 : ℝ) * (v - z) ^ 2 + ((γ : ℝ) * lam) * |z|) -
          ((1 / 2 : ℝ) * (v - s) ^ 2 + ((γ : ℝ) * lam) * |s|)) / (γ : ℝ) := by
    rw [sq_abs, sq_abs]
    field_simp [hγR.ne']
    ring
  have hnonneg :
      0 ≤ (((1 / 2 : ℝ) * (v - z) ^ 2 + ((γ : ℝ) * lam) * |z|) -
        ((1 / 2 : ℝ) * (v - s) ^ 2 + ((γ : ℝ) * lam) * |s|)) / (γ : ℝ) :=
    div_nonneg (sub_nonneg.mpr hopt) hγR.le
  linarith

end UpdateOperators

end Papers.arxiv_2610_18043
