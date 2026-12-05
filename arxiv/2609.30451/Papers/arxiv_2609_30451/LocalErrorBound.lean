module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Bassik, Alexander Demin, Alexey
   Ovchinnikov, "Practical Algebraic Parameter Estimation for Noisy Data via Gaussian Process
   Regression", arXiv:2609.30451 (v1), https://arxiv.org/abs/2609.30451. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Local Error Bound for Algebraic Parameter Estimation (`arXiv:2609.30451v1`, Section 4.2)

This module formalizes Section 4.2 of Oren Bassik, Alexander Demin, and Alexey Ovchinnikov,
*Practical Algebraic Parameter Estimation for Noisy Data via Gaussian Process Regression*
(`arXiv:2609.30451v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given an exact square system $F(\boldsymbol z, \boldsymbol d) = 0$ with root
$\boldsymbol z^\star$, nonsingular partial Jacobian
$J_z = \partial_{\boldsymbol z} F(\boldsymbol z^\star, \boldsymbol d)$, parameter-and-state
projection matrix $P$, and affine Gaussian derivative estimates
$\widehat{\boldsymbol d} = \boldsymbol d + \boldsymbol b + W \varepsilon$ with
$\varepsilon \sim \mathcal{N}(0, \Sigma_\varepsilon)$, this file establishes:

1. Partial Jacobians `jacobianZ` and `jacobianD`, the first-order sensitivity matrix
   $S = -P J_z^{-1} J_d$ (`sensitivityMatrix`) with Mathlib's $\ell^\infty$ operator norm, and the
   high-probability derivative-error radius $r_\delta$ (`fixedDesignRadius`).
2. Mills' ratio for the standard Gaussian upper tail (`gaussianReal_zero_one_Ioi_le_mills`
   via `PaperLib.Probability.GaussianTail.MillsRatio`, plus
   `gaussianReal_zero_one_Ioi_le_of_one_le`), the coordinatewise Gaussian tail inequality
   (`coord_gaussian_tail_le_div_q`) handling both positive and zero coordinate variances, the
   union bound (`all_coords_gaussian_le_prob_ge`), and the $\ell^\infty$ derivative-error bound
   (`deriv_error_linfty_prob_ge`).
3. The $C^2$ implicit function theorem around $(\boldsymbol z^\star, \boldsymbol d)$ together with
   its Fréchet derivative $-P J_z^{-1} J_d$ and quadratic Taylor remainder bound on closed
   $\ell^\infty$ balls (`local_implicit_root_taylor_bound`).
4. The main fixed-design local error theorem (`fixed_design_local_error_bound`), its unconditional
   specialization to `MvPolynomial` square systems (`mvPolynomialSquareEval`,
   `contDiff_mvPolynomialSquareEval`, `fixed_design_local_error_bound_mvPolynomial`), and the
   exact joint Gaussian law of the first-order linearized error $S(\widehat{\boldsymbol d} -
   \boldsymbol d)$ (`hasLaw_linearized_algebraic_error` and
   `hasLaw_sensitivity_algebraic_error`).

## Main declarations

* `Papers.«arxiv-2609.30451».jacobianZ`, `Papers.«arxiv-2609.30451».jacobianD`: partial Jacobian
  matrices of $F(\boldsymbol z, \boldsymbol d)$ at $(\boldsymbol z^\star, \boldsymbol d)$.
* `Papers.«arxiv-2609.30451».sensitivityMatrix`: sensitivity matrix $S = -P J_z^{-1} J_d$.
* `Papers.«arxiv-2609.30451».fixedDesignRadius`: confidence radius $r_\delta$ for the
  $\ell^\infty$ derivative estimation error.
* `Papers.«arxiv-2609.30451».gaussianReal_zero_one_Ioi_le_mills`: Mills' ratio upper bound on the
  standard normal tail.
* `Papers.«arxiv-2609.30451».coord_gaussian_tail_le_div_q`: coordinatewise Gaussian tail bound
  $\le \delta / q$.
* `Papers.«arxiv-2609.30451».deriv_error_linfty_prob_ge`: high-probability $\ell^\infty$ bound on
  $\widehat{\boldsymbol d} - \boldsymbol d$.
* `Papers.«arxiv-2609.30451».local_implicit_root_taylor_bound`: local $C^2$ implicit solution map
  and quadratic Taylor remainder bound.
* `Papers.«arxiv-2609.30451».fixed_design_local_error_bound`: local existence, uniqueness, and
  probabilistic parameter error bound.
* `Papers.«arxiv-2609.30451».mvPolynomialSquareEval`,
  `Papers.«arxiv-2609.30451».fixed_design_local_error_bound_mvPolynomial`: multivariate
  polynomial square-system evaluation and smoothness-free specialization.
* `Papers.«arxiv-2609.30451».hasLaw_linearized_algebraic_error`,
  `Papers.«arxiv-2609.30451».hasLaw_sensitivity_algebraic_error`: Gaussian law of the linearized
  algebraic error $S(\widehat{\boldsymbol d} - \boldsymbol d)$.

## Source correspondence

* `\label{eq:fixed-design-sensitivity}` (`main.tex:413-416`): `sensitivityMatrix`.
* `\label{eq:fixed-design-radius}` (`main.tex:423-427`): `fixedDesignRadius`.
* `\label{eq:fixed-design-derivative-bound}` (`main.tex:431-433, 441-474`):
  `deriv_error_linfty_prob_ge`.
* `\label{eq:fixed-design-algebraic-bound}` & `\label{thm:fixed-design-local}`
  (`main.tex:419-488`): `local_implicit_root_taylor_bound`, `fixed_design_local_error_bound`,
  `fixed_design_local_error_bound_mvPolynomial`.
* `\label{eq:fixed-design-linear-law}` (`main.tex:490-499`):
  `hasLaw_linearized_algebraic_error`, `hasLaw_sensitivity_algebraic_error`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30451

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ContDiff Topology Matrix.Norms.Operator

/-! ### Section 1: $\ell^\infty$ norms, partial Jacobians, sensitivity matrix, and radius -/

/-- On `Fin k → ℝ` with `k ≠ 0`, the built-in sup norm equals the maximum absolute coordinate. -/
theorem norm_pi_eq_sup'_abs {k : ℕ} [NeZero k] (v : Fin k → ℝ) :
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i| := by
  refine le_antisymm ?_ ?_
  · have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i| :=
      (abs_nonneg (v 0)).trans (Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ 0))
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v i

/-- Partial Jacobian matrix $J_z = \frac{\partial F}{\partial \boldsymbol z}(\boldsymbol z^\star,
\boldsymbol d)$ of $F : \mathbb{R}^{n_z} \times \mathbb{R}^q \to \mathbb{R}^{n_z}$ with respect to
its first argument at $(\boldsymbol z^\star, \boldsymbol d)$. -/
noncomputable def jacobianZ {nz q : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) : Matrix (Fin nz) (Fin nz) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun z ↦ F (z, d)) zStar).toLinearMap

theorem jacobianZ_def {nz q : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) :
    jacobianZ F zStar d =
      LinearMap.toMatrix' (fderiv ℝ (fun z ↦ F (z, d)) zStar).toLinearMap := by
  rfl

@[simp, grind =]
theorem jacobianZ_apply {nz q : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) (i j : Fin nz) :
    jacobianZ F zStar d i j = fderiv ℝ (fun z ↦ F (z, d)) zStar (Pi.single j 1) i := by
  rw [jacobianZ_def, LinearMap.toMatrix'_apply]
  rfl

@[simp]
theorem mulVec_jacobianZ {nz q : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) (v : Fin nz → ℝ) :
    jacobianZ F zStar d *ᵥ v = fderiv ℝ (fun z ↦ F (z, d)) zStar v := by
  rw [jacobianZ_def, LinearMap.toMatrix'_mulVec]
  rfl

/-- Nonsingularity of `jacobianZ F zStar d` is equivalent to nonvanishing of its determinant. -/
theorem isUnit_jacobianZ_iff_det_ne_zero {nz q : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) :
    IsUnit (jacobianZ F zStar d) ↔ (jacobianZ F zStar d).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Partial Jacobian matrix $J_d = \frac{\partial F}{\partial \boldsymbol d}(\boldsymbol z^\star,
\boldsymbol d)$ of $F : \mathbb{R}^{n_z} \times \mathbb{R}^q \to \mathbb{R}^{n_z}$ with respect to
its second argument at $(\boldsymbol z^\star, \boldsymbol d)$. -/
noncomputable def jacobianD {nz q : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) : Matrix (Fin nz) (Fin q) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun d' ↦ F (zStar, d')) d).toLinearMap

theorem jacobianD_def {nz q : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) :
    jacobianD F zStar d =
      LinearMap.toMatrix' (fderiv ℝ (fun d' ↦ F (zStar, d')) d).toLinearMap := by
  rfl

@[simp, grind =]
theorem jacobianD_apply {nz q : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) (i : Fin nz) (k : Fin q) :
    jacobianD F zStar d i k = fderiv ℝ (fun d' ↦ F (zStar, d')) d (Pi.single k 1) i := by
  rw [jacobianD_def, LinearMap.toMatrix'_apply]
  rfl

@[simp]
theorem mulVec_jacobianD {nz q : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) (v : Fin q → ℝ) :
    jacobianD F zStar d *ᵥ v = fderiv ℝ (fun d' ↦ F (zStar, d')) d v := by
  rw [jacobianD_def, LinearMap.toMatrix'_mulVec]
  rfl

/-- First-order sensitivity matrix $S = -P J_z^{-1} J_d$ mapping derivative estimation errors in
$\mathbb{R}^q$ to projected parameter-and-state errors in $\mathbb{R}^{n_p}$. -/
noncomputable def sensitivityMatrix {nz q np : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ)
    (P : Matrix (Fin np) (Fin nz) ℝ) : Matrix (Fin np) (Fin q) ℝ :=
  -(P * (jacobianZ F zStar d)⁻¹ * jacobianD F zStar d)

theorem sensitivityMatrix_def {nz q np : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ)
    (P : Matrix (Fin np) (Fin nz) ℝ) :
    sensitivityMatrix F zStar d P =
      -(P * (jacobianZ F zStar d)⁻¹ * jacobianD F zStar d) := by
  rfl

@[simp, grind =]
theorem sensitivityMatrix_apply {nz q np : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ)
    (P : Matrix (Fin np) (Fin nz) ℝ) (i : Fin np) (k : Fin q) :
    sensitivityMatrix F zStar d P i k =
      -((P * (jacobianZ F zStar d)⁻¹ * jacobianD F zStar d) i k) := by
  rfl

/-- Fixed-design confidence radius
$r_\delta = \max_{1 \le k \le q} \bigl(|b_k| + \sqrt{2 (\Sigma_d)_{kk} \log(2q / \delta)}\bigr)$
for a bias vector $\boldsymbol b \in \mathbb{R}^q$, covariance matrix $\Sigma_d \in
\mathbb{R}^{q \times q}$, and failure probability parameter $\delta \in (0, 1)$. -/
noncomputable def fixedDesignRadius {q : ℕ} [NeZero q]
    (b : Fin q → ℝ) (SigmaD : Matrix (Fin q) (Fin q) ℝ) (δ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦
    |b k| + Real.sqrt (2 * SigmaD k k * Real.log (2 * (q : ℝ) / δ))

theorem fixedDesignRadius_def {q : ℕ} [NeZero q]
    (b : Fin q → ℝ) (SigmaD : Matrix (Fin q) (Fin q) ℝ) (δ : ℝ) :
    fixedDesignRadius b SigmaD δ =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦
        |b k| + Real.sqrt (2 * SigmaD k k * Real.log (2 * (q : ℝ) / δ)) := by
  rfl

/-- Each coordinate's bias-plus-deviation bound is at most `fixedDesignRadius b SigmaD δ`. -/
theorem le_fixedDesignRadius {q : ℕ} [NeZero q]
    (b : Fin q → ℝ) (SigmaD : Matrix (Fin q) (Fin q) ℝ) (δ : ℝ) (k : Fin q) :
    |b k| + Real.sqrt (2 * SigmaD k k * Real.log (2 * (q : ℝ) / δ)) ≤
      fixedDesignRadius b SigmaD δ := by
  rw [fixedDesignRadius_def]
  exact Finset.le_sup'
    (fun j ↦ |b j| + Real.sqrt (2 * SigmaD j j * Real.log (2 * (q : ℝ) / δ)))
    (Finset.mem_univ k)

/-- The fixed-design confidence radius is nonnegative. -/
theorem fixedDesignRadius_nonneg {q : ℕ} [NeZero q]
    (b : Fin q → ℝ) (SigmaD : Matrix (Fin q) (Fin q) ℝ) (δ : ℝ) :
    0 ≤ fixedDesignRadius b SigmaD δ := by
  refine le_trans ?_ (le_fixedDesignRadius b SigmaD δ 0)
  exact add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-! ### Section 2: Mills' ratio, coordinate Gaussian tail bound, and union bound -/

/-- Auxiliary elementary bound $1 < 2 \log 2$ derived from $1 - 1/2 < e^{-1/2}$. -/
private lemma one_lt_two_mul_log_two : (1 : ℝ) < 2 * Real.log 2 := by
  have hexp_neg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hlog : (1 / 2 : ℝ) < Real.log 2 :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_half
  linarith

/-- Mills' ratio upper bound for the standard normal distribution: for every $u > 0$,
$\mathbb{P}_{g \sim \mathcal{N}(0,1)}(g > u) \le \frac{e^{-u^2 / 2}}{u \sqrt{2 \pi}}$. -/
theorem gaussianReal_zero_one_Ioi_le_mills {u : ℝ} (hu : 0 < u) :
    (gaussianReal 0 1).real (Set.Ioi u) ≤
      Real.exp (-(u ^ 2 / 2)) / (u * Real.sqrt (2 * Real.pi)) := by
  have hmills : u * (gaussianReal 0 1).real (Set.Ioi u) < gaussianPDFReal 0 1 u := by
    rw [← gaussianQ_eq_measureReal_Ioi]
    exact mul_gaussianQ_lt_gaussianPDFReal u
  have hpdf : gaussianPDFReal 0 1 u = Real.exp (-(u ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
    ring
  rw [hpdf] at hmills
  rw [mul_comm u, ← div_div]
  exact (le_div_iff₀ hu).mpr (by linarith)

/-- Standard normal upper tail bound for $u \ge 1$:
$\mathbb{P}_{g \sim \mathcal{N}(0,1)}(g > u) \le \frac{e^{-u^2 / 2}}{\sqrt{2 \pi}}$. -/
theorem gaussianReal_zero_one_Ioi_le_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    (gaussianReal 0 1).real (Set.Ioi u) ≤
      Real.exp (-(u ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  refine (gaussianReal_zero_one_Ioi_le_mills hu0).trans ?_
  have hden : Real.sqrt (2 * Real.pi) ≤ u * Real.sqrt (2 * Real.pi) :=
    le_mul_of_one_le_left (by positivity) hu
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden

/-- Two-sided symmetry of the standard normal tail for $u \ge 0$. -/
private lemma gaussianReal_zero_one_abs_gt {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real {x : ℝ | u < |x|} =
      2 * (gaussianReal 0 1).real (Set.Ioi u) := by
  have hset : {x : ℝ | u < |x|} = Set.Ioi u ∪ Neg.neg ⁻¹' Set.Ioi u := by
    ext x
    simp [lt_abs, lt_neg]
  have hdisj : Disjoint (Set.Ioi u) (Neg.neg ⁻¹' Set.Ioi u) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Ioi, Set.mem_preimage] at hx1 hx2
    linarith
  have hmeas_neg : MeasurableSet (Neg.neg ⁻¹' Set.Ioi u) :=
    measurableSet_Ioi.preimage measurable_neg
  have hneg_eq : (gaussianReal 0 1).real (Neg.neg ⁻¹' Set.Ioi u) =
      (gaussianReal 0 1).real (Set.Ioi u) := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    rw [← map_measureReal_apply_of_aemeasurable measurable_neg.aemeasurable measurableSet_Ioi]
    exact congrArg (fun ν : Measure ℝ ↦ ν.real (Set.Ioi u)) hmap
  rw [hset, measureReal_union hdisj hmeas_neg, hneg_eq]
  ring

/-- Helper identifying the coordinates of `L.toEuclideanLin x` with `L *ᵥ x.ofLp`. -/
private lemma ofLp_toEuclideanLin {m n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (L.toEuclideanLin x).ofLp = L *ᵥ x.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L x

/-- Coordinatewise Gaussian tail bound: if $\boldsymbol\xi \sim \mathcal{N}(0, \Sigma_d)$ with
$\Sigma_d$ positive semidefinite and $0 < \delta < 1$, then for every coordinate $k$,
$\mathbb{P}\bigl(|\xi_k| > \sqrt{2 (\Sigma_d)_{kk} \log(2q / \delta)}\bigr) \le \delta / q$. -/
theorem coord_gaussian_tail_le_div_q {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℕ} [NeZero q] {SigmaD : Matrix (Fin q) (Fin q) ℝ} (hSigmaD : SigmaD.PosSemidef)
    {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    (hξ : HasLaw ξ (multivariateGaussian 0 SigmaD) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : Fin q) :
    μ.real {om | Real.sqrt (2 * SigmaD k k * Real.log (2 * (q : ℝ) / δ)) < |(ξ om).ofLp k|} ≤
      δ / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq_one : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
  have hdiag : 0 ≤ SigmaD k k := hSigmaD.diag_nonneg
  have hcoord : HasLaw (fun om ↦ (ξ om).ofLp k) (gaussianReal 0 (SigmaD k k).toNNReal) μ := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin q))) hSigmaD (i := k)
    simpa using hmp.fun_comp_hasLaw hξ
  rcases eq_or_lt_of_le hdiag with hzero | hpos
  · have hnn : (SigmaD k k).toNNReal = 0 := by simp [← hzero]
    have hlaw0 : HasLaw (fun om ↦ (ξ om).ofLp k) (Measure.dirac 0) μ := by
      simpa [hnn] using hcoord
    have hmeas : MeasurableSet {x : ℝ | (0 : ℝ) < |x|} :=
      measurableSet_lt measurable_const measurable_norm
    have hprob0 : μ.real {om | Real.sqrt (2 * SigmaD k k * Real.log (2 * (q : ℝ) / δ)) <
        |(ξ om).ofLp k|} = 0 := by
      have h1 : μ.real {om | (0 : ℝ) < |(ξ om).ofLp k|} =
          (Measure.dirac (0 : ℝ)).real {x : ℝ | (0 : ℝ) < |x|} :=
        hlaw0.measureReal_eq hmeas
      simp only [← hzero, mul_zero, zero_mul, Real.sqrt_zero]
      rw [h1, Measure.real_def, Measure.dirac_apply' _ hmeas]
      simp
    rw [hprob0]
    positivity
  · set σ : ℝ := Real.sqrt (SigmaD k k)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hpos
    set u : ℝ := Real.sqrt (2 * Real.log (2 * (q : ℝ) / δ))
    have h2q_gt : 2 < 2 * (q : ℝ) / δ := by
      rw [lt_div_iff₀ hδ0]
      nlinarith
    have hlog_gt : Real.log 2 < Real.log (2 * (q : ℝ) / δ) :=
      Real.log_lt_log (by positivity) h2q_gt
    have h2log_gt : 1 < 2 * Real.log (2 * (q : ℝ) / δ) :=
      lt_trans one_lt_two_mul_log_two (by linarith)
    have hu_ge_one : 1 ≤ u := by
      have : Real.sqrt 1 ≤ u := Real.sqrt_le_sqrt h2log_gt.le
      simpa using this
    have hg_law : HasLaw (fun om ↦ σ⁻¹ * (ξ om).ofLp k) (gaussianReal 0 1) μ := by
      have hmul := gaussianReal_const_mul hcoord σ⁻¹
      have hvar : NNReal.mk ((σ⁻¹) ^ 2) (sq_nonneg _) * (SigmaD k k).toNNReal = 1 := by
        apply NNReal.coe_injective
        simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hpos.le, NNReal.coe_one,
          inv_pow, σ, Real.sq_sqrt hpos.le]
        exact inv_mul_cancel₀ hpos.ne'
      rw [mul_zero, hvar] at hmul
      exact hmul
    have hthresh : Real.sqrt (2 * SigmaD k k * Real.log (2 * (q : ℝ) / δ)) = σ * u := by
      have harg : 2 * SigmaD k k * Real.log (2 * (q : ℝ) / δ) =
          SigmaD k k * (2 * Real.log (2 * (q : ℝ) / δ)) := by ring
      rw [harg, Real.sqrt_mul hpos.le]
    have hevent : {om | Real.sqrt (2 * SigmaD k k * Real.log (2 * (q : ℝ) / δ)) <
        |(ξ om).ofLp k|} = {om | u < |σ⁻¹ * (ξ om).ofLp k|} := by
      ext om
      change Real.sqrt (2 * SigmaD k k * Real.log (2 * (q : ℝ) / δ)) < |(ξ om).ofLp k| ↔
        u < |σ⁻¹ * (ξ om).ofLp k|
      rw [hthresh, abs_mul, abs_inv, abs_of_pos hσ_pos]
      exact ⟨(lt_inv_mul_iff₀ hσ_pos).mpr, (lt_inv_mul_iff₀ hσ_pos).mp⟩
    have hmeas_u : MeasurableSet {x : ℝ | u < |x|} :=
      measurableSet_lt measurable_const measurable_norm
    have hexp_eq : Real.exp (-(u ^ 2 / 2)) = δ / (2 * (q : ℝ)) := by
      have hu_sq : u ^ 2 / 2 = Real.log (2 * (q : ℝ) / δ) := by
        dsimp [u]
        rw [Real.sq_sqrt (by linarith)]
        ring
      rw [hu_sq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hsqrt_two_pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      linarith [Real.two_le_pi]
    rw [hevent, hg_law.measureReal_eq hmeas_u,
      gaussianReal_zero_one_abs_gt (zero_le_one.trans hu_ge_one)]
    calc
      2 * (gaussianReal 0 1).real (Set.Ioi u)
          ≤ 2 * (Real.exp (-(u ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) := by
            gcongr
            exact gaussianReal_zero_one_Ioi_le_of_one_le hu_ge_one
      _ = (δ / (q : ℝ)) / Real.sqrt (2 * Real.pi) := by
            rw [hexp_eq]
            ring
      _ ≤ δ / (q : ℝ) :=
            div_le_self (by positivity) hsqrt_two_pi

/-- Simultaneous coordinatewise Gaussian deviation bound obtained by a union bound over all
$q$ coordinates. -/
theorem all_coords_gaussian_le_prob_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℕ} [NeZero q] {SigmaD : Matrix (Fin q) (Fin q) ℝ} (hSigmaD : SigmaD.PosSemidef)
    {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    (hξ : HasLaw ξ (multivariateGaussian 0 SigmaD) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {om | ∀ k : Fin q,
      |(ξ om).ofLp k| ≤ Real.sqrt (2 * SigmaD k k * Real.log (2 * (q : ℝ) / δ))} := by
  set ν : Measure (EuclideanSpace ℝ (Fin q)) := multivariateGaussian 0 SigmaD
  set r : Fin q → ℝ := fun k ↦ Real.sqrt (2 * SigmaD k k * Real.log (2 * (q : ℝ) / δ))
  set G : Set (EuclideanSpace ℝ (Fin q)) := {x | ∀ k : Fin q, |x.ofLp k| ≤ r k}
  have hG_eq : G = ⋂ k : Fin q, {x : EuclideanSpace ℝ (Fin q) | |x.ofLp k| ≤ r k} := by
    ext x
    simp [G]
  have hG_meas : MeasurableSet G := by
    rw [hG_eq]
    refine MeasurableSet.iInter fun k ↦ ?_
    exact measurableSet_le (by fun_prop) measurable_const
  have hGc_eq : Gᶜ =
      ⋃ k ∈ (Finset.univ : Finset (Fin q)), {x : EuclideanSpace ℝ (Fin q) | r k < |x.ofLp k|} := by
    ext x
    simp [G, not_le]
  have hGc_le : ν.real Gᶜ ≤ δ := by
    rw [hGc_eq]
    calc
      ν.real (⋃ k ∈ (Finset.univ : Finset (Fin q)),
          {x : EuclideanSpace ℝ (Fin q) | r k < |x.ofLp k|})
          ≤ ∑ k ∈ (Finset.univ : Finset (Fin q)),
              ν.real {x : EuclideanSpace ℝ (Fin q) | r k < |x.ofLp k|} :=
            measureReal_biUnion_finset_le Finset.univ _
      _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin q)), (δ / (q : ℝ)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact coord_gaussian_tail_le_div_q hSigmaD HasLaw.id hδ0 hδ1 k
      _ = δ := by
            have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
            simp [Finset.sum_const, mul_div_cancel₀ _ hq_ne]
  have hcompl : ν.real G + ν.real Gᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hG_meas.compl, Set.union_compl_self]
    simp
  have hpull : μ.real {om | ∀ k : Fin q, |(ξ om).ofLp k| ≤ r k} = ν.real G :=
    hξ.measureReal_eq hG_meas
  rw [hpull]
  linarith

/-- High-probability $\ell^\infty$ derivative estimation error bound: for an affine estimator
$\widehat{\boldsymbol d}(\omega) = \boldsymbol d + \boldsymbol b + W \varepsilon(\omega)$ with
$\varepsilon \sim \mathcal{N}(0, \Sigma_\varepsilon)$, the event
$\|\widehat{\boldsymbol d} - \boldsymbol d\|_\infty \le r_\delta$ holds with probability at least
$1 - \delta$. -/
theorem deriv_error_linfty_prob_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℕ} [NeZero q] {obsIdx : Type*} [Fintype obsIdx] [DecidableEq obsIdx]
    (d b : Fin q → ℝ) (W : Matrix (Fin q) obsIdx ℝ)
    {SigmaEps : Matrix obsIdx obsIdx ℝ} (hSigmaEps : SigmaEps.PosSemidef)
    {ε : Ω → EuclideanSpace ℝ obsIdx}
    (hε : HasLaw ε (multivariateGaussian 0 SigmaEps) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {om |
      ‖(d + b + W *ᵥ (ε om).ofLp) - d‖ ≤ fixedDesignRadius b (W * SigmaEps * Wᵀ) δ} := by
  let _ : IsProbabilityMeasure μ := hε.isProbabilityMeasure
  have hSigmaD : (W * SigmaEps * Wᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigmaEps.mul_mul_conjTranspose_same W
  have hmap : (multivariateGaussian 0 SigmaEps).map (fun x ↦ W.toEuclideanLin x) =
      multivariateGaussian 0 (W * SigmaEps * Wᵀ) := by
    simpa using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ obsIdx) hSigmaEps W 0
  have hW_law : HasLaw (fun x : EuclideanSpace ℝ obsIdx ↦ W.toEuclideanLin x)
      (multivariateGaussian 0 (W * SigmaEps * Wᵀ)) (multivariateGaussian 0 SigmaEps) :=
    ⟨W.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable, hmap⟩
  have hξ_law : HasLaw (fun om ↦ W.toEuclideanLin (ε om))
      (multivariateGaussian 0 (W * SigmaEps * Wᵀ)) μ :=
    hW_law.fun_comp hε
  have hbase := all_coords_gaussian_le_prob_ge hSigmaD hξ_law hδ0 hδ1
  refine hbase.trans (measureReal_mono fun om hom ↦ ?_)
  change ‖(d + b + W *ᵥ (ε om).ofLp) - d‖ ≤ fixedDesignRadius b (W * SigmaEps * Wᵀ) δ
  rw [norm_pi_eq_sup'_abs]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have hk_eq : ((d + b + W *ᵥ (ε om).ofLp) - d) k = b k + (W *ᵥ (ε om).ofLp) k := by
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hlin_k : (W.toEuclideanLin (ε om)).ofLp k = (W *ᵥ (ε om).ofLp) k := by
    rw [ofLp_toEuclideanLin]
  rw [hk_eq]
  calc
    |b k + (W *ᵥ (ε om).ofLp) k|
        ≤ |b k| + |(W *ᵥ (ε om).ofLp) k| := abs_add_le _ _
    _ ≤ |b k| + Real.sqrt (2 * (W * SigmaEps * Wᵀ) k k * Real.log (2 * (q : ℝ) / δ)) := by
          gcongr
          simpa [hlin_k] using hom k
    _ ≤ fixedDesignRadius b (W * SigmaEps * Wᵀ) δ :=
          le_fixedDesignRadius b (W * SigmaEps * Wᵀ) δ k

/-! ### Section 3: Deterministic $C^2$ implicit function theorem and Taylor remainder -/

/-- Norm bound along a line segment: if $x$ lies on the segment from $d$ to $d'$, then
$\|x - d\| \le \|d' - d\|$. -/
private lemma norm_sub_le_of_mem_segment {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {d d' x : E} (hx : x ∈ segment ℝ d d') : ‖x - d‖ ≤ ‖d' - d‖ := by
  rw [segment_eq_image_lineMap] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg ht0]
  exact mul_le_of_le_one_left (norm_nonneg _) ht1

/-- Deterministic $C^2$ implicit function theorem with sensitivity derivative and quadratic Taylor
remainder on a closed $\ell^\infty$ ball around the exact data vector $\boldsymbol d$. -/
theorem local_implicit_root_taylor_bound {nz q np : ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) (P : Matrix (Fin np) (Fin nz) ℝ)
    (hF : ContDiff ℝ (2 : ℕ∞ω) F) (hroot : F (zStar, d) = 0)
    (hJz : IsUnit (jacobianZ F zStar d)) :
    ∃ (V : Set (Fin nz → ℝ)) (ρ C : ℝ) (ψ : (Fin q → ℝ) → (Fin nz → ℝ)),
      IsOpen V ∧ zStar ∈ V ∧ 0 < ρ ∧ 0 < C ∧
      ContDiffOn ℝ (2 : ℕ∞ω) ψ (Metric.closedBall d ρ) ∧
      ψ d = zStar ∧
      (∀ d' ∈ Metric.closedBall d ρ,
        ψ d' ∈ V ∧ F (ψ d', d') = 0 ∧ ∀ z ∈ V, F (z, d') = 0 → z = ψ d') ∧
      fderiv ℝ (fun d' ↦ P *ᵥ ψ d') d =
        (Matrix.mulVecLin (sensitivityMatrix F zStar d P)).toContinuousLinearMap ∧
      (∀ d' ∈ Metric.closedBall d ρ,
        ‖P *ᵥ (ψ d' - zStar) - sensitivityMatrix F zStar d P *ᵥ (d' - d)‖ ≤
          C * ‖d' - d‖ ^ 2) ∧
      (∀ d' ∈ Metric.closedBall d ρ,
        ‖P *ᵥ (ψ d' - zStar)‖ ≤
          ‖sensitivityMatrix F zStar d P‖ * ‖d' - d‖ + C * ‖d' - d‖ ^ 2) := by
  set G : (Fin q → ℝ) × (Fin nz → ℝ) → (Fin nz → ℝ) := fun p ↦ F (p.2, p.1)
  have hG : ContDiff ℝ (2 : ℕ∞ω) G := hF.comp (contDiff_snd.prodMk contDiff_fst)
  have cdf : ContDiffAt ℝ (2 : ℕ∞ω) G (d, zStar) := hG.contDiffAt
  have pn : (2 : ℕ∞ω) ≠ 0 := by decide
  have hG_diff : DifferentiableAt ℝ G (d, zStar) := cdf.differentiableAt pn
  have hG_inr : fderiv ℝ G (d, zStar) ∘L ContinuousLinearMap.inr ℝ (Fin q → ℝ) (Fin nz → ℝ) =
      fderiv ℝ (fun z ↦ F (z, d)) zStar := by
    have hcomp : HasFDerivAt (fun z ↦ G (d, z))
        (fderiv ℝ G (d, zStar) ∘L ContinuousLinearMap.inr ℝ (Fin q → ℝ) (Fin nz → ℝ)) zStar :=
      hG_diff.hasFDerivAt.comp zStar (hasFDerivAt_prodMk_right (𝕜 := ℝ) d zStar)
    exact hcomp.fderiv.symm
  have hG_inl : fderiv ℝ G (d, zStar) ∘L ContinuousLinearMap.inl ℝ (Fin q → ℝ) (Fin nz → ℝ) =
      fderiv ℝ (fun d' ↦ F (zStar, d')) d := by
    have hcomp : HasFDerivAt (G ∘ fun d' ↦ (d', zStar))
        (fderiv ℝ G (d, zStar) ∘L ContinuousLinearMap.inl ℝ (Fin q → ℝ) (Fin nz → ℝ)) d :=
      HasFDerivAt.comp d hG_diff.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) d zStar)
    exact hcomp.fderiv.symm
  set Jz := jacobianZ F zStar d
  set JzInvCLM : (Fin nz → ℝ) →L[ℝ] (Fin nz → ℝ) :=
    (Matrix.mulVecLin Jz⁻¹).toContinuousLinearMap
  have hdet : IsUnit Jz.det := (Matrix.isUnit_iff_isUnit_det Jz).mp hJz
  have hright : (fderiv ℝ G (d, zStar) ∘L ContinuousLinearMap.inr ℝ (Fin q → ℝ) (Fin nz → ℝ)) ∘L
      JzInvCLM = ContinuousLinearMap.id ℝ (Fin nz → ℝ) := by
    rw [hG_inr]
    ext v i
    have hv : fderiv ℝ (fun z ↦ F (z, d)) zStar (JzInvCLM v) = Jz *ᵥ (Jz⁻¹ *ᵥ v) := by
      rw [← mulVec_jacobianZ]
      rfl
    change fderiv ℝ (fun z ↦ F (z, d)) zStar (JzInvCLM v) i = v i
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Jz hdet, Matrix.one_mulVec]
  have hleft : JzInvCLM ∘L
      (fderiv ℝ G (d, zStar) ∘L ContinuousLinearMap.inr ℝ (Fin q → ℝ) (Fin nz → ℝ)) =
      ContinuousLinearMap.id ℝ (Fin nz → ℝ) := by
    rw [hG_inr]
    ext v i
    change (Jz⁻¹ *ᵥ fderiv ℝ (fun z ↦ F (z, d)) zStar v) i = v i
    rw [← mulVec_jacobianZ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Jz hdet,
      Matrix.one_mulVec]
  have if₂ : (fderiv ℝ G (d, zStar) ∘L
      ContinuousLinearMap.inr ℝ (Fin q → ℝ) (Fin nz → ℝ)).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse hright hleft
  have hinv_eq : (fderiv ℝ G (d, zStar) ∘L
      ContinuousLinearMap.inr ℝ (Fin q → ℝ) (Fin nz → ℝ)).inverse = JzInvCLM :=
    ContinuousLinearMap.inverse_eq hright hleft
  set ψ : (Fin q → ℝ) → (Fin nz → ℝ) := cdf.implicitFunction pn if₂
  have hψ_self : ψ d = zStar := cdf.implicitFunction_apply_self pn if₂
  have hψ_cd : ContDiffAt ℝ (2 : ℕ∞ω) ψ d := cdf.contDiffAt_implicitFunction pn if₂
  have hψ_fderiv : HasStrictFDerivAt ψ
      (-(fderiv ℝ G (d, zStar) ∘L ContinuousLinearMap.inr ℝ (Fin q → ℝ) (Fin nz → ℝ)).inverse ∘L
        (fderiv ℝ G (d, zStar) ∘L ContinuousLinearMap.inl ℝ (Fin q → ℝ) (Fin nz → ℝ))) d :=
    cdf.hasStrictFDerivAt_implicitFunction pn if₂
  set Pclm : (Fin nz → ℝ) →L[ℝ] (Fin np → ℝ) := (Matrix.mulVecLin P).toContinuousLinearMap
  set φ : (Fin q → ℝ) → (Fin np → ℝ) := fun d' ↦ P *ᵥ ψ d'
  set Sclm : (Fin q → ℝ) →L[ℝ] (Fin np → ℝ) :=
    (Matrix.mulVecLin (sensitivityMatrix F zStar d P)).toContinuousLinearMap
  have hφ_hasFDeriv : HasFDerivAt φ Sclm d := by
    have hcomp : HasFDerivAt (fun d' ↦ Pclm (ψ d'))
        (Pclm ∘L (-(fderiv ℝ G (d, zStar) ∘L
            ContinuousLinearMap.inr ℝ (Fin q → ℝ) (Fin nz → ℝ)).inverse ∘L
          (fderiv ℝ G (d, zStar) ∘L ContinuousLinearMap.inl ℝ (Fin q → ℝ) (Fin nz → ℝ)))) d :=
      Pclm.hasFDerivAt.comp d hψ_fderiv.hasFDerivAt
    have hclm_eq : Pclm ∘L (-(fderiv ℝ G (d, zStar) ∘L
            ContinuousLinearMap.inr ℝ (Fin q → ℝ) (Fin nz → ℝ)).inverse ∘L
          (fderiv ℝ G (d, zStar) ∘L ContinuousLinearMap.inl ℝ (Fin q → ℝ) (Fin nz → ℝ))) =
        Sclm := by
      rw [hinv_eq, hG_inl]
      ext v i
      change (P *ᵥ -(Jz⁻¹ *ᵥ fderiv ℝ (fun d' ↦ F (zStar, d')) d v)) i =
        (sensitivityMatrix F zStar d P *ᵥ v) i
      rw [← mulVec_jacobianD, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.neg_mulVec, sensitivityMatrix_def]
    simpa [φ, Pclm, hclm_eq] using hcomp
  have hφ_fderiv_eq : fderiv ℝ φ d = Sclm := hφ_hasFDeriv.fderiv
  have hφ_cd : ContDiffAt ℝ (2 : ℕ∞ω) φ d := by
    change ContDiffAt ℝ (2 : ℕ∞ω) (fun d' ↦ Pclm (ψ d')) d
    exact Pclm.contDiff.contDiffAt.comp d hψ_cd
  have hφ_cd1 : ContDiffAt ℝ ((1 : ℕ) + 1 : ℕ∞ω) φ d := hφ_cd
  obtain ⟨φ', ⟨u₁, hu₁_mem, hu₁_der⟩, hφ'_cd⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 1)).mp hφ_cd1
  have hφ'_cd0 : ContDiffAt ℝ ((0 : ℕ) + 1 : ℕ∞ω) φ' d := hφ'_cd
  obtain ⟨φ'', ⟨u₂, hu₂_mem, hu₂_der⟩, hφ''_cd⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 0)).mp hφ'_cd0
  set C : ℝ := ‖φ'' d‖ + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ‖φ'' d‖ := norm_nonneg _
    linarith
  have hu₃_mem : {x | ‖φ'' x‖ ≤ C} ∈ 𝓝 d := by
    have hcont_norm : ContinuousAt (fun x ↦ ‖φ'' x‖) d := hφ''_cd.continuousAt.norm
    exact hcont_norm.eventually (ge_mem_nhds (by dsimp [C]; linarith))
  have hev_iff : ∀ᶠ v in 𝓝 (d, zStar), G v = G (d, zStar) ↔ ψ v.1 = v.2 :=
    cdf.eventually_apply_eq_iff_implicitFunction pn if₂
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hev_iff
  set V : Set (Fin nz → ℝ) := Metric.ball zStar r₁
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hzStar_V : zStar ∈ V := Metric.mem_ball_self hr₁_pos
  have hψ_pre : ψ ⁻¹' V ∈ 𝓝 d :=
    hψ_fderiv.continuousAt.preimage_mem_nhds (hV_open.mem_nhds (by simpa [hψ_self] using hzStar_V))
  have hψ_ev_cd : {x | ContDiffAt ℝ (2 : ℕ∞ω) ψ x} ∈ 𝓝 d :=
    hψ_cd.eventually (by decide)
  have hall_nhds :
      Metric.ball d r₁ ∩ (ψ ⁻¹' V ∩ (u₁ ∩ (u₂ ∩ ({x | ‖φ'' x‖ ≤ C} ∩
        {x | ContDiffAt ℝ (2 : ℕ∞ω) ψ x})))) ∈ 𝓝 d :=
    Filter.inter_mem (Metric.ball_mem_nhds d hr₁_pos)
      (Filter.inter_mem hψ_pre
        (Filter.inter_mem hu₁_mem
          (Filter.inter_mem hu₂_mem (Filter.inter_mem hu₃_mem hψ_ev_cd))))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hall_nhds
  set ρ : ℝ := r₂ / 2
  have hρ_pos : 0 < ρ := half_pos hr₂_pos
  have hcb_sub : Metric.closedBall d ρ ⊆
      Metric.ball d r₁ ∩ (ψ ⁻¹' V ∩ (u₁ ∩ (u₂ ∩ ({x | ‖φ'' x‖ ≤ C} ∩
        {x | ContDiffAt ℝ (2 : ℕ∞ω) ψ x})))) :=
    (Metric.closedBall_subset_ball (half_lt_self hr₂_pos)).trans hr₂_sub
  have hd_mem_cb : d ∈ Metric.closedBall d ρ := Metric.mem_closedBall_self hρ_pos.le
  have hφ'_d : φ' d = Sclm := by
    have hd_u₁ : d ∈ u₁ := (hcb_sub hd_mem_cb).2.2.1
    exact (hu₁_der d hd_u₁).unique hφ_hasFDeriv
  have hrem : ∀ d' ∈ Metric.closedBall d ρ,
      ‖P *ᵥ (ψ d' - zStar) - sensitivityMatrix F zStar d P *ᵥ (d' - d)‖ ≤ C * ‖d' - d‖ ^ 2 := by
    intro d' hd'
    set R : (Fin q → ℝ) → (Fin np → ℝ) := fun x ↦ φ x - φ d - Sclm (x - d)
    have hR_d : R d = 0 := by simp [R]
    have hR_d' : R d' = P *ᵥ (ψ d' - zStar) - sensitivityMatrix F zStar d P *ᵥ (d' - d) := by
      change P *ᵥ ψ d' - P *ᵥ ψ d - sensitivityMatrix F zStar d P *ᵥ (d' - d) = _
      rw [hψ_self, ← Matrix.mulVec_sub]
    have hseg_sub : segment ℝ d d' ⊆ Metric.closedBall d ρ :=
      (convex_closedBall d ρ).segment_subset hd_mem_cb hd'
    have hφ'_lip : ∀ x ∈ segment ℝ d d', ‖φ' x - Sclm‖ ≤ C * ‖d' - d‖ := by
      intro x hx
      have hx_cb : x ∈ Metric.closedBall d ρ := hseg_sub hx
      have hstep := (convex_closedBall d ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := φ') (f' := φ'')
        (fun y hy ↦ (hu₂_der y (hcb_sub hy).2.2.2.1).hasFDerivWithinAt)
        (fun y hy ↦ (hcb_sub hy).2.2.2.2.1)
        hd_mem_cb hx_cb
      rw [hφ'_d] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) hC_pos.le)
    have hR_der : ∀ x ∈ segment ℝ d d', HasFDerivWithinAt R (φ' x - Sclm) (segment ℝ d d') x := by
      intro x hx
      have hx_u₁ : x ∈ u₁ := (hcb_sub (hseg_sub hx)).2.2.1
      have h1 : HasFDerivAt (fun y ↦ φ y - φ d) (φ' x) x := (hu₁_der x hx_u₁).sub_const (φ d)
      have h2 : HasFDerivAt (fun y ↦ Sclm (y - d)) Sclm x := by
        simpa using Sclm.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const d)
      exact (h1.sub h2).hasFDerivWithinAt
    have hR_bound := (convex_segment d d').norm_image_sub_le_of_norm_hasFDerivWithin_le
      hR_der hφ'_lip (left_mem_segment ℝ d d') (right_mem_segment ℝ d d')
    rw [hR_d, sub_zero, hR_d'] at hR_bound
    calc
      ‖P *ᵥ (ψ d' - zStar) - sensitivityMatrix F zStar d P *ᵥ (d' - d)‖
          ≤ (C * ‖d' - d‖) * ‖d' - d‖ := hR_bound
      _ = C * ‖d' - d‖ ^ 2 := by ring
  refine ⟨V, ρ, C, ψ, hV_open, hzStar_V, hρ_pos, hC_pos, ?_, hψ_self, ?_, hφ_fderiv_eq,
    hrem, ?_⟩
  · intro x hx
    exact (hcb_sub hx).2.2.2.2.2.contDiffWithinAt
  · intro d' hd'
    have hmem := hcb_sub hd'
    have hd'_r₁ : d' ∈ Metric.ball d r₁ := hmem.1
    have hψd'_V : ψ d' ∈ V := hmem.2.1
    have hiff : ∀ z ∈ V, F (z, d') = 0 ↔ z = ψ d' := by
      intro z hz
      have hprod : (d', z) ∈ Metric.ball (d, zStar) r₁ := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (Metric.mem_ball.mp hd'_r₁) (Metric.mem_ball.mp hz)
      have hG_iff : G (d', z) = G (d, zStar) ↔ ψ d' = z := hr₁_ball hprod
      simpa only [G, hroot, eq_comm (a := ψ d')] using hG_iff
    exact ⟨hψd'_V, (hiff (ψ d') hψd'_V).mpr rfl, fun z hz hFz ↦ (hiff z hz).mp hFz⟩
  · intro d' hd'
    have hsplit : P *ᵥ (ψ d' - zStar) =
        sensitivityMatrix F zStar d P *ᵥ (d' - d) +
          (P *ᵥ (ψ d' - zStar) - sensitivityMatrix F zStar d P *ᵥ (d' - d)) := by
      abel
    calc
      ‖P *ᵥ (ψ d' - zStar)‖
          = ‖sensitivityMatrix F zStar d P *ᵥ (d' - d) +
              (P *ᵥ (ψ d' - zStar) - sensitivityMatrix F zStar d P *ᵥ (d' - d))‖ := by
            rw [← hsplit]
      _ ≤ ‖sensitivityMatrix F zStar d P *ᵥ (d' - d)‖ +
            ‖P *ᵥ (ψ d' - zStar) - sensitivityMatrix F zStar d P *ᵥ (d' - d)‖ :=
            norm_add_le _ _
      _ ≤ ‖sensitivityMatrix F zStar d P‖ * ‖d' - d‖ + C * ‖d' - d‖ ^ 2 := by
            gcongr
            · exact Matrix.linfty_opNorm_mulVec _ _
            · exact hrem d' hd'

/-! ### Section 4: Main local error theorem, polynomial specialization, and linearized law -/

/-- Fixed-design local error bound: there exist an open neighborhood $V$ of $\boldsymbol z^\star$
and constants $\rho, C > 0$ depending only on $F$, $(\boldsymbol z^\star, \boldsymbol d)$, and $P$
such that for any fixed-design Gaussian derivative error model with confidence radius $r_\delta <
\rho$, with probability at least $1 - \delta$ the perturbed system $F(\boldsymbol z,
\widehat{\boldsymbol d}) = 0$ admits a unique root $\widehat{\boldsymbol z} \in V$ satisfying
$\|\widehat{\boldsymbol d} - \boldsymbol d\|_\infty \le r_\delta$ and
$\|P(\widehat{\boldsymbol z} - \boldsymbol z^\star)\|_\infty \le \|S\|_\infty r_\delta +
C r_\delta^2$. -/
theorem fixed_design_local_error_bound {nz q np : ℕ} [NeZero q]
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) (P : Matrix (Fin np) (Fin nz) ℝ)
    (hF : ContDiff ℝ (2 : ℕ∞ω) F) (hroot : F (zStar, d) = 0)
    (hJz : IsUnit (jacobianZ F zStar d)) :
    ∃ (V : Set (Fin nz → ℝ)) (ρ C : ℝ),
      IsOpen V ∧ zStar ∈ V ∧ 0 < ρ ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
        {obsIdx : Type*} [Fintype obsIdx] [DecidableEq obsIdx]
        (b : Fin q → ℝ) (W : Matrix (Fin q) obsIdx ℝ)
        {SigmaEps : Matrix obsIdx obsIdx ℝ}, SigmaEps.PosSemidef →
        ∀ {ε : Ω → EuclideanSpace ℝ obsIdx},
        HasLaw ε (multivariateGaussian 0 SigmaEps) μ →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        let dHat : Ω → Fin q → ℝ := fun om ↦ d + b + W *ᵥ (ε om).ofLp
        let rδ : ℝ := fixedDesignRadius b (W * SigmaEps * Wᵀ) δ
        rδ < ρ →
        1 - δ ≤ μ.real {om |
          ‖dHat om - d‖ ≤ rδ ∧
          (∃! zHat, zHat ∈ V ∧ F (zHat, dHat om) = 0) ∧
          ∀ zHat ∈ V, F (zHat, dHat om) = 0 →
            ‖P *ᵥ (zHat - zStar)‖ ≤
              ‖sensitivityMatrix F zStar d P‖ * rδ + C * rδ ^ 2} := by
  obtain ⟨V, ρ, C, ψ, hV_open, hzStar_V, hρ_pos, hC_pos, -, -, hψ_root, -, -, hψ_bound⟩ :=
    local_implicit_root_taylor_bound F zStar d P hF hroot hJz
  refine ⟨V, ρ, C, hV_open, hzStar_V, hρ_pos, hC_pos, ?_⟩
  intro Ω _ μ obsIdx _ _ b W SigmaEps hSigmaEps ε hε δ hδ0 hδ1 dHat rδ hrδ_lt
  have hprob := deriv_error_linfty_prob_ge d b W hSigmaEps hε hδ0 hδ1
  have hevent_eq :
      {om | ‖dHat om - d‖ ≤ rδ ∧
        (∃! zHat, zHat ∈ V ∧ F (zHat, dHat om) = 0) ∧
        ∀ zHat ∈ V, F (zHat, dHat om) = 0 →
          ‖P *ᵥ (zHat - zStar)‖ ≤
            ‖sensitivityMatrix F zStar d P‖ * rδ + C * rδ ^ 2} =
      {om | ‖dHat om - d‖ ≤ rδ} := by
    ext om
    change (‖dHat om - d‖ ≤ rδ ∧
        (∃! zHat, zHat ∈ V ∧ F (zHat, dHat om) = 0) ∧
        ∀ zHat ∈ V, F (zHat, dHat om) = 0 →
          ‖P *ᵥ (zHat - zStar)‖ ≤
            ‖sensitivityMatrix F zStar d P‖ * rδ + C * rδ ^ 2) ↔
      ‖dHat om - d‖ ≤ rδ
    refine ⟨fun h ↦ h.1, fun hom ↦ ⟨hom, ?_, ?_⟩⟩
    · have hmem : dHat om ∈ Metric.closedBall d ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hom.trans hrδ_lt.le
      obtain ⟨hψV, hFψ, huniq⟩ := hψ_root (dHat om) hmem
      exact ⟨ψ (dHat om), ⟨hψV, hFψ⟩, fun z hz ↦ huniq z hz.1 hz.2⟩
    · intro zHat hzV hFz
      have hmem : dHat om ∈ Metric.closedBall d ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hom.trans hrδ_lt.le
      obtain ⟨_, _, huniq⟩ := hψ_root (dHat om) hmem
      have hz_eq : zHat = ψ (dHat om) := huniq zHat hzV hFz
      rw [hz_eq]
      have h1 := hψ_bound (dHat om) hmem
      have hS_nn : 0 ≤ ‖sensitivityMatrix F zStar d P‖ := norm_nonneg _
      have hnorm_nn : 0 ≤ ‖dHat om - d‖ := norm_nonneg _
      calc
        ‖P *ᵥ (ψ (dHat om) - zStar)‖
            ≤ ‖sensitivityMatrix F zStar d P‖ * ‖dHat om - d‖ + C * ‖dHat om - d‖ ^ 2 := h1
        _ ≤ ‖sensitivityMatrix F zStar d P‖ * rδ + C * rδ ^ 2 := by
              gcongr
  rw [hevent_eq]
  exact hprob

/-- Evaluation map $F(\boldsymbol z, \boldsymbol d) \in \mathbb{R}^{n_z}$ associated to a square
multivariate polynomial system `sys` in $n_z$ algebraic indeterminates (`Sum.inl`) and $q$
derivative-data variables (`Sum.inr`). -/
noncomputable def mvPolynomialSquareEval {nz q : ℕ}
    (sys : Fin nz → MvPolynomial (Fin nz ⊕ Fin q) ℝ) :
    (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ) :=
  fun p i ↦ MvPolynomial.eval (Sum.elim p.1 p.2) (sys i)

theorem mvPolynomialSquareEval_def {nz q : ℕ}
    (sys : Fin nz → MvPolynomial (Fin nz ⊕ Fin q) ℝ) :
    mvPolynomialSquareEval sys = fun p i ↦ MvPolynomial.eval (Sum.elim p.1 p.2) (sys i) := by
  rfl

@[simp, grind =]
theorem mvPolynomialSquareEval_apply {nz q : ℕ}
    (sys : Fin nz → MvPolynomial (Fin nz ⊕ Fin q) ℝ)
    (p : (Fin nz → ℝ) × (Fin q → ℝ)) (i : Fin nz) :
    mvPolynomialSquareEval sys p i = MvPolynomial.eval (Sum.elim p.1 p.2) (sys i) := by
  rfl

/-- Smoothness of multivariate polynomial evaluation in $(\boldsymbol z, \boldsymbol d)$ at every
finite or $C^\infty$ order. -/
theorem contDiff_mvPolynomialSquareEval_of_nat {nz q : ℕ}
    (sys : Fin nz → MvPolynomial (Fin nz ⊕ Fin q) ℝ) (n : ℕ∞) :
    ContDiff ℝ (n : ℕ∞ω) (mvPolynomialSquareEval sys) := by
  rw [mvPolynomialSquareEval_def, contDiff_pi]
  intro i
  induction sys i using MvPolynomial.induction_on with
  | C a =>
      simpa using (contDiff_const (c := a) : ContDiff ℝ (n : ℕ∞ω) _)
  | add p₁ p₂ hp₁ hp₂ =>
      simpa [MvPolynomial.eval_add] using hp₁.add hp₂
  | mul_X p₁ v hp₁ =>
      have hv : ContDiff ℝ (n : ℕ∞ω)
          (fun p : (Fin nz → ℝ) × (Fin q → ℝ) ↦ Sum.elim p.1 p.2 v) := by
        cases v with
        | inl j =>
            exact (contDiff_apply ℝ (fun _ : Fin nz ↦ ℝ) j).comp contDiff_fst
        | inr k =>
            exact (contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) k).comp contDiff_snd
      simpa [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp₁.mul hv

/-- Every square multivariate polynomial system `mvPolynomialSquareEval sys` is $C^2$. -/
theorem contDiff_mvPolynomialSquareEval {nz q : ℕ}
    (sys : Fin nz → MvPolynomial (Fin nz ⊕ Fin q) ℝ) :
    ContDiff ℝ (2 : ℕ∞ω) (mvPolynomialSquareEval sys) :=
  contDiff_mvPolynomialSquareEval_of_nat sys 2

/-- Specialization of the fixed-design local error bound to a square multivariate polynomial
system, discharging $C^2$ regularity automatically from polynomiality. -/
theorem fixed_design_local_error_bound_mvPolynomial {nz q np : ℕ} [NeZero q]
    (sys : Fin nz → MvPolynomial (Fin nz ⊕ Fin q) ℝ)
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) (P : Matrix (Fin np) (Fin nz) ℝ)
    (hroot : mvPolynomialSquareEval sys (zStar, d) = 0)
    (hJz : IsUnit (jacobianZ (mvPolynomialSquareEval sys) zStar d)) :
    ∃ (V : Set (Fin nz → ℝ)) (ρ C : ℝ),
      IsOpen V ∧ zStar ∈ V ∧ 0 < ρ ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
        {obsIdx : Type*} [Fintype obsIdx] [DecidableEq obsIdx]
        (b : Fin q → ℝ) (W : Matrix (Fin q) obsIdx ℝ)
        {SigmaEps : Matrix obsIdx obsIdx ℝ}, SigmaEps.PosSemidef →
        ∀ {ε : Ω → EuclideanSpace ℝ obsIdx},
        HasLaw ε (multivariateGaussian 0 SigmaEps) μ →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        let dHat : Ω → Fin q → ℝ := fun om ↦ d + b + W *ᵥ (ε om).ofLp
        let rδ : ℝ := fixedDesignRadius b (W * SigmaEps * Wᵀ) δ
        rδ < ρ →
        1 - δ ≤ μ.real {om |
          ‖dHat om - d‖ ≤ rδ ∧
          (∃! zHat, zHat ∈ V ∧ mvPolynomialSquareEval sys (zHat, dHat om) = 0) ∧
          ∀ zHat ∈ V, mvPolynomialSquareEval sys (zHat, dHat om) = 0 →
            ‖P *ᵥ (zHat - zStar)‖ ≤
              ‖sensitivityMatrix (mvPolynomialSquareEval sys) zStar d P‖ * rδ + C * rδ ^ 2} :=
  fixed_design_local_error_bound (mvPolynomialSquareEval sys) zStar d P
    (contDiff_mvPolynomialSquareEval sys) hroot hJz

/-- Exact multivariate Gaussian law $\mathcal{N}(\boldsymbol b, W \Sigma_\varepsilon W^{\mathsf T})$
of the derivative estimation error $\widehat{\boldsymbol d} - \boldsymbol d = \boldsymbol b +
W \varepsilon$. -/
theorem hasLaw_deriv_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℕ} {obsIdx : Type*} [Fintype obsIdx] [DecidableEq obsIdx]
    (d b : Fin q → ℝ) (W : Matrix (Fin q) obsIdx ℝ)
    {SigmaEps : Matrix obsIdx obsIdx ℝ} (hSigmaEps : SigmaEps.PosSemidef)
    {ε : Ω → EuclideanSpace ℝ obsIdx}
    (hε : HasLaw ε (multivariateGaussian 0 SigmaEps) μ) :
    HasLaw (fun om ↦ WithLp.toLp 2 ((d + b + W *ᵥ (ε om).ofLp) - d))
      (multivariateGaussian (WithLp.toLp 2 b) (W * SigmaEps * Wᵀ)) μ := by
  have hmap : (multivariateGaussian 0 SigmaEps).map
      (fun x ↦ W.toEuclideanLin x + WithLp.toLp 2 b) =
      multivariateGaussian (WithLp.toLp 2 b) (W * SigmaEps * Wᵀ) := by
    simpa using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ obsIdx) hSigmaEps W (WithLp.toLp 2 b)
  have haff_meas : Measurable (fun x : EuclideanSpace ℝ obsIdx ↦
      W.toEuclideanLin x + WithLp.toLp 2 b) :=
    W.toEuclideanLin.toContinuousLinearMap.measurable.add measurable_const
  have haff_law : HasLaw (fun x : EuclideanSpace ℝ obsIdx ↦
      W.toEuclideanLin x + WithLp.toLp 2 b)
      (multivariateGaussian (WithLp.toLp 2 b) (W * SigmaEps * Wᵀ))
      (multivariateGaussian 0 SigmaEps) :=
    ⟨haff_meas.aemeasurable, hmap⟩
  have hcomp := haff_law.fun_comp hε
  refine hcomp.congr (.of_forall fun om ↦ ?_)
  ext k
  change ((d + b + W *ᵥ (ε om).ofLp) - d) k = (W.toEuclideanLin (ε om)).ofLp k + b k
  rw [ofLp_toEuclideanLin]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Joint multivariate Gaussian law $\mathcal{N}(S \boldsymbol b, S (W \Sigma_\varepsilon
W^{\mathsf T}) S^{\mathsf T})$ of a linear image $S(\widehat{\boldsymbol d} - \boldsymbol d)$ of
the fixed-design derivative estimation error. -/
theorem hasLaw_linearized_algebraic_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q np : ℕ} {obsIdx : Type*} [Fintype obsIdx] [DecidableEq obsIdx]
    (d b : Fin q → ℝ) (W : Matrix (Fin q) obsIdx ℝ) (S : Matrix (Fin np) (Fin q) ℝ)
    {SigmaEps : Matrix obsIdx obsIdx ℝ} (hSigmaEps : SigmaEps.PosSemidef)
    {ε : Ω → EuclideanSpace ℝ obsIdx}
    (hε : HasLaw ε (multivariateGaussian 0 SigmaEps) μ) :
    HasLaw (fun om ↦ WithLp.toLp 2 (S *ᵥ ((d + b + W *ᵥ (ε om).ofLp) - d)))
      (multivariateGaussian (WithLp.toLp 2 (S *ᵥ b)) (S * (W * SigmaEps * Wᵀ) * Sᵀ)) μ := by
  have hSigmaD : (W * SigmaEps * Wᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigmaEps.mul_mul_conjTranspose_same W
  have hd_law := hasLaw_deriv_error d b W hSigmaEps hε
  have hmap : (multivariateGaussian (WithLp.toLp 2 b) (W * SigmaEps * Wᵀ)).map
      (fun y ↦ S.toEuclideanLin y) =
      multivariateGaussian (WithLp.toLp 2 (S *ᵥ b)) (S * (W * SigmaEps * Wᵀ) * Sᵀ) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (WithLp.toLp 2 b) hSigmaD S 0
    have hmean : S.toEuclideanLin (WithLp.toLp 2 b) = WithLp.toLp 2 (S *ᵥ b) := by
      ext i
      simp
    simpa [hmean] using h
  have hS_law : HasLaw (fun y : EuclideanSpace ℝ (Fin q) ↦ S.toEuclideanLin y)
      (multivariateGaussian (WithLp.toLp 2 (S *ᵥ b)) (S * (W * SigmaEps * Wᵀ) * Sᵀ))
      (multivariateGaussian (WithLp.toLp 2 b) (W * SigmaEps * Wᵀ)) :=
    ⟨S.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable, hmap⟩
  have hcomp := hS_law.fun_comp hd_law
  refine hcomp.congr (.of_forall fun om ↦ ?_)
  ext i
  change (S *ᵥ ((d + b + W *ᵥ (ε om).ofLp) - d)) i =
    (S.toEuclideanLin (WithLp.toLp 2 ((d + b + W *ᵥ (ε om).ofLp) - d))).ofLp i
  rw [ofLp_toEuclideanLin]

/-- Joint multivariate Gaussian law $\mathcal{N}(S \boldsymbol b, S \Sigma_d S^{\mathsf T})$ of the
first-order Taylor term $S(\widehat{\boldsymbol d} - \boldsymbol d)$ for the sensitivity matrix
$S = -P J_z^{-1} J_d$. -/
theorem hasLaw_sensitivity_algebraic_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nz q np : ℕ} {obsIdx : Type*} [Fintype obsIdx] [DecidableEq obsIdx]
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d b : Fin q → ℝ) (P : Matrix (Fin np) (Fin nz) ℝ)
    (W : Matrix (Fin q) obsIdx ℝ)
    {SigmaEps : Matrix obsIdx obsIdx ℝ} (hSigmaEps : SigmaEps.PosSemidef)
    {ε : Ω → EuclideanSpace ℝ obsIdx}
    (hε : HasLaw ε (multivariateGaussian 0 SigmaEps) μ) :
    let S := sensitivityMatrix F zStar d P
    HasLaw (fun om ↦ WithLp.toLp 2 (S *ᵥ ((d + b + W *ᵥ (ε om).ofLp) - d)))
      (multivariateGaussian (WithLp.toLp 2 (S *ᵥ b)) (S * (W * SigmaEps * Wᵀ) * Sᵀ)) μ :=
  hasLaw_linearized_algebraic_error d b W (sensitivityMatrix F zStar d P) hSigmaEps hε

end Papers.arxiv_2609_30451
end
