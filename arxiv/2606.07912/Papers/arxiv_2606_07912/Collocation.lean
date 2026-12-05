module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedang M. Deshpande, Raktim Bhattacharya,
   "On Improved Statistical Accuracy of Low-Order Polynomial Chaos Approximations",
   arXiv:2606.07912 (v1), https://arxiv.org/abs/2606.07912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2606_07912.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Stochastic Collocation Interpolation and Quadrature Reference Measures

Formalizes multivariate stochastic collocation (SC) Lagrange interpolation and finite weighted
Dirac quadrature reference measures from Section 3 (`\label{sec:conl2}`, lines 348–391) of
Deshpande–Bhattacharya (`arXiv:2606.07912v1`, `acc2026_v2.tex`).

## Main declarations

* `scLagrangeBasis`, `scCoeffMatrix`, `scEval`, `scLagrangeBasis_node`, `scEval_node`,
  `scLagrangeBasis_dim_one_eq_eval_lagrangeBasis`, `scLagrangeBasis_sum_dim_one`,
  `natDegree_lagrangeBasis_dim_one`, `scEval_dim_one_eq_eval_interpolate`,
  `sc_interpolant_unique_dim_one`, `scEval_dim_two_witness`:
  stochastic collocation basis polynomials, nodal Kronecker-delta and exact interpolation
  identities, univariate Lagrange degree/partition-of-unity/uniqueness bridges showing zero
  remaining degrees of freedom for moment constraints, and a two-dimensional non-vacuity witness.
* `quadratureMeasure`, `isProbabilityMeasure_quadratureMeasure`, `memLp_quadratureMeasure`,
  `integral_quadratureMeasure`, `expectVec_quadratureMeasure`,
  `secondMomentMatrix_quadratureMeasure`, `basisGramDiag_quadratureMeasure`:
  finite weighted Dirac quadrature probability measure realizing discrete reference moments
  within the measure-theoretic PCE framework.

## Source correspondence

Corresponds to `acc2026_v2.tex` (`arXiv:2606.07912v1`), Section 3
(`lines 348–366, 389–391`).

## Formalization Notes

None for the stochastic collocation and quadrature-measure results in this module.
-/

public section

namespace Papers.arxiv_2606_07912

open Finset MeasureTheory Polynomial
open scoped Matrix ENNReal

/-! ### 1. Stochastic Collocation (SC) -/

section StochasticCollocation

/-- Multivariate stochastic collocation Lagrange basis function associated with node `i` of a
collocation set `ξ : Fin (N_sc + 1) → Fin d → ℝ`, formed by coordinatewise products of nodal
differences. -/
noncomputable def scLagrangeBasis {N_sc d : ℕ} (ξ : Fin (N_sc + 1) → Fin d → ℝ)
    (i : Fin (N_sc + 1)) (x : Fin d → ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (∏ r : Fin d, (x r - ξ j r)) / (∏ r : Fin d, (ξ i r - ξ j r))

/-- Definitional formula for `scLagrangeBasis`. -/
theorem scLagrangeBasis_def {N_sc d : ℕ} (ξ : Fin (N_sc + 1) → Fin d → ℝ) :
    scLagrangeBasis ξ = fun i x ↦
      ∏ j ∈ Finset.univ.erase i,
        (∏ r : Fin d, (x r - ξ j r)) / (∏ r : Fin d, (ξ i r - ξ j r)) := by rfl

@[simp, grind =]
theorem scLagrangeBasis_apply {N_sc d : ℕ} (ξ : Fin (N_sc + 1) → Fin d → ℝ)
    (i : Fin (N_sc + 1)) (x : Fin d → ℝ) :
    scLagrangeBasis ξ i x =
      ∏ j ∈ Finset.univ.erase i,
        (∏ r : Fin d, (x r - ξ j r)) / (∏ r : Fin d, (ξ i r - ξ j r)) := by rfl

/-- Stochastic collocation nodal coefficient matrix `F_SC = [f(ξ_0), ..., f(ξ_{N_sc})]` whose
columns are the evaluations of `f` at the collocation nodes. -/
def scCoeffMatrix {N_sc d n : ℕ} (ξ : Fin (N_sc + 1) → Fin d → ℝ)
    (f : (Fin d → ℝ) → Fin n → ℝ) : Matrix (Fin n) (Fin (N_sc + 1)) ℝ :=
  Matrix.of fun k i ↦ f (ξ i) k

/-- Definitional formula for `scCoeffMatrix`. -/
theorem scCoeffMatrix_def {N_sc d n : ℕ} (ξ : Fin (N_sc + 1) → Fin d → ℝ)
    (f : (Fin d → ℝ) → Fin n → ℝ) :
    scCoeffMatrix ξ f = Matrix.of fun k i ↦ f (ξ i) k := by rfl

@[simp, grind =]
theorem scCoeffMatrix_apply {N_sc d n : ℕ} (ξ : Fin (N_sc + 1) → Fin d → ℝ)
    (f : (Fin d → ℝ) → Fin n → ℝ) (k : Fin n) (i : Fin (N_sc + 1)) :
    scCoeffMatrix ξ f k i = f (ξ i) k := by rfl

/-- Evaluates the stochastic collocation surrogate `f_SC(x) = ∑_i f(ξ_i) ψ_i(x)`. -/
noncomputable def scEval {N_sc d n : ℕ} (ξ : Fin (N_sc + 1) → Fin d → ℝ)
    (f : (Fin d → ℝ) → Fin n → ℝ) (x : Fin d → ℝ) : Fin n → ℝ :=
  fun k ↦ ∑ i : Fin (N_sc + 1), f (ξ i) k * scLagrangeBasis ξ i x

/-- Definitional formula for `scEval`. -/
theorem scEval_def {N_sc d n : ℕ} (ξ : Fin (N_sc + 1) → Fin d → ℝ)
    (f : (Fin d → ℝ) → Fin n → ℝ) :
    scEval ξ f = fun x k ↦ ∑ i : Fin (N_sc + 1), f (ξ i) k * scLagrangeBasis ξ i x := by rfl

@[simp, grind =]
theorem scEval_apply {N_sc d n : ℕ} (ξ : Fin (N_sc + 1) → Fin d → ℝ)
    (f : (Fin d → ℝ) → Fin n → ℝ) (x : Fin d → ℝ) (k : Fin n) :
    scEval ξ f x k = ∑ i : Fin (N_sc + 1), f (ξ i) k * scLagrangeBasis ξ i x := by rfl

/-- Matrix-vector product representation `f_SC(x) = F_SC *ᵥ Ψ(x)` of the stochastic collocation
surrogate, matching `pcEval` with basis `scLagrangeBasis ξ` and `scCoeffMatrix ξ f`. -/
theorem scEval_eq_mulVec {N_sc d n : ℕ} (ξ : Fin (N_sc + 1) → Fin d → ℝ)
    (f : (Fin d → ℝ) → Fin n → ℝ) (x : Fin d → ℝ) :
    scEval ξ f x = scCoeffMatrix ξ f *ᵥ (fun i ↦ scLagrangeBasis ξ i x) := by rfl

/-- Compatibility between `scEval` and the general polynomial chaos evaluator `pcEval`. -/
theorem scEval_eq_pcEval {N_sc d n : ℕ} (ξ : Fin (N_sc + 1) → Fin d → ℝ)
    (f : (Fin d → ℝ) → Fin n → ℝ) (x : Fin d → ℝ) :
    scEval ξ f x = pcEval (scLagrangeBasis ξ) (scCoeffMatrix ξ f) x := by
  ext k
  rw [scEval_apply, pcEval_apply, scCoeffMatrix_def]
  rfl

private lemma scLagrangeBasis_denom_ne_zero {N_sc d : ℕ} {ξ : Fin (N_sc + 1) → Fin d → ℝ}
    (hξ : ∀ i j : Fin (N_sc + 1), i ≠ j → ∀ r : Fin d, ξ i r ≠ ξ j r)
    {i j : Fin (N_sc + 1)} (hij : i ≠ j) :
    (∏ r : Fin d, (ξ i r - ξ j r)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun r _ ↦ sub_ne_zero.mpr (hξ i j hij r)

/-- Nodal Kronecker-delta property of `scLagrangeBasis`: for positive input dimension `0 < d` and
coordinatewise distinct collocation nodes, `ψ_i(ξ_m) = 1` if `i = m` and `0` otherwise. -/
theorem scLagrangeBasis_node {N_sc d : ℕ} (hd : 0 < d) {ξ : Fin (N_sc + 1) → Fin d → ℝ}
    (hξ : ∀ i j : Fin (N_sc + 1), i ≠ j → ∀ r : Fin d, ξ i r ≠ ξ j r)
    (i m : Fin (N_sc + 1)) :
    scLagrangeBasis ξ i (ξ m) = if i = m then 1 else 0 := by
  rw [scLagrangeBasis_apply]
  split_ifs with him
  · subst him
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact div_self (scLagrangeBasis_denom_ne_zero hξ hij)
  · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm him, Finset.mem_univ m⟩) ?_
    have hnum : (∏ r : Fin d, (ξ m r - ξ m r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (sub_self _)
    rw [hnum, zero_div]

/-- Exact nodal interpolation of the stochastic collocation surrogate: at every collocation node
`ξ m`, `scEval ξ f (ξ m) = f (ξ m)`. -/
theorem scEval_node {N_sc d n : ℕ} (hd : 0 < d) {ξ : Fin (N_sc + 1) → Fin d → ℝ}
    (hξ : ∀ i j : Fin (N_sc + 1), i ≠ j → ∀ r : Fin d, ξ i r ≠ ξ j r)
    (f : (Fin d → ℝ) → Fin n → ℝ) (m : Fin (N_sc + 1)) :
    scEval ξ f (ξ m) = f (ξ m) := by
  ext k
  rw [scEval_apply, Finset.sum_eq_single m]
  · rw [scLagrangeBasis_node hd hξ m m]
    simp
  · intro i _ him
    rw [scLagrangeBasis_node hd hξ i m]
    simp [him]
  · intro hmem
    exact absurd (Finset.mem_univ m) hmem

/-- In dimension `d = 1`, `scLagrangeBasis` coincides pointwise with evaluation of the univariate
Lagrange basis polynomial `Lagrange.basis Finset.univ (fun j ↦ ξ j 0) i`. -/
theorem scLagrangeBasis_dim_one_eq_eval_lagrangeBasis {N_sc : ℕ}
    (ξ : Fin (N_sc + 1) → Fin 1 → ℝ) (i : Fin (N_sc + 1)) (x : Fin 1 → ℝ) :
    scLagrangeBasis ξ i x =
      (Lagrange.basis Finset.univ (fun j ↦ ξ j 0) i).eval (x 0) := by
  rw [scLagrangeBasis_apply, Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Fin.prod_univ_one, Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, div_eq_inv_mul]

/-- Each univariate stochastic collocation basis polynomial has exact degree `N_sc` when the
`(N_sc + 1)` collocation nodes are distinct. -/
theorem natDegree_lagrangeBasis_dim_one {N_sc : ℕ} {ξ : Fin (N_sc + 1) → Fin 1 → ℝ}
    (hξ : Function.Injective (fun j ↦ ξ j 0)) (i : Fin (N_sc + 1)) :
    (Lagrange.basis Finset.univ (fun j ↦ ξ j 0) i).natDegree = N_sc := by
  rw [Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ i)]
  simp

/-- In dimension `d = 1`, `scEval` coincides coordinatewise with `Lagrange.interpolate`. -/
theorem scEval_dim_one_eq_eval_interpolate {N_sc n : ℕ}
    (ξ : Fin (N_sc + 1) → Fin 1 → ℝ) (f : (Fin 1 → ℝ) → Fin n → ℝ)
    (x : Fin 1 → ℝ) (k : Fin n) :
    scEval ξ f x k =
      (Lagrange.interpolate Finset.univ (fun j ↦ ξ j 0) (fun j ↦ f (ξ j) k)).eval (x 0) := by
  rw [scEval_apply, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    ← scLagrangeBasis_dim_one_eq_eval_lagrangeBasis ξ i x]

/-- Uniqueness of the degree-`≤ N_sc` univariate polynomial interpolant through `(N_sc + 1)`
distinct collocation nodes: every vector of polynomials `P : Fin n → ℝ[X]` of degree at most
`N_sc` matching `f` at all `(N_sc + 1)` nodes equals the stochastic collocation Lagrange
interpolant, leaving zero free parameters to enforce additional moment constraints. -/
theorem sc_interpolant_unique_dim_one {N_sc n : ℕ} {ξ : Fin (N_sc + 1) → Fin 1 → ℝ}
    (hξ : Function.Injective (fun j ↦ ξ j 0)) (f : (Fin 1 → ℝ) → Fin n → ℝ)
    (P : Fin n → ℝ[X]) (hdeg : ∀ k, (P k).degree ≤ N_sc)
    (hinterp : ∀ j : Fin (N_sc + 1), (fun k ↦ (P k).eval (ξ j 0)) = f (ξ j)) :
    (∀ k, P k = Lagrange.interpolate Finset.univ (fun j ↦ ξ j 0) (fun j ↦ f (ξ j) k)) ∧
      ∀ x : Fin 1 → ℝ, (fun k ↦ (P k).eval (x 0)) = scEval ξ f x := by
  have hPK : ∀ k, P k =
      Lagrange.interpolate Finset.univ (fun j ↦ ξ j 0) (fun j ↦ f (ξ j) k) := by
    intro k
    have hlt : (P k).degree < #(Finset.univ : Finset (Fin (N_sc + 1))) := by
      rw [Finset.card_univ, Fintype.card_fin]
      refine lt_of_le_of_lt (hdeg k) ?_
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N_sc)
    refine Lagrange.eq_interpolate_of_eval_eq _ hξ.injOn hlt fun j _ ↦ ?_
    exact congrFun (hinterp j) k
  refine ⟨hPK, fun x ↦ ?_⟩
  ext k
  rw [hPK k, ← scEval_dim_one_eq_eval_interpolate]

/-- Partition of unity for univariate stochastic collocation basis functions: when the `(N_sc + 1)`
collocation nodes are distinct, `∑ i, scLagrangeBasis ξ i x = 1`. -/
theorem scLagrangeBasis_sum_dim_one {N_sc : ℕ} {ξ : Fin (N_sc + 1) → Fin 1 → ℝ}
    (hξ : Function.Injective (fun j ↦ ξ j 0)) (x : Fin 1 → ℝ) :
    ∑ i : Fin (N_sc + 1), scLagrangeBasis ξ i x = 1 := by
  simp_rw [scLagrangeBasis_dim_one_eq_eval_lagrangeBasis ξ _ x]
  rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hξ.injOn Finset.univ_nonempty,
    Polynomial.eval_one]

/-- Explicit `d = 2`, `N_sc = 2` multivariate stochastic collocation non-vacuity witness showing
joint satisfiability of coordinatewise distinctness, exact nodal interpolation (`scEval_node`), and
explicit off-node basis evaluation (`47 / 64` at `(1 / 2, 3 / 2)`). -/
theorem scEval_dim_two_witness :
    let ξ : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 1], ![2, 3]]
    let f : (Fin 2 → ℝ) → Fin 1 → ℝ := fun x ↦ ![x 0 + 2 * x 1]
    (∀ i j : Fin 3, i ≠ j → ∀ r : Fin 2, ξ i r ≠ ξ j r) ∧
      (∀ m : Fin 3, scEval ξ f (ξ m) = f (ξ m)) ∧
      (∑ i : Fin 3, scLagrangeBasis ξ i ![1 / 2, 3 / 2] = 47 / 64) := by
  intro ξ f
  have hξ : ∀ i j : Fin 3, i ≠ j → ∀ r : Fin 2, ξ i r ≠ ξ j r := by
    intro i j hij r
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (fin_cases r <;> norm_num [ξ])
  refine ⟨hξ, scEval_node (by decide) hξ f, ?_⟩
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  simp only [Fin.sum_univ_three, scLagrangeBasis_apply, he0, he1, he2,
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Fin.prod_univ_two, ξ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

end StochasticCollocation

/-! ### 2. Finite Weighted Quadrature Reference Measure -/

section QuadratureMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite weighted quadrature measure `∑_j w_j δ_{G_quad(j)}` on `Ω` associated with quadrature
nodes `G_quad : Fin M → Ω` and weights `w : Fin M → ℝ`. -/
noncomputable def quadratureMeasure {M : ℕ} (G_quad : Fin M → Ω) (w : Fin M → ℝ) : Measure Ω :=
  ∑ j : Fin M, ENNReal.ofReal (w j) • Measure.dirac (G_quad j)

/-- Definitional formula for `quadratureMeasure`. -/
theorem quadratureMeasure_def {M : ℕ} (G_quad : Fin M → Ω) (w : Fin M → ℝ) :
    quadratureMeasure G_quad w =
      ∑ j : Fin M, ENNReal.ofReal (w j) • Measure.dirac (G_quad j) := by rfl

/-- When the quadrature weights are nonnegative and sum to `1`, `quadratureMeasure G_quad w` is a
probability measure on `Ω`. -/
theorem isProbabilityMeasure_quadratureMeasure {M : ℕ} (G_quad : Fin M → Ω) (w : Fin M → ℝ)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) :
    IsProbabilityMeasure (quadratureMeasure G_quad w) := by
  rw [quadratureMeasure_def, ← Measure.sum_fintype]
  exact HasSum.isProbabilityMeasure_sum_dirac hw_nonneg (hw_sum ▸ hasSum_fintype w)

private lemma aestronglyMeasurable_quadratureMeasure [MeasurableSingletonClass Ω] {M : ℕ}
    (G_quad : Fin M → Ω) (w : Fin M → ℝ) (g : Ω → ℝ) :
    AEStronglyMeasurable g (quadratureMeasure G_quad w) := by
  rw [quadratureMeasure_def]
  have hsum : ∀ s : Finset (Fin M),
      AEStronglyMeasurable g (∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (G_quad j)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih =>
      rw [Finset.sum_cons]
      exact (aestronglyMeasurable_dirac.smul_measure _).add_measure ih
  exact hsum Finset.univ

/-- Every real-valued function on a measurable-singleton space belongs to `L²` of any finite
quadrature measure `quadratureMeasure G_quad w`. -/
theorem memLp_quadratureMeasure [MeasurableSingletonClass Ω] {M : ℕ}
    (G_quad : Fin M → Ω) (w : Fin M → ℝ) (g : Ω → ℝ) :
    MemLp g 2 (quadratureMeasure G_quad w) := by
  rw [memLp_two_iff_integrable_sq (aestronglyMeasurable_quadratureMeasure G_quad w g),
    quadratureMeasure_def, integrable_finsetSum_measure]
  intro j _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Bochner integral against `quadratureMeasure G_quad w` equals the finite weighted sum
`∑_j w_j g(G_quad j)` whenever the weights are nonnegative. -/
theorem integral_quadratureMeasure [MeasurableSingletonClass Ω] {M : ℕ}
    (G_quad : Fin M → Ω) (w : Fin M → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(quadratureMeasure G_quad w) = ∑ j : Fin M, w j * g (G_quad j) := by
  rw [quadratureMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nonneg j), smul_eq_mul]
  · intro j _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- First moment vector `expectVec` under `quadratureMeasure G_quad w` equals the finite weighted
quadrature sum `∑_j w_j f(G_quad j)`. -/
theorem expectVec_quadratureMeasure [MeasurableSingletonClass Ω] {M n : ℕ}
    (G_quad : Fin M → Ω) (w : Fin M → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j)
    (f : Ω → Fin n → ℝ) :
    expectVec (quadratureMeasure G_quad w) f = fun k ↦ ∑ j : Fin M, w j * f (G_quad j) k := by
  ext k
  rw [expectVec_apply, integral_quadratureMeasure G_quad w hw_nonneg]

/-- Raw second-moment matrix `secondMomentMatrix` under `quadratureMeasure G_quad w` equals the
finite weighted outer-product sum `∑_j w_j f(G_quad j) f(G_quad j)ᵀ`. -/
theorem secondMomentMatrix_quadratureMeasure [MeasurableSingletonClass Ω] {M n : ℕ}
    (G_quad : Fin M → Ω) (w : Fin M → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j)
    (f : Ω → Fin n → ℝ) :
    secondMomentMatrix (quadratureMeasure G_quad w) f =
      Matrix.of fun k l ↦ ∑ j : Fin M, w j * (f (G_quad j) k * f (G_quad j) l) := by
  ext k l
  rw [secondMomentMatrix_apply, Matrix.of_apply, integral_quadratureMeasure G_quad w hw_nonneg]

/-- Basis second-moment diagonal entry `basisGramDiag` under `quadratureMeasure G_quad w`. -/
theorem basisGramDiag_quadratureMeasure [MeasurableSingletonClass Ω] {M N : ℕ}
    (G_quad : Fin M → Ω) (w : Fin M → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j)
    (φ : Fin (N + 1) → Ω → ℝ) (i : Fin (N + 1)) :
    basisGramDiag (quadratureMeasure G_quad w) φ i =
      ∑ j : Fin M, w j * φ i (G_quad j) ^ 2 := by
  rw [basisGramDiag_def, integral_quadratureMeasure G_quad w hw_nonneg]

end QuadratureMeasure

end Papers.arxiv_2606_07912
