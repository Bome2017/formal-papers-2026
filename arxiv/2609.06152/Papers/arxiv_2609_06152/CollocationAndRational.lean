module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, "The Levin Method for the
   Summation of One-dimensional and Multidimensional Infinite Series", arXiv:2609.06152,
   https://arxiv.org/abs/2609.06152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2609_06152.SeriesFunctionalEq
public import Papers.arxiv_2609_06152.SmoothSolution1D
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Collocation Discretization, One-Dimensional Example, and Rational Approximations

This module formalizes the one-dimensional collocation discretization of the Levin functional
equation, the benchmark oscillatory Dirichlet-type series example, and the rational-function
structure of collocation approximations to power series, under standard Lean axioms.

## Main declarations

* `seriesCollocationApprox`, `seriesCollocationMatrix`, `seriesCollocationSystem`,
  `seriesCollocationSum`, `seriesCollocationSystem_iff_mulVec`,
  `seriesCollocationSystem_iff_eq_inv_mulVec`, `existsUnique_seriesCollocationSystem`:
  basis expansion, collocation matrix, linear system equivalence, and unique solvability.
* `summable_norm_exampleSeries`, `summable_exampleSeries`, `levinB_add_one_rpow_neg`,
  `levinPhaseRatio1D_linear`, `existsUnique_example_smooth_solution`: absolute convergence,
  transformed right-hand side, constant phase ratio, and exact connection between the smooth
  functional-equation solution and the infinite series `∑ (n + 1)^{-α} e^{i n θ}`.
* `monomialBasis`, `equidistantNodes`, `equidistantNodes_mem_Icc`, `equidistantNodes_zero`,
  `equidistantNodes_last`, `strictMono_equidistantNodes`,
  `neg_seriesCollocationApprox_monomialBasis_zero`, `exampleSeries_two_one_eq_polylog`:
  monomial basis, equidistant collocation points, and exact dilogarithm identity at `θ = 1`,
  `α = 2`.
* `powerSeriesTail`, `powerSeriesTail_diffeq`, `neg_powerSeriesTail_zero`,
  `powerSeries_functionalEq_at_nodes`, `tsum_powerSeries_eq_neg_u_zero`,
  `tendsto_sum_range_powerSeries_of_functionalEq`: power-series tail embedding and functional
  equation.
* `evalPhi`, `evalPhiT`, `collocationPencil`, `collocationMatrixZ`, `collocationDenomPoly`,
  `collocationAdjPoly`, `collocationNumerPoly`, `natDegree_collocationDenomPoly_le`,
  `natDegree_collocationAdjPoly_le`, `natDegree_collocationNumerPoly_le`,
  `collocationMatrixZ_inv_apply`, `neg_seriesCollocationApprox_eq_div_eval`,
  `exists_rational_collocationApprox`, `rational_collocation_nonvacuous_two`: linear-in-`z`
  matrix pencil, polynomial degree bounds, rational inverse entries, rational form of
  `S_n(z) = -u_n(0)`, and explicit `n = 2` verification.

## Source correspondence

Subsections 3.2 (`\label{uneq}`, `\label{DiffeqCol}`, lines 520--538), 3.3 (`\label{Sexample}`,
`\label{Diffeq5}`, lines 539--607), and 3.4 (`\label{Rational}`, `\label{sumfz}`,
`\label{Diffeq6}`, `\label{DiffeqColz}`, lines 608--655) of David Levin, `arXiv:2609.06152`.
-/

public section

namespace Papers.arxiv_2609_06152

open Set Filter Function Matrix
open Complex (exp I)
open scoped ContDiff Topology

/-! ### Collocation Solution of the One-Dimensional Functional Equation -/

/-- Finite basis expansion `u_n(x) = ∑_{k < n} a_k φ_k(x)` approximating the non-oscillatory
solution of the one-dimensional functional equation. -/
def seriesCollocationApprox {n : ℕ} (a : Fin n → ℂ) (φ : Fin n → ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k : Fin n, a k * φ k x

/-- Unapplied definitional equation for `seriesCollocationApprox`. -/
theorem seriesCollocationApprox_def {n : ℕ} (a : Fin n → ℂ) (φ : Fin n → ℝ → ℂ) :
    seriesCollocationApprox a φ = fun x : ℝ ↦ ∑ k : Fin n, a k * φ k x := by
  rfl

/-- Pointwise evaluation of `seriesCollocationApprox`. -/
@[simp, grind =]
theorem seriesCollocationApprox_apply {n : ℕ} (a : Fin n → ℂ) (φ : Fin n → ℝ → ℂ) (x : ℝ) :
    seriesCollocationApprox a φ x = ∑ k : Fin n, a k * φ k x := by
  rfl

/-- Collocation matrix with entries `φ_k(T(x_j)) r(x_j) - φ_k(x_j)` associated with basis
functions `φ`, phase-ratio function `r`, and collocation nodes `x`. -/
noncomputable def seriesCollocationMatrix {n : ℕ} (φ : Fin n → ℝ → ℂ) (r : ℝ → ℂ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ φ k (levinT (x j)) * r (x j) - φ k (x j)

/-- Unapplied definitional equation for `seriesCollocationMatrix`. -/
theorem seriesCollocationMatrix_def {n : ℕ} (φ : Fin n → ℝ → ℂ) (r : ℝ → ℂ) (x : Fin n → ℝ) :
    seriesCollocationMatrix φ r x =
      Matrix.of fun j k ↦ φ k (levinT (x j)) * r (x j) - φ k (x j) := by
  rfl

/-- Entrywise evaluation of `seriesCollocationMatrix`. -/
@[simp, grind =]
theorem seriesCollocationMatrix_apply {n : ℕ} (φ : Fin n → ℝ → ℂ) (r : ℝ → ℂ)
    (x : Fin n → ℝ) (j k : Fin n) :
    seriesCollocationMatrix φ r x j k = φ k (levinT (x j)) * r (x j) - φ k (x j) := by
  rfl

/-- Collocation condition imposing `u_n(T(x_j)) r(x_j) - u_n(x_j) = g(x_j)` at every node
`x_j`. -/
def seriesCollocationSystem {n : ℕ} (a : Fin n → ℂ) (φ : Fin n → ℝ → ℂ) (r g : ℝ → ℂ)
    (x : Fin n → ℝ) : Prop :=
  ∀ j : Fin n,
    seriesCollocationApprox a φ (levinT (x j)) * r (x j) - seriesCollocationApprox a φ (x j) =
      g (x j)

/-- Unfolding equivalence for `seriesCollocationSystem`. -/
@[simp, grind =]
theorem seriesCollocationSystem_iff {n : ℕ} (a : Fin n → ℂ) (φ : Fin n → ℝ → ℂ) (r g : ℝ → ℂ)
    (x : Fin n → ℝ) :
    seriesCollocationSystem a φ r g x ↔
      ∀ j : Fin n,
        seriesCollocationApprox a φ (levinT (x j)) * r (x j) -
          seriesCollocationApprox a φ (x j) = g (x j) := by
  rfl

/-- Equivalence between the pointwise collocation equations and the matrix-vector linear system
`seriesCollocationMatrix φ r x *ᵥ a = fun j ↦ g (x j)`. -/
theorem seriesCollocationSystem_iff_mulVec {n : ℕ} (a : Fin n → ℂ) (φ : Fin n → ℝ → ℂ)
    (r g : ℝ → ℂ) (x : Fin n → ℝ) :
    seriesCollocationSystem a φ r g x ↔
      seriesCollocationMatrix φ r x *ᵥ a = fun j ↦ g (x j) := by
  rw [seriesCollocationSystem_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [mulVec, dotProduct, seriesCollocationMatrix_apply, seriesCollocationApprox_apply,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Eq.congr ?_ rfl
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Collocation approximation `S_n = -u_n(0) e^{i q_0}` to the infinite series value. -/
noncomputable def seriesCollocationSum {n : ℕ} (a : Fin n → ℂ) (φ : Fin n → ℝ → ℂ)
    (q₀ : ℝ) : ℂ :=
  -seriesCollocationApprox a φ 0 * exp (I * (q₀ : ℂ))

/-- Unapplied definitional equation for `seriesCollocationSum`. -/
theorem seriesCollocationSum_def {n : ℕ} (a : Fin n → ℂ) (φ : Fin n → ℝ → ℂ) :
    seriesCollocationSum a φ =
      fun q₀ : ℝ ↦ -seriesCollocationApprox a φ 0 * exp (I * (q₀ : ℂ)) := by
  rfl

/-- Pointwise evaluation of `seriesCollocationSum`. -/
@[simp, grind =]
theorem seriesCollocationSum_apply {n : ℕ} (a : Fin n → ℂ) (φ : Fin n → ℝ → ℂ) (q₀ : ℝ) :
    seriesCollocationSum a φ q₀ = -seriesCollocationApprox a φ 0 * exp (I * (q₀ : ℂ)) := by
  rfl

/-- When the initial phase `q₀ = 0`, the collocation series approximation reduces to `-u_n(0)`. -/
theorem seriesCollocationSum_zero {n : ℕ} (a : Fin n → ℂ) (φ : Fin n → ℝ → ℂ) :
    seriesCollocationSum a φ 0 = -seriesCollocationApprox a φ 0 := by
  simp [seriesCollocationSum_apply]

/-- When `seriesCollocationMatrix φ r x` is nonsingular, `seriesCollocationSystem` is equivalent
to the explicit inverse formula `a = (seriesCollocationMatrix φ r x)⁻¹ *ᵥ (fun j ↦ g (x j))`. -/
theorem seriesCollocationSystem_iff_eq_inv_mulVec {n : ℕ} (a : Fin n → ℂ) (φ : Fin n → ℝ → ℂ)
    (r g : ℝ → ℂ) (x : Fin n → ℝ) (hdet : IsUnit (seriesCollocationMatrix φ r x).det) :
    seriesCollocationSystem a φ r g x ↔
      a = (seriesCollocationMatrix φ r x)⁻¹ *ᵥ fun j ↦ g (x j) := by
  rw [seriesCollocationSystem_iff_mulVec]
  let M := seriesCollocationMatrix φ r x
  let b : Fin n → ℂ := fun j ↦ g (x j)
  change M *ᵥ a = b ↔ a = M⁻¹ *ᵥ b
  constructor
  · intro h
    calc a = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ a := (one_mulVec a).symm
      _ = (M⁻¹ * M) *ᵥ a := by rw [nonsing_inv_mul M hdet]
      _ = M⁻¹ *ᵥ (M *ᵥ a) := (mulVec_mulVec a M⁻¹ M).symm
      _ = M⁻¹ *ᵥ b := by rw [h]
  · rintro rfl
    rw [mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec]

/-- Unique solvability of the collocation linear system whenever `seriesCollocationMatrix φ r x`
is nonsingular. -/
theorem existsUnique_seriesCollocationSystem {n : ℕ} (φ : Fin n → ℝ → ℂ) (r g : ℝ → ℂ)
    (x : Fin n → ℝ) (hdet : IsUnit (seriesCollocationMatrix φ r x).det) :
    ∃! a : Fin n → ℂ, seriesCollocationSystem a φ r g x := by
  refine ⟨(seriesCollocationMatrix φ r x)⁻¹ *ᵥ fun j ↦ g (x j), ?_, ?_⟩
  · dsimp only
    rw [seriesCollocationSystem_iff_eq_inv_mulVec _ _ _ _ _ hdet]
  · intro a ha
    rwa [seriesCollocationSystem_iff_eq_inv_mulVec _ _ _ _ _ hdet] at ha

/-! ### One-Dimensional Oscillatory Dirichlet-Type Example -/

/-- Absolute convergence of `∑_{n=0}^∞ (n + 1)^{-α} e^{i n θ}` for all `θ ∈ ℝ` and `α > 1`. -/
theorem summable_norm_exampleSeries (θ : ℝ) {α : ℝ} (hα : 1 < α) :
    Summable fun n : ℕ ↦
      ‖((((n : ℝ) + 1) ^ (-α) : ℝ) : ℂ) * exp (I * ((n : ℝ) * (θ : ℂ)))‖ := by
  have hp : Summable fun n : ℕ ↦ (n : ℝ) ^ (-α) :=
    Real.summable_nat_rpow.2 (by linarith)
  have hshift : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-α) :=
    (summable_nat_add_iff 1).2 hp
  refine hshift.congr fun n ↦ ?_
  have hpos : 0 ≤ ((n : ℝ) + 1) ^ (-α) := Real.rpow_nonneg (by positivity) (-α)
  have hexp : exp (I * ((n : ℝ) * (θ : ℂ))) = exp (I * ((((n : ℝ) * θ : ℝ)) : ℂ)) := by
    push_cast
    rfl
  rw [hexp, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hpos]
  push_cast
  rfl

/-- Convergence of the complex series `∑_{n=0}^∞ (n + 1)^{-α} e^{i n θ}` for `θ ∈ ℝ` and
`α > 1`. -/
theorem summable_exampleSeries (θ : ℝ) {α : ℝ} (hα : 1 < α) :
    Summable fun n : ℕ ↦
      ((((n : ℝ) + 1) ^ (-α) : ℝ) : ℂ) * exp (I * ((n : ℝ) * (θ : ℂ))) :=
  (summable_norm_exampleSeries θ hα).of_norm

/-- Explicit transformed right-hand side `(B(t) + 1)^{-α} = (1 - t)^α` on `[0, 1)`. -/
theorem levinB_add_one_rpow_neg {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (α : ℝ) :
    (levinB t + 1) ^ (-α) = (1 - t) ^ α := by
  have hpos : 0 < 1 - t := sub_pos.2 ht.2
  have hb : levinB t + 1 = (1 - t)⁻¹ := by
    rw [levinB_apply]
    field_simp [hpos.ne']
    ring
  rw [hb, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, neg_neg]

/-- For the linear phase `q(x) = x θ`, the phase ratio `levinPhaseRatio1D q` is identically
`exp(i θ)` on `[0, 1)`. -/
theorem levinPhaseRatio1D_linear (θ : ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    levinPhaseRatio1D (fun x : ℝ ↦ x * θ) t = exp (I * (θ : ℂ)) := by
  rw [levinPhaseRatio1D_apply, levinA_eq_levinB_add_one ht.2.ne]
  congr 1
  push_cast
  ring

/-- For integer `α ≥ 2` and `exp(i θ) ≠ 1`, the transformed equation
`u(1 / (2 - t)) e^{i θ} - u(t) = (1 - t)^α` on `[0, 1]` admits a unique smooth solution
`u ∈ C^∞([0, 1])` with `u(1) = 0`, and `-u(0)` equals `∑_{n=0}^∞ (n + 1)^{-α} e^{i n θ}`. -/
theorem existsUnique_example_smooth_solution (θ : ℝ) (hz : exp (I * (θ : ℂ)) ≠ 1)
    {α : ℕ} (hα : 2 ≤ α) :
    ∃ u : ℝ → ℂ,
      ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        u (levinT t) * exp (I * (θ : ℂ)) - u t = ((1 - t : ℝ) : ℂ) ^ α) ∧
      u 1 = 0 ∧
      (∑' n : ℕ, ((((n : ℝ) + 1) ^ (-(α : ℝ)) : ℝ) : ℂ) * exp (I * ((n : ℝ) * (θ : ℂ)))) =
        -u 0 ∧
      (∀ u' : ℝ → ℂ, ContinuousOn u' (Icc (0 : ℝ) 1) →
        (∀ t ∈ Ico (0 : ℝ) 1,
          u' (levinT t) * exp (I * (θ : ℂ)) - u' t = ((1 - t : ℝ) : ℂ) ^ α) →
        EqOn u' u (Icc (0 : ℝ) 1)) := by
  let g : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) ^ α
  have hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub contDiffOn_id)).pow α
  have hg1 : g 1 = 0 := by
    dsimp [g]
    simp [zero_pow (by omega : α ≠ 0)]
  obtain ⟨u, hu_smooth, hu_eq, hu_one, hu_series, hu_uniq⟩ :=
    thm_smooth_solution_unit_circle (Complex.norm_exp_I_mul_ofReal θ) hz hg hg1
  refine ⟨u, hu_smooth, ?_, hu_one, ?_, ?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [levinT_one, hu_one]
      simp [zero_pow (by omega : α ≠ 0)]
    · rw [mul_comm]
      exact hu_eq t ⟨ht.1, hlt⟩
  · have hα1 : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
    have hsum := summable_exampleSeries θ hα1
    have hterm : ∀ n : ℕ,
        ((((n : ℝ) + 1) ^ (-(α : ℝ)) : ℝ) : ℂ) * exp (I * ((n : ℝ) * (θ : ℂ))) =
          exp (I * (θ : ℂ)) ^ n * g (levinT^[n] 0) := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnode : 1 - levinT^[n] 0 = ((n : ℝ) + 1)⁻¹ := by
        rw [levinT_iterate_zero, levinNode_apply]
        field_simp [hn_pos.ne']
        ring
      have hrpow : ((n : ℝ) + 1) ^ (-(α : ℝ)) = (((n : ℝ) + 1)⁻¹) ^ α := by
        rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast, inv_pow]
      have hexp : exp (I * ((n : ℝ) * (θ : ℂ))) = exp (I * (θ : ℂ)) ^ n := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hexp]
      dsimp [g]
      rw [hnode, hrpow, mul_comm]
      push_cast
      rfl
    have hlim1 : Tendsto
        (fun N : ℕ ↦ -(∑ n ∈ Finset.range N, exp (I * (θ : ℂ)) ^ n * g (levinT^[n] 0)))
        atTop (𝓝 (u 0)) :=
      hu_series 0 ⟨le_rfl, zero_lt_one⟩
    have hlim2 : Tendsto
        (fun N : ℕ ↦ -(∑ n ∈ Finset.range N, exp (I * (θ : ℂ)) ^ n * g (levinT^[n] 0)))
        atTop
        (𝓝 (-(∑' n : ℕ,
          ((((n : ℝ) + 1) ^ (-(α : ℝ)) : ℝ) : ℂ) * exp (I * ((n : ℝ) * (θ : ℂ)))))) := by
      refine hsum.hasSum.tendsto_sum_nat.neg.congr fun N ↦ ?_
      congr 1
      exact Finset.sum_congr rfl fun n _ ↦ hterm n
    have heq := tendsto_nhds_unique hlim2 hlim1
    linear_combination -heq
  · intro u' hu'_cont hu'_eq
    refine hu_uniq u' hu'_cont fun t ht ↦ ?_
    rw [mul_comm]
    exact hu'_eq t ht

/-- Monomial basis functions `φ_k(x) = x^k` for `k : Fin n`. -/
def monomialBasis {n : ℕ} (k : Fin n) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (k : ℕ)

/-- Unapplied definitional equation for `monomialBasis`. -/
theorem monomialBasis_def {n : ℕ} (k : Fin n) :
    monomialBasis k = fun x : ℝ ↦ (x : ℂ) ^ (k : ℕ) := by
  rfl

/-- Pointwise evaluation of `monomialBasis`. -/
@[simp, grind =]
theorem monomialBasis_apply {n : ℕ} (k : Fin n) (x : ℝ) :
    monomialBasis k x = (x : ℂ) ^ (k : ℕ) := by
  rfl

/-- Equidistant collocation nodes `x_k = k / (n - 1)` on `[0, 1]` for `k : Fin n`. -/
noncomputable def equidistantNodes (n : ℕ) (k : Fin n) : ℝ :=
  (k : ℝ) / ((n : ℝ) - 1)

/-- Unapplied definitional equation for `equidistantNodes`. -/
theorem equidistantNodes_def (n : ℕ) :
    equidistantNodes n = fun k : Fin n ↦ (k : ℝ) / ((n : ℝ) - 1) := by
  rfl

/-- Pointwise evaluation of `equidistantNodes`. -/
@[simp, grind =]
theorem equidistantNodes_apply (n : ℕ) (k : Fin n) :
    equidistantNodes n k = (k : ℝ) / ((n : ℝ) - 1) := by
  rfl

/-- For `n ≥ 2`, every equidistant node `equidistantNodes n k` belongs to `[0, 1]`. -/
theorem equidistantNodes_mem_Icc {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    equidistantNodes n k ∈ Icc (0 : ℝ) 1 := by
  have hden : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hk_le : (k : ℝ) ≤ (n : ℝ) - 1 := by
    have : (k : ℕ) + 1 ≤ n := k.isLt
    have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  rw [equidistantNodes_apply]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).2 hk_le⟩

/-- The initial equidistant collocation node is `0`. -/
theorem equidistantNodes_zero {n : ℕ} (hn : 0 < n) :
    equidistantNodes n ⟨0, hn⟩ = 0 := by
  simp [equidistantNodes_apply]

/-- For `n ≥ 2`, the final equidistant collocation node is `1`. -/
theorem equidistantNodes_last {n : ℕ} (hn : 2 ≤ n) :
    equidistantNodes n ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1 := by
  have hden : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [equidistantNodes_apply]
  simp only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  exact div_self hden

/-- For `n ≥ 2`, `equidistantNodes n` is strictly increasing. -/
theorem strictMono_equidistantNodes {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (equidistantNodes n) := by
  intro j k hjk
  have hden : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [equidistantNodes_apply, equidistantNodes_apply]
  exact div_lt_div_of_pos_right (by exact_mod_cast hjk) hden

/-- At `x = 0`, the monomial collocation expansion evaluates to the constant coefficient `a_0`. -/
theorem seriesCollocationApprox_monomialBasis_zero {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) :
    seriesCollocationApprox a monomialBasis 0 = a ⟨0, hn⟩ := by
  rw [seriesCollocationApprox_apply, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [monomialBasis_apply]
  · intro k _ hk
    have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [monomialBasis_apply, zero_pow hk0]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Negated evaluation `-u_n(0) = -a_0` for the monomial basis. -/
theorem neg_seriesCollocationApprox_monomialBasis_zero {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) :
    -seriesCollocationApprox a monomialBasis 0 = -a ⟨0, hn⟩ := by
  rw [seriesCollocationApprox_monomialBasis_zero a hn]

/-- Collocation sum `S_n = -a_0` for the monomial basis when `q₀ = 0`. -/
theorem seriesCollocationSum_monomialBasis_zero {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) :
    seriesCollocationSum a monomialBasis 0 = -a ⟨0, hn⟩ := by
  rw [seriesCollocationSum_zero, neg_seriesCollocationApprox_monomialBasis_zero a hn]

/-- Exact dilogarithm identity `∑_{n=0}^∞ e^{i n θ} / (n + 1)^2 = e^{-i θ} Li_2(e^{i θ})` for
all `θ ∈ ℝ`. -/
theorem exampleSeries_two_eq_polylog (θ : ℝ) :
    (∑' n : ℕ, exp (I * ((n : ℝ) * (θ : ℂ))) / ((n + 1 : ℂ) ^ 2)) =
      exp (-I * (θ : ℂ)) * TauCeti.Polylog.polylog 2 (exp (I * (θ : ℂ))) := by
  have hz : ‖exp (I * (θ : ℂ))‖ ≤ 1 := (Complex.norm_exp_I_mul_ofReal θ).le
  have hli := (TauCeti.Polylog.hasSum_polylog_two hz).mul_left (exp (-I * (θ : ℂ)))
  refine HasSum.tsum_eq (hli.congr_fun fun n ↦ ?_)
  rw [pow_succ' (exp (I * (θ : ℂ))) n, ← mul_div_assoc,
    ← mul_assoc (exp (-I * (θ : ℂ))), ← Complex.exp_add]
  have hcancel : -I * (θ : ℂ) + I * (θ : ℂ) = 0 := by ring
  rw [hcancel, Complex.exp_zero, one_mul, ← Complex.exp_nat_mul]
  exact congrArg (· / ((n + 1 : ℂ) ^ 2)) (congrArg exp (by push_cast; ring))

/-- Benchmark example value `∑_{n=0}^∞ e^{i n} / (n + 1)^2 = e^{-i} Li_2(e^i)` at `θ = 1`,
`α = 2`. -/
theorem exampleSeries_two_one_eq_polylog :
    (∑' n : ℕ, exp (I * (n : ℂ)) / ((n + 1 : ℂ) ^ 2)) =
      exp (-I) * TauCeti.Polylog.polylog 2 (exp I) := by
  simpa using exampleSeries_two_eq_polylog 1

/-- Real-power form of the benchmark example identity
`∑_{n=0}^∞ (n + 1)^{-2} e^{i n} = e^{-i} Li_2(e^i)`. -/
theorem exampleSeries_rpow_two_one_eq_polylog :
    (∑' n : ℕ, ((((n : ℝ) + 1) ^ (-(2 : ℝ)) : ℝ) : ℂ) * exp (I * (n : ℂ))) =
      exp (-I) * TauCeti.Polylog.polylog 2 (exp I) := by
  rw [← exampleSeries_two_one_eq_polylog]
  refine tsum_congr fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.rpow_neg hn_pos.le, Real.rpow_two, div_eq_inv_mul]
  push_cast
  rfl

/-! ### Power-Series Functional Equation -/

/-- Power-series tail sequence `p(n) = -∑_{k=0}^∞ f(n + k) z^k` associated with
`S(z) = ∑_{n=0}^∞ f(n) z^n`. -/
noncomputable def powerSeriesTail (f : ℝ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  -∑' k : ℕ, f ((n : ℝ) + k) * z ^ k

/-- Unapplied definitional equation for `powerSeriesTail`. -/
theorem powerSeriesTail_def (f : ℝ → ℂ) (z : ℂ) :
    powerSeriesTail f z = fun n : ℕ ↦ -∑' k : ℕ, f ((n : ℝ) + k) * z ^ k := by
  rfl

/-- Pointwise evaluation of `powerSeriesTail`. -/
@[simp, grind =]
theorem powerSeriesTail_apply (f : ℝ → ℂ) (z : ℂ) (n : ℕ) :
    powerSeriesTail f z n = -∑' k : ℕ, f ((n : ℝ) + k) * z ^ k := by
  rfl

/-- Shifted summability of `k ↦ f(n + k) z^k` for every `n : ℕ` whenever `∑ f(m) z^m` is
summable. -/
theorem summable_powerSeriesTail_term {f : ℝ → ℂ} {z : ℂ}
    (hs : Summable fun m : ℕ ↦ f m * z ^ m) (n : ℕ) :
    Summable fun k : ℕ ↦ f ((n : ℝ) + k) * z ^ k := by
  rcases eq_or_ne z 0 with rfl | hz
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [zero_pow hk0]
  · have hshift : Summable fun k : ℕ ↦ f ((k + n : ℕ) : ℝ) * z ^ (k + n) :=
      (summable_nat_add_iff n).2 hs
    have hzn : z ^ n ≠ 0 := pow_ne_zero n hz
    refine (hshift.mul_left (z ^ n)⁻¹).congr fun k ↦ ?_
    rw [pow_add, Nat.cast_add, add_comm (k : ℝ) (n : ℝ)]
    field_simp [hzn]

/-- Discrete power-series difference equation `z * p(n + 1) - p(n) = f(n)`. -/
theorem powerSeriesTail_diffeq {f : ℝ → ℂ} {z : ℂ}
    (hs : Summable fun m : ℕ ↦ f m * z ^ m) (n : ℕ) :
    z * powerSeriesTail f z (n + 1) - powerSeriesTail f z n = f n := by
  have hn := summable_powerSeriesTail_term hs n
  rw [powerSeriesTail_apply, powerSeriesTail_apply, mul_neg, ← tsum_mul_left, hn.tsum_eq_zero_add]
  have hshift :
      (∑' k : ℕ, z * (f (((n + 1 : ℕ) : ℝ) + k) * z ^ k)) =
        ∑' k : ℕ, f ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) * z ^ (k + 1) := by
    refine tsum_congr fun k ↦ ?_
    have harg : (((n + 1 : ℕ) : ℝ) + (k : ℝ)) = (n : ℝ) + ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [harg, pow_succ']
    ring
  rw [hshift]
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_one]
  ring

/-- Recovery of the power-series sum `S(z) = -p(0) = ∑_{n=0}^∞ f(n) z^n` for a summable
series. -/
theorem neg_powerSeriesTail_zero {f : ℝ → ℂ} {z : ℂ}
    (hs : Summable fun n : ℕ ↦ f n * z ^ n) :
    -powerSeriesTail f z 0 = ∑' n : ℕ, f n * z ^ n := by
  rw [powerSeriesTail_apply, neg_neg]
  exact (hs.hasSum.congr_fun fun n ↦ by simp).tsum_eq

/-- Decay of the weighted tail `p(n) z^n → 0` as `n → ∞` when `∑ f(m) z^m` is summable. -/
theorem tendsto_powerSeriesTail_mul_pow_zero {f : ℝ → ℂ} {z : ℂ}
    (hs : Summable fun m : ℕ ↦ f m * z ^ m) :
    Tendsto (fun n : ℕ ↦ powerSeriesTail f z n * z ^ n) atTop (𝓝 0) := by
  rcases eq_or_ne z 0 with rfl | hz
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    simp [zero_pow hn0]
  · have hrem : Tendsto (fun n : ℕ ↦ -(∑' k : ℕ, f ((k + n : ℕ) : ℝ) * z ^ (k + n)))
        atTop (𝓝 0) := by
      simpa using (tendsto_sum_nat_add fun m : ℕ ↦ f m * z ^ m).neg
    refine hrem.congr fun n ↦ ?_
    rw [powerSeriesTail_apply, neg_mul, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [pow_add, Nat.cast_add, add_comm (k : ℝ) (n : ℝ)]
    ring

/-- Any function `u : ℝ → ℂ` interpolating `powerSeriesTail f z` at the nodes `levinNode n`
satisfies `u(T(t_n)) z - u(t_n) = f(B(t_n))`. -/
theorem powerSeries_functionalEq_at_nodes {f : ℝ → ℂ} {z : ℂ} {u : ℝ → ℂ}
    (hs : Summable fun m : ℕ ↦ f m * z ^ m)
    (hu : ∀ n : ℕ, u (levinNode n) = powerSeriesTail f z n) (n : ℕ) :
    u (levinT (levinNode n)) * z - u (levinNode n) = f (levinB (levinNode n)) := by
  rw [← levinNode_succ, hu (n + 1), hu n, levinB_levinNode, mul_comm]
  exact powerSeriesTail_diffeq hs n

/-- If `u : ℝ → ℂ` interpolates `powerSeriesTail f z` at `levinNode n`, then `-u(0)` equals the
summable power series `∑_{n=0}^∞ f(n) z^n`. -/
theorem tsum_powerSeries_eq_neg_u_zero {f : ℝ → ℂ} {z : ℂ} {u : ℝ → ℂ}
    (hs : Summable fun n : ℕ ↦ f n * z ^ n)
    (hu : ∀ n : ℕ, u (levinNode n) = powerSeriesTail f z n) :
    (∑' n : ℕ, f n * z ^ n) = -u 0 := by
  have hu0 : u 0 = powerSeriesTail f z 0 := by
    simpa only [levinNode_zero] using hu 0
  rw [hu0, neg_powerSeriesTail_zero hs]

/-- Converse convergence of partial sums: if `u(T(t)) z - u(t) = f(B(t))` on `[0, 1)` and
`u(t_n) z^n → 0`, then `∑_{n < N} f(n) z^n` converges to `-u(0)`. -/
theorem tendsto_sum_range_powerSeries_of_functionalEq {f : ℝ → ℂ} {z : ℂ} {u : ℝ → ℂ}
    (hu_eq : ∀ t ∈ Ico (0 : ℝ) 1, u (levinT t) * z - u t = f (levinB t))
    (hu_lim : Tendsto (fun n : ℕ ↦ u (levinNode n) * z ^ n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n * z ^ n) atTop (𝓝 (-u 0)) := by
  have hstep : ∀ n : ℕ,
      f n * z ^ n = u (levinNode (n + 1)) * z ^ (n + 1) - u (levinNode n) * z ^ n := by
    intro n
    have hn := hu_eq (levinNode n) (levinNode_mem_Ico n)
    rw [← levinNode_succ, levinB_levinNode] at hn
    linear_combination -z ^ n * hn
  have hsum : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, f n * z ^ n) = u (levinNode N) * z ^ N - u 0 := by
    intro N
    rw [Finset.sum_congr rfl fun n _ ↦ hstep n,
      Finset.sum_range_sub (fun n : ℕ ↦ u (levinNode n) * z ^ n) N, levinNode_zero, pow_zero,
      mul_one]
  have hlim := hu_lim.sub (tendsto_const_nhds (x := u 0))
  rw [zero_sub] at hlim
  exact hlim.congr fun N ↦ (hsum N).symm

/-! ### Linear-in-`z` Collocation Matrix Pencil and Rational Approximations -/

/-- Basis evaluation matrix `(Φ)_{j, k} = φ_k(x_j)`. -/
def evalPhi {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ φ k (x j)

/-- Unapplied definitional equation for `evalPhi`. -/
theorem evalPhi_def {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) :
    evalPhi φ x = Matrix.of fun j k ↦ φ k (x j) := by
  rfl

/-- Entrywise evaluation of `evalPhi`. -/
@[simp, grind =]
theorem evalPhi_apply {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (j k : Fin n) :
    evalPhi φ x j k = φ k (x j) := by
  rfl

/-- Shifted basis evaluation matrix `(Φ_T)_{j, k} = φ_k(T(x_j))`. -/
noncomputable def evalPhiT {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ φ k (levinT (x j))

/-- Unapplied definitional equation for `evalPhiT`. -/
theorem evalPhiT_def {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) :
    evalPhiT φ x = Matrix.of fun j k ↦ φ k (levinT (x j)) := by
  rfl

/-- Entrywise evaluation of `evalPhiT`. -/
@[simp, grind =]
theorem evalPhiT_apply {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (j k : Fin n) :
    evalPhiT φ x j k = φ k (levinT (x j)) := by
  rfl

/-- Polynomial matrix pencil `X • Φ_T - Φ` over `ℂ[X]` whose evaluation at `z : ℂ` is the
power-series collocation system matrix `A(z)`. -/
noncomputable def collocationPencil {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
  (Polynomial.X : Polynomial ℂ) • (evalPhiT φ x).map Polynomial.C -
    (evalPhi φ x).map Polynomial.C

/-- Unapplied definitional equation for `collocationPencil`. -/
theorem collocationPencil_def {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) :
    collocationPencil φ x =
      (Polynomial.X : Polynomial ℂ) • (evalPhiT φ x).map Polynomial.C -
        (evalPhi φ x).map Polynomial.C := by
  rfl

/-- Entrywise evaluation of `collocationPencil`. -/
@[simp, grind =]
theorem collocationPencil_apply {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (j k : Fin n) :
    collocationPencil φ x j k =
      Polynomial.X * Polynomial.C (φ k (levinT (x j))) - Polynomial.C (φ k (x j)) := by
  rw [collocationPencil_def]
  simp

/-- Power-series collocation matrix `A(z) = z • Φ_T - Φ` evaluated at `z ∈ ℂ`. -/
noncomputable def collocationMatrixZ {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  z • evalPhiT φ x - evalPhi φ x

/-- Unapplied definitional equation for `collocationMatrixZ`. -/
theorem collocationMatrixZ_def {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (z : ℂ) :
    collocationMatrixZ φ x z = z • evalPhiT φ x - evalPhi φ x := by
  rfl

/-- Entrywise evaluation of `collocationMatrixZ`. -/
@[simp, grind =]
theorem collocationMatrixZ_apply {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (z : ℂ)
    (j k : Fin n) :
    collocationMatrixZ φ x z j k = z * φ k (levinT (x j)) - φ k (x j) := by
  rw [collocationMatrixZ_def]
  simp

/-- Identification of `collocationMatrixZ φ x z` with `seriesCollocationMatrix` at constant
ratio `r ≡ z`. -/
theorem collocationMatrixZ_eq_seriesCollocationMatrix {n : ℕ} (φ : Fin n → ℝ → ℂ)
    (x : Fin n → ℝ) (z : ℂ) :
    collocationMatrixZ φ x z = seriesCollocationMatrix φ (fun _ ↦ z) x := by
  ext j k
  simp
  ring

/-- Entrywise evaluation of `collocationPencil φ x` via `Polynomial.eval z` yields
`collocationMatrixZ φ x z`. -/
theorem map_eval_collocationPencil {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (z : ℂ) :
    (collocationPencil φ x).map (Polynomial.eval z) = collocationMatrixZ φ x z := by
  ext j k
  simp
  ring

/-- Evaluating `collocationPencil φ x` entrywise via `Polynomial.evalRingHom z` yields
`collocationMatrixZ φ x z`. -/
theorem map_evalRingHom_collocationPencil {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (z : ℂ) :
    (collocationPencil φ x).map (Polynomial.evalRingHom z) = collocationMatrixZ φ x z := by
  ext j k
  simp
  ring

/-- Matrix-vector characterization of the power-series collocation system
`u_n(T(x_j)) z - u_n(x_j) = g(x_j)`. -/
theorem seriesCollocationSystem_const_iff_mulVec {n : ℕ} (a : Fin n → ℂ) (φ : Fin n → ℝ → ℂ)
    (g : ℝ → ℂ) (x : Fin n → ℝ) (z : ℂ) :
    seriesCollocationSystem a φ (fun _ ↦ z) g x ↔
      collocationMatrixZ φ x z *ᵥ a = fun j ↦ g (x j) := by
  rw [collocationMatrixZ_eq_seriesCollocationMatrix, seriesCollocationSystem_iff_mulVec]

/-- Denominator polynomial `D(X) = det(collocationPencil φ x)` of the rational collocation
approximation. -/
noncomputable def collocationDenomPoly {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) :
    Polynomial ℂ :=
  (collocationPencil φ x).det

/-- Definitional equation for `collocationDenomPoly`. -/
theorem collocationDenomPoly_def {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) :
    collocationDenomPoly φ x = (collocationPencil φ x).det := by
  rfl

/-- Adjugate entry polynomials `p_{i, j}(X) = adjugate(collocationPencil φ x)_{i, j}` giving the
numerators of `(A(z)⁻¹)_{i, j} = p_{i, j}(z) / D(z)`. -/
noncomputable def collocationAdjPoly {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ)
    (i j : Fin n) : Polynomial ℂ :=
  (collocationPencil φ x).adjugate i j

/-- Unapplied definitional equation for `collocationAdjPoly`. -/
theorem collocationAdjPoly_def {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) :
    collocationAdjPoly φ x = fun i j : Fin n ↦ (collocationPencil φ x).adjugate i j := by
  rfl

/-- Entrywise evaluation of `collocationAdjPoly`. -/
@[simp, grind =]
theorem collocationAdjPoly_apply {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (i j : Fin n) :
    collocationAdjPoly φ x i j = (collocationPencil φ x).adjugate i j := by
  rfl

/-- Numerator polynomial `N(X) = -∑_{i, j} φ_i(0) p_{i, j}(X) g(x_j)` for the rational
approximation `S_n(z) = -u_n(0) = N(z) / D(z)`. -/
noncomputable def collocationNumerPoly {n : ℕ} (φ : Fin n → ℝ → ℂ) (g : ℝ → ℂ)
    (x : Fin n → ℝ) : Polynomial ℂ :=
  -∑ i : Fin n, ∑ j : Fin n,
    Polynomial.C (φ i 0) * collocationAdjPoly φ x i j * Polynomial.C (g (x j))

/-- Definitional equation for `collocationNumerPoly`. -/
theorem collocationNumerPoly_def {n : ℕ} (φ : Fin n → ℝ → ℂ) (g : ℝ → ℂ) (x : Fin n → ℝ) :
    collocationNumerPoly φ g x =
      -∑ i : Fin n, ∑ j : Fin n,
        Polynomial.C (φ i 0) * collocationAdjPoly φ x i j * Polynomial.C (g (x j)) := by
  rfl

/-- Evaluation of `collocationDenomPoly φ x` at `z` equals `det(collocationMatrixZ φ x z)`. -/
theorem eval_collocationDenomPoly {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (z : ℂ) :
    (collocationDenomPoly φ x).eval z = (collocationMatrixZ φ x z).det := by
  rw [collocationDenomPoly_def]
  have hmap := RingHom.map_det (Polynomial.evalRingHom z) (collocationPencil φ x)
  simpa only [Polynomial.coe_evalRingHom, RingHom.mapMatrix_apply,
    map_eval_collocationPencil] using hmap

/-- Nonsingularity of `collocationMatrixZ φ x z` is equivalent to `D(z) ≠ 0`. -/
theorem isUnit_det_collocationMatrixZ_iff {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (z : ℂ) :
    IsUnit (collocationMatrixZ φ x z).det ↔ (collocationDenomPoly φ x).eval z ≠ 0 := by
  rw [eval_collocationDenomPoly, isUnit_iff_ne_zero]

/-- Evaluation of `collocationAdjPoly φ x i j` at `z` equals the `(i, j)`-entry of the adjugate
of `collocationMatrixZ φ x z`. -/
theorem eval_collocationAdjPoly {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (z : ℂ)
    (i j : Fin n) :
    (collocationAdjPoly φ x i j).eval z = (collocationMatrixZ φ x z).adjugate i j := by
  rw [collocationAdjPoly_apply]
  have hmap :=
    congrArg (fun M ↦ M i j)
      (RingHom.map_adjugate (Polynomial.evalRingHom z) (collocationPencil φ x))
  simpa only [RingHom.mapMatrix_apply, map_apply, Polynomial.coe_evalRingHom,
    map_eval_collocationPencil] using hmap

private theorem natDegree_collocationPencil_entry_le {n : ℕ} (φ : Fin n → ℝ → ℂ)
    (x : Fin n → ℝ) (j k : Fin n) :
    (collocationPencil φ x j k).natDegree ≤ 1 := by
  rw [collocationPencil_apply]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    simp
  · simp

private theorem natDegree_sum_le_of_forall_le {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℂ) (d : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)

/-- The denominator polynomial `D(z) = det(A(z))` has degree at most `n`. -/
theorem natDegree_collocationDenomPoly_le {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) :
    (collocationDenomPoly φ x).natDegree ≤ n := by
  rw [collocationDenomPoly_def]
  have h := Matrix.natDegree_det_le_of_natDegree_le (collocationPencil φ x) (fun _ ↦ 1)
    (natDegree_collocationPencil_entry_le φ x)
  simpa using h

/-- Every adjugate polynomial entry `p_{i, j}(z)` has degree at most `n - 1`. -/
theorem natDegree_collocationAdjPoly_le {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ)
    (i j : Fin n) :
    (collocationAdjPoly φ x i j).natDegree ≤ n - 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [collocationAdjPoly_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hsign : ((-1 : Polynomial ℂ) ^ ((j : ℕ) + (i : ℕ))) =
        Polynomial.C ((-1 : ℂ) ^ ((j : ℕ) + (i : ℕ))) := by
      simp
    rw [hsign]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add, Nat.succ_sub_one]
    have hsub := Matrix.natDegree_det_le_of_natDegree_le
      ((collocationPencil φ x).submatrix j.succAbove i.succAbove) (fun _ ↦ 1)
      (fun r c ↦ natDegree_collocationPencil_entry_le φ x (j.succAbove r) (i.succAbove c))
    simpa using hsub

/-- The rational-approximation numerator polynomial `N(z)` has degree at most `n - 1`. -/
theorem natDegree_collocationNumerPoly_le {n : ℕ} (φ : Fin n → ℝ → ℂ) (g : ℝ → ℂ)
    (x : Fin n → ℝ) :
    (collocationNumerPoly φ g x).natDegree ≤ n - 1 := by
  rw [collocationNumerPoly_def, Polynomial.natDegree_neg]
  refine natDegree_sum_le_of_forall_le Finset.univ _ (n - 1) fun i _ ↦ ?_
  refine natDegree_sum_le_of_forall_le Finset.univ _ (n - 1) fun j _ ↦ ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, add_zero]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact natDegree_collocationAdjPoly_le φ x i j

/-- Rational-entry formula `(A(z)⁻¹)_{i, j} = p_{i, j}(z) / D(z)` whenever `A(z)` is
nonsingular. -/
theorem collocationMatrixZ_inv_apply {n : ℕ} (φ : Fin n → ℝ → ℂ) (x : Fin n → ℝ) (z : ℂ)
    (hdet : IsUnit (collocationMatrixZ φ x z).det) (i j : Fin n) :
    (collocationMatrixZ φ x z)⁻¹ i j =
      (collocationAdjPoly φ x i j).eval z / (collocationDenomPoly φ x).eval z := by
  let M := collocationMatrixZ φ x z
  have hdet_ne : M.det ≠ 0 := isUnit_iff_ne_zero.1 hdet
  have hadj_mat : M.adjugate = M.det • M⁻¹ := by
    calc M.adjugate = (1 : Matrix (Fin n) (Fin n) ℂ) * M.adjugate := (Matrix.one_mul _).symm
      _ = (M⁻¹ * M) * M.adjugate := by rw [nonsing_inv_mul M hdet]
      _ = M⁻¹ * (M * M.adjugate) := Matrix.mul_assoc _ _ _
      _ = M⁻¹ * (M.det • (1 : Matrix (Fin n) (Fin n) ℂ)) := by rw [Matrix.mul_adjugate]
      _ = M.det • M⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hadj_ij : M.adjugate i j = M.det * M⁻¹ i j := by
    simpa [smul_eq_mul] using congrArg (fun A ↦ A i j) hadj_mat
  rw [eval_collocationAdjPoly, eval_collocationDenomPoly]
  change M⁻¹ i j = M.adjugate i j / M.det
  rw [hadj_ij, mul_div_cancel_left₀ _ hdet_ne]

/-- Whenever `collocationMatrixZ φ x z` is nonsingular and `a` solves the power-series
collocation system, the series approximation `S_n(z) = -u_n(0)` equals the rational function
`N(z) / D(z)`. -/
theorem neg_seriesCollocationApprox_eq_div_eval {n : ℕ} {a : Fin n → ℂ}
    (φ : Fin n → ℝ → ℂ) (g : ℝ → ℂ) (x : Fin n → ℝ) (z : ℂ)
    (hdet : IsUnit (collocationMatrixZ φ x z).det)
    (ha : seriesCollocationSystem a φ (fun _ ↦ z) g x) :
    -seriesCollocationApprox a φ 0 =
      (collocationNumerPoly φ g x).eval z / (collocationDenomPoly φ x).eval z := by
  have hdet_mat : IsUnit (seriesCollocationMatrix φ (fun _ ↦ z) x).det := by
    rwa [← collocationMatrixZ_eq_seriesCollocationMatrix]
  have ha_eq : a = (collocationMatrixZ φ x z)⁻¹ *ᵥ fun j ↦ g (x j) := by
    rw [collocationMatrixZ_eq_seriesCollocationMatrix]
    exact (seriesCollocationSystem_iff_eq_inv_mulVec a φ (fun _ ↦ z) g x hdet_mat).1 ha
  rw [ha_eq, seriesCollocationApprox_apply, collocationNumerPoly_def, Polynomial.eval_neg,
    neg_div]
  congr 1
  rw [← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom z), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum (Polynomial.evalRingHom z), Finset.sum_div]
  simp only [Polynomial.coe_evalRingHom, mulVec, dotProduct,
    collocationMatrixZ_inv_apply φ x z hdet, Finset.sum_mul,
    Polynomial.eval_mul, Polynomial.eval_C]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Direct rational formula `-u_n(0) = N(z) / D(z)` evaluated on the explicit inverse vector
`a = A(z)⁻¹ *ᵥ (fun j ↦ g (x j))`. -/
theorem neg_seriesCollocationApprox_inv_mulVec_eq_div_eval {n : ℕ}
    (φ : Fin n → ℝ → ℂ) (g : ℝ → ℂ) (x : Fin n → ℝ) (z : ℂ)
    (hdet : IsUnit (collocationMatrixZ φ x z).det) :
    -seriesCollocationApprox ((collocationMatrixZ φ x z)⁻¹ *ᵥ fun j ↦ g (x j)) φ 0 =
      (collocationNumerPoly φ g x).eval z / (collocationDenomPoly φ x).eval z := by
  refine neg_seriesCollocationApprox_eq_div_eval φ g x z hdet ?_
  rw [seriesCollocationSystem_const_iff_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ hdet, one_mulVec]

/-- Complete rational-approximation theorem for `S_n(z) = -u_n(0)`: there exist polynomials
`N, D ∈ ℂ[X]` independent of `z` with `deg N ≤ n - 1` and `deg D ≤ n` such that whenever
`A(z)` is nonsingular, `D(z) ≠ 0` and the unique collocation solution satisfies
`-u_n(0) = N(z) / D(z)`. -/
theorem exists_rational_collocationApprox {n : ℕ} (φ : Fin n → ℝ → ℂ) (g : ℝ → ℂ)
    (x : Fin n → ℝ) :
    ∃ N D : Polynomial ℂ,
      N.natDegree ≤ n - 1 ∧
      D.natDegree ≤ n ∧
      ∀ z : ℂ, IsUnit (collocationMatrixZ φ x z).det →
        D.eval z ≠ 0 ∧
        ∀ a : Fin n → ℂ, seriesCollocationSystem a φ (fun _ ↦ z) g x →
          -seriesCollocationApprox a φ 0 = N.eval z / D.eval z :=
  ⟨collocationNumerPoly φ g x, collocationDenomPoly φ x,
    natDegree_collocationNumerPoly_le φ g x,
    natDegree_collocationDenomPoly_le φ x,
    fun z hdet ↦
      ⟨(isUnit_det_collocationMatrixZ_iff φ x z).1 hdet,
        fun _ ha ↦ neg_seriesCollocationApprox_eq_div_eval φ g x z hdet ha⟩⟩

/-- Concrete `n = 2` non-vacuity and explicit Padé-type verification for `monomialBasis`,
`equidistantNodes 2`, and `g(t) = 1 - t`: for all `z ∉ {1, 2}`, `A(z)` is nonsingular with
`D(z) = (z - 1)(z / 2 - 1) ≠ 0` and `-u_2(0) = N(z) / D(z) = 2 / (2 - z)`. -/
theorem rational_collocation_nonvacuous_two {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ 2) :
    (collocationDenomPoly monomialBasis (equidistantNodes 2)).eval z =
      (z - 1) * (z / 2 - 1) ∧
    IsUnit (collocationMatrixZ monomialBasis (equidistantNodes 2) z).det ∧
    (collocationNumerPoly monomialBasis (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ))
        (equidistantNodes 2)).eval z /
      (collocationDenomPoly monomialBasis (equidistantNodes 2)).eval z = 2 / (2 - z) := by
  have hx0 : equidistantNodes 2 (0 : Fin 2) = 0 := equidistantNodes_zero (by omega)
  have hx1 : equidistantNodes 2 (1 : Fin 2) = 1 := equidistantNodes_last (by omega)
  have hT0 : levinT 0 = 1 / 2 := by rw [levinT_apply]; norm_num
  have hdet_val :
      (collocationMatrixZ monomialBasis (equidistantNodes 2) z).det =
        (z - 1) * (z / 2 - 1) := by
    rw [Matrix.det_fin_two]
    simp only [collocationMatrixZ_apply, hx0, hx1, hT0, levinT_one, monomialBasis_apply,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    push_cast
    ring
  have hD_val :
      (collocationDenomPoly monomialBasis (equidistantNodes 2)).eval z =
        (z - 1) * (z / 2 - 1) := by
    rw [eval_collocationDenomPoly, hdet_val]
  have hdet_ne : (collocationMatrixZ monomialBasis (equidistantNodes 2) z).det ≠ 0 := by
    rw [hdet_val]
    refine mul_ne_zero (sub_ne_zero.2 hz1) ?_
    intro h
    apply hz2
    linear_combination 2 * h
  have hunit : IsUnit (collocationMatrixZ monomialBasis (equidistantNodes 2) z).det :=
    isUnit_iff_ne_zero.2 hdet_ne
  let a : Fin 2 → ℂ := ![2 / (z - 2), -(2 / (z - 2))]
  have hsys :
      seriesCollocationSystem a monomialBasis (fun _ ↦ z)
        (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) (equidistantNodes 2) := by
    rw [seriesCollocationSystem_iff, Fin.forall_fin_two]
    simp only [seriesCollocationApprox_apply, Fin.sum_univ_two, a, Matrix.cons_val_zero,
      Matrix.cons_val_one, hx0, hx1, hT0, levinT_one, monomialBasis_apply,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    have hz2' : z - 2 ≠ 0 := sub_ne_zero.2 hz2
    push_cast
    constructor <;> field_simp [hz2'] <;> ring
  have hrat :=
    neg_seriesCollocationApprox_eq_div_eval monomialBasis
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) (equidistantNodes 2) z hunit hsys
  have ha0 : -seriesCollocationApprox a monomialBasis 0 = 2 / (2 - z) := by
    rw [neg_seriesCollocationApprox_monomialBasis_zero a (by omega)]
    change -(2 / (z - 2)) = 2 / (2 - z)
    have hz2' : z - 2 ≠ 0 := sub_ne_zero.2 hz2
    have h2z : 2 - z ≠ 0 := sub_ne_zero.2 hz2.symm
    field_simp [hz2', h2z]
    ring
  exact ⟨hD_val, hunit, hrat.symm.trans ha0⟩

end Papers.arxiv_2609_06152
