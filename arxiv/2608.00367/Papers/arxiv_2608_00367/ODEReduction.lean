module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James M. Hyman, "Sylvester's Theorem and
   Reduced Linear Systems: From Three-Factor Products to Small Dynamical Models",
   arXiv:2608.00367 (v1), https://arxiv.org/abs/2608.00367v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_00367.AlgebraicSystems
public import Papers.arxiv_2608_00367.ThreeFactors
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact Reduction of First-Order Linear ODEs and Worked ODE Example

This module formalizes Sections 8 and 9 together with Exercises 14.9–14.11 of
`arXiv:2608.00367v1` for first-order autonomous linear ODEs `x'(t) = A *ᵥ x(t)` with three-factor
generator `A = T * S * W` and reduced generators `B = (W * T) * S` and `C = S * (W * T)`:

* Existence, uniqueness, and matrix-exponential representation `x t = exp (t • M) *ᵥ x₀` for linear
  initial-value problems `x' = M *ᵥ x`, `x 0 = x₀` over any `[RCLike 𝕜]`.
* Observable reduction (`§8.1`, Exercise 14.9): for every initial condition `x₀`, `q = W *ᵥ x`
  satisfies the closed `n`-dimensional ODE `q' = B *ᵥ q`, `q 0 = W *ᵥ x₀`, and the full state is
  reconstructed via `x t = x₀ + ∫ s in 0..t, (T * S) *ᵥ q s`, reproducing the `φ₁` matrix
  exponential reduction.
* Lifted-coordinate reduction (`§8.2`, Exercise 14.10): when `x₀ = T *ᵥ y₀ ∈ range T`, the
  trajectory remains in `range T` with `x t = T *ᵥ (exp (t • C) *ᵥ y₀)`; when `T` has full column
  rank (`Function.Injective T.mulVec`, proved equivalent to `T.rank = Fintype.card n`), any
  trajectory `x = T *ᵥ y` satisfies `y' = C *ᵥ y` and `q = (W * T) *ᵥ y`. An explicit counterexample
  shows why full column rank is necessary.
* Biorthogonal trajectory decomposition (`§8.3`): when `W * T = 1` and `P = T * W`,
  `x t = (1 - P) *ᵥ x₀ + T *ᵥ (exp (t • S) *ᵥ (W *ᵥ x₀))`.
* Worked three-dimensional ODE reduced to dimension two (`§9`, Example 9.1, Exercise 14.11):
  explicit factors `odeExT`, `odeExW`, `odeExS`, `odeExA`, `odeExP`, characteristic polynomials,
  zero eigenvector `(0, 0, 1) ∈ ker W \ range T`, closed-form lifted and general solutions, and the
  `a = 2, b = -1` trajectory tending to `0` as `t → ∞`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `hasDerivAt_exp_smul_mulVec`, `eq_exp_smul_mulVec_of_hasDerivAt`, `existsUnique_linearODE_sol`.
* `observable_ode_reduction`, `observable_integral_eq_phi1`.
* `injective_mulVec_iff_rank_eq_card`, `lifted_subspace_invariant_trajectory`,
  `lifted_coordinate_ode_reduction`, `lifted_coordinate_full_column_rank_needed`.
* `biorthogonal_ode_decomposition`.
* `odeExT`, `odeExW`, `odeExS`, `odeExA`, `odeExP`, `odeExT_def`, `odeExW_def`, `odeExS_def`,
  `odeExA_def`, `odeExP_def`, `odeEx_products`, `odeEx_charpoly_and_zero_mode`,
  `odeEx_reduced_solution`, `odeEx_lifted_solution`, `odeEx_general_solution`,
  `odeEx_exercise_a2_bm1`.

## Source correspondence

- `hyman2026sylvester.tex` (`arXiv:2608.00367v1`):
  - `\label{eq:full-ode}`: `hasDerivAt_exp_smul_mulVec`, `eq_exp_smul_mulVec_of_hasDerivAt`,
    `existsUnique_linearODE_sol`.
  - `\label{eq:q-definition}`–`\label{eq:x-reconstruction-integral}`,
    `\label{ex:observable-reduction}`: `observable_ode_reduction`, `observable_integral_eq_phi1`.
  - `\label{eq:x0-in-range}`–`\label{eq:q-My}`, `\label{ex:coordinate-reduction}`:
    `injective_mulVec_iff_rank_eq_card`, `lifted_subspace_invariant_trajectory`,
    `lifted_coordinate_ode_reduction`, `lifted_coordinate_full_column_rank_needed`.
  - `\label{eq:x0-active-inactive}`–`\label{eq:biorthogonal-solution}`:
    `biorthogonal_ode_decomposition`.
  - `\label{ex:ode-three-to-two}`,
    `\label{eq:ode-example-factors}`–`\label{eq:ode-example-general-solution}`:
    `odeExT`, `odeExW`, `odeExS`, `odeExA`, `odeExP`, `odeEx_products`,
    `odeEx_charpoly_and_zero_mode`, `odeEx_reduced_solution`, `odeEx_lifted_solution`,
    `odeEx_general_solution`.
  - `\label{ex:verify-ode-example}`: `odeEx_exercise_a2_bm1`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Polynomial Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_00367

/-! ### Linear Initial-Value Problems and Matrix Exponential Solutions -/

section LinearODEFoundation

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private noncomputable def mulVecRightCLM (x₀ : m → 𝕜) : Matrix m m 𝕜 →L[ℝ] (m → 𝕜) :=
  let L : Matrix m m 𝕜 →ₗ[ℝ] (m → 𝕜) :=
    { toFun := fun X ↦ X *ᵥ x₀
      map_add' := fun X Y ↦ Matrix.add_mulVec X Y x₀
      map_smul' := fun r X ↦ by
        change (r • X) *ᵥ x₀ = r • (X *ᵥ x₀)
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
          Matrix.smul_mulVec] }
  L.toContinuousLinearMap

private noncomputable def mulVecLeftCLM (A : Matrix m n 𝕜) : (n → 𝕜) →L[ℝ] (m → 𝕜) :=
  let L : (n → 𝕜) →ₗ[ℝ] (m → 𝕜) :=
    { toFun := fun v ↦ A *ᵥ v
      map_add' := fun u v ↦ Matrix.mulVec_add A u v
      map_smul' := fun r v ↦ by
        change A *ᵥ (r • v) = r • (A *ᵥ v)
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
          Matrix.mulVec_smul] }
  L.toContinuousLinearMap

private noncomputable def mulVecBilinCLM : Matrix m m 𝕜 →L[ℝ] (m → 𝕜) →L[ℝ] (m → 𝕜) :=
  let B : Matrix m m 𝕜 →ₗ[ℝ] (m → 𝕜) →L[ℝ] (m → 𝕜) :=
    { toFun := fun X ↦ mulVecLeftCLM X
      map_add' := fun X Y ↦ by
        ext v i
        simp [mulVecLeftCLM, Matrix.add_mulVec]
      map_smul' := fun r X ↦ by
        ext v i
        simp only [mulVecLeftCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, FunLike.coe_smul, Pi.smul_apply]
        change ((r • X) *ᵥ v) i = r • (X *ᵥ v) i
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.smul_mulVec, Pi.smul_apply,
          RCLike.real_smul_eq_coe_smul (K := 𝕜)] }
  B.toContinuousLinearMap

private lemma hasDerivAt_exp_smul_matrix (M : Matrix m m 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : 𝕜) • M))
      (M * NormedSpace.exp ((t : 𝕜) • M)) t := by
  have hfun : (fun s : ℝ ↦ NormedSpace.exp ((s : 𝕜) • M)) =
      fun s : ℝ ↦ NormedSpace.exp (s • M) := by
    funext s
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [hfun, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact hasDerivAt_exp_smul_const' M t

/-- The curve `s ↦ exp ((s : 𝕜) • M) *ᵥ x₀` solves the linear ODE `x'(t) = M *ᵥ x(t)`. -/
theorem hasDerivAt_exp_smul_mulVec (M : Matrix m m 𝕜) (x₀ : m → 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : 𝕜) • M) *ᵥ x₀)
      (M *ᵥ (NormedSpace.exp ((t : 𝕜) • M) *ᵥ x₀)) t := by
  have hd := (mulVecRightCLM x₀).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_matrix M t)
  refine hd.congr_deriv ?_
  change (M * NormedSpace.exp ((t : 𝕜) • M)) *ᵥ x₀ =
    M *ᵥ (NormedSpace.exp ((t : 𝕜) • M) *ᵥ x₀)
  exact (Matrix.mulVec_mulVec x₀ M (NormedSpace.exp ((t : 𝕜) • M))).symm

/-- **Uniqueness and closed-form solution of linear IVPs**: every global solution of
`x'(t) = M *ᵥ x(t)` with `x 0 = x₀` equals `x t = exp ((t : 𝕜) • M) *ᵥ x₀`. -/
theorem eq_exp_smul_mulVec_of_hasDerivAt (M : Matrix m m 𝕜) (x₀ : m → 𝕜) (x : ℝ → m → 𝕜)
    (hx0 : x 0 = x₀) (hx : ∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t) (t : ℝ) :
    x t = NormedSpace.exp ((t : 𝕜) • M) *ᵥ x₀ := by
  let +nondep : NormedAlgebra ℚ (Matrix m m 𝕜) := .restrictScalars ℚ ℝ _
  let g : ℝ → m → 𝕜 := fun s ↦ NormedSpace.exp (((-s : ℝ) : 𝕜) • M) *ᵥ x s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hE : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (((-u : ℝ) : 𝕜) • M))
        ((-M) * NormedSpace.exp (((-s : ℝ) : 𝕜) • M)) s := by
      have h1 := (hasDerivAt_exp_smul_matrix M (-s)).scomp s (hasDerivAt_neg s)
      refine h1.congr_deriv ?_
      change (-1 : ℝ) • (M * NormedSpace.exp (((-s : ℝ) : 𝕜) • M)) =
        (-M) * NormedSpace.exp (((-s : ℝ) : 𝕜) • M)
      rw [neg_smul, one_smul, Matrix.neg_mul]
    have hEop : HasDerivAt
        (fun u : ℝ ↦ (mulVecBilinCLM (m := m) (𝕜 := 𝕜)) (NormedSpace.exp (((-u : ℝ) : 𝕜) • M)))
        ((mulVecBilinCLM (m := m) (𝕜 := 𝕜)) ((-M) * NormedSpace.exp (((-s : ℝ) : 𝕜) • M))) s :=
      (mulVecBilinCLM (m := m) (𝕜 := 𝕜)).hasFDerivAt.comp_hasDerivAt s hE
    have hprod := hEop.clm_apply (hx s)
    refine hprod.congr_deriv ?_
    change ((-M) * NormedSpace.exp (((-s : ℝ) : 𝕜) • M)) *ᵥ x s +
      NormedSpace.exp (((-s : ℝ) : 𝕜) • M) *ᵥ (M *ᵥ x s) = 0
    have hcomm : Commute (NormedSpace.exp (((-s : ℝ) : 𝕜) • M)) M :=
      ((Commute.refl M).smul_left ((-s : ℝ) : 𝕜)).exp_left
    rw [Matrix.mulVec_mulVec, hcomm.eq, Matrix.neg_mul, Matrix.neg_mulVec, neg_add_cancel]
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = x₀ := by
    simp [g, hx0]
  have hgt : NormedSpace.exp (((-t : ℝ) : 𝕜) • M) *ᵥ x t = x₀ := hg_const.trans hg0
  have hcancel : NormedSpace.exp ((t : 𝕜) • M) * NormedSpace.exp (((-t : ℝ) : 𝕜) • M) = 1 := by
    have hcomm : Commute ((t : 𝕜) • M) (((-t : ℝ) : 𝕜) • M) :=
      ((Commute.refl M).smul_left (t : 𝕜)).smul_right ((-t : ℝ) : 𝕜)
    rw [← NormedSpace.exp_add_of_commute hcomm]
    have hsum : (t : 𝕜) • M + ((-t : ℝ) : 𝕜) • M = 0 := by
      rw [← add_smul]
      simp
    rw [hsum, NormedSpace.exp_zero]
  calc
    x t = (1 : Matrix m m 𝕜) *ᵥ x t := (Matrix.one_mulVec (x t)).symm
    _ = (NormedSpace.exp ((t : 𝕜) • M) * NormedSpace.exp (((-t : ℝ) : 𝕜) • M)) *ᵥ x t := by
          rw [hcancel]
    _ = NormedSpace.exp ((t : 𝕜) • M) *ᵥ (NormedSpace.exp (((-t : ℝ) : 𝕜) • M) *ᵥ x t) := by
          rw [Matrix.mulVec_mulVec]
    _ = NormedSpace.exp ((t : 𝕜) • M) *ᵥ x₀ := by rw [hgt]

omit [DecidableEq m] in
/-- Global existence and uniqueness for the autonomous linear initial-value problem
`x'(t) = M *ᵥ x(t)`, `x 0 = x₀`. -/
theorem existsUnique_linearODE_sol (M : Matrix m m 𝕜) (x₀ : m → 𝕜) :
    ∃! x : ℝ → m → 𝕜, x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t := by
  classical
  refine ⟨fun t ↦ NormedSpace.exp ((t : 𝕜) • M) *ᵥ x₀, ⟨?_, ?_⟩, ?_⟩
  · simp
  · intro t
    exact hasDerivAt_exp_smul_mulVec M x₀ t
  · rintro x ⟨hx0, hx⟩
    funext t
    exact eq_exp_smul_mulVec_of_hasDerivAt M x₀ x hx0 hx t

end LinearODEFoundation

/-! ### Section 8.1: Reduction by Extracted Observables -/

section ObservableReduction

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- **Observable reduction**: for any initial state `x₀ : m → 𝕜` (without requiring
`x₀ ∈ range T`), if `x` solves `x' = (T * S * W) *ᵥ x` with `x 0 = x₀`, then the extracted
observable `q t = W *ᵥ x t` satisfies the closed `n`-dimensional ODE `q' = ((W * T) * S) *ᵥ q`,
`q 0 = W *ᵥ x₀`, has closed form `q t = exp (t • ((W * T) * S)) *ᵥ (W *ᵥ x₀)`, and reconstructs
`x` via `x' = (T * S) *ᵥ q` and `x t = x₀ + ∫ s in 0..t, (T * S) *ᵥ q s`. -/
theorem observable_ode_reduction (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜)
    (x₀ : m → 𝕜) (x : ℝ → m → 𝕜)
    (hx0 : x 0 = x₀) (hx : ∀ t : ℝ, HasDerivAt x ((T * S * W) *ᵥ x t) t) :
    let q : ℝ → n → 𝕜 := fun t ↦ W *ᵥ x t
    q 0 = W *ᵥ x₀ ∧
    (∀ t : ℝ, HasDerivAt q (((W * T) * S) *ᵥ q t) t) ∧
    (∀ t : ℝ, q t = NormedSpace.exp ((t : 𝕜) • ((W * T) * S)) *ᵥ (W *ᵥ x₀)) ∧
    (∀ t : ℝ, HasDerivAt x ((T * S) *ᵥ q t) t) ∧
    (∀ t : ℝ, x t = x₀ + ∫ s in (0 : ℝ)..t, (T * S) *ᵥ q s) := by
  intro q
  have hq0 : q 0 = W *ᵥ x₀ := by simp [q, hx0]
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (((W * T) * S) *ᵥ q t) t := by
    intro t
    have hd := (mulVecLeftCLM W).hasFDerivAt.comp_hasDerivAt t (hx t)
    refine hd.congr_deriv ?_
    change W *ᵥ ((T * S * W) *ᵥ x t) = ((W * T) * S) *ᵥ (W *ᵥ x t)
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hq_exp : ∀ t : ℝ, q t = NormedSpace.exp ((t : 𝕜) • ((W * T) * S)) *ᵥ (W *ᵥ x₀) :=
    fun t ↦ eq_exp_smul_mulVec_of_hasDerivAt ((W * T) * S) (W *ᵥ x₀) q hq0 hq_deriv t
  have hx_from_q : ∀ t : ℝ, HasDerivAt x ((T * S) *ᵥ q t) t := by
    intro t
    refine (hx t).congr_deriv ?_
    simp only [q, Matrix.mulVec_mulVec]
  have hx_int : ∀ t : ℝ, x t = x₀ + ∫ s in (0 : ℝ)..t, (T * S) *ᵥ q s := by
    intro t
    have hcont : Continuous (fun s : ℝ ↦ (T * S) *ᵥ q s) := by
      have hq_cont : Continuous q := continuous_iff_continuousAt.2 fun s ↦ (hq_deriv s).continuousAt
      exact (mulVecLeftCLM (T * S)).continuous.comp hq_cont
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := x) (f' := fun s ↦ (T * S) *ᵥ q s) (a := (0 : ℝ)) (b := t)
      (fun s _ ↦ hx_from_q s) (hcont.intervalIntegrable 0 t)
    rw [hint, hx0, add_sub_cancel]
  exact ⟨hq0, hq_deriv, hq_exp, hx_from_q, hx_int⟩

/-- The observable reconstruction integral reproduces the reduced matrix exponential formula
`exp (t • (T * S * W)) *ᵥ x₀ =`
`(1 + t • (T * S * NumericalAnalysis.phiSeries 1 (t • B) * W)) *ᵥ x₀`. -/
theorem observable_integral_eq_phi1 (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜)
    (x₀ : m → 𝕜) (t : ℝ) :
    x₀ + ∫ s in (0 : ℝ)..t,
        (T * S) *ᵥ (NormedSpace.exp ((s : 𝕜) • ((W * T) * S)) *ᵥ (W *ᵥ x₀)) =
      (1 + (t : 𝕜) •
        (T * S * NumericalAnalysis.phiSeries 1 ((t : 𝕜) • ((W * T) * S)) * W)) *ᵥ x₀ ∧
    x₀ + ∫ s in (0 : ℝ)..t,
        (T * S) *ᵥ (NormedSpace.exp ((s : 𝕜) • ((W * T) * S)) *ᵥ (W *ᵥ x₀)) =
      NormedSpace.exp ((t : 𝕜) • (T * S * W)) *ᵥ x₀ := by
  let x : ℝ → m → 𝕜 := fun s ↦ NormedSpace.exp ((s : 𝕜) • (T * S * W)) *ᵥ x₀
  have hx0 : x 0 = x₀ := by simp [x]
  have hx : ∀ s : ℝ, HasDerivAt x ((T * S * W) *ᵥ x s) s :=
    fun s ↦ hasDerivAt_exp_smul_mulVec (T * S * W) x₀ s
  obtain ⟨_, _, hq_exp, _, hx_int⟩ := observable_ode_reduction T S W x₀ x hx0 hx
  have hrec : x t = x₀ + ∫ s in (0 : ℝ)..t,
      (T * S) *ᵥ (NormedSpace.exp ((s : 𝕜) • ((W * T) * S)) *ᵥ (W *ᵥ x₀)) := by
    rw [hx_int t]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hq_exp s]
  have hphi : x t =
      (1 + (t : 𝕜) •
        (T * S * NumericalAnalysis.phiSeries 1 ((t : 𝕜) • ((W * T) * S)) * W)) *ᵥ x₀ := by
    simp only [x, exp_threeFactor_eq_real T S W t]
  exact ⟨hrec.symm.trans hphi, hrec.symm⟩

end ObservableReduction

/-! ### Section 8.2: Reduction by Lifted Coordinates -/

section LiftedCoordinateReduction

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- A matrix `T : Matrix m n F` has injective column action `T.mulVec` if and only if it has full
column rank `T.rank = Fintype.card n`. -/
theorem injective_mulVec_iff_rank_eq_card {F : Type*} [Field F]
    (T : Matrix m n F) :
    Function.Injective T.mulVec ↔ T.rank = Fintype.card n := by
  have hker : Function.Injective T.mulVec ↔ LinearMap.ker T.mulVecLin = ⊥ :=
    (LinearMap.ker_eq_bot (f := T.mulVecLin)).symm
  rw [hker, Matrix.rank]
  have hrn := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  constructor
  · intro hbot
    rw [hbot, finrank_bot, add_zero] at hrn
    exact hrn
  · intro hrank
    have hker0 : Module.finrank F (LinearMap.ker T.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker0

omit [DecidableEq m] in
/-- **Lifted-subspace invariance**: if `x` solves `x' = (T * S * W) *ᵥ x` with initial state
`x 0 = T *ᵥ y₀ ∈ range T`, then for all `t : ℝ`, `x t = T *ᵥ (exp (t • (S * (W * T))) *ᵥ y₀)`
and hence `x t ∈ range T`. -/
theorem lifted_subspace_invariant_trajectory (T : Matrix m n 𝕜) (S : Matrix n n 𝕜)
    (W : Matrix n m 𝕜) (y₀ : n → 𝕜) (x : ℝ → m → 𝕜)
    (hx0 : x 0 = T *ᵥ y₀) (hx : ∀ t : ℝ, HasDerivAt x ((T * S * W) *ᵥ x t) t) :
    (∀ t : ℝ, x t = T *ᵥ (NormedSpace.exp ((t : 𝕜) • (S * (W * T))) *ᵥ y₀)) ∧
    (∀ t : ℝ, x t ∈ LinearMap.range T.mulVecLin) := by
  classical
  let C : Matrix n n 𝕜 := S * (W * T)
  let z : ℝ → m → 𝕜 := fun s ↦ T *ᵥ (NormedSpace.exp ((s : 𝕜) • C) *ᵥ y₀)
  have hz0 : z 0 = T *ᵥ y₀ := by simp [z]
  have hz_deriv : ∀ t : ℝ, HasDerivAt z ((T * S * W) *ᵥ z t) t := by
    intro t
    have hd := (mulVecLeftCLM T).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_mulVec C y₀ t)
    refine hd.congr_deriv ?_
    change T *ᵥ (C *ᵥ (NormedSpace.exp ((t : 𝕜) • C) *ᵥ y₀)) =
      (T * S * W) *ᵥ (T *ᵥ (NormedSpace.exp ((t : 𝕜) • C) *ᵥ y₀))
    simp only [C, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hxz : ∀ t : ℝ, x t = z t := by
    intro t
    have h1 := eq_exp_smul_mulVec_of_hasDerivAt (T * S * W) (T *ᵥ y₀) x hx0 hx t
    have h2 := eq_exp_smul_mulVec_of_hasDerivAt (T * S * W) (T *ᵥ y₀) z hz0 hz_deriv t
    exact h1.trans h2.symm
  exact ⟨hxz, fun t ↦ ⟨NormedSpace.exp ((t : 𝕜) • C) *ᵥ y₀, (hxz t).symm⟩⟩

omit [DecidableEq m] in
/-- **Lifted-coordinate ODE reduction**: if `T` has full column rank
(`Function.Injective T.mulVec`) and `x t = T *ᵥ y t` solves `x' = (T * S * W) *ᵥ x`, then `y`
satisfies the closed `n`-dimensional ODE `y' = (S * (W * T)) *ᵥ y`, has closed form
`y t = exp (t • (S * (W * T))) *ᵥ y 0`, and the observables satisfy `W *ᵥ x t = (W * T) *ᵥ y t`. -/
theorem lifted_coordinate_ode_reduction (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜)
    (hT : Function.Injective T.mulVec) (y : ℝ → n → 𝕜)
    (hx : ∀ t : ℝ, HasDerivAt (fun s ↦ T *ᵥ y s) ((T * S * W) *ᵥ (T *ᵥ y t)) t) :
    (∀ t : ℝ, HasDerivAt y ((S * (W * T)) *ᵥ y t) t) ∧
    (∀ t : ℝ, y t = NormedSpace.exp ((t : 𝕜) • (S * (W * T))) *ᵥ y 0) ∧
    (∀ t : ℝ, W *ᵥ (T *ᵥ y t) = (W * T) *ᵥ y t) := by
  have hker : LinearMap.ker T.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hT
  obtain ⟨Llin, hLlin⟩ := T.mulVecLin.exists_leftInverse_of_injective hker
  let L : (m → 𝕜) →L[ℝ] (n → 𝕜) :=
    (Llin.restrictScalars ℝ).toContinuousLinearMap
  have hLT : ∀ v : n → 𝕜, L (T *ᵥ v) = v := fun v ↦ by
    change Llin (T.mulVecLin v) = v
    exact LinearMap.congr_fun hLlin v
  have hy_deriv : ∀ t : ℝ, HasDerivAt y ((S * (W * T)) *ᵥ y t) t := by
    intro t
    have hfun : (fun s : ℝ ↦ L (T *ᵥ y s)) = y := funext fun s ↦ hLT (y s)
    have hd := L.hasFDerivAt.comp_hasDerivAt t (hx t)
    rw [show (L ∘ fun s ↦ T *ᵥ y s) = y from hfun] at hd
    refine hd.congr_deriv ?_
    have hmul : (T * S * W) *ᵥ (T *ᵥ y t) = T *ᵥ ((S * (W * T)) *ᵥ y t) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, hLT]
  have hy_exp : ∀ t : ℝ, y t = NormedSpace.exp ((t : 𝕜) • (S * (W * T))) *ᵥ y 0 :=
    fun t ↦ eq_exp_smul_mulVec_of_hasDerivAt (S * (W * T)) (y 0) y rfl hy_deriv t
  have hq_My : ∀ t : ℝ, W *ᵥ (T *ᵥ y t) = (W * T) *ᵥ y t :=
    fun t ↦ Matrix.mulVec_mulVec (y t) W T
  exact ⟨hy_deriv, hy_exp, hq_My⟩

/-- **Necessity of full column rank**: without injectivity of `T.mulVec`, a curve `y` can satisfy
`x = T *ᵥ y`, `x' = (T * S * W) *ᵥ x`, and `T *ᵥ y' = T *ᵥ (C *ᵥ y)` while failing
`y' = C *ᵥ y`. -/
theorem lifted_coordinate_full_column_rank_needed :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 0
    let W : Matrix (Fin 2) (Fin 2) ℝ := 0
    let y : ℝ → Fin 2 → ℝ := fun t ↦ ![0, t]
    ¬ Function.Injective T.mulVec ∧
    (∀ t : ℝ, HasDerivAt (fun s ↦ T *ᵥ y s) ((T * S * W) *ᵥ (T *ᵥ y t)) t) ∧
    (∀ t : ℝ, HasDerivAt y ![0, 1] t) ∧
    (∀ t : ℝ, T *ᵥ ![0, 1] = T *ᵥ ((S * (W * T)) *ᵥ y t)) ∧
    (∀ t : ℝ, (![0, 1] : Fin 2 → ℝ) ≠ (S * (W * T)) *ᵥ y t) := by
  intro T S W y
  have hTy_zero : ∀ s : ℝ, T *ᵥ y s = 0 := by
    intro s
    ext i
    fin_cases i <;> simp [T, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hinj
    have h01 : (![0, 1] : Fin 2 → ℝ) = (![0, 0] : Fin 2 → ℝ) := hinj (by
      ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    have h1 := congrFun h01 1
    simp at h1
  · intro t
    have hfun : (fun s : ℝ ↦ T *ᵥ y s) = fun _ ↦ (0 : Fin 2 → ℝ) := funext hTy_zero
    rw [hfun]
    simpa [S, W] using hasDerivAt_const t (0 : Fin 2 → ℝ)
  · intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [y] using hasDerivAt_const t (0 : ℝ)
    · simpa [y] using hasDerivAt_id' t
  · intro t
    ext i
    fin_cases i <;> simp [T, S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro t h
    have h1 := congrFun h 1
    simp [S] at h1

end LiftedCoordinateReduction

/-! ### Section 8.3: Biorthogonal Trajectory Decomposition -/

section BiorthogonalDecomposition

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Biorthogonal trajectory decomposition**: when `W * T = 1` and `P = T * W`, every initial
state decomposes as `x₀ = P *ᵥ x₀ + (1 - P) *ᵥ x₀` with inactive component
`(1 - P) *ᵥ x₀ ∈ ker W ⊆ ker A` held constant, and the unique solution of `x' = (T * S * W) *ᵥ x`,
`x 0 = x₀` splits as `x t = (1 - P) *ᵥ x₀ + T *ᵥ (exp (t • S) *ᵥ (W *ᵥ x₀))`. -/
theorem biorthogonal_ode_decomposition (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜)
    (hWT : W * T = 1) (x₀ : m → 𝕜) (x : ℝ → m → 𝕜)
    (hx0 : x 0 = x₀) (hx : ∀ t : ℝ, HasDerivAt x ((T * S * W) *ᵥ x t) t) :
    let P : Matrix m m 𝕜 := T * W
    x₀ = P *ᵥ x₀ + (1 - P) *ᵥ x₀ ∧
    (1 - P) *ᵥ x₀ ∈ LinearMap.ker W.mulVecLin ∧
    (T * S * W) *ᵥ ((1 - P) *ᵥ x₀) = 0 ∧
    ∀ t : ℝ, x t = (1 - P) *ᵥ x₀ + T *ᵥ (NormedSpace.exp ((t : 𝕜) • S) *ᵥ (W *ᵥ x₀)) := by
  intro P
  have hdecomp : x₀ = P *ᵥ x₀ + (1 - P) *ᵥ x₀ := (biorthogonal_decomp T W hWT x₀).1
  have hkerW : (1 - P) *ᵥ x₀ ∈ LinearMap.ker W.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_sub,
      Matrix.mul_one, show W * P = W by simp [P, ← Matrix.mul_assoc, hWT], sub_self,
      Matrix.zero_mulVec]
  have hkerA : (T * S * W) *ᵥ ((1 - P) *ᵥ x₀) = 0 := by
    rw [← Matrix.mulVec_mulVec, show W *ᵥ ((1 - P) *ᵥ x₀) = 0 from hkerW, Matrix.mulVec_zero]
  let z : ℝ → m → 𝕜 :=
    fun t ↦ (1 - P) *ᵥ x₀ + T *ᵥ (NormedSpace.exp ((t : 𝕜) • S) *ᵥ (W *ᵥ x₀))
  have hz0 : z 0 = x₀ := by
    simp only [z, RCLike.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.mulVec_mulVec,
      Matrix.one_mul]
    rw [add_comm]
    exact hdecomp.symm
  have hz_deriv : ∀ t : ℝ, HasDerivAt z ((T * S * W) *ᵥ z t) t := by
    intro t
    have hact := (mulVecLeftCLM T).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_mulVec S (W *ᵥ x₀) t)
    have hsum := (hasDerivAt_const t ((1 - P) *ᵥ x₀)).add hact
    refine hsum.congr_deriv ?_
    change 0 + T *ᵥ (S *ᵥ (NormedSpace.exp ((t : 𝕜) • S) *ᵥ (W *ᵥ x₀))) =
      (T * S * W) *ᵥ ((1 - P) *ᵥ x₀ + T *ᵥ (NormedSpace.exp ((t : 𝕜) • S) *ᵥ (W *ᵥ x₀)))
    rw [zero_add, Matrix.mulVec_add, hkerA, zero_add]
    have hTSWT : (T * S * W) * T = T * S := by
      calc
        (T * S * W) * T = T * S * (W * T) := by simp [Matrix.mul_assoc]
        _ = T * S := by rw [hWT, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (NormedSpace.exp ((t : 𝕜) • S) *ᵥ (W *ᵥ x₀))
      (T * S * W) T, hTSWT]
  have hxz : ∀ t : ℝ, x t = z t := fun t ↦
    (eq_exp_smul_mulVec_of_hasDerivAt (T * S * W) x₀ x hx0 hx t).trans
      (eq_exp_smul_mulVec_of_hasDerivAt (T * S * W) x₀ z hz0 hz_deriv t).symm
  exact ⟨hdecomp, hkerW, hkerA, hxz⟩

end BiorthogonalDecomposition

/-! ### Section 9: Worked Three-Dimensional ODE Example and Exercise 14.11 -/

section WorkedODEExample

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Lifting matrix `T ∈ R^{3×2}` of the worked three-dimensional ODE example. -/
def odeExT (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 2) R :=
  Matrix.of ![![1, 0], ![0, 1], ![1, 1]]

/-- Extraction matrix `W ∈ R^{2×3}` of the worked three-dimensional ODE example. -/
def odeExW (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 3) R :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0]]

/-- Reduced `2 × 2` interaction matrix `S` of the worked three-dimensional ODE example. -/
def odeExS (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![-1, 1], ![0, -2]]

/-- Full `3 × 3` operator `A = T * S * W` of the worked three-dimensional ODE example. -/
def odeExA (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![-1, 1, 0], ![0, -2, 0], ![-1, -1, 0]]

/-- Biorthogonal projector `P = T * W` of the worked three-dimensional ODE example. -/
def odeExP (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]]

/-- Definitional matrix entries of `odeExT`. -/
theorem odeExT_def (R : Type*) [Zero R] [One R] :
    odeExT R = Matrix.of ![![1, 0], ![0, 1], ![1, 1]] := by rfl

/-- Definitional matrix entries of `odeExW`. -/
theorem odeExW_def (R : Type*) [Zero R] [One R] :
    odeExW R = Matrix.of ![![1, 0, 0], ![0, 1, 0]] := by rfl

/-- Definitional matrix entries of `odeExS`. -/
theorem odeExS_def (R : Type*) [Ring R] :
    odeExS R = Matrix.of ![![-1, 1], ![0, -2]] := by rfl

/-- Definitional matrix entries of `odeExA`. -/
theorem odeExA_def (R : Type*) [Ring R] :
    odeExA R = Matrix.of ![![-1, 1, 0], ![0, -2, 0], ![-1, -1, 0]] := by rfl

/-- Definitional matrix entries of `odeExP`. -/
theorem odeExP_def (R : Type*) [Zero R] [One R] :
    odeExP R = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] := by rfl

/-- Exact matrix identities for the worked ODE example: `W * T = 1`, `B = C = S`,
`T * S * W = A`, and `T * W = P`. -/
theorem odeEx_products (R : Type*) [CommRing R] :
    odeExW R * odeExT R = 1 ∧
    (odeExW R * odeExT R) * odeExS R = odeExS R ∧
    odeExS R * (odeExW R * odeExT R) = odeExS R ∧
    odeExT R * odeExS R * odeExW R = odeExA R ∧
    odeExT R * odeExW R = odeExP R := by
  have hWT : odeExW R * odeExT R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [odeExW, odeExT, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨hWT, by rw [hWT, Matrix.one_mul], by rw [hWT, Matrix.mul_one], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [odeExT, odeExS, odeExW, odeExA, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [odeExT, odeExW, odeExP, Matrix.mul_apply, Fin.sum_univ_two]

/-- Characteristic polynomials and inactive zero mode of the worked ODE example:
`S.charpoly = (X + 1)(X + 2)`, `A.charpoly = X(X + 1)(X + 2)`, and `e₃ = (0, 0, 1)` satisfies
`A *ᵥ e₃ = 0`, `e₃ ∈ ker W`, and `e₃ ∉ range T`. -/
theorem odeEx_charpoly_and_zero_mode (R : Type*) [CommRing R] [Nontrivial R] :
    (odeExS R).charpoly = (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2) ∧
    (odeExA R).charpoly =
      Polynomial.X * ((Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2)) ∧
    odeExA R *ᵥ ![0, 0, 1] = 0 ∧
    (![0, 0, 1] : Fin 3 → R) ∈ LinearMap.ker (odeExW R).mulVecLin ∧
    (![0, 0, 1] : Fin 3 → R) ∉ LinearMap.range (odeExT R).mulVecLin := by
  obtain ⟨hWT, hB, _, hA, _⟩ := odeEx_products R
  have hS : (odeExS R).charpoly =
      (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2) := by
    rw [Matrix.charpoly_fin_two]
    simp [odeExS, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    ring
  have hAcp : (odeExA R).charpoly =
      Polynomial.X * ((Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2)) := by
    have h3 := (threeFactor_charpoly (odeExT R) (odeExS R) (odeExW R) (by decide)).1
    rw [hA, hB, hS] at h3
    simpa using h3
  refine ⟨hS, hAcp, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [odeExA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i; fin_cases i <;> simp [odeExW, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rintro ⟨y, hy⟩
    have h0 : y 0 = 0 := by
      simpa [odeExT, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hy 0
    have h1 : y 1 = 0 := by
      simpa [odeExT, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hy 1
    have h2 : y 0 + y 1 = 1 := by
      simpa [odeExT, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hy 2
    rw [h0, h1, add_zero] at h2
    exact zero_ne_one h2

/-- Closed-form solution of the `2 × 2` reduced ODE `y' = odeExS ℝ *ᵥ y`, `y 0 = ![a, b]`:
`y₁(t) = (a + b) e^{-t} - b e^{-2t}`, `y₂(t) = b e^{-2t}`. -/
theorem odeEx_reduced_solution (a b : ℝ) :
    let y : ℝ → Fin 2 → ℝ := fun t ↦
      ![(a + b) * Real.exp (-t) - b * Real.exp (-2 * t), b * Real.exp (-2 * t)]
    y 0 = ![a, b] ∧
    (∀ t : ℝ, HasDerivAt y (odeExS ℝ *ᵥ y t) t) ∧
    (∀ t : ℝ, y t = NormedSpace.exp (t • odeExS ℝ) *ᵥ ![a, b]) := by
  intro y
  have hy0 : y 0 = ![a, b] := by
    ext i
    fin_cases i <;> simp [y]
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (odeExS ℝ *ᵥ y t) t := by
    intro t
    have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      simpa [mul_comm] using hlin.exp
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h1 := (he1.const_mul (a + b)).sub (he2.const_mul b)
      refine h1.congr_deriv ?_
      simp [y, odeExS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · have h2 := he2.const_mul b
      refine h2.congr_deriv ?_
      simp [y, odeExS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hy_exp : ∀ t : ℝ, y t = NormedSpace.exp (t • odeExS ℝ) *ᵥ ![a, b] :=
    fun t ↦ eq_exp_smul_mulVec_of_hasDerivAt (odeExS ℝ) ![a, b] y hy0 hy_deriv t
  exact ⟨hy0, hy_deriv, hy_exp⟩

/-- Closed-form lifted solution of the `3 × 3` worked ODE `x' = odeExA ℝ *ᵥ x` with initial state
`x 0 = odeExT ℝ *ᵥ ![a, b] = ![a, b, a + b]`. -/
theorem odeEx_lifted_solution (a b : ℝ) :
    let y : ℝ → Fin 2 → ℝ := fun t ↦
      ![(a + b) * Real.exp (-t) - b * Real.exp (-2 * t), b * Real.exp (-2 * t)]
    let x : ℝ → Fin 3 → ℝ := fun t ↦
      ![(a + b) * Real.exp (-t) - b * Real.exp (-2 * t),
        b * Real.exp (-2 * t),
        (a + b) * Real.exp (-t)]
    (∀ t : ℝ, x t = odeExT ℝ *ᵥ y t) ∧
    x 0 = ![a, b, a + b] ∧
    odeExT ℝ *ᵥ ![a, b] = ![a, b, a + b] ∧
    (∀ t : ℝ, HasDerivAt x (odeExA ℝ *ᵥ x t) t) ∧
    (∀ t : ℝ, x t = NormedSpace.exp (t • odeExA ℝ) *ᵥ ![a, b, a + b]) := by
  intro y x
  obtain ⟨_, hy_deriv, _⟩ := odeEx_reduced_solution a b
  obtain ⟨_, _, hC, hA, _⟩ := odeEx_products ℝ
  have hxy : ∀ t : ℝ, x t = odeExT ℝ *ᵥ y t := by
    intro t
    ext i
    fin_cases i <;> simp [x, y, odeExT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx0 : x 0 = ![a, b, a + b] := by
    ext i
    fin_cases i <;> simp [x]
  have hTab : odeExT ℝ *ᵥ ![a, b] = ![a, b, a + b] := by
    ext i
    fin_cases i <;> simp [odeExT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (odeExA ℝ *ᵥ x t) t := by
    intro t
    have hfun : x = fun s ↦ odeExT ℝ *ᵥ y s := funext hxy
    rw [hfun]
    have hd := (mulVecLeftCLM (odeExT ℝ)).hasFDerivAt.comp_hasDerivAt t (hy_deriv t)
    refine hd.congr_deriv ?_
    change odeExT ℝ *ᵥ (odeExS ℝ *ᵥ y t) = odeExA ℝ *ᵥ (odeExT ℝ *ᵥ y t)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hA,
      intertwining_lift (odeExT ℝ) (odeExS ℝ) (odeExW ℝ), hC]
  have hx_exp : ∀ t : ℝ, x t = NormedSpace.exp (t • odeExA ℝ) *ᵥ ![a, b, a + b] :=
    fun t ↦ eq_exp_smul_mulVec_of_hasDerivAt (odeExA ℝ) ![a, b, a + b] x hx0 hx_deriv t
  exact ⟨hxy, hx0, hTab, hx_deriv, hx_exp⟩

/-- General-initial-condition decomposition and closed-form solution for the worked ODE:
for any `x₀ : Fin 3 → ℝ`, the inactive part is `(1 - P) *ᵥ x₀ = ![0, 0, x₀ 2 - x₀ 0 - x₀ 1]` and
the unique solution equals `(1 - P) *ᵥ x₀ + T *ᵥ (exp (t • S) *ᵥ (W *ᵥ x₀))`. -/
theorem odeEx_general_solution (x₀ : Fin 3 → ℝ) (x : ℝ → Fin 3 → ℝ)
    (hx0 : x 0 = x₀) (hx : ∀ t : ℝ, HasDerivAt x (odeExA ℝ *ᵥ x t) t) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) - odeExP ℝ) *ᵥ x₀ =
      ![0, 0, x₀ 2 - x₀ 0 - x₀ 1] ∧
    (∀ t : ℝ, x t =
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - odeExP ℝ) *ᵥ x₀ +
        odeExT ℝ *ᵥ (NormedSpace.exp (t • odeExS ℝ) *ᵥ (odeExW ℝ *ᵥ x₀))) ∧
    (∀ t : ℝ, x t =
      ![(x₀ 0 + x₀ 1) * Real.exp (-t) - x₀ 1 * Real.exp (-2 * t),
        x₀ 1 * Real.exp (-2 * t),
        (x₀ 2 - x₀ 0 - x₀ 1) + (x₀ 0 + x₀ 1) * Real.exp (-t)]) := by
  obtain ⟨hWT, _, _, hA, hP⟩ := odeEx_products ℝ
  have hinact : ((1 : Matrix (Fin 3) (Fin 3) ℝ) - odeExP ℝ) *ᵥ x₀ =
      ![0, 0, x₀ 2 - x₀ 0 - x₀ 1] := by
    ext i
    fin_cases i <;> simp [odeExP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hxA : ∀ t : ℝ, HasDerivAt x ((odeExT ℝ * odeExS ℝ * odeExW ℝ) *ᵥ x t) t := by
    simpa [hA] using hx
  obtain ⟨_, _, _, hdecomp⟩ :=
    biorthogonal_ode_decomposition (odeExT ℝ) (odeExS ℝ) (odeExW ℝ) hWT x₀ x hx0 hxA
  have hsol : ∀ t : ℝ, x t =
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - odeExP ℝ) *ᵥ x₀ +
        odeExT ℝ *ᵥ (NormedSpace.exp (t • odeExS ℝ) *ᵥ (odeExW ℝ *ᵥ x₀)) := by
    intro t
    simpa [hP] using hdecomp t
  have hWx0 : odeExW ℝ *ᵥ x₀ = ![x₀ 0, x₀ 1] := by
    ext i
    fin_cases i <;> simp [odeExW, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨_, _, hy_exp⟩ := odeEx_reduced_solution (x₀ 0) (x₀ 1)
  have hexplicit : ∀ t : ℝ, x t =
      ![(x₀ 0 + x₀ 1) * Real.exp (-t) - x₀ 1 * Real.exp (-2 * t),
        x₀ 1 * Real.exp (-2 * t),
        (x₀ 2 - x₀ 0 - x₀ 1) + (x₀ 0 + x₀ 1) * Real.exp (-t)] := by
    intro t
    rw [hsol t, hinact, hWx0, ← hy_exp t]
    ext i
    fin_cases i <;> simp [odeExT]
  exact ⟨hinact, hsol, hexplicit⟩

/-- Specialization of the worked three-dimensional ODE example to `a = 2, b = -1`, verifying the
reduced solution `y(t) = (e^{-t} + e^{-2t}, -e^{-2t})`, lifted solution
`x(t) = (e^{-t} + e^{-2t}, -e^{-2t}, e^{-t})`, initial condition `x(0) = (2, -1, 1)`, ODE, and
asymptotic decay `x(t) → 0` as `t → ∞`. -/
theorem odeEx_exercise_a2_bm1 :
    let y : ℝ → Fin 2 → ℝ := fun t ↦
      ![Real.exp (-t) + Real.exp (-2 * t), -Real.exp (-2 * t)]
    let x : ℝ → Fin 3 → ℝ := fun t ↦
      ![Real.exp (-t) + Real.exp (-2 * t), -Real.exp (-2 * t), Real.exp (-t)]
    y 0 = ![2, -1] ∧
    (∀ t : ℝ, HasDerivAt y (odeExS ℝ *ᵥ y t) t) ∧
    (∀ t : ℝ, x t = odeExT ℝ *ᵥ y t) ∧
    x 0 = ![2, -1, 1] ∧
    (∀ t : ℝ, HasDerivAt x (odeExA ℝ *ᵥ x t) t) ∧
    Tendsto x atTop (𝓝 (0 : Fin 3 → ℝ)) := by
  intro y x
  obtain ⟨hy0, hy_deriv, _⟩ := odeEx_reduced_solution 2 (-1)
  obtain ⟨hxy, hx0, _, hx_deriv, _⟩ := odeEx_lifted_solution 2 (-1)
  have hy_eq : (fun t ↦ ![(2 + -1 : ℝ) * Real.exp (-t) - (-1) * Real.exp (-2 * t),
      (-1 : ℝ) * Real.exp (-2 * t)]) = y := by
    funext t
    ext i
    fin_cases i <;> simp [y]; ring
  have hx_eq : (fun t ↦ ![(2 + -1 : ℝ) * Real.exp (-t) - (-1) * Real.exp (-2 * t),
      (-1 : ℝ) * Real.exp (-2 * t), (2 + -1 : ℝ) * Real.exp (-t)]) = x := by
    funext t
    ext i
    fin_cases i <;> simp [x] <;> ring
  rw [hy_eq] at hy0 hy_deriv hxy
  rw [hx_eq] at hxy hx0 hx_deriv
  have hlim1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)
  have hlimx : Tendsto x atTop (𝓝 (0 : Fin 3 → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [x] using hlim1.add hlim2
    · simpa [x] using hlim2.neg
    · simpa [x] using hlim1
  have hx0' : x 0 = ![2, -1, 1] := by
    rw [hx0]
    ext i
    fin_cases i <;> norm_num
  exact ⟨hy0, hy_deriv, hxy, hx0', hx_deriv, hlimx⟩

end WorkedODEExample

end Papers.arxiv_2608_00367
