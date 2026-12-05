module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugal Zhanlav, Lkhamsuren Altangerel,
   Khuder Otgondorj, "Adaptation and Development of Super Schemes for Unconstrained Optimization
   Problems", arXiv:2604.21526, https://arxiv.org/abs/2604.21526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21526.GlobalConvergence
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Benchmark Unconstrained Optimization Problems (Section 3)

Formalization of all eight numerical test problems (`\label{UNCONEx-1}` through
`\label{UNCONEx-9}`) from Section 3 of `arXiv:2604.21526`, the diagonal preconditioning
equivalence between Example 4 and Example 1 (`\eqref{UNCONEx-st}`–`\eqref{UNCONEx-st33}`),
positive-definiteness proofs for the diagonal quadratic and discrete 1D Dirichlet Laplacian
matrices, and global `SS1` convergence guarantees for Examples 7 and 8 (`\label{UNCONEx-8}`,
`\label{UNCONEx-9}`).

## Main declarations

- **Examples 1–6**: `ex1Obj`, `ex1Init`, `ex1Grad`, `hasGradientAt_ex1Obj`, `ex1Obj_zero_le`,
  `ex1Grad_strictMono`, `ex2Obj`, `ex2Init`, `ex2Obj_nonneg`, `ex3Obj`, `ex3Init`,
  `ex3Minimizer`, `ex3Obj_nonneg`, `ex3Obj_eq_zero_iff`, `ex4Obj`, `ex4Init`, `ex4Grad`,
  `ex4DiagMatrix`, `ex4Grad_eq_toEuclideanLin`, `ex4Grad_eq_zero_iff_ex1Grad_eq_zero`,
  `ex5Obj`, `ex5Init`, `ex5Obj_nonneg`, `ex5Obj_eq_zero_iff`, `ex6Obj`, `ex6Init`, `ex6Obj_nonneg`.
- **Examples 7–8 (`\label{UNCONEx-8}`, `\label{UNCONEx-9}`)**: `ex8Matrix`, `ex8Rhs`, `ex8Init`,
  `ex8Obj`, `ex8Matrix_posDef`, `tendsto_ss1Iter_ex8`, `tridiagLaplacianMatrix`,
  `tridiagLaplacianMatrix_dotProduct_mulVec`, `tridiagLaplacianMatrix_posDef`,
  `tendsto_ss1Iter_tridiagLaplacian`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Topology
open Filter

namespace Papers.arxiv_2604_21526

section BenchmarkExamples

/-! ### Example 1 (`\label{UNCONEx-1}`): Separable exponential objective -/

/-- Separable exponential test objective `f(x) = ∑_{i=1}^n (exp(x_i) - x_i)`
(`\label{UNCONEx-1}`). -/
noncomputable def ex1Obj (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (Real.exp (x i) - x i)

/-- Definitional unfolding of `ex1Obj`. -/
theorem ex1Obj_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex1Obj n x = ∑ i : Fin n, (Real.exp (x i) - x i) := rfl

/-- Standard initial point `(1, 1, ..., 1)^T` for Example 1 (`\label{UNCONEx-1}`). -/
noncomputable def ex1Init (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

/-- Definitional unfolding of `ex1Init`. -/
theorem ex1Init_def (n : ℕ) :
    ex1Init n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := rfl

@[simp]
theorem ex1Init_apply (n : ℕ) (i : Fin n) : ex1Init n i = 1 := rfl

/-- Exact gradient map `g(x) = (exp(x_1) - 1, ..., exp(x_n) - 1)^T` of `ex1Obj n`
(`\eqref{UNCONEx-st33}`). -/
noncomputable def ex1Grad (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ Real.exp (x i) - 1)

/-- Definitional unfolding of `ex1Grad`. -/
theorem ex1Grad_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex1Grad n x = WithLp.toLp 2 (fun i : Fin n ↦ Real.exp (x i) - 1) := rfl

@[simp]
theorem ex1Grad_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ex1Grad n x i = Real.exp (x i) - 1 := rfl

private lemma hasFDerivAt_coord_euclideanSpace {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt

/-- Exact Fréchet gradient of `ex1Obj n` at any `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hasGradientAt_ex1Obj (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (ex1Obj n) (ex1Grad n x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (y i) - y i)
        ((Real.exp (x i) - 1) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro i
    have hcoord := hasFDerivAt_coord_euclideanSpace x i
    have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (y i))
        (Real.exp (x i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (x i)).comp_hasFDerivAt x hcoord
    convert hexp.sub hcoord using 1
    ext v
    simp [sub_smul]
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hterm i
  convert hsum using 1
  · ext y
    simp [ex1Obj_def]
  · ext v
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Value of `ex1Obj n` at the origin `0`. -/
theorem ex1Obj_zero (n : ℕ) : ex1Obj n 0 = n := by
  simp [ex1Obj_def]

/-- `0` is a global minimizer of `ex1Obj n` (`\label{UNCONEx-1}`). -/
theorem ex1Obj_zero_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex1Obj n 0 ≤ ex1Obj n x := by
  rw [ex1Obj_zero, ex1Obj_def]
  have hsum : (n : ℝ) = ∑ _ : Fin n, (1 : ℝ) := by simp
  rw [hsum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  linarith [Real.add_one_le_exp (x i)]

/-- `0` is the unique global minimizer of `ex1Obj n`. -/
theorem ex1Obj_eq_ex1Obj_zero_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex1Obj n x = ex1Obj n 0 ↔ x = 0 := by
  constructor
  · intro heq
    rw [ex1Obj_zero, ex1Obj_def] at heq
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) ≤ Real.exp (x i) - x i := fun i _ ↦ by
      linarith [Real.add_one_le_exp (x i)]
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) =
        ∑ i ∈ (Finset.univ : Finset (Fin n)), (Real.exp (x i) - x i) := by
      simpa using heq.symm
    have hpt := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
    ext i
    have hi : Real.exp (x i) = x i + 1 := by
      linarith [hpt i (Finset.mem_univ i)]
    rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
    · have := Real.add_one_lt_exp (ne_of_lt hneg)
      linarith
    · exact hzero
    · have := Real.add_one_lt_exp (ne_of_gt hpos)
      linarith
  · rintro rfl
    rfl

/-- `ex1Grad n` vanishes if and only if `x = 0`. -/
theorem ex1Grad_eq_zero_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex1Grad n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi : Real.exp (x i) - 1 = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h
    have hexp : Real.exp (x i) = Real.exp 0 := by linarith [Real.exp_zero]
    exact Real.exp_injective hexp
  · rintro rfl
    ext i
    simp

/-- `ex1Grad n` is strictly monotone on `EuclideanSpace ℝ (Fin n)`. -/
theorem ex1Grad_strictMono (n : ℕ) {u v : EuclideanSpace ℝ (Fin n)} (huv : u ≠ v) :
    0 < ⟪ex1Grad n u - ex1Grad n v, u - v⟫_ℝ := by
  have hex : ∃ i : Fin n, u i ≠ v i := by
    by_contra hall
    push Not at hall
    apply huv
    ext i
    exact hall i
  obtain ⟨i₀, hi₀⟩ := hex
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simp only [star_trivial, PiLp.sub_apply, ex1Grad_apply]
    rcases lt_trichotomy (u i) (v i) with hlt | heq | hgt
    · have h1 : Real.exp (u i) < Real.exp (v i) := Real.exp_lt_exp.mpr hlt
      nlinarith
    · simp [heq]
    · have h1 : Real.exp (v i) < Real.exp (u i) := Real.exp_lt_exp.mpr hgt
      nlinarith
  · simp only [star_trivial, PiLp.sub_apply, ex1Grad_apply]
    rcases lt_or_gt_of_ne hi₀ with hlt | hgt
    · have h1 : Real.exp (u i₀) < Real.exp (v i₀) := Real.exp_lt_exp.mpr hlt
      nlinarith
    · have h1 : Real.exp (v i₀) < Real.exp (u i₀) := Real.exp_lt_exp.mpr hgt
      nlinarith

/-! ### Example 2 (`\label{UNCONEx-2}`): Broyden tridiagonal least-squares objective -/

/-- Broyden tridiagonal nonlinear least-squares objective (`\label{UNCONEx-2}`) for `n ≥ 2`
(extended by `0` for `n < 2`). -/
noncomputable def ex2Obj (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hn : 2 ≤ n then
    ((5 - 3 * x ⟨0, by omega⟩ - (x ⟨0, by omega⟩) ^ 2) * x ⟨0, by omega⟩ -
        3 * x ⟨1, by omega⟩ + 1) ^ 2 +
      (∑ k : Fin (n - 2),
        ((5 - 3 * x ⟨k.1 + 1, by omega⟩ - (x ⟨k.1 + 1, by omega⟩) ^ 2) *
            x ⟨k.1 + 1, by omega⟩ -
          x ⟨k.1, by omega⟩ - 3 * x ⟨k.1 + 2, by omega⟩ + 1) ^ 2) +
      ((5 - 3 * x ⟨n - 1, by omega⟩ - (x ⟨n - 1, by omega⟩) ^ 2) * x ⟨n - 1, by omega⟩ -
        x ⟨n - 2, by omega⟩ + 1) ^ 2
  else 0

/-- Expansion of `ex2Obj n x` when `2 ≤ n`. -/
theorem ex2Obj_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ex2Obj n x =
      ((5 - 3 * x ⟨0, by omega⟩ - (x ⟨0, by omega⟩) ^ 2) * x ⟨0, by omega⟩ -
          3 * x ⟨1, by omega⟩ + 1) ^ 2 +
        (∑ k : Fin (n - 2),
          ((5 - 3 * x ⟨k.1 + 1, by omega⟩ - (x ⟨k.1 + 1, by omega⟩) ^ 2) *
              x ⟨k.1 + 1, by omega⟩ -
            x ⟨k.1, by omega⟩ - 3 * x ⟨k.1 + 2, by omega⟩ + 1) ^ 2) +
        ((5 - 3 * x ⟨n - 1, by omega⟩ - (x ⟨n - 1, by omega⟩) ^ 2) * x ⟨n - 1, by omega⟩ -
          x ⟨n - 2, by omega⟩ + 1) ^ 2 := by
  simp [ex2Obj, hn]

/-- Initial point `(-0.8, -0.8, ..., -0.8)^T` for Example 2 (`\label{UNCONEx-2}`). -/
noncomputable def ex2Init (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (-0.8 : ℝ))

/-- Definitional unfolding of `ex2Init`. -/
theorem ex2Init_def (n : ℕ) :
    ex2Init n = WithLp.toLp 2 (fun _ : Fin n ↦ (-0.8 : ℝ)) := rfl

@[simp]
theorem ex2Init_apply (n : ℕ) (i : Fin n) : ex2Init n i = -0.8 := rfl

/-- Nonnegativity of `ex2Obj n x`. -/
theorem ex2Obj_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ ex2Obj n x := by
  by_cases hn : 2 ≤ n
  · rw [ex2Obj_eq_of_two_le hn]
    exact add_nonneg
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (sq_nonneg _)
  · simp [ex2Obj, hn]

/-! ### Example 3 (`\label{UNCONEx-3}`): Extended Rosenbrock objective -/

/-- Extended Rosenbrock test objective `f(x) = ∑_{i=1}^{n-1} ((x_{i+1} - x_i^2)^2 + (1 - x_i)^2)`
(`\label{UNCONEx-3}`). -/
noncomputable def ex3Obj (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin (n - 1),
    ((x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2) ^ 2 + (1 - x ⟨i.1, by omega⟩) ^ 2)

/-- Definitional unfolding of `ex3Obj`. -/
theorem ex3Obj_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex3Obj n x = ∑ i : Fin (n - 1),
      ((x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2) ^ 2 +
        (1 - x ⟨i.1, by omega⟩) ^ 2) := rfl

/-- Initial point `(-1.2, -1.2, ..., -1.2)^T` for Example 3 (`\label{UNCONEx-3}`). -/
noncomputable def ex3Init (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (-1.2 : ℝ))

/-- Definitional unfolding of `ex3Init`. -/
theorem ex3Init_def (n : ℕ) :
    ex3Init n = WithLp.toLp 2 (fun _ : Fin n ↦ (-1.2 : ℝ)) := rfl

@[simp]
theorem ex3Init_apply (n : ℕ) (i : Fin n) : ex3Init n i = -1.2 := rfl

/-- All-ones global minimizer `(1, 1, ..., 1)^T` for Examples 3 and 5. -/
noncomputable def ex3Minimizer (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

/-- Definitional unfolding of `ex3Minimizer`. -/
theorem ex3Minimizer_def (n : ℕ) :
    ex3Minimizer n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := rfl

@[simp]
theorem ex3Minimizer_apply (n : ℕ) (i : Fin n) : ex3Minimizer n i = 1 := rfl

/-- Nonnegativity of `ex3Obj n x`. -/
theorem ex3Obj_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ ex3Obj n x :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `ex3Obj n` vanishes at `ex3Minimizer n`. -/
theorem ex3Obj_minimizer (n : ℕ) : ex3Obj n (ex3Minimizer n) = 0 := by
  simp [ex3Obj_def]

/-- `ex3Minimizer n` is a global minimizer of `ex3Obj n`. -/
theorem ex3Obj_minimizer_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex3Obj n (ex3Minimizer n) ≤ ex3Obj n x := by
  rw [ex3Obj_minimizer]
  exact ex3Obj_nonneg n x

/-- For `n ≠ 1`, `ex3Obj n x = 0` if and only if `x = ex3Minimizer n`. -/
theorem ex3Obj_eq_zero_iff {n : ℕ} (hn : n ≠ 1) (x : EuclideanSpace ℝ (Fin n)) :
    ex3Obj n x = 0 ↔ x = ex3Minimizer n := by
  constructor
  · intro hzero
    rw [ex3Obj_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))] at hzero
    ext ⟨j, hj⟩
    rw [ex3Minimizer_apply]
    induction j with
    | zero =>
      have h0 := hzero ⟨0, by omega⟩ (Finset.mem_univ _)
      have h1 : (1 - x ⟨0, hj⟩) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x ⟨1, by omega⟩ - (x ⟨0, hj⟩) ^ 2)]
      linarith [sq_eq_zero_iff.mp h1]
    | succ j ih =>
      have h0 := hzero ⟨j, by omega⟩ (Finset.mem_univ _)
      have h1 : (x ⟨j + 1, hj⟩ - (x ⟨j, by omega⟩) ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (1 - x ⟨j, by omega⟩)]
      have h2 := sq_eq_zero_iff.mp h1
      rw [ih (by omega)] at h2
      linarith
  · rintro rfl
    exact ex3Obj_minimizer n

/-! ### Example 4 (`\label{UNCONEx-4}`) and Preconditioning Equivalence -/

/-- Weighted separable exponential objective `f(x) = ∑_{i=1}^n (i / 10) (exp(x_i) - x_i)`
(`\label{UNCONEx-4}`). -/
noncomputable def ex4Obj (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (((i.1 + 1 : ℝ) / 10) * (Real.exp (x i) - x i))

/-- Definitional unfolding of `ex4Obj`. -/
theorem ex4Obj_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex4Obj n x = ∑ i : Fin n, (((i.1 + 1 : ℝ) / 10) * (Real.exp (x i) - x i)) := rfl

/-- Initial point `(0.3, 0.3, ..., 0.3)^T` for Example 4 (`\label{UNCONEx-4}`). -/
noncomputable def ex4Init (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (0.3 : ℝ))

/-- Definitional unfolding of `ex4Init`. -/
theorem ex4Init_def (n : ℕ) :
    ex4Init n = WithLp.toLp 2 (fun _ : Fin n ↦ (0.3 : ℝ)) := rfl

@[simp]
theorem ex4Init_apply (n : ℕ) (i : Fin n) : ex4Init n i = 0.3 := rfl

/-- Exact gradient map of `ex4Obj n` (`\eqref{UNCONEx-st}`). -/
noncomputable def ex4Grad (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ ((i.1 + 1 : ℝ) / 10) * (Real.exp (x i) - 1))

/-- Definitional unfolding of `ex4Grad`. -/
theorem ex4Grad_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex4Grad n x = WithLp.toLp 2 (fun i : Fin n ↦ ((i.1 + 1 : ℝ) / 10) * (Real.exp (x i) - 1)) :=
  rfl

@[simp]
theorem ex4Grad_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ex4Grad n x i = ((i.1 + 1 : ℝ) / 10) * (Real.exp (x i) - 1) := rfl

/-- Exact Fréchet gradient of `ex4Obj n` at any `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hasGradientAt_ex4Obj (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (ex4Obj n) (ex4Grad n x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
          ((i.1 + 1 : ℝ) / 10) * (Real.exp (y i) - y i))
        ((((i.1 + 1 : ℝ) / 10) * (Real.exp (x i) - 1)) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro i
    have hcoord := hasFDerivAt_coord_euclideanSpace x i
    have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (y i))
        (Real.exp (x i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (x i)).comp_hasFDerivAt x hcoord
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (y i) - y i)
        ((Real.exp (x i) - 1) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
      convert hexp.sub hcoord using 1
      ext v
      simp [sub_smul]
    simpa [mul_smul] using hsub.const_mul ((i.1 + 1 : ℝ) / 10)
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hterm i
  convert hsum using 1
  · ext y
    simp [ex4Obj_def]
  · ext v
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Diagonal preconditioning matrix `A = diag(1/10, 2/10, ..., n/10)` (`\eqref{UNCONEx-st}`). -/
noncomputable def ex4DiagMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n ↦ (i.1 + 1 : ℝ) / 10)

/-- Definitional unfolding of `ex4DiagMatrix`. -/
theorem ex4DiagMatrix_def (n : ℕ) :
    ex4DiagMatrix n = Matrix.diagonal (fun i : Fin n ↦ (i.1 + 1 : ℝ) / 10) := rfl

/-- Factorization `ex4Grad n x = A (ex1Grad n x)` (`\eqref{UNCONEx-st}`). -/
theorem ex4Grad_eq_toEuclideanLin (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex4Grad n x = Matrix.toEuclideanLin (ex4DiagMatrix n) (ex1Grad n x) := by
  ext i
  simp [ex4DiagMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Preconditioning equivalence `\eqref{UNCONEx-st}`–`\eqref{UNCONEx-st33}`:
`ex4Grad n x = 0 ↔ ex1Grad n x = 0`. -/
theorem ex4Grad_eq_zero_iff_ex1Grad_eq_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex4Grad n x = 0 ↔ ex1Grad n x = 0 := by
  constructor
  · intro h
    ext i
    have hi : ((i.1 + 1 : ℝ) / 10) * (Real.exp (x i) - 1) = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h
    have hpos : (i.1 + 1 : ℝ) / 10 ≠ 0 := by positivity
    simpa using mul_eq_zero.mp hi |>.resolve_left hpos
  · intro h
    rw [ex4Grad_eq_toEuclideanLin, h, map_zero]

/-! ### Example 5 (`\label{UNCONEx-5}`): Cubic Rosenbrock-type objective -/

/-- Cubic Rosenbrock-type test objective `f(x) = ∑_{i=1}^{n-1} ((x_{i+1} - x_i^3)^2 + (1 - x_i)^2)`
(`\label{UNCONEx-5}`). -/
noncomputable def ex5Obj (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin (n - 1),
    ((x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 3) ^ 2 + (1 - x ⟨i.1, by omega⟩) ^ 2)

/-- Definitional unfolding of `ex5Obj`. -/
theorem ex5Obj_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex5Obj n x = ∑ i : Fin (n - 1),
      ((x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 3) ^ 2 +
        (1 - x ⟨i.1, by omega⟩) ^ 2) := rfl

/-- Cyclic initial point `(-1, 2, 1, ..., -1, 2, 1)^T` for Example 5 (`\label{UNCONEx-5}`). -/
noncomputable def ex5Init (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦
    if i.1 % 3 = 0 then (-1 : ℝ) else if i.1 % 3 = 1 then 2 else 1)

/-- Definitional unfolding of `ex5Init`. -/
theorem ex5Init_def (n : ℕ) :
    ex5Init n = WithLp.toLp 2 (fun i : Fin n ↦
      if i.1 % 3 = 0 then (-1 : ℝ) else if i.1 % 3 = 1 then 2 else 1) := rfl

/-- Nonnegativity of `ex5Obj n x`. -/
theorem ex5Obj_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ ex5Obj n x :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `ex5Obj n` vanishes at `ex3Minimizer n`. -/
theorem ex5Obj_minimizer (n : ℕ) : ex5Obj n (ex3Minimizer n) = 0 := by
  simp [ex5Obj_def]

/-- For `n ≠ 1`, `ex5Obj n x = 0` if and only if `x = ex3Minimizer n`. -/
theorem ex5Obj_eq_zero_iff {n : ℕ} (hn : n ≠ 1) (x : EuclideanSpace ℝ (Fin n)) :
    ex5Obj n x = 0 ↔ x = ex3Minimizer n := by
  constructor
  · intro hzero
    rw [ex5Obj_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))] at hzero
    ext ⟨j, hj⟩
    rw [ex3Minimizer_apply]
    induction j with
    | zero =>
      have h0 := hzero ⟨0, by omega⟩ (Finset.mem_univ _)
      have h1 : (1 - x ⟨0, hj⟩) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x ⟨1, by omega⟩ - (x ⟨0, hj⟩) ^ 3)]
      linarith [sq_eq_zero_iff.mp h1]
    | succ j ih =>
      have h0 := hzero ⟨j, by omega⟩ (Finset.mem_univ _)
      have h1 : (x ⟨j + 1, hj⟩ - (x ⟨j, by omega⟩) ^ 3) ^ 2 = 0 := by
        nlinarith [sq_nonneg (1 - x ⟨j, by omega⟩)]
      have h2 := sq_eq_zero_iff.mp h1
      rw [ih (by omega)] at h2
      linarith
  · rintro rfl
    exact ex5Obj_minimizer n

/-! ### Example 6 (`\label{UNCONEx-6}`): Coupled trigonometric-quartic objective -/

/-- Coupled trigonometric-quartic objective on `ℝ^{2m}` (`\label{UNCONEx-6}`). -/
noncomputable def ex6Obj (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : ℝ :=
  ∑ i : Fin m,
    (((x ⟨2 * i.1, by omega⟩) ^ 2 + (x ⟨2 * i.1 + 1, by omega⟩) ^ 2 +
        x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩) ^ 2 +
      Real.sin (x ⟨2 * i.1, by omega⟩) ^ 2 + Real.cos (x ⟨2 * i.1 + 1, by omega⟩) ^ 2)

/-- Definitional unfolding of `ex6Obj`. -/
theorem ex6Obj_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    ex6Obj m x = ∑ i : Fin m,
      (((x ⟨2 * i.1, by omega⟩) ^ 2 + (x ⟨2 * i.1 + 1, by omega⟩) ^ 2 +
          x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩) ^ 2 +
        Real.sin (x ⟨2 * i.1, by omega⟩) ^ 2 + Real.cos (x ⟨2 * i.1 + 1, by omega⟩) ^ 2) := rfl

/-- Alternating initial point `(3, 0.1, ..., 3, 0.1)^T` for Example 6 (`\label{UNCONEx-6}`). -/
noncomputable def ex6Init (m : ℕ) : EuclideanSpace ℝ (Fin (2 * m)) :=
  WithLp.toLp 2 (fun j : Fin (2 * m) ↦ if j.1 % 2 = 0 then (3 : ℝ) else 0.1)

/-- Definitional unfolding of `ex6Init`. -/
theorem ex6Init_def (m : ℕ) :
    ex6Init m = WithLp.toLp 2 (fun j : Fin (2 * m) ↦ if j.1 % 2 = 0 then (3 : ℝ) else 0.1) := rfl

/-- Nonnegativity of `ex6Obj m x`. -/
theorem ex6Obj_nonneg (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) : 0 ≤ ex6Obj m x :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-! ### Example 7 (`\label{UNCONEx-8}` in TeX): Diagonal quadratic objective -/

/-- Diagonal matrix `A = diag(1, 2, ..., 100)` (`\label{UNCONEx-8}`). -/
noncomputable def ex8Matrix : Matrix (Fin 100) (Fin 100) ℝ :=
  Matrix.diagonal (fun i : Fin 100 ↦ (i.1 + 1 : ℝ))

/-- Definitional unfolding of `ex8Matrix`. -/
theorem ex8Matrix_def :
    ex8Matrix = Matrix.diagonal (fun i : Fin 100 ↦ (i.1 + 1 : ℝ)) := rfl

/-- Right-hand side vector `b = (1, 1, ..., 1)^T` in `ℝ^{100}` (`\label{UNCONEx-8}`). -/
noncomputable def ex8Rhs : EuclideanSpace ℝ (Fin 100) :=
  WithLp.toLp 2 (fun _ : Fin 100 ↦ (1 : ℝ))

/-- Definitional unfolding of `ex8Rhs`. -/
theorem ex8Rhs_def : ex8Rhs = WithLp.toLp 2 (fun _ : Fin 100 ↦ (1 : ℝ)) := rfl

/-- Zero initial approximation `x_0 = 0` for Example 7 (`\label{UNCONEx-8}`). -/
noncomputable def ex8Init : EuclideanSpace ℝ (Fin 100) := 0

/-- Convex quadratic objective `(1 / 2) ⟪x, A x⟫ - ⟪b, x⟫` (`\label{UNCONEx-8}`). -/
noncomputable def ex8Obj (x : EuclideanSpace ℝ (Fin 100)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin ex8Matrix x⟫_ℝ - ⟪ex8Rhs, x⟫_ℝ

/-- Definitional unfolding of `ex8Obj`. -/
theorem ex8Obj_def (x : EuclideanSpace ℝ (Fin 100)) :
    ex8Obj x = (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin ex8Matrix x⟫_ℝ - ⟪ex8Rhs, x⟫_ℝ := rfl

/-- `ex8Matrix` is symmetric positive definite (`Matrix.PosDef`). -/
theorem ex8Matrix_posDef : ex8Matrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, ex8Matrix_def, Matrix.diagonal_apply, star_trivial]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  · have hex : ∃ i : Fin 100, v i ≠ 0 := Function.ne_iff.mp hv
    obtain ⟨i₀, hi₀⟩ := hex
    simp only [dotProduct, star_trivial, ex8Matrix_def, Matrix.mulVec_diagonal]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
      nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
    · have hpos : (0 : ℝ) < (i₀.1 + 1 : ℝ) :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
      have hsq : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
      nlinarith

/-- Global convergence of `SS1` on Example 7 (`\label{UNCONEx-8}`): `ss1Iter` converges to the
exact solution `xStar = (1, 1/2, ..., 1/100)^T` from any `x₀`. -/
theorem tendsto_ss1Iter_ex8 (x₀ : EuclideanSpace ℝ (Fin 100)) :
    Tendsto
      (ss1Iter (fun y ↦ ex8Matrix.toEuclideanLin.toContinuousLinearMap y - ex8Rhs) x₀)
      atTop
      (nhds (WithLp.toLp 2 (fun i : Fin 100 ↦ ((i.1 + 1 : ℝ))⁻¹))) := by
  have hspd := Optimization.isSPD_toEuclideanCLM_of_posDef ex8Matrix_posDef
  have hcoerc : ∀ v : EuclideanSpace ℝ (Fin 100),
      1 * ‖v‖ ^ 2 ≤ ⟪v, ex8Matrix.toEuclideanLin.toContinuousLinearMap v⟫_ℝ := by
    intro v
    rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change v.ofLp i ^ 2 ≤ (Matrix.toEuclideanLin ex8Matrix v).ofLp i * v.ofLp i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, ex8Matrix_def,
      Matrix.mulVec_diagonal]
    have hi : (1 : ℝ) ≤ (i.1 + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
    nlinarith [sq_nonneg (v i)]
  have hstar :
      ex8Matrix.toEuclideanLin.toContinuousLinearMap
        (WithLp.toLp 2 (fun i : Fin 100 ↦ ((i.1 + 1 : ℝ))⁻¹)) = ex8Rhs := by
    ext i
    have hpos : (i.1 + 1 : ℝ) ≠ 0 := by positivity
    simp [ex8Matrix_def, ex8Rhs_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hpos]
  exact tendsto_ss1Iter_spd hspd zero_lt_one hcoerc hstar x₀

/-! ### Example 8 (`\label{UNCONEx-9}` in TeX): 1D discrete Dirichlet Laplacian -/

/-- 1D discrete Dirichlet Laplacian tridiagonal matrix with mesh `h = 11 / n`, diagonal `2 / h^2`,
and sub- and super-diagonal entries `-1 / h^2` (`\label{UNCONEx-9}`). -/
noncomputable def tridiagLaplacianMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  let h : ℝ := 11 / (n : ℝ)
  Matrix.of fun i j : Fin n ↦
    if i.1 = j.1 then 2 / h ^ 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 / h ^ 2
    else 0

/-- Definitional unfolding of `tridiagLaplacianMatrix`. -/
theorem tridiagLaplacianMatrix_def (n : ℕ) :
    tridiagLaplacianMatrix n =
      let h : ℝ := 11 / (n : ℝ)
      Matrix.of fun i j : Fin n ↦
        if i.1 = j.1 then 2 / h ^ 2
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 / h ^ 2
        else 0 := rfl

/-- `tridiagLaplacianMatrix n` is symmetric (`IsHermitian`). -/
theorem tridiagLaplacianMatrix_isHermitian (n : ℕ) :
    (tridiagLaplacianMatrix n).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tridiagLaplacianMatrix_def, Matrix.of_apply, star_trivial]
  by_cases hij : i.1 = j.1
  · simp [hij]
  · have hji : j.1 ≠ i.1 := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · have hadj' : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 := hadj.symm
      simp [hadj, hadj']
    · have hadj' : ¬(j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := fun h ↦ hadj h.symm
      simp [hadj, hadj']

private lemma tridiag_raw_energy : ∀ (n : ℕ) [NeZero n] (v : Fin n → ℝ),
    ∑ i : Fin n, v i * ∑ j : Fin n,
      (if i.1 = j.1 then (2 : ℝ)
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0) * v j =
      v ⟨0, NeZero.pos n⟩ ^ 2 +
        (∑ k : Fin (n - 1), (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2) +
        v ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ^ 2
  | 0, h, _ => False.elim (h.out rfl)
  | 1, _, v => by
    simp
    ring
  | m + 2, _, v => by
    have ih := tridiag_raw_energy (m + 1) (fun i : Fin (m + 1) ↦ v i.castSucc)
    rw [Fin.sum_univ_castSucc]
    have hsplit : ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 2),
          (if i.1 = j.1 then (2 : ℝ)
            else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0) * v j) =
          (∑ j : Fin (m + 1),
            (if i.1 = j.1 then (2 : ℝ)
              else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0) * v j.castSucc) +
            (if i.1 = m then -v (Fin.last (m + 1)) else 0) := by
      intro i
      rw [Fin.sum_univ_castSucc]
      congr 1
      simp only [Fin.val_last]
      by_cases him : i.1 = m
      · simp [him]
      · have h1 : i.1 ≠ m + 1 := by omega
        have h2 : ¬(i.1 + 1 = m + 1 ∨ m + 1 + 1 = i.1) := by omega
        simp only [him, h1, h2, ↓reduceIte, zero_mul]
    have hsum_cast :
        (∑ i : Fin (m + 1), v i.castSucc *
          ∑ j : Fin (m + 2),
            (if i.1 = j.1 then (2 : ℝ)
              else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0) * v j) =
        (∑ i : Fin (m + 1), v i.castSucc *
          ∑ j : Fin (m + 1),
            (if i.1 = j.1 then (2 : ℝ)
              else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0) * v j.castSucc) -
          v (Fin.last m).castSucc * v (Fin.last (m + 1)) := by
      simp_rw [hsplit, mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      have hsingle : (∑ i : Fin (m + 1),
          v i.castSucc * (if i.1 = m then -v (Fin.last (m + 1)) else 0)) =
          v (Fin.last m).castSucc * (-v (Fin.last (m + 1))) := by
        rw [Finset.sum_eq_single (Fin.last m)]
        · simp
        · intro b _ hb
          have hbm : b.1 ≠ m := fun h ↦ hb (Fin.ext h)
          simp [hbm]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      rw [hsingle]
      ring
    have hlast :
        v (Fin.last (m + 1)) * ∑ j : Fin (m + 2),
          (if (Fin.last (m + 1)).1 = j.1 then (2 : ℝ)
            else if (Fin.last (m + 1)).1 + 1 = j.1 ∨ j.1 + 1 = (Fin.last (m + 1)).1 then -1
            else 0) * v j =
        v (Fin.last (m + 1)) * (-v (Fin.last m).castSucc + 2 * v (Fin.last (m + 1))) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte]
      have hsub : (∑ j : Fin (m + 1),
          (if m + 1 = j.1 then (2 : ℝ)
            else if m + 1 + 1 = j.1 ∨ j.1 + 1 = m + 1 then -1 else 0) *
              v j.castSucc) = -v (Fin.last m).castSucc := by
        rw [Finset.sum_eq_single (Fin.last m)]
        · simp
        · intro b _ hb
          have hbm : b.1 ≠ m := fun h ↦ hb (Fin.ext h)
          have hne1 : m + 1 ≠ b.1 := by omega
          have hnot : ¬(m + 1 + 1 = b.1 ∨ b.1 + 1 = m + 1) := by omega
          simp only [hne1, hnot, ↓reduceIte, zero_mul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      rw [hsub]
    simp only [Fin.val_castSucc]
    rw [hsum_cast, ih, hlast]
    change _ = v ⟨0, by omega⟩ ^ 2 +
      (∑ k : Fin (m + 1), (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2) +
      v ⟨m + 2 - 1, by omega⟩ ^ 2
    conv_rhs => enter [1, 2]; rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_mk, Fin.last, Fin.val_castSucc]
    have hidx1 : (⟨1 + m - 1, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ := by ext; dsimp; omega
    have hidx2 : (⟨2 + m - 1, by omega⟩ : Fin (m + 2)) = ⟨1 + m, by omega⟩ := by ext; dsimp; omega
    ring_nf
    rw [hidx1, hidx2]
    abel_nf
    rw [mul_comm (v ⟨1 + m, by omega⟩ ^ 2) 2, two_mul, ← two_nsmul]
    ac_rfl

/-- Discrete Dirichlet energy identity for `tridiagLaplacianMatrix n` (`\label{UNCONEx-9}`). -/
theorem tridiagLaplacianMatrix_dotProduct_mulVec (n : ℕ) [NeZero n] (v : Fin n → ℝ) :
    star v ⬝ᵥ (tridiagLaplacianMatrix n *ᵥ v) =
      (1 / (11 / (n : ℝ)) ^ 2) *
        (v ⟨0, NeZero.pos n⟩ ^ 2 +
          (∑ k : Fin (n - 1), (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2) +
          v ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ^ 2) := by
  have hraw := tridiag_raw_energy n v
  rw [dotProduct, ← hraw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [star_trivial, Matrix.mulVec, dotProduct, tridiagLaplacianMatrix_def, Matrix.of_apply]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- For every `n ≥ 1`, `tridiagLaplacianMatrix n` is symmetric positive definite
(`Matrix.PosDef`, `\label{UNCONEx-9}`). -/
theorem tridiagLaplacianMatrix_posDef (n : ℕ) [NeZero n] :
    (tridiagLaplacianMatrix n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨tridiagLaplacianMatrix_isHermitian n, fun v hv ↦ ?_⟩
  rw [tridiagLaplacianMatrix_dotProduct_mulVec]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hc : 0 < 1 / (11 / (n : ℝ)) ^ 2 := by positivity
  refine mul_pos hc ?_
  have hnonneg : 0 ≤ v ⟨0, NeZero.pos n⟩ ^ 2 +
      (∑ k : Fin (n - 1), (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2) +
      v ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hzero' := hzero.symm
  have h0 : v ⟨0, NeZero.pos n⟩ = 0 := by
    have hsq : v ⟨0, NeZero.pos n⟩ ^ 2 = 0 := by
      nlinarith [Finset.sum_nonneg (s := Finset.univ)
        (f := fun k : Fin (n - 1) ↦ (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2)
        (fun _ _ ↦ sq_nonneg _),
        sq_nonneg (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩)]
    exact sq_eq_zero_iff.mp hsq
  have hsum_zero : ∑ k : Fin (n - 1),
      (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2 = 0 := by
    nlinarith [sq_nonneg (v ⟨0, NeZero.pos n⟩),
      Finset.sum_nonneg (s := Finset.univ)
        (f := fun k : Fin (n - 1) ↦ (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2)
        (fun _ _ ↦ sq_nonneg _),
      sq_nonneg (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩)]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_zero
  apply hv
  ext ⟨j, hj⟩
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hk := sq_eq_zero_iff.mp (hsum_zero ⟨j, by omega⟩ (Finset.mem_univ _))
    dsimp only at hk
    have hj0 : v ⟨j, by omega⟩ = 0 := ih (by omega)
    simp only [hj0, sub_zero] at hk
    exact hk

private lemma discrete_poincare_pointwise (n : ℕ) [NeZero n] (v : Fin n → ℝ)
    (j : ℕ) (hj : j < n) :
    v ⟨j, hj⟩ ^ 2 ≤
      (j + 1 : ℝ) *
        (v ⟨0, NeZero.pos n⟩ ^ 2 +
          ∑ k : Fin j,
            (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2) := by
  induction j with
  | zero => simp
  | succ m ih =>
    have hm_le := ih (by omega)
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    set S := v ⟨0, NeZero.pos n⟩ ^ 2 +
      ∑ k : Fin m, (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2
    set d := v ⟨m + 1, hj⟩ - v ⟨m, by omega⟩
    have hv_eq : v ⟨m + 1, hj⟩ = v ⟨m, by omega⟩ + d := by dsimp [d]; ring
    have hquad : (m + 1 : ℝ) * (v ⟨m, by omega⟩ + d) ^ 2 ≤
        (m + 2 : ℝ) * (v ⟨m, by omega⟩ ^ 2 + (m + 1 : ℝ) * d ^ 2) := by
      nlinarith [sq_nonneg (v ⟨m, by omega⟩ - (m + 1 : ℝ) * d)]
    have hstep : (m + 1 : ℝ) * v ⟨m + 1, hj⟩ ^ 2 ≤
        (m + 1 : ℝ) * ((m + 2 : ℝ) * (S + d ^ 2)) := by
      rw [hv_eq]
      nlinarith [hm_le]
    have hcancel : v ⟨m + 1, hj⟩ ^ 2 ≤ (m + 2 : ℝ) * (S + d ^ 2) :=
      le_of_mul_le_mul_left hstep hm_pos
    rw [Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_one]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith only [hcancel]

/-- Global convergence of `SS1` on the 1D discrete Dirichlet Laplacian system
`\label{UNCONEx-9}` (`b = A x^*`): for every `n ≥ 1` and any `x^*`, `x₀`, `ss1Iter` converges
globally to `x^*`. -/
theorem tendsto_ss1Iter_tridiagLaplacian (n : ℕ) [NeZero n]
    (xStar x₀ : EuclideanSpace ℝ (Fin n)) :
    let A := (tridiagLaplacianMatrix n).toEuclideanLin.toContinuousLinearMap
    Tendsto (ss1Iter (fun y ↦ A y - A xStar) x₀) atTop (nhds xStar) := by
  dsimp only
  have hspd := Optimization.isSPD_toEuclideanCLM_of_posDef (tridiagLaplacianMatrix_posDef n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let μ : ℝ := (1 / (11 / (n : ℝ)) ^ 2) / (n : ℝ) ^ 2
  have hμ_pos : 0 < μ := by positivity
  have hcoerc : ∀ v : EuclideanSpace ℝ (Fin n),
      μ * ‖v‖ ^ 2 ≤ ⟪v, (tridiagLaplacianMatrix n).toEuclideanLin.toContinuousLinearMap v⟫_ℝ := by
    intro v
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Real.norm_eq_abs, sq_abs]
    change μ * ∑ x, v.ofLp x ^ 2 ≤
      (Matrix.toEuclideanLin (tridiagLaplacianMatrix n) v).ofLp ⬝ᵥ star v.ofLp
    rw [dotProduct_comm]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [tridiagLaplacianMatrix_dotProduct_mulVec]
    set E := v.ofLp ⟨0, NeZero.pos n⟩ ^ 2 +
      (∑ k : Fin (n - 1), (v.ofLp ⟨k.1 + 1, by omega⟩ - v.ofLp ⟨k.1, by omega⟩) ^ 2) +
      v.ofLp ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ^ 2
    have hE_nonneg : 0 ≤ E :=
      add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)
    have hpt : ∀ j : Fin n, v.ofLp j ^ 2 ≤ (n : ℝ) * E := by
      intro ⟨j, hj⟩
      have hp := discrete_poincare_pointwise n v.ofLp j hj
      have hj_le : (j + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
      let f : ℕ → ℝ := fun k ↦
        if hk : k < n - 1 then (v.ofLp ⟨k + 1, by omega⟩ - v.ofLp ⟨k, by omega⟩) ^ 2 else 0
      have hsum_j :
          (∑ k : Fin j, (v.ofLp ⟨k.1 + 1, by omega⟩ - v.ofLp ⟨k.1, by omega⟩) ^ 2) =
            ∑ k ∈ Finset.range j, f k := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun ⟨k, hk0⟩ _ ↦ ?_
        have hkn : k < n - 1 := by omega
        dsimp [f]; split_ifs; rfl
      have hsum_n :
          (∑ k : Fin (n - 1), (v.ofLp ⟨k.1 + 1, by omega⟩ - v.ofLp ⟨k.1, by omega⟩) ^ 2) =
            ∑ k ∈ Finset.range (n - 1), f k := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun ⟨k, hk0⟩ _ ↦ ?_
        dsimp [f]; split_ifs; rfl
      have hrange_le : ∑ k ∈ Finset.range j, f k ≤ ∑ k ∈ Finset.range (n - 1), f k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun k _ _ ↦ by dsimp [f]; split_ifs <;> positivity)
      have hS_le :
          v.ofLp ⟨0, NeZero.pos n⟩ ^ 2 +
            (∑ k : Fin j, (v.ofLp ⟨k.1 + 1, by omega⟩ - v.ofLp ⟨k.1, by omega⟩) ^ 2) ≤ E := by
        dsimp [E]; rw [hsum_j, hsum_n]
        linarith only [hrange_le, sq_nonneg (v.ofLp ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩)]
      nlinarith
    have hsum_le : (∑ j : Fin n, v.ofLp j ^ 2) ≤ (n : ℝ) ^ 2 * E := by
      calc
        (∑ j : Fin n, v.ofLp j ^ 2) ≤ ∑ _j : Fin n, (n : ℝ) * E :=
          Finset.sum_le_sum fun j _ ↦ hpt j
        _ = (n : ℝ) ^ 2 * E := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    dsimp [μ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < 1 / (11 / (n : ℝ)) ^ 2 by positivity]
  exact tendsto_ss1Iter_spd hspd hμ_pos hcoerc rfl x₀

end BenchmarkExamples

end Papers.arxiv_2604_21526
