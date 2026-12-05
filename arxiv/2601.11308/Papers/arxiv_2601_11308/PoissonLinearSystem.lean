module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferhat Sindy, Annalisa Buffa, Marco
   Picasso, "A Recovery-Based Error Indicator for Finite Difference Methods", arXiv:2601.11308,
   https://arxiv.org/abs/2601.11308, DOI: https://doi.org/10.1007/s10915-026-03514-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2601_11308.PoissonProblem

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Data.Finset.Max

/-!
# 2D Poisson FD Linear System, Discrete Maximum Principle, and Unconditional `H^1` Convergence

Formalizes the `N^2 × N^2` finite-difference linear system `A^{(r+1)} u = f + b` from
`arXiv:2601.11308` (`ex_article.tex` §3.1 `L169-206` and §4.1 `L373-385`), the explicit
classical second-order 5-point discretization `A^{(2)}`, its symmetry, strict positive
definiteness, invertibility, and discrete comparison/maximum principle, together with an
unconditional `O((N + 1)^{-2})` nodal convergence proof (`eq:1D_Poisson:FDM_estimate` for `r = 1`)
and unconditional `O(h)` `H^1` convergence for the interpolated `Q_1` reconstruction `u_h`:

1. **Column-major interior grid indexing and `N^2` linear system** (`eq:1D_Poisson:linsys_2`):
   `poissonInteriorIdxEquiv`, `poissonPackInterior`, `poissonLoadVec`, and
   `IsPoissonFDLinearSystem`.
2. **Classical second-order 5-point FD stencil, matrix `A^{(2)}`, and equivalence**:
   `poissonSecondOrderStencil`, `poissonSecondOrderMatrix`, `poissonSecondOrderBoundaryVec`, and
   `isPoissonFDLinearSystem_secondOrder_iff`.
3. **Matrix properties and unique discrete solution**: `isSymm_poissonSecondOrderMatrix`,
   `posDef_poissonSecondOrderMatrix`, `ker_mulVecLin_poissonSecondOrderMatrix`,
   `isUnit_poissonSecondOrderMatrix`, `isUnit_det_poissonSecondOrderMatrix`,
   `det_pos_poissonSecondOrderMatrix`, `poissonSecondOrderSol`, and `poissonSecondOrderSol_unique`.
4. **Discrete comparison and maximum principle**: `poisson_secondOrder_discrete_comparison` and
   `poisson_secondOrder_discrete_max_bound`.
5. **Truncation error, unconditional nodal convergence, and end-to-end `H^1` convergence**:
   `poissonSecondOrderStencil_truncation_bound`, `poisson_secondOrder_nodal_convergence`,
   `poisson_secondOrder_unconditional_h1_convergence`, and `poisson_secondOrder_sol_h1_convergence`.
6. **Non-vacuity witness**: `exists_poissonSecondOrder_ex1_witness` on `poissonEx1Sol`.

## Source correspondence

* `ex_article.tex` (`arXiv:2601.11308`):
  - `eq:1D_Poisson:linsys_2` (`L170-173`): Section 1.
  - Second-order 5-point scheme (`L170-176`, `L373-374`): Sections 2–4.
  - `eq:1D_Poisson:FDM_estimate` (`L174-176`) & Proposition `thm:convergence_bounds` (`L194-206`):
    Section 5 (`r = 1`).
  - Numerical example 1 (`L381-385`): Section 6.

## Formalization Notes

None (see `README.md#formalization-notes` for paper-wide statement notes).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Matrix

namespace Papers.arxiv_2601_11308

/-! ### 1. Column-Major Interior Grid Indexing and `N^2` Linear System -/

/-- Column-major bijection `(Fin N × Fin N) ≃ Fin (N ^ 2)` ordering interior grid coordinates
`(i + 1, j + 1)` as `(u_{11}, ..., u_{N1}, u_{12}, ..., u_{NN})` via `(i, j) ↦ i + N * j`. -/
def poissonInteriorIdxEquiv (N : ℕ) : (Fin N × Fin N) ≃ Fin (N ^ 2) where
  toFun p := ⟨p.1.1 + N * p.2.1, by
    have h1 : p.1.1 < N := p.1.2
    have h2 : p.2.1 + 1 ≤ N := p.2.2
    calc p.1.1 + N * p.2.1 < N + N * p.2.1 := Nat.add_lt_add_right h1 _
      _ = N * (p.2.1 + 1) := by ring
      _ ≤ N * N := Nat.mul_le_mul_left N h2
      _ = N ^ 2 := (sq N).symm⟩
  invFun k :=
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0
      exact Nat.not_lt_zero _ k.2
    (⟨k.1 % N, Nat.mod_lt _ hN⟩, ⟨k.1 / N, Nat.div_lt_of_lt_mul (by rw [← sq]; exact k.2)⟩)
  left_inv p := by
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) p.1.2
    ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.2]
    · simp [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt p.1.2]
  right_inv k := by
    ext
    simp [Nat.mod_add_div]

@[simp]
theorem poissonInteriorIdxEquiv_apply (N : ℕ) (i j : Fin N) :
    (poissonInteriorIdxEquiv N (i, j)).1 = i.1 + N * j.1 := by rfl

@[simp]
theorem poissonInteriorIdxEquiv_symm_fst (N : ℕ) (k : Fin (N ^ 2)) :
    ((poissonInteriorIdxEquiv N).symm k).1.1 = k.1 % N := by rfl

@[simp]
theorem poissonInteriorIdxEquiv_symm_snd (N : ℕ) (k : Fin (N ^ 2)) :
    ((poissonInteriorIdxEquiv N).symm k).2.1 = k.1 / N := by rfl

/-- Column-major packing of interior finite-difference values `{u_{i,j}}_{1 ≤ i, j ≤ N}` into
`ℝ^{N^2}`. -/
def poissonPackInterior (N : ℕ) (u_fd : ℕ → ℕ → ℝ) : Fin (N ^ 2) → ℝ :=
  fun k ↦
    let p := (poissonInteriorIdxEquiv N).symm k
    u_fd (p.1.1 + 1) (p.2.1 + 1)

theorem poissonPackInterior_def (N : ℕ) (u_fd : ℕ → ℕ → ℝ) :
    poissonPackInterior N u_fd =
      fun k ↦
        let p := (poissonInteriorIdxEquiv N).symm k
        u_fd (p.1.1 + 1) (p.2.1 + 1) := by rfl

@[simp]
theorem poissonPackInterior_apply (N : ℕ) (u_fd : ℕ → ℕ → ℝ) (i j : Fin N) :
    poissonPackInterior N u_fd (poissonInteriorIdxEquiv N (i, j)) =
      u_fd (i.1 + 1) (j.1 + 1) := by
  dsimp [poissonPackInterior]
  rw [Equiv.symm_apply_apply]

/-- Column-major interior load vector `f = (f_{11}, ..., f_{N1}, f_{12}, ..., f_{NN})^T ∈ ℝ^{N^2}`
evaluated at interior grid points `poissonGridPoint N (i + 1) (j + 1)`. -/
def poissonLoadVec (N : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Fin (N ^ 2) → ℝ :=
  fun k ↦
    let p := (poissonInteriorIdxEquiv N).symm k
    f (poissonGridPoint N (p.1.1 + 1) (p.2.1 + 1))

theorem poissonLoadVec_def (N : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    poissonLoadVec N f =
      fun k ↦
        let p := (poissonInteriorIdxEquiv N).symm k
        f (poissonGridPoint N (p.1.1 + 1) (p.2.1 + 1)) := by rfl

@[simp]
theorem poissonLoadVec_apply (N : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin N) :
    poissonLoadVec N f (poissonInteriorIdxEquiv N (i, j)) =
      f (poissonGridPoint N (i.1 + 1) (j.1 + 1)) := by
  dsimp [poissonLoadVec]
  rw [Equiv.symm_apply_apply]

/-- Finite-difference linear system `A u = f + b` (`eq:1D_Poisson:linsys_2`) for interior nodal
unknowns `poissonPackInterior N u_fd ∈ ℝ^{N^2}`. -/
def IsPoissonFDLinearSystem (N : ℕ) (A : Matrix (Fin (N ^ 2)) (Fin (N ^ 2)) ℝ)
    (b_vec : Fin (N ^ 2) → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u_fd : ℕ → ℕ → ℝ) : Prop :=
  A *ᵥ poissonPackInterior N u_fd = poissonLoadVec N f + b_vec

@[simp]
theorem isPoissonFDLinearSystem_iff (N : ℕ) (A : Matrix (Fin (N ^ 2)) (Fin (N ^ 2)) ℝ)
    (b_vec : Fin (N ^ 2) → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (u_fd : ℕ → ℕ → ℝ) :
    IsPoissonFDLinearSystem N A b_vec f u_fd ↔
      A *ᵥ poissonPackInterior N u_fd = poissonLoadVec N f + b_vec := by rfl

/-! ### 2. Classical Second-Order 5-Point FD Stencil, Matrix `A^{(2)}`, and Equivalence -/

/-- Classical second-order 5-point discrete negative Laplacian at grid index `(i, j)` with uniform
spacing `Δx = poissonGridStep N = 1 / (N + 1)`. -/
def poissonSecondOrderStencil (N : ℕ) (u_fd : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ((-u_fd (i - 1) j + 2 * u_fd i j - u_fd (i + 1) j) +
    (-u_fd i (j - 1) + 2 * u_fd i j - u_fd i (j + 1))) / (poissonGridStep N) ^ 2

@[simp]
theorem poissonSecondOrderStencil_apply (N : ℕ) (u_fd : ℕ → ℕ → ℝ) (i j : ℕ) :
    poissonSecondOrderStencil N u_fd i j =
      ((-u_fd (i - 1) j + 2 * u_fd i j - u_fd (i + 1) j) +
        (-u_fd i (j - 1) + 2 * u_fd i j - u_fd i (j + 1))) / (poissonGridStep N) ^ 2 := by rfl

private lemma poissonSecondOrderStencil_sub (N : ℕ) (u₁ u₂ : ℕ → ℕ → ℝ) (i j : ℕ) :
    poissonSecondOrderStencil N (fun a b ↦ u₁ a b - u₂ a b) i j =
      poissonSecondOrderStencil N u₁ i j - poissonSecondOrderStencil N u₂ i j := by
  simp only [poissonSecondOrderStencil_apply]
  ring

private def tridiag1D (N : ℕ) (a b : Fin N) : ℝ :=
  if a = b then 2 else if a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 then -1 else 0

private lemma tridiag1D_symm (N : ℕ) (a b : Fin N) : tridiag1D N a b = tridiag1D N b a := by
  dsimp [tridiag1D]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, Ne.symm hab, or_comm]

/-- Classical second-order 5-point finite-difference matrix `A^{(2)} ∈ ℝ^{N^2 × N^2}` on the
column-major interior grid `{1, ..., N}^2`, with `4 / Δx^2` on the diagonal, `-1 / Δx^2` on
4-connected grid neighbors, and `0` elsewhere. -/
def poissonSecondOrderMatrix (N : ℕ) : Matrix (Fin (N ^ 2)) (Fin (N ^ 2)) ℝ :=
  Matrix.of fun k l ↦
    let p := (poissonInteriorIdxEquiv N).symm k
    let q := (poissonInteriorIdxEquiv N).symm l
    if p = q then 4 / (poissonGridStep N) ^ 2
    else if (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
        (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) then
      -(1 / (poissonGridStep N) ^ 2)
    else 0

theorem poissonSecondOrderMatrix_def (N : ℕ) :
    poissonSecondOrderMatrix N =
      Matrix.of fun k l ↦
        let p := (poissonInteriorIdxEquiv N).symm k
        let q := (poissonInteriorIdxEquiv N).symm l
        if p = q then 4 / (poissonGridStep N) ^ 2
        else if (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
            (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) then
          -(1 / (poissonGridStep N) ^ 2)
        else 0 := by rfl

@[simp]
theorem poissonSecondOrderMatrix_apply (N : ℕ) (i₁ j₁ i₂ j₂ : Fin N) :
    poissonSecondOrderMatrix N
        (poissonInteriorIdxEquiv N (i₁, j₁)) (poissonInteriorIdxEquiv N (i₂, j₂)) =
      if i₁ = i₂ ∧ j₁ = j₂ then 4 / (poissonGridStep N) ^ 2
      else if (i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)) ∨
          (j₁ = j₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)) then
        -(1 / (poissonGridStep N) ^ 2)
      else 0 := by
  dsimp [poissonSecondOrderMatrix]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  dsimp only
  simp only [Prod.mk.injEq]

/-- Characterization of entries of `poissonSecondOrderMatrix N` via the `ℓ¹` grid distance
`|i₁ - i₂| + |j₁ - j₂|`: `4 / Δx^2` at distance `0`, `-1 / Δx^2` at distance `1`, and `0`
otherwise. -/
theorem poissonSecondOrderMatrix_apply_abs_diff (N : ℕ) (i₁ j₁ i₂ j₂ : Fin N) :
    poissonSecondOrderMatrix N
        (poissonInteriorIdxEquiv N (i₁, j₁)) (poissonInteriorIdxEquiv N (i₂, j₂)) =
      if i₁ = i₂ ∧ j₁ = j₂ then 4 / (poissonGridStep N) ^ 2
      else if |(i₁.1 : ℤ) - (i₂.1 : ℤ)| + |(j₁.1 : ℤ) - (j₂.1 : ℤ)| = 1 then
        -(1 / (poissonGridStep N) ^ 2)
      else 0 := by
  rw [poissonSecondOrderMatrix_apply]
  have hiff :
      ((i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)) ∨
        (j₁ = j₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1))) ↔
      |(i₁.1 : ℤ) - (i₂.1 : ℤ)| + |(j₁.1 : ℤ) - (j₂.1 : ℤ)| = 1 := by
    simp only [Fin.ext_iff]
    constructor
    · rintro (⟨h, h' | h'⟩ | ⟨h, h' | h'⟩)
      · rw [h, sub_self, abs_zero, zero_add, abs_eq zero_le_one]; omega
      · rw [h, sub_self, abs_zero, zero_add, abs_eq zero_le_one]; omega
      · rw [h, sub_self, abs_zero, add_zero, abs_eq zero_le_one]; omega
      · rw [h, sub_self, abs_zero, add_zero, abs_eq zero_le_one]; omega
    · intro h
      by_cases hi : i₁.1 = i₂.1
      · left; refine ⟨hi, ?_⟩
        rw [hi, sub_self, abs_zero, zero_add, abs_eq zero_le_one] at h
        omega
      · right
        by_cases hj : j₁.1 = j₂.1
        · refine ⟨hj, ?_⟩
          rw [hj, sub_self, abs_zero, add_zero, abs_eq zero_le_one] at h
          omega
        · exfalso
          have hi1 : (1 : ℤ) ≤ |(i₁.1 : ℤ) - (i₂.1 : ℤ)| := by
            rcases lt_or_gt_of_ne (by omega : (i₁.1 : ℤ) ≠ i₂.1) with hlt | hlt
            · rw [abs_of_neg (sub_neg.mpr hlt)]; omega
            · rw [abs_of_pos (sub_pos.mpr hlt)]; omega
          have hj1 : (1 : ℤ) ≤ |(j₁.1 : ℤ) - (j₂.1 : ℤ)| := by
            rcases lt_or_gt_of_ne (by omega : (j₁.1 : ℤ) ≠ j₂.1) with hlt | hlt
            · rw [abs_of_neg (sub_neg.mpr hlt)]; omega
            · rw [abs_of_pos (sub_pos.mpr hlt)]; omega
          linarith
  by_cases heq : i₁ = i₂ ∧ j₁ = j₂
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    by_cases hnbr : (i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)) ∨
        (j₁ = j₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1))
    · simp [hnbr, hiff.mp hnbr]
    · have hnbr' : |(i₁.1 : ℤ) - (i₂.1 : ℤ)| + |(j₁.1 : ℤ) - (j₂.1 : ℤ)| ≠ 1 :=
        fun hc ↦ hnbr (hiff.mpr hc)
      simp [hnbr, hnbr']

private lemma poissonSecondOrderMatrix_entry_eq_kroneckerSum (N : ℕ) (i₁ j₁ i₂ j₂ : Fin N) :
    poissonSecondOrderMatrix N
        (poissonInteriorIdxEquiv N (i₁, j₁)) (poissonInteriorIdxEquiv N (i₂, j₂)) =
      (1 / (poissonGridStep N) ^ 2) *
        ((if j₁ = j₂ then tridiag1D N i₁ i₂ else 0) +
         (if i₁ = i₂ then tridiag1D N j₁ j₂ else 0)) := by
  rw [poissonSecondOrderMatrix_apply]
  dsimp [tridiag1D]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  · subst hi; subst hj; simp only [and_self, ↓reduceIte]; ring
  · subst hi
    simp only [hj, and_false, true_and, false_and, or_false, ↓reduceIte, zero_add]
    split_ifs <;> ring
  · subst hj
    simp only [hi, true_and, false_and, false_or, ↓reduceIte, add_zero]
    split_ifs <;> ring
  · simp only [hi, hj, and_self, false_and, or_self, ↓reduceIte, add_zero, mul_zero]

/-- Dirichlet boundary load vector `b ∈ ℝ^{N^2}` for the second-order 5-point scheme, collecting
`(1 / Δx^2) * g(...)` from adjacent boundary nodes `i = 0`, `i = N + 1`, `j = 0`, `j = N + 1`. -/
def poissonSecondOrderBoundaryVec (N : ℕ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Fin (N ^ 2) → ℝ :=
  fun k ↦
    let p := (poissonInteriorIdxEquiv N).symm k
    let i := p.1.1
    let j := p.2.1
    let invH2 : ℝ := 1 / (poissonGridStep N) ^ 2
    ((if i = 0 then invH2 * g (poissonGridPoint N 0 (j + 1)) else 0) +
     (if i + 1 = N then invH2 * g (poissonGridPoint N (N + 1) (j + 1)) else 0)) +
    ((if j = 0 then invH2 * g (poissonGridPoint N (i + 1) 0) else 0) +
     (if j + 1 = N then invH2 * g (poissonGridPoint N (i + 1) (N + 1)) else 0))

theorem poissonSecondOrderBoundaryVec_def (N : ℕ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    poissonSecondOrderBoundaryVec N g =
      fun k ↦
        let p := (poissonInteriorIdxEquiv N).symm k
        let i := p.1.1
        let j := p.2.1
        let invH2 : ℝ := 1 / (poissonGridStep N) ^ 2
        ((if i = 0 then invH2 * g (poissonGridPoint N 0 (j + 1)) else 0) +
         (if i + 1 = N then invH2 * g (poissonGridPoint N (N + 1) (j + 1)) else 0)) +
        ((if j = 0 then invH2 * g (poissonGridPoint N (i + 1) 0) else 0) +
         (if j + 1 = N then invH2 * g (poissonGridPoint N (i + 1) (N + 1)) else 0)) := by rfl

@[simp]
theorem poissonSecondOrderBoundaryVec_apply (N : ℕ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (i j : Fin N) :
    poissonSecondOrderBoundaryVec N g (poissonInteriorIdxEquiv N (i, j)) =
      ((if i.1 = 0 then
          (1 / (poissonGridStep N) ^ 2) * g (poissonGridPoint N 0 (j.1 + 1)) else 0) +
       (if i.1 + 1 = N then
          (1 / (poissonGridStep N) ^ 2) * g (poissonGridPoint N (N + 1) (j.1 + 1)) else 0)) +
      ((if j.1 = 0 then
          (1 / (poissonGridStep N) ^ 2) * g (poissonGridPoint N (i.1 + 1) 0) else 0) +
       (if j.1 + 1 = N then
          (1 / (poissonGridStep N) ^ 2) * g (poissonGridPoint N (i.1 + 1) (N + 1)) else 0)) := by
  dsimp [poissonSecondOrderBoundaryVec]
  rw [Equiv.symm_apply_apply]

private lemma sum_tridiag1D_mul (N : ℕ) (a : Fin N) (w : Fin N → ℝ) :
    ∑ b : Fin N, tridiag1D N a b * w b =
      2 * w a -
        (if h : 0 < a.1 then w ⟨a.1 - 1, by omega⟩ else 0) -
        (if h : a.1 + 1 < N then w ⟨a.1 + 1, h⟩ else 0) := by
  have hpt : ∀ b : Fin N, tridiag1D N a b * w b =
      (if b = a then 2 * w a else 0) +
      (if b.1 + 1 = a.1 then -w b else 0) +
      (if a.1 + 1 = b.1 then -w b else 0) := fun b ↦ by
    dsimp [tridiag1D]
    by_cases hba : b = a
    · subst hba
      simp
    · have hab : a ≠ b := Ne.symm hba
      by_cases hprev : b.1 + 1 = a.1
      · have hnext : ¬ (a.1 + 1 = b.1) := by omega
        simp [hab, hba, hprev, hnext]
      · by_cases hnext : a.1 + 1 = b.1
        · simp [hab, hba, hprev, hnext]
        · simp [hab, hba, hprev, hnext]
  simp_rw [hpt, Finset.sum_add_distrib]
  have h0 : (∑ b : Fin N, if b = a then 2 * w a else 0) = 2 * w a := by
    simp
  have hprev : (∑ b : Fin N, if b.1 + 1 = a.1 then -w b else 0) =
      if h : 0 < a.1 then -w ⟨a.1 - 1, by omega⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨a.1 - 1, by omega⟩]
      · split_ifs with heq
        · rfl
        · exfalso; dsimp at heq; omega
      · intro b _ hb
        split_ifs with heq
        · exfalso; exact hb (Fin.ext (by dsimp; omega))
        · rfl
      · simp
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with heq
      · exfalso; omega
      · rfl
  have hnext : (∑ b : Fin N, if a.1 + 1 = b.1 then -w b else 0) =
      if h : a.1 + 1 < N then -w ⟨a.1 + 1, h⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨a.1 + 1, h⟩]
      · split_ifs with heq
        · rfl
        · exfalso; dsimp at heq; omega
      · intro b _ hb
        split_ifs with heq
        · exfalso; exact hb (Fin.ext (by dsimp; omega))
        · rfl
      · simp
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with heq
      · exfalso; exact h (heq ▸ b.2)
      · rfl
  rw [h0, hprev, hnext]
  split_ifs <;> ring

private lemma mulVec_poissonSecondOrderMatrix_apply (N : ℕ) (v : Fin (N ^ 2) → ℝ) (i j : Fin N) :
    (poissonSecondOrderMatrix N *ᵥ v) (poissonInteriorIdxEquiv N (i, j)) =
      (1 / (poissonGridStep N) ^ 2) *
        (4 * v (poissonInteriorIdxEquiv N (i, j)) -
          (if h : 0 < i.1 then v (poissonInteriorIdxEquiv N (⟨i.1 - 1, by omega⟩, j)) else 0) -
          (if h : i.1 + 1 < N then v (poissonInteriorIdxEquiv N (⟨i.1 + 1, h⟩, j)) else 0) -
          (if h : 0 < j.1 then v (poissonInteriorIdxEquiv N (i, ⟨j.1 - 1, by omega⟩)) else 0) -
          (if h : j.1 + 1 < N then v (poissonInteriorIdxEquiv N (i, ⟨j.1 + 1, h⟩)) else 0)) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (poissonInteriorIdxEquiv N),
    Fintype.sum_prod_type]
  have hterm : ∀ i₂ j₂ : Fin N,
      poissonSecondOrderMatrix N
          (poissonInteriorIdxEquiv N (i, j)) (poissonInteriorIdxEquiv N (i₂, j₂)) *
        v (poissonInteriorIdxEquiv N (i₂, j₂)) =
      (1 / (poissonGridStep N) ^ 2) *
        ((if j = j₂ then tridiag1D N i i₂ * v (poissonInteriorIdxEquiv N (i₂, j₂)) else 0) +
         (if i = i₂ then tridiag1D N j j₂ * v (poissonInteriorIdxEquiv N (i₂, j₂)) else 0)) :=
    fun i₂ j₂ ↦ by
      rw [poissonSecondOrderMatrix_entry_eq_kroneckerSum]
      split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hx :
      (∑ i₂ : Fin N, ∑ j₂ : Fin N,
          if j = j₂ then tridiag1D N i i₂ * v (poissonInteriorIdxEquiv N (i₂, j₂)) else 0) =
        ∑ i₂ : Fin N, tridiag1D N i i₂ * v (poissonInteriorIdxEquiv N (i₂, j)) := by
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp
  have hy :
      (∑ i₂ : Fin N, ∑ j₂ : Fin N,
          if i = i₂ then tridiag1D N j j₂ * v (poissonInteriorIdxEquiv N (i₂, j₂)) else 0) =
        ∑ j₂ : Fin N, tridiag1D N j j₂ * v (poissonInteriorIdxEquiv N (i, j₂)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    simp
  rw [hx, hy, sum_tridiag1D_mul, sum_tridiag1D_mul]
  ring

/-- Equivalence between the `N^2 × N^2` second-order linear system
`A^{(2)} u = f + b` and the pointwise 5-point stencil equations
`poissonSecondOrderStencil N u_fd i j = f (x_{1,i}, x_{2,j})` at all interior nodes `1 ≤ i, j ≤ N`,
assuming `u_fd` matches the Dirichlet data `g` on the boundary of `{0, ..., N + 1}^2`. -/
theorem isPoissonFDLinearSystem_secondOrder_iff (N : ℕ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u_fd : ℕ → ℕ → ℝ)
    (hbc : ∀ i ≤ N + 1, ∀ j ≤ N + 1,
      (i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) →
        u_fd i j = g (poissonGridPoint N i j)) :
    IsPoissonFDLinearSystem N (poissonSecondOrderMatrix N)
        (poissonSecondOrderBoundaryVec N g) f u_fd ↔
      ∀ i, 1 ≤ i → i ≤ N → ∀ j, 1 ≤ j → j ≤ N →
        poissonSecondOrderStencil N u_fd i j = f (poissonGridPoint N i j) := by
  rw [isPoissonFDLinearSystem_iff]
  have hrow : ∀ i j : Fin N,
      (poissonSecondOrderMatrix N *ᵥ poissonPackInterior N u_fd)
          (poissonInteriorIdxEquiv N (i, j)) -
        poissonSecondOrderBoundaryVec N g (poissonInteriorIdxEquiv N (i, j)) =
      poissonSecondOrderStencil N u_fd (i.1 + 1) (j.1 + 1) := by
    intro i j
    rw [mulVec_poissonSecondOrderMatrix_apply, poissonSecondOrderBoundaryVec_apply,
      poissonSecondOrderStencil_apply]
    simp only [poissonPackInterior_apply, Nat.add_sub_cancel]
    have hl : (if h : 0 < i.1 then u_fd (i.1 - 1 + 1) (j.1 + 1) else 0) +
        (if i.1 = 0 then g (poissonGridPoint N 0 (j.1 + 1)) else 0) = u_fd i.1 (j.1 + 1) := by
      split_ifs with h1 h2 h2
      · omega
      · rw [Nat.sub_add_cancel h1, add_zero]
      · rw [zero_add, h2]
        exact (hbc 0 (by omega) (j.1 + 1) (by omega) (Or.inl rfl)).symm
      · omega
    have hr : (if h : i.1 + 1 < N then u_fd (i.1 + 1 + 1) (j.1 + 1) else 0) +
        (if i.1 + 1 = N then g (poissonGridPoint N (N + 1) (j.1 + 1)) else 0) =
        u_fd (i.1 + 2) (j.1 + 1) := by
      split_ifs with h1 h2 h2
      · omega
      · rw [add_zero]
      · rw [zero_add, show i.1 + 2 = N + 1 by omega]
        exact (hbc (N + 1) le_rfl (j.1 + 1) (by omega) (Or.inr (Or.inl rfl))).symm
      · omega
    have hb : (if h : 0 < j.1 then u_fd (i.1 + 1) (j.1 - 1 + 1) else 0) +
        (if j.1 = 0 then g (poissonGridPoint N (i.1 + 1) 0) else 0) = u_fd (i.1 + 1) j.1 := by
      split_ifs with h1 h2 h2
      · omega
      · rw [Nat.sub_add_cancel h1, add_zero]
      · rw [zero_add, h2]
        exact (hbc (i.1 + 1) (by omega) 0 (by omega) (Or.inr (Or.inr (Or.inl rfl)))).symm
      · omega
    have ht : (if h : j.1 + 1 < N then u_fd (i.1 + 1) (j.1 + 1 + 1) else 0) +
        (if j.1 + 1 = N then g (poissonGridPoint N (i.1 + 1) (N + 1)) else 0) =
        u_fd (i.1 + 1) (j.1 + 2) := by
      split_ifs with h1 h2 h2
      · omega
      · rw [add_zero]
      · rw [zero_add, show j.1 + 2 = N + 1 by omega]
        exact (hbc (i.1 + 1) (by omega) (N + 1) le_rfl (Or.inr (Or.inr (Or.inr rfl)))).symm
      · omega
    have hsplit : (1 / poissonGridStep N ^ 2) *
        (4 * u_fd (i.1 + 1) (j.1 + 1) -
          (if h : 0 < i.1 then u_fd (i.1 - 1 + 1) (j.1 + 1) else 0) -
          (if h : i.1 + 1 < N then u_fd (i.1 + 1 + 1) (j.1 + 1) else 0) -
          (if h : 0 < j.1 then u_fd (i.1 + 1) (j.1 - 1 + 1) else 0) -
          (if h : j.1 + 1 < N then u_fd (i.1 + 1) (j.1 + 1 + 1) else 0)) -
        (((if i.1 = 0 then (1 / poissonGridStep N ^ 2) * g (poissonGridPoint N 0 (j.1 + 1))
            else 0) +
          (if i.1 + 1 = N then
            (1 / poissonGridStep N ^ 2) * g (poissonGridPoint N (N + 1) (j.1 + 1)) else 0)) +
         ((if j.1 = 0 then (1 / poissonGridStep N ^ 2) * g (poissonGridPoint N (i.1 + 1) 0)
            else 0) +
          (if j.1 + 1 = N then
            (1 / poissonGridStep N ^ 2) * g (poissonGridPoint N (i.1 + 1) (N + 1)) else 0))) =
      (1 / poissonGridStep N ^ 2) *
        (4 * u_fd (i.1 + 1) (j.1 + 1) -
          ((if h : 0 < i.1 then u_fd (i.1 - 1 + 1) (j.1 + 1) else 0) +
            (if i.1 = 0 then g (poissonGridPoint N 0 (j.1 + 1)) else 0)) -
          ((if h : i.1 + 1 < N then u_fd (i.1 + 1 + 1) (j.1 + 1) else 0) +
            (if i.1 + 1 = N then g (poissonGridPoint N (N + 1) (j.1 + 1)) else 0)) -
          ((if h : 0 < j.1 then u_fd (i.1 + 1) (j.1 - 1 + 1) else 0) +
            (if j.1 = 0 then g (poissonGridPoint N (i.1 + 1) 0) else 0)) -
          ((if h : j.1 + 1 < N then u_fd (i.1 + 1) (j.1 + 1 + 1) else 0) +
            (if j.1 + 1 = N then g (poissonGridPoint N (i.1 + 1) (N + 1)) else 0))) := by
      split_ifs <;> ring
    rw [hsplit, hl, hr, hb, ht]
    ring
  constructor
  · intro heq i hi1 hiN j hj1 hjN
    let i' : Fin N := ⟨i - 1, by omega⟩
    let j' : Fin N := ⟨j - 1, by omega⟩
    have hpt := congrFun heq (poissonInteriorIdxEquiv N (i', j'))
    simp only [Pi.add_apply, poissonLoadVec_apply] at hpt
    have hst := hrow i' j'
    have hi_eq : i'.1 + 1 = i := by dsimp [i']; omega
    have hj_eq : j'.1 + 1 = j := by dsimp [j']; omega
    rw [hi_eq, hj_eq] at hst
    rw [← hst, hpt, hi_eq, hj_eq]
    ring
  · intro hst
    ext k
    let p := (poissonInteriorIdxEquiv N).symm k
    have hk : poissonInteriorIdxEquiv N (p.1, p.2) = k := Equiv.apply_symm_apply _ k
    rw [← hk]
    have hpt := hst (p.1.1 + 1) (by omega) p.1.2 (p.2.1 + 1) (by omega) p.2.2
    have hr := hrow p.1 p.2
    rw [hpt] at hr
    simp only [Pi.add_apply, poissonLoadVec_apply]
    linarith

/-! ### 3. Symmetry, Positive Definiteness, Invertibility, and Unique FD Solution -/

/-- The second-order 5-point FD matrix `poissonSecondOrderMatrix N` is symmetric. -/
theorem isSymm_poissonSecondOrderMatrix (N : ℕ) : (poissonSecondOrderMatrix N).IsSymm := by
  refine Matrix.IsSymm.ext fun k l ↦ ?_
  set p := (poissonInteriorIdxEquiv N).symm k
  set q := (poissonInteriorIdxEquiv N).symm l
  have hk : poissonInteriorIdxEquiv N (p.1, p.2) = k := Equiv.apply_symm_apply _ k
  have hl : poissonInteriorIdxEquiv N (q.1, q.2) = l := Equiv.apply_symm_apply _ l
  rw [← hk, ← hl, poissonSecondOrderMatrix_entry_eq_kroneckerSum,
    poissonSecondOrderMatrix_entry_eq_kroneckerSum]
  congr 1
  rw [tridiag1D_symm N p.1 q.1, tridiag1D_symm N p.2 q.2]
  simp only [eq_comm (a := q.2) (b := p.2), eq_comm (a := q.1) (b := p.1)]

private lemma sum_tridiag1D_quad_eq (N : ℕ) (w : Fin N → ℝ) :
    let wExt : ℕ → ℝ := fun k ↦ if h : 1 ≤ k ∧ k ≤ N then w ⟨k - 1, by omega⟩ else 0
    ∑ a : Fin N, w a * (∑ b : Fin N, tridiag1D N a b * w b) =
      ∑ k ∈ Finset.range (N + 1), (wExt (k + 1) - wExt k) ^ 2 := by
  intro wExt
  have hw0 : wExt 0 = 0 := by simp [wExt]
  have hwN : wExt (N + 1) = 0 := by simp [wExt]
  have hwa : ∀ a : Fin N, w a = wExt (a.1 + 1) := fun a ↦ by
    dsimp [wExt]
    split_ifs with h
    · simp
    · omega
  have hrow : ∀ a : Fin N,
      (∑ b : Fin N, tridiag1D N a b * w b) =
        2 * wExt (a.1 + 1) - wExt a.1 - wExt (a.1 + 2) := fun a ↦ by
    rw [sum_tridiag1D_mul, ← hwa a]
    have hL : (if h : 0 < a.1 then w ⟨a.1 - 1, by omega⟩ else 0) = wExt a.1 := by
      dsimp [wExt]
      split_ifs with h1 h2 <;> first | rfl | omega
    have hR : (if h : a.1 + 1 < N then w ⟨a.1 + 1, h⟩ else 0) = wExt (a.1 + 2) := by
      dsimp [wExt]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · rfl
    rw [hL, hR]
  have hLHS : ∑ a : Fin N, w a * (∑ b : Fin N, tridiag1D N a b * w b) =
      2 * (∑ k ∈ Finset.range N, wExt (k + 1) ^ 2) -
      (∑ k ∈ Finset.range N, wExt (k + 1) * wExt k) -
      (∑ k ∈ Finset.range N, wExt (k + 1) * wExt (k + 2)) := by
    have hpt : ∀ a : Fin N, w a * (∑ b : Fin N, tridiag1D N a b * w b) =
        2 * wExt (a.1 + 1) ^ 2 - wExt (a.1 + 1) * wExt a.1 -
          wExt (a.1 + 1) * wExt (a.1 + 2) := fun a ↦ by
      rw [hrow a, hwa a]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  have hRHS1 : ∑ k ∈ Finset.range (N + 1), wExt (k + 1) ^ 2 =
      ∑ k ∈ Finset.range N, wExt (k + 1) ^ 2 := by
    rw [Finset.sum_range_succ, hwN]; ring
  have hRHS2 : ∑ k ∈ Finset.range (N + 1), wExt k ^ 2 =
      ∑ k ∈ Finset.range N, wExt (k + 1) ^ 2 := by
    rw [Finset.sum_range_succ', hw0]; ring
  have hRHS3 : ∑ k ∈ Finset.range (N + 1), wExt (k + 1) * wExt k =
      ∑ k ∈ Finset.range N, wExt (k + 1) * wExt k := by
    rw [Finset.sum_range_succ, hwN]; ring
  have hRHS4 : ∑ k ∈ Finset.range (N + 1), wExt (k + 1) * wExt k =
      ∑ k ∈ Finset.range N, wExt (k + 1) * wExt (k + 2) := by
    rw [Finset.sum_range_succ', hw0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsq : ∑ k ∈ Finset.range (N + 1), (wExt (k + 1) - wExt k) ^ 2 =
      (∑ k ∈ Finset.range (N + 1), wExt (k + 1) ^ 2) +
      (∑ k ∈ Finset.range (N + 1), wExt k ^ 2) -
      2 * (∑ k ∈ Finset.range (N + 1), wExt (k + 1) * wExt k) := by
    have hpt : ∀ k : ℕ, (wExt (k + 1) - wExt k) ^ 2 =
        wExt (k + 1) ^ 2 + wExt k ^ 2 - 2 * (wExt (k + 1) * wExt k) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hLHS, hsq, hRHS1, hRHS2]
  linarith [hRHS3, hRHS4]

private lemma dotProduct_mulVec_poissonSecondOrderMatrix (N : ℕ) (v : Fin (N ^ 2) → ℝ) :
    let uExt : ℕ → ℕ → ℝ := fun a b ↦
      if h : 1 ≤ a ∧ a ≤ N ∧ 1 ≤ b ∧ b ≤ N then
        v (poissonInteriorIdxEquiv N (⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩))
      else 0
    dotProduct v (poissonSecondOrderMatrix N *ᵥ v) =
      (1 / (poissonGridStep N) ^ 2) *
        ((∑ j : Fin N, ∑ k ∈ Finset.range (N + 1),
            (uExt (k + 1) (j.1 + 1) - uExt k (j.1 + 1)) ^ 2) +
         (∑ i : Fin N, ∑ k ∈ Finset.range (N + 1),
            (uExt (i.1 + 1) (k + 1) - uExt (i.1 + 1) k) ^ 2)) := by
  intro uExt
  rw [dotProduct, ← Equiv.sum_comp (poissonInteriorIdxEquiv N), Fintype.sum_prod_type]
  have hrow : ∀ i j : Fin N,
      (poissonSecondOrderMatrix N *ᵥ v) (poissonInteriorIdxEquiv N (i, j)) =
        (1 / (poissonGridStep N) ^ 2) *
          ((∑ i₂ : Fin N, tridiag1D N i i₂ * v (poissonInteriorIdxEquiv N (i₂, j))) +
           (∑ j₂ : Fin N, tridiag1D N j j₂ * v (poissonInteriorIdxEquiv N (i, j₂)))) := by
    intro i j
    rw [mulVec_poissonSecondOrderMatrix_apply, sum_tridiag1D_mul, sum_tridiag1D_mul]
    ring
  have hpt : ∀ i j : Fin N,
      v (poissonInteriorIdxEquiv N (i, j)) *
          (poissonSecondOrderMatrix N *ᵥ v) (poissonInteriorIdxEquiv N (i, j)) =
        (1 / (poissonGridStep N) ^ 2) *
          (v (poissonInteriorIdxEquiv N (i, j)) *
              (∑ i₂ : Fin N, tridiag1D N i i₂ * v (poissonInteriorIdxEquiv N (i₂, j))) +
           v (poissonInteriorIdxEquiv N (i, j)) *
              (∑ j₂ : Fin N, tridiag1D N j j₂ * v (poissonInteriorIdxEquiv N (i, j₂)))) :=
    fun i j ↦ by rw [hrow i j]; ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := sum_tridiag1D_quad_eq N (fun i ↦ v (poissonInteriorIdxEquiv N (i, j)))
    refine h1.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hext : ∀ a : ℕ,
        (if h : 1 ≤ a ∧ a ≤ N then
          v (poissonInteriorIdxEquiv N (⟨a - 1, by omega⟩, j)) else 0) =
        uExt a (j.1 + 1) := fun a ↦ by
      dsimp [uExt]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · rfl
    dsimp only
    rw [hext (k + 1), hext k]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := sum_tridiag1D_quad_eq N (fun j ↦ v (poissonInteriorIdxEquiv N (i, j)))
    refine h1.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hext : ∀ b : ℕ,
        (if h : 1 ≤ b ∧ b ≤ N then
          v (poissonInteriorIdxEquiv N (i, ⟨b - 1, by omega⟩)) else 0) =
        uExt (i.1 + 1) b := fun b ↦ by
      dsimp [uExt]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · rfl
    dsimp only
    rw [hext (k + 1), hext k]

/-- `poissonSecondOrderMatrix N` is symmetric positive definite for every `N : ℕ`. -/
theorem posDef_poissonSecondOrderMatrix (N : ℕ) : (poissonSecondOrderMatrix N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_poissonSecondOrderMatrix N)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_mulVec_poissonSecondOrderMatrix]
  set uExt : ℕ → ℕ → ℝ := fun a b ↦
    if h : 1 ≤ a ∧ a ≤ N ∧ 1 ≤ b ∧ b ≤ N then
      v (poissonInteriorIdxEquiv N (⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩))
    else 0
  have hinv : 0 < 1 / (poissonGridStep N) ^ 2 := by positivity [poissonGridStep_pos N]
  have hx_nn : 0 ≤ ∑ j : Fin N, ∑ k ∈ Finset.range (N + 1),
      (uExt (k + 1) (j.1 + 1) - uExt k (j.1 + 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hy_nn : 0 ≤ ∑ i : Fin N, ∑ k ∈ Finset.range (N + 1),
      (uExt (i.1 + 1) (k + 1) - uExt (i.1 + 1) k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine mul_pos hinv (lt_of_le_of_ne (add_nonneg hx_nn hy_nn) (Ne.symm fun h0 ↦ hv ?_))
  have hx0 : ∑ j : Fin N, ∑ k ∈ Finset.range (N + 1),
      (uExt (k + 1) (j.1 + 1) - uExt k (j.1 + 1)) ^ 2 = 0 := by linarith
  ext idx
  let p := (poissonInteriorIdxEquiv N).symm idx
  have hp : poissonInteriorIdxEquiv N p = idx := Equiv.apply_symm_apply _ idx
  rw [← hp]
  have hj_zero : ∑ k ∈ Finset.range (N + 1),
      (uExt (k + 1) (p.2.1 + 1) - uExt k (p.2.1 + 1)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hx0 p.2 (Finset.mem_univ _)
  have hstep : ∀ k < N + 1, uExt (k + 1) (p.2.1 + 1) = uExt k (p.2.1 + 1) := fun k hk ↦ by
    have hk_sq : (uExt (k + 1) (p.2.1 + 1) - uExt k (p.2.1 + 1)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hj_zero k
        (Finset.mem_range.mpr hk)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk_sq)
  have hall : ∀ k ≤ N + 1, uExt k (p.2.1 + 1) = 0 := fun k ↦ by
    induction k with
    | zero =>
      intro _
      simp [uExt]
    | succ k ih =>
      intro hk
      rw [hstep k hk, ih (by omega)]
  have hval := hall (p.1.1 + 1) (by omega)
  dsimp [uExt] at hval
  split_ifs at hval with h
  · simpa using hval
  · exfalso; omega

/-- `Matrix.mulVecLin (poissonSecondOrderMatrix N)` has trivial kernel. -/
theorem ker_mulVecLin_poissonSecondOrderMatrix (N : ℕ) :
    LinearMap.ker (Matrix.mulVecLin (poissonSecondOrderMatrix N)) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (posDef_poissonSecondOrderMatrix N).mulVec_injective

/-- `poissonSecondOrderMatrix N` is a unit in `Matrix (Fin (N ^ 2)) (Fin (N ^ 2)) ℝ`. -/
theorem isUnit_poissonSecondOrderMatrix (N : ℕ) : IsUnit (poissonSecondOrderMatrix N) :=
  (posDef_poissonSecondOrderMatrix N).isUnit

/-- The determinant of `poissonSecondOrderMatrix N` is a unit in `ℝ`. -/
theorem isUnit_det_poissonSecondOrderMatrix (N : ℕ) :
    IsUnit (poissonSecondOrderMatrix N).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_poissonSecondOrderMatrix N)

/-- The determinant of `poissonSecondOrderMatrix N` is strictly positive. -/
theorem det_pos_poissonSecondOrderMatrix (N : ℕ) : 0 < (poissonSecondOrderMatrix N).det :=
  (posDef_poissonSecondOrderMatrix N).det_pos

/-- Unique discrete solution `u_{ij}` of the second-order 5-point Dirichlet Poisson linear system
`A^{(2)} u = f + b`, equal to `(A^{(2)})⁻¹ (f + b)` on interior nodes `1 ≤ i, j ≤ N` and to
`g (poissonGridPoint N i j)` on the boundary. -/
def poissonSecondOrderSol (N : ℕ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ N ∧ 1 ≤ j ∧ j ≤ N then
    ((poissonSecondOrderMatrix N)⁻¹ *ᵥ
        (poissonLoadVec N f + poissonSecondOrderBoundaryVec N g))
      (poissonInteriorIdxEquiv N (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩))
  else
    g (poissonGridPoint N i j)

theorem poissonSecondOrderSol_def (N : ℕ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ℕ) :
    poissonSecondOrderSol N f g i j =
      if h : 1 ≤ i ∧ i ≤ N ∧ 1 ≤ j ∧ j ≤ N then
        ((poissonSecondOrderMatrix N)⁻¹ *ᵥ
            (poissonLoadVec N f + poissonSecondOrderBoundaryVec N g))
          (poissonInteriorIdxEquiv N (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩))
      else
        g (poissonGridPoint N i j) := by rfl

/-- Boundary values of `poissonSecondOrderSol N f g`: coincides with `g (poissonGridPoint N i j)`
whenever `(i, j)` lies on any edge of `{0, ..., N + 1}^2`. -/
theorem poissonSecondOrderSol_boundary (N : ℕ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) {i j : ℕ}
    (hb : i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) :
    poissonSecondOrderSol N f g i j = g (poissonGridPoint N i j) := by
  rw [poissonSecondOrderSol_def]
  split_ifs with h
  · exfalso; rcases hb with rfl | rfl | rfl | rfl <;> omega
  · rfl

@[simp]
theorem poissonPackInterior_poissonSecondOrderSol (N : ℕ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    poissonPackInterior N (poissonSecondOrderSol N f g) =
      (poissonSecondOrderMatrix N)⁻¹ *ᵥ
        (poissonLoadVec N f + poissonSecondOrderBoundaryVec N g) := by
  ext k
  let p := (poissonInteriorIdxEquiv N).symm k
  have hk : poissonInteriorIdxEquiv N (p.1, p.2) = k := Equiv.apply_symm_apply _ k
  rw [← hk, poissonPackInterior_apply, poissonSecondOrderSol_def]
  split_ifs with h
  · simp only [Nat.add_sub_cancel, Fin.eta]
  · exfalso; omega

/-- `poissonSecondOrderSol N f g` solves `A^{(2)} u = f + b`. -/
theorem isPoissonFDLinearSystem_poissonSecondOrderSol (N : ℕ)
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsPoissonFDLinearSystem N (poissonSecondOrderMatrix N)
      (poissonSecondOrderBoundaryVec N g) f (poissonSecondOrderSol N f g) := by
  rw [isPoissonFDLinearSystem_iff, poissonPackInterior_poissonSecondOrderSol,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_poissonSecondOrderMatrix N),
    Matrix.one_mulVec]

/-- `poissonSecondOrderSol N f g` satisfies the 5-point stencil equation
`poissonSecondOrderStencil N (poissonSecondOrderSol N f g) i j = f (poissonGridPoint N i j)`
at every interior node `1 ≤ i, j ≤ N`. -/
theorem poissonSecondOrderSol_stencil (N : ℕ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    {i j : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    poissonSecondOrderStencil N (poissonSecondOrderSol N f g) i j =
      f (poissonGridPoint N i j) :=
  (isPoissonFDLinearSystem_secondOrder_iff N f g (poissonSecondOrderSol N f g)
    (fun _ _ _ _ hb ↦ poissonSecondOrderSol_boundary N f g hb)).mp
    (isPoissonFDLinearSystem_poissonSecondOrderSol N f g) i hi1 hiN j hj1 hjN

/-- Uniqueness of the second-order FD solution on `{0, ..., N + 1}^2`. -/
theorem poissonSecondOrderSol_unique (N : ℕ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    {u_fd : ℕ → ℕ → ℝ}
    (hsys : IsPoissonFDLinearSystem N (poissonSecondOrderMatrix N)
      (poissonSecondOrderBoundaryVec N g) f u_fd)
    (hbc : ∀ i ≤ N + 1, ∀ j ≤ N + 1,
      (i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) →
        u_fd i j = g (poissonGridPoint N i j)) :
    ∀ i ≤ N + 1, ∀ j ≤ N + 1, u_fd i j = poissonSecondOrderSol N f g i j := by
  have hpack : poissonPackInterior N u_fd = poissonPackInterior N (poissonSecondOrderSol N f g) :=
    (posDef_poissonSecondOrderMatrix N).mulVec_injective <| by
      rw [(isPoissonFDLinearSystem_iff _ _ _ _ _).mp hsys,
        (isPoissonFDLinearSystem_iff _ _ _ _ _).mp
          (isPoissonFDLinearSystem_poissonSecondOrderSol N f g)]
  intro i hi j hj
  by_cases hb : i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1
  · rw [hbc i hi j hj hb, poissonSecondOrderSol_boundary N f g hb]
  · push Not at hb
    let i' : Fin N := ⟨i - 1, by omega⟩
    let j' : Fin N := ⟨j - 1, by omega⟩
    have hpt := congrFun hpack (poissonInteriorIdxEquiv N (i', j'))
    simp only [poissonPackInterior_apply] at hpt
    have hi_eq : i'.1 + 1 = i := by dsimp [i']; omega
    have hj_eq : j'.1 + 1 = j := by dsimp [j']; omega
    rwa [hi_eq, hj_eq] at hpt

/-! ### 4. Discrete Comparison and Maximum Principle -/

private def discreteBarrier (N i j : ℕ) : ℝ :=
  (1 / 4) *
    (poissonGridPoint N i j 0 * (1 - poissonGridPoint N i j 0) +
     poissonGridPoint N i j 1 * (1 - poissonGridPoint N i j 1))

private lemma discreteBarrier_nonneg {N i j : ℕ} (hi : i ≤ N + 1) (hj : j ≤ N + 1) :
    0 ≤ discreteBarrier N i j := by
  have hcl := mem_closure_unitSquare_iff.mp (poissonGridPoint_mem_closure hi hj)
  have hx := hcl 0
  have hy := hcl 1
  dsimp [discreteBarrier]
  nlinarith

private lemma discreteBarrier_le (N i j : ℕ) : discreteBarrier N i j ≤ 1 / 8 := by
  have hquad : ∀ t : ℝ, t * (1 - t) ≤ 1 / 4 := fun t ↦ by nlinarith [sq_nonneg (t - 1 / 2)]
  dsimp [discreteBarrier]
  linarith [hquad (poissonGridPoint N i j 0), hquad (poissonGridPoint N i j 1)]

private lemma poissonSecondOrderStencil_discreteBarrier (N : ℕ) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    poissonSecondOrderStencil N (discreteBarrier N) i j = 1 := by
  have hi1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi, Nat.cast_one]
  have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [poissonSecondOrderStencil_apply, poissonGridStep_apply]
  simp only [discreteBarrier, poissonGridPoint_zero, poissonGridPoint_one, hi1, hj1,
    Nat.cast_add, Nat.cast_one]
  field_simp [hden]
  ring

private lemma discrete_max_principle_one_sided (N : ℕ) (w : ℕ → ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw_bc : ∀ i ≤ N + 1, ∀ j ≤ N + 1,
      (i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) → w i j = 0)
    (hw_st : ∀ i, 1 ≤ i → i ≤ N → ∀ j, 1 ≤ j → j ≤ N →
      poissonSecondOrderStencil N w i j ≤ M) :
    ∀ i ≤ N + 1, ∀ j ≤ N + 1, w i j ≤ M * discreteBarrier N i j := by
  let v : ℕ → ℕ → ℝ := fun i j ↦ w i j - M * discreteBarrier N i j
  have hv_bc : ∀ i ≤ N + 1, ∀ j ≤ N + 1,
      (i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) → v i j ≤ 0 := by
    intro i hi j hj hb
    dsimp [v]
    rw [hw_bc i hi j hj hb, zero_sub, Left.neg_nonpos_iff]
    exact mul_nonneg hM (discreteBarrier_nonneg hi hj)
  obtain ⟨pMax, _, hpMax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin (N + 2) × Fin (N + 2))) (fun p ↦ v p.1.1 p.2.1)
    Finset.univ_nonempty
  set M_v : ℝ := v pMax.1.1 pMax.2.1
  suffices hle : M_v ≤ 0 by
    intro i hi j hj
    have hv_le : v i j ≤ M_v :=
      hpMax (⟨i, by omega⟩, ⟨j, by omega⟩) (Finset.mem_univ _)
    have : v i j ≤ 0 := hv_le.trans hle
    dsimp [v] at this
    linarith
  by_contra hpos
  push Not at hpos
  have hdown : ∀ i ≤ N + 1, ∀ j ≤ N + 1, v i j = M_v → False := by
    intro i
    induction i with
    | zero =>
      intro hi j hj hveq
      have := hv_bc 0 hi j hj (Or.inl rfl)
      linarith
    | succ i ih =>
      intro hi j hj hveq
      by_cases hb : i + 1 = N + 1 ∨ j = 0 ∨ j = N + 1
      · have := hv_bc (i + 1) hi j hj (Or.inr hb)
        linarith
      · push Not at hb
        have hiN : i + 1 ≤ N := by omega
        have hj1 : 1 ≤ j := by omega
        have hjN : j ≤ N := by omega
        have hst_v : poissonSecondOrderStencil N v (i + 1) j ≤ 0 := by
          have hlin : poissonSecondOrderStencil N v (i + 1) j =
              poissonSecondOrderStencil N w (i + 1) j -
                M * poissonSecondOrderStencil N (discreteBarrier N) (i + 1) j := by
            simp only [v, poissonSecondOrderStencil_apply]
            ring
          rw [hlin, poissonSecondOrderStencil_discreteBarrier N (by omega) hj1, mul_one]
          linarith [hw_st (i + 1) (by omega) hiN j hj1 hjN]
        have hstep_sq : 0 < (poissonGridStep N) ^ 2 := sq_pos_of_pos (poissonGridStep_pos N)
        have hnum : (-v i j + 2 * v (i + 1) j - v (i + 2) j) +
            (-v (i + 1) (j - 1) + 2 * v (i + 1) j - v (i + 1) (j + 1)) ≤ 0 := by
          rw [poissonSecondOrderStencil_apply, Nat.add_sub_cancel] at hst_v
          exact (div_nonpos_iff.mp hst_v).elim
            (fun h ↦ absurd h.2 (not_le.mpr hstep_sq)) (fun h ↦ h.1)
        have hL : v i j ≤ M_v :=
          hpMax (⟨i, by omega⟩, ⟨j, by omega⟩) (Finset.mem_univ _)
        have hR : v (i + 2) j ≤ M_v :=
          hpMax (⟨i + 2, by omega⟩, ⟨j, by omega⟩) (Finset.mem_univ _)
        have hD : v (i + 1) (j - 1) ≤ M_v :=
          hpMax (⟨i + 1, by omega⟩, ⟨j - 1, by omega⟩) (Finset.mem_univ _)
        have hU : v (i + 1) (j + 1) ≤ M_v :=
          hpMax (⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩) (Finset.mem_univ _)
        have hvi : v i j = M_v := by linarith
        exact ih (by omega) j hj hvi
  exact hdown pMax.1.1 (by omega) pMax.2.1 (by omega) rfl

/-- Discrete comparison bound for the 5-point second-order negative Laplacian: if `w` vanishes on
the boundary of `{0, ..., N + 1}^2` and `|poissonSecondOrderStencil N w i j| ≤ M` at all interior
nodes `1 ≤ i, j ≤ N`, then `|w i j| ≤ (1 / 8) * M` across `{0, ..., N + 1}^2`. -/
theorem poisson_secondOrder_discrete_comparison (N : ℕ) (w : ℕ → ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw_bc : ∀ i ≤ N + 1, ∀ j ≤ N + 1,
      (i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) → w i j = 0)
    (hw_st : ∀ i, 1 ≤ i → i ≤ N → ∀ j, 1 ≤ j → j ≤ N →
      |poissonSecondOrderStencil N w i j| ≤ M) :
    ∀ i ≤ N + 1, ∀ j ≤ N + 1, |w i j| ≤ (1 / 8) * M := by
  have hup := discrete_max_principle_one_sided N w hM hw_bc fun i hi1 hiN j hj1 hjN ↦
    (le_abs_self _).trans (hw_st i hi1 hiN j hj1 hjN)
  have hneg_bc : ∀ i ≤ N + 1, ∀ j ≤ N + 1,
      (i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) → (-w i j) = 0 := fun i hi j hj hb ↦ by
    rw [hw_bc i hi j hj hb, neg_zero]
  have hneg_st : ∀ i, 1 ≤ i → i ≤ N → ∀ j, 1 ≤ j → j ≤ N →
      poissonSecondOrderStencil N (fun a b ↦ -w a b) i j ≤ M := fun i hi1 hiN j hj1 hjN ↦ by
    have heq : poissonSecondOrderStencil N (fun a b ↦ -w a b) i j =
        -poissonSecondOrderStencil N w i j := by
      simp only [poissonSecondOrderStencil_apply]; ring
    rw [heq]
    exact (neg_le_abs _).trans (hw_st i hi1 hiN j hj1 hjN)
  have hlo := discrete_max_principle_one_sided N (fun a b ↦ -w a b) hM hneg_bc hneg_st
  intro i hi j hj
  have hbar : M * discreteBarrier N i j ≤ (1 / 8) * M := by
    nlinarith [discreteBarrier_le N i j]
  exact abs_le.mpr ⟨by linarith [hlo i hi j hj, hbar], (hup i hi j hj).trans hbar⟩

/-- Discrete maximum principle for the second-order 5-point operator: any grid function `w`
vanishing on the boundary of `{0, ..., N + 1}^2` satisfies
`|w i j| ≤ (1 / 8) * max_{1 ≤ p, q ≤ N} |poissonSecondOrderStencil N w p q|` at every interior
node `1 ≤ i, j ≤ N`. -/
theorem poisson_secondOrder_discrete_max_bound {N : ℕ} (hN : 1 ≤ N) (w : ℕ → ℕ → ℝ)
    (hw_bc : ∀ i ≤ N + 1, ∀ j ≤ N + 1,
      (i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) → w i j = 0) :
    let hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    let M_τ : ℝ := (Finset.univ : Finset (Fin N × Fin N)).sup' hne
      fun p ↦ |poissonSecondOrderStencil N w (p.1.1 + 1) (p.2.1 + 1)|
    ∀ i ≤ N, ∀ j ≤ N, 1 ≤ i → 1 ≤ j → |w i j| ≤ (1 / 8) * M_τ := by
  intro hne M_τ i hiN j hjN hi1 hj1
  have hM_nn : 0 ≤ M_τ := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun p : Fin N × Fin N ↦
      |poissonSecondOrderStencil N w (p.1.1 + 1) (p.2.1 + 1)|)
      (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))
  have hst : ∀ p, 1 ≤ p → p ≤ N → ∀ q, 1 ≤ q → q ≤ N →
      |poissonSecondOrderStencil N w p q| ≤ M_τ := fun p hp1 hpN q hq1 hqN ↦ by
    let idx : Fin N × Fin N := (⟨p - 1, by omega⟩, ⟨q - 1, by omega⟩)
    have hp_eq : idx.1.1 + 1 = p := by dsimp [idx]; omega
    have hq_eq : idx.2.1 + 1 = q := by dsimp [idx]; omega
    simpa only [hp_eq, hq_eq] using Finset.le_sup'
      (fun r : Fin N × Fin N ↦ |poissonSecondOrderStencil N w (r.1.1 + 1) (r.2.1 + 1)|)
      (Finset.mem_univ idx)
  exact poisson_secondOrder_discrete_comparison N w hM_nn hw_bc hst i (by omega) j (by omega)

/-! ### 5. Truncation Error, Unconditional Nodal Convergence, and `H^1` Convergence -/

private lemma directional_threePoint_taylor_bound {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (k : Fin 2) {h_step M₄ : ℝ} (hh : 0 < h_step)
    (hcd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ 4 u (x + (s * h_step) • basisVec2D k))
    (hbd : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      ‖iteratedFDeriv ℝ 4 u (x + (s * h_step) • basisVec2D k)‖ ≤ M₄) :
    |(-u (x + (-1 * h_step) • basisVec2D k) + 2 * u x -
        u (x + (1 * h_step) • basisVec2D k)) / h_step ^ 2 -
      (-iteratedFDeriv ℝ 2 u x (fun _ ↦ basisVec2D k))| ≤
      (1 / 3) * M₄ * h_step ^ 2 := by
  let v : EuclideanSpace ℝ (Fin 2) := h_step • basisVec2D k
  have hv_norm : ‖v‖ = h_step := by
    dsimp [v]; rw [norm_smul, Real.norm_of_nonneg hh.le, norm_basisVec2D, mul_one]
  let D : ℕ → ℝ := fun p ↦ iteratedFDeriv ℝ p u x (fun _ ↦ v)
  let R : ℝ → ℝ := fun m ↦
    ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 • iteratedFDeriv ℝ 4 u (x + t • (m • v)) (fun _ ↦ m • v)
  have htaylor : ∀ m : ℝ, |m| ≤ 1 →
      u (x + (m * h_step) • basisVec2D k) =
        u x + m * D 1 + (1 / 2) * m ^ 2 * D 2 + (1 / 6) * m ^ 3 * D 3 + (1 / 6) * R m ∧
        |R m| ≤ M₄ * |m| ^ 4 * h_step ^ 4 := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := abs_le.mp hm
    have htm_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * m ∈ Set.Icc (-1 : ℝ) 1 :=
      fun t ⟨ht0, ht1⟩ ↦ ⟨by nlinarith, by nlinarith⟩
    have hpt : ∀ t : ℝ, x + t • (m • v) = x + ((t * m) * h_step) • basisVec2D k := fun t ↦ by
      dsimp [v]; rw [smul_smul, smul_smul, mul_assoc]
    have hexp := map_add_eq_sum_add_integral_iteratedFDeriv (n := 3) (f := u) (x := x)
      (y := m • v) fun t ht ↦ by
      have h4 : ContDiffAt ℝ ((3 : ℕ) + 1) u (x + ((t * m) * h_step) • basisVec2D k) :=
        hcd (t * m) (htm_mem t ht)
      rwa [hpt t]
    have hmult : ∀ p : ℕ,
        iteratedFDeriv ℝ p u x (fun _ : Fin p ↦ m • v) = m ^ p * D p := fun p ↦ by
      simpa [D, Finset.prod_const, Finset.card_fin] using
        (iteratedFDeriv ℝ p u x).map_smul_univ (fun _ : Fin p ↦ m) (fun _ : Fin p ↦ v)
    have hD0 : D 0 = u x := iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := u) (x := x) (m := fun _ ↦ v)
    have hxmv : x + (m * h_step) • basisVec2D k = x + m • v := by dsimp [v]; rw [smul_smul]
    constructor
    · rw [hxmv, hexp]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        hmult, hD0, smul_eq_mul, Nat.factorial]
      dsimp [R]; norm_num; ring
    · have hnorm_R := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := M₄ * |m| ^ 4 * h_step ^ 4)
        (f := fun t ↦ (1 - t) ^ 3 • iteratedFDeriv ℝ 4 u (x + t • (m • v)) (fun _ ↦ m • v))
        fun t ht ↦ by
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht0 : 0 < t := ht.1
          have ht1 : t ≤ 1 := ht.2
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
          have h1t : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have hop : ‖iteratedFDeriv ℝ 4 u (x + t • (m • v)) (fun _ : Fin 4 ↦ m • v)‖ ≤
              M₄ * |m| ^ 4 * h_step ^ 4 := by
            refine ((iteratedFDeriv ℝ 4 u _).le_opNorm _).trans ?_
            rw [Finset.prod_const, Finset.card_fin, norm_smul, Real.norm_eq_abs, hv_norm, hpt t]
            calc ‖iteratedFDeriv ℝ 4 u (x + ((t * m) * h_step) • basisVec2D k)‖ *
                  (|m| * h_step) ^ 4
                ≤ M₄ * (|m| * h_step) ^ 4 :=
                  mul_le_mul_of_nonneg_right (hbd (t * m) (htm_mem t ht_icc)) (by positivity)
              _ = M₄ * |m| ^ 4 * h_step ^ 4 := by ring
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) 3)]
          nlinarith [norm_nonneg (iteratedFDeriv ℝ 4 u (x + t • (m • v)) (fun _ ↦ m • v))]
      simpa [R, Real.norm_eq_abs] using hnorm_R
  obtain ⟨he_m1, hb_m1⟩ := htaylor (-1) (by norm_num)
  obtain ⟨he_p1, hb_p1⟩ := htaylor 1 (by norm_num)
  have hD2 : D 2 = h_step ^ 2 * iteratedFDeriv ℝ 2 u x (fun _ ↦ basisVec2D k) := by
    simpa [D, v, Finset.prod_const, Finset.card_fin] using
      (iteratedFDeriv ℝ 2 u x).map_smul_univ (fun _ : Fin 2 ↦ h_step)
        (fun _ : Fin 2 ↦ basisVec2D k)
  have halg :
      (-u (x + (-1 * h_step) • basisVec2D k) + 2 * u x -
        u (x + (1 * h_step) • basisVec2D k)) / h_step ^ 2 -
      (-iteratedFDeriv ℝ 2 u x (fun _ ↦ basisVec2D k)) =
      -(R (-1) + R 1) / (6 * h_step ^ 2) := by
    rw [he_m1, he_p1, hD2]; field_simp [hh.ne']; ring
  have hnum : |-(R (-1) + R 1)| ≤ 2 * M₄ * h_step ^ 4 := by
    rw [abs_neg]
    norm_num at hb_m1 hb_p1
    exact (abs_add_le _ _).trans (by linarith)
  rw [halg, abs_div, abs_of_pos (by positivity : 0 < 6 * h_step ^ 2)]
  calc |-(R (-1) + R 1)| / (6 * h_step ^ 2)
      ≤ (2 * M₄ * h_step ^ 4) / (6 * h_step ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (1 / 3) * M₄ * h_step ^ 2 := by field_simp [hh.ne']; ring

/-- Explicit `C^4` truncation error estimate for `poissonSecondOrderStencil`: if `u` solves
`IsPoissonSolution u f g` and `‖D^4 u(x)‖ ≤ M₄` on `[0, 1]^2`, then at every interior node
`1 ≤ i, j ≤ N`,
`|poissonSecondOrderStencil N (fun p q ↦ u (poissonGridPoint N p q)) i j - f (x_{i,j})| ≤`
`(2 / 3) * M₄ * (1 / (N + 1))^2`. -/
theorem poissonSecondOrderStencil_truncation_bound_of_bound
    {u f g : EuclideanSpace ℝ (Fin 2) → ℝ} {M₄ : ℝ}
    (hpde : IsPoissonSolution u f g)
    (hu : ∀ x ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ContDiffAt ℝ 4 u x)
    (hbd : ∀ x ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
      ‖iteratedFDeriv ℝ 4 u x‖ ≤ M₄)
    (N : ℕ) {i j : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    |poissonSecondOrderStencil N (fun p q ↦ u (poissonGridPoint N p q)) i j -
        f (poissonGridPoint N i j)| ≤
      (2 / 3) * M₄ * (poissonGridStep N) ^ 2 := by
  let x := poissonGridPoint N i j
  let h := poissonGridStep N
  have hh : 0 < h := poissonGridStep_pos N
  have hden : 0 < (N : ℝ) + 1 := by positivity
  have hmem0 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      x + (s * h) • basisVec2D 0 ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro s ⟨hs1, hs2⟩
    rw [mem_closure_unitSquare_iff, Fin.forall_fin_two]
    have hi_lo : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have hi_hi : (i : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : i + 1 ≤ N + 1)
    have hj_hi : (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : j ≤ N + 1)
    have h0_eq : (x + (s * h) • basisVec2D 0) 0 = ((i : ℝ) + s) / ((N : ℝ) + 1) := by
      simp only [x, h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, poissonGridPoint_zero,
        poissonGridStep_apply, basisVec2D_apply, Pi.single_eq_same]
      field_simp [hden.ne']
    have h1_eq : (x + (s * h) • basisVec2D 0) 1 = (j : ℝ) / ((N : ℝ) + 1) := by
      simp [x, basisVec2D_apply]
    rw [h0_eq, h1_eq]
    exact ⟨⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩,
      ⟨by positivity, (div_le_one hden).mpr hj_hi⟩⟩
  have hmem1 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      x + (s * h) • basisVec2D 1 ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro s ⟨hs1, hs2⟩
    rw [mem_closure_unitSquare_iff, Fin.forall_fin_two]
    have hj_lo : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj_hi : (j : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : j + 1 ≤ N + 1)
    have hi_hi : (i : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : i ≤ N + 1)
    have h0_eq : (x + (s * h) • basisVec2D 1) 0 = (i : ℝ) / ((N : ℝ) + 1) := by
      simp [x, basisVec2D_apply]
    have h1_eq : (x + (s * h) • basisVec2D 1) 1 = ((j : ℝ) + s) / ((N : ℝ) + 1) := by
      simp only [x, h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, poissonGridPoint_one,
        poissonGridStep_apply, basisVec2D_apply, Pi.single_eq_same]
      field_simp [hden.ne']
    rw [h0_eq, h1_eq]
    exact ⟨⟨by positivity, (div_le_one hden).mpr hi_hi⟩,
      ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩⟩
  have hshift0 : ∀ (a : ℕ) (m : ℝ), (a : ℝ) = (i : ℝ) + m →
      poissonGridPoint N a j = x + (m * h) • basisVec2D 0 := fun a m ham ↦
    PiLp.ext (Fin.forall_fin_two.mpr
      ⟨by simp only [x, h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, poissonGridPoint_zero,
            poissonGridStep_apply, basisVec2D_apply, Pi.single_eq_same, ham]
          field_simp [hden.ne'],
       by simp [x, basisVec2D_apply]⟩)
  have hshift1 : ∀ (b : ℕ) (m : ℝ), (b : ℝ) = (j : ℝ) + m →
      poissonGridPoint N i b = x + (m * h) • basisVec2D 1 := fun b m hbm ↦
    PiLp.ext (Fin.forall_fin_two.mpr
      ⟨by simp [x, basisVec2D_apply],
       by simp only [x, h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, poissonGridPoint_one,
            poissonGridStep_apply, basisVec2D_apply, Pi.single_eq_same, hbm]
          field_simp [hden.ne']⟩)
  have hb0 := directional_threePoint_taylor_bound (u := u) (x := x) 0 hh
    (fun s hs ↦ hu _ (hmem0 s hs)) (fun s hs ↦ hbd _ (hmem0 s hs))
  have hb1 := directional_threePoint_taylor_bound (u := u) (x := x) 1 hh
    (fun s hs ↦ hu _ (hmem1 s hs)) (fun s hs ↦ hbd _ (hmem1 s hs))
  have hx_mem : x ∈ unitSquare := by
    rw [mem_unitSquare_iff, Fin.forall_fin_two]
    simp only [x, poissonGridPoint_zero, poissonGridPoint_one]
    have hi_lo : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
    have hj_lo : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hi_hi : (i : ℝ) < (N : ℝ) + 1 := by exact_mod_cast (by omega : i < N + 1)
    have hj_hi : (j : ℝ) < (N : ℝ) + 1 := by exact_mod_cast (by omega : j < N + 1)
    exact ⟨⟨div_pos hi_lo hden, (div_lt_one hden).mpr hi_hi⟩,
      ⟨div_pos hj_lo hden, (div_lt_one hden).mpr hj_hi⟩⟩
  have hcd2 : ContDiffAt ℝ 2 u x :=
    (hu x (subset_closure hx_mem)).of_le (by decide)
  have hpde' := isPoissonSolution_iff.mp hpde
  have hf_eq : f x = -(iteratedFDeriv ℝ 2 u x (fun _ ↦ basisVec2D 0) +
      iteratedFDeriv ℝ 2 u x (fun _ ↦ basisVec2D 1)) := by
    rw [← hpde'.2.2.1 x hx_mem, laplacian2D_eq_sum_iteratedFDeriv hcd2, Fin.sum_univ_two]
  rw [poissonSecondOrderStencil_apply, hf_eq,
    hshift0 (i - 1) (-1) (by rw [Nat.cast_sub hi1]; ring),
    hshift0 (i + 1) 1 (by push_cast; ring),
    hshift1 (j - 1) (-1) (by rw [Nat.cast_sub hj1]; ring),
    hshift1 (j + 1) 1 (by push_cast; ring)]
  dsimp only [x, h] at hb0 hb1 ⊢
  set S0 := (-u (poissonGridPoint N i j + (-1 * poissonGridStep N) • basisVec2D 0) +
      2 * u (poissonGridPoint N i j) -
      u (poissonGridPoint N i j + (1 * poissonGridStep N) • basisVec2D 0)) /
      poissonGridStep N ^ 2
  set S1 := (-u (poissonGridPoint N i j + (-1 * poissonGridStep N) • basisVec2D 1) +
      2 * u (poissonGridPoint N i j) -
      u (poissonGridPoint N i j + (1 * poissonGridStep N) • basisVec2D 1)) /
      poissonGridStep N ^ 2
  set D0 := iteratedFDeriv ℝ 2 u (poissonGridPoint N i j) (fun _ ↦ basisVec2D 0)
  set D1 := iteratedFDeriv ℝ 2 u (poissonGridPoint N i j) (fun _ ↦ basisVec2D 1)
  have hsplit : ((-u (poissonGridPoint N i j + (-1 * poissonGridStep N) • basisVec2D 0) +
        2 * u (poissonGridPoint N i j) -
        u (poissonGridPoint N i j + (1 * poissonGridStep N) • basisVec2D 0)) +
      (-u (poissonGridPoint N i j + (-1 * poissonGridStep N) • basisVec2D 1) +
        2 * u (poissonGridPoint N i j) -
        u (poissonGridPoint N i j + (1 * poissonGridStep N) • basisVec2D 1))) /
      poissonGridStep N ^ 2 - -(D0 + D1) = (S0 - (-D0)) + (S1 - (-D1)) := by
    dsimp [S0, S1]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- Second-order `O((1 / (N + 1))^2)` truncation error bound for `poissonSecondOrderStencil` on
any solution `u` of `IsPoissonSolution u f g` that is `C^4` on `[0, 1]^2`. -/
theorem poissonSecondOrderStencil_truncation_bound {u f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpde : IsPoissonSolution u f g)
    (hu : ∀ x ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ContDiffAt ℝ 4 u x) :
    ∃ C₄ > 0, ∀ N : ℕ, ∀ i, 1 ≤ i → i ≤ N → ∀ j, 1 ≤ j → j ≤ N →
      |poissonSecondOrderStencil N (fun p q ↦ u (poissonGridPoint N p q)) i j -
          f (poissonGridPoint N i j)| ≤
        C₄ * (poissonGridStep N) ^ 2 := by
  let cl : Set (EuclideanSpace ℝ (Fin 2)) := closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))
  have hcomp : IsCompact cl := (FiniteElement.isBounded_openBox 0 1).isCompact_closure
  have hne : cl.Nonempty := ⟨0, mem_closure_unitSquare_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hcont : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ 4 u x‖) cl :=
    fun x hx ↦ ((hu x hx).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt.norm
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn hne hcont
  let M₄ : ℝ := ‖iteratedFDeriv ℝ 4 u x₀‖
  have hbd : ∀ x ∈ cl, ‖iteratedFDeriv ℝ 4 u x‖ ≤ M₄ := fun x hx ↦ hx₀ hx
  let C₄ : ℝ := max 1 ((2 / 3) * M₄)
  have hC₄ : 0 < C₄ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₄, hC₄, fun N i hi1 hiN j hj1 hjN ↦ ?_⟩
  have htr := poissonSecondOrderStencil_truncation_bound_of_bound hpde hu hbd N hi1 hiN hj1 hjN
  have hC_le : (2 / 3) * M₄ ≤ C₄ := le_max_right _ _
  exact htr.trans (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _))

/-- Unconditional second-order nodal convergence (`eq:1D_Poisson:FDM_estimate` for `r = 1`):
for the unique solution `u_fd = poissonSecondOrderSol N f g` of `A^{(2)} u = f + b`, there exists
`C_fd > 0` independent of `N` such that
`|u_{ij} - u(x_{1,i}, x_{2,j})| ≤ C_fd * (1 / (N + 1))^2` for all `0 ≤ i, j ≤ N + 1`. -/
theorem poisson_secondOrder_nodal_convergence {u_fn f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpde : IsPoissonSolution u_fn f g)
    (hu : ∀ x ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ContDiffAt ℝ 4 u_fn x) :
    ∃ C_fd > 0, ∀ N : ℕ, ∀ i ≤ N + 1, ∀ j ≤ N + 1,
      |poissonSecondOrderSol N f g i j - u_fn (poissonGridPoint N i j)| ≤
        C_fd * (poissonGridStep N) ^ 2 := by
  obtain ⟨C₄, hC₄, htrunc⟩ := poissonSecondOrderStencil_truncation_bound hpde hu
  refine ⟨(1 / 8) * C₄, by positivity, fun N i hi j hj ↦ ?_⟩
  let w : ℕ → ℕ → ℝ := fun a b ↦ poissonSecondOrderSol N f g a b - u_fn (poissonGridPoint N a b)
  have hpde' := isPoissonSolution_iff.mp hpde
  have hw_bc : ∀ a ≤ N + 1, ∀ b ≤ N + 1,
      (a = 0 ∨ a = N + 1 ∨ b = 0 ∨ b = N + 1) → w a b = 0 := by
    intro a ha b hb hbd
    dsimp [w]
    rw [poissonSecondOrderSol_boundary N f g hbd,
      hpde'.2.2.2 _ (poissonGridPoint_mem_frontier ha hb hbd), sub_self]
  have hw_st : ∀ a, 1 ≤ a → a ≤ N → ∀ b, 1 ≤ b → b ≤ N →
      |poissonSecondOrderStencil N w a b| ≤ C₄ * (poissonGridStep N) ^ 2 := by
    intro a ha1 haN b hb1 hbN
    rw [show w = fun p q ↦ poissonSecondOrderSol N f g p q - u_fn (poissonGridPoint N p q) from rfl,
      poissonSecondOrderStencil_sub, poissonSecondOrderSol_stencil N f g ha1 haN hb1 hbN,
      abs_sub_comm]
    exact htrunc N a ha1 haN b hb1 hbN
  have hcomp := poisson_secondOrder_discrete_comparison N w
    (mul_nonneg hC₄.le (sq_nonneg _)) hw_bc hw_st i hi j hj
  exact hcomp.trans_eq (by ring)

/-- Unconditional `O(h)` `H^1` convergence of the `Q_1` finite-element reconstruction `u_h` built
from ANY discrete solution `u_fd` of `A^{(2)} u = f + b` with Dirichlet boundary data `g`
(`eq:1D_Poisson:linsys_2`, `eq:1D_Poisson:FDM_estimate`, and Proposition `thm:convergence_bounds`
for `r = 1`, `K = N + 1`, `h = 1 / (N + 1)`). -/
theorem poisson_secondOrder_unconditional_h1_convergence
    (u : TauCeti.Wkp volume unitSquare 2 2) (u_fn f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hpde : IsPoissonSolution u_fn f g)
    (hu_cd : ∀ x ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ContDiffAt ℝ 4 u_fn x)
    (hu_ae : (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] u_fn) :
    ∃ C > 0, ∀ N : ℕ, ∀ u_fd : ℕ → ℕ → ℝ,
      IsPoissonFDLinearSystem N (poissonSecondOrderMatrix N)
        (poissonSecondOrderBoundaryVec N g) f u_fd →
      (∀ i ≤ N + 1, ∀ j ≤ N + 1,
        (i = 0 ∨ i = N + 1 ∨ j = 0 ∨ j = N + 1) →
          u_fd i j = g (poissonGridPoint N i j)) →
      FiniteElement.gradientErrorNorm unitSquare
          (FiniteElement.lowerOrderN unitSquare (Nat.le_add_left 1 1) u)
          (poissonFDInterp (N + 1) 1 (Nat.succ_pos N) le_rfl u_fd) ≤
        C * poissonMeshSize N 1 := by
  obtain ⟨C_fd, hC_fd, hnodal⟩ := poisson_secondOrder_nodal_convergence hpde hu_cd
  obtain ⟨C, hC, hconv⟩ := poisson_convergence_bounds_of_dirichlet_bc (r := 1) le_rfl u u_fn f g
    hpde hu_ae hC_fd
  refine ⟨C, hC, fun N u_fd hsys hbc ↦ ?_⟩
  have huniq := poissonSecondOrderSol_unique N f g hsys hbc
  have hint : ∀ i, 1 ≤ i → i ≤ N → ∀ j, 1 ≤ j → j ≤ N →
      |u_fd i j - u_fn (poissonGridPoint N i j)| ≤ C_fd * (poissonGridStep N) ^ (1 + 1) :=
    fun i hi1 hiN j hj1 hjN ↦ by
      rw [huniq i (by omega) j (by omega)]
      exact hnodal N i (by omega) j (by omega)
  simpa only [pow_one] using
    hconv (N := N) (K := N + 1) (Nat.succ_pos N) (one_mul _).symm u_fd hbc hint

/-- Unconditional `O(h)` `H^1` convergence specialized to the canonical unique FD solution
`poissonSecondOrderSol N f g`. -/
theorem poisson_secondOrder_sol_h1_convergence
    (u : TauCeti.Wkp volume unitSquare 2 2) (u_fn f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hpde : IsPoissonSolution u_fn f g)
    (hu_cd : ∀ x ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))), ContDiffAt ℝ 4 u_fn x)
    (hu_ae : (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] u_fn) :
    ∃ C > 0, ∀ N : ℕ,
      FiniteElement.gradientErrorNorm unitSquare
          (FiniteElement.lowerOrderN unitSquare (Nat.le_add_left 1 1) u)
          (poissonFDInterp (N + 1) 1 (Nat.succ_pos N) le_rfl
            (poissonSecondOrderSol N f g)) ≤
        C * poissonMeshSize N 1 := by
  obtain ⟨C, hC, hconv⟩ := poisson_secondOrder_unconditional_h1_convergence u u_fn f g
    hpde hu_cd hu_ae
  exact ⟨C, hC, fun N ↦ hconv N (poissonSecondOrderSol N f g)
    (isPoissonFDLinearSystem_poissonSecondOrderSol N f g)
    (fun _ _ _ _ hb ↦ poissonSecondOrderSol_boundary N f g hb)⟩

/-! ### 6. Concrete Non-Vacuity Witness on `poissonEx1Sol` -/

private lemma ae_zero_false_of_continuous_ne_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : Continuous f) {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ U) (hne : f x₀ ≠ 0)
    (hae : f =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))] 0) : False := by
  have hpos := (U.isOpen.inter (isOpen_ne.preimage hf)).measure_pos volume ⟨x₀, hx₀, hne⟩
  have hae' : ∀ᵐ x ∂volume.restrict (U : Set _), f x = 0 := hae
  rw [ae_restrict_iff' U.isOpen.measurableSet] at hae'
  exact hpos.ne' (by simpa [ae_iff, not_imp, Set.inter_def] using hae')

private lemma poissonFDInterp_ne_zero_of_pack_ne_zero {N : ℕ} {u_fd : ℕ → ℕ → ℝ}
    (hne : poissonPackInterior N u_fd ≠ 0) :
    poissonFDInterp (N + 1) 1 (Nat.succ_pos N) le_rfl u_fd ≠ 0 := fun huh0 ↦ by
  have hcont : Continuous (poissonFDInterpFun (N + 1) 1 u_fd) := by
    rw [show poissonFDInterpFun (N + 1) 1 u_fd =
        FiniteElement.tensorLagrangeFun 0 1 (fun _ ↦ N + 1) 1
          (fun ν ↦ u_fd (ν 0).1 (ν 1).1) from
        funext (poissonFDInterpFun_apply (N + 1) 1 u_fd)]
    exact (FiniteElement.exists_lipschitzWith_tensorLagrangeFun unitSquare_side_lt
      (fun _ ↦ Nat.succ_pos N) le_rfl _).choose_spec.continuous
  have hv := value_poissonFDInterp_ae (N + 1) 1 (Nat.succ_pos N) le_rfl u_fd
  rw [← TauCeti.Wkp.valueL_apply (mu := volume) (Omega := unitSquare) (p := 2) 1,
    huh0, map_zero] at hv
  have hae0 : poissonFDInterpFun (N + 1) 1 u_fd
      =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0 :=
    hv.symm.trans (Lp.coeFn_zero _ _ _)
  have hsub : (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (poissonFDInterpFun (N + 1) 1 u_fd) ⁻¹' {0} := fun x hx ↦ by
    by_contra hnx
    exact ae_zero_false_of_continuous_ne_zero _ hcont hx hnx hae0
  refine hne (funext fun k ↦ ?_)
  let p := (poissonInteriorIdxEquiv N).symm k
  have hk : poissonInteriorIdxEquiv N p = k := Equiv.apply_symm_apply _ k
  let i' : Fin (1 * (N + 1) + 1) := ⟨p.1.1 + 1, by omega⟩
  let j' : Fin (1 * (N + 1) + 1) := ⟨p.2.1 + 1, by omega⟩
  have hmem := poissonGridPoint_mem_closure (N := N) (i := i'.1) (j := j'.1) (by omega) (by omega)
  have h0 : poissonFDInterpFun (N + 1) 1 u_fd (poissonGridPoint N i'.1 j'.1) = 0 :=
    closure_minimal hsub (isClosed_singleton.preimage hcont) hmem
  rw [poissonFDInterpFun_gridPoint (Nat.succ_pos N) le_rfl (one_mul _).symm u_fd i' j'] at h0
  rw [← hk, poissonPackInterior_apply]
  exact h0

/-- Concrete non-vacuity witness on the oscillatory Dirichlet Poisson benchmark
`poissonEx1Sol(x₁, x₂) = sin(8π x₁) sin(8π x₂)`:
instantiates symmetry, positive definiteness, and positive determinant of `A^{(2)}` at `N = 5`,
verifies `poissonSecondOrderSol 5 poissonEx1Source 0` satisfies the linear system with nonzero
`Q_1` reconstruction `u_h ≠ 0`, and concludes both unconditional `O((N + 1)^{-2})` nodal convergence
and unconditional `O(h)` `H^1` convergence for all `N : ℕ`. -/
theorem exists_poissonSecondOrder_ex1_witness :
    IsPoissonSolution poissonEx1Sol poissonEx1Source 0 ∧
      (poissonSecondOrderMatrix 5).IsSymm ∧
      (poissonSecondOrderMatrix 5).PosDef ∧
      0 < (poissonSecondOrderMatrix 5).det ∧
      IsPoissonFDLinearSystem 5 (poissonSecondOrderMatrix 5)
        (poissonSecondOrderBoundaryVec 5 0) poissonEx1Source
        (poissonSecondOrderSol 5 poissonEx1Source 0) ∧
      poissonFDInterp 6 1 (by decide) le_rfl
        (poissonSecondOrderSol 5 poissonEx1Source 0) ≠ 0 ∧
      (∃ C_fd > 0, ∀ N : ℕ, ∀ i ≤ N + 1, ∀ j ≤ N + 1,
        |poissonSecondOrderSol N poissonEx1Source 0 i j -
            poissonEx1Sol (poissonGridPoint N i j)| ≤
          C_fd * (poissonGridStep N) ^ 2) ∧
      (∃ C > 0, ∀ N : ℕ,
        FiniteElement.gradientErrorNorm unitSquare
            (FiniteElement.lowerOrderN unitSquare (Nat.le_add_left 1 1) (poissonEx1Wkp 2))
            (poissonFDInterp (N + 1) 1 (Nat.succ_pos N) le_rfl
              (poissonSecondOrderSol N poissonEx1Source 0)) ≤
          C * poissonMeshSize N 1) := by
  have hu_cd : ∀ x ∈ closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
      ContDiffAt ℝ 4 poissonEx1Sol x :=
    fun x _ ↦ (contDiff_poissonEx1Sol.of_le (by simp)).contDiffAt
  have hsys5 := isPoissonFDLinearSystem_poissonSecondOrderSol 5 poissonEx1Source 0
  have hpack_ne : poissonPackInterior 5 (poissonSecondOrderSol 5 poissonEx1Source 0) ≠ 0 := by
    intro h0
    have h1 := (isPoissonFDLinearSystem_iff _ _ _ _ _).mp hsys5
    rw [h0, Matrix.mulVec_zero] at h1
    have hpt := congrFun h1 (poissonInteriorIdxEquiv 5 (⟨0, by decide⟩, ⟨0, by decide⟩))
    have hb0 : poissonSecondOrderBoundaryVec 5 (0 : EuclideanSpace ℝ (Fin 2) → ℝ)
        (poissonInteriorIdxEquiv 5 (⟨0, by decide⟩, ⟨0, by decide⟩)) = 0 := by
      rw [poissonSecondOrderBoundaryVec_apply]
      simp
    simp only [Pi.zero_apply, Pi.add_apply, poissonLoadVec_apply, hb0, add_zero] at hpt
    have hsin_ne : Real.sin (8 * Real.pi * ((1 : ℝ) / 6)) ≠ 0 := by
      have heq : 8 * Real.pi * ((1 : ℝ) / 6) = Real.pi / 3 + Real.pi := by ring
      rw [heq, Real.sin_add_pi, Real.sin_pi_div_three, neg_ne_zero]; positivity
    have hsrc_ne : poissonEx1Source (poissonGridPoint 5 1 1) ≠ 0 := by
      rw [poissonEx1Source_apply, poissonEx1Sol_apply, poissonGridPoint_zero,
        poissonGridPoint_one]
      push_cast
      rw [show (1 : ℝ) / (5 + 1) = (1 : ℝ) / 6 by norm_num]
      exact mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 Real.pi_ne_zero))
        (mul_ne_zero hsin_ne hsin_ne)
    exact hsrc_ne hpt.symm
  have huh_ne : poissonFDInterp 6 1 (by decide) le_rfl
      (poissonSecondOrderSol 5 poissonEx1Source 0) ≠ 0 :=
    poissonFDInterp_ne_zero_of_pack_ne_zero hpack_ne
  have hnodal := poisson_secondOrder_nodal_convergence isPoissonSolution_poissonEx1Sol hu_cd
  have hh1 := poisson_secondOrder_sol_h1_convergence (poissonEx1Wkp 2)
    poissonEx1Sol poissonEx1Source 0 isPoissonSolution_poissonEx1Sol hu_cd
    (value_poissonEx1Wkp_ae 2)
  exact ⟨isPoissonSolution_poissonEx1Sol,
    isSymm_poissonSecondOrderMatrix 5,
    posDef_poissonSecondOrderMatrix 5,
    det_pos_poissonSecondOrderMatrix 5,
    hsys5, huh_ne, hnodal, hh1⟩

end Papers.arxiv_2601_11308
end
