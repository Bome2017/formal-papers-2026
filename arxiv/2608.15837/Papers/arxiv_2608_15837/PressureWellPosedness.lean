module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zefeng Chen, Riccardo Demattè, Walter
   Boscheri, Stephen Millmore, "A Structure- and Pressure-Positivity-Preserving Semi-implicit
   IMEX Finite Volume Scheme for Ideal MHD at All Acoustic Mach and Alfvén Mach Numbers with
   Generic Equation of State", arXiv:2608.15837, https://arxiv.org/abs/2608.15837. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15837.Defs
public import Papers.arxiv_2608_15837.SchemeDefs
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
public import PaperLib.Optimization.MonotoneOperator.BrowderMinty
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Pressure Coupling Matrix Structure and Well-Posedness of the Modified Pressure System (§3.5)

This module formalizes the structural and analytical properties of the positivity-preserving
modified pressure system `V_mod(p) + T *ᵥ p = b` (`main.tex`, §3.5, lines 1591–1693, 1746–1757,
and Proposition `prop:pos_newton`):

1. **Face-averaged coefficients and active face predicates** (lines 1605–1612, 1648–1649):
   `xFaceAvg`, `yFaceAvg`, `xFaceWeight`, `yFaceWeight`, `isActiveXFace`, and `isActiveYFace`,
   with positivity and nonnegativity bounds.
2. **Coupling matrix `T` (`lem:pos_T`, `eq:pos_quadform`)**: rank-1 edge matrix `faceEdgeMatrix`,
   assembled pressure coupling matrix `pressureMatrix`, exact correspondence with
   `discreteLaplacian` (`pressureMatrix_mulVec_eq_neg_discreteLaplacian`), symmetry, non-positive
   off-diagonal entries (`IsZMatrix`), zero row and column sums, diagonal positivity under
   `1 < G.Nx ∨ 1 < G.Ny`, quadratic form `pressureMatrix_quadForm`, positive semidefiniteness
   (`PosSemidef`), and M-matrix structure (`IsMMatrix`).
3. **Diagonal-shifted M-matrix and positive-definite invertibility** (`prop:pos_newton`, line
   1753): for any Z-matrix `T` annihilating the all-ones vector and any diagonal `d ≥ α > 0`,
   `Matrix.diagonal d + T` is a nonsingular M-matrix, invertible with positive determinant,
   positive definite (with Rayleigh bound `α * (q ⬝ᵥ q)`), and inverse-monotone with entrywise
   nonnegative inverse, specialized to the branch-wise Newton Jacobian of `vModSlope`.
4. **Well-posedness (`prop:pos_wellposed`, lines 1665–1692)**: strong monotonicity, continuity,
   hemicontinuity, and coercivity of `pressureResidual` / `pressureDualOp` on
   `EuclideanSpace ℝ ι`, unique solvability via `BrowderMinty`, primitive potential
   `pressurePotential`, strong convexity, Fermat optimality equivalence, and specialization to
   `pressureMatrix` on `Grid2D`.

All results are proved under standard Lean axioms inside `namespace Papers.arxiv_2608_15837`.
-/

public section

namespace Papers.arxiv_2608_15837

open scoped InnerProductSpace Matrix

/-! ## 1. Face-Averaged Coefficients and Active Face Predicates (§3.5) -/

section FaceCoefficients

/-- Arithmetic average `(1 / 2) * (f_{i,j} + f_{i+1,j})` at the right `x`-face of cell `c`
using the boundary-aware right neighbor (`main.tex`, lines 1606–1609). -/
noncomputable def xFaceAvg (G : Grid2D) (f : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (1 / 2 : ℝ) * (f c + f (neighborXSucc G c.1, c.2))

/-- Definitional unfolding of `xFaceAvg`. -/
theorem xFaceAvg_def (G : Grid2D) (f : G.CellIdx → ℝ) :
    xFaceAvg G f = fun c ↦ (1 / 2 : ℝ) * (f c + f (neighborXSucc G c.1, c.2)) := (rfl)

/-- Pointwise evaluation of `xFaceAvg`. -/
@[simp, grind =]
theorem xFaceAvg_apply (G : Grid2D) (f : G.CellIdx → ℝ) (c : G.CellIdx) :
    xFaceAvg G f c = (1 / 2 : ℝ) * (f c + f (neighborXSucc G c.1, c.2)) := (rfl)

/-- Nonnegativity of `xFaceAvg` from cellwise nonnegativity. -/
theorem xFaceAvg_nonneg {G : Grid2D} {f : G.CellIdx → ℝ} (hf : ∀ c, 0 ≤ f c) (c : G.CellIdx) :
    0 ≤ xFaceAvg G f c := by
  rw [xFaceAvg_apply]
  exact mul_nonneg (by norm_num) (add_nonneg (hf c) (hf _))

/-- Strict positivity of `xFaceAvg` from cellwise positivity. -/
theorem xFaceAvg_pos {G : Grid2D} {f : G.CellIdx → ℝ} (hf : ∀ c, 0 < f c) (c : G.CellIdx) :
    0 < xFaceAvg G f c := by
  rw [xFaceAvg_apply]
  exact mul_pos (by norm_num) (add_pos (hf c) (hf _))

/-- Arithmetic average `(1 / 2) * (f_{i,j} + f_{i,j+1})` at the top `y`-face of cell `c`
using the boundary-aware top neighbor (`main.tex`, lines 1606–1609). -/
noncomputable def yFaceAvg (G : Grid2D) (f : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (1 / 2 : ℝ) * (f c + f (c.1, neighborYSucc G c.2))

/-- Definitional unfolding of `yFaceAvg`. -/
theorem yFaceAvg_def (G : Grid2D) (f : G.CellIdx → ℝ) :
    yFaceAvg G f = fun c ↦ (1 / 2 : ℝ) * (f c + f (c.1, neighborYSucc G c.2)) := (rfl)

/-- Pointwise evaluation of `yFaceAvg`. -/
@[simp, grind =]
theorem yFaceAvg_apply (G : Grid2D) (f : G.CellIdx → ℝ) (c : G.CellIdx) :
    yFaceAvg G f c = (1 / 2 : ℝ) * (f c + f (c.1, neighborYSucc G c.2)) := (rfl)

/-- Nonnegativity of `yFaceAvg` from cellwise nonnegativity. -/
theorem yFaceAvg_nonneg {G : Grid2D} {f : G.CellIdx → ℝ} (hf : ∀ c, 0 ≤ f c) (c : G.CellIdx) :
    0 ≤ yFaceAvg G f c := by
  rw [yFaceAvg_apply]
  exact mul_nonneg (by norm_num) (add_nonneg (hf c) (hf _))

/-- Strict positivity of `yFaceAvg` from cellwise positivity. -/
theorem yFaceAvg_pos {G : Grid2D} {f : G.CellIdx → ℝ} (hf : ∀ c, 0 < f c) (c : G.CellIdx) :
    0 < yFaceAvg G f c := by
  rw [yFaceAvg_apply]
  exact mul_pos (by norm_num) (add_pos (hf c) (hf _))

/-- Face weight `w^x_f = (Δt^2 h^x_f + Δt κ^x_f) / Δx^2` (`eq:pos_quadform`, lines 1648–1649). -/
noncomputable def xFaceWeight (G : Grid2D) (hxFace kxFace : G.CellIdx → ℝ)
    (c : G.CellIdx) : ℝ :=
  (G.dt ^ 2 * hxFace c + G.dt * kxFace c) / G.dx ^ 2

/-- Definitional unfolding of `xFaceWeight`. -/
theorem xFaceWeight_def (G : Grid2D) (hxFace kxFace : G.CellIdx → ℝ) :
    xFaceWeight G hxFace kxFace =
      fun c ↦ (G.dt ^ 2 * hxFace c + G.dt * kxFace c) / G.dx ^ 2 := (rfl)

/-- Pointwise evaluation of `xFaceWeight`. -/
@[simp, grind =]
theorem xFaceWeight_apply (G : Grid2D) (hxFace kxFace : G.CellIdx → ℝ) (c : G.CellIdx) :
    xFaceWeight G hxFace kxFace c = (G.dt ^ 2 * hxFace c + G.dt * kxFace c) / G.dx ^ 2 := (rfl)

/-- Nonnegativity of `xFaceWeight` when `0 ≤ hxFace c` and `0 ≤ kxFace c`. -/
theorem xFaceWeight_nonneg {G : Grid2D} {hxFace kxFace : G.CellIdx → ℝ} {c : G.CellIdx}
    (hhx : 0 ≤ hxFace c) (hkx : 0 ≤ kxFace c) :
    0 ≤ xFaceWeight G hxFace kxFace c := by
  rw [xFaceWeight_apply]
  have hdt := G.dt_pos.le
  have hdx := G.dx_pos.le
  positivity

/-- Positivity of `xFaceWeight` when `0 < hxFace c` and `0 ≤ kxFace c`. -/
theorem xFaceWeight_pos {G : Grid2D} {hxFace kxFace : G.CellIdx → ℝ} {c : G.CellIdx}
    (hhx : 0 < hxFace c) (hkx : 0 ≤ kxFace c) :
    0 < xFaceWeight G hxFace kxFace c := by
  rw [xFaceWeight_apply]
  have hnum : 0 < G.dt ^ 2 * hxFace c + G.dt * kxFace c :=
    add_pos_of_pos_of_nonneg (mul_pos (pow_pos G.dt_pos 2) hhx) (mul_nonneg G.dt_pos.le hkx)
  exact div_pos hnum (pow_pos G.dx_pos 2)

/-- Face weight `w^y_f = (Δt^2 h^y_f + Δt κ^y_f) / Δy^2` (`eq:pos_quadform`, lines 1648–1649). -/
noncomputable def yFaceWeight (G : Grid2D) (hyFace kyFace : G.CellIdx → ℝ)
    (c : G.CellIdx) : ℝ :=
  (G.dt ^ 2 * hyFace c + G.dt * kyFace c) / G.dy ^ 2

/-- Definitional unfolding of `yFaceWeight`. -/
theorem yFaceWeight_def (G : Grid2D) (hyFace kyFace : G.CellIdx → ℝ) :
    yFaceWeight G hyFace kyFace =
      fun c ↦ (G.dt ^ 2 * hyFace c + G.dt * kyFace c) / G.dy ^ 2 := (rfl)

/-- Pointwise evaluation of `yFaceWeight`. -/
@[simp, grind =]
theorem yFaceWeight_apply (G : Grid2D) (hyFace kyFace : G.CellIdx → ℝ) (c : G.CellIdx) :
    yFaceWeight G hyFace kyFace c = (G.dt ^ 2 * hyFace c + G.dt * kyFace c) / G.dy ^ 2 := (rfl)

/-- Nonnegativity of `yFaceWeight` when `0 ≤ hyFace c` and `0 ≤ kyFace c`. -/
theorem yFaceWeight_nonneg {G : Grid2D} {hyFace kyFace : G.CellIdx → ℝ} {c : G.CellIdx}
    (hhy : 0 ≤ hyFace c) (hky : 0 ≤ kyFace c) :
    0 ≤ yFaceWeight G hyFace kyFace c := by
  rw [yFaceWeight_apply]
  have hdt := G.dt_pos.le
  have hdy := G.dy_pos.le
  positivity

/-- Positivity of `yFaceWeight` when `0 < hyFace c` and `0 ≤ kyFace c`. -/
theorem yFaceWeight_pos {G : Grid2D} {hyFace kyFace : G.CellIdx → ℝ} {c : G.CellIdx}
    (hhy : 0 < hyFace c) (hky : 0 ≤ kyFace c) :
    0 < yFaceWeight G hyFace kyFace c := by
  rw [yFaceWeight_apply]
  have hnum : 0 < G.dt ^ 2 * hyFace c + G.dt * kyFace c :=
    add_pos_of_pos_of_nonneg (mul_pos (pow_pos G.dt_pos 2) hhy) (mul_nonneg G.dt_pos.le hky)
  exact div_pos hnum (pow_pos G.dy_pos 2)

/-- Predicate selecting active right `x`-faces (all faces under `.periodic`; interior faces
`c.1.1 + 1 < G.Nx` under `.reflective`). -/
def isActiveXFace (G : Grid2D) (c : G.CellIdx) : Bool :=
  match G.bc with
  | .periodic => true
  | .reflective => decide (c.1.1 + 1 < G.Nx)

/-- Definitional unfolding of `isActiveXFace`. -/
theorem isActiveXFace_def (G : Grid2D) :
    isActiveXFace G = fun c ↦ match G.bc with
      | .periodic => true
      | .reflective => decide (c.1.1 + 1 < G.Nx) := (rfl)

/-- Pointwise evaluation of `isActiveXFace`. -/
@[simp, grind =]
theorem isActiveXFace_apply (G : Grid2D) (c : G.CellIdx) :
    isActiveXFace G c = match G.bc with
      | .periodic => true
      | .reflective => decide (c.1.1 + 1 < G.Nx) := (rfl)

/-- On a periodic grid, every right `x`-face is active. -/
@[grind =]
theorem isActiveXFace_periodic {G : Grid2D} (hbc : G.bc = .periodic) (c : G.CellIdx) :
    isActiveXFace G c = true := by
  rw [isActiveXFace_apply, hbc]

/-- On a reflective grid, a right `x`-face is active iff `c.1.1 + 1 < G.Nx`. -/
@[grind =]
theorem isActiveXFace_reflective {G : Grid2D} (hbc : G.bc = .reflective) (c : G.CellIdx) :
    isActiveXFace G c = decide (c.1.1 + 1 < G.Nx) := by
  rw [isActiveXFace_apply, hbc]

/-- Predicate selecting active top `y`-faces (all faces under `.periodic`; interior faces
`c.2.1 + 1 < G.Ny` under `.reflective`). -/
def isActiveYFace (G : Grid2D) (c : G.CellIdx) : Bool :=
  match G.bc with
  | .periodic => true
  | .reflective => decide (c.2.1 + 1 < G.Ny)

/-- Definitional unfolding of `isActiveYFace`. -/
theorem isActiveYFace_def (G : Grid2D) :
    isActiveYFace G = fun c ↦ match G.bc with
      | .periodic => true
      | .reflective => decide (c.2.1 + 1 < G.Ny) := (rfl)

/-- Pointwise evaluation of `isActiveYFace`. -/
@[simp, grind =]
theorem isActiveYFace_apply (G : Grid2D) (c : G.CellIdx) :
    isActiveYFace G c = match G.bc with
      | .periodic => true
      | .reflective => decide (c.2.1 + 1 < G.Ny) := (rfl)

/-- On a periodic grid, every top `y`-face is active. -/
@[grind =]
theorem isActiveYFace_periodic {G : Grid2D} (hbc : G.bc = .periodic) (c : G.CellIdx) :
    isActiveYFace G c = true := by
  rw [isActiveYFace_apply, hbc]

/-- On a reflective grid, a top `y`-face is active iff `c.2.1 + 1 < G.Ny`. -/
@[grind =]
theorem isActiveYFace_reflective {G : Grid2D} (hbc : G.bc = .reflective) (c : G.CellIdx) :
    isActiveYFace G c = decide (c.2.1 + 1 < G.Ny) := by
  rw [isActiveYFace_apply, hbc]

private lemma xFaceDiffFlux_eq_ite_active (G : Grid2D) (kxFace : G.CellIdx → ℝ)
    (q : G.CellIdx → ℝ) (c : G.CellIdx) :
    xFaceDiffFlux G kxFace q c =
      if isActiveXFace G c then kxFace c * (q (shiftSucc G.nx_pos c.1, c.2) - q c) else 0 := by
  rw [xFaceDiffFlux_apply, isActiveXFace_apply]
  cases G.bc <;> simp

private lemma yFaceDiffFlux_eq_ite_active (G : Grid2D) (kyFace : G.CellIdx → ℝ)
    (q : G.CellIdx → ℝ) (c : G.CellIdx) :
    yFaceDiffFlux G kyFace q c =
      if isActiveYFace G c then kyFace c * (q (c.1, shiftSucc G.ny_pos c.2) - q c) else 0 := by
  rw [yFaceDiffFlux_apply, isActiveYFace_apply]
  cases G.bc <;> simp

end FaceCoefficients

/-! ## 2. Coupling Matrix `T` (`lem:pos_T`, `eq:pos_quadform`) -/

section PressureMatrixStructure

/-- Rank-1 edge Laplacian matrix `(e_a - e_b)(e_a - e_b)ᵀ` connecting nodes `a` and `b`. -/
noncomputable def faceEdgeMatrix {ι : Type*} [DecidableEq ι] (a b : ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) *
      ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0))

/-- Definitional unfolding of `faceEdgeMatrix`. -/
theorem faceEdgeMatrix_def {ι : Type*} [DecidableEq ι] (a b : ι) :
    faceEdgeMatrix a b = Matrix.of fun i j ↦
      ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) *
        ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0)) := (rfl)

/-- Entrywise evaluation of `faceEdgeMatrix`. -/
@[simp, grind =]
theorem faceEdgeMatrix_apply {ι : Type*} [DecidableEq ι] (a b i j : ι) :
    faceEdgeMatrix a b i j =
      ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) *
        ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0)) := (rfl)

private lemma faceEdgeMatrix_transpose {ι : Type*} [DecidableEq ι] (a b : ι) :
    (faceEdgeMatrix a b)ᵀ = faceEdgeMatrix a b := by
  ext i j
  rw [Matrix.transpose_apply, faceEdgeMatrix_apply, faceEdgeMatrix_apply, mul_comm]

private lemma faceEdgeMatrix_diag_nonneg {ι : Type*} [DecidableEq ι] (a b i : ι) :
    0 ≤ faceEdgeMatrix a b i i := by
  rw [faceEdgeMatrix_apply]
  exact mul_self_nonneg _

private lemma faceEdgeMatrix_diag_left_of_ne {ι : Type*} [DecidableEq ι] {a b : ι}
    (hab : a ≠ b) : faceEdgeMatrix a b a a = 1 := by
  simp [faceEdgeMatrix_apply, hab]

private lemma faceEdgeMatrix_diag_right_of_ne {ι : Type*} [DecidableEq ι] {a b : ι}
    (hab : a ≠ b) : faceEdgeMatrix a b b b = 1 := by
  simp [faceEdgeMatrix_apply, hab.symm]

private lemma faceEdgeMatrix_offDiag_nonpos {ι : Type*} [DecidableEq ι] (a b : ι)
    {i j : ι} (hij : i ≠ j) : faceEdgeMatrix a b i j ≤ 0 := by
  rw [faceEdgeMatrix_apply]
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;>
    simp_all

private lemma faceEdgeMatrix_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (q : ι → ℝ) (i : ι) :
    (faceEdgeMatrix a b *ᵥ q) i =
      ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) * (q a - q b) := by
  simp only [Matrix.mulVec, dotProduct, faceEdgeMatrix_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma faceEdgeMatrix_mulVec_ones {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    faceEdgeMatrix a b *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i
  simp [faceEdgeMatrix_mulVec_apply]

private lemma faceEdgeMatrix_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (q : ι → ℝ) :
    q ⬝ᵥ (faceEdgeMatrix a b *ᵥ q) = (q b - q a) ^ 2 := by
  simp only [dotProduct, faceEdgeMatrix_mulVec_apply, ← mul_assoc, ← Finset.sum_mul,
    mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Five-point pressure coupling matrix `T` assembled over active `x`- and `y`-faces
(`main.tex`, Lemma `lem:pos_T`, lines 1637–1662). -/
noncomputable def pressureMatrix (G : Grid2D) (wxFace wyFace : G.CellIdx → ℝ) :
    Matrix G.CellIdx G.CellIdx ℝ :=
  (∑ f : G.CellIdx,
    if isActiveXFace G f then
      wxFace f • faceEdgeMatrix f (shiftSucc G.nx_pos f.1, f.2)
    else 0) +
  (∑ f : G.CellIdx,
    if isActiveYFace G f then
      wyFace f • faceEdgeMatrix f (f.1, shiftSucc G.ny_pos f.2)
    else 0)

/-- Definitional unfolding of `pressureMatrix`. -/
theorem pressureMatrix_def (G : Grid2D) (wxFace wyFace : G.CellIdx → ℝ) :
    pressureMatrix G wxFace wyFace =
      (∑ f : G.CellIdx,
        if isActiveXFace G f then
          wxFace f • faceEdgeMatrix f (shiftSucc G.nx_pos f.1, f.2)
        else 0) +
      (∑ f : G.CellIdx,
        if isActiveYFace G f then
          wyFace f • faceEdgeMatrix f (f.1, shiftSucc G.ny_pos f.2)
        else 0) := (rfl)

/-- Entrywise evaluation of `pressureMatrix`. -/
@[simp, grind =]
theorem pressureMatrix_apply (G : Grid2D) (wxFace wyFace : G.CellIdx → ℝ)
    (i j : G.CellIdx) :
    pressureMatrix G wxFace wyFace i j =
      (∑ f : G.CellIdx,
        if isActiveXFace G f then
          wxFace f *
            (((if i = f then (1 : ℝ) else 0) -
                (if i = (shiftSucc G.nx_pos f.1, f.2) then 1 else 0)) *
              ((if j = f then (1 : ℝ) else 0) -
                (if j = (shiftSucc G.nx_pos f.1, f.2) then 1 else 0)))
        else 0) +
      (∑ f : G.CellIdx,
        if isActiveYFace G f then
          wyFace f *
            (((if i = f then (1 : ℝ) else 0) -
                (if i = (f.1, shiftSucc G.ny_pos f.2) then 1 else 0)) *
              ((if j = f then (1 : ℝ) else 0) -
                (if j = (f.1, shiftSucc G.ny_pos f.2) then 1 else 0)))
        else 0) := by
  rw [pressureMatrix_def]
  simp only [Matrix.add_apply, Matrix.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun f _ ↦ ?_
    cases hbc : G.bc
    · simp [hbc, faceEdgeMatrix_apply]
    · by_cases h : f.1.1 + 1 < G.Nx <;> simp [hbc, h, faceEdgeMatrix_apply]
  · refine Finset.sum_congr rfl fun f _ ↦ ?_
    cases hbc : G.bc
    · simp [hbc, faceEdgeMatrix_apply]
    · by_cases h : f.2.1 + 1 < G.Ny <;> simp [hbc, h, faceEdgeMatrix_apply]

private lemma sum_edge_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (act : ι → Bool) (succ pred : ι → ι) (hsp : ∀ i, succ (pred i) = i)
    (hps : ∀ i, pred (succ i) = i) (w q : ι → ℝ) (c : ι) :
    ((∑ f : ι, if act f then w f • faceEdgeMatrix f (succ f) else 0) *ᵥ q) c =
      -((if act c then w c * (q (succ c) - q c) else 0) -
        (if act (pred c) then w (pred c) * (q c - q (pred c)) else 0)) := by
  have h1 : ∀ f : ι,
      ((if act f then w f • faceEdgeMatrix f (succ f) else 0) *ᵥ q) c =
        (if act f ∧ c = f then w f * (q f - q (succ f)) else 0) -
        (if act f ∧ c = succ f then w f * (q f - q (succ f)) else 0) := fun f ↦ by
    by_cases hf : act f
    · simp only [hf, ↓reduceIte, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        faceEdgeMatrix_mulVec_apply, true_and]
      by_cases hcf : c = f
      · subst hcf
        by_cases hcr : c = succ c
        · rw [← hcr]; simp
        · simp [hcr]
      · rcases eq_or_ne c (succ f) with rfl | hcr
        · simp [hcf]; ring
        · simp [hcf, hcr]
    · simp [hf]
  rw [Matrix.sum_mulVec]
  simp only [Finset.sum_apply, h1, Finset.sum_sub_distrib]
  have hL : (∑ f : ι, if act f ∧ c = f then w f * (q f - q (succ f)) else 0) =
      if act c then w c * (q c - q (succ c)) else 0 := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro f _ hne
      simp [hne.symm]
    · simp
  have hR_iff : ∀ f : ι, c = succ f ↔ f = pred c := fun f ↦
    ⟨fun h ↦ by rw [h, hps], fun h ↦ by rw [h, hsp]⟩
  have hR : (∑ f : ι, if act f ∧ c = succ f then w f * (q f - q (succ f)) else 0) =
      if act (pred c) then w (pred c) * (q (pred c) - q c) else 0 := by
    rw [Finset.sum_eq_single (pred c)]
    · simp [hsp]
    · intro f _ hne
      simp [hR_iff f, hne]
    · simp
  rw [hL, hR]
  split_ifs <;> ring

/-- Exact identity between `pressureMatrix *ᵥ q` and the negative weighted discrete Laplacian
`- (Δt^2 𝕃(h, q) + Δt 𝕃(κ, q))` (`main.tex`, lines 1601–1609, `eq:fd_pressurefirst`). -/
theorem pressureMatrix_mulVec_eq_neg_discreteLaplacian
    (G : Grid2D) (hxFace hyFace kxFace kyFace : G.CellIdx → ℝ)
    (q : G.CellIdx → ℝ) (c : G.CellIdx) :
    (pressureMatrix G (xFaceWeight G hxFace kxFace) (yFaceWeight G hyFace kyFace) *ᵥ q) c =
      -(G.dt ^ 2 * discreteLaplacian G hxFace hyFace q c +
        G.dt * discreteLaplacian G kxFace kyFace q c) := by
  have hx := sum_edge_mulVec_apply (isActiveXFace G)
    (fun f ↦ (shiftSucc G.nx_pos f.1, f.2)) (fun f ↦ (shiftPred G.nx_pos f.1, f.2))
    (fun f ↦ Prod.ext (shiftSucc_shiftPred G.nx_pos f.1) rfl)
    (fun f ↦ Prod.ext (shiftPred_shiftSucc G.nx_pos f.1) rfl)
    (xFaceWeight G hxFace kxFace) q c
  have hy := sum_edge_mulVec_apply (isActiveYFace G)
    (fun f ↦ (f.1, shiftSucc G.ny_pos f.2)) (fun f ↦ (f.1, shiftPred G.ny_pos f.2))
    (fun f ↦ Prod.ext rfl (shiftSucc_shiftPred G.ny_pos f.2))
    (fun f ↦ Prod.ext rfl (shiftPred_shiftSucc G.ny_pos f.2))
    (yFaceWeight G hyFace kyFace) q c
  rw [pressureMatrix_def, Matrix.add_mulVec, Pi.add_apply, hx, hy]
  simp only [discreteLaplacian_apply, xFaceDiffFlux_eq_ite_active, yFaceDiffFlux_eq_ite_active,
    xFaceWeight_apply, yFaceWeight_apply, shiftSucc_shiftPred]
  split_ifs <;> ring

/-- `pressureMatrix` is equal to its transpose (`Tᵀ = T`, Lemma `lem:pos_T`). -/
theorem pressureMatrix_transpose (G : Grid2D) (wxFace wyFace : G.CellIdx → ℝ) :
    (pressureMatrix G wxFace wyFace)ᵀ = pressureMatrix G wxFace wyFace := by
  ext i j
  rw [Matrix.transpose_apply, pressureMatrix_apply, pressureMatrix_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun f _ ↦ ?_ <;>
    split_ifs <;> simp only [mul_comm]

/-- `pressureMatrix` is symmetric (`Matrix.IsSymm`, Lemma `lem:pos_T`). -/
theorem pressureMatrix_isSymm (G : Grid2D) (wxFace wyFace : G.CellIdx → ℝ) :
    (pressureMatrix G wxFace wyFace).IsSymm :=
  pressureMatrix_transpose G wxFace wyFace

/-- `pressureMatrix` has non-positive off-diagonal entries when `0 ≤ wxFace` and `0 ≤ wyFace`
(Lemma `lem:pos_T`). -/
theorem pressureMatrix_offDiag_nonpos {G : Grid2D} {wxFace wyFace : G.CellIdx → ℝ}
    (hwx : ∀ f, 0 ≤ wxFace f) (hwy : ∀ f, 0 ≤ wyFace f) {i j : G.CellIdx} (hij : i ≠ j) :
    pressureMatrix G wxFace wyFace i j ≤ 0 := by
  rw [pressureMatrix_def, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine add_nonpos (Finset.sum_nonpos fun f _ ↦ ?_) (Finset.sum_nonpos fun f _ ↦ ?_)
  · split_ifs
    · exact mul_nonpos_of_nonneg_of_nonpos (hwx f) (faceEdgeMatrix_offDiag_nonpos _ _ hij)
    · exact le_rfl
  · split_ifs
    · exact mul_nonpos_of_nonneg_of_nonpos (hwy f) (faceEdgeMatrix_offDiag_nonpos _ _ hij)
    · exact le_rfl

/-- `pressureMatrix` is a Z-matrix whenever `0 ≤ wxFace` and `0 ≤ wyFace` (Lemma `lem:pos_T`). -/
theorem pressureMatrix_isZMatrix {G : Grid2D} {wxFace wyFace : G.CellIdx → ℝ}
    (hwx : ∀ f, 0 ≤ wxFace f) (hwy : ∀ f, 0 ≤ wyFace f) :
    (pressureMatrix G wxFace wyFace).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  exact pressureMatrix_offDiag_nonpos hwx hwy hij

/-- `pressureMatrix` annihilates the all-ones vector (`T *ᵥ 1 = 0`). -/
theorem pressureMatrix_mulVec_ones (G : Grid2D) (wxFace wyFace : G.CellIdx → ℝ) :
    pressureMatrix G wxFace wyFace *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [pressureMatrix_def, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
  have hx : ∑ f : G.CellIdx,
      (if isActiveXFace G f then
        wxFace f • faceEdgeMatrix f (shiftSucc G.nx_pos f.1, f.2)
      else 0) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    Finset.sum_eq_zero fun f _ ↦ by
      split_ifs
      · simp [Matrix.smul_mulVec, faceEdgeMatrix_mulVec_ones]
      · simp
  have hy : ∑ f : G.CellIdx,
      (if isActiveYFace G f then
        wyFace f • faceEdgeMatrix f (f.1, shiftSucc G.ny_pos f.2)
      else 0) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    Finset.sum_eq_zero fun f _ ↦ by
      split_ifs
      · simp [Matrix.smul_mulVec, faceEdgeMatrix_mulVec_ones]
      · simp
  rw [hx, hy, add_zero]

/-- Every row sum of `pressureMatrix` is zero (Lemma `lem:pos_T`). -/
theorem pressureMatrix_rowSum_zero (G : Grid2D) (wxFace wyFace : G.CellIdx → ℝ)
    (i : G.CellIdx) :
    ∑ j : G.CellIdx, pressureMatrix G wxFace wyFace i j = 0 := by
  have h := congrFun (pressureMatrix_mulVec_ones G wxFace wyFace) i
  simpa [Matrix.mulVec, dotProduct] using h

/-- Every column sum of `pressureMatrix` is zero (Lemma `lem:pos_T`). -/
theorem pressureMatrix_colSum_zero (G : Grid2D) (wxFace wyFace : G.CellIdx → ℝ)
    (j : G.CellIdx) :
    ∑ i : G.CellIdx, pressureMatrix G wxFace wyFace i j = 0 := by
  have h := pressureMatrix_rowSum_zero G wxFace wyFace j
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
  exact congr_fun₂ (pressureMatrix_transpose G wxFace wyFace).symm i j

/-- Diagonal entries of `pressureMatrix` are nonnegative when `0 ≤ wxFace` and `0 ≤ wyFace`. -/
theorem pressureMatrix_diag_nonneg {G : Grid2D} {wxFace wyFace : G.CellIdx → ℝ}
    (hwx : ∀ f, 0 ≤ wxFace f) (hwy : ∀ f, 0 ≤ wyFace f) (c : G.CellIdx) :
    0 ≤ pressureMatrix G wxFace wyFace c c := by
  rw [pressureMatrix_def, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine add_nonneg (Finset.sum_nonneg fun f _ ↦ ?_) (Finset.sum_nonneg fun f _ ↦ ?_)
  · split_ifs
    · exact mul_nonneg (hwx f) (faceEdgeMatrix_diag_nonneg _ _ c)
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg (hwy f) (faceEdgeMatrix_diag_nonneg _ _ c)
    · exact le_rfl

private lemma shiftSucc_ne_self_of_one_lt {n : ℕ} (hn : 1 < n) (i : Fin n) :
    shiftSucc (Nat.zero_lt_of_lt hn) i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [shiftSucc_apply] at hv
  change (i.1 + 1) % n = i.1 at hv
  have hi : i.1 < n := i.2
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heq'
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have h1 : i.1 + 1 = n := heq'
    rw [h1, Nat.mod_self] at hv; omega

private lemma sum_edge_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (act : ι → Bool) (succ pred : ι → ι) (hsp : ∀ i, succ (pred i) = i)
    (hne : ∀ i, succ i ≠ i) (hact : ∀ c, act c = true ∨ act (pred c) = true)
    {w : ι → ℝ} (hw : ∀ f, 0 < w f) (c : ι) :
    0 < (∑ f : ι, if act f then w f • faceEdgeMatrix f (succ f) else 0) c c := by
  rw [Matrix.sum_apply]
  have hterm : ∀ f : ι,
      0 ≤ (if act f then w f • faceEdgeMatrix f (succ f) else 0) c c := fun f ↦ by
    split_ifs
    · exact mul_nonneg (hw f).le (faceEdgeMatrix_diag_nonneg _ _ c)
    · exact le_rfl
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : ι,
      0 < (if act f₀ then w f₀ • faceEdgeMatrix f₀ (succ f₀) else 0) c c := by
    rcases hact c with hc | hp
    · refine ⟨c, ?_⟩
      simp only [hc, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
        faceEdgeMatrix_diag_left_of_ne (hne c).symm, mul_one]
      exact hw c
    · refine ⟨pred c, ?_⟩
      simp only [hp, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
      have hne' := (hne (pred c)).symm
      rw [hsp c] at hne' ⊢
      rw [faceEdgeMatrix_diag_right_of_ne hne', mul_one]
      exact hw (pred c)
  exact Finset.sum_pos' (fun f _ ↦ hterm f) ⟨f₀, Finset.mem_univ f₀, hf₀⟩

/-- Diagonal positivity of `pressureMatrix` when `1 < G.Nx`, `0 < wxFace`, and `0 ≤ wyFace`. -/
theorem pressureMatrix_diag_pos_of_one_lt_nx {G : Grid2D} (hx : 1 < G.Nx)
    {wxFace wyFace : G.CellIdx → ℝ} (hwx : ∀ f, 0 < wxFace f) (hwy : ∀ f, 0 ≤ wyFace f)
    (c : G.CellIdx) :
    0 < pressureMatrix G wxFace wyFace c c := by
  rw [pressureMatrix_def, Matrix.add_apply]
  have hx_pos := sum_edge_diag_pos (isActiveXFace G)
    (fun f ↦ (shiftSucc G.nx_pos f.1, f.2)) (fun f ↦ (shiftPred G.nx_pos f.1, f.2))
    (fun f ↦ Prod.ext (shiftSucc_shiftPred G.nx_pos f.1) rfl)
    (fun f h ↦ shiftSucc_ne_self_of_one_lt hx f.1 (congrArg Prod.fst h))
    (fun f ↦ by
      cases hbc : G.bc with
      | periodic => exact Or.inl (isActiveXFace_periodic hbc f)
      | reflective =>
        by_cases hlt : f.1.1 + 1 < G.Nx
        · left
          rw [isActiveXFace_reflective hbc, decide_eq_true_eq]
          exact hlt
        · right
          have hpos : 0 < f.1.1 := by have := f.1.2; omega
          rw [isActiveXFace_reflective hbc, decide_eq_true_eq]
          exact (shiftPred_val_succ_lt_iff G.nx_pos f.1).mpr hpos)
    hwx c
  have hy_nonneg : 0 ≤ (∑ f : G.CellIdx,
      if isActiveYFace G f then
        wyFace f • faceEdgeMatrix f (f.1, shiftSucc G.ny_pos f.2)
      else 0) c c := by
    rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun f _ ↦ by
      split_ifs
      · exact mul_nonneg (hwy f) (faceEdgeMatrix_diag_nonneg _ _ c)
      · exact le_rfl
  exact add_pos_of_pos_of_nonneg hx_pos hy_nonneg

/-- Diagonal positivity of `pressureMatrix` when `1 < G.Ny`, `0 ≤ wxFace`, and `0 < wyFace`. -/
theorem pressureMatrix_diag_pos_of_one_lt_ny {G : Grid2D} (hy : 1 < G.Ny)
    {wxFace wyFace : G.CellIdx → ℝ} (hwx : ∀ f, 0 ≤ wxFace f) (hwy : ∀ f, 0 < wyFace f)
    (c : G.CellIdx) :
    0 < pressureMatrix G wxFace wyFace c c := by
  rw [pressureMatrix_def, Matrix.add_apply]
  have hx_nonneg : 0 ≤ (∑ f : G.CellIdx,
      if isActiveXFace G f then
        wxFace f • faceEdgeMatrix f (shiftSucc G.nx_pos f.1, f.2)
      else 0) c c := by
    rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun f _ ↦ by
      split_ifs
      · exact mul_nonneg (hwx f) (faceEdgeMatrix_diag_nonneg _ _ c)
      · exact le_rfl
  have hy_pos := sum_edge_diag_pos (isActiveYFace G)
    (fun f ↦ (f.1, shiftSucc G.ny_pos f.2)) (fun f ↦ (f.1, shiftPred G.ny_pos f.2))
    (fun f ↦ Prod.ext rfl (shiftSucc_shiftPred G.ny_pos f.2))
    (fun f h ↦ shiftSucc_ne_self_of_one_lt hy f.2 (congrArg Prod.snd h))
    (fun f ↦ by
      cases hbc : G.bc with
      | periodic => exact Or.inl (isActiveYFace_periodic hbc f)
      | reflective =>
        by_cases hlt : f.2.1 + 1 < G.Ny
        · left
          rw [isActiveYFace_reflective hbc, decide_eq_true_eq]
          exact hlt
        · right
          have hpos : 0 < f.2.1 := by have := f.2.2; omega
          rw [isActiveYFace_reflective hbc, decide_eq_true_eq]
          exact (shiftPred_val_succ_lt_iff G.ny_pos f.2).mpr hpos)
    hwy c
  exact add_pos_of_nonneg_of_pos hx_nonneg hy_pos

/-- Diagonal positivity `0 < T c c` under `0 < wxFace`, `0 < wyFace`, and `1 < G.Nx ∨ 1 < G.Ny`
(Lemma `lem:pos_T`). -/
theorem pressureMatrix_diag_pos {G : Grid2D} (hgrid : 1 < G.Nx ∨ 1 < G.Ny)
    {wxFace wyFace : G.CellIdx → ℝ} (hwx : ∀ f, 0 < wxFace f) (hwy : ∀ f, 0 < wyFace f)
    (c : G.CellIdx) :
    0 < pressureMatrix G wxFace wyFace c c := by
  rcases hgrid with hx | hy
  · exact pressureMatrix_diag_pos_of_one_lt_nx hx hwx (fun f ↦ (hwy f).le) c
  · exact pressureMatrix_diag_pos_of_one_lt_ny hy (fun f ↦ (hwx f).le) hwy c

/-- Quadratic form identity for `pressureMatrix` (`eq:pos_quadform`, line 1645):
`q ⬝ᵥ (T *ᵥ q) = ∑_{active x-faces} w^x_f (q_{R_f} - q_{L_f})^2 + ∑_{active y-faces} ...`. -/
theorem pressureMatrix_quadForm (G : Grid2D) (wxFace wyFace : G.CellIdx → ℝ)
    (q : G.CellIdx → ℝ) :
    q ⬝ᵥ (pressureMatrix G wxFace wyFace *ᵥ q) =
      (∑ f : G.CellIdx,
        if isActiveXFace G f then
          wxFace f * (q (shiftSucc G.nx_pos f.1, f.2) - q f) ^ 2
        else 0) +
      (∑ f : G.CellIdx,
        if isActiveYFace G f then
          wyFace f * (q (f.1, shiftSucc G.ny_pos f.2) - q f) ^ 2
        else 0) := by
  rw [pressureMatrix_def, Matrix.add_mulVec, dotProduct_add,
    Matrix.sum_mulVec, Matrix.sum_mulVec]
  simp only [dotProduct_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun f _ ↦ ?_
  · split_ifs
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, faceEdgeMatrix_quadForm]
    · simp
  · split_ifs
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, faceEdgeMatrix_quadForm]
    · simp

/-- `pressureMatrix` is positive semidefinite when `0 ≤ wxFace` and `0 ≤ wyFace`
(Lemma `lem:pos_T`). -/
theorem pressureMatrix_posSemidef {G : Grid2D} {wxFace wyFace : G.CellIdx → ℝ}
    (hwx : ∀ f, 0 ≤ wxFace f) (hwy : ∀ f, 0 ≤ wyFace f) :
    (pressureMatrix G wxFace wyFace).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun q ↦ ?_
  · simpa [Matrix.IsHermitian] using pressureMatrix_transpose G wxFace wyFace
  · change 0 ≤ q ⬝ᵥ (pressureMatrix G wxFace wyFace *ᵥ q)
    rw [pressureMatrix_quadForm]
    refine add_nonneg (Finset.sum_nonneg fun f _ ↦ ?_) (Finset.sum_nonneg fun f _ ↦ ?_)
    · split_ifs
      · exact mul_nonneg (hwx f) (sq_nonneg _)
      · exact le_rfl
    · split_ifs
      · exact mul_nonneg (hwy f) (sq_nonneg _)
      · exact le_rfl

/-- `pressureMatrix` is a singular M-matrix whenever `0 ≤ wxFace` and `0 ≤ wyFace`. -/
theorem pressureMatrix_isMMatrix {G : Grid2D} {wxFace wyFace : G.CellIdx → ℝ}
    (hwx : ∀ f, 0 ≤ wxFace f) (hwy : ∀ f, 0 ≤ wyFace f) :
    (pressureMatrix G wxFace wyFace).IsMMatrix :=
  (pressureMatrix_isZMatrix hwx hwy).isMMatrix_of_exists_pos_mulVec_eq_zero
    ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, pressureMatrix_mulVec_ones G wxFace wyFace⟩

end PressureMatrixStructure

/-! ## 3. Diagonal-Shifted M-Matrix and Positive-Definite Invertibility (`prop:pos_newton`) -/

section ShiftedMMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any real Z-matrix annihilating the all-ones vector is an M-matrix. -/
theorem isMMatrix_of_isZMatrix_of_mulVec_ones {T : Matrix ι ι ℝ}
    (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0) : T.IsMMatrix :=
  hZ.isMMatrix_of_exists_pos_mulVec_eq_zero ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, hT1⟩

/-- If `T` is a Z-matrix with `T *ᵥ 1 = 0` and `∀ i, α ≤ d i` with `0 < α`, then
`Matrix.diagonal d + T` is a nonsingular M-matrix (`main.tex`, line 1753). -/
theorem add_diagonal_isNonsingularMMatrix {T : Matrix ι ι ℝ}
    (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    {d : ι → ℝ} {α : ℝ} (hα : 0 < α) (hd : ∀ i, α ≤ d i) :
    (Matrix.diagonal d + T).IsNonsingularMMatrix := by
  have hM : T.IsMMatrix := isMMatrix_of_isZMatrix_of_mulVec_ones hZ hT1
  have hshift : (T + α • (1 : Matrix ι ι ℝ)).IsNonsingularMMatrix :=
    (Matrix.isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hM).2 α hα
  have hEq : Matrix.diagonal d + T =
      (T + α • (1 : Matrix ι ι ℝ)) + Matrix.diagonal (fun i ↦ d i - α) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  rw [hEq]
  exact hshift.add_diagonal fun i ↦ sub_nonneg.mpr (hd i)

/-- Under `T.IsZMatrix`, `T *ᵥ 1 = 0`, `0 < α`, and `∀ i, α ≤ d i`, `Matrix.diagonal d + T`
is invertible as a matrix unit. -/
theorem add_diagonal_isUnit {T : Matrix ι ι ℝ}
    (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    {d : ι → ℝ} {α : ℝ} (hα : 0 < α) (hd : ∀ i, α ≤ d i) :
    IsUnit (Matrix.diagonal d + T) :=
  (add_diagonal_isNonsingularMMatrix hZ hT1 hα hd).isUnit

/-- Under `T.IsZMatrix`, `T *ᵥ 1 = 0`, `0 < α`, and `∀ i, α ≤ d i`, `Matrix.diagonal d + T`
has strictly positive determinant. -/
theorem add_diagonal_det_pos {T : Matrix ι ι ℝ}
    (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    {d : ι → ℝ} {α : ℝ} (hα : 0 < α) (hd : ∀ i, α ≤ d i) :
    0 < (Matrix.diagonal d + T).det :=
  (add_diagonal_isNonsingularMMatrix hZ hT1 hα hd).det_pos

/-- Under `T.IsZMatrix`, `T *ᵥ 1 = 0`, `0 < α`, and `∀ i, α ≤ d i`, the inverse
`(Matrix.diagonal d + T)⁻¹` is entrywise nonnegative (`main.tex`, line 1753). -/
theorem add_diagonal_inv_nonneg {T : Matrix ι ι ℝ}
    (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    {d : ι → ℝ} {α : ℝ} (hα : 0 < α) (hd : ∀ i, α ≤ d i) (i j : ι) :
    0 ≤ (Matrix.diagonal d + T)⁻¹ i j :=
  (add_diagonal_isNonsingularMMatrix hZ hT1 hα hd).inv_nonneg i j

/-- Inverse positivity on vectors: `0 ≤ (Matrix.diagonal d + T) *ᵥ x` implies `0 ≤ x`. -/
theorem add_diagonal_nonneg_of_mulVec_nonneg {T : Matrix ι ι ℝ}
    (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    {d : ι → ℝ} {α : ℝ} (hα : 0 < α) (hd : ∀ i, α ≤ d i)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ ((Matrix.diagonal d + T) *ᵥ x) i) (i : ι) :
    0 ≤ x i :=
  (add_diagonal_isNonsingularMMatrix hZ hT1 hα hd).nonneg_of_mulVec_nonneg hx i

/-- Inverse monotonicity on vectors: `(Matrix.diagonal d + T) *ᵥ x ≤ (Matrix.diagonal d + T) *ᵥ y`
implies `x ≤ y`. -/
theorem add_diagonal_le_of_mulVec_le {T : Matrix ι ι ℝ}
    (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    {d : ι → ℝ} {α : ℝ} (hα : 0 < α) (hd : ∀ i, α ≤ d i)
    {x y : ι → ℝ} (hxy : (Matrix.diagonal d + T) *ᵥ x ≤ (Matrix.diagonal d + T) *ᵥ y) :
    x ≤ y :=
  (add_diagonal_isNonsingularMMatrix hZ hT1 hα hd).le_of_mulVec_le hxy

/-- Inverse antitonicity in the diagonal shift: if `α ≤ d₁ i ≤ d₂ i` with `0 < α`, then
`(Matrix.diagonal d₂ + T)⁻¹ ≤ (Matrix.diagonal d₁ + T)⁻¹` entrywise. -/
theorem add_diagonal_inv_anti {T : Matrix ι ι ℝ}
    (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    {d₁ d₂ : ι → ℝ} {α : ℝ} (hα : 0 < α) (hd₁ : ∀ i, α ≤ d₁ i)
    (hle : ∀ i, d₁ i ≤ d₂ i) (i j : ι) :
    (Matrix.diagonal d₂ + T)⁻¹ i j ≤ (Matrix.diagonal d₁ + T)⁻¹ i j := by
  have hM₁ := add_diagonal_isNonsingularMMatrix hZ hT1 hα hd₁
  have hZ₂ : (Matrix.diagonal d₂ + T).IsZMatrix := (Matrix.isZMatrix_diagonal d₂).add hZ
  have hle_mat : ∀ a b, (Matrix.diagonal d₁ + T) a b ≤ (Matrix.diagonal d₂ + T) a b := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp [hle a]
    · simp [hab]
  exact hM₁.inv_anti hZ₂ hle_mat i j

omit [DecidableEq ι] in
private lemma two_mul_dotProduct_mulVec_eq_sum_diff_sq {T : Matrix ι ι ℝ}
    (hSymm : T.IsSymm) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (q : ι → ℝ) :
    2 * (q ⬝ᵥ (T *ᵥ q)) = ∑ i : ι, ∑ j : ι, (-T i j) * (q i - q j) ^ 2 := by
  have hrow : ∀ i : ι, ∑ j : ι, T i j = 0 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun hT1 i
  have hcol : ∀ j : ι, ∑ i : ι, T i j = 0 := fun j ↦ by
    have := hrow j
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans this
    exact congr_fun₂ hSymm.symm i j
  have h1 : (∑ i : ι, ∑ j : ι, (-T i j) * q i ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, hrow i, neg_zero, zero_mul]
  have h2 : (∑ i : ι, ∑ j : ι, (-T i j) * q j ^ 2) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, hcol j, neg_zero, zero_mul]
  have h3 : ∑ i : ι, ∑ j : ι, (-T i j) * (q i - q j) ^ 2 =
      (∑ i : ι, ∑ j : ι, (-T i j) * q i ^ 2) +
      (∑ i : ι, ∑ j : ι, (-T i j) * q j ^ 2) +
      2 * (∑ i : ι, q i * ∑ j : ι, T i j * q j) := by
    have hterm (i j : ι) : (-T i j) * (q i - q j) ^ 2 =
        ((-T i j) * q i ^ 2 + (-T i j) * q j ^ 2) + 2 * (q i * (T i j * q j)) := by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h3, h1, h2, zero_add, zero_add]
  rfl

omit [DecidableEq ι] in
/-- Any real symmetric Z-matrix annihilating the all-ones vector is positive semidefinite. -/
theorem posSemidef_of_isSymm_of_isZMatrix_of_mulVec_ones {T : Matrix ι ι ℝ}
    (hSymm : T.IsSymm) (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0) :
    T.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun q ↦ ?_
  · ext i j
    exact congr_fun₂ hSymm i j
  · change 0 ≤ q ⬝ᵥ (T *ᵥ q)
    have h2 := two_mul_dotProduct_mulVec_eq_sum_diff_sq hSymm hT1 q
    have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (-T i j) * (q i - q j) ^ 2 := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · exact mul_nonneg (neg_nonneg.mpr (hZ.offDiag_nonpos hij)) (sq_nonneg _)
    linarith

/-- Rayleigh lower bound `α * (q ⬝ᵥ q) ≤ q ⬝ᵥ ((Matrix.diagonal d + T) *ᵥ q)` when `T` is
positive semidefinite and `∀ i, α ≤ d i`. -/
theorem add_diagonal_dotProduct_mulVec_ge {T : Matrix ι ι ℝ} (hT : T.PosSemidef)
    {d : ι → ℝ} {α : ℝ} (hd : ∀ i, α ≤ d i) (q : ι → ℝ) :
    α * (q ⬝ᵥ q) ≤ q ⬝ᵥ ((Matrix.diagonal d + T) *ᵥ q) := by
  have hTq : 0 ≤ q ⬝ᵥ (T *ᵥ q) := by simpa using hT.dotProduct_mulVec_nonneg q
  rw [Matrix.add_mulVec, dotProduct_add]
  have hdiag : α * (q ⬝ᵥ q) ≤ q ⬝ᵥ (Matrix.diagonal d *ᵥ q) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc α * (q i * q i) ≤ d i * (q i * q i) :=
          mul_le_mul_of_nonneg_right (hd i) (mul_self_nonneg (q i))
      _ = q i * (d i * q i) := by ring
  linarith

/-- Positive definiteness of `Matrix.diagonal d + T` for a symmetric Z-matrix `T` with `T *ᵥ 1 = 0`
and `∀ i, α ≤ d i` with `0 < α` (`prop:pos_newton`, line 1883). -/
theorem add_diagonal_posDef {T : Matrix ι ι ℝ}
    (hSymm : T.IsSymm) (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    {d : ι → ℝ} {α : ℝ} (hα : 0 < α) (hd : ∀ i, α ≤ d i) :
    (Matrix.diagonal d + T).PosDef := by
  have hT_psd := posSemidef_of_isSymm_of_isZMatrix_of_mulVec_ones hSymm hZ hT1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun q hq ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, hSymm.apply j i]
  · change 0 < q ⬝ᵥ ((Matrix.diagonal d + T) *ᵥ q)
    have hqq : 0 < q ⬝ᵥ q := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hq
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (q i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    exact lt_of_lt_of_le (mul_pos hα hqq) (add_diagonal_dotProduct_mulVec_ge hT_psd hd q)

/-- Every branch-wise Newton Jacobian `J(p) = diag(∂V_mod/∂p (p_i)) + T` (`prop:pos_newton`,
lines 1862–1884) is a positive-definite nonsingular M-matrix with nonnegative inverse. -/
theorem jacobian_vModSlope_properties {T : Matrix ι ι ℝ}
    (hSymm : T.IsSymm) (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (dVdp : ι → ℝ → ℝ) {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hdV : ∀ i p, pEps ≤ p → α₀ ≤ dVdp i p) (p : ι → ℝ) :
    let J := Matrix.diagonal (fun i ↦ vModSlope (dVdp i) pEps M (p i)) + T
    J.IsNonsingularMMatrix ∧ J.PosDef ∧ IsUnit J ∧ 0 < J.det ∧ (∀ i j, 0 ≤ J⁻¹ i j) := by
  have hmin : 0 < min M α₀ := lt_min hM hα₀
  have hd : ∀ i, min M α₀ ≤ vModSlope (dVdp i) pEps M (p i) := fun i ↦
    min_le_vModSlope (hdV i) (p i)
  refine ⟨add_diagonal_isNonsingularMMatrix hZ hT1 hmin hd,
    add_diagonal_posDef hSymm hZ hT1 hmin hd,
    add_diagonal_isUnit hZ hT1 hmin hd,
    add_diagonal_det_pos hZ hT1 hmin hd,
    add_diagonal_inv_nonneg hZ hT1 hmin hd⟩

/-- Unique solvability of the nested Newton update `J *ᵥ Δp = r` at every iterate
(`prop:pos_newton`, lines 1866–1868). -/
theorem existsUnique_newtonUpdate {T : Matrix ι ι ℝ}
    (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (dVdp : ι → ℝ → ℝ) {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hdV : ∀ i p, pEps ≤ p → α₀ ≤ dVdp i p) (p r : ι → ℝ) :
    ∃! dp : ι → ℝ,
      (Matrix.diagonal (fun i ↦ vModSlope (dVdp i) pEps M (p i)) + T) *ᵥ dp = r := by
  have hmin : 0 < min M α₀ := lt_min hM hα₀
  have hd : ∀ i, min M α₀ ≤ vModSlope (dVdp i) pEps M (p i) := fun i ↦
    min_le_vModSlope (hdV i) (p i)
  have hns := add_diagonal_isNonsingularMMatrix hZ hT1 hmin hd
  let J := Matrix.diagonal (fun i ↦ vModSlope (dVdp i) pEps M (p i)) + T
  have hdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det _).mp hns.isUnit
  refine ⟨J⁻¹ *ᵥ r, ?_, fun y hy ↦ ?_⟩
  · change J *ᵥ (J⁻¹ *ᵥ r) = r
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · change J *ᵥ y = r at hy
    have hmul := congrArg (fun v ↦ J⁻¹ *ᵥ v) hy
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
    exact hmul

/-- Grid specialization: `Matrix.diagonal d + pressureMatrix G wxFace wyFace` is a
positive-definite nonsingular M-matrix whenever `0 ≤ wxFace`, `0 ≤ wyFace`, and `0 < α ≤ d i`. -/
theorem pressureMatrix_add_diagonal_properties {G : Grid2D} {wxFace wyFace : G.CellIdx → ℝ}
    (hwx : ∀ f, 0 ≤ wxFace f) (hwy : ∀ f, 0 ≤ wyFace f)
    {d : G.CellIdx → ℝ} {α : ℝ} (hα : 0 < α) (hd : ∀ c, α ≤ d c) :
    let J := Matrix.diagonal d + pressureMatrix G wxFace wyFace
    J.IsNonsingularMMatrix ∧ J.PosDef ∧ IsUnit J ∧ 0 < J.det ∧ (∀ i j, 0 ≤ J⁻¹ i j) := by
  have hSymm := pressureMatrix_isSymm G wxFace wyFace
  have hZ := pressureMatrix_isZMatrix hwx hwy
  have hT1 := pressureMatrix_mulVec_ones G wxFace wyFace
  exact ⟨add_diagonal_isNonsingularMMatrix hZ hT1 hα hd,
    add_diagonal_posDef hSymm hZ hT1 hα hd,
    add_diagonal_isUnit hZ hT1 hα hd,
    add_diagonal_det_pos hZ hT1 hα hd,
    add_diagonal_inv_nonneg hZ hT1 hα hd⟩

end ShiftedMMatrix

/-! ## 4. Well-Posedness and Variational Structure (`prop:pos_wellposed`) -/

section WellPosedness

/-- Nonlinear residual `G(p) - b = V_mod(p) + T *ᵥ p - b` of the modified pressure system
(`eq:pos_sys`, `prop:pos_wellposed`, lines 1597, 1681). -/
noncomputable def pressureResidual {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (b p : ι → ℝ) : ι → ℝ :=
  fun i ↦ vMod (V i) pEps M (p i) + (T *ᵥ p) i - b i

/-- Definitional unfolding of `pressureResidual`. -/
theorem pressureResidual_def {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (b p : ι → ℝ) :
    pressureResidual V pEps M T b p =
      fun i ↦ vMod (V i) pEps M (p i) + (T *ᵥ p) i - b i := (rfl)

/-- Componentwise evaluation of `pressureResidual`. -/
@[simp, grind =]
theorem pressureResidual_apply {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (b p : ι → ℝ) (i : ι) :
    pressureResidual V pEps M T b p i =
      (if pEps ≤ p i then V i (p i) else V i pEps + M * (p i - pEps)) +
        (T *ᵥ p) i - b i := by
  unfold pressureResidual
  rw [vMod_apply]

private lemma pressureResidual_apply_vMod {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (b p : ι → ℝ) (i : ι) :
    pressureResidual V pEps M T b p i = vMod (V i) pEps M (p i) + (T *ᵥ p) i - b i := (rfl)

/-- Strong dual operator on `EuclideanSpace ℝ ι` associated to `pressureResidual`. -/
noncomputable def pressureDualOp {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (b : ι → ℝ) (p : EuclideanSpace ℝ ι) :
    StrongDual ℝ (EuclideanSpace ℝ ι) :=
  innerSL ℝ (WithLp.toLp 2 (pressureResidual V pEps M T b p.ofLp))

/-- Definitional unfolding of `pressureDualOp`. -/
theorem pressureDualOp_def {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (b : ι → ℝ) :
    pressureDualOp V pEps M T b =
      fun p ↦ innerSL ℝ (WithLp.toLp 2 (pressureResidual V pEps M T b p.ofLp)) := (rfl)

/-- Pairing evaluation of `pressureDualOp`. -/
@[simp, grind =]
theorem pressureDualOp_apply {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (b : ι → ℝ) (p v : EuclideanSpace ℝ ι) :
    pressureDualOp V pEps M T b p v =
      ⟪WithLp.toLp 2 (pressureResidual V pEps M T b p.ofLp), v⟫_ℝ := (rfl)

/-- Equivalence between roots of `pressureDualOp` and solutions of `pressureResidual = 0`. -/
theorem pressureDualOp_eq_zero_iff {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (b : ι → ℝ) (p : EuclideanSpace ℝ ι) :
    pressureDualOp V pEps M T b p = 0 ↔ pressureResidual V pEps M T b p.ofLp = 0 := by
  rw [pressureDualOp_def]
  constructor
  · intro h
    have h0 := innerSL_inj.mp (h.trans (map_zero (innerSL ℝ)).symm)
    exact congrArg WithLp.ofLp h0
  · intro h
    have h0 : WithLp.toLp 2 (0 : ι → ℝ) = 0 := rfl
    dsimp only
    rw [h, h0, map_zero]

/-- Strong monotonicity of `pressureResidual` on `EuclideanSpace ℝ ι`:
`min M α₀ * ‖p - q‖ ^ 2 ≤ ⟪G(p) - G(q), p - q⟫_ℝ` (`prop:pos_wellposed`, line 1686). -/
theorem pressureResidual_strongMonotone {ι : Type*} [Fintype ι]
    {V : ι → ℝ → ℝ} {pEps M α₀ : ℝ}
    (hV : ∀ i, ∀ x ≥ pEps, ∀ y ≥ pEps, x ≤ y → α₀ * (y - x) ≤ V i y - V i x)
    {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (b : ι → ℝ)
    (p q : EuclideanSpace ℝ ι) :
    min M α₀ * ‖p - q‖ ^ 2 ≤
      ⟪WithLp.toLp 2 (pressureResidual V pEps M T b p.ofLp) -
        WithLp.toLp 2 (pressureResidual V pEps M T b q.ofLp), p - q⟫_ℝ := by
  rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Finset.mul_sum]
  have hsum_vmod :
      ∑ i : ι, min M α₀ * (p i - q i) ^ 2 ≤
        ∑ i : ι, (vMod (V i) pEps M (p i) - vMod (V i) pEps M (q i)) * (p i - q i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases le_total (q i) (p i) with hqp | hpq
    · have hsm := vMod_strongMonotone (M := M) (hV i) hqp
      have hmul := mul_le_mul_of_nonneg_right hsm (sub_nonneg.mpr hqp)
      nlinarith
    · have hsm := vMod_strongMonotone (M := M) (hV i) hpq
      have hmul := mul_le_mul_of_nonneg_right hsm (sub_nonneg.mpr hpq)
      nlinarith
  have hTq : 0 ≤ (p.ofLp - q.ofLp) ⬝ᵥ (T *ᵥ (p.ofLp - q.ofLp)) := by
    simpa using hT.dotProduct_mulVec_nonneg (p.ofLp - q.ofLp)
  have hsplit :
      ∑ i : ι, ⟪(WithLp.toLp 2 (pressureResidual V pEps M T b p.ofLp) -
          WithLp.toLp 2 (pressureResidual V pEps M T b q.ofLp)) i, (p - q) i⟫_ℝ =
        (∑ i : ι, (vMod (V i) pEps M (p i) - vMod (V i) pEps M (q i)) * (p i - q i)) +
        ((p.ofLp - q.ofLp) ⬝ᵥ (T *ᵥ (p.ofLp - q.ofLp))) := by
    simp only [Real.inner_apply, PiLp.sub_apply,
      pressureResidual_apply_vMod, Matrix.mulVec_sub, Pi.sub_apply, dotProduct, mul_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit]
  simp only [PiLp.sub_apply]
  linarith

/-- Continuity of `pressureResidual` on `EuclideanSpace ℝ ι` when each `V i` is continuous
on `[pEps, ∞)`. -/
theorem pressureResidual_continuous {ι : Type*} [Fintype ι] {V : ι → ℝ → ℝ} {pEps : ℝ} (M : ℝ)
    (hV : ∀ i, ContinuousOn (V i) (Set.Ici pEps)) (T : Matrix ι ι ℝ) (b : ι → ℝ) :
    Continuous (fun p : EuclideanSpace ℝ ι ↦
      WithLp.toLp 2 (pressureResidual V pEps M T b p.ofLp)) := by
  have hcont_toLp : Continuous (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional
  refine hcont_toLp.comp (continuous_pi fun i ↦ ?_)
  have hv : Continuous fun p : EuclideanSpace ℝ ι ↦ vMod (V i) pEps M (p i) :=
    (vMod_continuous M (hV i)).comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)
  let Trow : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ (T *ᵥ p.ofLp) i
      map_add' := fun p q ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun c p ↦ by simp [Matrix.mulVec_smul] }
  have hT : Continuous fun p : EuclideanSpace ℝ ι ↦ (T *ᵥ p.ofLp) i :=
    Trow.continuous_of_finiteDimensional
  have hres : Continuous fun p : EuclideanSpace ℝ ι ↦
      vMod (V i) pEps M (p i) + (T *ᵥ p.ofLp) i - b i :=
    (hv.add hT).sub continuous_const
  simpa only [pressureResidual_apply_vMod] using hres

/-- Strict monotonicity of `pressureDualOp` when `0 < M`, `0 < α₀`, `V` is `α₀`-strongly
monotone on `[pEps, ∞)`, and `T.PosSemidef`. -/
theorem pressureDualOp_isStrictlyMonotone {ι : Type*} [Fintype ι]
    {V : ι → ℝ → ℝ} {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hV : ∀ i, ∀ x ≥ pEps, ∀ y ≥ pEps, x ≤ y → α₀ * (y - x) ≤ V i y - V i x)
    {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (b : ι → ℝ) :
    MonotoneOperator.IsStrictlyMonotone (pressureDualOp V pEps M T b) := by
  rw [MonotoneOperator.isStrictlyMonotone_iff]
  intro p q hpq
  have hpos : 0 < min M α₀ * ‖p - q‖ ^ 2 :=
    mul_pos (lt_min hM hα₀) (pow_pos (norm_sub_pos_iff.mpr hpq) 2)
  have hsm := pressureResidual_strongMonotone (M := M) hV hT b p q
  simpa [pressureDualOp_def, inner_sub_left] using lt_of_lt_of_le hpos hsm

/-- Hemicontinuity of `pressureDualOp`. -/
theorem pressureDualOp_isHemicontinuous {ι : Type*} [Fintype ι]
    {V : ι → ℝ → ℝ} {pEps : ℝ} (M : ℝ)
    (hV : ∀ i, ContinuousOn (V i) (Set.Ici pEps)) (T : Matrix ι ι ℝ) (b : ι → ℝ) :
    MonotoneOperator.IsHemicontinuous (pressureDualOp V pEps M T b) := by
  rw [MonotoneOperator.isHemicontinuous_iff]
  intro p v
  have hpath : Continuous fun t : ℝ ↦
      WithLp.toLp 2 (pressureResidual V pEps M T b (p + t • v).ofLp) :=
    (pressureResidual_continuous M hV T b).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  exact hpath.inner continuous_const

/-- Coercivity of `pressureDualOp` along `Bornology.cobounded`. -/
theorem pressureDualOp_isCoercive {ι : Type*} [Fintype ι]
    {V : ι → ℝ → ℝ} {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hV : ∀ i, ∀ x ≥ pEps, ∀ y ≥ pEps, x ≤ y → α₀ * (y - x) ≤ V i y - V i x)
    {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (b : ι → ℝ) :
    MonotoneOperator.IsCoercive (pressureDualOp V pEps M T b) := by
  rw [MonotoneOperator.isCoercive_iff]
  let G0 : EuclideanSpace ℝ ι := WithLp.toLp 2 (pressureResidual V pEps M T b 0)
  let c : ℝ := min M α₀
  have hc : 0 < c := lt_min hM hα₀
  have hlin : Filter.Tendsto (fun p : EuclideanSpace ℝ ι ↦ c * ‖p‖ - ‖G0‖)
      (Bornology.cobounded (EuclideanSpace ℝ ι)) Filter.atTop :=
    ((tendsto_norm_cobounded_atTop.const_mul_atTop hc).atTop_add
      (tendsto_const_nhds (x := -‖G0‖))).congr fun p ↦ (sub_eq_add_neg (c * ‖p‖) ‖G0‖).symm
  refine Filter.tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (1 : ℝ)] with p hp
  have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp
  have hsm := pressureResidual_strongMonotone (M := M) hV hT b p 0
  simp only [sub_zero, WithLp.ofLp_zero, pressureDualOp_apply] at hsm ⊢
  have hcs : -‖G0‖ * ‖p‖ ≤ ⟪G0, p⟫_ℝ := by
    have hab := abs_real_inner_le_norm G0 p
    linarith [(abs_le.mp hab).1]
  have hnum : (c * ‖p‖ - ‖G0‖) * ‖p‖ ≤
      ⟪WithLp.toLp 2 (pressureResidual V pEps M T b p.ofLp), p⟫_ℝ := by
    rw [inner_sub_left] at hsm
    nlinarith
  exact (le_div_iff₀ hp_pos).mpr hnum

/-- **Unique solvability (`prop:pos_wellposed`, lines 1665–1692)** via the finite-dimensional
Euclidean Browder–Minty theorem
`MonotoneOperator.existsUnique_euclidean_eq_of_isStrictlyMonotone_of_isHemicontinuous`:
for every `b : ι → ℝ`, `V_mod(p) + T *ᵥ p = b` admits a unique solution. -/
theorem existsUnique_pressureSolution {ι : Type*} [Fintype ι]
    {V : ι → ℝ → ℝ} {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hVcont : ∀ i, ContinuousOn (V i) (Set.Ici pEps))
    (hVmono : ∀ i, ∀ x ≥ pEps, ∀ y ≥ pEps, x ≤ y → α₀ * (y - x) ≤ V i y - V i x)
    {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (b : ι → ℝ) :
    ∃! p : ι → ℝ, pressureResidual V pEps M T b p = 0 := by
  let e := Fintype.equivFin ι
  let L : EuclideanSpace ℝ (Fin (Fintype.card ι)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
  let Top := pressureDualOp V pEps M T b
  let Tfin : EuclideanSpace ℝ (Fin (Fintype.card ι)) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin (Fintype.card ι))) :=
    fun u ↦ (Top (L u)).comp L.toContinuousLinearMap
  have hStrict_top := pressureDualOp_isStrictlyMonotone hM hα₀ hVmono hT b
  have hHemi_top := pressureDualOp_isHemicontinuous M hVcont T b
  have hCoerc_top := (pressureDualOp_isCoercive hM hα₀ hVmono hT b).isAlmostCoercive 0
  have hStrict_fin : MonotoneOperator.IsStrictlyMonotone Tfin := by
    rw [MonotoneOperator.isStrictlyMonotone_iff]
    intro u v huv
    have hLuv : L u ≠ L v := fun h ↦ huv (L.injective h)
    have hpos := MonotoneOperator.isStrictlyMonotone_iff.mp hStrict_top hLuv
    simpa [Tfin, Top, map_sub] using hpos
  have hHemi_fin : MonotoneOperator.IsHemicontinuous Tfin :=
    hHemi_top.comp_continuousLinearMap L.toContinuousLinearMap
  have hCoerc_fin : MonotoneOperator.IsAlmostCoercive Tfin 0 := by
    rw [MonotoneOperator.isAlmostCoercive_iff]
    obtain ⟨R, hRpos, hR⟩ := MonotoneOperator.isAlmostCoercive_iff.mp hCoerc_top
    refine ⟨R, hRpos, fun u hu ↦ ?_⟩
    have huL : R < ‖L u‖ := by simpa only [L.norm_map] using hu
    simpa [Tfin, Top] using hR (L u) huL
  obtain ⟨ustar, hustar_eq, hustar_uniq⟩ :=
    MonotoneOperator.existsUnique_euclidean_eq_of_isStrictlyMonotone_of_isHemicontinuous
      (Fintype.card ι) hStrict_fin hHemi_fin hCoerc_fin
  have hTfin_zero_iff : ∀ u, Tfin u = 0 ↔ Top (L u) = 0 := fun u ↦ by
    constructor
    · intro h
      ext w
      have hw := DFunLike.congr_fun h (L.symm w)
      simpa [Tfin] using hw
    · intro h
      ext w
      simp [Tfin, h]
  refine ⟨(L ustar).ofLp, (pressureDualOp_eq_zero_iff V pEps M T b (L ustar)).mp
    ((hTfin_zero_iff ustar).mp hustar_eq), fun p hp ↦ ?_⟩
  let pE : EuclideanSpace ℝ ι := WithLp.toLp 2 p
  have hp_top : Top pE = 0 := (pressureDualOp_eq_zero_iff V pEps M T b pE).mpr hp
  have hp_fin : Tfin (L.symm pE) = 0 :=
    (hTfin_zero_iff (L.symm pE)).mpr (by simpa using hp_top)
  have hu : L.symm pE = ustar := hustar_uniq (L.symm pE) hp_fin
  have hpE : pE = L ustar := by rw [← hu, L.apply_symm_apply]
  exact congrArg WithLp.ofLp hpE

/-- Primitive `V̂_mod(p) = ∫_{pEps}^p V_mod(s) ds` of the modified internal energy law
(`main.tex`, line 1677). -/
noncomputable def vModPrimitive (V : ℝ → ℝ) (pEps M p : ℝ) : ℝ :=
  ∫ s in pEps..p, vMod V pEps M s

/-- Definitional unfolding of `vModPrimitive`. -/
theorem vModPrimitive_def (V : ℝ → ℝ) (pEps M : ℝ) :
    vModPrimitive V pEps M = fun p ↦ ∫ s in pEps..p, vMod V pEps M s := (rfl)

/-- Pointwise evaluation of `vModPrimitive`. -/
@[simp, grind =]
theorem vModPrimitive_apply (V : ℝ → ℝ) (pEps M p : ℝ) :
    vModPrimitive V pEps M p = ∫ s in pEps..p, vMod V pEps M s := (rfl)

/-- Global differentiability `HasDerivAt (vModPrimitive V pEps M) (vMod V pEps M p) p`
whenever `V` is continuous on `[pEps, ∞)`. -/
theorem hasDerivAt_vModPrimitive {V : ℝ → ℝ} {pEps : ℝ} (M : ℝ)
    (hV : ContinuousOn V (Set.Ici pEps)) (p : ℝ) :
    HasDerivAt (vModPrimitive V pEps M) (vMod V pEps M p) p := by
  have hcont := vMod_continuous M hV
  simpa only [vModPrimitive_def] using
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable pEps p)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Strong convexity of `vModPrimitive V pEps M` with modulus `min M α₀` (`main.tex`, line 1687). -/
theorem strongConvexOn_vModPrimitive {V : ℝ → ℝ} {pEps M α₀ : ℝ}
    (hVcont : ContinuousOn V (Set.Ici pEps))
    (hVmono : ∀ x ≥ pEps, ∀ y ≥ pEps, x ≤ y → α₀ * (y - x) ≤ V y - V x) :
    StrongConvexOn Set.univ (min M α₀) (vModPrimitive V pEps M) := by
  rw [PaperLib.Optimization.FirstOrder.strongConvexOn_iff_monotoneOn_deriv_sub convex_univ
    fun x _ ↦ hasDerivAt_vModPrimitive M hVcont x]
  intro p _ q _ hpq
  have hsm := vMod_strongMonotone (M := M) hVmono hpq
  linarith

/-- Variational energy potential `Φ(p) = ∑_i V̂_mod,i(p_i) + (1 / 2) pᵀ T p - bᵀ p`
(`main.tex`, lines 1672–1676). -/
noncomputable def pressurePotential {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (b : ι → ℝ) (p : EuclideanSpace ℝ ι) : ℝ :=
  (∑ i : ι, vModPrimitive (V i) pEps M (p i)) +
    ((1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (T *ᵥ p.ofLp)) - b ⬝ᵥ p.ofLp)

/-- Definitional unfolding of `pressurePotential`. -/
theorem pressurePotential_def {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (b : ι → ℝ) :
    pressurePotential V pEps M T b = fun p ↦
      (∑ i : ι, vModPrimitive (V i) pEps M (p i)) +
        ((1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (T *ᵥ p.ofLp)) - b ⬝ᵥ p.ofLp) := (rfl)

/-- Pointwise evaluation of `pressurePotential`. -/
@[simp, grind =]
theorem pressurePotential_apply {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (b : ι → ℝ) (p : EuclideanSpace ℝ ι) :
    pressurePotential V pEps M T b p =
      (∑ i : ι, vModPrimitive (V i) pEps M (p i)) +
        ((1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (T *ᵥ p.ofLp)) - b ⬝ᵥ p.ofLp) := (rfl)

private lemma hasFDerivAt_quadLinear {ι : Type*} [Fintype ι] {T : Matrix ι ι ℝ}
    (hSymm : T.IsSymm) (b : ι → ℝ) (p : EuclideanSpace ℝ ι) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (q.ofLp ⬝ᵥ (T *ᵥ q.ofLp)) - b ⬝ᵥ q.ofLp)
      (innerSL ℝ (WithLp.toLp 2 (T *ᵥ p.ofLp - b))) p := by
  let proj : ι → EuclideanSpace ℝ ι →L[ℝ] ℝ := fun i ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i
  have hproj : ∀ i, HasFDerivAt (fun q : EuclideanSpace ℝ ι ↦ q i) (proj i) p :=
    fun i ↦ (proj i).hasFDerivAt
  have hrow : ∀ i, HasFDerivAt (fun q : EuclideanSpace ℝ ι ↦ (T *ᵥ q.ofLp) i)
      (∑ j : ι, T i j • proj j) p := fun i ↦ by
    have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset ι)) fun j _ ↦
      ((hproj j).const_mul (T i j))
    convert hsum using 1
    ext q
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
  have hterm : ∀ i, HasFDerivAt (fun q : EuclideanSpace ℝ ι ↦ q i * (T *ᵥ q.ofLp) i)
      (p i • (∑ j : ι, T i j • proj j) + (T *ᵥ p.ofLp) i • proj i) p :=
    fun i ↦ (hproj i).mul (hrow i)
  have hquad_raw := HasFDerivAt.sum (u := (Finset.univ : Finset ι)) fun i _ ↦ hterm i
  have hlin_raw := HasFDerivAt.sum (u := (Finset.univ : Finset ι)) fun i _ ↦
    (hproj i).const_mul (b i)
  have hcomb := (hquad_raw.const_mul (1 / 2 : ℝ)).sub hlin_raw
  have hclm :
      (1 / 2 : ℝ) • (∑ i : ι, (p i • (∑ j : ι, T i j • proj j) + (T *ᵥ p.ofLp) i • proj i)) -
        (∑ i : ι, b i • proj i) =
      innerSL ℝ (WithLp.toLp 2 (T *ᵥ p.ofLp - b)) := by
    ext v
    simp only [sub_apply, smul_apply,
      FunLike.coe_sum, Finset.sum_apply, add_apply,
      smul_eq_mul, proj, PiLp.proj_apply, innerSL_apply_apply, PiLp.inner_apply,
      Real.inner_apply, Pi.sub_apply]
    have hswap : (∑ i : ι, p i * ∑ j : ι, T i j * v j) =
        ∑ i : ι, (T *ᵥ p.ofLp) i * v i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym_col : ∑ i : ι, p i * T i j = (T *ᵥ p.ofLp) j := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hSymm.apply j i, mul_comm]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hsym_col]
    simp only [Finset.sum_add_distrib, hswap]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hclm] at hcomb
  convert hcomb using 1
  ext q
  simp only [Pi.sub_apply, Finset.sum_apply, dotProduct]

/-- Fréchet derivative of `pressurePotential`: `DΦ(p) = ⟪V_mod(p) + T *ᵥ p - b, ·⟫`
(`main.tex`, line 1679). -/
theorem hasFDerivAt_pressurePotential {ι : Type*} [Fintype ι] {V : ι → ℝ → ℝ}
    {pEps M : ℝ} (hVcont : ∀ i, ContinuousOn (V i) (Set.Ici pEps))
    {T : Matrix ι ι ℝ} (hSymm : T.IsSymm) (b : ι → ℝ) (p : EuclideanSpace ℝ ι) :
    HasFDerivAt (pressurePotential V pEps M T b)
      (innerSL ℝ (WithLp.toLp 2 (pressureResidual V pEps M T b p.ofLp))) p := by
  let proj : ι → EuclideanSpace ℝ ι →L[ℝ] ℝ := fun i ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i
  have hproj : ∀ i, HasFDerivAt (fun q : EuclideanSpace ℝ ι ↦ q i) (proj i) p :=
    fun i ↦ (proj i).hasFDerivAt
  have hv_i : ∀ i, HasFDerivAt (fun q : EuclideanSpace ℝ ι ↦ vModPrimitive (V i) pEps M (q i))
      (vMod (V i) pEps M (p i) • proj i) p := fun i ↦ by
    have hcomp := (hasDerivAt_vModPrimitive M (hVcont i) (p i)).comp_hasFDerivAt p (hproj i)
    exact hcomp
  have hv_sum := HasFDerivAt.sum (u := (Finset.univ : Finset ι)) fun i _ ↦ hv_i i
  have hsum := hv_sum.add (hasFDerivAt_quadLinear hSymm b p)
  have hclm : (∑ i : ι, vMod (V i) pEps M (p i) • proj i) +
      innerSL ℝ (WithLp.toLp 2 (T *ᵥ p.ofLp - b)) =
      innerSL ℝ (WithLp.toLp 2 (pressureResidual V pEps M T b p.ofLp)) := by
    ext v
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, proj, PiLp.proj_apply,
      innerSL_apply_apply, PiLp.inner_apply, Real.inner_apply, Pi.sub_apply,
      pressureResidual_apply_vMod, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hclm] at hsum
  convert hsum using 1
  ext q
  simp only [Pi.add_apply, pressurePotential_apply, Finset.sum_apply]

/-- Gradient formula `∇Φ(p) = V_mod(p) + T *ᵥ p - b` (`main.tex`, line 1679). -/
theorem hasGradientAt_pressurePotential {ι : Type*} [Fintype ι] {V : ι → ℝ → ℝ}
    {pEps M : ℝ} (hVcont : ∀ i, ContinuousOn (V i) (Set.Ici pEps))
    {T : Matrix ι ι ℝ} (hSymm : T.IsSymm) (b : ι → ℝ) (p : EuclideanSpace ℝ ι) :
    HasGradientAt (pressurePotential V pEps M T b)
      (WithLp.toLp 2 (pressureResidual V pEps M T b p.ofLp)) p :=
  PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (hasFDerivAt_pressurePotential hVcont hSymm b p)

/-- Strong convexity of `pressurePotential` with modulus `min M α₀` (`main.tex`, line 1689). -/
theorem strongConvexOn_pressurePotential {ι : Type*} [Fintype ι] {V : ι → ℝ → ℝ}
    {pEps M α₀ : ℝ} (hVcont : ∀ i, ContinuousOn (V i) (Set.Ici pEps))
    (hVmono : ∀ i, ∀ x ≥ pEps, ∀ y ≥ pEps, x ≤ y → α₀ * (y - x) ≤ V i y - V i x)
    {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (b : ι → ℝ) :
    StrongConvexOn Set.univ (min M α₀) (pressurePotential V pEps M T b) := by
  have hSymm : T.IsSymm := by
    ext i j
    simpa [Matrix.IsHermitian] using congr_fun₂ hT.isHermitian.eq i j
  rw [PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt
    convex_univ (fun p _ ↦ hasGradientAt_pressurePotential hVcont hSymm b p)]
  intro x _ y _
  exact pressureResidual_strongMonotone (M := M) hVmono hT b y x

/-- First-order optimality equivalence (`main.tex`, lines 1681–1691): `p` globally minimizes
`pressurePotential` iff `pressureResidual V pEps M T b p.ofLp = 0`. -/
theorem isMinOn_pressurePotential_iff_pressureSystem {ι : Type*} [Fintype ι]
    {V : ι → ℝ → ℝ} {pEps M α₀ : ℝ} (hM : 0 ≤ M) (hα₀ : 0 ≤ α₀)
    (hVcont : ∀ i, ContinuousOn (V i) (Set.Ici pEps))
    (hVmono : ∀ i, ∀ x ≥ pEps, ∀ y ≥ pEps, x ≤ y → α₀ * (y - x) ≤ V i y - V i x)
    {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (b : ι → ℝ) (p : EuclideanSpace ℝ ι) :
    IsMinOn (pressurePotential V pEps M T b) Set.univ p ↔
      pressureResidual V pEps M T b p.ofLp = 0 := by
  have hSymm : T.IsSymm := by
    ext i j
    simpa [Matrix.IsHermitian] using congr_fun₂ hT.isHermitian.eq i j
  have hsc := strongConvexOn_pressurePotential (M := M) hVcont hVmono hT b
  have hconv : ConvexOn ℝ Set.univ (pressurePotential V pEps M T b) :=
    (hsc.mono (le_min hM hα₀)).convexOn (fun _ ↦ by norm_num)
  rw [PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn hconv
    (hasGradientAt_pressurePotential hVcont hSymm b) p]
  constructor
  · intro h
    exact congrArg WithLp.ofLp h
  · intro h
    rw [h]
    rfl

/-- Grid specialization (`lem:pos_T` + `prop:pos_wellposed`): on any `Grid2D` with
nonnegative face weights `wxFace, wyFace` (in particular, `xFaceWeight`/`yFaceWeight` with
`0 < h`, `0 ≤ κ`), the modified pressure system `V_mod(p) + T *ᵥ p = b` admits a unique solution
for every `b : G.CellIdx → ℝ`. -/
theorem pressureSystem_existsUnique_grid (G : Grid2D) {wxFace wyFace : G.CellIdx → ℝ}
    (hwx : ∀ f, 0 ≤ wxFace f) (hwy : ∀ f, 0 ≤ wyFace f)
    {V : G.CellIdx → ℝ → ℝ} {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hVcont : ∀ c, ContinuousOn (V c) (Set.Ici pEps))
    (hVmono : ∀ c, ∀ x ≥ pEps, ∀ y ≥ pEps, x ≤ y → α₀ * (y - x) ≤ V c y - V c x)
    (b : G.CellIdx → ℝ) :
    ∃! p : G.CellIdx → ℝ,
      pressureResidual V pEps M (pressureMatrix G wxFace wyFace) b p = 0 :=
  existsUnique_pressureSolution hM hα₀ hVcont hVmono (pressureMatrix_posSemidef hwx hwy) b

end WellPosedness

end Papers.arxiv_2608_15837
