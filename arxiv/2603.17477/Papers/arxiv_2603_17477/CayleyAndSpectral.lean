module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "A New Fractional Step
   Structure Preserving Method for The Landau-Lifshitz-Gilbert Equation", arXiv:2603.17477 (v1),
   https://arxiv.org/abs/2603.17477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cayley Precession Algebra, Cramer Solvers, and Spectral Stability

This module develops the three-dimensional Euclidean magnetization cross-product algebra,
the continuous and Crank–Nicolson linear precession equations, the orthogonal Rodrigues–Cayley
precession matrix, the explicit Cramer-rule linear solvers and complex spectral stability of the
three fractional-step coefficient matrices, and the stiff Dahlquist test analysis comparing
Forward Euler and Backward Euler time integration (`arXiv:2603.17477v1`), all proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_17477.MagVec`, `Papers.arxiv_2603_17477.magVecOf`,
  `Papers.arxiv_2603_17477.magCross`, `Papers.arxiv_2603_17477.crossSkewMatrix`:
  three-dimensional Euclidean magnetization vectors, cross-product algebra, vector triple
  product, Lagrange norm identity, and skew-symmetric matrix representation.
* `Papers.arxiv_2603_17477.HasLinearPrecession`,
  `Papers.arxiv_2603_17477.IsCNPrecessionStep`,
  `Papers.arxiv_2603_17477.cayleyPrecessionMatrix`:
  continuous linear vectorial precession, Crank–Nicolson midpoint precession step, norm
  conservation, `3 × 3` skew-symmetric matrix formulation, and repaired orthogonal
  Rodrigues–Cayley rotation matrix `A = (I + β S_a)⁻¹ (I - β S_a)` with `Aᵀ A = I` and `det A = 1`.
* `Papers.arxiv_2603_17477.paperDisplayedPrecessionMatrix`,
  `Papers.arxiv_2603_17477.paperDisplayedPrecessionMatrix_counterexample`:
  verbatim transcription of the displayed rational precession matrix from the source preprint
  together with a concrete unit-norm counterexample violating norm preservation and the
  Crank–Nicolson step equation.
* `Papers.arxiv_2603_17477.step1CoeffMatrix`, `Papers.arxiv_2603_17477.step2CoeffMatrix`,
  `Papers.arxiv_2603_17477.step3CoeffMatrix`, `Papers.arxiv_2603_17477.cramerSolve`:
  fractional-step `3 × 3` coefficient matrices, closed-form linear and Cramer-rule solvers,
  characteristic polynomials, and complex eigenvalue norm formulas and bounds (`norm_one_add_I_mul`,
  `norm_one_sub_I_mul`, `step2CoeffMatrix_eigenvalue_norm_eq`,
  `step2CoeffMatrix_inv_eigenvalue_norm_eq_and_le`, `step3CoeffMatrix_eigenvalue_norm_eq`,
  `step3CoeffMatrix_inv_eigenvalue_norm_eq_and_le`).
* `Papers.arxiv_2603_17477.explicitTimeStep`, `Papers.arxiv_2603_17477.forwardEulerStep`,
  `Papers.arxiv_2603_17477.IsImplicitTimeStep`,
  `Papers.arxiv_2603_17477.IsBackwardEulerStep`, `Papers.arxiv_2603_17477.dahlquistRHS`:
  general explicit and implicit one-step integrators, conditional Forward Euler stability bound
  (`norm_one_add_mul_le_one_iff`, `norm_one_add_mul_lt_one_iff`,
  `norm_one_add_neg_ten_mul_lt_one_iff`, `norm_one_add_neg_ten_mul_le_one_iff`), and unconditional
  Backward Euler A-stability (`norm_inv_one_sub_mul_lt_one`, `norm_inv_one_sub_mul_le_one`,
  `norm_backwardEuler_dahlquist_le`).

## Source correspondence

* `draft1_simulation_v1.tex` (`arXiv:2603.17477v1`), Section 2
  (`\label{eq-CN}`, lines 269–330): linear vectorial precession ODE,
  Crank–Nicolson norm preservation, skew-symmetric linear system, and Cayley rotation matrix `A`.
* `draft1_simulation_v1.tex` (`arXiv:2603.17477v1`), Section 2
  (lines 388–437), Section 3 Remark (lines 678–756), and Section 3.2 (lines 922–971):
  fractional-step coefficient matrices, Cramer's rule formulas `|A_i|`, `|A_{i,1}|`, `|A_{i,2}|`,
  `|A_{i,3}|`, characteristic polynomials, and inverse eigenvalue stability bounds.
* `draft1_simulation_v1.tex` (`arXiv:2603.17477v1`), Section 3.2
  Remark (lines 973–1024): explicit and implicit time integration and stiff linear test equation
  `du/dt = λ u`.

## Formalization Notes

* In `arXiv:2603.17477v1`, Section 2 (lines 323–329), the displayed rational matrix `A` omits
  the `-β²(a_j² + a_k²)` terms on the diagonal and a factor of `2` on the symmetric off-diagonal
  `β² a_i a_j` terms of `(I + β S_a)⁻¹ (I - β S_a)`, and line 329 writes
  `S = det(A) = 1 + β²(a_1² + a_2² + a_3²)` instead of `S = det(I + β S_a)` while `det(A) = 1`
  (also line 308 has a minor typographical `a_3` in place of `a_2` in entry `(1, 3)` of the
  right-hand factor). Both the repaired matrix `cayleyPrecessionMatrix` and the counterexample
  `paperDisplayedPrecessionMatrix_counterexample` are proved here.
-/

@[expose] public section

namespace Papers.arxiv_2603_17477

open scoped InnerProductSpace Matrix

/-! ### Part 1: Euclidean 3D Magnetization Vectors & Cross-Product Algebra -/

/-- Three-dimensional real Euclidean space representing a pointwise magnetization vector. -/
abbrev MagVec : Type := EuclideanSpace ℝ (Fin 3)

/-- Constructs a three-dimensional Euclidean magnetization vector from its Cartesian coordinates. -/
def magVecOf (x y z : ℝ) : MagVec := WithLp.toLp 2 ![x, y, z]

/-- Unfolds `magVecOf` into `WithLp.toLp 2 ![x, y, z]`. -/
theorem magVecOf_def (x y z : ℝ) : magVecOf x y z = WithLp.toLp 2 ![x, y, z] := rfl

/-- First Cartesian coordinate of `magVecOf x y z`. -/
@[simp, grind =] theorem magVecOf_apply_zero (x y z : ℝ) : magVecOf x y z 0 = x := rfl

/-- Second Cartesian coordinate of `magVecOf x y z`. -/
@[simp, grind =] theorem magVecOf_apply_one (x y z : ℝ) : magVecOf x y z 1 = y := rfl

/-- Third Cartesian coordinate of `magVecOf x y z`. -/
@[simp, grind =] theorem magVecOf_apply_two (x y z : ℝ) : magVecOf x y z 2 = z := rfl

/-- Squared Euclidean norm of a three-dimensional magnetization vector in coordinates. -/
theorem norm_sq_magVec (v : MagVec) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Euclidean inner product of two three-dimensional magnetization vectors in coordinates. -/
theorem inner_magVec (u v : MagVec) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

/-- Squared Euclidean norm of `magVecOf x y z`. -/
@[simp, grind =] theorem norm_sq_magVecOf (x y z : ℝ) :
    ‖magVecOf x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_sq_magVec, magVecOf_apply_zero, magVecOf_apply_one, magVecOf_apply_two]

/-- Euclidean cross product on three-dimensional magnetization vectors. -/
def magCross (u v : MagVec) : MagVec := WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

/-- Unfolds `magCross` to the underlying `Fin 3 → ℝ` cross product wrapped in `WithLp.toLp 2`. -/
theorem magCross_def (u v : MagVec) :
    magCross u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := rfl

/-- First coordinate of the cross product `magCross u v`. -/
@[simp, grind =] theorem magCross_apply_zero (u v : MagVec) :
    magCross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

/-- Second coordinate of the cross product `magCross u v`. -/
@[simp, grind =] theorem magCross_apply_one (u v : MagVec) :
    magCross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

/-- Third coordinate of the cross product `magCross u v`. -/
@[simp, grind =] theorem magCross_apply_two (u v : MagVec) :
    magCross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private lemma magVec_ext {u v : MagVec} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext i; fin_cases i <;> assumption

/-- The cross product of any magnetization vector with itself vanishes. -/
@[simp, grind =] theorem magCross_self (u : MagVec) : magCross u u = 0 := by
  apply magVec_ext <;> simp <;> ring

/-- Anticommutativity of the Euclidean cross product. -/
theorem magCross_anticomm (u v : MagVec) : magCross u v = -magCross v u := by
  apply magVec_ext <;> simp <;> ring

/-- Left annihilation of the cross product by the zero vector. -/
@[simp, grind =] theorem magCross_zero_left (v : MagVec) : magCross 0 v = 0 := by
  apply magVec_ext <;> simp

/-- Right annihilation of the cross product by the zero vector. -/
@[simp, grind =] theorem magCross_zero_right (u : MagVec) : magCross u 0 = 0 := by
  apply magVec_ext <;> simp

/-- Left additivity of the Euclidean cross product. -/
theorem magCross_add_left (u₁ u₂ v : MagVec) :
    magCross (u₁ + u₂) v = magCross u₁ v + magCross u₂ v := by apply magVec_ext <;> simp <;> ring

/-- Right additivity of the Euclidean cross product. -/
theorem magCross_add_right (u v₁ v₂ : MagVec) :
    magCross u (v₁ + v₂) = magCross u v₁ + magCross u v₂ := by apply magVec_ext <;> simp <;> ring

/-- Left subtraction distributivity of the Euclidean cross product. -/
theorem magCross_sub_left (u₁ u₂ v : MagVec) :
    magCross (u₁ - u₂) v = magCross u₁ v - magCross u₂ v := by apply magVec_ext <;> simp <;> ring

/-- Right subtraction distributivity of the Euclidean cross product. -/
theorem magCross_sub_right (u v₁ v₂ : MagVec) :
    magCross u (v₁ - v₂) = magCross u v₁ - magCross u v₂ := by apply magVec_ext <;> simp <;> ring

/-- Left scalar homogeneity of the Euclidean cross product. -/
theorem magCross_smul_left (c : ℝ) (u v : MagVec) :
    magCross (c • u) v = c • magCross u v := by apply magVec_ext <;> simp <;> ring

/-- Right scalar homogeneity of the Euclidean cross product. -/
theorem magCross_smul_right (c : ℝ) (u v : MagVec) :
    magCross u (c • v) = c • magCross u v := by apply magVec_ext <;> simp <;> ring

/-- Orthogonality of `magCross u v` with its first factor `u` on the right. -/
@[simp, grind =] theorem inner_magCross_self_left (u v : MagVec) : ⟪magCross u v, u⟫_ℝ = 0 := by
  rw [inner_magVec]; simp; ring

/-- Orthogonality of `magCross u v` with its second factor `v` on the right. -/
@[simp, grind =] theorem inner_magCross_self_right (u v : MagVec) : ⟪magCross u v, v⟫_ℝ = 0 := by
  rw [inner_magVec]; simp; ring

/-- Orthogonality of `u` with `magCross u v` on the left. -/
@[simp, grind =] theorem inner_self_magCross_left (u v : MagVec) : ⟪u, magCross u v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_magCross_self_left]

/-- Orthogonality of `v` with `magCross u v` on the left. -/
@[simp, grind =] theorem inner_self_magCross_right (u v : MagVec) : ⟪v, magCross u v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_magCross_self_right]

/-- Vector triple product expansion `u × (v × w) = ⟪u, w⟫ v - ⟪u, v⟫ w`. -/
theorem magCross_magCross (u v w : MagVec) :
    magCross u (magCross v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  apply magVec_ext <;> simp [inner_magVec] <;> ring

/-- Lagrange's identity for the squared Euclidean norm of a cross product. -/
theorem norm_sq_magCross (u v : MagVec) :
    ‖magCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [norm_sq_magVec, norm_sq_magVec, norm_sq_magVec, inner_magVec]; simp; ring

/-- Submultiplicative Euclidean norm bound `‖u × v‖ ≤ ‖u‖ ‖v‖`. -/
theorem norm_magCross_le (u v : MagVec) : ‖magCross u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖magCross u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_magCross, mul_pow]; linarith [sq_nonneg (⟪u, v⟫_ℝ)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Skew-symmetric `3 × 3` matrix representing the right cross-product operator `v ↦ v × w`. -/
def crossSkewMatrix (w : MagVec) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, w 2, -w 1], ![-w 2, 0, w 0], ![w 1, -w 0, 0]]

/-- Unfolds `crossSkewMatrix` into its explicit `3 × 3` matrix entries. -/
theorem crossSkewMatrix_def (w : MagVec) :
    crossSkewMatrix w = Matrix.of ![![0, w 2, -w 1], ![-w 2, 0, w 0], ![w 1, -w 0, 0]] := rfl

/-- Skew-symmetry `(crossSkewMatrix w)ᵀ = -crossSkewMatrix w`. -/
theorem crossSkewMatrix_transpose (w : MagVec) : (crossSkewMatrix w)ᵀ = -crossSkewMatrix w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [crossSkewMatrix]

/-- Action of `crossSkewMatrix w` on a vector equals the right cross product `magCross v w`. -/
theorem toLp_crossSkewMatrix_mulVec (w v : MagVec) :
    WithLp.toLp 2 (crossSkewMatrix w *ᵥ WithLp.ofLp v) = magCross v w := by
  apply magVec_ext <;> simp [crossSkewMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Scalar linearity of `crossSkewMatrix`. -/
theorem crossSkewMatrix_smul (c : ℝ) (w : MagVec) :
    crossSkewMatrix (c • w) = c • crossSkewMatrix w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [crossSkewMatrix]

/-! ### Part 2: Linear Vectorial Precession, Repaired Rodrigues–Cayley Matrix & Erratum 1 -/

/-- Continuous linear vectorial precession equation `dm/dt = -m × a` with constant vector `a`. -/
def HasLinearPrecession (a : MagVec) (m : ℝ → MagVec) : Prop :=
  ∀ t, HasDerivAt m (-magCross (m t) a) t

/-- Unfolds `HasLinearPrecession` to its pointwise `HasDerivAt` condition. -/
theorem hasLinearPrecession_def (a : MagVec) (m : ℝ → MagVec) :
    HasLinearPrecession a m ↔ ∀ t, HasDerivAt m (-magCross (m t) a) t := Iff.rfl

/-- Exact conservation of the squared Euclidean norm along continuous linear precession. -/
theorem norm_sq_eq_of_hasLinearPrecession {a : MagVec} {m : ℝ → MagVec}
    (hm : HasLinearPrecession a m) (t : ℝ) : ‖m t‖ ^ 2 = ‖m 0‖ ^ 2 := by
  have hderiv : ∀ s, HasDerivAt (fun s => ‖m s‖ ^ 2) 0 s := fun s => by
    have hns := (hm s).norm_sq
    rwa [inner_neg_right, inner_self_magCross_left, neg_zero, mul_zero] at hns
  exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0

/-- Exact conservation of the Euclidean norm along continuous linear precession. -/
theorem norm_eq_of_hasLinearPrecession {a : MagVec} {m : ℝ → MagVec}
    (hm : HasLinearPrecession a m) : ∀ t, ‖m t‖ = ‖m 0‖ := fun t =>
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_eq_of_hasLinearPrecession hm t)

/-- Crank–Nicolson midpoint time-stepping relation `mNext - mCurr = -dt • (((mNext + mCurr)/2) × a)`
for the linear vectorial precession equation. -/
def IsCNPrecessionStep (a : MagVec) (dt : ℝ) (mCurr mNext : MagVec) : Prop :=
  mNext - mCurr = -dt • magCross ((1 / 2 : ℝ) • (mNext + mCurr)) a

/-- Unfolds `IsCNPrecessionStep`. -/
theorem isCNPrecessionStep_def (a : MagVec) (dt : ℝ) (mCurr mNext : MagVec) :
    IsCNPrecessionStep a dt mCurr mNext ↔
      mNext - mCurr = -dt • magCross ((1 / 2 : ℝ) • (mNext + mCurr)) a := Iff.rfl

/-- Divided-difference form `(mNext - mCurr) / dt = -((mNext + mCurr) / 2) × a` when `dt ≠ 0`. -/
theorem isCNPrecessionStep_iff_div {a : MagVec} {dt : ℝ} (hdt : dt ≠ 0) (mCurr mNext : MagVec) :
    IsCNPrecessionStep a dt mCurr mNext ↔
      (1 / dt) • (mNext - mCurr) = -magCross ((1 / 2 : ℝ) • (mNext + mCurr)) a := by
  rw [IsCNPrecessionStep]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hsc : (1 / dt) * (-dt) = (-1 : ℝ) := by field_simp
    rw [h, smul_smul, hsc, neg_one_smul]
  · simpa only [smul_smul, mul_one_div_cancel hdt, one_smul, smul_neg, neg_smul] using
      congrArg (fun v : MagVec => dt • v) h

/-- Exact preservation of the squared Euclidean norm across a Crank–Nicolson precession step,
proved by taking the inner product of both sides with `mNext + mCurr`. -/
theorem norm_sq_eq_of_isCNPrecessionStep {a : MagVec} {dt : ℝ} {mCurr mNext : MagVec}
    (h : IsCNPrecessionStep a dt mCurr mNext) : ‖mNext‖ ^ 2 = ‖mCurr‖ ^ 2 := by
  have hin : ⟪mNext - mCurr, mNext + mCurr⟫_ℝ = 0 := by
    rw [h, magCross_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_magCross_self_left, mul_zero, mul_zero]
  have hexp : ⟪mNext - mCurr, mNext + mCurr⟫_ℝ = ‖mNext‖ ^ 2 - ‖mCurr‖ ^ 2 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm mCurr mNext]; ring
  linarith

/-- Exact preservation of the Euclidean norm across a Crank–Nicolson precession step. -/
theorem norm_eq_of_isCNPrecessionStep {a : MagVec} {dt : ℝ} {mCurr mNext : MagVec}
    (h : IsCNPrecessionStep a dt mCurr mNext) : ‖mNext‖ = ‖mCurr‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_eq_of_isCNPrecessionStep h)

/-- Equivalence between the vectorial Crank–Nicolson precession step and its compact `3 × 3`
linear matrix system `(I + S_{(dt/2)a}) mNext = (I - S_{(dt/2)a}) mCurr`. -/
theorem isCNPrecessionStep_iff_matrix (a : MagVec) (dt : ℝ) (mCurr mNext : MagVec) :
    IsCNPrecessionStep a dt mCurr mNext ↔
      (1 + crossSkewMatrix ((dt / 2) • a)) *ᵥ WithLp.ofLp mNext =
        (1 - crossSkewMatrix ((dt / 2) • a)) *ᵥ WithLp.ofLp mCurr := by
  rw [IsCNPrecessionStep]
  let w : MagVec := (dt / 2) • a
  have hrhs : -dt • magCross ((1 / 2 : ℝ) • (mNext + mCurr)) a =
      -(magCross mNext w + magCross mCurr w) := by
    have hdt_eq : (-dt) * (1 / 2 : ℝ) = -(dt / 2) := by ring
    rw [magCross_smul_left, smul_smul, hdt_eq, neg_smul, ← magCross_smul_right, magCross_add_left]
  rw [hrhs, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
  conv_rhs =>
    rw [← (WithLp.toLp_injective 2).eq_iff, WithLp.toLp_add, WithLp.toLp_sub, WithLp.toLp_ofLp,
      WithLp.toLp_ofLp, toLp_crossSkewMatrix_mulVec, toLp_crossSkewMatrix_mulVec]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · calc mNext + magCross mNext w = (mNext - mCurr) + mCurr + magCross mNext w := by abel
      _ = mCurr - magCross mCurr w := by rw [h]; abel
  · calc mNext - mCurr = (mNext + magCross mNext w) - mCurr - magCross mNext w := by abel
      _ = -(magCross mNext w + magCross mCurr w) := by rw [h]; abel

/-- Coordinate formula for `det(I + crossSkewMatrix w)`. -/
theorem det_one_add_crossSkewMatrix_coord (w : MagVec) :
    (1 + crossSkewMatrix w).det = 1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
  rw [Matrix.det_fin_three]; simp [crossSkewMatrix]; ring

/-- Determinant identity `det(I + crossSkewMatrix w) = 1 + ‖w‖²`. -/
theorem det_one_add_crossSkewMatrix (w : MagVec) : (1 + crossSkewMatrix w).det = 1 + ‖w‖ ^ 2 := by
  rw [det_one_add_crossSkewMatrix_coord, norm_sq_magVec]

/-- Strict positivity of `det(I + crossSkewMatrix w)` for every real vector `w`. -/
theorem det_one_add_crossSkewMatrix_pos (w : MagVec) : 0 < (1 + crossSkewMatrix w).det := by
  rw [det_one_add_crossSkewMatrix]; positivity

/-- Unconditional invertibility of `I + crossSkewMatrix w` over `ℝ`. -/
theorem isUnit_one_add_crossSkewMatrix (w : MagVec) : IsUnit (1 + crossSkewMatrix w) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (ne_of_gt (det_one_add_crossSkewMatrix_pos w)))

/-- Exact orthogonal Rodrigues–Cayley rotation matrix `(I + β S_a)⁻¹ (I - β S_a)` governing one
Crank–Nicolson precession step with `β = Δt / 2`. -/
noncomputable def cayleyPrecessionMatrix (β : ℝ) (a : MagVec) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := 1 + β ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)
  Matrix.of ![![(1 + β ^ 2 * (a 0 ^ 2 - a 1 ^ 2 - a 2 ^ 2)) / s,
      (-2 * β * a 2 + 2 * β ^ 2 * a 0 * a 1) / s, (2 * β * a 1 + 2 * β ^ 2 * a 0 * a 2) / s],
    ![(2 * β * a 2 + 2 * β ^ 2 * a 0 * a 1) / s, (1 + β ^ 2 * (a 1 ^ 2 - a 0 ^ 2 - a 2 ^ 2)) / s,
      (-2 * β * a 0 + 2 * β ^ 2 * a 1 * a 2) / s],
    ![(-2 * β * a 1 + 2 * β ^ 2 * a 0 * a 2) / s, (2 * β * a 0 + 2 * β ^ 2 * a 1 * a 2) / s,
      (1 + β ^ 2 * (a 2 ^ 2 - a 0 ^ 2 - a 1 ^ 2)) / s]]

/-- Unfolds `cayleyPrecessionMatrix` into its explicit rational `3 × 3` entries. -/
theorem cayleyPrecessionMatrix_def (β : ℝ) (a : MagVec) :
    cayleyPrecessionMatrix β a =
      let s := 1 + β ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)
      Matrix.of ![![(1 + β ^ 2 * (a 0 ^ 2 - a 1 ^ 2 - a 2 ^ 2)) / s,
          (-2 * β * a 2 + 2 * β ^ 2 * a 0 * a 1) / s, (2 * β * a 1 + 2 * β ^ 2 * a 0 * a 2) / s],
        ![(2 * β * a 2 + 2 * β ^ 2 * a 0 * a 1) / s,
          (1 + β ^ 2 * (a 1 ^ 2 - a 0 ^ 2 - a 2 ^ 2)) / s,
          (-2 * β * a 0 + 2 * β ^ 2 * a 1 * a 2) / s],
        ![(-2 * β * a 1 + 2 * β ^ 2 * a 0 * a 2) / s, (2 * β * a 0 + 2 * β ^ 2 * a 1 * a 2) / s,
          (1 + β ^ 2 * (a 2 ^ 2 - a 0 ^ 2 - a 1 ^ 2)) / s]] := rfl

/-- Exact matrix factorization `(I + S_{β a}) * cayleyPrecessionMatrix β a = I - S_{β a}`. -/
theorem one_add_crossSkewMatrix_mul_cayleyPrecessionMatrix (β : ℝ) (a : MagVec) :
    (1 + crossSkewMatrix (β • a)) * cayleyPrecessionMatrix β a = 1 - crossSkewMatrix (β • a) := by
  have hs : 1 + β ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cayleyPrecessionMatrix, crossSkewMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- Representation of `cayleyPrecessionMatrix` as `(I + S_{β a})⁻¹ * (I - S_{β a})`. -/
theorem cayleyPrecessionMatrix_eq_inv_mul (β : ℝ) (a : MagVec) :
    cayleyPrecessionMatrix β a =
      (1 + crossSkewMatrix (β • a))⁻¹ * (1 - crossSkewMatrix (β • a)) := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_crossSkewMatrix (β • a))
  rw [← one_add_crossSkewMatrix_mul_cayleyPrecessionMatrix β a,
    Matrix.nonsing_inv_mul_cancel_left _ _ hunit]

/-- Orthogonality `(cayleyPrecessionMatrix β a)ᵀ * cayleyPrecessionMatrix β a = 1`. -/
theorem cayleyPrecessionMatrix_transpose_mul_self (β : ℝ) (a : MagVec) :
    (cayleyPrecessionMatrix β a)ᵀ * cayleyPrecessionMatrix β a = 1 := by
  let K := crossSkewMatrix (β • a)
  have hunit : IsUnit (1 + K) := isUnit_one_add_crossSkewMatrix (β • a)
  have hPA : (1 + K) * cayleyPrecessionMatrix β a = 1 - K :=
    one_add_crossSkewMatrix_mul_cayleyPrecessionMatrix β a
  have hPQ : (1 + K) * (1 - K) = (1 - K) * (1 + K) := by noncomm_ring
  have hAP : cayleyPrecessionMatrix β a * (1 + K) = 1 - K :=
    hunit.mul_left_cancel (by rw [← mul_assoc, hPA, hPQ])
  have hPT : (1 + K)ᵀ = 1 - K := by simp [K, crossSkewMatrix_transpose, sub_eq_add_neg]
  have hQT : (1 - K)ᵀ = 1 + K := by simp [K, crossSkewMatrix_transpose, sub_eq_add_neg]
  have hATQ : (cayleyPrecessionMatrix β a)ᵀ * (1 - K) = 1 + K := by
    simpa only [Matrix.transpose_mul, hPT, hQT] using congrArg Matrix.transpose hPA
  exact hunit.mul_right_cancel (by rw [mul_assoc, hAP, hATQ, one_mul])

/-- Special orthogonality `det (cayleyPrecessionMatrix β a) = 1`. -/
theorem det_cayleyPrecessionMatrix (β : ℝ) (a : MagVec) :
    (cayleyPrecessionMatrix β a).det = 1 := by
  let P := 1 + crossSkewMatrix (β • a)
  let Q := 1 - crossSkewMatrix (β • a)
  have hdet_mul : P.det * (cayleyPrecessionMatrix β a).det = Q.det := by
    rw [← Matrix.det_mul, one_add_crossSkewMatrix_mul_cayleyPrecessionMatrix β a]
  have hPT : Pᵀ = Q := by simp [P, Q, crossSkewMatrix_transpose, sub_eq_add_neg]
  have hdet_eq : Q.det = P.det := by rw [← hPT, Matrix.det_transpose]
  nlinarith [det_one_add_crossSkewMatrix_pos (β • a)]

/-- Equivalence between the Crank–Nicolson precession step and explicit multiplication by the
orthogonal Rodrigues–Cayley matrix `cayleyPrecessionMatrix (dt / 2) a`. -/
theorem isCNPrecessionStep_iff_cayley (a : MagVec) (dt : ℝ) (mCurr mNext : MagVec) :
    IsCNPrecessionStep a dt mCurr mNext ↔
      WithLp.ofLp mNext = cayleyPrecessionMatrix (dt / 2) a *ᵥ WithLp.ofLp mCurr := by
  rw [isCNPrecessionStep_iff_matrix]
  let P := 1 + crossSkewMatrix ((dt / 2) • a)
  have hdet := (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_one_add_crossSkewMatrix ((dt / 2) • a))
  refine ⟨fun h => ?_, fun h => by
    rw [h, Matrix.mulVec_mulVec, one_add_crossSkewMatrix_mul_cayleyPrecessionMatrix (dt / 2) a]⟩
  calc WithLp.ofLp mNext = P⁻¹ *ᵥ (P *ᵥ WithLp.ofLp mNext) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = cayleyPrecessionMatrix (dt / 2) a *ᵥ WithLp.ofLp mCurr := by
        rw [h, Matrix.mulVec_mulVec, ← cayleyPrecessionMatrix_eq_inv_mul]

/-- Verbatim rational `3 × 3` matrix printed in the source preprint for the linear precession step
(which omits `-β²(a_j² + a_k²)` on the diagonal and a factor of `2` on the symmetric off-diagonal
`β² a_i a_j` terms). -/
noncomputable def paperDisplayedPrecessionMatrix (β : ℝ) (a : MagVec) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (1 + β ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2))) •
    Matrix.of ![![1 + β ^ 2 * a 0 ^ 2, -2 * β * a 2 + β ^ 2 * a 0 * a 1,
        2 * β * a 1 + β ^ 2 * a 0 * a 2],
      ![2 * β * a 2 + β ^ 2 * a 0 * a 1, 1 + β ^ 2 * a 1 ^ 2, -2 * β * a 0 + β ^ 2 * a 1 * a 2],
      ![-2 * β * a 1 + β ^ 2 * a 0 * a 2, 2 * β * a 0 + β ^ 2 * a 1 * a 2, 1 + β ^ 2 * a 2 ^ 2]]

/-- Unfolds `paperDisplayedPrecessionMatrix`. -/
theorem paperDisplayedPrecessionMatrix_def (β : ℝ) (a : MagVec) :
    paperDisplayedPrecessionMatrix β a =
      (1 / (1 + β ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2))) •
        Matrix.of ![![1 + β ^ 2 * a 0 ^ 2, -2 * β * a 2 + β ^ 2 * a 0 * a 1,
            2 * β * a 1 + β ^ 2 * a 0 * a 2],
          ![2 * β * a 2 + β ^ 2 * a 0 * a 1, 1 + β ^ 2 * a 1 ^ 2,
            -2 * β * a 0 + β ^ 2 * a 1 * a 2],
          ![-2 * β * a 1 + β ^ 2 * a 0 * a 2, 2 * β * a 0 + β ^ 2 * a 1 * a 2,
            1 + β ^ 2 * a 2 ^ 2]] := rfl

/-- Concrete unit-magnetization counterexample showing that for `a = (1, 0, 0)`, `dt = 2`, and
unit vector `mCurr = (0, 1, 0)`, `paperDisplayedPrecessionMatrix (dt / 2) a` produces squared norm
`5 / 4 ≠ 1`, fails to satisfy `IsCNPrecessionStep`, and `det(cayleyPrecessionMatrix) = 1 ≠ 2`. -/
theorem paperDisplayedPrecessionMatrix_counterexample :
    let a : MagVec := magVecOf 1 0 0
    let dt : ℝ := 2
    let mCurr : MagVec := magVecOf 0 1 0
    let mBad : MagVec :=
      WithLp.toLp 2 (paperDisplayedPrecessionMatrix (dt / 2) a *ᵥ WithLp.ofLp mCurr)
    0 < dt ∧ ‖mCurr‖ = 1 ∧ ‖mBad‖ ^ 2 = 5 / 4 ∧ ‖mBad‖ ≠ 1 ∧
      ¬ IsCNPrecessionStep a dt mCurr mBad ∧
      (cayleyPrecessionMatrix (dt / 2) a).det ≠
        1 + (dt / 2) ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by
  dsimp only
  have hmCurr_sq : ‖magVecOf 0 1 0‖ ^ 2 = 1 := by rw [norm_sq_magVecOf]; norm_num
  have hmCurr : ‖magVecOf 0 1 0‖ = 1 := by nlinarith [norm_nonneg (magVecOf 0 1 0)]
  let mBad : MagVec :=
    WithLp.toLp 2 (paperDisplayedPrecessionMatrix ((2 : ℝ) / 2) (magVecOf 1 0 0) *ᵥ
      WithLp.ofLp (magVecOf 0 1 0))
  have hmBad_sq : ‖mBad‖ ^ 2 = 5 / 4 := by
    rw [norm_sq_magVec]
    simp [mBad, paperDisplayedPrecessionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hmBad_ne : ‖mBad‖ ≠ 1 := by intro h1; rw [h1] at hmBad_sq; norm_num at hmBad_sq
  exact ⟨by norm_num, hmCurr, hmBad_sq, hmBad_ne,
    fun hcn => hmBad_ne ((norm_eq_of_isCNPrecessionStep hcn).trans hmCurr),
    by rw [det_cayleyPrecessionMatrix]; simp⟩

/-! ### Part 3: Cramer's Rule & Fractional-Step Coefficient Matrix Spectral Stability -/

/-- Coefficient matrix `A` of the first fractional step (`1` on diagonal and `(c, -b)` in row 0). -/
def step1CoeffMatrix (b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, c, -b], ![0, 1, 0], ![0, 0, 1]]

/-- Unfolds `step1CoeffMatrix`. -/
theorem step1CoeffMatrix_def (b c : ℝ) :
    step1CoeffMatrix b c = Matrix.of ![![1, c, -b], ![0, 1, 0], ![0, 0, 1]] := rfl

/-- Coefficient matrix `A` of the second fractional step. -/
def step2CoeffMatrix (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, c, -b], ![-c, 1, a], ![0, 0, 1]]

/-- Unfolds `step2CoeffMatrix`. -/
theorem step2CoeffMatrix_def (a b c : ℝ) :
    step2CoeffMatrix a b c = Matrix.of ![![1, c, -b], ![-c, 1, a], ![0, 0, 1]] := rfl

/-- Skew-perturbed identity coefficient matrix `A` of the third fractional step. -/
def step3CoeffMatrix (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, c, -b], ![-c, 1, a], ![b, -a, 1]]

/-- Unfolds `step3CoeffMatrix`. -/
theorem step3CoeffMatrix_def (a b c : ℝ) :
    step3CoeffMatrix a b c = Matrix.of ![![1, c, -b], ![-c, 1, a], ![b, -a, 1]] := rfl

/-- Identification `step3CoeffMatrix a b c = 1 + crossSkewMatrix (magVecOf a b c)`. -/
theorem step3CoeffMatrix_eq_one_add_crossSkewMatrix (a b c : ℝ) :
    step3CoeffMatrix a b c = 1 + crossSkewMatrix (magVecOf a b c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [step3CoeffMatrix, crossSkewMatrix]

/-- Determinant `det(step1CoeffMatrix b c) = 1`. -/
@[simp, grind =] theorem det_step1CoeffMatrix (b c : ℝ) : (step1CoeffMatrix b c).det = 1 := by
  rw [Matrix.det_fin_three]; simp [step1CoeffMatrix]

/-- Unconditional invertibility of `step1CoeffMatrix b c`. -/
theorem isUnit_step1CoeffMatrix (b c : ℝ) : IsUnit (step1CoeffMatrix b c) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_step1CoeffMatrix]; exact isUnit_one

/-- Determinant `det(step2CoeffMatrix a b c) = 1 + c²`. -/
@[simp, grind =] theorem det_step2CoeffMatrix (a b c : ℝ) :
    (step2CoeffMatrix a b c).det = 1 + c ^ 2 := by
  rw [Matrix.det_fin_three]; simp [step2CoeffMatrix]; ring

/-- Unconditional invertibility of `step2CoeffMatrix a b c`. -/
theorem isUnit_step2CoeffMatrix (a b c : ℝ) : IsUnit (step2CoeffMatrix a b c) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_step2CoeffMatrix]
  exact isUnit_iff_ne_zero.mpr (by positivity)

/-- Determinant `det(step3CoeffMatrix a b c) = 1 + a² + b² + c²`. -/
@[simp, grind =] theorem det_step3CoeffMatrix (a b c : ℝ) :
    (step3CoeffMatrix a b c).det = 1 + a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [step3CoeffMatrix_eq_one_add_crossSkewMatrix, det_one_add_crossSkewMatrix_coord]; simp; ring

/-- Unconditional invertibility of `step3CoeffMatrix a b c`. -/
theorem isUnit_step3CoeffMatrix (a b c : ℝ) : IsUnit (step3CoeffMatrix a b c) := by
  rw [step3CoeffMatrix_eq_one_add_crossSkewMatrix]
  exact isUnit_one_add_crossSkewMatrix (magVecOf a b c)

/-- Explicit closed-form linear solver for `step1CoeffMatrix b c *ᵥ u = rhs`. -/
def step1Solve (b c : ℝ) (rhs : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![rhs 0 - c * rhs 1 + b * rhs 2, rhs 1, rhs 2]

/-- Unfolds `step1Solve`. -/
theorem step1Solve_def (b c : ℝ) (rhs : Fin 3 → ℝ) :
    step1Solve b c rhs = ![rhs 0 - c * rhs 1 + b * rhs 2, rhs 1, rhs 2] := rfl

/-- Explicit closed-form linear solver for `step2CoeffMatrix a b c *ᵥ u = rhs`. -/
noncomputable def step2Solve (a b c : ℝ) (rhs : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(rhs 0 - c * rhs 1 + (b + a * c) * rhs 2) / (1 + c ^ 2),
    (c * rhs 0 + rhs 1 + (b * c - a) * rhs 2) / (1 + c ^ 2), rhs 2]

/-- Unfolds `step2Solve`. -/
theorem step2Solve_def (a b c : ℝ) (rhs : Fin 3 → ℝ) :
    step2Solve a b c rhs = ![(rhs 0 - c * rhs 1 + (b + a * c) * rhs 2) / (1 + c ^ 2),
      (c * rhs 0 + rhs 1 + (b * c - a) * rhs 2) / (1 + c ^ 2), rhs 2] := rfl

/-- First numerator determinant `|A_{i,1}|` in Cramer's rule for `step3CoeffMatrix a b c`. -/
def cramerDet1 (a b c r0 r1 r2 : ℝ) : ℝ := r0 * (1 + a ^ 2) - r1 * (c - a * b) + r2 * (a * c + b)

/-- Unfolds `cramerDet1`. -/
theorem cramerDet1_def (a b c r0 r1 r2 : ℝ) :
    cramerDet1 a b c r0 r1 r2 = r0 * (1 + a ^ 2) - r1 * (c - a * b) + r2 * (a * c + b) := rfl

/-- Second numerator determinant `|A_{i,2}|` in Cramer's rule for `step3CoeffMatrix a b c`. -/
def cramerDet2 (a b c r0 r1 r2 : ℝ) : ℝ := r0 * (a * b + c) + r1 * (1 + b ^ 2) - r2 * (a - b * c)

/-- Unfolds `cramerDet2`. -/
theorem cramerDet2_def (a b c r0 r1 r2 : ℝ) :
    cramerDet2 a b c r0 r1 r2 = r0 * (a * b + c) + r1 * (1 + b ^ 2) - r2 * (a - b * c) := rfl

/-- Third numerator determinant `|A_{i,3}|` in Cramer's rule for `step3CoeffMatrix a b c`. -/
def cramerDet3 (a b c r0 r1 r2 : ℝ) : ℝ := r0 * (a * c - b) + r1 * (a + b * c) + r2 * (1 + c ^ 2)

/-- Unfolds `cramerDet3`. -/
theorem cramerDet3_def (a b c r0 r1 r2 : ℝ) :
    cramerDet3 a b c r0 r1 r2 = r0 * (a * c - b) + r1 * (a + b * c) + r2 * (1 + c ^ 2) := rfl

/-- Closed-form Cramer-rule solver for `step3CoeffMatrix a b c *ᵥ u = rhs`. -/
noncomputable def cramerSolve (a b c : ℝ) (rhs : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let d := 1 + a ^ 2 + b ^ 2 + c ^ 2
  ![cramerDet1 a b c (rhs 0) (rhs 1) (rhs 2) / d,
    cramerDet2 a b c (rhs 0) (rhs 1) (rhs 2) / d,
    cramerDet3 a b c (rhs 0) (rhs 1) (rhs 2) / d]

/-- Unfolds `cramerSolve`. -/
theorem cramerSolve_def (a b c : ℝ) (rhs : Fin 3 → ℝ) :
    cramerSolve a b c rhs =
      let d := 1 + a ^ 2 + b ^ 2 + c ^ 2
      ![cramerDet1 a b c (rhs 0) (rhs 1) (rhs 2) / d,
        cramerDet2 a b c (rhs 0) (rhs 1) (rhs 2) / d,
        cramerDet3 a b c (rhs 0) (rhs 1) (rhs 2) / d] := rfl

/-- Cramer numerator `cramerDet1` equals `det` after replacing column `0` by `rhs`. -/
theorem det_updateCol_step3CoeffMatrix_zero (a b c : ℝ) (rhs : Fin 3 → ℝ) :
    ((step3CoeffMatrix a b c).updateCol 0 rhs).det = cramerDet1 a b c (rhs 0) (rhs 1) (rhs 2) := by
  rw [Matrix.det_fin_three]; simp [step3CoeffMatrix, cramerDet1]; ring

/-- Cramer numerator `cramerDet2` equals `det` after replacing column `1` by `rhs`. -/
theorem det_updateCol_step3CoeffMatrix_one (a b c : ℝ) (rhs : Fin 3 → ℝ) :
    ((step3CoeffMatrix a b c).updateCol 1 rhs).det = cramerDet2 a b c (rhs 0) (rhs 1) (rhs 2) := by
  rw [Matrix.det_fin_three]; simp [step3CoeffMatrix, cramerDet2]; ring

/-- Cramer numerator `cramerDet3` equals `det` after replacing column `2` by `rhs`. -/
theorem det_updateCol_step3CoeffMatrix_two (a b c : ℝ) (rhs : Fin 3 → ℝ) :
    ((step3CoeffMatrix a b c).updateCol 2 rhs).det = cramerDet3 a b c (rhs 0) (rhs 1) (rhs 2) := by
  rw [Matrix.det_fin_three]; simp [step3CoeffMatrix, cramerDet3]; ring

private lemma mulVec_eq_iff_of_isUnit {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsUnit M)
    {u sol rhs : Fin 3 → ℝ} (hsol : M *ᵥ sol = rhs) : M *ᵥ u = rhs ↔ u = sol := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨fun h => ?_, fun h => h ▸ hsol⟩
  calc u = M⁻¹ *ᵥ (M *ᵥ u) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]; simp
    _ = sol := by rw [h, ← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]; simp

/-- Unique solvability `step1CoeffMatrix b c *ᵥ u = rhs ↔ u = step1Solve b c rhs`. -/
theorem step1CoeffMatrix_mulVec_eq_iff (b c : ℝ) (u rhs : Fin 3 → ℝ) :
    step1CoeffMatrix b c *ᵥ u = rhs ↔ u = step1Solve b c rhs :=
  mulVec_eq_iff_of_isUnit (isUnit_step1CoeffMatrix b c) (by
    ext i
    fin_cases i <;>
      simp [step1CoeffMatrix, step1Solve, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring)

/-- Unique solvability `step2CoeffMatrix a b c *ᵥ u = rhs ↔ u = step2Solve a b c rhs`. -/
theorem step2CoeffMatrix_mulVec_eq_iff (a b c : ℝ) (u rhs : Fin 3 → ℝ) :
    step2CoeffMatrix a b c *ᵥ u = rhs ↔ u = step2Solve a b c rhs :=
  mulVec_eq_iff_of_isUnit (isUnit_step2CoeffMatrix a b c) (by
    have hc : 1 + c ^ 2 ≠ 0 := by positivity
    ext i
    fin_cases i <;>
      simp [step2CoeffMatrix, step2Solve, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      field_simp <;> ring)

/-- Unique solvability `step3CoeffMatrix a b c *ᵥ u = rhs ↔ u = cramerSolve a b c rhs`. -/
theorem step3CoeffMatrix_mulVec_eq_iff (a b c : ℝ) (u rhs : Fin 3 → ℝ) :
    step3CoeffMatrix a b c *ᵥ u = rhs ↔ u = cramerSolve a b c rhs :=
  mulVec_eq_iff_of_isUnit (isUnit_step3CoeffMatrix a b c) (by
    have hd : 1 + a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 := by positivity
    ext i
    fin_cases i <;>
      simp [step3CoeffMatrix, cramerSolve, cramerDet1, cramerDet2, cramerDet3, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three] <;>
      field_simp <;> ring)

/-- Exact Euclidean norm preservation of the Cramer-rule solution when the right-hand side is
`(1 - crossSkewMatrix (magVecOf a b c)) *ᵥ v`. -/
theorem norm_toLp_cramerSolve_one_sub_crossSkewMatrix (a b c : ℝ) (v : MagVec) :
    ‖WithLp.toLp 2
        (cramerSolve a b c ((1 - crossSkewMatrix (magVecOf a b c)) *ᵥ WithLp.ofLp v))‖ = ‖v‖ := by
  let u : MagVec :=
    WithLp.toLp 2 (cramerSolve a b c ((1 - crossSkewMatrix (magVecOf a b c)) *ᵥ WithLp.ofLp v))
  have hmul : step3CoeffMatrix a b c *ᵥ WithLp.ofLp u =
      (1 - crossSkewMatrix (magVecOf a b c)) *ᵥ WithLp.ofLp v :=
    (step3CoeffMatrix_mulVec_eq_iff a b c (WithLp.ofLp u) _).mpr rfl
  rw [step3CoeffMatrix_eq_one_add_crossSkewMatrix] at hmul
  have hsmul : ((2 : ℝ) / 2) • magVecOf a b c = magVecOf a b c := by norm_num
  exact norm_eq_of_isCNPrecessionStep
    ((isCNPrecessionStep_iff_matrix (magVecOf a b c) 2 v u).mpr (by rwa [hsmul]))

private lemma det_inv_map_ofReal_sub_smul_eq_zero_iff {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsUnit M) (z : ℂ) :
    (M⁻¹.map Complex.ofReal - z • 1).det = 0 ↔
      z ≠ 0 ∧ (M.map Complex.ofReal - z⁻¹ • 1).det = 0 := by
  have hdet_real : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hmap_eq : ∀ X : Matrix (Fin 3) (Fin 3) ℝ,
      X.map Complex.ofReal = Complex.ofRealHom.mapMatrix X := fun _ => rfl
  have hMC_inv : M.map Complex.ofReal * M⁻¹.map Complex.ofReal = 1 := by
    rw [hmap_eq M, hmap_eq M⁻¹, ← map_mul, Matrix.mul_nonsing_inv M hdet_real, map_one]
  have hdet_MC_ne : (M.map Complex.ofReal).det ≠ 0 := by
    rw [hmap_eq M, ← RingHom.map_det]; exact Complex.ofReal_ne_zero.mpr hdet_real.ne_zero
  by_cases hz : z = 0
  · subst hz
    simp only [zero_smul, sub_zero, ne_eq, not_true_eq_false, false_and, iff_false]
    intro hdet_zero
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ).det = 0 := by
      rw [← hMC_inv, Matrix.det_mul, hdet_zero, mul_zero]
    simp at h1
  · simp only [hz, ne_eq, not_false_eq_true, true_and]
    have hprod : M.map Complex.ofReal * (M⁻¹.map Complex.ofReal - z • 1) =
        (-z) • (M.map Complex.ofReal - z⁻¹ • 1) := by
      calc M.map Complex.ofReal * (M⁻¹.map Complex.ofReal - z • 1)
          = (z * z⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - z • M.map Complex.ofReal := by
            rw [mul_sub, hMC_inv, mul_smul_comm, mul_one, mul_inv_cancel₀ hz, one_smul]
        _ = (-z) • (M.map Complex.ofReal - z⁻¹ • 1) := by
            ext i j; simp [Matrix.sub_apply, Matrix.smul_apply]; ring
    have hdet_rel : (M.map Complex.ofReal).det * (M⁻¹.map Complex.ofReal - z • 1).det =
        (-z) ^ 3 * (M.map Complex.ofReal - z⁻¹ • 1).det := by
      have hd := congrArg Matrix.det hprod
      rwa [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at hd
    have hnz3 : (-z) ^ 3 ≠ 0 := pow_ne_zero 3 (neg_ne_zero.mpr hz)
    constructor <;> intro h0 <;> rw [h0, mul_zero] at hdet_rel
    · exact (mul_eq_zero.mp hdet_rel.symm).resolve_left hnz3
    · exact (mul_eq_zero.mp hdet_rel).resolve_left hdet_MC_ne

/-- Complex characteristic determinant `(1 - z)³` of `step1CoeffMatrix b c`. -/
theorem det_step1CoeffMatrix_charpoly_complex (b c : ℝ) (z : ℂ) :
    ((step1CoeffMatrix b c).map Complex.ofReal - z • 1).det = (1 - z) ^ 3 := by
  rw [Matrix.det_fin_three]; simp [step1CoeffMatrix]; ring

/-- Every complex eigenvalue of `step1CoeffMatrix b c` equals `1`. -/
theorem det_step1CoeffMatrix_eigenvalue_iff (b c : ℝ) (z : ℂ) :
    ((step1CoeffMatrix b c).map Complex.ofReal - z • 1).det = 0 ↔ z = 1 := by
  rw [det_step1CoeffMatrix_charpoly_complex, pow_eq_zero_iff (by decide), sub_eq_zero, eq_comm]

/-- Explicit matrix inverse `(step1CoeffMatrix b c)⁻¹ = step1CoeffMatrix (-b) (-c)`. -/
theorem step1CoeffMatrix_inv (b c : ℝ) :
    (step1CoeffMatrix b c)⁻¹ = step1CoeffMatrix (-b) (-c) := by
  have hmul : step1CoeffMatrix b c * step1CoeffMatrix (-b) (-c) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [step1CoeffMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  have hdet : IsUnit (step1CoeffMatrix b c).det := by simp
  rw [← Matrix.nonsing_inv_mul_cancel_left _ (step1CoeffMatrix (-b) (-c)) hdet, hmul, mul_one]

/-- Complex characteristic determinant `(1 - z)³` of `(step1CoeffMatrix b c)⁻¹`. -/
theorem det_step1CoeffMatrix_inv_charpoly_complex (b c : ℝ) (z : ℂ) :
    ((step1CoeffMatrix b c)⁻¹.map Complex.ofReal - z • 1).det = (1 - z) ^ 3 := by
  rw [step1CoeffMatrix_inv, det_step1CoeffMatrix_charpoly_complex]

/-- Every complex eigenvalue of `(step1CoeffMatrix b c)⁻¹` equals `1`. -/
theorem det_step1CoeffMatrix_inv_eigenvalue_iff (b c : ℝ) (z : ℂ) :
    ((step1CoeffMatrix b c)⁻¹.map Complex.ofReal - z • 1).det = 0 ↔ z = 1 := by
  rw [det_step1CoeffMatrix_inv_charpoly_complex, pow_eq_zero_iff (by decide), sub_eq_zero, eq_comm]

/-- Every complex eigenvalue of `(step1CoeffMatrix b c)⁻¹` has modulus `1`. -/
theorem norm_step1CoeffMatrix_inv_eigenvalue {b c : ℝ} {z : ℂ}
    (hz : ((step1CoeffMatrix b c)⁻¹.map Complex.ofReal - z • 1).det = 0) : ‖z‖ = 1 := by
  rw [(det_step1CoeffMatrix_inv_eigenvalue_iff b c z).mp hz, norm_one]

/-- Real characteristic determinant `(1 - λ)((1 - λ)² + c²)` of `step2CoeffMatrix a b c`. -/
theorem det_step2CoeffMatrix_charpoly_real (a b c lam : ℝ) :
    (step2CoeffMatrix a b c - lam • 1).det = (1 - lam) * ((1 - lam) ^ 2 + c ^ 2) := by
  rw [Matrix.det_fin_three]; simp [step2CoeffMatrix]; ring

/-- Complex characteristic determinant `(1 - z)((1 - z)² + c²)` of `step2CoeffMatrix a b c`. -/
theorem det_step2CoeffMatrix_charpoly_complex (a b c : ℝ) (z : ℂ) :
    ((step2CoeffMatrix a b c).map Complex.ofReal - z • 1).det =
      (1 - z) * ((1 - z) ^ 2 + (c : ℂ) ^ 2) := by
  rw [Matrix.det_fin_three]; simp [step2CoeffMatrix]; ring

private lemma quad_one_sub_sq_add_ofReal_sq_eq_zero_iff (r : ℝ) (z : ℂ) :
    (1 - z) ^ 2 + (r : ℂ) ^ 2 = 0 ↔ z = 1 + Complex.I * r ∨ z = 1 - Complex.I * r := by
  have hfac : (1 - z) ^ 2 + (r : ℂ) ^ 2 = (z - (1 + Complex.I * r)) * (z - (1 - Complex.I * r)) :=
    calc (1 - z) ^ 2 + (r : ℂ) ^ 2 = (z - 1) ^ 2 - Complex.I ^ 2 * (r : ℂ) ^ 2 := by
          rw [Complex.I_sq]; ring
      _ = (z - (1 + Complex.I * r)) * (z - (1 - Complex.I * r)) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Complex eigenvalues of `step2CoeffMatrix a b c` are `1` and `1 ± i c`. -/
theorem det_step2CoeffMatrix_eigenvalue_iff (a b c : ℝ) (z : ℂ) :
    ((step2CoeffMatrix a b c).map Complex.ofReal - z • 1).det = 0 ↔
      z = 1 ∨ z = 1 + Complex.I * c ∨ z = 1 - Complex.I * c := by
  rw [det_step2CoeffMatrix_charpoly_complex, mul_eq_zero, sub_eq_zero, eq_comm,
    quad_one_sub_sq_add_ofReal_sq_eq_zero_iff]

/-- Complex modulus `‖1 + i r‖ = √(1 + r²)` for real `r`. -/
theorem norm_one_add_I_mul (r : ℝ) : ‖(1 : ℂ) + Complex.I * r‖ = Real.sqrt (1 + r ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]

/-- Complex modulus `‖1 - i r‖ = √(1 + r²)` for real `r`. -/
theorem norm_one_sub_I_mul (r : ℝ) : ‖(1 : ℂ) - Complex.I * r‖ = Real.sqrt (1 + r ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]

/-- Eigenvalues of `step2CoeffMatrix a b c` have modulus `1` or `√(1 + c²)`. -/
theorem step2CoeffMatrix_eigenvalue_norm_eq {a b c : ℝ} {z : ℂ}
    (hz : ((step2CoeffMatrix a b c).map Complex.ofReal - z • 1).det = 0) :
    ‖z‖ = 1 ∨ ‖z‖ = Real.sqrt (1 + c ^ 2) := by
  rcases (det_step2CoeffMatrix_eigenvalue_iff a b c z).mp hz with rfl | rfl | rfl
  · exact Or.inl norm_one
  · exact Or.inr (norm_one_add_I_mul c)
  · exact Or.inr (norm_one_sub_I_mul c)

private lemma one_add_I_mul_ne_zero (r : ℝ) : (1 : ℂ) + Complex.I * r ≠ 0 := fun h => by
  have hn := congrArg Norm.norm h
  rw [norm_one_add_I_mul, norm_zero] at hn
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 1 + r ^ 2 by positivity)]

private lemma one_sub_I_mul_ne_zero (r : ℝ) : (1 : ℂ) - Complex.I * r ≠ 0 := fun h => by
  have hn := congrArg Norm.norm h
  rw [norm_one_sub_I_mul, norm_zero] at hn
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 1 + r ^ 2 by positivity)]

/-- Complex eigenvalues of `(step2CoeffMatrix a b c)⁻¹` are `1`, `1 / (1 + i c)`, and
`1 / (1 - i c)`. -/
theorem det_step2CoeffMatrix_inv_eigenvalue_iff (a b c : ℝ) (z : ℂ) :
    ((step2CoeffMatrix a b c)⁻¹.map Complex.ofReal - z • 1).det = 0 ↔
      z = 1 ∨ z = 1 / (1 + Complex.I * c) ∨ z = 1 / (1 - Complex.I * c) := by
  rw [det_inv_map_ofReal_sub_smul_eq_zero_iff (isUnit_step2CoeffMatrix a b c),
    det_step2CoeffMatrix_eigenvalue_iff]
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
  · rcases h with h | h | h
    · exact Or.inl (inv_eq_one.mp h)
    · exact Or.inr (Or.inl (by rw [one_div, ← h, inv_inv]))
    · exact Or.inr (Or.inr (by rw [one_div, ← h, inv_inv]))
  · rcases h with rfl | rfl | rfl
    · simp
    · exact ⟨one_div_ne_zero (one_add_I_mul_ne_zero c), Or.inr (Or.inl (by simp))⟩
    · exact ⟨one_div_ne_zero (one_sub_I_mul_ne_zero c), Or.inr (Or.inr (by simp))⟩

private lemma one_div_sqrt_one_add_sq_le_one {q : ℝ} (hq : 0 ≤ q) :
    1 / Real.sqrt (1 + q) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + q) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + q) := Real.sqrt_le_sqrt (by linarith)
  exact div_le_one_of_le₀ h1 (by positivity)

/-- Spectral stability of `(step2CoeffMatrix a b c)⁻¹`: its eigenvalues have modulus `1` or
`1 / √(1 + c²)` and are bounded above by `1`. -/
theorem step2CoeffMatrix_inv_eigenvalue_norm_eq_and_le {a b c : ℝ} {z : ℂ}
    (hz : ((step2CoeffMatrix a b c)⁻¹.map Complex.ofReal - z • 1).det = 0) :
    (‖z‖ = 1 ∨ ‖z‖ = 1 / Real.sqrt (1 + c ^ 2)) ∧ ‖z‖ ≤ 1 := by
  rcases (det_step2CoeffMatrix_inv_eigenvalue_iff a b c z).mp hz with rfl | rfl | rfl
  · exact ⟨Or.inl norm_one, by simp⟩
  · rw [norm_div, norm_one, norm_one_add_I_mul]
    exact ⟨Or.inr rfl, one_div_sqrt_one_add_sq_le_one (sq_nonneg c)⟩
  · rw [norm_div, norm_one, norm_one_sub_I_mul]
    exact ⟨Or.inr rfl, one_div_sqrt_one_add_sq_le_one (sq_nonneg c)⟩

/-- Expanded real characteristic polynomial `(1 - λ)³ + (1 - λ)(a² + b² + c²)` of
`step3CoeffMatrix a b c`. -/
theorem det_step3CoeffMatrix_charpoly_real (a b c lam : ℝ) :
    (step3CoeffMatrix a b c - lam • 1).det =
      (1 - lam) ^ 3 + (1 - lam) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [Matrix.det_fin_three]; simp [step3CoeffMatrix]; ring

/-- Factored real characteristic polynomial `(1 - λ)((1 - λ)² + (a² + b² + c²))` of
`step3CoeffMatrix a b c`. -/
theorem det_step3CoeffMatrix_charpoly_real_factored (a b c lam : ℝ) :
    (step3CoeffMatrix a b c - lam • 1).det =
      (1 - lam) * ((1 - lam) ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2)) := by
  rw [det_step3CoeffMatrix_charpoly_real]; ring

/-- Expanded complex characteristic polynomial `(1 - z)³ + (1 - z)(a² + b² + c²)` of
`step3CoeffMatrix a b c`. -/
theorem det_step3CoeffMatrix_charpoly_complex_expanded (a b c : ℝ) (z : ℂ) :
    ((step3CoeffMatrix a b c).map Complex.ofReal - z • 1).det =
      (1 - z) ^ 3 + (1 - z) * ((a : ℂ) ^ 2 + b ^ 2 + c ^ 2) := by
  rw [Matrix.det_fin_three]; simp [step3CoeffMatrix]; ring

/-- Factored complex characteristic polynomial `(1 - z)((1 - z)² + (a² + b² + c²))` of
`step3CoeffMatrix a b c`. -/
theorem det_step3CoeffMatrix_charpoly_complex (a b c : ℝ) (z : ℂ) :
    ((step3CoeffMatrix a b c).map Complex.ofReal - z • 1).det =
      (1 - z) * ((1 - z) ^ 2 + ((a : ℂ) ^ 2 + b ^ 2 + c ^ 2)) := by
  rw [det_step3CoeffMatrix_charpoly_complex_expanded]; ring

/-- Complex eigenvalues of `step3CoeffMatrix a b c` are `1` and `1 ± i √(a² + b² + c²)`. -/
theorem det_step3CoeffMatrix_eigenvalue_iff (a b c : ℝ) (z : ℂ) :
    ((step3CoeffMatrix a b c).map Complex.ofReal - z • 1).det = 0 ↔
      z = 1 ∨ z = 1 + Complex.I * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ∨
        z = 1 - Complex.I * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  have hsq : ((Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 + b ^ 2 + c ^ 2 := by
    norm_cast; exact Real.sq_sqrt (by positivity)
  rw [det_step3CoeffMatrix_charpoly_complex, ← hsq, mul_eq_zero, sub_eq_zero, eq_comm,
    quad_one_sub_sq_add_ofReal_sq_eq_zero_iff]

/-- Eigenvalues of `step3CoeffMatrix a b c` have modulus `1` or `√(1 + a² + b² + c²)`. -/
theorem step3CoeffMatrix_eigenvalue_norm_eq {a b c : ℝ} {z : ℂ}
    (hz : ((step3CoeffMatrix a b c).map Complex.ofReal - z • 1).det = 0) :
    ‖z‖ = 1 ∨ ‖z‖ = Real.sqrt (1 + a ^ 2 + b ^ 2 + c ^ 2) := by
  have hrad : 1 + Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 = 1 + a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; ring
  rcases (det_step3CoeffMatrix_eigenvalue_iff a b c z).mp hz with rfl | rfl | rfl
  · exact Or.inl norm_one
  · rw [norm_one_add_I_mul, hrad]; exact Or.inr rfl
  · rw [norm_one_sub_I_mul, hrad]; exact Or.inr rfl

/-- Complex eigenvalues of `(step3CoeffMatrix a b c)⁻¹` are `1` and
`1 / (1 ± i √(a² + b² + c²))`. -/
theorem det_step3CoeffMatrix_inv_eigenvalue_iff (a b c : ℝ) (z : ℂ) :
    ((step3CoeffMatrix a b c)⁻¹.map Complex.ofReal - z • 1).det = 0 ↔
      z = 1 ∨ z = 1 / (1 + Complex.I * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ∨
        z = 1 / (1 - Complex.I * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) := by
  rw [det_inv_map_ofReal_sub_smul_eq_zero_iff (isUnit_step3CoeffMatrix a b c),
    det_step3CoeffMatrix_eigenvalue_iff]
  let s := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
  · rcases h with h | h | h
    · exact Or.inl (inv_eq_one.mp h)
    · exact Or.inr (Or.inl (by rw [one_div, ← h, inv_inv]))
    · exact Or.inr (Or.inr (by rw [one_div, ← h, inv_inv]))
  · rcases h with rfl | rfl | rfl
    · simp
    · exact ⟨one_div_ne_zero (one_add_I_mul_ne_zero s), Or.inr (Or.inl (by simp))⟩
    · exact ⟨one_div_ne_zero (one_sub_I_mul_ne_zero s), Or.inr (Or.inr (by simp))⟩

/-- Unconditional spectral stability of `(step3CoeffMatrix a b c)⁻¹`: every complex eigenvalue has
modulus `1` or `1 / √(1 + a² + b² + c²)` and satisfies `‖z‖ ≤ 1`. -/
theorem step3CoeffMatrix_inv_eigenvalue_norm_eq_and_le {a b c : ℝ} {z : ℂ}
    (hz : ((step3CoeffMatrix a b c)⁻¹.map Complex.ofReal - z • 1).det = 0) :
    (‖z‖ = 1 ∨ ‖z‖ = 1 / Real.sqrt (1 + a ^ 2 + b ^ 2 + c ^ 2)) ∧ ‖z‖ ≤ 1 := by
  have hrad : 1 + Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 = 1 + a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have hle : 1 / Real.sqrt (1 + a ^ 2 + b ^ 2 + c ^ 2) ≤ 1 := by
    have hq : 1 + a ^ 2 + b ^ 2 + c ^ 2 = 1 + (a ^ 2 + b ^ 2 + c ^ 2) := by ring
    rw [hq]; exact one_div_sqrt_one_add_sq_le_one (by positivity)
  rcases (det_step3CoeffMatrix_inv_eigenvalue_iff a b c z).mp hz with rfl | rfl | rfl
  · exact ⟨Or.inl norm_one, by simp⟩
  · rw [norm_div, norm_one, norm_one_add_I_mul, hrad]; exact ⟨Or.inr rfl, hle⟩
  · rw [norm_div, norm_one, norm_one_sub_I_mul, hrad]; exact ⟨Or.inr rfl, hle⟩

/-! ### Part 4: Explicit vs Implicit Time Stepping & Dahlquist Stiff Test Problem -/

/-- General explicit one-step time integrator `u_{n+1} = u_n + dt • F(t_n, u_n)`. -/
def explicitTimeStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : ℝ → E → E) (t dt : ℝ) (u : E) : E := u + dt • F t u

/-- Unfolds `explicitTimeStep`. -/
theorem explicitTimeStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : ℝ → E → E) (t dt : ℝ) (u : E) : explicitTimeStep F t dt u = u + dt • F t u := rfl

/-- Forward Euler one-step time integrator `u_{n+1} = u_n + dt • f(t_n, u_n)`. -/
def forwardEulerStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t dt : ℝ) (u : E) : E := explicitTimeStep f t dt u

/-- Unfolds `forwardEulerStep`. -/
theorem forwardEulerStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t dt : ℝ) (u : E) : forwardEulerStep f t dt u = u + dt • f t u := rfl

/-- General implicit one-step time integration relation `uNext = u + dt • F(t + dt, uNext)`. -/
def IsImplicitTimeStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : ℝ → E → E) (t dt : ℝ) (u uNext : E) : Prop := uNext = u + dt • F (t + dt) uNext

/-- Unfolds `IsImplicitTimeStep`. -/
theorem isImplicitTimeStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : ℝ → E → E) (t dt : ℝ) (u uNext : E) :
    IsImplicitTimeStep F t dt u uNext ↔ uNext = u + dt • F (t + dt) uNext := Iff.rfl

/-- Backward Euler implicit step relation `uNext = u + dt • f(t + dt, uNext)`. -/
def IsBackwardEulerStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t dt : ℝ) (u uNext : E) : Prop := IsImplicitTimeStep f t dt u uNext

/-- Unfolds `IsBackwardEulerStep`. -/
theorem isBackwardEulerStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t dt : ℝ) (u uNext : E) :
    IsBackwardEulerStep f t dt u uNext ↔ uNext = u + dt • f (t + dt) uNext := Iff.rfl

/-- Right-hand side `f(t, u) = λ u` of the complex linear Dahlquist test ODE `du/dt = λ u`. -/
def dahlquistRHS (lam : ℂ) (_ : ℝ) (u : ℂ) : ℂ := lam * u

/-- Unfolds `dahlquistRHS` on `(t, u)`. -/
@[simp, grind =] theorem dahlquistRHS_apply (lam : ℂ) (t : ℝ) (u : ℂ) :
    dahlquistRHS lam t u = lam * u := rfl

/-- Forward Euler amplification formula `u_{n+1} = (1 + λ dt) u_n` on `dahlquistRHS lam`. -/
theorem forwardEulerStep_dahlquist (lam : ℂ) (t dt : ℝ) (u : ℂ) :
    forwardEulerStep (dahlquistRHS lam) t dt u = (1 + lam * dt) * u := by
  simp [forwardEulerStep, explicitTimeStep, Complex.real_smul]; ring

/-- Stability equivalence `‖u_{n+1}‖ ≤ ‖u_n‖ ↔ ‖1 + λ dt‖ ≤ 1` for nonzero `u_n` under Forward
Euler on the linear test problem. -/
theorem norm_forwardEulerStep_dahlquist_le_iff {lam : ℂ} {t dt : ℝ} {u : ℂ} (hu : u ≠ 0) :
    ‖forwardEulerStep (dahlquistRHS lam) t dt u‖ ≤ ‖u‖ ↔ ‖1 + lam * (dt : ℂ)‖ ≤ 1 := by
  rw [forwardEulerStep_dahlquist, norm_mul]
  exact mul_le_iff_le_one_left (norm_pos_iff.mpr hu)

private lemma norm_sq_one_add_mul_real (lam : ℂ) (dt : ℝ) :
    ‖1 + lam * (dt : ℂ)‖ ^ 2 = 1 + dt * (2 * lam.re + ‖lam‖ ^ 2 * dt) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; simp; ring

/-- Conditional stability bound `‖1 + λ dt‖ ≤ 1 ↔ dt ≤ -2 Re(λ) / ‖λ‖²` for Forward Euler when
`Re(λ) < 0` and `0 < dt`. -/
theorem norm_one_add_mul_le_one_iff {lam : ℂ} {dt : ℝ} (hre : lam.re < 0) (hdt : 0 < dt) :
    ‖1 + lam * (dt : ℂ)‖ ≤ 1 ↔ dt ≤ -2 * lam.re / ‖lam‖ ^ 2 := by
  have hlam_ne : lam ≠ 0 := by rintro rfl; simp at hre
  have hlam_sq_pos : 0 < ‖lam‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlam_ne)
  calc ‖1 + lam * (dt : ℂ)‖ ≤ 1 ↔ ‖1 + lam * (dt : ℂ)‖ ^ 2 ≤ 1 ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).symm
    _ ↔ 1 + dt * (2 * lam.re + ‖lam‖ ^ 2 * dt) ≤ 1 := by rw [norm_sq_one_add_mul_real, one_pow]
    _ ↔ 2 * lam.re + ‖lam‖ ^ 2 * dt ≤ 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    _ ↔ dt * ‖lam‖ ^ 2 ≤ -2 * lam.re := ⟨fun h => by linarith, fun h => by linarith⟩
    _ ↔ dt ≤ -2 * lam.re / ‖lam‖ ^ 2 := (le_div_iff₀ hlam_sq_pos).symm

/-- Strict Forward Euler damping bound `‖1 + λ dt‖ < 1 ↔ dt < -2 Re(λ) / ‖λ‖²` when `Re(λ) < 0`
and `0 < dt`. -/
theorem norm_one_add_mul_lt_one_iff {lam : ℂ} {dt : ℝ} (hre : lam.re < 0) (hdt : 0 < dt) :
    ‖1 + lam * (dt : ℂ)‖ < 1 ↔ dt < -2 * lam.re / ‖lam‖ ^ 2 := by
  have hlam_ne : lam ≠ 0 := by rintro rfl; simp at hre
  have hlam_sq_pos : 0 < ‖lam‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlam_ne)
  calc ‖1 + lam * (dt : ℂ)‖ < 1 ↔ ‖1 + lam * (dt : ℂ)‖ ^ 2 < 1 ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) (by positivity)).symm
    _ ↔ 1 + dt * (2 * lam.re + ‖lam‖ ^ 2 * dt) < 1 := by rw [norm_sq_one_add_mul_real, one_pow]
    _ ↔ 2 * lam.re + ‖lam‖ ^ 2 * dt < 0 := by
        refine ⟨fun h => ?_, fun h => by linarith [mul_neg_of_pos_of_neg hdt h]⟩
        by_contra hge
        linarith [mul_nonneg hdt.le (show 0 ≤ 2 * lam.re + ‖lam‖ ^ 2 * dt by linarith)]
    _ ↔ dt * ‖lam‖ ^ 2 < -2 * lam.re := ⟨fun h => by linarith, fun h => by linarith⟩
    _ ↔ dt < -2 * lam.re / ‖lam‖ ^ 2 := (lt_div_iff₀ hlam_sq_pos).symm

/-- Concrete stiff Forward Euler strict time-step restriction `dt < 1 / 5` (`0.2`) for `λ = -10`. -/
theorem norm_one_add_neg_ten_mul_lt_one_iff {dt : ℝ} (hdt : 0 < dt) :
    ‖1 + (-10 : ℂ) * (dt : ℂ)‖ < 1 ↔ dt < 1 / 5 := by
  rw [norm_one_add_mul_lt_one_iff (by norm_num) hdt]; norm_num

/-- Concrete stiff Forward Euler non-strict time-step restriction `dt ≤ 1 / 5` for `λ = -10`. -/
theorem norm_one_add_neg_ten_mul_le_one_iff {dt : ℝ} (hdt : 0 < dt) :
    ‖1 + (-10 : ℂ) * (dt : ℂ)‖ ≤ 1 ↔ dt ≤ 1 / 5 := by
  rw [norm_one_add_mul_le_one_iff (by norm_num) hdt]; norm_num

private lemma one_lt_norm_one_sub_mul_of_re_neg {lam : ℂ} {dt : ℝ}
    (hre : lam.re < 0) (hdt : 0 < dt) : 1 < ‖1 - lam * (dt : ℂ)‖ := by
  have hsq : 1 ^ 2 < ‖1 - lam * (dt : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_sub]
    nlinarith [mul_pos (neg_pos.mpr hre) hdt, sq_nonneg (lam.im * dt + 0 * lam.re)]
  exact (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp hsq

/-- Nonvanishing denominator `1 - λ dt ≠ 0` of Backward Euler whenever `Re(λ) < 0` and `0 < dt`. -/
theorem one_sub_mul_ne_zero_of_re_neg {lam : ℂ} {dt : ℝ} (hre : lam.re < 0) (hdt : 0 < dt) :
    1 - lam * (dt : ℂ) ≠ 0 := fun h0 => by
  have hlt := one_lt_norm_one_sub_mul_of_re_neg hre hdt
  rw [h0, norm_zero] at hlt; linarith

/-- Unique Backward Euler amplification update `uNext = (1 / (1 - λ dt)) u` on `dahlquistRHS lam`
for `Re(λ) < 0` and `0 < dt`. -/
theorem isBackwardEulerStep_dahlquist_iff {lam : ℂ} {t dt : ℝ} (hre : lam.re < 0) (hdt : 0 < dt)
    (u uNext : ℂ) :
    IsBackwardEulerStep (dahlquistRHS lam) t dt u uNext ↔
      uNext = (1 / (1 - lam * (dt : ℂ))) * u := by
  have hne : 1 - lam * (dt : ℂ) ≠ 0 := one_sub_mul_ne_zero_of_re_neg hre hdt
  rw [IsBackwardEulerStep, IsImplicitTimeStep, dahlquistRHS_apply, Complex.real_smul]
  refine ⟨fun h => ?_, fun h => by rw [h]; field_simp; ring⟩
  have hlin : (1 - lam * (dt : ℂ)) * uNext = u := by linear_combination h
  rw [← hlin]; field_simp

/-- Strict A-stability amplification bound `‖1 / (1 - λ dt)‖ < 1` for Backward Euler whenever
`Re(λ) < 0` and `0 < dt`. -/
theorem norm_inv_one_sub_mul_lt_one {lam : ℂ} {dt : ℝ} (hre : lam.re < 0) (hdt : 0 < dt) :
    ‖(1 : ℂ) / (1 - lam * dt)‖ < 1 := by
  have hlt := one_lt_norm_one_sub_mul_of_re_neg hre hdt
  rw [norm_div, norm_one]
  exact (div_lt_one (by linarith)).mpr hlt

/-- Non-strict A-stability amplification bound `‖1 / (1 - λ dt)‖ ≤ 1` for Backward Euler whenever
`Re(λ) < 0` and `0 < dt`. -/
theorem norm_inv_one_sub_mul_le_one {lam : ℂ} {dt : ℝ} (hre : lam.re < 0) (hdt : 0 < dt) :
    ‖(1 : ℂ) / (1 - lam * dt)‖ ≤ 1 :=
  le_of_lt (norm_inv_one_sub_mul_lt_one hre hdt)

/-- Unconditional A-stability `‖uNext‖ ≤ ‖u‖` of Backward Euler on `du/dt = λ u` for every
`Re(λ) < 0` and every `0 < dt`. -/
theorem norm_backwardEuler_dahlquist_le {lam : ℂ} {t dt : ℝ} {u uNext : ℂ}
    (hre : lam.re < 0) (hdt : 0 < dt)
    (hstep : IsBackwardEulerStep (dahlquistRHS lam) t dt u uNext) : ‖uNext‖ ≤ ‖u‖ := by
  rw [(isBackwardEulerStep_dahlquist_iff hre hdt u uNext).mp hstep, norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_inv_one_sub_mul_le_one hre hdt) (norm_nonneg u)).trans_eq
    (one_mul ‖u‖)

end Papers.arxiv_2603_17477
