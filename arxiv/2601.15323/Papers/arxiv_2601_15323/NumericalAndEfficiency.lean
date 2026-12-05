module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15323.Method
public import Papers.arxiv_2601_15323.ComputationalEfficiency
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic

/-!
# Section 4 Numerical Test Systems and Computational Order of Convergence

Formalizes the two nonlinear test systems from Section 4 (`arXiv:2601.15323v1`, lines 352--440)
and the computational order of convergence (`cocApprox`, line 354):

1. **Problem 1 (`problem1Map`, `problem1Root`)**:
   The $2 \times 2$ polynomial system $F(x_0, x_1) = (x_0^3 x_1^3 - 1,\, x_0 - 1)$ with simple
   root $\alpha = (1, 1)$. On the invariant line $\{1\} \times \mathbb{R}$, `threePointStep`
   reduces identically to the scalar Parhi--Gupta step `scalarParhiGuptaStep (fun s ↦ s ^ 3 - 1)`,
   and starting from $(2, 2)$ the first coordinate reaches $1$ in a single iteration.

2. **Problem 2 (`problem2Discretization`)**:
   The second-order finite-difference discretization of the boundary-value problem
   $$y'' = \frac{1}{2} y^3 + 3 y' - \frac{3}{2 - x} + \frac{1}{2}, \qquad y(0) = 0, \quad y(1) = 1$$
   on an $n$-subinterval grid with $h = 1 / n$ and $x_j = (j + 1) h$ (`j : Fin (n - 1)`),
   implementing equation (394) (`arXiv:2601.15323v1`, line 394). For $n = 7$, the six component
   equations match lines 397--399 (with the consistent $-h^2 / 2$ constant term in $f_6$,
   correcting the typographical $+h^2 / 2$ sign in line 399).

3. **Computational order of convergence (`cocApprox`)**:
   Defines the three-step logarithmic ratio `cocApprox x k` (line 354) and proves that any
   sequence with step norms `‖x (k + 1) - x k‖ = r ^ (p ^ k)` (`0 < r < 1`, `2 ≤ p`) satisfies
   `cocApprox x k = p` identically and hence converges to `p`.

## Main declarations

- `problem1Map`, `problem1Root`, `problem1Map_smooth`, `problem1Map_root`,
  `problem1Map_fderiv_root_apply`, `problem1Map_fderiv_root_isUnit`,
  `problem1Map_invariant_line`, `problem1Map_iter_invariant_line`,
  `problem1Map_step_two_two_zero`.
- `problem2Discretization`, `problem2Discretization_smooth`,
  `problem2Discretization_seven_eq_zero`, `problem2Discretization_seven_eq_one`,
  `problem2Discretization_seven_eq_two`, `problem2Discretization_seven_eq_three`,
  `problem2Discretization_seven_eq_four`, `problem2Discretization_seven_eq_five`,
  `problem2Discretization_seven_eq`.
- `cocApprox`, `cocApprox_def`, `cocApprox_eq_of_step_norm_pow`,
  `tendsto_cocApprox_of_step_norm_pow`, `cocApprox_partialSum_geomDoubleExpSeq`.
-/

@[expose] public section

open scoped Topology
open Filter Set

namespace Papers.arxiv_2601_15323

noncomputable section

/-! ### Helper coordinate projections and 2×2 operators -/

section Helpers

private def coordN {m : ℕ} (i : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma coordN_apply {m : ℕ} (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    coordN i x = x i :=
  rfl

private def toLpCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma toLpCLM_apply {m : ℕ} (f : Fin m → ℝ) : toLpCLM m f = WithLp.toLp 2 f :=
  rfl

private def mat2CLM (a b c d : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private lemma mat2CLM_apply (a b c d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    mat2CLM a b c d v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1] :=
  rfl

private lemma mat2CLM_id :
    mat2CLM 1 0 0 1 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i
  fin_cases i <;> simp [mat2CLM_apply]

private lemma mat2CLM_add (a b c d a' b' c' d' : ℝ) :
    mat2CLM a b c d + mat2CLM a' b' c' d' = mat2CLM (a + a') (b + b') (c + c') (d + d') := by
  ext v i
  fin_cases i <;> simp [mat2CLM_apply] <;> ring

private lemma mat2CLM_sub (a b c d a' b' c' d' : ℝ) :
    mat2CLM a b c d - mat2CLM a' b' c' d' = mat2CLM (a - a') (b - b') (c - c') (d - d') := by
  ext v i
  fin_cases i <;> simp [mat2CLM_apply] <;> ring

private lemma mat2CLM_smul (r a b c d : ℝ) :
    r • mat2CLM a b c d = mat2CLM (r * a) (r * b) (r * c) (r * d) := by
  ext v i
  fin_cases i <;> simp [mat2CLM_apply] <;> ring

private lemma mat2CLM_comp (a b c d a' b' c' d' : ℝ) :
    (mat2CLM a b c d).comp (mat2CLM a' b' c' d') =
      mat2CLM (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext v i
  fin_cases i <;> simp [mat2CLM_apply] <;> ring

private lemma mat2CLM_det_cancel {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (a * d - b * c)⁻¹ •
      ((mat2CLM d (-b) (-c) a).comp (mat2CLM a b c d)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
    (a * d - b * c)⁻¹ •
      ((mat2CLM a b c d).comp (mat2CLM d (-b) (-c) a)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have h1 : (mat2CLM d (-b) (-c) a).comp (mat2CLM a b c d) =
      (a * d - b * c) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [mat2CLM_comp, ← mat2CLM_id, mat2CLM_smul]
    congr 1 <;> ring
  have h2 : (mat2CLM a b c d).comp (mat2CLM d (-b) (-c) a) =
      (a * d - b * c) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [mat2CLM_comp, ← mat2CLM_id, mat2CLM_smul]
    congr 1 <;> ring
  exact ⟨by rw [h1, inv_smul_smul₀ hdet], by rw [h2, inv_smul_smul₀ hdet]⟩

private lemma mat2CLM_isUnit {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    IsUnit (mat2CLM a b c d) := by
  obtain ⟨hl, hr⟩ := mat2CLM_det_cancel hdet
  refine isUnit_iff_isInvertible.mpr (.of_inverse
    (g := (a * d - b * c)⁻¹ • mat2CLM d (-b) (-c) a) ?_ ?_)
  · simpa [ContinuousLinearMap.comp_smul] using hr
  · simpa [ContinuousLinearMap.smul_comp] using hl

private lemma mat2CLM_inverse {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (mat2CLM a b c d).inverse =
      (a * d - b * c)⁻¹ • mat2CLM d (-b) (-c) a := by
  obtain ⟨hl, hr⟩ := mat2CLM_det_cancel hdet
  refine ContinuousLinearMap.inverse_eq ?_ ?_
  · simpa [ContinuousLinearMap.comp_smul] using hr
  · simpa [ContinuousLinearMap.smul_comp] using hl

private lemma not_isInvertible_mat2CLM_col2_zero (a c : ℝ) :
    ¬ (mat2CLM a 0 c 0).IsInvertible := by
  intro hinv
  have h0 := hinv.inverse_apply_self (WithLp.toLp 2 ![0, 1])
  have hzero : mat2CLM a 0 c 0 (WithLp.toLp 2 ![0, 1]) = 0 := by
    ext i
    fin_cases i <;> simp [mat2CLM_apply]
  rw [hzero, map_zero] at h0
  exact zero_ne_one (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0)

end Helpers

/-! ### Section 4 Problem 1 -/

section Problem1

/-- Nonlinear system of Section 4, Problem 1 (`arXiv:2601.15323v1`, lines 356--362):
$F(x_0, x_1) = (x_0^3 x_1^3 - 1,\, x_0 - 1)$. -/
def problem1Map (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 ^ 3 * x 1 ^ 3 - 1, x 0 - 1]

/-- Unfolding lemma for `problem1Map`. -/
theorem problem1Map_def (x : EuclideanSpace ℝ (Fin 2)) :
    problem1Map x = WithLp.toLp 2 ![x 0 ^ 3 * x 1 ^ 3 - 1, x 0 - 1] :=
  rfl

/-- Target root $\alpha = (1, 1)$ of `problem1Map` (line 364). -/
def problem1Root : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Unfolding lemma for `problem1Root`. -/
theorem problem1Root_def : problem1Root = WithLp.toLp 2 ![1, 1] :=
  rfl

/-- `problem1Map` is smooth (`ContDiff ℝ ⊤`). -/
theorem problem1Map_smooth : ContDiff ℝ ⊤ problem1Map := by
  have hc0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 3 * x 1 ^ 3 - 1) :=
    ((coordN 0).contDiff.pow 3).mul ((coordN 1).contDiff.pow 3) |>.sub contDiff_const
  have hc1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - 1) :=
    (coordN 0).contDiff.sub contDiff_const
  have hpi : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ![x 0 ^ 3 * x 1 ^ 3 - 1, x 0 - 1]) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hc0
    · exact hc1
  exact (toLpCLM 2).contDiff.comp hpi

/-- `problem1Root` is a root of `problem1Map`. -/
@[simp]
theorem problem1Map_root : problem1Map problem1Root = 0 := by
  ext i
  fin_cases i <;> simp [problem1Map, problem1Root]

private lemma problem1Map_fderiv (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ problem1Map x =
      mat2CLM (3 * x 0 ^ 2 * x 1 ^ 3) (3 * x 0 ^ 3 * x 1 ^ 2) 1 0 := by
  have hx0_pow : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 3)
      ((3 * x 0 ^ 2) • (coordN 0)) x := by
    simpa [coordN_apply, mul_comm] using (coordN 0).hasFDerivAt.pow 3
  have hx1_pow : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 3)
      ((3 * x 1 ^ 2) • (coordN 1)) x := by
    simpa [coordN_apply, mul_comm] using (coordN 1).hasFDerivAt.pow 3
  have hc0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 3 * z 1 ^ 3 - 1)
      (x 0 ^ 3 • ((3 * x 1 ^ 2) • (coordN 1)) + x 1 ^ 3 • ((3 * x 0 ^ 2) • (coordN 0))) x :=
    (hx0_pow.mul hx1_pow).sub_const 1
  have hc1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - 1) (coordN 0) x :=
    (coordN 0).hasFDerivAt.sub_const 1
  have hpi : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ![z 0 ^ 3 * z 1 ^ 3 - 1, z 0 - 1])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        Fin.cases
          (x 0 ^ 3 • ((3 * x 1 ^ 2) • (coordN 1)) + x 1 ^ 3 • ((3 * x 0 ^ 2) • (coordN 0)))
          (fun _ ↦ coordN 0) i) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hc0
    · exact hc1
  have hcomp : HasFDerivAt problem1Map
      ((toLpCLM 2).comp (ContinuousLinearMap.pi fun i : Fin 2 ↦
        Fin.cases
          (x 0 ^ 3 • ((3 * x 1 ^ 2) • (coordN 1)) + x 1 ^ 3 • ((3 * x 0 ^ 2) • (coordN 0)))
          (fun _ ↦ coordN 0) i)) x :=
    (toLpCLM 2).hasFDerivAt.comp x hpi
  rw [hcomp.fderiv]
  ext v i
  fin_cases i
  · simp [toLpCLM_apply, coordN_apply, mat2CLM_apply]
    ring
  · simp [toLpCLM_apply, mat2CLM_apply]; rfl

/-- Evaluation of the Fréchet derivative of `problem1Map` at `problem1Root = (1, 1)`. -/
theorem problem1Map_fderiv_root_apply (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ problem1Map problem1Root v = WithLp.toLp 2 ![3 * v 0 + 3 * v 1, v 0] := by
  rw [problem1Map_fderiv]
  simp [problem1Root, mat2CLM_apply]

/-- The Jacobian `fderiv ℝ problem1Map problem1Root` is invertible (`IsUnit`, determinant `-3`). -/
theorem problem1Map_fderiv_root_isUnit : IsUnit (fderiv ℝ problem1Map problem1Root) := by
  rw [problem1Map_fderiv]
  have hmat : mat2CLM (3 * problem1Root 0 ^ 2 * problem1Root 1 ^ 3)
      (3 * problem1Root 0 ^ 3 * problem1Root 1 ^ 2) 1 0 = mat2CLM 3 3 1 0 := by
    simp [problem1Root]
  rw [hmat]
  exact mat2CLM_isUnit (by norm_num)

private lemma deriv_cube_sub_one (s : ℝ) :
    deriv (fun u : ℝ ↦ u ^ 3 - 1) s = 3 * s ^ 2 := by
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ 3 - 1) (3 * s ^ 2) s := by
    simpa using (hasDerivAt_pow 3 s).sub_const 1
  exact hd.deriv

/-- On the invariant line `WithLp.toLp 2 ![1, t]`, `threePointStep problem1Map` reduces
identically to `WithLp.toLp 2 ![1, scalarParhiGuptaStep (fun s : ℝ ↦ s ^ 3 - 1) t]` for all
`t : ℝ`. -/
theorem problem1Map_invariant_line (t : ℝ) :
    threePointStep problem1Map (WithLp.toLp 2 ![1, t]) =
      WithLp.toLp 2 ![1, scalarParhiGuptaStep (fun s : ℝ ↦ s ^ 3 - 1) t] := by
  by_cases ht : t = 0
  · subst ht
    have hd0 : fderiv ℝ problem1Map (WithLp.toLp 2 ![1, 0]) = mat2CLM 0 0 1 0 := by
      rw [problem1Map_fderiv]
      simp
    have hsum : mat2CLM 0 0 1 0 + mat2CLM 0 0 1 0 = mat2CLM 0 0 2 0 := by
      rw [mat2CLM_add]
      norm_num
    have hdiff0 : (3 : ℝ) • mat2CLM 0 0 1 0 - mat2CLM 0 0 1 0 = mat2CLM 0 0 2 0 := by
      rw [mat2CLM_smul, mat2CLM_sub]
      norm_num
    rw [threePointStep_def, scalarParhiGuptaStep_def]
    dsimp only
    rw [hd0,
      ContinuousLinearMap.inverse_of_not_isInvertible (not_isInvertible_mat2CLM_col2_zero 0 1),
      zero_apply, sub_zero, hd0, hsum,
      ContinuousLinearMap.inverse_of_not_isInvertible (not_isInvertible_mat2CLM_col2_zero 0 2),
      zero_apply, smul_zero, sub_zero, hdiff0,
      ContinuousLinearMap.inverse_of_not_isInvertible (not_isInvertible_mat2CLM_col2_zero 0 2),
      zero_apply, sub_zero]
    simp
  · rw [threePointStep_def, scalarParhiGuptaStep_def]
    dsimp only
    rw [deriv_cube_sub_one]
    have hd0 : fderiv ℝ problem1Map (WithLp.toLp 2 ![1, t]) =
        mat2CLM (3 * t ^ 3) (3 * t ^ 2) 1 0 := by
      rw [problem1Map_fderiv]
      simp
    have hdet0 : 3 * t ^ 3 * 0 - 3 * t ^ 2 * 1 ≠ 0 := by
      rw [show 3 * t ^ 3 * 0 - 3 * t ^ 2 * 1 = -(3 * t ^ 2) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht))
    rw [hd0, mat2CLM_inverse hdet0]
    generalize hys_def : t - (t ^ 3 - 1) / (3 * t ^ 2) = ys
    have hy_eq : WithLp.toLp 2 ![1, t] -
        ((3 * t ^ 3 * 0 - 3 * t ^ 2 * 1)⁻¹ • mat2CLM 0 (-(3 * t ^ 2)) (-1) (3 * t ^ 3))
          (problem1Map (WithLp.toLp 2 ![1, t])) =
        WithLp.toLp 2 ![1, ys] := by
      ext i
      fin_cases i
      · simp [problem1Map, mat2CLM_apply]
      · simp [problem1Map, mat2CLM_smul, mat2CLM_apply, ← hys_def]
        field_simp [ht]
        ring
    rw [hy_eq, deriv_cube_sub_one]
    have hd1 : fderiv ℝ problem1Map (WithLp.toLp 2 ![1, ys]) =
        mat2CLM (3 * ys ^ 3) (3 * ys ^ 2) 1 0 := by
      rw [problem1Map_fderiv]
      simp
    rw [hd1, mat2CLM_add, mat2CLM_smul, mat2CLM_sub]
    have hden_ne : 3 * t ^ 2 + 3 * ys ^ 2 ≠ 0 := by
      have ht2 : 0 < t ^ 2 := sq_pos_iff.mpr ht
      nlinarith [sq_nonneg ys]
    have hsum_det : (3 * t ^ 3 + 3 * ys ^ 3) * (0 + 0) -
        (3 * t ^ 2 + 3 * ys ^ 2) * (1 + 1) ≠ 0 := by
      rw [show (3 * t ^ 3 + 3 * ys ^ 3) * (0 + 0) - (3 * t ^ 2 + 3 * ys ^ 2) * (1 + 1) =
        -2 * (3 * t ^ 2 + 3 * ys ^ 2) by ring]
      exact mul_ne_zero (by norm_num) hden_ne
    rw [mat2CLM_inverse hsum_det]
    generalize hzs_def : t - 2 * (t ^ 3 - 1) / (3 * t ^ 2 + 3 * ys ^ 2) = zs
    have hz_eq : WithLp.toLp 2 ![1, t] -
        (2 : ℝ) •
          (((3 * t ^ 3 + 3 * ys ^ 3) * (0 + 0) - (3 * t ^ 2 + 3 * ys ^ 2) * (1 + 1))⁻¹ •
            mat2CLM (0 + 0) (-(3 * t ^ 2 + 3 * ys ^ 2)) (-(1 + 1)) (3 * t ^ 3 + 3 * ys ^ 3))
            (problem1Map (WithLp.toLp 2 ![1, t])) =
        WithLp.toLp 2 ![1, zs] := by
      ext i
      fin_cases i
      · simp [problem1Map, mat2CLM_apply]
      · simp [problem1Map, mat2CLM_smul, mat2CLM_apply, ← hzs_def]
        field_simp [hden_ne]
        ring
    rw [hz_eq]
    by_cases hdiff : 3 * ys ^ 2 - t ^ 2 = 0
    · have hdiff_zero : 3 * (3 * ys ^ 2) - 3 * t ^ 2 = 0 := by linarith
      have hmat_diff : mat2CLM (3 * (3 * ys ^ 3) - 3 * t ^ 3)
          (3 * (3 * ys ^ 2) - 3 * t ^ 2) (3 * 1 - 1) (3 * 0 - 0) =
          mat2CLM (3 * (3 * ys ^ 3) - 3 * t ^ 3) 0 2 0 := by
        congr 1 <;> linarith
      rw [hmat_diff,
        ContinuousLinearMap.inverse_of_not_isInvertible (not_isInvertible_mat2CLM_col2_zero _ 2),
        zero_apply, sub_zero, hdiff_zero, div_zero, mul_zero, sub_zero]
    · have hdiff_ne : 3 * (3 * ys ^ 2) - 3 * t ^ 2 ≠ 0 := by
        intro h0
        exact hdiff (by linarith)
      have hdiff_det : (3 * (3 * ys ^ 3) - 3 * t ^ 3) * (3 * 0 - 0) -
          (3 * (3 * ys ^ 2) - 3 * t ^ 2) * (3 * 1 - 1) ≠ 0 := by
        rw [show (3 * (3 * ys ^ 3) - 3 * t ^ 3) * (3 * 0 - 0) -
          (3 * (3 * ys ^ 2) - 3 * t ^ 2) * (3 * 1 - 1) =
          -2 * (3 * (3 * ys ^ 2) - 3 * t ^ 2) by ring]
        exact mul_ne_zero (by norm_num) hdiff_ne
      rw [mat2CLM_inverse hdiff_det]
      ext i
      fin_cases i
      · simp [problem1Map, mat2CLM_apply]
      · simp [problem1Map, mat2CLM_smul, mat2CLM_apply]
        field_simp [hdiff_ne]
        ring

/-- Iterating `threePointStep problem1Map` from `WithLp.toLp 2 ![1, t]` stays on the invariant
line `{1} × ℝ` and equals `WithLp.toLp 2 ![1, scalarParhiGuptaIter (fun s : ℝ ↦ s ^ 3 - 1) t k]`.
-/
theorem problem1Map_iter_invariant_line (t : ℝ) (k : ℕ) :
    threePointIter problem1Map (WithLp.toLp 2 ![1, t]) k =
      WithLp.toLp 2 ![1, scalarParhiGuptaIter (fun s : ℝ ↦ s ^ 3 - 1) t k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [threePointIter_succ, ih, problem1Map_invariant_line, scalarParhiGuptaIter_succ]

/-- Starting from the paper's initial point `(2, 2)` (line 364 and Table 1, line 372), the first
coordinate reaches `1` in one step. -/
theorem problem1Map_step_two_two_zero :
    (threePointStep problem1Map (WithLp.toLp 2 ![2, 2])) 0 = 1 := by
  rw [threePointStep_def]
  dsimp only
  have hd0 : fderiv ℝ problem1Map (WithLp.toLp 2 ![2, 2]) = mat2CLM 96 96 1 0 := by
    rw [problem1Map_fderiv]
    ext v i
    fin_cases i
    · simp [mat2CLM_apply]
      ring
    · simp [mat2CLM_apply]
  rw [hd0, mat2CLM_inverse (by norm_num)]
  have hy_eq : WithLp.toLp 2 ![2, 2] -
      (((96 : ℝ) * 0 - 96 * 1)⁻¹ • mat2CLM 0 (-96) (-1) 96)
        (problem1Map (WithLp.toLp 2 ![2, 2])) =
      WithLp.toLp 2 ![1, 75 / 32] := by
    ext i
    fin_cases i <;> simp [problem1Map, mat2CLM_apply]
    norm_num
  rw [hy_eq]
  have hd1 : fderiv ℝ problem1Map (WithLp.toLp 2 ![1, 75 / 32]) =
      mat2CLM (3 * (75 / 32) ^ 3) (3 * (75 / 32) ^ 2) 1 0 := by
    rw [problem1Map_fderiv]
    ext v i
    fin_cases i
    · simp [mat2CLM_apply]
    · simp [mat2CLM_apply]
  rw [hd1, mat2CLM_add, mat2CLM_smul, mat2CLM_sub]
  rw [mat2CLM_inverse (by norm_num), mat2CLM_inverse (by norm_num)]
  have hz_eq : WithLp.toLp 2 ![2, 2] -
      (2 : ℝ) •
        ((((96 : ℝ) + 3 * (75 / 32) ^ 3) * (0 + 0) -
          (96 + 3 * (75 / 32) ^ 2) * (1 + 1))⁻¹ •
          mat2CLM (0 + 0) (-(96 + 3 * (75 / 32) ^ 2)) (-(1 + 1)) (96 + 3 * (75 / 32) ^ 3))
          (problem1Map (WithLp.toLp 2 ![2, 2])) =
      WithLp.toLp 2 ![1, 2 - 2 * (126 - (96 + 3 * (75 / 32) ^ 3)) /
        (2 * (96 + 3 * (75 / 32) ^ 2))] := by
    ext i
    fin_cases i <;> simp [problem1Map, mat2CLM_apply] <;> norm_num
  rw [hz_eq]
  simp [problem1Map, mat2CLM_apply]

end Problem1

/-! ### Section 4 Problem 2: BVP Discretization -/

section Problem2

/-- Finite-difference discretization of the nonlinear boundary-value problem
$y'' = \frac{1}{2} y^3 + 3 y' - \frac{3}{2 - x} + \frac{1}{2}$, $y(0) = 0$, $y(1) = 1$
on `n` subintervals of width `h = 1 / (n : ℝ)` with interior grid nodes `x_j = (j + 1 : ℝ) * h`
(`j : Fin (n - 1)`), implementing equation (394) (`arXiv:2601.15323v1`, line 394). -/
def problem2Discretization (n : ℕ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun j : Fin (n - 1) ↦
    let h : ℝ := 1 / (n : ℝ)
    let xj : ℝ := ((j : ℕ) + 1 : ℝ) * h
    let yPrev : ℝ := if hj : 0 < (j : ℕ) then y ⟨(j : ℕ) - 1, by omega⟩ else 0
    let yNext : ℝ := if hj : (j : ℕ) + 1 < n - 1 then y ⟨(j : ℕ) + 1, hj⟩ else 1
    (1 + (3 / 2 : ℝ) * h) * yPrev + (1 - (3 / 2 : ℝ) * h) * yNext - 2 * y j -
      h ^ 2 / 2 * y j ^ 3 + 3 * h ^ 2 / (2 - xj) - h ^ 2 / 2

/-- Unfolding lemma for `problem2Discretization`. -/
theorem problem2Discretization_def (n : ℕ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    problem2Discretization n y =
      WithLp.toLp 2 fun j : Fin (n - 1) ↦
        let h : ℝ := 1 / (n : ℝ)
        let xj : ℝ := ((j : ℕ) + 1 : ℝ) * h
        let yPrev : ℝ := if hj : 0 < (j : ℕ) then y ⟨(j : ℕ) - 1, by omega⟩ else 0
        let yNext : ℝ := if hj : (j : ℕ) + 1 < n - 1 then y ⟨(j : ℕ) + 1, hj⟩ else 1
        (1 + (3 / 2 : ℝ) * h) * yPrev + (1 - (3 / 2 : ℝ) * h) * yNext - 2 * y j -
          h ^ 2 / 2 * y j ^ 3 + 3 * h ^ 2 / (2 - xj) - h ^ 2 / 2 :=
  rfl

/-- For every `n : ℕ`, `problem2Discretization n` is smooth (`ContDiff ℝ ⊤`). -/
theorem problem2Discretization_smooth (n : ℕ) :
    ContDiff ℝ ⊤ (problem2Discretization n) := by
  refine (toLpCLM (n - 1)).contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
  have hPrev : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
      if hj : 0 < (j : ℕ) then y ⟨(j : ℕ) - 1, by omega⟩ else 0) := by
    split_ifs with hj
    · exact (coordN ⟨(j : ℕ) - 1, by omega⟩).contDiff
    · exact contDiff_const
  have hNext : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
      if hj : (j : ℕ) + 1 < n - 1 then y ⟨(j : ℕ) + 1, hj⟩ else 1) := by
    split_ifs with hj
    · exact (coordN ⟨(j : ℕ) + 1, hj⟩).contDiff
    · exact contDiff_const
  have hc1 : ContDiff ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin (n - 1)) ↦
      (1 + (3 / 2 : ℝ) * (1 / (n : ℝ)))) := contDiff_const
  have hc2 : ContDiff ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin (n - 1)) ↦
      (1 - (3 / 2 : ℝ) * (1 / (n : ℝ)))) := contDiff_const
  have hc3 : ContDiff ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin (n - 1)) ↦ (2 : ℝ)) := contDiff_const
  have hc4 : ContDiff ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin (n - 1)) ↦
      ((1 / (n : ℝ)) ^ 2 / 2)) := contDiff_const
  have hc5 : ContDiff ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin (n - 1)) ↦
      (3 * (1 / (n : ℝ)) ^ 2 / (2 - ((j : ℕ) + 1 : ℝ) * (1 / (n : ℝ))) -
        (1 / (n : ℝ)) ^ 2 / 2)) := contDiff_const
  have hgoal : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
      (1 + (3 / 2 : ℝ) * (1 / (n : ℝ))) *
          (if hj : 0 < (j : ℕ) then y ⟨(j : ℕ) - 1, by omega⟩ else 0) +
        (1 - (3 / 2 : ℝ) * (1 / (n : ℝ))) *
          (if hj : (j : ℕ) + 1 < n - 1 then y ⟨(j : ℕ) + 1, hj⟩ else 1) -
        2 * coordN j y - ((1 / (n : ℝ)) ^ 2 / 2) * coordN j y ^ 3 +
        (3 * (1 / (n : ℝ)) ^ 2 / (2 - ((j : ℕ) + 1 : ℝ) * (1 / (n : ℝ))) -
          (1 / (n : ℝ)) ^ 2 / 2)) :=
    (((hc1.mul hPrev).add (hc2.mul hNext)).sub (hc3.mul (coordN j).contDiff)).sub
      (hc4.mul ((coordN j).contDiff.pow 3)) |>.add hc5
  convert hgoal using 1
  ext y
  dsimp only [coordN_apply]
  ring

/-- Explicit first component `f_1` of `problem2Discretization 7` (`arXiv:2601.15323v1`, line 397).
-/
theorem problem2Discretization_seven_eq_zero (y : EuclideanSpace ℝ (Fin 6)) :
    let h : ℝ := 1 / 7
    let x₁ : ℝ := 1 * h
    problem2Discretization 7 y 0 =
      -2 * y 0 - h ^ 2 / 2 * y 0 ^ 3 + (1 - (3 / 2 : ℝ) * h) * y 1 +
        3 * h ^ 2 / (2 - x₁) - h ^ 2 / 2 := by
  dsimp only [problem2Discretization]
  norm_num
  ring

/-- Explicit second component `f_2` of `problem2Discretization 7` (`arXiv:2601.15323v1`, line 398).
-/
theorem problem2Discretization_seven_eq_one (y : EuclideanSpace ℝ (Fin 6)) :
    let h : ℝ := 1 / 7
    let x₂ : ℝ := 2 * h
    problem2Discretization 7 y 1 =
      (1 + (3 / 2 : ℝ) * h) * y 0 + (1 - (3 / 2 : ℝ) * h) * y 2 - 2 * y 1 -
        h ^ 2 / 2 * y 1 ^ 3 + 3 * h ^ 2 / (2 - x₂) - h ^ 2 / 2 := by
  dsimp only [problem2Discretization]
  norm_num

/-- Explicit third component `f_3` of `problem2Discretization 7` (`arXiv:2601.15323v1`, line 398).
-/
theorem problem2Discretization_seven_eq_two (y : EuclideanSpace ℝ (Fin 6)) :
    let h : ℝ := 1 / 7
    let x₃ : ℝ := 3 * h
    problem2Discretization 7 y 2 =
      (1 + (3 / 2 : ℝ) * h) * y 1 + (1 - (3 / 2 : ℝ) * h) * y 3 - 2 * y 2 -
        h ^ 2 / 2 * y 2 ^ 3 + 3 * h ^ 2 / (2 - x₃) - h ^ 2 / 2 := by
  dsimp only [problem2Discretization]
  norm_num

/-- Explicit fourth component `f_4` of `problem2Discretization 7` (`arXiv:2601.15323v1`, line 398).
-/
theorem problem2Discretization_seven_eq_three (y : EuclideanSpace ℝ (Fin 6)) :
    let h : ℝ := 1 / 7
    let x₄ : ℝ := 4 * h
    problem2Discretization 7 y 3 =
      (1 + (3 / 2 : ℝ) * h) * y 2 + (1 - (3 / 2 : ℝ) * h) * y 4 - 2 * y 3 -
        h ^ 2 / 2 * y 3 ^ 3 + 3 * h ^ 2 / (2 - x₄) - h ^ 2 / 2 := by
  dsimp only [problem2Discretization]
  norm_num

/-- Explicit fifth component `f_5` of `problem2Discretization 7` (`arXiv:2601.15323v1`, line 398).
-/
theorem problem2Discretization_seven_eq_four (y : EuclideanSpace ℝ (Fin 6)) :
    let h : ℝ := 1 / 7
    let x₅ : ℝ := 5 * h
    problem2Discretization 7 y 4 =
      (1 + (3 / 2 : ℝ) * h) * y 3 + (1 - (3 / 2 : ℝ) * h) * y 5 - 2 * y 4 -
        h ^ 2 / 2 * y 4 ^ 3 + 3 * h ^ 2 / (2 - x₅) - h ^ 2 / 2 := by
  dsimp only [problem2Discretization]
  norm_num

/-- Explicit sixth component `f_6` of `problem2Discretization 7` (`arXiv:2601.15323v1`, line 399,
with the consistent `- h ^ 2 / 2` sign from equation (394)). -/
theorem problem2Discretization_seven_eq_five (y : EuclideanSpace ℝ (Fin 6)) :
    let h : ℝ := 1 / 7
    let x₆ : ℝ := 6 * h
    problem2Discretization 7 y 5 =
      (1 + (3 / 2 : ℝ) * h) * y 4 - 2 * y 5 - h ^ 2 / 2 * y 5 ^ 3 +
        3 * h ^ 2 / (2 - x₆) - h ^ 2 / 2 + (1 - (3 / 2 : ℝ) * h) := by
  dsimp only [problem2Discretization]
  norm_num
  ring

/-- Combined 6-equation vector identity for `problem2Discretization 7` (`arXiv:2601.15323v1`,
lines 397--401). -/
theorem problem2Discretization_seven_eq (y : EuclideanSpace ℝ (Fin 6)) :
    let h : ℝ := 1 / 7
    problem2Discretization 7 y = WithLp.toLp 2 ![
      -2 * y 0 - h ^ 2 / 2 * y 0 ^ 3 + (1 - (3 / 2 : ℝ) * h) * y 1 +
        3 * h ^ 2 / (2 - 1 * h) - h ^ 2 / 2,
      (1 + (3 / 2 : ℝ) * h) * y 0 + (1 - (3 / 2 : ℝ) * h) * y 2 - 2 * y 1 -
        h ^ 2 / 2 * y 1 ^ 3 + 3 * h ^ 2 / (2 - 2 * h) - h ^ 2 / 2,
      (1 + (3 / 2 : ℝ) * h) * y 1 + (1 - (3 / 2 : ℝ) * h) * y 3 - 2 * y 2 -
        h ^ 2 / 2 * y 2 ^ 3 + 3 * h ^ 2 / (2 - 3 * h) - h ^ 2 / 2,
      (1 + (3 / 2 : ℝ) * h) * y 2 + (1 - (3 / 2 : ℝ) * h) * y 4 - 2 * y 3 -
        h ^ 2 / 2 * y 3 ^ 3 + 3 * h ^ 2 / (2 - 4 * h) - h ^ 2 / 2,
      (1 + (3 / 2 : ℝ) * h) * y 3 + (1 - (3 / 2 : ℝ) * h) * y 5 - 2 * y 4 -
        h ^ 2 / 2 * y 4 ^ 3 + 3 * h ^ 2 / (2 - 5 * h) - h ^ 2 / 2,
      (1 + (3 / 2 : ℝ) * h) * y 4 - 2 * y 5 - h ^ 2 / 2 * y 5 ^ 3 +
        3 * h ^ 2 / (2 - 6 * h) - h ^ 2 / 2 + (1 - (3 / 2 : ℝ) * h)
    ] := by
  ext i
  fin_cases i
  · exact problem2Discretization_seven_eq_zero y
  · exact problem2Discretization_seven_eq_one y
  · exact problem2Discretization_seven_eq_two y
  · exact problem2Discretization_seven_eq_three y
  · exact problem2Discretization_seven_eq_four y
  · exact problem2Discretization_seven_eq_five y

end Problem2

/-! ### Computational Order of Convergence (`cocApprox`) -/

section ComputationalOrder

/-- Computational order of convergence approximation at index `k : ℕ` (`arXiv:2601.15323v1`,
Section 4, line 354):
$$p \approx \frac{\ln\bigl(\|x^{(k+3)} - x^{(k+2)}\| / \|x^{(k+2)} - x^{(k+1)}\|\bigr)}
               {\ln\bigl(\|x^{(k+2)} - x^{(k+1)}\| / \|x^{(k+1)} - x^{(k)}\|\bigr)}.$$ -/
def cocApprox {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (k : ℕ) : ℝ :=
  Real.log (‖x (k + 3) - x (k + 2)‖ / ‖x (k + 2) - x (k + 1)‖) /
    Real.log (‖x (k + 2) - x (k + 1)‖ / ‖x (k + 1) - x k‖)

/-- Unfolding lemma for `cocApprox`. -/
theorem cocApprox_def {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (k : ℕ) :
    cocApprox x k =
      Real.log (‖x (k + 3) - x (k + 2)‖ / ‖x (k + 2) - x (k + 1)‖) /
        Real.log (‖x (k + 2) - x (k + 1)‖ / ‖x (k + 1) - x k‖) :=
  rfl

/-- If the consecutive step norms follow `‖x (k + 1) - x k‖ = r ^ (p ^ k)` with `0 < r < 1` and
`2 ≤ p`, then `cocApprox x k = (p : ℝ)` for every `k : ℕ`. -/
theorem cocApprox_eq_of_step_norm_pow {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {r : ℝ} {p : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hp : 2 ≤ p)
    (hstep : ∀ k : ℕ, ‖x (k + 1) - x k‖ = r ^ (p ^ k)) (k : ℕ) :
    cocApprox x k = (p : ℝ) := by
  have hk0 : ‖x (k + 1) - x k‖ = r ^ (p ^ k) := hstep k
  have hk1 : ‖x (k + 2) - x (k + 1)‖ = r ^ (p ^ (k + 1)) := hstep (k + 1)
  have hk2 : ‖x (k + 3) - x (k + 2)‖ = r ^ (p ^ (k + 2)) := hstep (k + 2)
  have hdk_pos : 0 < r ^ (p ^ k) := pow_pos hr0 _
  have hdk1_pos : 0 < r ^ (p ^ (k + 1)) := pow_pos hr0 _
  have hpow1 : r ^ (p ^ (k + 1)) = (r ^ (p ^ k)) ^ p := by
    rw [pow_succ, pow_mul]
  have hpow2 : r ^ (p ^ (k + 2)) = (r ^ (p ^ (k + 1))) ^ p := by
    rw [pow_succ p (k + 1), pow_mul]
  have hratio_pow :
      ‖x (k + 3) - x (k + 2)‖ / ‖x (k + 2) - x (k + 1)‖ =
        (‖x (k + 2) - x (k + 1)‖ / ‖x (k + 1) - x k‖) ^ p := by
    rw [hk0, hk1, hk2, hpow2, hpow1, div_pow]
  have hratio_pos : 0 < ‖x (k + 2) - x (k + 1)‖ / ‖x (k + 1) - x k‖ := by
    rw [hk0, hk1]
    exact div_pos hdk1_pos hdk_pos
  have hratio_lt_one : ‖x (k + 2) - x (k + 1)‖ / ‖x (k + 1) - x k‖ < 1 := by
    rw [hk0, hk1, div_lt_one hdk_pos]
    exact pow_lt_pow_right_of_lt_one₀ hr0 hr1
      (Nat.pow_lt_pow_right (lt_of_lt_of_le (by norm_num) hp) (Nat.lt_succ_self k))
  have hlog_ne : Real.log (‖x (k + 2) - x (k + 1)‖ / ‖x (k + 1) - x k‖) ≠ 0 :=
    (Real.log_neg hratio_pos hratio_lt_one).ne
  rw [cocApprox_def, hratio_pow, Real.log_pow]
  field_simp [hlog_ne]

/-- Under the double-exponential step-norm hypothesis `‖x (k + 1) - x k‖ = r ^ (p ^ k)` with
`0 < r < 1` and `2 ≤ p`, `cocApprox x` converges to `(p : ℝ)` as `k → ∞`. -/
theorem tendsto_cocApprox_of_step_norm_pow {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {r : ℝ} {p : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hp : 2 ≤ p)
    (hstep : ∀ k : ℕ, ‖x (k + 1) - x k‖ = r ^ (p ^ k)) :
    Tendsto (cocApprox x) atTop (𝓝 (p : ℝ)) := by
  have heq : cocApprox x = fun _ ↦ (p : ℝ) :=
    funext (cocApprox_eq_of_step_norm_pow hr0 hr1 hp hstep)
  rw [heq]
  exact tendsto_const_nhds

/-- Explicit evaluation of `cocApprox` on the partial-sum sequence
`fun m ↦ ∑ i ∈ Finset.range m, geomDoubleExpSeq p i` whose consecutive step norms equal
`(1 / 2 : ℝ) ^ (p ^ m)` for `2 ≤ p`. -/
theorem cocApprox_partialSum_geomDoubleExpSeq {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    cocApprox (fun m ↦ ∑ i ∈ Finset.range m, geomDoubleExpSeq p i) k = (p : ℝ) := by
  refine cocApprox_eq_of_step_norm_pow (r := 1 / 2) (by norm_num) (by norm_num) hp ?_ k
  intro m
  rw [Finset.sum_range_succ, add_sub_cancel_left, geomDoubleExpSeq_apply, Real.norm_eq_abs,
    abs_of_pos (by positivity)]

end ComputationalOrder

end

end Papers.arxiv_2601_15323
