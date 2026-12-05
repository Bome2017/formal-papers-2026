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

public import Papers.arxiv_2601_15323.Counterexample2DHelpers
public import Papers.arxiv_2601_15323.Method
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic

/-!
# Explicit 2D Counterexample to Multivariate Order-6 Convergence

Constructs an explicit smooth polynomial counterexample showing that the multivariate three-point
method in Section 3, Theorem 1 (`arXiv:2601.15323v1`, lines 166--171) does not attain order 6
in general when $A_2$ is non-associative (see `ScalarCounterexamples.lean` for the 1D scalar
error-polynomial counterexamples):

For $F(x_0, x_1) = (x_0 + 2 x_0 x_1,\, x_1 + x_0^2)$ on `EuclideanSpace ℝ (Fin 2)`, we have
$F(0) = 0$ and $F'(0) = I$, yet the second Fréchet derivative bilinear map $A_2$ fails
associativity ($A_2(A_2(e, e), e) \ne A_2(e, A_2(e, e))$). Consequently, the vector three-point
iteration `threePointIter counterexample2DMap x₀` converges to $0$ at exact order $5$ rather
than $6$, with leading step
$$x^{(k+1)} = \bigl(-2 u v^2 (2 v^2 - u^2),\, 2 u^2 v (2 v^2 - u^2)\bigr) + O(\|x^{(k)}\|^6).$$
Along the diagonal $x = (t, t)$ for small $t > 0$, $\|x^{(k+1)}\| \ge \frac{1}{4} \|x^{(k)}\|^5$,
and starting from small diagonal initial data $x^{(0)} = (t_0, t_0)$, the iterates remain in an
invariant cone around $|u| \approx v$, converge to $0$, and fail `ConvergesOfOrder ... 0 6`.

## Main declarations

- `counterexample2DMap`, `counterexample2DMap_smooth`, `counterexample2DMap_root`,
  `counterexample2DMap_fderiv_zero`, `norm_threePointStep_counterexample2DMap_diag_ge`,
  `norm_threePointStep_counterexample2DMap_le`, `exists_not_convergesOfOrder_six_counterexample2D`.
-/

@[expose] public section

open scoped Topology
open Filter Set

namespace Papers.arxiv_2601_15323

noncomputable section

/-! ### Counterexample 1: 2D polynomial map failing order 6 -/

section Counterexample2D

/-- Two-dimensional quadratic polynomial map $F(x_0, x_1) = (x_0 + 2 x_0 x_1,\, x_1 + x_0^2)$ on
$\mathbb{R}^2$, whose second Fréchet derivative bilinear map $A_2$ is non-associative. -/
def counterexample2DMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + 2 * x 0 * x 1, x 1 + x 0 ^ 2]

/-- Unfolding lemma for `counterexample2DMap`. -/
theorem counterexample2DMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    counterexample2DMap x = WithLp.toLp 2 ![x 0 + 2 * x 0 * x 1, x 1 + x 0 ^ 2] := rfl

/-- `counterexample2DMap` is smooth (`ContDiff ℝ ⊤`). -/
theorem counterexample2DMap_smooth : ContDiff ℝ ⊤ counterexample2DMap := by
  have hc0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + 2 * x 0 * x 1) :=
    (coord2 0).contDiff.add (((contDiff_const.mul (coord2 0).contDiff)).mul (coord2 1).contDiff)
  have hc1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 + x 0 ^ 2) :=
    (coord2 1).contDiff.add ((coord2 0).contDiff.pow 2)
  have hpi : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ![x 0 + 2 * x 0 * x 1, x 1 + x 0 ^ 2]) := by
    refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
    · exact hc0
    · exact hc1
  exact toLp2CLM.contDiff.comp hpi

/-- The origin `0` is a root of `counterexample2DMap`. -/
@[simp]
theorem counterexample2DMap_root : counterexample2DMap 0 = 0 := by
  ext i; fin_cases i <;> simp [counterexample2DMap]

/-- Fréchet derivative of `counterexample2DMap` at `x`. -/
lemma counterexample2DMap_fderiv (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ counterexample2DMap x = mat2CLM (1 + 2 * x 1) (2 * x 0) (2 * x 0) 1 := by
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 + 2 * z 0 * z 1)
      ((coord2 0) + ((2 * x 0) • (coord2 1) + (2 * x 1) • (coord2 0))) x := by
    have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (2 * z 0) * z 1)
        ((2 * x 0) • (coord2 1) + x 1 • ((2 : ℝ) • (coord2 0))) x :=
      ((coord2 0).hasFDerivAt.const_mul 2).mul (coord2 1).hasFDerivAt
    have hmul' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0 * z 1)
        ((2 * x 0) • (coord2 1) + (2 * x 1) • (coord2 0)) x := by
      convert hmul using 1; ext v; simp [coord2_apply]; ring
    exact (coord2 0).hasFDerivAt.add hmul'
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 + z 0 ^ 2)
      ((coord2 1) + ((2 * x 0) • (coord2 0))) x := by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2)
        ((2 * x 0) • (coord2 0)) x := by
      simpa [coord2_apply, Nat.mul_comm] using (coord2 0).hasFDerivAt.pow 2
    exact (coord2 1).hasFDerivAt.add hsq
  have hpi : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ![z 0 + 2 * z 0 * z 1, z 1 + z 0 ^ 2])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        Fin.cases ((coord2 0) + ((2 * x 0) • (coord2 1) + (2 * x 1) • (coord2 0)))
          (fun _ ↦ (coord2 1) + ((2 * x 0) • (coord2 0))) i) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact h0
    · exact h1
  have hcomp := toLp2CLM.hasFDerivAt.comp x hpi
  have hfun : (⇑toLp2CLM ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦
      ![z 0 + 2 * z 0 * z 1, z 1 + z 0 ^ 2]) = counterexample2DMap := rfl
  rw [hfun] at hcomp; rw [hcomp.fderiv]
  have htoLp : ∀ (f : Fin 2 → ℝ) (i : Fin 2), (toLp2CLM f) i = f i := fun _ _ ↦ rfl
  ext v i
  fin_cases i
  · rw [ContinuousLinearMap.comp_apply, htoLp]
    change (coord2 0 + ((2 * x 0) • coord2 1 + (2 * x 1) • coord2 0)) v = _
    simp [coord2_apply, mat2CLM_apply]; ring
  · rw [ContinuousLinearMap.comp_apply, htoLp]
    change (coord2 1 + (2 * x 0) • coord2 0) v = _
    simp [coord2_apply, mat2CLM_apply]; ring

/-- At `0`, `fderiv ℝ counterexample2DMap 0` is the identity operator. -/
@[simp]
theorem counterexample2DMap_fderiv_zero :
    fderiv ℝ counterexample2DMap 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [counterexample2DMap_fderiv]; simp [mat2CLM_id]

/-- `fderiv ℝ counterexample2DMap 0` is invertible (`IsUnit`). -/
theorem counterexample2DMap_fderiv_zero_isUnit : IsUnit (fderiv ℝ counterexample2DMap 0) := by
  rw [counterexample2DMap_fderiv_zero]; exact isUnit_one

private lemma threePointStep_counterexample2DMap_coords {u v : ℝ}
    (hdet0 : 1 + 2 * v - 4 * u ^ 2 ≠ 0)
    (hdetA : (2 + 2 * v + 2 * (u ^ 2 * (1 - 2 * v) / (1 + 2 * v - 4 * u ^ 2))) * 2 -
      (2 * u + 2 * (2 * u * (v - u ^ 2) / (1 + 2 * v - 4 * u ^ 2))) ^ 2 ≠ 0)
    (hdetB : (2 + 6 * (u ^ 2 * (1 - 2 * v) / (1 + 2 * v - 4 * u ^ 2)) - 2 * v) * 2 -
      (6 * (2 * u * (v - u ^ 2) / (1 + 2 * v - 4 * u ^ 2)) - 2 * u) ^ 2 ≠ 0) :
    let y0 := 2 * u * (v - u ^ 2) / (1 + 2 * v - 4 * u ^ 2)
    let y1 := u ^ 2 * (1 - 2 * v) / (1 + 2 * v - 4 * u ^ 2)
    let a11 := 2 + 2 * v + 2 * y1; let a12 := 2 * u + 2 * y0; let detA := a11 * 2 - a12 ^ 2
    let z0 := u - 2 * (2 * (u + 2 * u * v) - a12 * (v + u ^ 2)) / detA
    let z1 := v - 2 * (-a12 * (u + 2 * u * v) + a11 * (v + u ^ 2)) / detA
    let fz0 := z0 + 2 * z0 * z1; let fz1 := z1 + z0 ^ 2
    let vz0 := (fz0 - 2 * u * fz1) / (1 + 2 * v - 4 * u ^ 2)
    let vz1 := (-2 * u * fz0 + (1 + 2 * v) * fz1) / (1 + 2 * v - 4 * u ^ 2)
    let w0 := a11 * vz0 + a12 * vz1; let w1 := a12 * vz0 + 2 * vz1
    let b11 := 2 + 6 * y1 - 2 * v; let b12 := 6 * y0 - 2 * u; let detB := b11 * 2 - b12 ^ 2
    threePointStep counterexample2DMap (WithLp.toLp 2 ![u, v]) =
      WithLp.toLp 2 ![z0 - (2 * w0 - b12 * w1) / detB, z1 - (-b12 * w0 + b11 * w1) / detB] := by
  dsimp only at hdetA hdetB ⊢
  rw [threePointStep_def]; dsimp only
  set det0 := 1 + 2 * v - 4 * u ^ 2
  have hdF0 : fderiv ℝ counterexample2DMap (WithLp.toLp 2 ![u, v]) =
      mat2CLM (1 + 2 * v) (2 * u) (2 * u) 1 := by rw [counterexample2DMap_fderiv]; rfl
  have h1 : (1 + 2 * v) * 1 - (2 * u) * (2 * u) = det0 := by dsimp only [det0]; ring
  have hdF0_det : (1 + 2 * v) * 1 - (2 * u) * (2 * u) ≠ 0 := by rw [h1]; exact hdet0
  rw [hdF0, mat2CLM_inverse hdF0_det, h1]
  have hy_eq :
      WithLp.toLp 2 ![u, v] -
        (mat2CLM (1 / det0) (-(2 * u) / det0) (-(2 * u) / det0) ((1 + 2 * v) / det0))
          (counterexample2DMap (WithLp.toLp 2 ![u, v])) =
      WithLp.toLp 2 ![2 * u * (v - u ^ 2) / det0, u ^ 2 * (1 - 2 * v) / det0] := by
    ext i; fin_cases i
    · simp only [counterexample2DMap, mat2CLM_apply, Fin.zero_eta,
        Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
      field_simp [hdet0]; dsimp only [det0]; ring
    · simp only [counterexample2DMap, mat2CLM_apply, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
      field_simp [hdet0]; dsimp only [det0]; ring
  rw [hy_eq]
  set y0 := 2 * u * (v - u ^ 2) / det0; set y1 := u ^ 2 * (1 - 2 * v) / det0
  have hdF1 : fderiv ℝ counterexample2DMap (WithLp.toLp 2 ![y0, y1]) =
      mat2CLM (1 + 2 * y1) (2 * y0) (2 * y0) 1 := by rw [counterexample2DMap_fderiv]; rfl
  rw [hdF1, mat2CLM_add, mat2CLM_smul, mat2CLM_sub]
  have hsum_eq :
      mat2CLM (1 + 2 * v + (1 + 2 * y1)) (2 * u + 2 * y0) (2 * u + 2 * y0) (1 + 1) =
        mat2CLM (2 + 2 * v + 2 * y1) (2 * u + 2 * y0) (2 * u + 2 * y0) 2 := by congr 1 <;> ring
  have hdiff_eq :
      mat2CLM (3 * (1 + 2 * y1) - (1 + 2 * v)) (3 * (2 * y0) - 2 * u)
          (3 * (2 * y0) - 2 * u) (3 * 1 - 1) =
        mat2CLM (2 + 6 * y1 - 2 * v) (6 * y0 - 2 * u) (6 * y0 - 2 * u) 2 := by congr 1 <;> ring
  have h2A : (2 + 2 * v + 2 * y1) * 2 - (2 * u + 2 * y0) * (2 * u + 2 * y0) =
      (2 + 2 * v + 2 * y1) * 2 - (2 * u + 2 * y0) ^ 2 := by ring
  have hdetA' : (2 + 2 * v + 2 * y1) * 2 - (2 * u + 2 * y0) * (2 * u + 2 * y0) ≠ 0 := by
    rw [h2A]; simpa [y0, y1] using hdetA
  have h2B : (2 + 6 * y1 - 2 * v) * 2 - (6 * y0 - 2 * u) * (6 * y0 - 2 * u) =
      (2 + 6 * y1 - 2 * v) * 2 - (6 * y0 - 2 * u) ^ 2 := by ring
  have hdetB' : (2 + 6 * y1 - 2 * v) * 2 - (6 * y0 - 2 * u) * (6 * y0 - 2 * u) ≠ 0 := by
    rw [h2B]; simpa [y0, y1] using hdetB
  rw [hsum_eq, hdiff_eq, mat2CLM_inverse hdetA', mat2CLM_inverse hdetB', h2A, h2B]
  set a11 := 2 + 2 * v + 2 * y1; set a12 := 2 * u + 2 * y0; set detA := a11 * 2 - a12 ^ 2
  set b11 := 2 + 6 * y1 - 2 * v; set b12 := 6 * y0 - 2 * u; set detB := b11 * 2 - b12 ^ 2
  have hz_eq :
      WithLp.toLp 2 ![u, v] -
        (2 : ℝ) • (mat2CLM (2 / detA) (-a12 / detA) (-a12 / detA) (a11 / detA))
          (counterexample2DMap (WithLp.toLp 2 ![u, v])) =
      WithLp.toLp 2 ![u - 2 * (2 * (u + 2 * u * v) - a12 * (v + u ^ 2)) / detA,
        v - 2 * (-a12 * (u + 2 * u * v) + a11 * (v + u ^ 2)) / detA] := by
    ext i; fin_cases i
    · simp only [counterexample2DMap, mat2CLM_apply, Fin.zero_eta,
        Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · simp only [counterexample2DMap, mat2CLM_apply, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  rw [hz_eq]
  ext i; fin_cases i
  · simp only [counterexample2DMap, mat2CLM_apply, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
    ring
  · simp only [counterexample2DMap, mat2CLM_apply, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
    ring

private lemma ce2d_y_bounds {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (hr : r ≤ 1 / 64) :
    let det0 := 1 + 2 * v - 4 * u ^ 2
    let y0 := 2 * u * (v - u ^ 2) / det0; let y1 := u ^ 2 * (1 - 2 * v) / det0
    1 / 2 ≤ det0 ∧ |y0| ≤ 8 * r ^ 2 ∧ |y1| ≤ 4 * r ^ 2 ∧
      |y0 - 2 * u * v| ≤ 16 * r ^ 3 ∧ |y1 - u ^ 2| ≤ 16 * r ^ 3 := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg u) hu; have hr1 : r ≤ 1 := le_trans hr (by norm_num)
  set det0 := 1 + 2 * v - 4 * u ^ 2
  have hdet0_ge : 1 / 2 ≤ det0 := by
    have hv1 : -(1 / 64) ≤ v := (abs_le.mp hv).1.trans' (by linarith)
    have hu2 : u ^ 2 ≤ (1 / 64) ^ 2 := by nlinarith only [hu, hr, abs_nonneg u, sq_abs u]
    dsimp only [det0]; linarith
  have hdet0_pos : 0 < det0 := by linarith
  have hdet0_ne : det0 ≠ 0 := hdet0_pos.ne'
  refine ⟨hdet0_ge, ?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hdet0_pos, div_le_iff₀ hdet0_pos,
      show 2 * u * (v - u ^ 2) = 2 * u * v - 2 * u ^ 3 by ring]
    have b1 : |2 * u * v| ≤ 2 * r ^ 2 := by
      simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 2 1 1 le_rfl
    have b2 : |2 * u ^ 3| ≤ 2 * r ^ 3 := by
      simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 3 3 0 le_rfl
    nlinarith only [abs_sub_le' (2 * u * v) (2 * u ^ 3), b1, b2, hdet0_ge, sq_nonneg r,
      pow_nonneg hr0 3, hr0, hr]
  · rw [abs_div, abs_of_pos hdet0_pos, div_le_iff₀ hdet0_pos,
      show u ^ 2 * (1 - 2 * v) = u ^ 2 - 2 * u ^ 2 * v by ring]
    have b1 : |u ^ 2| ≤ r ^ 2 := by
      simpa using term_abs_le_pos (c := 1) (by norm_num) hu hv hr1 2 2 0 le_rfl
    have b2 : |2 * u ^ 2 * v| ≤ 2 * r ^ 3 := by
      simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 3 2 1 le_rfl
    have hr3_le : 2 * r ^ 3 ≤ r ^ 2 := by nlinarith only [hr0, hr, sq_nonneg r]
    nlinarith only [abs_sub_le' (u ^ 2) (2 * u ^ 2 * v), b1, b2, hr3_le, hdet0_ge,
      sq_nonneg r, pow_nonneg hr0 3, hr0, hr]
  · have hid : 2 * u * (v - u ^ 2) / det0 - 2 * u * v =
        (-2 * u ^ 3 - 4 * u * v ^ 2 + 8 * u ^ 3 * v) / det0 := by
      field_simp [hdet0_ne]; dsimp only [det0]; ring
    rw [hid, abs_div, abs_of_pos hdet0_pos, div_le_iff₀ hdet0_pos]
    have b1 : |-2 * u ^ 3| ≤ 2 * r ^ 3 := by
      simpa using term_abs_le_neg (c := 2) (by norm_num) hu hv hr1 3 3 0 le_rfl
    have b2 : |-4 * u * v ^ 2| ≤ 4 * r ^ 3 := by
      simpa using term_abs_le_neg (c := 4) (by norm_num) hu hv hr1 3 1 2 le_rfl
    have b3 : |8 * u ^ 3 * v| ≤ 8 * r ^ 3 := by
      simpa using term_abs_le_pos (c := 8) (by norm_num) hu hv hr1 3 3 1 (by omega)
    have hdet0_78 : 7 / 8 ≤ det0 := by
      have hv1 : -(1 / 64) ≤ v := (abs_le.mp hv).1.trans' (by linarith)
      have hu2 : u ^ 2 ≤ (1 / 64) ^ 2 := by nlinarith only [hu, hr, abs_nonneg u, sq_abs u]
      dsimp only [det0]; linarith
    have hdet_mul : 16 * r ^ 3 * (7 / 8) ≤ 16 * r ^ 3 * det0 :=
      mul_le_mul_of_nonneg_left hdet0_78 (by positivity)
    have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr0 3
    calc |-2 * u ^ 3 - 4 * u * v ^ 2 + 8 * u ^ 3 * v|
        = |-2 * u ^ 3 + -4 * u * v ^ 2 + 8 * u ^ 3 * v| := by congr 1; ring
      _ ≤ |-2 * u ^ 3| + |-4 * u * v ^ 2| + |8 * u ^ 3 * v| :=
            abs_add3_le (-2 * u ^ 3) (-4 * u * v ^ 2) (8 * u ^ 3 * v)
      _ ≤ 16 * r ^ 3 * det0 := by linarith
  · have hid : u ^ 2 * (1 - 2 * v) / det0 - u ^ 2 = (-4 * u ^ 2 * v + 4 * u ^ 4) / det0 := by
      field_simp [hdet0_ne]; dsimp only [det0]; ring
    rw [hid, abs_div, abs_of_pos hdet0_pos, div_le_iff₀ hdet0_pos]
    have b1 : |-4 * u ^ 2 * v| ≤ 4 * r ^ 3 := by
      simpa using term_abs_le_neg (c := 4) (by norm_num) hu hv hr1 3 2 1 le_rfl
    have b2 : |4 * u ^ 4| ≤ 4 * r ^ 3 := by
      simpa using term_abs_le_pos (c := 4) (by norm_num) hu hv hr1 3 4 0 (by omega)
    nlinarith only [abs_add_le (-4 * u ^ 2 * v) (4 * u ^ 4), b1, b2, hdet0_ge, pow_nonneg hr0 3]

private lemma ce2d_z_bounds {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (hr : r ≤ 1 / 64) :
    let det0 := 1 + 2 * v - 4 * u ^ 2
    let y0 := 2 * u * (v - u ^ 2) / det0; let y1 := u ^ 2 * (1 - 2 * v) / det0
    let a11 := 2 + 2 * v + 2 * y1; let a12 := 2 * u + 2 * y0; let detA := a11 * 2 - a12 ^ 2
    let z0 := u - 2 * (2 * (u + 2 * u * v) - a12 * (v + u ^ 2)) / detA
    let z1 := v - 2 * (-a12 * (u + 2 * u * v) + a11 * (v + u ^ 2)) / detA
    2 ≤ detA ∧ |z0 - (u ^ 3 + 2 * u * v ^ 2)| ≤ 512 * r ^ 4 ∧
      |z1 - 2 * u ^ 2 * v| ≤ 512 * r ^ 4 ∧ |z0| ≤ 16 * r ^ 3 ∧ |z1| ≤ 16 * r ^ 3 := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg u) hu; have hr1 : r ≤ 1 := le_trans hr (by norm_num)
  obtain ⟨_, hy0_bd, hy1_bd, hry0, hry1⟩ := ce2d_y_bounds hu hv hr
  set y0 := 2 * u * (v - u ^ 2) / (1 + 2 * v - 4 * u ^ 2)
  set y1 := u ^ 2 * (1 - 2 * v) / (1 + 2 * v - 4 * u ^ 2)
  set a11 := 2 + 2 * v + 2 * y1; set a12 := 2 * u + 2 * y0; set detA := a11 * 2 - a12 ^ 2
  have hdetA_ge : 2 ≤ detA := by
    have ha12_bd : |a12| ≤ 4 * r := by
      have h1 := abs_add_le (2 * u) (2 * y0)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      nlinarith only [h1, hu, hy0_bd, hr0, hr]
    have hv1 : -(1 / 64) ≤ v := (abs_le.mp hv).1.trans' (by linarith)
    have hy1_1 : -(4 * r ^ 2) ≤ y1 := (abs_le.mp hy1_bd).1
    have ha12_sq : a12 ^ 2 ≤ (4 * r) ^ 2 := by
      nlinarith only [ha12_bd, abs_nonneg a12, sq_abs a12, hr0]
    dsimp only [detA, a11]; nlinarith only [hv1, hy1_1, ha12_sq, hr0, hr]
  have hdetA_pos : 0 < detA := by linarith
  have hdetA_ne : detA ≠ 0 := hdetA_pos.ne'
  have hdetA_rem : |detA - (4 + 4 * v)| ≤ 132 * r ^ 3 := by
    have hid : detA - (4 + 4 * v) = 4 * (y1 - u ^ 2) - 8 * u * y0 - 4 * y0 ^ 2 := by
      dsimp only [detA, a11, a12]; ring
    have m1 : |4 * (y1 - u ^ 2)| ≤ 64 * r ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have m2 : |8 * u * y0| ≤ 64 * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      nlinarith only [hu, hy0_bd, abs_nonneg u, abs_nonneg y0, hr0, hr]
    have m3 : |4 * y0 ^ 2| ≤ 4 * r ^ 3 := by
      have hy0_sq : |y0| ^ 2 ≤ (8 * r ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg y0) hy0_bd 2
      rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith only [hy0_sq, hr0, hr, pow_nonneg hr0 3]
    calc |detA - (4 + 4 * v)|
        = |4 * (y1 - u ^ 2) + -(8 * u * y0) + -(4 * y0 ^ 2)| := by congr 1
      _ ≤ |4 * (y1 - u ^ 2)| + |-(8 * u * y0)| + |-(4 * y0 ^ 2)| :=
            abs_add3_le (4 * (y1 - u ^ 2)) (-(8 * u * y0)) (-(4 * y0 ^ 2))
      _ ≤ 132 * r ^ 3 := by rw [abs_neg, abs_neg]; linarith only [m1, m2, m3]
  set z0 := u - 2 * (2 * (u + 2 * u * v) - a12 * (v + u ^ 2)) / detA
  set z1 := v - 2 * (-a12 * (u + 2 * u * v) + a11 * (v + u ^ 2)) / detA
  have hvu2 : |v + u ^ 2| ≤ 2 * r := by
    have m20 : |u ^ 2| ≤ r ^ 2 := by
      simpa using term_abs_le_pos (c := 1) (by norm_num) hu hv hr1 2 2 0 (by omega)
    nlinarith only [abs_add_le v (u ^ 2), hv, m20, hr0, hr]
  have hrz0 : |z0 - (u ^ 3 + 2 * u * v ^ 2)| ≤ 512 * r ^ 4 := by
    have hid : z0 - (u ^ 3 + 2 * u * v ^ 2) =
        ((detA - (4 + 4 * v)) * (u - u ^ 3 - 2 * u * v ^ 2) +
          4 * (y0 - 2 * u * v) * (v + u ^ 2) + (-8 * u * v ^ 3 + 4 * u ^ 3 * v)) / detA := by
      dsimp only [z0]; field_simp [hdetA_ne]; dsimp only [detA, a11, a12]; ring
    rw [hid, abs_div, abs_of_pos hdetA_pos, div_le_iff₀ hdetA_pos]
    have ha : |u - u ^ 3 - 2 * u * v ^ 2| ≤ 2 * r := by
      have m30 : |-u ^ 3| ≤ r ^ 2 := by
        simpa using term_abs_le_neg (c := 1) (by norm_num) hu hv hr1 2 3 0 (by omega)
      have m12 : |-2 * u * v ^ 2| ≤ 2 * r ^ 2 := by
        simpa using term_abs_le_neg (c := 2) (by norm_num) hu hv hr1 2 1 2 (by omega)
      have t := abs_add3_le u (-u ^ 3) (-2 * u * v ^ 2)
      rw [show u + -u ^ 3 + -2 * u * v ^ 2 = u - u ^ 3 - 2 * u * v ^ 2 by ring] at t
      nlinarith only [t, hu, m30, m12, hr0, hr]
    have m1 : |(detA - (4 + 4 * v)) * (u - u ^ 3 - 2 * u * v ^ 2)| ≤ 264 * r ^ 4 := by
      rw [abs_mul]
      nlinarith only [hdetA_rem, ha, abs_nonneg (detA - (4 + 4 * v)),
        abs_nonneg (u - u ^ 3 - 2 * u * v ^ 2), hr0]
    have m2 : |4 * (y0 - 2 * u * v) * (v + u ^ 2)| ≤ 128 * r ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith only [hry0, hvu2, abs_nonneg (y0 - 2 * u * v), abs_nonneg (v + u ^ 2), hr0]
    have m3 : |-8 * u * v ^ 3 + 4 * u ^ 3 * v| ≤ 16 * r ^ 4 := by
      have b1 : |-8 * u * v ^ 3| ≤ 8 * r ^ 4 := by
        simpa using term_abs_le_neg (c := 8) (by norm_num) hu hv hr1 4 1 3 le_rfl
      have b2 : |4 * u ^ 3 * v| ≤ 4 * r ^ 4 := by
        simpa using term_abs_le_pos (c := 4) (by norm_num) hu hv hr1 4 3 1 le_rfl
      linarith only [abs_add_le (-8 * u * v ^ 3) (4 * u ^ 3 * v), b1, b2, pow_nonneg hr0 4]
    have t := abs_add3_le ((detA - (4 + 4 * v)) * (u - u ^ 3 - 2 * u * v ^ 2))
      (4 * (y0 - 2 * u * v) * (v + u ^ 2)) (-8 * u * v ^ 3 + 4 * u ^ 3 * v)
    nlinarith only [t, m1, m2, m3, hdetA_ge, pow_nonneg hr0 4]
  have hrz1 : |z1 - 2 * u ^ 2 * v| ≤ 512 * r ^ 4 := by
    have hid : z1 - 2 * u ^ 2 * v =
        ((detA - (4 + 4 * v)) * (v - 2 * u ^ 2 * v) +
          4 * (y0 - 2 * u * v) * (u + 2 * u * v) -
          4 * (y1 - u ^ 2) * (v + u ^ 2) + (8 * u ^ 2 * v ^ 2 - 4 * u ^ 4)) / detA := by
      dsimp only [z1]; field_simp [hdetA_ne]; dsimp only [detA, a11, a12]; ring
    rw [hid, abs_div, abs_of_pos hdetA_pos, div_le_iff₀ hdetA_pos]
    have ha : |v - 2 * u ^ 2 * v| ≤ 2 * r := by
      have b1 : |2 * u ^ 2 * v| ≤ 2 * r ^ 2 := by
        simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 2 2 1 (by omega)
      nlinarith only [abs_sub_le' v (2 * u ^ 2 * v), hv, b1, hr0, hr]
    have hb : |u + 2 * u * v| ≤ 2 * r := by
      have b1 : |2 * u * v| ≤ 2 * r ^ 2 := by
        simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 2 1 1 (by omega)
      nlinarith only [abs_add_le u (2 * u * v), hu, b1, hr0, hr]
    have m1 : |(detA - (4 + 4 * v)) * (v - 2 * u ^ 2 * v)| ≤ 264 * r ^ 4 := by
      rw [abs_mul]
      nlinarith only [hdetA_rem, ha, abs_nonneg (detA - (4 + 4 * v)),
        abs_nonneg (v - 2 * u ^ 2 * v), hr0]
    have m2 : |4 * (y0 - 2 * u * v) * (u + 2 * u * v)| ≤ 128 * r ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith only [hry0, hb, abs_nonneg (y0 - 2 * u * v), abs_nonneg (u + 2 * u * v), hr0]
    have m3 : |4 * (y1 - u ^ 2) * (v + u ^ 2)| ≤ 128 * r ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith only [hry1, hvu2, abs_nonneg (y1 - u ^ 2), abs_nonneg (v + u ^ 2), hr0]
    have m4 : |8 * u ^ 2 * v ^ 2 - 4 * u ^ 4| ≤ 16 * r ^ 4 := by
      have b1 : |8 * u ^ 2 * v ^ 2| ≤ 8 * r ^ 4 := by
        simpa using term_abs_le_pos (c := 8) (by norm_num) hu hv hr1 4 2 2 le_rfl
      have b2 : |4 * u ^ 4| ≤ 4 * r ^ 4 := by
        simpa using term_abs_le_pos (c := 4) (by norm_num) hu hv hr1 4 4 0 le_rfl
      linarith only [abs_sub_le' (8 * u ^ 2 * v ^ 2) (4 * u ^ 4), b1, b2, pow_nonneg hr0 4]
    have t := abs_add4_le ((detA - (4 + 4 * v)) * (v - 2 * u ^ 2 * v))
      (4 * (y0 - 2 * u * v) * (u + 2 * u * v)) (-4 * (y1 - u ^ 2) * (v + u ^ 2))
      (8 * u ^ 2 * v ^ 2 - 4 * u ^ 4)
    rw [show (-4 : ℝ) * (y1 - u ^ 2) * (v + u ^ 2) = -(4 * (y1 - u ^ 2) * (v + u ^ 2)) by ring,
      abs_neg, ← sub_eq_add_neg] at t
    nlinarith only [t, m1, m2, m3, m4, hdetA_ge, pow_nonneg hr0 4]
  have hz0_bd : |z0| ≤ 16 * r ^ 3 := by
    have t1 := abs_add_le (z0 - (u ^ 3 + 2 * u * v ^ 2)) (u ^ 3 + 2 * u * v ^ 2)
    have m30 : |u ^ 3| ≤ r ^ 3 := by
      simpa using term_abs_le_pos (c := 1) (by norm_num) hu hv hr1 3 3 0 le_rfl
    have m12 : |2 * u * v ^ 2| ≤ 2 * r ^ 3 := by
      simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 3 1 2 le_rfl
    rw [show z0 - (u ^ 3 + 2 * u * v ^ 2) + (u ^ 3 + 2 * u * v ^ 2) = z0 by ring] at t1
    nlinarith only [t1, abs_add_le (u ^ 3) (2 * u * v ^ 2), m30, m12, hrz0,
      pow_nonneg hr0 3, pow_nonneg hr0 4, hr0, hr]
  have hz1_bd : |z1| ≤ 16 * r ^ 3 := by
    have t1 := abs_add_le (z1 - 2 * u ^ 2 * v) (2 * u ^ 2 * v)
    have m21 : |2 * u ^ 2 * v| ≤ 2 * r ^ 3 := by
      simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 3 2 1 le_rfl
    rw [show z1 - 2 * u ^ 2 * v + 2 * u ^ 2 * v = z1 by ring] at t1
    nlinarith only [t1, m21, hrz1, pow_nonneg hr0 3, pow_nonneg hr0 4, hr0, hr]
  exact ⟨hdetA_ge, hrz0, hrz1, hz0_bd, hz1_bd⟩

private lemma ce2d_detB_bounds {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (hr : r ≤ 1 / 64) :
    let det0 := 1 + 2 * v - 4 * u ^ 2
    let y0 := 2 * u * (v - u ^ 2) / det0; let y1 := u ^ 2 * (1 - 2 * v) / det0
    let b11 := 2 + 6 * y1 - 2 * v; let b12 := 6 * y0 - 2 * u; let detB := b11 * 2 - b12 ^ 2
    2 ≤ detB ∧ |detB - (4 - 4 * v + 8 * u ^ 2)| ≤ 512 * r ^ 3 ∧ 1 ≤ det0 * detB ∧ |det0| ≤ 2 := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg u) hu; have hr1 : r ≤ 1 := le_trans hr (by norm_num)
  obtain ⟨hdet0_ge, hy0_bd, hy1_bd, hry0, hry1⟩ := ce2d_y_bounds hu hv hr
  set det0 := 1 + 2 * v - 4 * u ^ 2
  set y0 := 2 * u * (v - u ^ 2) / det0; set y1 := u ^ 2 * (1 - 2 * v) / det0
  set b11 := 2 + 6 * y1 - 2 * v; set b12 := 6 * y0 - 2 * u; set detB := b11 * 2 - b12 ^ 2
  have hv2 : v ≤ 1 / 64 := (abs_le.mp hv).2.trans (by linarith)
  have hdetB_ge : 2 ≤ detB := by
    have hb12_bd : |b12| ≤ 4 * r := by
      have := abs_sub_le' (6 * y0) (2 * u)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      nlinarith only [this, hu, hy0_bd, hr0, hr]
    have hy1_1 : -(4 * r ^ 2) ≤ y1 := (abs_le.mp hy1_bd).1
    have hb12_sq : b12 ^ 2 ≤ (4 * r) ^ 2 := by
      nlinarith only [hb12_bd, abs_nonneg b12, sq_abs b12, hr0]
    dsimp only [detB, b11]; nlinarith only [hv2, hy1_1, hb12_sq, hr0, hr]
  have hdetB_rem : |detB - (4 - 4 * v + 8 * u ^ 2)| ≤ 512 * r ^ 3 := by
    have hid : detB - (4 - 4 * v + 8 * u ^ 2) =
        12 * (y1 - u ^ 2) - 36 * y0 ^ 2 + 24 * u * (y0 - 2 * u * v) + 48 * u ^ 2 * v := by
      dsimp only [detB, b11, b12]; ring
    rw [hid]
    have hy1_12 : |12 * (y1 - u ^ 2)| ≤ 192 * r ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]; linarith only [hry1]
    have hy0_sq : |-36 * y0 ^ 2| ≤ 36 * r ^ 3 := by
      have h2304 : 2304 * r ≤ 36 := by nlinarith only [hr0, hr]
      calc |-36 * y0 ^ 2| = 36 * |y0| ^ 2 := by
            rw [abs_mul, abs_of_neg (by norm_num : (-36 : ℝ) < 0), abs_pow]; norm_num
        _ ≤ 36 * (8 * r ^ 2) ^ 2 := by gcongr
        _ = r ^ 3 * (2304 * r) := by ring
        _ ≤ r ^ 3 * 36 := by gcongr
        _ = 36 * r ^ 3 := by ring
    have huy0 : |24 * u * (y0 - 2 * u * v)| ≤ 16 * r ^ 3 := by
      have h384 : 384 * r ≤ 16 := by nlinarith only [hr0, hr]
      calc |24 * u * (y0 - 2 * u * v)| = 24 * |u| * |y0 - 2 * u * v| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
        _ ≤ 24 * r * (16 * r ^ 3) := by gcongr
        _ = r ^ 3 * (384 * r) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have m48 : |48 * u ^ 2 * v| ≤ 48 * r ^ 3 := by
      simpa using term_abs_le_pos (c := 48) (by norm_num) hu hv hr1 3 2 1 le_rfl
    have t := abs_add4_le (12 * (y1 - u ^ 2)) (-36 * y0 ^ 2) (24 * u * (y0 - 2 * u * v))
      (48 * u ^ 2 * v)
    calc _ = |12 * (y1 - u ^ 2) + -36 * y0 ^ 2 + 24 * u * (y0 - 2 * u * v) + 48 * u ^ 2 * v| := by
          congr 1; ring
      _ ≤ |12 * (y1 - u ^ 2)| + |-36 * y0 ^ 2| + |24 * u * (y0 - 2 * u * v)| +
            |48 * u ^ 2 * v| := t
      _ ≤ 512 * r ^ 3 := by linarith only [hy1_12, hy0_sq, huy0, m48, pow_nonneg hr0 3]
  have hdenQ_ge : 1 ≤ det0 * detB := by nlinarith only [hdet0_ge, hdetB_ge]
  have hdet0_le : |det0| ≤ 2 := by rw [abs_of_pos (by linarith)]; nlinarith only [hv2, sq_nonneg u]
  exact ⟨hdetB_ge, hdetB_rem, hdenQ_ge, hdet0_le⟩

private lemma ce2d_q_den_pos {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (hr : r ≤ 1 / 64) :
    let det0 := 1 + 2 * v - 4 * u ^ 2
    let y0 := 2 * u * (v - u ^ 2) / det0; let y1 := u ^ 2 * (1 - 2 * v) / det0
    let b11 := 2 + 6 * y1 - 2 * v; let b12 := 6 * y0 - 2 * u
    0 < det0 * (b11 * 2 - b12 ^ 2) := by
  obtain ⟨_, _, hdenQ_ge, _⟩ := ce2d_detB_bounds hu hv hr
  dsimp only at hdenQ_ge ⊢; linarith

private lemma ce2d_q11_rem {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (hr : r ≤ 1 / 64) :
    let det0 := 1 + 2 * v - 4 * u ^ 2
    let y0 := 2 * u * (v - u ^ 2) / det0; let y1 := u ^ 2 * (1 - 2 * v) / det0
    let a11 := 2 + 2 * v + 2 * y1; let a12 := 2 * u + 2 * y0
    let b11 := 2 + 6 * y1 - 2 * v; let b12 := 6 * y0 - 2 * u; let denQ := det0 * (b11 * 2 - b12 ^ 2)
    |(2 * (a11 - 2 * u * a12) - b12 * (a12 - 4 * u)) / denQ - 1 - 2 * v ^ 2| ≤ 4096 * r ^ 3 := by
  intro det0 y0 y1 a11 a12 b11 b12 denQ
  have hr0 : 0 ≤ r := le_trans (abs_nonneg u) hu; have hr1 : r ≤ 1 := le_trans hr (by norm_num)
  obtain ⟨_, hy0_bd, _, hry0, hry1⟩ := ce2d_y_bounds hu hv hr
  obtain ⟨_, hdetB_rem, hdenQ_ge, hdet0_le⟩ := ce2d_detB_bounds hu hv hr
  have hdenQ_pos : 0 < denQ := ce2d_q_den_pos hu hv hr
  let detB := b11 * 2 - b12 ^ 2; let rB := detB - (4 - 4 * v + 8 * u ^ 2)
  let ry0 := y0 - 2 * u * v; let ry1 := y1 - u ^ 2
  have hid : (2 * (a11 - 2 * u * a12) - b12 * (a12 - 4 * u)) / denQ - 1 - 2 * v ^ 2 =
      ((-rB * det0 * (1 + 2 * v ^ 2) + 4 * ry1 - 4 * (2 * u + y0) * ry0 -
        6 * ry0 * (2 * y0 - 2 * u) + (4 * u * ry0 - 16 * u * v * ry0 + 4 * ry0 ^ 2)) +
        (-8 * v ^ 3 + 16 * v ^ 4 - 16 * u ^ 2 * v - 32 * u ^ 2 * v ^ 2 -
          64 * u ^ 2 * v ^ 3 + 32 * u ^ 4 + 64 * u ^ 4 * v ^ 2)) / denQ := by
    rw [sub_sub, div_sub' hdenQ_pos.ne', div_eq_div_iff hdenQ_pos.ne' hdenQ_pos.ne']; congr 1
    simp only [denQ, rB, detB, a11, a12, b11, b12, ry0, ry1, y0, y1, det0]
    field_simp [show (1 + 2 * v - 4 * u ^ 2) ≠ 0 by linarith]; ring
  rw [hid, abs_div, abs_of_pos hdenQ_pos, div_le_iff₀ hdenQ_pos]
  have h12v : |1 + 2 * v ^ 2| ≤ 2 := by
    have h2v : |2 * v ^ 2| ≤ 2 * r ^ 2 := by
      simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 2 0 2 le_rfl
    have t := abs_add_le (1 : ℝ) (2 * v ^ 2); rw [abs_one] at t
    nlinarith only [t, h2v, sq_nonneg r, hr0, hr]
  have h2uy0 : |2 * u + y0| ≤ 4 * r := by
    have h1 := abs_add_le (2 * u) y0; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    nlinarith only [h1, hu, hy0_bd, hr0, hr]
  have h2y0u : |2 * y0 - 2 * u| ≤ 4 * r := by
    have h1 := abs_sub_le' (2 * y0) (2 * u)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    nlinarith only [h1, hu, hy0_bd, hr0, hr]
  have htail : |-8 * v ^ 3 + 16 * v ^ 4 - 16 * u ^ 2 * v - 32 * u ^ 2 * v ^ 2 -
      64 * u ^ 2 * v ^ 3 + 32 * u ^ 4 + 64 * u ^ 4 * v ^ 2| ≤ 256 * r ^ 3 := by
    have p1 := (by simpa using term_abs_le_neg (c := 8) (by norm_num) hu hv hr1 3 0 3 le_rfl :
      |-8 * v ^ 3| ≤ 8 * r ^ 3)
    have p2 := (by simpa using term_abs_le_pos (c := 16) (by norm_num) hu hv hr1 3 0 4 (by omega) :
      |16 * v ^ 4| ≤ 16 * r ^ 3)
    have p3 := (by simpa using term_abs_le_neg (c := 16) (by norm_num) hu hv hr1 3 2 1 le_rfl :
      |-16 * u ^ 2 * v| ≤ 16 * r ^ 3)
    have p4 := (by simpa using term_abs_le_neg (c := 32) (by norm_num) hu hv hr1 3 2 2 (by omega) :
      |-32 * u ^ 2 * v ^ 2| ≤ 32 * r ^ 3)
    have p5 := (by simpa using term_abs_le_neg (c := 64) (by norm_num) hu hv hr1 3 2 3 (by omega) :
      |-64 * u ^ 2 * v ^ 3| ≤ 64 * r ^ 3)
    have p6 := (by simpa using term_abs_le_pos (c := 32) (by norm_num) hu hv hr1 3 4 0 (by omega) :
      |32 * u ^ 4| ≤ 32 * r ^ 3)
    have p7 := (by simpa using term_abs_le_pos (c := 64) (by norm_num) hu hv hr1 3 4 2 (by omega) :
      |64 * u ^ 4 * v ^ 2| ≤ 64 * r ^ 3)
    calc _ = |-8 * v ^ 3 + 16 * v ^ 4 + -16 * u ^ 2 * v + -32 * u ^ 2 * v ^ 2 +
            -64 * u ^ 2 * v ^ 3 + 32 * u ^ 4 + 64 * u ^ 4 * v ^ 2| := by congr 1; ring
      _ ≤ |-8 * v ^ 3| + |16 * v ^ 4| + |-16 * u ^ 2 * v| + |-32 * u ^ 2 * v ^ 2| +
            |-64 * u ^ 2 * v ^ 3| + |32 * u ^ 4| + |64 * u ^ 4 * v ^ 2| :=
          abs_add7_le _ _ _ _ _ _ _
      _ ≤ 256 * r ^ 3 := by linarith only [p1, p2, p3, p4, p5, p6, p7, pow_nonneg hr0 3]
  have m1 : |-rB * det0 * (1 + 2 * v ^ 2)| ≤ 2048 * r ^ 3 := by
    rw [abs_mul, abs_mul, abs_neg]
    calc |rB| * |det0| * |1 + 2 * v ^ 2| ≤ (512 * r ^ 3) * 2 * 2 := by gcongr
      _ = 2048 * r ^ 3 := by ring
  have m2 : |4 * ry1| ≤ 64 * r ^ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hry1]
  have m3 : |4 * (2 * u + y0) * ry0| ≤ 64 * r ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith only [h2uy0, hry0, abs_nonneg (2 * u + y0), abs_nonneg ry0, hr0, hr]
  have m4 : |6 * ry0 * (2 * y0 - 2 * u)| ≤ 64 * r ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    nlinarith only [hry0, h2y0u, abs_nonneg ry0, abs_nonneg (2 * y0 - 2 * u), hr0, hr]
  have m5 : |4 * u * ry0 - 16 * u * v * ry0 + 4 * ry0 ^ 2| ≤ 48 * r ^ 3 := by
    have q1 : |4 * u * ry0| ≤ 16 * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith only [hu, hry0, abs_nonneg u, abs_nonneg ry0, hr0, hr]
    have q2 : |-16 * u * v * ry0| ≤ 16 * r ^ 3 := by
      have huv : |-16 * u * v| ≤ 16 * r ^ 2 := by
        simpa using term_abs_le_neg (c := 16) (by norm_num) hu hv hr1 2 1 1 le_rfl
      have hr2_le : 256 * r ^ 2 ≤ 16 := by nlinarith only [hr0, hr]
      calc |-16 * u * v * ry0| = |-16 * u * v| * |ry0| := abs_mul _ _
        _ ≤ (16 * r ^ 2) * (16 * r ^ 3) := by gcongr
        _ = r ^ 3 * (256 * r ^ 2) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have q3 : |4 * ry0 ^ 2| ≤ 16 * r ^ 3 := by
      have hr2_le : 1024 * r ^ 2 ≤ 16 := by nlinarith only [hr0, hr]
      have hr3_le : 1024 * r ^ 3 ≤ 16 := by nlinarith only [hr0, hr, hr2_le]
      calc |4 * ry0 ^ 2| = 4 * |ry0| ^ 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
        _ ≤ 4 * (16 * r ^ 3) ^ 2 := by gcongr
        _ = r ^ 3 * (1024 * r ^ 3) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    calc _ = |4 * u * ry0 + -16 * u * v * ry0 + 4 * ry0 ^ 2| := by congr 1; ring
      _ ≤ |4 * u * ry0| + |-16 * u * v * ry0| + |4 * ry0 ^ 2| := abs_add3_le _ _ _
      _ ≤ 48 * r ^ 3 := by linarith only [q1, q2, q3]
  have t1 := abs_add5_le (-rB * det0 * (1 + 2 * v ^ 2)) (4 * ry1) (-(4 * (2 * u + y0) * ry0))
    (-(6 * ry0 * (2 * y0 - 2 * u))) (4 * u * ry0 - 16 * u * v * ry0 + 4 * ry0 ^ 2)
  have t := (abs_add_le _ (-8 * v ^ 3 + 16 * v ^ 4 - 16 * u ^ 2 * v - 32 * u ^ 2 * v ^ 2 -
    64 * u ^ 2 * v ^ 3 + 32 * u ^ 4 + 64 * u ^ 4 * v ^ 2)).trans (add_le_add t1 htail)
  simp only [← sub_eq_add_neg, abs_neg] at t
  dsimp only [denQ, detB] at hdenQ_ge ⊢
  have hden_mul : 4096 * r ^ 3 * 1 ≤ 4096 * r ^ 3 * (det0 * (b11 * 2 - b12 ^ 2)) :=
    mul_le_mul_of_nonneg_left hdenQ_ge (by positivity)
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr0 3
  linarith

private lemma ce2d_q12_q21_tail {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (hr : r ≤ 1 / 64) :
    |-24 * u * v ^ 2 - 16 * u * v ^ 3 - 16 * u ^ 3 + 16 * u ^ 3 * v +
      160 * u ^ 3 * v ^ 2 - 64 * u ^ 5 * v| ≤ 296 * r ^ 3 := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg u) hu; have hr1 : r ≤ 1 := le_trans hr (by norm_num)
  have p1 := (by simpa using term_abs_le_neg (c := 24) (by norm_num) hu hv hr1 3 1 2 le_rfl :
    |-24 * u * v ^ 2| ≤ 24 * r ^ 3)
  have p2 := (by simpa using term_abs_le_neg (c := 16) (by norm_num) hu hv hr1 3 1 3 (by omega) :
    |-16 * u * v ^ 3| ≤ 16 * r ^ 3)
  have p3 := (by simpa using term_abs_le_neg (c := 16) (by norm_num) hu hv hr1 3 3 0 le_rfl :
    |-16 * u ^ 3| ≤ 16 * r ^ 3)
  have p4 := (by simpa using term_abs_le_pos (c := 16) (by norm_num) hu hv hr1 3 3 1 (by omega) :
    |16 * u ^ 3 * v| ≤ 16 * r ^ 3)
  have p5 := (by simpa using term_abs_le_pos (c := 160) (by norm_num) hu hv hr1 3 3 2 (by omega) :
    |160 * u ^ 3 * v ^ 2| ≤ 160 * r ^ 3)
  have p6 := (by simpa using term_abs_le_neg (c := 64) (by norm_num) hu hv hr1 3 5 1 (by omega) :
    |-64 * u ^ 5 * v| ≤ 64 * r ^ 3)
  calc _ = |-24 * u * v ^ 2 + -16 * u * v ^ 3 + -16 * u ^ 3 + 16 * u ^ 3 * v +
          160 * u ^ 3 * v ^ 2 + -64 * u ^ 5 * v| := by congr 1; ring
    _ ≤ |-24 * u * v ^ 2| + |-16 * u * v ^ 3| + |-16 * u ^ 3| + |16 * u ^ 3 * v| +
          |160 * u ^ 3 * v ^ 2| + |-64 * u ^ 5 * v| := abs_add6_le _ _ _ _ _ _
    _ ≤ 296 * r ^ 3 := by linarith only [p1, p2, p3, p4, p5, p6]

private lemma ce2d_q12_rem {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (hr : r ≤ 1 / 64) :
    let det0 := 1 + 2 * v - 4 * u ^ 2
    let y0 := 2 * u * (v - u ^ 2) / det0; let y1 := u ^ 2 * (1 - 2 * v) / det0
    let a11 := 2 + 2 * v + 2 * y1; let a12 := 2 * u + 2 * y0
    let b11 := 2 + 6 * y1 - 2 * v; let b12 := 6 * y0 - 2 * u; let denQ := det0 * (b11 * 2 - b12 ^ 2)
    |(2 * (-2 * u * a11 + (1 + 2 * v) * a12) - b12 * (-2 * u * a12 + 2 * (1 + 2 * v))) / denQ +
      2 * u * v| ≤ 1024 * r ^ 3 := by
  intro det0 y0 y1 a11 a12 b11 b12 denQ
  have hr0 : 0 ≤ r := le_trans (abs_nonneg u) hu; have hr1 : r ≤ 1 := le_trans hr (by norm_num)
  obtain ⟨_, _, _, hry0, hry1⟩ := ce2d_y_bounds hu hv hr
  obtain ⟨_, hdetB_rem, hdenQ_ge, _⟩ := ce2d_detB_bounds hu hv hr
  have hdenQ_pos : 0 < denQ := ce2d_q_den_pos hu hv hr
  let detB := b11 * 2 - b12 ^ 2; let rB := detB - (4 - 4 * v + 8 * u ^ 2)
  let ry0 := y0 - 2 * u * v; let ry1 := y1 - u ^ 2
  have hid : (2 * (-2 * u * a11 + (1 + 2 * v) * a12) -
      b12 * (-2 * u * a12 + 2 * (1 + 2 * v))) / denQ + 2 * u * v =
      ((-8 * ry0 - 16 * v * ry0 - 8 * u * ry1 + 24 * u * ry0 ^ 2 + 2 * u * v * rB +
          4 * u * v ^ 2 * rB + 16 * u ^ 2 * ry0 + 96 * u ^ 2 * v * ry0 - 8 * u ^ 3 * v * rB) +
        (-24 * u * v ^ 2 - 16 * u * v ^ 3 - 16 * u ^ 3 + 16 * u ^ 3 * v + 160 * u ^ 3 * v ^ 2 -
          64 * u ^ 5 * v)) / denQ := by
    rw [div_add' _ _ _ hdenQ_pos.ne', div_eq_div_iff hdenQ_pos.ne' hdenQ_pos.ne']; congr 1
    simp only [denQ, rB, detB, a11, a12, b11, b12, ry0, ry1, y0, y1, det0]
    field_simp [show (1 + 2 * v - 4 * u ^ 2) ≠ 0 by linarith]; ring
  rw [hid, abs_div, abs_of_pos hdenQ_pos, div_le_iff₀ hdenQ_pos]
  have hrem : |-8 * ry0 - 16 * v * ry0 - 8 * u * ry1 + 24 * u * ry0 ^ 2 + 2 * u * v * rB +
      4 * u * v ^ 2 * rB + 16 * u ^ 2 * ry0 + 96 * u ^ 2 * v * ry0 - 8 * u ^ 3 * v * rB| ≤
      248 * r ^ 3 := by
    have hr2_le : 1024 * r ^ 2 ≤ 16 := by nlinarith only [hr0, hr]
    have hr3_le : 4096 * r ^ 3 ≤ 16 := by nlinarith only [hr0, hr, hr2_le]
    have hr3_1536 : 1536 * r ^ 3 ≤ 16 := by linarith only [hr3_le, pow_nonneg hr0 3]
    have hr2_256 : 256 * r ^ 2 ≤ 16 := by linarith only [hr2_le, sq_nonneg r]
    have h1 : |-8 * ry0| ≤ 128 * r ^ 3 := by
      rw [abs_mul, abs_of_neg (by norm_num : (-8 : ℝ) < 0)]; linarith only [hry0]
    have h2 : |-16 * v * ry0| ≤ 16 * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      nlinarith only [hv, hry0, abs_nonneg v, abs_nonneg ry0, hr0, hr]
    have h3 : |-8 * u * ry1| ≤ 8 * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      nlinarith only [hu, hry1, abs_nonneg u, abs_nonneg ry1, hr0, hr]
    have h4 : |24 * u * ry0 ^ 2| ≤ 16 * r ^ 3 := by
      calc |24 * u * ry0 ^ 2| = 24 * |u| * |ry0| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_pow]
        _ ≤ 24 * r * (16 * r ^ 3) ^ 2 := by gcongr
        _ ≤ 16 * r ^ 3 := by nlinarith only [hr0, hr, hr2_256, hr3_1536, pow_nonneg hr0 3]
    have h5 : |2 * u * v * rB| ≤ 16 * r ^ 3 := by
      have huv : |2 * u * v| ≤ 2 * r ^ 2 := by
        simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 2 1 1 le_rfl
      calc |2 * u * v * rB| = |2 * u * v| * |rB| := abs_mul _ _
        _ ≤ (2 * r ^ 2) * (512 * r ^ 3) := by gcongr
        _ = r ^ 3 * (1024 * r ^ 2) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have h6 : |4 * u * v ^ 2 * rB| ≤ 16 * r ^ 3 := by
      have huv2 : |4 * u * v ^ 2| ≤ 4 * r ^ 3 := by
        simpa using term_abs_le_pos (c := 4) (by norm_num) hu hv hr1 3 1 2 le_rfl
      calc |4 * u * v ^ 2 * rB| = |4 * u * v ^ 2| * |rB| := abs_mul _ _
        _ ≤ (4 * r ^ 3) * (512 * r ^ 3) := by gcongr
        _ ≤ r ^ 3 * (4096 * r ^ 3) := by nlinarith only [pow_nonneg hr0 3]
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have h7 : |16 * u ^ 2 * ry0| ≤ 16 * r ^ 3 := by
      have hu2 : |16 * u ^ 2| ≤ 16 * r ^ 2 := by
        simpa using term_abs_le_pos (c := 16) (by norm_num) hu hv hr1 2 2 0 le_rfl
      calc |16 * u ^ 2 * ry0| = |16 * u ^ 2| * |ry0| := abs_mul _ _
        _ ≤ (16 * r ^ 2) * (16 * r ^ 3) := by gcongr
        _ = r ^ 3 * (256 * r ^ 2) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have h8 : |96 * u ^ 2 * v * ry0| ≤ 16 * r ^ 3 := by
      have hu2v : |96 * u ^ 2 * v| ≤ 96 * r ^ 3 := by
        simpa using term_abs_le_pos (c := 96) (by norm_num) hu hv hr1 3 2 1 le_rfl
      calc |96 * u ^ 2 * v * ry0| = |96 * u ^ 2 * v| * |ry0| := abs_mul _ _
        _ ≤ (96 * r ^ 3) * (16 * r ^ 3) := by gcongr
        _ = r ^ 3 * (1536 * r ^ 3) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have h9 : |-8 * u ^ 3 * v * rB| ≤ 16 * r ^ 3 := by
      have hu3v : |-8 * u ^ 3 * v| ≤ 8 * r ^ 3 := by
        simpa using term_abs_le_neg (c := 8) (by norm_num) hu hv hr1 3 3 1 (by omega)
      calc |-8 * u ^ 3 * v * rB| = |-8 * u ^ 3 * v| * |rB| := abs_mul _ _
        _ ≤ (8 * r ^ 3) * (512 * r ^ 3) := by gcongr
        _ = r ^ 3 * (4096 * r ^ 3) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have t1 := abs_add5_le (-8 * ry0) (-16 * v * ry0) (-8 * u * ry1) (24 * u * ry0 ^ 2)
      (2 * u * v * rB)
    have t2 := abs_add4_le (4 * u * v ^ 2 * rB) (16 * u ^ 2 * ry0) (96 * u ^ 2 * v * ry0)
      (-8 * u ^ 3 * v * rB)
    have t := (abs_add_le
      (-8 * ry0 + -16 * v * ry0 + -8 * u * ry1 + 24 * u * ry0 ^ 2 + 2 * u * v * rB)
      (4 * u * v ^ 2 * rB + 16 * u ^ 2 * ry0 + 96 * u ^ 2 * v * ry0 +
        -8 * u ^ 3 * v * rB)).trans (add_le_add t1 t2)
    calc _ = |(-8 * ry0 + -16 * v * ry0 + -8 * u * ry1 + 24 * u * ry0 ^ 2 + 2 * u * v * rB) +
            (4 * u * v ^ 2 * rB + 16 * u ^ 2 * ry0 + 96 * u ^ 2 * v * ry0 +
              -8 * u ^ 3 * v * rB)| := by congr 1; ring
      _ ≤ |-8 * ry0| + |-16 * v * ry0| + |-8 * u * ry1| + |24 * u * ry0 ^ 2| +
            |2 * u * v * rB| + (|4 * u * v ^ 2 * rB| + |16 * u ^ 2 * ry0| +
            |96 * u ^ 2 * v * ry0| + |-8 * u ^ 3 * v * rB|) := t
      _ ≤ 248 * r ^ 3 := by linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have t := abs_add_le
    (-8 * ry0 - 16 * v * ry0 - 8 * u * ry1 + 24 * u * ry0 ^ 2 + 2 * u * v * rB +
      4 * u * v ^ 2 * rB + 16 * u ^ 2 * ry0 + 96 * u ^ 2 * v * ry0 - 8 * u ^ 3 * v * rB)
    (-24 * u * v ^ 2 - 16 * u * v ^ 3 - 16 * u ^ 3 + 16 * u ^ 3 * v + 160 * u ^ 3 * v ^ 2 -
      64 * u ^ 5 * v)
  have hpure := ce2d_q12_q21_tail hu hv hr
  simp only [denQ] at hdenQ_ge ⊢
  nlinarith only [t, hrem, hpure, hdenQ_ge, pow_nonneg hr0 3]

private lemma ce2d_q21_rem {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (hr : r ≤ 1 / 64) :
    let det0 := 1 + 2 * v - 4 * u ^ 2
    let y0 := 2 * u * (v - u ^ 2) / det0; let y1 := u ^ 2 * (1 - 2 * v) / det0
    let a11 := 2 + 2 * v + 2 * y1; let a12 := 2 * u + 2 * y0
    let b11 := 2 + 6 * y1 - 2 * v; let b12 := 6 * y0 - 2 * u; let denQ := det0 * (b11 * 2 - b12 ^ 2)
    |(-b12 * (a11 - 2 * u * a12) + b11 * (a12 - 4 * u)) / denQ + 2 * u * v| ≤ 1024 * r ^ 3 := by
  have h := ce2d_q12_rem hu hv hr
  dsimp only at h ⊢
  have heq : -(6 * (2 * u * (v - u ^ 2) / (1 + 2 * v - 4 * u ^ 2)) - 2 * u) *
        (2 + 2 * v + 2 * (u ^ 2 * (1 - 2 * v) / (1 + 2 * v - 4 * u ^ 2)) -
          2 * u * (2 * u + 2 * (2 * u * (v - u ^ 2) / (1 + 2 * v - 4 * u ^ 2)))) +
      (2 + 6 * (u ^ 2 * (1 - 2 * v) / (1 + 2 * v - 4 * u ^ 2)) - 2 * v) *
        (2 * u + 2 * (2 * u * (v - u ^ 2) / (1 + 2 * v - 4 * u ^ 2)) - 4 * u) =
      2 * (-2 * u * (2 + 2 * v + 2 * (u ^ 2 * (1 - 2 * v) / (1 + 2 * v - 4 * u ^ 2))) +
        (1 + 2 * v) * (2 * u + 2 * (2 * u * (v - u ^ 2) / (1 + 2 * v - 4 * u ^ 2)))) -
      (6 * (2 * u * (v - u ^ 2) / (1 + 2 * v - 4 * u ^ 2)) - 2 * u) *
        (-2 * u * (2 * u + 2 * (2 * u * (v - u ^ 2) / (1 + 2 * v - 4 * u ^ 2))) +
          2 * (1 + 2 * v)) := by ring
  rwa [heq]

private lemma ce2d_q22_rem {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (hr : r ≤ 1 / 64) :
    let det0 := 1 + 2 * v - 4 * u ^ 2
    let y0 := 2 * u * (v - u ^ 2) / det0; let y1 := u ^ 2 * (1 - 2 * v) / det0
    let a11 := 2 + 2 * v + 2 * y1; let a12 := 2 * u + 2 * y0
    let b11 := 2 + 6 * y1 - 2 * v; let b12 := 6 * y0 - 2 * u; let denQ := det0 * (b11 * 2 - b12 ^ 2)
    |(-b12 * (-2 * u * a11 + (1 + 2 * v) * a12) + b11 * (-2 * u * a12 + 2 * (1 + 2 * v))) / denQ -
      1 - 2 * u ^ 2| ≤ 2048 * r ^ 3 := by
  intro det0 y0 y1 a11 a12 b11 b12 denQ
  have hr0 : 0 ≤ r := le_trans (abs_nonneg u) hu; have hr1 : r ≤ 1 := le_trans hr (by norm_num)
  obtain ⟨_, _, _, hry0, hry1⟩ := ce2d_y_bounds hu hv hr
  obtain ⟨_, hdetB_rem, hdenQ_ge, _⟩ := ce2d_detB_bounds hu hv hr
  have hdenQ_pos : 0 < denQ := ce2d_q_den_pos hu hv hr
  let detB := b11 * 2 - b12 ^ 2; let rB := detB - (4 - 4 * v + 8 * u ^ 2)
  let ry0 := y0 - 2 * u * v; let ry1 := y1 - u ^ 2
  have hid : (-b12 * (-2 * u * a11 + (1 + 2 * v) * a12) +
      b11 * (-2 * u * a12 + 2 * (1 + 2 * v))) / denQ - 1 - 2 * u ^ 2 =
      ((-rB + 12 * ry1 - 12 * ry0 ^ 2 - 2 * v * rB + 24 * v * ry1 - 24 * v * ry0 ^ 2 +
          8 * u * ry0 - 32 * u * v * ry0 - 96 * u * v ^ 2 * ry0 + 2 * u ^ 2 * rB -
          32 * u ^ 2 * ry1 - 4 * u ^ 2 * v * rB + 8 * u ^ 4 * rB) +
        (8 * u ^ 2 * v - 96 * u ^ 2 * v ^ 3 + 16 * u ^ 4 -
          64 * u ^ 4 * v + 64 * u ^ 6)) / denQ := by
    rw [sub_sub, div_sub' hdenQ_pos.ne', div_eq_div_iff hdenQ_pos.ne' hdenQ_pos.ne']; congr 1
    simp only [denQ, rB, detB, a11, a12, b11, b12, ry0, ry1, y0, y1, det0]
    field_simp [show (1 + 2 * v - 4 * u ^ 2) ≠ 0 by linarith]; ring
  rw [hid, abs_div, abs_of_pos hdenQ_pos, div_le_iff₀ hdenQ_pos]
  have hpure : |8 * u ^ 2 * v - 96 * u ^ 2 * v ^ 3 + 16 * u ^ 4 - 64 * u ^ 4 * v + 64 * u ^ 6| ≤
      248 * r ^ 3 := by
    have p1 : |8 * u ^ 2 * v| ≤ 8 * r ^ 3 := by
      simpa using term_abs_le_pos (c := 8) (by norm_num) hu hv hr1 3 2 1 le_rfl
    have p2 : |-96 * u ^ 2 * v ^ 3| ≤ 96 * r ^ 3 := by
      simpa using term_abs_le_neg (c := 96) (by norm_num) hu hv hr1 3 2 3 (by omega)
    have p3 : |16 * u ^ 4| ≤ 16 * r ^ 3 := by
      simpa using term_abs_le_pos (c := 16) (by norm_num) hu hv hr1 3 4 0 (by omega)
    have p4 : |-64 * u ^ 4 * v| ≤ 64 * r ^ 3 := by
      simpa using term_abs_le_neg (c := 64) (by norm_num) hu hv hr1 3 4 1 (by omega)
    have p5 : |64 * u ^ 6| ≤ 64 * r ^ 3 := by
      simpa using term_abs_le_pos (c := 64) (by norm_num) hu hv hr1 3 6 0 (by omega)
    calc _ = |8 * u ^ 2 * v + -96 * u ^ 2 * v ^ 3 + 16 * u ^ 4 + -64 * u ^ 4 * v + 64 * u ^ 6| := by
          congr 1; ring
      _ ≤ |8 * u ^ 2 * v| + |-96 * u ^ 2 * v ^ 3| + |16 * u ^ 4| + |-64 * u ^ 4 * v| +
            |64 * u ^ 6| := abs_add5_le _ _ _ _ _
      _ ≤ 248 * r ^ 3 := by linarith only [p1, p2, p3, p4, p5]
  have hrem : |-rB + 12 * ry1 - 12 * ry0 ^ 2 - 2 * v * rB + 24 * v * ry1 - 24 * v * ry0 ^ 2 +
      8 * u * ry0 - 32 * u * v * ry0 - 96 * u * v ^ 2 * ry0 + 2 * u ^ 2 * rB -
      32 * u ^ 2 * ry1 - 4 * u ^ 2 * v * rB + 8 * u ^ 4 * rB| ≤ 880 * r ^ 3 := by
    have hr2_le : 1024 * r ^ 2 ≤ 16 := by nlinarith only [hr0, hr]
    have hr3_le : 4096 * r ^ 3 ≤ 16 := by nlinarith only [hr0, hr, hr2_le]
    have hr3_1536 : 1536 * r ^ 3 ≤ 16 := by linarith only [hr3_le, pow_nonneg hr0 3]
    have hr2_512 : 512 * r ^ 2 ≤ 16 := by linarith only [hr2_le, sq_nonneg r]
    have hr_1024 : 1024 * r ≤ 16 := by nlinarith only [hr0, hr]
    have g1 : |-rB| ≤ 512 * r ^ 3 := by rw [abs_neg]; exact hdetB_rem
    have g2 : |12 * ry1| ≤ 192 * r ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]; linarith only [hry1]
    have g3 : |-12 * ry0 ^ 2| ≤ 16 * r ^ 3 := by
      calc |-12 * ry0 ^ 2| = 12 * |ry0| ^ 2 := by
            rw [abs_mul, abs_of_neg (by norm_num : (-12 : ℝ) < 0), abs_pow]; norm_num
        _ ≤ 12 * (16 * r ^ 3) ^ 2 := by gcongr
        _ = r ^ 3 * (3072 * r ^ 3) := by ring
        _ ≤ 16 * r ^ 3 := by nlinarith only [hr0, hr, hr3_le, pow_nonneg hr0 3]
    have g4 : |-2 * v * rB| ≤ 16 * r ^ 3 := by
      calc |-2 * v * rB| = 2 * |v| * |rB| := by
            rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]; norm_num
        _ ≤ 2 * r * (512 * r ^ 3) := by gcongr
        _ = r ^ 3 * (1024 * r) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have g5 : |24 * v * ry1| ≤ 16 * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      nlinarith only [hv, hry1, abs_nonneg v, abs_nonneg ry1, hr0, hr]
    have g6 : |-24 * v * ry0 ^ 2| ≤ 16 * r ^ 3 := by
      calc |-24 * v * ry0 ^ 2| = 24 * |v| * |ry0| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-24 : ℝ) < 0), abs_pow]; norm_num
        _ ≤ 24 * r * (16 * r ^ 3) ^ 2 := by gcongr
        _ ≤ 16 * r ^ 3 := by nlinarith only [hr0, hr, hr2_512, hr3_le, pow_nonneg hr0 3]
    have g7 : |8 * u * ry0| ≤ 16 * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      nlinarith only [hu, hry0, abs_nonneg u, abs_nonneg ry0, hr0, hr]
    have g8 : |-32 * u * v * ry0| ≤ 16 * r ^ 3 := by
      have huv : |-32 * u * v| ≤ 32 * r ^ 2 := by
        simpa using term_abs_le_neg (c := 32) (by norm_num) hu hv hr1 2 1 1 le_rfl
      calc |-32 * u * v * ry0| = |-32 * u * v| * |ry0| := abs_mul _ _
        _ ≤ (32 * r ^ 2) * (16 * r ^ 3) := by gcongr
        _ = r ^ 3 * (512 * r ^ 2) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have g9 : |-96 * u * v ^ 2 * ry0| ≤ 16 * r ^ 3 := by
      have huv2 : |-96 * u * v ^ 2| ≤ 96 * r ^ 3 := by
        simpa using term_abs_le_neg (c := 96) (by norm_num) hu hv hr1 3 1 2 le_rfl
      calc |-96 * u * v ^ 2 * ry0| = |-96 * u * v ^ 2| * |ry0| := abs_mul _ _
        _ ≤ (96 * r ^ 3) * (16 * r ^ 3) := by gcongr
        _ = r ^ 3 * (1536 * r ^ 3) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have g10 : |2 * u ^ 2 * rB| ≤ 16 * r ^ 3 := by
      have hu2 : |2 * u ^ 2| ≤ 2 * r ^ 2 := by
        simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 2 2 0 le_rfl
      calc |2 * u ^ 2 * rB| = |2 * u ^ 2| * |rB| := abs_mul _ _
        _ ≤ (2 * r ^ 2) * (512 * r ^ 3) := by gcongr
        _ = r ^ 3 * (1024 * r ^ 2) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have g11 : |-32 * u ^ 2 * ry1| ≤ 16 * r ^ 3 := by
      have hu2 : |-32 * u ^ 2| ≤ 32 * r ^ 2 := by
        simpa using term_abs_le_neg (c := 32) (by norm_num) hu hv hr1 2 2 0 le_rfl
      calc |-32 * u ^ 2 * ry1| = |-32 * u ^ 2| * |ry1| := abs_mul _ _
        _ ≤ (32 * r ^ 2) * (16 * r ^ 3) := by gcongr
        _ = r ^ 3 * (512 * r ^ 2) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have g12 : |-4 * u ^ 2 * v * rB| ≤ 16 * r ^ 3 := by
      have hu2v : |-4 * u ^ 2 * v| ≤ 4 * r ^ 3 := by
        simpa using term_abs_le_neg (c := 4) (by norm_num) hu hv hr1 3 2 1 le_rfl
      calc |-4 * u ^ 2 * v * rB| = |-4 * u ^ 2 * v| * |rB| := abs_mul _ _
        _ ≤ (4 * r ^ 3) * (512 * r ^ 3) := by gcongr
        _ ≤ r ^ 3 * (4096 * r ^ 3) := by nlinarith only [pow_nonneg hr0 3]
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have g13 : |8 * u ^ 4 * rB| ≤ 16 * r ^ 3 := by
      have hu4 : |8 * u ^ 4| ≤ 8 * r ^ 3 := by
        simpa using term_abs_le_pos (c := 8) (by norm_num) hu hv hr1 3 4 0 (by omega)
      calc |8 * u ^ 4 * rB| = |8 * u ^ 4| * |rB| := abs_mul _ _
        _ ≤ (8 * r ^ 3) * (512 * r ^ 3) := by gcongr
        _ = r ^ 3 * (4096 * r ^ 3) := by ring
        _ ≤ r ^ 3 * 16 := by gcongr
        _ = 16 * r ^ 3 := by ring
    have t1 := abs_add5_le (-rB) (12 * ry1) (-12 * ry0 ^ 2) (-2 * v * rB) (24 * v * ry1)
    have t2 := abs_add4_le (-24 * v * ry0 ^ 2) (8 * u * ry0) (-32 * u * v * ry0)
      (-96 * u * v ^ 2 * ry0)
    have t3 := abs_add4_le (2 * u ^ 2 * rB) (-32 * u ^ 2 * ry1) (-4 * u ^ 2 * v * rB)
      (8 * u ^ 4 * rB)
    have t := (abs_add3_le
      (-rB + 12 * ry1 + -12 * ry0 ^ 2 + -2 * v * rB + 24 * v * ry1)
      (-24 * v * ry0 ^ 2 + 8 * u * ry0 + -32 * u * v * ry0 + -96 * u * v ^ 2 * ry0)
      (2 * u ^ 2 * rB + -32 * u ^ 2 * ry1 + -4 * u ^ 2 * v * rB + 8 * u ^ 4 * rB)).trans
        (add_le_add (add_le_add t1 t2) t3)
    calc _ = |(-rB + 12 * ry1 + -12 * ry0 ^ 2 + -2 * v * rB + 24 * v * ry1) +
            (-24 * v * ry0 ^ 2 + 8 * u * ry0 + -32 * u * v * ry0 + -96 * u * v ^ 2 * ry0) +
            (2 * u ^ 2 * rB + -32 * u ^ 2 * ry1 + -4 * u ^ 2 * v * rB + 8 * u ^ 4 * rB)| := by
          congr 1; ring
      _ ≤ (|-rB| + |12 * ry1| + |-12 * ry0 ^ 2| + |-2 * v * rB| + |24 * v * ry1|) +
            (|-24 * v * ry0 ^ 2| + |8 * u * ry0| + |-32 * u * v * ry0| +
              |-96 * u * v ^ 2 * ry0|) +
            (|2 * u ^ 2 * rB| + |-32 * u ^ 2 * ry1| + |-4 * u ^ 2 * v * rB| + |8 * u ^ 4 * rB|) := t
      _ ≤ 880 * r ^ 3 := by linarith only [g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13]
  have t := abs_add_le
    (-rB + 12 * ry1 - 12 * ry0 ^ 2 - 2 * v * rB + 24 * v * ry1 - 24 * v * ry0 ^ 2 +
      8 * u * ry0 - 32 * u * v * ry0 - 96 * u * v ^ 2 * ry0 + 2 * u ^ 2 * rB -
      32 * u ^ 2 * ry1 - 4 * u ^ 2 * v * rB + 8 * u ^ 4 * rB)
    (8 * u ^ 2 * v - 96 * u ^ 2 * v ^ 3 + 16 * u ^ 4 - 64 * u ^ 4 * v + 64 * u ^ 6)
  simp only [denQ] at hdenQ_ge ⊢
  nlinarith only [t, hrem, hpure, hdenQ_ge, pow_nonneg hr0 3]

private lemma ce2d_q_bounds {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (hr : r ≤ 1 / 64) :
    let det0 := 1 + 2 * v - 4 * u ^ 2
    let y0 := 2 * u * (v - u ^ 2) / det0; let y1 := u ^ 2 * (1 - 2 * v) / det0
    let a11 := 2 + 2 * v + 2 * y1; let a12 := 2 * u + 2 * y0
    let b11 := 2 + 6 * y1 - 2 * v; let b12 := 6 * y0 - 2 * u
    let detB := b11 * 2 - b12 ^ 2; let denQ := det0 * detB
    let q11 := (2 * (a11 - 2 * u * a12) - b12 * (a12 - 4 * u)) / denQ - 1
    let q12 := (2 * (-2 * u * a11 + (1 + 2 * v) * a12) -
      b12 * (-2 * u * a12 + 2 * (1 + 2 * v))) / denQ
    let q21 := (-b12 * (a11 - 2 * u * a12) + b11 * (a12 - 4 * u)) / denQ
    let q22 := (-b12 * (-2 * u * a11 + (1 + 2 * v) * a12) +
      b11 * (-2 * u * a12 + 2 * (1 + 2 * v))) / denQ - 1
    2 ≤ detB ∧
      |q11 - 2 * v ^ 2| ≤ 4096 * r ^ 3 ∧ |q12 + 2 * u * v| ≤ 1024 * r ^ 3 ∧
      |q21 + 2 * u * v| ≤ 1024 * r ^ 3 ∧ |q22 - 2 * u ^ 2| ≤ 2048 * r ^ 3 ∧
      |q11| ≤ 128 * r ^ 2 ∧ |q12| ≤ 64 * r ^ 2 ∧ |q21| ≤ 64 * r ^ 2 ∧ |q22| ≤ 64 * r ^ 2 := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg u) hu; have hr1 : r ≤ 1 := le_trans hr (by norm_num)
  obtain ⟨hdetB_ge, _, _, _⟩ := ce2d_detB_bounds hu hv hr
  have hq11_rem := ce2d_q11_rem hu hv hr; have hq12_rem := ce2d_q12_rem hu hv hr
  have hq21_rem := ce2d_q21_rem hu hv hr; have hq22_rem := ce2d_q22_rem hu hv hr
  dsimp only at hdetB_ge hq11_rem hq12_rem hq21_rem hq22_rem ⊢
  set det0 := 1 + 2 * v - 4 * u ^ 2; set y0 := 2 * u * (v - u ^ 2) / det0
  set y1 := u ^ 2 * (1 - 2 * v) / det0; set a11 := 2 + 2 * v + 2 * y1; set a12 := 2 * u + 2 * y0
  set b11 := 2 + 6 * y1 - 2 * v; set b12 := 6 * y0 - 2 * u; set denQ := det0 * (b11 * 2 - b12 ^ 2)
  set q11 := (2 * (a11 - 2 * u * a12) - b12 * (a12 - 4 * u)) / denQ - 1
  set q12 := (2 * (-2 * u * a11 + (1 + 2 * v) * a12) -
    b12 * (-2 * u * a12 + 2 * (1 + 2 * v))) / denQ
  set q21 := (-b12 * (a11 - 2 * u * a12) + b11 * (a12 - 4 * u)) / denQ
  set q22 := (-b12 * (-2 * u * a11 + (1 + 2 * v) * a12) +
    b11 * (-2 * u * a12 + 2 * (1 + 2 * v))) / denQ - 1
  have m02 := term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 2 0 2 le_rfl
  have m11 := term_abs_le_neg (c := 2) (by norm_num) hu hv hr1 2 1 1 le_rfl
  have m20 := term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 2 2 0 le_rfl
  simp only [pow_zero, mul_one, pow_one] at m02 m11 m20
  have hq11_bd : |q11| ≤ 128 * r ^ 2 := by
    have t1 := abs_add_le (q11 - 2 * v ^ 2) (2 * v ^ 2); rw [sub_add_cancel] at t1
    nlinarith only [t1, hq11_rem, m02, hr0, hr, sq_nonneg r]
  have hq12_bd : |q12| ≤ 64 * r ^ 2 := by
    have t1 := abs_add_le (q12 + 2 * u * v) (-2 * u * v)
    rw [show q12 + 2 * u * v + -2 * u * v = q12 by ring] at t1
    nlinarith only [t1, hq12_rem, m11, hr0, hr, sq_nonneg r]
  have hq21_bd : |q21| ≤ 64 * r ^ 2 := by
    have t1 := abs_add_le (q21 + 2 * u * v) (-2 * u * v)
    rw [show q21 + 2 * u * v + -2 * u * v = q21 by ring] at t1
    nlinarith only [t1, hq21_rem, m11, hr0, hr, sq_nonneg r]
  have hq22_bd : |q22| ≤ 64 * r ^ 2 := by
    have t1 := abs_add_le (q22 - 2 * u ^ 2) (2 * u ^ 2); rw [sub_add_cancel] at t1
    nlinarith only [t1, hq22_rem, m20, hr0, hr, sq_nonneg r]
  exact ⟨hdetB_ge, hq11_rem, hq12_rem, hq21_rem, hq22_rem, hq11_bd, hq12_bd, hq21_bd, hq22_bd⟩

private lemma ce2d_step_algebra {u v a11 a12 b11 b12 det0 detB z0 z1 : ℝ}
    (hdet0 : det0 ≠ 0) (hdetB : detB ≠ 0) :
    let fz0 := z0 + 2 * z0 * z1; let fz1 := z1 + z0 ^ 2
    let vz0 := (fz0 - 2 * u * fz1) / det0; let vz1 := (-2 * u * fz0 + (1 + 2 * v) * fz1) / det0
    let w0 := a11 * vz0 + a12 * vz1; let w1 := a12 * vz0 + 2 * vz1
    let denQ := det0 * detB
    let q11 := (2 * (a11 - 2 * u * a12) - b12 * (a12 - 4 * u)) / denQ - 1
    let q12 := (2 * (-2 * u * a11 + (1 + 2 * v) * a12) -
      b12 * (-2 * u * a12 + 2 * (1 + 2 * v))) / denQ
    let q21 := (-b12 * (a11 - 2 * u * a12) + b11 * (a12 - 4 * u)) / denQ
    let q22 := (-b12 * (-2 * u * a11 + (1 + 2 * v) * a12) +
      b11 * (-2 * u * a12 + 2 * (1 + 2 * v))) / denQ - 1
    (z0 - (2 * w0 - b12 * w1) / detB - (-2 * u * v ^ 2 * (2 * v ^ 2 - u ^ 2)) =
      -(q11 - 2 * v ^ 2) * z0 - 2 * v ^ 2 * (z0 - (u ^ 3 + 2 * u * v ^ 2)) -
        (q12 + 2 * u * v) * z1 + 2 * u * v * (z1 - 2 * u ^ 2 * v) -
        (1 + q11) * (2 * z0 * z1) - q12 * z0 ^ 2) ∧
    (z1 - (-b12 * w0 + b11 * w1) / detB - (2 * u ^ 2 * v * (2 * v ^ 2 - u ^ 2)) =
      -(q21 + 2 * u * v) * z0 + 2 * u * v * (z0 - (u ^ 3 + 2 * u * v ^ 2)) -
        (q22 - 2 * u ^ 2) * z1 - 2 * u ^ 2 * (z1 - 2 * u ^ 2 * v) -
        q21 * (2 * z0 * z1) - (1 + q22) * z0 ^ 2) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine mul_right_cancel₀ hdetB ?_
    simp only [sub_mul, add_mul, div_mul_cancel₀ _ hdetB]
    field_simp [hdet0, hdetB]; ring
  · refine mul_right_cancel₀ hdetB ?_
    simp only [sub_mul, add_mul, div_mul_cancel₀ _ hdetB]
    field_simp [hdet0, hdetB]; ring

private lemma threePointStep_counterexample2DMap_approx {u v r : ℝ}
    (hu : |u| ≤ r) (hv : |v| ≤ r) (hr : r ≤ 1 / 64) :
    let z := threePointStep counterexample2DMap (WithLp.toLp 2 ![u, v])
    |z 0 - (-2 * u * v ^ 2 * (2 * v ^ 2 - u ^ 2))| ≤ 2 ^ 18 * r ^ 6 ∧
    |z 1 - (2 * u ^ 2 * v * (2 * v ^ 2 - u ^ 2))| ≤ 2 ^ 18 * r ^ 6 := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg u) hu; have hr1 : r ≤ 1 := le_trans hr (by norm_num)
  obtain ⟨hdet0_ge, _, _, _, _⟩ := ce2d_y_bounds hu hv hr
  obtain ⟨hdetA_ge, hrz0, hrz1, hz0_bd, hz1_bd⟩ := ce2d_z_bounds hu hv hr
  obtain ⟨hdetB_ge, hq11_rem, hq12_rem, hq21_rem, hq22_rem, hq11_bd, hq12_bd, hq21_bd, hq22_bd⟩ :=
    ce2d_q_bounds hu hv hr
  set det0 := 1 + 2 * v - 4 * u ^ 2; set y0 := 2 * u * (v - u ^ 2) / det0
  set y1 := u ^ 2 * (1 - 2 * v) / det0; set a11 := 2 + 2 * v + 2 * y1; set a12 := 2 * u + 2 * y0
  set detA := a11 * 2 - a12 ^ 2; set z0 := u - 2 * (2 * (u + 2 * u * v) - a12 * (v + u ^ 2)) / detA
  set z1 := v - 2 * (-a12 * (u + 2 * u * v) + a11 * (v + u ^ 2)) / detA
  set fz0 := z0 + 2 * z0 * z1; set fz1 := z1 + z0 ^ 2
  set vz0 := (fz0 - 2 * u * fz1) / det0; set vz1 := (-2 * u * fz0 + (1 + 2 * v) * fz1) / det0
  set w0 := a11 * vz0 + a12 * vz1; set w1 := a12 * vz0 + 2 * vz1
  set b11 := 2 + 6 * y1 - 2 * v; set b12 := 6 * y0 - 2 * u; set detB := b11 * 2 - b12 ^ 2
  have hstep : threePointStep counterexample2DMap (WithLp.toLp 2 ![u, v]) =
      WithLp.toLp 2 ![z0 - (2 * w0 - b12 * w1) / detB, z1 - (-b12 * w0 + b11 * w1) / detB] :=
    threePointStep_counterexample2DMap_coords (by linarith) (by linarith) (by linarith)
  dsimp only; rw [hstep]
  have hs0 : ∀ a b : ℝ, (WithLp.toLp 2 ![a, b]) 0 = a := fun _ _ ↦ rfl
  have hs1 : ∀ a b : ℝ, (WithLp.toLp 2 ![a, b]) 1 = b := fun _ _ ↦ rfl
  rw [hs0, hs1]; set denQ := det0 * detB
  set q11 := (2 * (a11 - 2 * u * a12) - b12 * (a12 - 4 * u)) / denQ - 1
  set q12 := (2 * (-2 * u * a11 + (1 + 2 * v) * a12) -
    b12 * (-2 * u * a12 + 2 * (1 + 2 * v))) / denQ
  set q21 := (-b12 * (a11 - 2 * u * a12) + b11 * (a12 - 4 * u)) / denQ
  set q22 := (-b12 * (-2 * u * a11 + (1 + 2 * v) * a12) +
    b11 * (-2 * u * a12 + 2 * (1 + 2 * v))) / denQ - 1
  have hdet0_ne : det0 ≠ 0 := by dsimp only [det0]; linarith
  have hdetB_ne : detB ≠ 0 := by dsimp only [detB]; linarith
  obtain ⟨hdecomp0, hdecomp1⟩ := ce2d_step_algebra (u := u) (v := v)
    (a11 := a11) (a12 := a12) (b11 := b11) (b12 := b12)
    (det0 := det0) (detB := detB) (z0 := z0) (z1 := z1) hdet0_ne hdetB_ne
  change _ = -(q11 - 2 * v ^ 2) * z0 - 2 * v ^ 2 * (z0 - (u ^ 3 + 2 * u * v ^ 2)) -
    (q12 + 2 * u * v) * z1 + 2 * u * v * (z1 - 2 * u ^ 2 * v) -
    (1 + q11) * (2 * z0 * z1) - q12 * z0 ^ 2 at hdecomp0
  change _ = -(q21 + 2 * u * v) * z0 + 2 * u * v * (z0 - (u ^ 3 + 2 * u * v ^ 2)) -
    (q22 - 2 * u ^ 2) * z1 - 2 * u ^ 2 * (z1 - 2 * u ^ 2 * v) -
    q21 * (2 * z0 * z1) - (1 + q22) * z0 ^ 2 at hdecomp1
  rw [hdecomp0, hdecomp1]
  generalize hz0_g : z0 = Z0 at hrz0 hz0_bd ⊢
  generalize hz1_g : z1 = Z1 at hrz1 hz1_bd ⊢
  generalize hq11_g : q11 = Q11 at hq11_rem hq11_bd ⊢
  generalize hq12_g : q12 = Q12 at hq12_rem hq12_bd ⊢
  generalize hq21_g : q21 = Q21 at hq21_rem hq21_bd ⊢
  generalize hq22_g : q22 = Q22 at hq22_rem hq22_bd ⊢
  clear hz0_g hz1_g hq11_g hq12_g hq21_g hq22_g
  clear_value det0 y0 y1 a11 a12 detA b11 b12 detB denQ z0 z1 q11 q12 q21 q22
  have hr86 : r ^ 8 ≤ r ^ 6 := pow_le_pow_of_le_one hr0 hr1 (by omega)
  have m02 : |2 * v ^ 2| ≤ 2 * r ^ 2 := by
    simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 2 0 2 le_rfl
  have m11 : |2 * u * v| ≤ 2 * r ^ 2 := by
    simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 2 1 1 le_rfl
  have m20 : |2 * u ^ 2| ≤ 2 * r ^ 2 := by
    simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 2 2 0 le_rfl
  have hz0z1 : |2 * Z0 * Z1| ≤ 512 * r ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [hz0_bd, hz1_bd, abs_nonneg Z0, abs_nonneg Z1, hr0]
  have hz0sq : |Z0 ^ 2| ≤ 256 * r ^ 6 := by
    rw [abs_pow]; nlinarith only [hz0_bd, abs_nonneg Z0, hr0]
  refine ⟨?_, ?_⟩
  · have h1q : |1 + Q11| ≤ 2 := by
      have h1 := abs_add_le (1 : ℝ) Q11; rw [abs_one] at h1; nlinarith only [h1, hq11_bd, hr0, hr]
    have m1 : |-(Q11 - 2 * v ^ 2) * Z0| ≤ 65536 * r ^ 6 := by
      rw [abs_mul, abs_neg]
      nlinarith only [hq11_rem, hz0_bd, abs_nonneg (Q11 - 2 * v ^ 2), abs_nonneg Z0, hr0]
    have m2 : |2 * v ^ 2 * (Z0 - (u ^ 3 + 2 * u * v ^ 2))| ≤ 1024 * r ^ 6 := by
      rw [abs_mul]
      nlinarith only [m02, hrz0, abs_nonneg (2 * v ^ 2), abs_nonneg (Z0 - (u ^ 3 + 2 * u * v ^ 2))]
    have m3 : |-(Q12 + 2 * u * v) * Z1| ≤ 16384 * r ^ 6 := by
      rw [abs_mul, abs_neg]
      nlinarith only [hq12_rem, hz1_bd, abs_nonneg (Q12 + 2 * u * v), abs_nonneg Z1, hr0]
    have m4 : |2 * u * v * (Z1 - 2 * u ^ 2 * v)| ≤ 1024 * r ^ 6 := by
      rw [abs_mul]
      nlinarith only [m11, hrz1, abs_nonneg (2 * u * v), abs_nonneg (Z1 - 2 * u ^ 2 * v)]
    have m5 : |-(1 + Q11) * (2 * Z0 * Z1)| ≤ 1024 * r ^ 6 := by
      rw [abs_mul, abs_neg]
      nlinarith only [h1q, hz0z1, abs_nonneg (1 + Q11), abs_nonneg (2 * Z0 * Z1)]
    have m6 : |-Q12 * Z0 ^ 2| ≤ 16384 * r ^ 6 := by
      rw [neg_mul, abs_neg, abs_mul]
      nlinarith only [hq12_bd, hz0sq, hr86, abs_nonneg Q12, abs_nonneg (Z0 ^ 2), hr0]
    have t := abs_add6_le (-(Q11 - 2 * v ^ 2) * Z0) (-(2 * v ^ 2 * (Z0 - (u ^ 3 + 2 * u * v ^ 2))))
      (-(Q12 + 2 * u * v) * Z1) (2 * u * v * (Z1 - 2 * u ^ 2 * v)) (-(1 + Q11) * (2 * Z0 * Z1))
      (-Q12 * Z0 ^ 2)
    simp only [abs_neg] at t
    have h16_sum : |-(Q11 - 2 * v ^ 2) * Z0| + |2 * v ^ 2 * (Z0 - (u ^ 3 + 2 * u * v ^ 2))| +
        |-(Q12 + 2 * u * v) * Z1| + |2 * u * v * (Z1 - 2 * u ^ 2 * v)| +
        |-(1 + Q11) * (2 * Z0 * Z1)| + |-Q12 * Z0 ^ 2| ≤ 101376 * r ^ 6 := by
      calc _ ≤ 65536 * r ^ 6 + 1024 * r ^ 6 + 16384 * r ^ 6 + 1024 * r ^ 6 +
               1024 * r ^ 6 + 16384 * r ^ 6 :=
             add_le_add (add_le_add (add_le_add (add_le_add (add_le_add m1 m2) m3) m4) m5) m6
        _ = 101376 * r ^ 6 := by ring
    have hr6_nn : 0 ≤ r ^ 6 := pow_nonneg hr0 6
    calc _ = |-(Q11 - 2 * v ^ 2) * Z0 + -(2 * v ^ 2 * (Z0 - (u ^ 3 + 2 * u * v ^ 2))) +
            -(Q12 + 2 * u * v) * Z1 + 2 * u * v * (Z1 - 2 * u ^ 2 * v) +
            -(1 + Q11) * (2 * Z0 * Z1) + -Q12 * Z0 ^ 2| := by congr 1; ring
      _ ≤ |-(Q11 - 2 * v ^ 2) * Z0| + |2 * v ^ 2 * (Z0 - (u ^ 3 + 2 * u * v ^ 2))| +
            |-(Q12 + 2 * u * v) * Z1| + |2 * u * v * (Z1 - 2 * u ^ 2 * v)| +
            |-(1 + Q11) * (2 * Z0 * Z1)| + |-Q12 * Z0 ^ 2| := t
      _ ≤ 101376 * r ^ 6 := h16_sum
      _ ≤ 2 ^ 18 * r ^ 6 := by nlinarith only [hr6_nn]
  · have h1q : |1 + Q22| ≤ 2 := by
      have h1 := abs_add_le (1 : ℝ) Q22; rw [abs_one] at h1; nlinarith only [h1, hq22_bd, hr0, hr]
    have m1 : |-(Q21 + 2 * u * v) * Z0| ≤ 16384 * r ^ 6 := by
      rw [abs_mul, abs_neg]
      nlinarith only [hq21_rem, hz0_bd, abs_nonneg (Q21 + 2 * u * v), abs_nonneg Z0, hr0]
    have m2 : |2 * u * v * (Z0 - (u ^ 3 + 2 * u * v ^ 2))| ≤ 1024 * r ^ 6 := by
      rw [abs_mul]
      nlinarith only [m11, hrz0, abs_nonneg (2 * u * v), abs_nonneg (Z0 - (u ^ 3 + 2 * u * v ^ 2))]
    have m3 : |-(Q22 - 2 * u ^ 2) * Z1| ≤ 32768 * r ^ 6 := by
      rw [abs_mul, abs_neg]
      nlinarith only [hq22_rem, hz1_bd, abs_nonneg (Q22 - 2 * u ^ 2), abs_nonneg Z1, hr0]
    have m4 : |2 * u ^ 2 * (Z1 - 2 * u ^ 2 * v)| ≤ 1024 * r ^ 6 := by
      rw [abs_mul]
      nlinarith only [m20, hrz1, abs_nonneg (2 * u ^ 2), abs_nonneg (Z1 - 2 * u ^ 2 * v)]
    have m5 : |-Q21 * (2 * Z0 * Z1)| ≤ 32768 * r ^ 6 := by
      rw [neg_mul, abs_neg, abs_mul]
      nlinarith only [hq21_bd, hz0z1, hr86, abs_nonneg Q21, abs_nonneg (2 * Z0 * Z1), hr0]
    have m6 : |-(1 + Q22) * Z0 ^ 2| ≤ 512 * r ^ 6 := by
      rw [abs_mul, abs_neg]; nlinarith only [h1q, hz0sq, abs_nonneg (1 + Q22), abs_nonneg (Z0 ^ 2)]
    have t := abs_add6_le (-(Q21 + 2 * u * v) * Z0) (2 * u * v * (Z0 - (u ^ 3 + 2 * u * v ^ 2)))
      (-(Q22 - 2 * u ^ 2) * Z1) (-(2 * u ^ 2 * (Z1 - 2 * u ^ 2 * v))) (-Q21 * (2 * Z0 * Z1))
      (-(1 + Q22) * Z0 ^ 2)
    simp only [abs_neg] at t
    have h16_sum : |-(Q21 + 2 * u * v) * Z0| + |2 * u * v * (Z0 - (u ^ 3 + 2 * u * v ^ 2))| +
        |-(Q22 - 2 * u ^ 2) * Z1| + |2 * u ^ 2 * (Z1 - 2 * u ^ 2 * v)| +
        |-Q21 * (2 * Z0 * Z1)| + |-(1 + Q22) * Z0 ^ 2| ≤ 84480 * r ^ 6 := by
      calc _ ≤ 16384 * r ^ 6 + 1024 * r ^ 6 + 32768 * r ^ 6 + 1024 * r ^ 6 +
               32768 * r ^ 6 + 512 * r ^ 6 :=
             add_le_add (add_le_add (add_le_add (add_le_add (add_le_add m1 m2) m3) m4) m5) m6
        _ = 84480 * r ^ 6 := by ring
    have hr6_nn : 0 ≤ r ^ 6 := pow_nonneg hr0 6
    calc _ = |-(Q21 + 2 * u * v) * Z0 + 2 * u * v * (Z0 - (u ^ 3 + 2 * u * v ^ 2)) +
            -(Q22 - 2 * u ^ 2) * Z1 + -(2 * u ^ 2 * (Z1 - 2 * u ^ 2 * v)) +
            -Q21 * (2 * Z0 * Z1) + -(1 + Q22) * Z0 ^ 2| := by congr 1; ring
      _ ≤ |-(Q21 + 2 * u * v) * Z0| + |2 * u * v * (Z0 - (u ^ 3 + 2 * u * v ^ 2))| +
            |-(Q22 - 2 * u ^ 2) * Z1| + |2 * u ^ 2 * (Z1 - 2 * u ^ 2 * v)| +
            |-Q21 * (2 * Z0 * Z1)| + |-(1 + Q22) * Z0 ^ 2| := t
      _ ≤ 84480 * r ^ 6 := h16_sum
      _ ≤ 2 ^ 18 * r ^ 6 := by nlinarith only [hr6_nn]

/-- On the ball `‖x‖ ≤ 1 / 64`, `threePointStep counterexample2DMap x` satisfies the quintic
upper bound `‖threePointStep counterexample2DMap x‖ ≤ 2 ^ 20 * ‖x‖ ^ 5`. -/
theorem norm_threePointStep_counterexample2DMap_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ≤ 1 / 64) :
    ‖threePointStep counterexample2DMap x‖ ≤ 2 ^ 20 * ‖x‖ ^ 5 := by
  have hx_eq : x = WithLp.toLp 2 ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hu : |x 0| ≤ ‖x‖ := abs_coord_le_norm2 x 0; have hv : |x 1| ≤ ‖x‖ := abs_coord_le_norm2 x 1
  have hr0 : 0 ≤ ‖x‖ := norm_nonneg x; have hr1 : ‖x‖ ≤ 1 := le_trans hx (by norm_num)
  obtain ⟨h0, h1⟩ := threePointStep_counterexample2DMap_approx hu hv hx
  rw [hx_eq]; set z := threePointStep counterexample2DMap (WithLp.toLp 2 ![x 0, x 1])
  have hz_eq : z = WithLp.toLp 2 ![z 0, z 1] := by ext i; fin_cases i <;> rfl
  have hr65 : ‖x‖ ^ 6 ≤ ‖x‖ ^ 5 := pow_le_pow_of_le_one hr0 hr1 (by omega)
  have hlead0 : |-2 * x 0 * x 1 ^ 2 * (2 * x 1 ^ 2 - x 0 ^ 2)| ≤ 6 * ‖x‖ ^ 5 := by
    have hb1 : |-4 * x 0 * x 1 ^ 4| ≤ 4 * ‖x‖ ^ 5 := by
      simpa using term_abs_le_neg (c := 4) (by norm_num) hu hv hr1 5 1 4 le_rfl
    have hb2 : |2 * x 0 ^ 3 * x 1 ^ 2| ≤ 2 * ‖x‖ ^ 5 := by
      simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 5 3 2 le_rfl
    rw [show -2 * x 0 * x 1 ^ 2 * (2 * x 1 ^ 2 - x 0 ^ 2) =
        -4 * x 0 * x 1 ^ 4 + 2 * x 0 ^ 3 * x 1 ^ 2 by ring]
    linarith [abs_add_le (-4 * x 0 * x 1 ^ 4) (2 * x 0 ^ 3 * x 1 ^ 2), hb1, hb2]
  have hlead1 : |2 * x 0 ^ 2 * x 1 * (2 * x 1 ^ 2 - x 0 ^ 2)| ≤ 6 * ‖x‖ ^ 5 := by
    have hb1 : |4 * x 0 ^ 2 * x 1 ^ 3| ≤ 4 * ‖x‖ ^ 5 := by
      simpa using term_abs_le_pos (c := 4) (by norm_num) hu hv hr1 5 2 3 le_rfl
    have hb2 : |2 * x 0 ^ 4 * x 1| ≤ 2 * ‖x‖ ^ 5 := by
      simpa using term_abs_le_pos (c := 2) (by norm_num) hu hv hr1 5 4 1 le_rfl
    rw [show 2 * x 0 ^ 2 * x 1 * (2 * x 1 ^ 2 - x 0 ^ 2) =
        4 * x 0 ^ 2 * x 1 ^ 3 - 2 * x 0 ^ 4 * x 1 by ring]
    linarith [abs_sub_le' (4 * x 0 ^ 2 * x 1 ^ 3) (2 * x 0 ^ 4 * x 1), hb1, hb2]
  have hz0_bd : |z 0| ≤ (2 ^ 18 + 6) * ‖x‖ ^ 5 := by
    have t1 := abs_add_le (z 0 - (-2 * x 0 * x 1 ^ 2 * (2 * x 1 ^ 2 - x 0 ^ 2)))
      (-2 * x 0 * x 1 ^ 2 * (2 * x 1 ^ 2 - x 0 ^ 2))
    rw [sub_add_cancel] at t1; nlinarith only [t1, h0, hlead0, hr65]
  have hz1_bd : |z 1| ≤ (2 ^ 18 + 6) * ‖x‖ ^ 5 := by
    have t1 := abs_add_le (z 1 - (2 * x 0 ^ 2 * x 1 * (2 * x 1 ^ 2 - x 0 ^ 2)))
      (2 * x 0 ^ 2 * x 1 * (2 * x 1 ^ 2 - x 0 ^ 2))
    rw [sub_add_cancel] at t1; nlinarith only [t1, h1, hlead1, hr65]
  have htri : ‖z‖ ≤ |z 0| + |z 1| := by
    conv_lhs => rw [hz_eq]
    exact norm_toLp2_le_abs_add (z 0) (z 1)
  rw [← hx_eq]; norm_num at hz0_bd hz1_bd ⊢
  linarith [htri, hz0_bd, hz1_bd, pow_nonneg hr0 5]

/-- Along the diagonal `WithLp.toLp 2 ![t, t]` for `0 < t ≤ (1 / 2) ^ 20`, the step norm
satisfies `‖threePointStep counterexample2DMap (WithLp.toLp 2 ![t, t])‖ ≥
(1 / 4) * ‖WithLp.toLp 2 ![t, t]‖ ^ 5`. -/
theorem norm_threePointStep_counterexample2DMap_diag_ge {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ (1 / 2 : ℝ) ^ 20) :
    ‖threePointStep counterexample2DMap (WithLp.toLp 2 ![t, t])‖ ≥
      (1 / 4) * ‖WithLp.toLp 2 ![t, t]‖ ^ 5 := by
  have ht_abs : |t| ≤ t := le_of_eq (abs_of_pos ht0)
  obtain ⟨h0, h1⟩ :=
    threePointStep_counterexample2DMap_approx ht_abs ht_abs (le_trans ht1 (by norm_num))
  set z := threePointStep counterexample2DMap (WithLp.toLp 2 ![t, t])
  rw [show -2 * t * t ^ 2 * (2 * t ^ 2 - t ^ 2) = -(2 * t ^ 5) by ring] at h0
  rw [show 2 * t ^ 2 * t * (2 * t ^ 2 - t ^ 2) = 2 * t ^ 5 by ring] at h1
  have hz0_le : z 0 ≤ -(3 / 2) * t ^ 5 := by
    have hhi := (abs_le.mp h0).2; rw [show t ^ 6 = t * t ^ 5 by ring] at hhi
    nlinarith only [hhi, ht0, ht1, pow_pos ht0 5]
  have hz1_ge : z 1 ≥ (3 / 2) * t ^ 5 := by
    have hlo := (abs_le.mp h1).1; rw [show t ^ 6 = t * t ^ 5 by ring] at hlo
    nlinarith only [hlo, ht0, ht1, pow_pos ht0 5]
  have hz_norm_ge : 2 * t ^ 5 ≤ ‖z‖ := by
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := norm_sq_euclidean2 z
    have h0sq : (9 / 4) * (t ^ 5) ^ 2 ≤ (z 0) ^ 2 := by nlinarith [pow_pos ht0 5]
    have h1sq : (9 / 4) * (t ^ 5) ^ 2 ≤ (z 1) ^ 2 := by nlinarith [pow_pos ht0 5]
    nlinarith [norm_nonneg z, pow_pos ht0 5]
  have hdiag_pow : ‖WithLp.toLp 2 ![t, t]‖ ^ 5 ≤ 8 * t ^ 5 := by
    have hsq : ‖WithLp.toLp 2 ![t, t]‖ ^ 2 = 2 * t ^ 2 := by
      rw [norm_sq_euclidean2]; simp; ring
    have h10 : (‖WithLp.toLp 2 ![t, t]‖ ^ 5) ^ 2 = 32 * (t ^ 5) ^ 2 := by
      calc (‖WithLp.toLp 2 ![t, t]‖ ^ 5) ^ 2 = (‖WithLp.toLp 2 ![t, t]‖ ^ 2) ^ 5 := by ring
        _ = (2 * t ^ 2) ^ 5 := by rw [hsq]
        _ = 32 * (t ^ 5) ^ 2 := by ring
    nlinarith [pow_nonneg (norm_nonneg (WithLp.toLp 2 ![t, t])) 5, pow_pos ht0 5]
  linarith

private lemma ce2d_cone_leading {u v a : ℝ} (hv0 : 0 < v) (ha_ge : 7 / 8 ≤ a)
    (ha_lo : a * v ≤ |u|) (ha_hi : a * |u| ≤ v) :
    let L0 := -2 * u * v ^ 2 * (2 * v ^ 2 - u ^ 2); let L1 := 2 * u ^ 2 * v * (2 * v ^ 2 - u ^ 2)
    v ^ 5 ≤ L1 ∧ L1 ≤ 6 * v ^ 5 ∧ a * L1 ≤ |L0| ∧ a * |L0| ≤ L1 ∧ (7 / 8) * v ^ 5 ≤ |L0| := by
  have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv0; have hv3 : 0 < v ^ 3 := pow_pos hv0 3
  have hv5 : 0 < v ^ 5 := pow_pos hv0 5
  have hu_ge : (7 / 8) * v ≤ |u| := by nlinarith
  have hu_le : |u| ≤ (8 / 7) * v := by nlinarith
  have hu2_lo : (49 / 64) * v ^ 2 ≤ u ^ 2 := by
    have : ((7 / 8) * v) ^ 2 ≤ |u| ^ 2 := by nlinarith
    rw [sq_abs] at this; linarith
  have hu2_hi : u ^ 2 ≤ (64 / 49) * v ^ 2 := by
    have : |u| ^ 2 ≤ ((8 / 7) * v) ^ 2 := by nlinarith [abs_nonneg u]
    rw [sq_abs] at this; linarith
  have hq_lo : (34 / 49) * v ^ 2 ≤ 2 * v ^ 2 - u ^ 2 := by linarith
  have hq_hi : 2 * v ^ 2 - u ^ 2 ≤ 2 * v ^ 2 := by nlinarith [sq_nonneg u]
  have hfac : 0 ≤ 2 * v * (2 * v ^ 2 - u ^ 2) := by nlinarith
  set L0 := -2 * u * v ^ 2 * (2 * v ^ 2 - u ^ 2); set L1 := 2 * u ^ 2 * v * (2 * v ^ 2 - u ^ 2)
  have hL1_lo : v ^ 5 ≤ L1 := by
    have hs1 := mul_le_mul_of_nonneg_right hq_lo hv3.le
    have hs2 := mul_le_mul_of_nonneg_right hu2_lo hfac; dsimp only [L1]
    linarith [show (49 / 64) * v ^ 2 * (2 * v * (2 * v ^ 2 - u ^ 2)) =
        (49 / 32) * ((2 * v ^ 2 - u ^ 2) * v ^ 3) by ring,
      show u ^ 2 * (2 * v * (2 * v ^ 2 - u ^ 2)) = 2 * u ^ 2 * v * (2 * v ^ 2 - u ^ 2) by ring]
  have hL1_hi : L1 ≤ 6 * v ^ 5 := by
    have hs1 := mul_le_mul_of_nonneg_right hq_hi hv3.le
    have hs2 := mul_le_mul_of_nonneg_right hu2_hi hfac; dsimp only [L1]
    linarith [show (64 / 49) * v ^ 2 * (2 * v * (2 * v ^ 2 - u ^ 2)) =
        (128 / 49) * ((2 * v ^ 2 - u ^ 2) * v ^ 3) by ring, show v ^ 2 * v ^ 3 = v ^ 5 by ring,
      show u ^ 2 * (2 * v * (2 * v ^ 2 - u ^ 2)) = 2 * u ^ 2 * v * (2 * v ^ 2 - u ^ 2) by ring]
  have hL0_abs : |L0| = 2 * |u| * v ^ 2 * (2 * v ^ 2 - u ^ 2) := by
    dsimp only [L0]; rw [abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
      abs_of_pos hv2, abs_of_pos (show 0 < 2 * v ^ 2 - u ^ 2 by linarith)]
  have hL0_lo : a * L1 ≤ |L0| := by
    have hu_sq_v : a * u ^ 2 ≤ v * |u| :=
      calc a * u ^ 2 = a * |u| ^ 2 := by rw [sq_abs u]
        _ = (a * |u|) * |u| := by ring
        _ ≤ v * |u| := mul_le_mul_of_nonneg_right ha_hi (abs_nonneg u)
    have := mul_le_mul_of_nonneg_right hu_sq_v hfac; rw [hL0_abs]; dsimp only [L1]
    linarith [show a * u ^ 2 * (2 * v * (2 * v ^ 2 - u ^ 2)) =
        a * (2 * u ^ 2 * v * (2 * v ^ 2 - u ^ 2)) by ring,
      show v * |u| * (2 * v * (2 * v ^ 2 - u ^ 2)) = 2 * |u| * v ^ 2 * (2 * v ^ 2 - u ^ 2) by ring]
  have hL0_hi : a * |L0| ≤ L1 := by
    have hu_sq_v : a * (v * |u|) ≤ u ^ 2 :=
      calc a * (v * |u|) = (a * v) * |u| := by ring
        _ ≤ |u| * |u| := mul_le_mul_of_nonneg_right ha_lo (abs_nonneg u)
        _ = |u| ^ 2 := by ring
        _ = u ^ 2 := sq_abs u
    have := mul_le_mul_of_nonneg_right hu_sq_v hfac; rw [hL0_abs]; dsimp only [L1]
    linarith [show a * (v * |u|) * (2 * v * (2 * v ^ 2 - u ^ 2)) =
        a * (2 * |u| * v ^ 2 * (2 * v ^ 2 - u ^ 2)) by ring,
      show u ^ 2 * (2 * v * (2 * v ^ 2 - u ^ 2)) = 2 * u ^ 2 * v * (2 * v ^ 2 - u ^ 2) by ring]
  exact ⟨hL1_lo, hL1_hi, hL0_lo, hL0_hi, by nlinarith only [hL0_lo, hL1_lo, ha_ge, hv5]⟩

private def InCounterexampleConeAt (δ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  let a : ℝ := 7 / 8 + (1 / 16) * (1 / 2 : ℝ) ^ k
  0 < x 1 ∧ x 1 ≤ (1 / 2 : ℝ) ^ k * δ ∧ a * x 1 ≤ |x 0| ∧ a * |x 0| ≤ x 1

private lemma inCounterexampleConeAt_step {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ (1 / 2 : ℝ) ^ 28)
    {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)} (hx : InCounterexampleConeAt δ k x) :
    InCounterexampleConeAt δ (k + 1) (threePointStep counterexample2DMap x) ∧
      (1 / 128) * ‖x‖ ^ 5 ≤ ‖threePointStep counterexample2DMap x‖ ∧
      ‖threePointStep counterexample2DMap x‖ ≤ (1 / 2) * ‖x‖ := by
  dsimp only [InCounterexampleConeAt] at hx ⊢
  rcases hx with ⟨hv0, hvk, ha_lo_x, ha_hi_x⟩
  set a : ℝ := 7 / 8 + (1 / 16) * (1 / 2 : ℝ) ^ k
  set a' : ℝ := 7 / 8 + (1 / 16) * (1 / 2 : ℝ) ^ (k + 1)
  have hk_nn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hk_le1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha_ge : 7 / 8 ≤ a := by dsimp only [a]; linarith
  have ha_le1 : a ≤ 1 := by dsimp only [a]; linarith only [hk_le1]
  have ha'_nn : 0 ≤ a' := by dsimp only [a']; positivity
  have ha_diff : a' = a - (1 / 32) * (1 / 2 : ℝ) ^ k := by dsimp only [a, a']; rw [pow_succ]; ring
  set u := x 0; set v := x 1
  have hx_eq : x = WithLp.toLp 2 ![u, v] := by ext i; fin_cases i <;> rfl
  have hu_le87 : |u| ≤ (8 / 7) * v := by nlinarith only [ha_lo_x, ha_hi_x, ha_ge, hv0]
  have hv_le87 : |v| ≤ (8 / 7) * v := by rw [abs_of_pos hv0]; linarith
  have hv_le_δ : v ≤ δ := by nlinarith only [hvk, hk_le1, hδ0]
  obtain ⟨h0, h1⟩ := threePointStep_counterexample2DMap_approx hu_le87 hv_le87 (by linarith)
  obtain ⟨hL1_lo, hL1_hi, hL0_lo, hL0_hi, hL0_ge⟩ := ce2d_cone_leading hv0 ha_ge ha_lo_x ha_hi_x
  rw [hx_eq]
  set z := threePointStep counterexample2DMap (WithLp.toLp 2 ![u, v])
  dsimp only at h0 h1
  change |z 0 - (-2 * u * v ^ 2 * (2 * v ^ 2 - u ^ 2))| ≤ 2 ^ 18 * ((8 / 7) * v) ^ 6 at h0
  change |z 1 - (2 * u ^ 2 * v * (2 * v ^ 2 - u ^ 2))| ≤ 2 ^ 18 * ((8 / 7) * v) ^ 6 at h1
  set L0 := -2 * u * v ^ 2 * (2 * v ^ 2 - u ^ 2); set L1 := 2 * u ^ 2 * v * (2 * v ^ 2 - u ^ 2)
  have hv5_pos : 0 < v ^ 5 := pow_pos hv0 5
  have hrem_small : 2 ^ 18 * ((8 / 7) * v) ^ 6 ≤ (1 / 256) * (1 / 2 : ℝ) ^ k * v ^ 5 := by
    have hc : 2 ^ 18 * (8 / 7 : ℝ) ^ 6 * v ≤ (1 / 256) * (1 / 2 : ℝ) ^ k := by
      nlinarith only [hvk, hv0, hδ1, hk_nn]
    rw [show 2 ^ 18 * ((8 / 7) * v) ^ 6 = (2 ^ 18 * (8 / 7 : ℝ) ^ 6 * v) * v ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right hc hv5_pos.le
  set eps := (1 / 256) * (1 / 2 : ℝ) ^ k * v ^ 5
  have heps_nn : 0 ≤ eps := by dsimp only [eps]; positivity
  have hz1_lb : L1 - eps ≤ z 1 := by linarith only [(abs_le.mp h1).1, hrem_small]
  have hz1_ub : z 1 ≤ L1 + eps := by linarith only [(abs_le.mp h1).2, hrem_small]
  have hz0_abs_lo : |L0| - eps ≤ |z 0| := by
    have htri := abs_sub_abs_le_abs_sub L0 (L0 - z 0)
    rw [sub_sub_cancel, abs_sub_comm] at htri; linarith only [htri, h0, hrem_small]
  have hz0_abs_hi : |z 0| ≤ |L0| + eps := by
    have htri := abs_add_le (z 0 - L0) L0
    rw [sub_add_cancel] at htri; linarith only [htri, h0, hrem_small]
  have hz1_pos : 0 < z 1 := by
    dsimp only [eps] at hz1_lb; nlinarith only [hz1_lb, hL1_lo, hk_le1, hv5_pos]
  have hz1_le_k1 : z 1 ≤ (1 / 2 : ℝ) ^ (k + 1) * δ := by
    have hv4 : 14 * v ^ 4 ≤ 1 := by
      have : v ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hv0.le (by linarith only [hv_le_δ, hδ1]) 4
      linarith only [this]
    have h5 : 7 * v ^ 5 ≤ (1 / 2) * v := by
      rw [show 7 * v ^ 5 = (1 / 2) * (14 * v ^ 4) * v by ring]
      nlinarith only [hv4, hv0]
    dsimp only [eps] at hz1_ub
    rw [pow_succ]; nlinarith only [hz1_ub, hL1_hi, h5, hvk, hk_le1, hv5_pos, hδ0]
  have hcone1 : a' * z 1 ≤ |z 0| := by
    have h1' : a' * z 1 ≤ a * L1 - (1 / 32) * (1 / 2 : ℝ) ^ k * L1 + eps := by
      have hm := mul_le_mul_of_nonneg_left hz1_ub ha'_nn
      rw [ha_diff] at hm ⊢
      have heps_mul : (a - (1 / 32) * (1 / 2 : ℝ) ^ k) * eps ≤ eps := by
        nlinarith only [ha_le1, heps_nn, hk_nn]
      linarith only [hm, heps_mul]
    dsimp only [eps] at h1' hz0_abs_lo
    nlinarith only [h1', hz0_abs_lo, hL0_lo, hL1_lo, hk_nn, hv5_pos]
  have hcone2 : a' * |z 0| ≤ z 1 := by
    have h1' : a' * |z 0| ≤ a * |L0| - (1 / 32) * (1 / 2 : ℝ) ^ k * |L0| + eps := by
      have hm := mul_le_mul_of_nonneg_left hz0_abs_hi ha'_nn
      rw [ha_diff] at hm ⊢
      have heps_mul : (a - (1 / 32) * (1 / 2 : ℝ) ^ k) * eps ≤ eps := by
        nlinarith only [ha_le1, heps_nn, hk_nn]
      linarith only [hm, heps_mul]
    dsimp only [eps] at h1' hz1_lb
    nlinarith only [h1', hz1_lb, hL0_hi, hL0_ge, hk_nn, hv5_pos]
  have hx_norm_hi : ‖WithLp.toLp 2 ![u, v]‖ ≤ (5 / 2) * v := by
    have := norm_toLp2_le_abs_add u v
    rw [abs_of_pos hv0] at this; linarith only [this, hu_le87, hv0]
  have hz_norm_lo : (1 / 128) * ‖WithLp.toLp 2 ![u, v]‖ ^ 5 ≤ ‖z‖ := by
    have hx_pow : ‖WithLp.toLp 2 ![u, v]‖ ^ 5 ≤ ((5 / 2) * v) ^ 5 :=
      pow_le_pow_left₀ (norm_nonneg _) hx_norm_hi 5
    rw [mul_pow] at hx_pow; norm_num at hx_pow
    have h128_v : (1 / 128) * ‖WithLp.toLp 2 ![u, v]‖ ^ 5 ≤ (3125 / 4096) * v ^ 5 := by
      linarith only [hx_pow]
    have hz1_norm : z 1 ≤ ‖z‖ := (le_abs_self (z 1)).trans (abs_coord_le_norm2 z 1)
    have heps_le : (1 / 256) * (1 / 2 : ℝ) ^ k * v ^ 5 ≤ (1 / 256) * v ^ 5 := by
      nlinarith only [hk_le1, hv5_pos]
    dsimp only [eps] at hz1_lb
    calc (1 / 128) * ‖WithLp.toLp 2 ![u, v]‖ ^ 5 ≤ (3125 / 4096) * v ^ 5 := h128_v
      _ ≤ v ^ 5 - (1 / 256) * v ^ 5 := by linarith only [hv5_pos]
      _ ≤ L1 - (1 / 256) * (1 / 2 : ℝ) ^ k * v ^ 5 := by linarith only [hL1_lo, heps_le]
      _ ≤ z 1 := hz1_lb
      _ ≤ ‖z‖ := hz1_norm
  have hz_norm_hi : ‖z‖ ≤ (1 / 2) * ‖WithLp.toLp 2 ![u, v]‖ := by
    have hx_le64 : ‖WithLp.toLp 2 ![u, v]‖ ≤ 1 / 64 := by linarith only [hx_norm_hi, hv_le_δ, hδ1]
    have hub := norm_threePointStep_counterexample2DMap_le hx_le64
    have hpow4 : 2 ^ 20 * ‖WithLp.toLp 2 ![u, v]‖ ^ 4 ≤ 1 / 2 := by
      have h4 : ‖WithLp.toLp 2 ![u, v]‖ ^ 4 ≤ (1 / 64 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) hx_le64 4
      linarith only [h4]
    rw [show 2 ^ 20 * ‖WithLp.toLp 2 ![u, v]‖ ^ 5 =
      (2 ^ 20 * ‖WithLp.toLp 2 ![u, v]‖ ^ 4) * ‖WithLp.toLp 2 ![u, v]‖ by ring] at hub
    have hmul : (2 ^ 20 * ‖WithLp.toLp 2 ![u, v]‖ ^ 4) * ‖WithLp.toLp 2 ![u, v]‖ ≤
        (1 / 2) * ‖WithLp.toLp 2 ![u, v]‖ :=
      mul_le_mul_of_nonneg_right hpow4 (norm_nonneg _)
    linarith only [hub, hmul]
  exact ⟨⟨hz1_pos, hz1_le_k1, hcone1, hcone2⟩, hz_norm_lo, hz_norm_hi⟩

/-- There exists an initial point `x₀ : EuclideanSpace ℝ (Fin 2)` for which
`threePointIter counterexample2DMap x₀` converges to `0` (`Tendsto ... atTop (𝓝 0)`), yet does
**not** converge of order `6` (`¬ ConvergesOfOrder (threePointIter counterexample2DMap x₀) 0 6`). -/
theorem exists_not_convergesOfOrder_six_counterexample2D :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      Tendsto (threePointIter counterexample2DMap x₀) atTop (𝓝 0) ∧
        ¬ ConvergesOfOrder (threePointIter counterexample2DMap x₀) 0 6 := by
  let δ : ℝ := (1 / 2 : ℝ) ^ 28; have hδ0 : 0 < δ := by positivity
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![δ, δ]
  have hx₀_cone : InCounterexampleConeAt δ 0 x₀ := by
    dsimp only [InCounterexampleConeAt, x₀]
    refine ⟨hδ0, by norm_num, ?_, ?_⟩ <;> simp [abs_of_pos hδ0] <;> linarith
  let f := threePointIter counterexample2DMap x₀
  have hcone : ∀ k : ℕ, InCounterexampleConeAt δ k (f k) := by
    intro k; induction k with
    | zero => exact hx₀_cone
    | succ k ih =>
      simp only [f, threePointIter_succ]
      exact (inCounterexampleConeAt_step hδ0 le_rfl ih).1
  have hstep_bds : ∀ k : ℕ,
      (1 / 128) * ‖f k‖ ^ 5 ≤ ‖f (k + 1)‖ ∧ ‖f (k + 1)‖ ≤ (1 / 2) * ‖f k‖ := by
    intro k
    simpa only [f, threePointIter_succ] using (inCounterexampleConeAt_step hδ0 le_rfl (hcone k)).2
  have hnorm_le_pow : ∀ k : ℕ, ‖f k‖ ≤ (1 / 2 : ℝ) ^ k * ‖x₀‖ := by
    intro k; induction k with
    | zero => simp [f]
    | succ k ih => have := (hstep_bds k).2; rw [pow_succ]; nlinarith
  have hlim : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le_pow ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const ‖x₀‖
  refine ⟨x₀, hlim, ?_⟩
  rintro ⟨_, M, _, k₀, hk⟩
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp
    (((tendsto_zero_iff_norm_tendsto_zero.mp hlim).const_mul M).eventually
      (Iio_mem_nhds (by linarith : M * 0 < 1 / 128)))
  let k := max k₀ k₁
  have hstep6 : ‖f (k + 1) - 0‖ ≤ M * ‖f k - 0‖ ^ 6 := hk k (le_max_left k₀ k₁)
  have hsmall := hk₁ k (le_max_right k₀ k₁)
  have hstep5 := (hstep_bds k).1
  have hnorm_pos : 0 < ‖f k‖ := by
    have hv_pos : 0 < (f k) 1 := (hcone k).1
    have hcoord := abs_coord_le_norm2 (f k) 1
    rw [abs_of_pos hv_pos] at hcoord; linarith
  rw [sub_zero, sub_zero, pow_succ] at hstep6
  have h128 : (1 / 128) * ‖f k‖ ^ 5 ≤ (M * ‖f k‖) * ‖f k‖ ^ 5 := by
    linarith only [hstep5, hstep6]
  linarith [le_of_mul_le_mul_right h128 (pow_pos hnorm_pos 5)]

end Counterexample2D
end
end Papers.arxiv_2601_15323
