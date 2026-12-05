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

public import Papers.arxiv_2608_15837.EOSAndWaves
public import Papers.arxiv_2608_15837.FluxSplitting
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Full 1D Ideal MHD Spectrum and Wave Speeds (§2, `equ:1DMHD`)

Formalization of the full one-dimensional ideal MHD Jacobian `jacobian1D = J^c + J^p + J^B`,
its similarity transformation into primitive variables `(δρ, ρ δu, ρ δv, ρ δw, δ(ρe), δBx, δBy,
δBz)`, the exact characteristic polynomial `charpoly_jacobian1D`, and the complete 8-eigenvalue
characterization `{0, u, u ± c_a, u ± c_f, u ± c_s}` (`isRoot_charpoly_jacobian1D_iff`,
`arXiv:2608.15837`, §2, `equ:1DMHD`, lines 433–451).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2608_15837`.
-/

public section

namespace Papers.arxiv_2608_15837

open Matrix Polynomial

/-- Total 1D ideal MHD conserved-variable Jacobian `J = J^c + J^p + J^B`. -/
noncomputable def jacobian1D (ρ u v w p e Bx By Bz dp_dρ dp_de : ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  jacobianAdvective u v w + jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de +
    jacobianMagnetic ρ u v w Bx By Bz

/-- Definitional unfolding of `jacobian1D`. -/
theorem jacobian1D_def :
    jacobian1D = fun ρ u v w p e Bx By Bz dp_dρ dp_de ↦
      jacobianAdvective u v w + jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de +
        jacobianMagnetic ρ u v w Bx By Bz :=
  (rfl)

/-- Entrywise evaluation of `jacobian1D`. -/
@[simp, grind =]
theorem jacobian1D_apply (ρ u v w p e Bx By Bz dp_dρ dp_de : ℝ) (i j : Fin 8) :
    jacobian1D ρ u v w p e Bx By Bz dp_dρ dp_de i j =
      jacobianAdvective u v w i j +
        jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de i j +
        jacobianMagnetic ρ u v w Bx By Bz i j :=
  (rfl)

private noncomputable def primTransformL (u v w Bx By Bz : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let κ := (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)
  !![1, 0, 0, 0, 0, 0, 0, 0;
     -u, 1, 0, 0, 0, 0, 0, 0;
     -v, 0, 1, 0, 0, 0, 0, 0;
     -w, 0, 0, 1, 0, 0, 0, 0;
     κ, -u, -v, -w, 1, -Bx, -By, -Bz;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

private noncomputable def primTransformLinv (u v w Bx By Bz : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let κ := (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)
  !![1, 0, 0, 0, 0, 0, 0, 0;
     u, 1, 0, 0, 0, 0, 0, 0;
     v, 0, 1, 0, 0, 0, 0, 0;
     w, 0, 0, 1, 0, 0, 0, 0;
     κ, u, v, w, 1, Bx, By, Bz;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

private theorem primTransformLinv_mul_primTransformL (u v w Bx By Bz : ℝ) :
    primTransformLinv u v w Bx By Bz * primTransformL u v w Bx By Bz = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [primTransformLinv, primTransformL, Matrix.mul_apply, Fin.sum_univ_eight];
    ring

private noncomputable def jacobian1DSim (ρ u v w p e Bx By Bz dp_dρ dp_de : ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  let a0 := dp_dρ - dp_de * e / ρ
  !![u, 1, 0, 0, 0, 0, 0, 0;
     a0, u, 0, 0, dp_de / ρ, -Bx, By, Bz;
     0, 0, u, 0, 0, -By, -Bx, 0;
     0, 0, 0, u, 0, -Bz, 0, -Bx;
     0, e + p / ρ, 0, 0, u, u * Bx + v * By + w * Bz, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, By / ρ, -(Bx / ρ), 0, 0, -v, u, 0;
     0, Bz / ρ, 0, -(Bx / ρ), 0, -w, 0, u]

private noncomputable def primTransformLM (ρ u v w p e Bx By Bz dp_dρ dp_de : ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  let κ := (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)
  let a0 := dp_dρ - dp_de * e / ρ
  let h := e + p / ρ
  ![![u, 1, 0, 0, 0, 0, 0, 0],
    ![a0 + dp_de * κ / ρ - u ^ 2, u - dp_de * u / ρ, -(dp_de * v / ρ), -(dp_de * w / ρ),
      dp_de / ρ, -(dp_de * Bx / ρ + Bx), -(dp_de * By / ρ - By), -(dp_de * Bz / ρ - Bz)],
    ![-(u * v), 0, u, 0, 0, -By, -Bx, 0],
    ![-(u * w), 0, 0, u, 0, -Bz, 0, -Bx],
    ![-κ * u, h - κ, -(u * v), -(u * w), u,
      u * Bx + v * By + w * Bz - (u * Bx + v * By + w * Bz) * 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![-(u * By - v * Bx) / ρ, By / ρ, -(Bx / ρ), 0, 0, -v, u, 0],
    ![-(u * Bz - w * Bx) / ρ, Bz / ρ, 0, -(Bx / ρ), 0, -w, 0, u]]

private lemma mul_sum_three_right {n : Type*} [Fintype n] (A B C D E : Matrix n n ℝ) :
    A * (B + C + D) * E = A * B * E + A * C * E + A * D * E := by
  simp only [Matrix.add_mul, Matrix.mul_add]

private lemma mul_primTransformLinv_apply (M : Matrix (Fin 8) (Fin 8) ℝ)
    (u v w Bx By Bz : ℝ) (i j : Fin 8) :
    (M * primTransformLinv u v w Bx By Bz) i j =
      ![M i 0 + M i 1 * u + M i 2 * v + M i 3 * w +
          M i 4 * ((1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)),
        M i 1 + M i 4 * u,
        M i 2 + M i 4 * v,
        M i 3 + M i 4 * w,
        M i 4,
        M i 4 * Bx + M i 5,
        M i 4 * By + M i 6,
        M i 4 * Bz + M i 7] j := by
  fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_eight, primTransformLinv,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        mul_zero, mul_one, zero_add];
      ring)

private lemma primTransformL_mul_jacobianAdvective (u v w Bx By Bz : ℝ) :
    primTransformL u v w Bx By Bz * jacobianAdvective u v w =
      !![0, 1, 0, 0, 0, 0, 0, 0;
         -(u ^ 2), u, 0, 0, 0, 0, 0, 0;
         -(u * v), 0, u, 0, 0, 0, 0, 0;
         -(u * w), 0, 0, u, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_eight, primTransformL, jacobianAdvective_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add];
      first | done | ring)

private lemma jacobianAdvective_conj (u v w Bx By Bz : ℝ) :
    primTransformL u v w Bx By Bz * jacobianAdvective u v w * primTransformLinv u v w Bx By Bz =
      !![u, 1, 0, 0, 0, 0, 0, 0;
         0, u, 0, 0, 0, 0, 0, 0;
         0, 0, u, 0, 0, 0, 0, 0;
         0, 0, 0, u, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [primTransformL_mul_jacobianAdvective]
  ext i j
  rw [mul_primTransformLinv_apply]
  fin_cases i <;> fin_cases j <;> simp; ring

private lemma primTransformL_mul_jacobianPressure
    (ρ u v w p e Bx By Bz dp_dρ dp_de : ℝ) :
    let κ := (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)
    let dpU0 := dp_dρ + dp_de * (κ - e) / ρ
    let h := e + p / ρ
    primTransformL u v w Bx By Bz * jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de =
      !![0, 0, 0, 0, 0, 0, 0, 0;
         dpU0, -(dp_de * u / ρ), -(dp_de * v / ρ), -(dp_de * w / ρ), dp_de / ρ,
           -(dp_de * Bx / ρ), -(dp_de * By / ρ), -(dp_de * Bz / ρ);
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         u * (κ - h), h - u ^ 2, -(u * v), -(u * w), u, -(u * Bx), -(u * By), -(u * Bz);
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_eight, primTransformL, jacobianPressure_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, zero_mul, mul_zero, one_mul, add_zero, zero_add];
      first | done | ring)

private lemma jacobianPressure_conj {ρ : ℝ} (hρ : ρ ≠ 0)
    (u v w p e Bx By Bz dp_dρ dp_de : ℝ) :
    primTransformL u v w Bx By Bz *
        jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de *
        primTransformLinv u v w Bx By Bz =
      !![0, 0, 0, 0, 0, 0, 0, 0;
         dp_dρ - dp_de * e / ρ, 0, 0, 0, dp_de / ρ, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, e + p / ρ, 0, 0, u, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [primTransformL_mul_jacobianPressure]
  ext i j
  rw [mul_primTransformLinv_apply]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hρ] <;> ring

private lemma primTransformL_mul_jacobianMagnetic
    (ρ u v w Bx By Bz : ℝ) :
    primTransformL u v w Bx By Bz * jacobianMagnetic ρ u v w Bx By Bz =
      !![0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, -Bx, By, Bz;
         0, 0, 0, 0, 0, -By, -Bx, 0;
         0, 0, 0, 0, 0, -Bz, 0, -Bx;
         0, 0, 0, 0, 0, u * Bx + v * By + w * Bz, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         -((u * By - v * Bx) / ρ), By / ρ, -(Bx / ρ), 0, 0, -v, u, 0;
         -((u * Bz - w * Bx) / ρ), Bz / ρ, 0, -(Bx / ρ), 0, -w, 0, u] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_eight, primTransformL, jacobianMagnetic_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, zero_mul, mul_zero, one_mul, add_zero, zero_add];
      first | done | ring)

private lemma jacobianMagnetic_conj {ρ : ℝ} (hρ : ρ ≠ 0) (u v w Bx By Bz : ℝ) :
    primTransformL u v w Bx By Bz * jacobianMagnetic ρ u v w Bx By Bz *
        primTransformLinv u v w Bx By Bz =
      !![0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, -Bx, By, Bz;
         0, 0, 0, 0, 0, -By, -Bx, 0;
         0, 0, 0, 0, 0, -Bz, 0, -Bx;
         0, 0, 0, 0, 0, u * Bx + v * By + w * Bz, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, By / ρ, -(Bx / ρ), 0, 0, -v, u, 0;
         0, Bz / ρ, 0, -(Bx / ρ), 0, -w, 0, u] := by
  rw [primTransformL_mul_jacobianMagnetic]
  ext i j
  rw [mul_primTransformLinv_apply]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hρ] <;> ring

private theorem primTransformL_mul_jacobian1D_mul_Linv {ρ : ℝ} (hρ : ρ ≠ 0)
    (u v w p e Bx By Bz dp_dρ dp_de : ℝ) :
    primTransformL u v w Bx By Bz *
        jacobian1D ρ u v w p e Bx By Bz dp_dρ dp_de *
        primTransformLinv u v w Bx By Bz =
      jacobian1DSim ρ u v w p e Bx By Bz dp_dρ dp_de := by
  rw [jacobian1D_def, mul_sum_three_right, jacobianAdvective_conj,
    jacobianPressure_conj hρ, jacobianMagnetic_conj hρ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, jacobian1DSim]

private noncomputable def jacobian7Reduced (ρ u p e Bx By Bz dp_dρ dp_de : ℝ) :
    Matrix (Fin 7) (Fin 7) ℝ :=
  let a0 := dp_dρ - dp_de * e / ρ
  !![u, 1, 0, 0, 0, 0, 0;
     a0, u, 0, 0, dp_de / ρ, By, Bz;
     0, 0, u, 0, 0, -Bx, 0;
     0, 0, 0, u, 0, 0, -Bx;
     0, e + p / ρ, 0, 0, u, 0, 0;
     0, By / ρ, -(Bx / ρ), 0, 0, u, 0;
     0, Bz / ρ, 0, -(Bx / ρ), 0, 0, u]

private theorem mul_charmatrix_jacobian7Reduced {ρ : ℝ} (hρ : ρ ≠ 0)
    (u p e Bx By Bz dp_dρ dp_de : ℝ) :
    let M7 := jacobian7Reduced ρ u p e Bx By Bz dp_dρ dp_de
    let Y : ℝ[X] := X - C u
    let a0 : ℝ[X] := C (dp_dρ - dp_de * e / ρ)
    let h : ℝ[X] := C (e + p / ρ)
    let d : ℝ[X] := C (dp_de / ρ)
    let cBx : ℝ[X] := C Bx
    let cBy : ℝ[X] := C By
    let cBz : ℝ[X] := C Bz
    let cy : ℝ[X] := C (By / ρ)
    let cz : ℝ[X] := C (Bz / ρ)
    let cx : ℝ[X] := C (Bx / ρ)
    let a2P : ℝ[X] := C (soundSpeedSq dp_dρ dp_de ρ p)
    let ca2P : ℝ[X] := C (alfvenSpeedSq ρ Bx)
    let E : Matrix (Fin 7) (Fin 7) ℝ[X] :=
      !![1, 0, 0, 0, 0, 0, 0;
         a0, Y, 0, 0, d, 0, 0;
         0, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 0, 0;
         0, 0, 0, 0, 1, 0, 0;
         0, 0, -cx, 0, 0, Y, 0;
         0, 0, 0, -cx, 0, 0, Y]
    E * M7.charmatrix =
      !![Y, -1, 0, 0, 0, 0, 0;
         0, Y ^ 2 - a2P, 0, 0, 0, -(Y * cBy), -(Y * cBz);
         0, 0, Y, 0, 0, cBx, 0;
         0, 0, 0, Y, 0, 0, cBx;
         0, -h, 0, 0, Y, 0, 0;
         0, -(Y * cy), 0, 0, 0, Y ^ 2 - ca2P, 0;
         0, -(Y * cz), 0, 0, 0, 0, Y ^ 2 - ca2P] := by
  intro M7 Y a0 h d cBx cBy cBz cy cz cx a2P ca2P E
  have h1 : Y ^ 2 - (a0 + d * h) = Y ^ 2 - a2P := by
    simp only [a0, d, h, a2P, soundSpeedSq_apply, ← map_mul, ← map_add]
    congr 2
    field_simp [hρ]
    ring
  have h2 : Y ^ 2 - cBx * cx = Y ^ 2 - ca2P := by
    simp only [cBx, cx, ca2P, alfvenSpeedSq_apply, ← map_mul]
    congr 2
    field_simp [hρ]
  have hraw : E * M7.charmatrix =
      !![Y, -1, 0, 0, 0, 0, 0;
         0, Y ^ 2 - (a0 + d * h), 0, 0, 0, -(Y * cBy), -(Y * cBz);
         0, 0, Y, 0, 0, cBx, 0;
         0, 0, 0, Y, 0, 0, cBx;
         0, -h, 0, 0, Y, 0, 0;
         0, -(Y * cy), 0, 0, 0, Y ^ 2 - cBx * cx, 0;
         0, -(Y * cz), 0, 0, 0, 0, Y ^ 2 - cBx * cx] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      (simp only [E, M7, jacobian7Reduced, Matrix.mul_apply, Fin.sum_univ_seven,
          Matrix.charmatrix_apply, Matrix.diagonal_apply, Y, a0, h, d, cBx, cBy, cBz, cy, cz, cx,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.cons_val, Fin.reduceEq, ↓reduceIte,
          map_zero, map_one, map_sub, map_add, map_neg, zero_mul, mul_zero, one_mul,
          add_zero, zero_add, sub_zero];
        first | done | ring)
  rw [hraw, h1, h2]

private lemma soundSpeed_magSpeed_aux (ρ Bx By Bz : ℝ) :
    alfvenSpeedSq ρ Bx + (By ^ 2 / ρ + Bz ^ 2 / ρ) = magSpeedSq ρ Bx By Bz := by
  simp only [alfvenSpeedSq_apply, magSpeedSq_apply]
  ring

private lemma byz_mul_div_aux (ρ By Bz : ℝ) :
    By * (By / ρ) + Bz * (Bz / ρ) = By ^ 2 / ρ + Bz ^ 2 / ρ := by
  ring

private theorem charpoly_jacobian7Reduced {ρ : ℝ} (hρ : ρ ≠ 0)
    (u p e Bx By Bz dp_dρ dp_de : ℝ) :
    (jacobian7Reduced ρ u p e Bx By Bz dp_dρ dp_de).charpoly =
      (X - C u) * ((X - C u) ^ 2 - C (alfvenSpeedSq ρ Bx)) *
        ((X - C u) ^ 4 - C (soundSpeedSq dp_dρ dp_de ρ p + magSpeedSq ρ Bx By Bz) *
          (X - C u) ^ 2 + C (soundSpeedSq dp_dρ dp_de ρ p * alfvenSpeedSq ρ Bx)) := by
  let M7 := jacobian7Reduced ρ u p e Bx By Bz dp_dρ dp_de
  let Y : ℝ[X] := X - C u
  let a0 : ℝ[X] := C (dp_dρ - dp_de * e / ρ)
  let h : ℝ[X] := C (e + p / ρ)
  let d : ℝ[X] := C (dp_de / ρ)
  let cBx : ℝ[X] := C Bx
  let cBy : ℝ[X] := C By
  let cBz : ℝ[X] := C Bz
  let cy : ℝ[X] := C (By / ρ)
  let cz : ℝ[X] := C (Bz / ρ)
  let cx : ℝ[X] := C (Bx / ρ)
  let E : Matrix (Fin 7) (Fin 7) ℝ[X] :=
    !![1, 0, 0, 0, 0, 0, 0;
       a0, Y, 0, 0, d, 0, 0;
       0, 0, 1, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0;
       0, 0, 0, 0, 1, 0, 0;
       0, 0, -cx, 0, 0, Y, 0;
       0, 0, 0, -cx, 0, 0, Y]
  let pe : Fin 4 ⊕ Fin 3 ≃ Fin 7 :=
    { toFun := Sum.elim ![0, 2, 3, 4] ![1, 5, 6]
      invFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inl 3,
                  Sum.inr 1, Sum.inr 2]
      left_inv := by intro x; rcases x with x | x <;> fin_cases x <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  have hdetE : E.det = Y ^ 3 := by
    let E' := Matrix.reindex pe.symm pe.symm E
    have hE : E.det = E'.det := (Matrix.det_reindex_self pe.symm E).symm
    let B11 : Matrix (Fin 4) (Fin 4) ℝ[X] := 1
    let B21 : Matrix (Fin 3) (Fin 4) ℝ[X] :=
      !![a0, 0, 0, d; 0, -cx, 0, 0; 0, 0, -cx, 0]
    let B22 : Matrix (Fin 3) (Fin 3) ℝ[X] := Matrix.diagonal (fun _ : Fin 3 ↦ Y)
    have hE' : E' = Matrix.fromBlocks B11 0 B21 B22 := by
      refine Matrix.ext fun i j ↦ ?_
      rcases i with i | i <;> rcases j with j | j <;>
        fin_cases i <;> fin_cases j <;> rfl
    rw [hE, hE', Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
      Matrix.det_diagonal, Fin.prod_univ_three]
    ring
  let Btop : Matrix (Fin 4) (Fin 3) ℝ[X] :=
    !![-1, 0, 0; 0, cBx, 0; 0, 0, cBx; -h, 0, 0]
  let a2P : ℝ[X] := C (soundSpeedSq dp_dρ dp_de ρ p)
  let ca2P : ℝ[X] := C (alfvenSpeedSq ρ Bx)
  let Bbot : Matrix (Fin 3) (Fin 3) ℝ[X] :=
    !![Y ^ 2 - a2P, -(Y * cBy), -(Y * cBz);
       -(Y * cy), Y ^ 2 - ca2P, 0;
       -(Y * cz), 0, Y ^ 2 - ca2P]
  have hmul := mul_charmatrix_jacobian7Reduced hρ u p e Bx By Bz dp_dρ dp_de
  have hprod : Matrix.reindex pe.symm pe.symm (E * M7.charmatrix) =
      Matrix.fromBlocks (Y • (1 : Matrix (Fin 4) (Fin 4) ℝ[X])) Btop 0 Bbot := by
    rw [hmul]
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val, pe, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr, Btop, Bbot, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero];
       first | done | rfl)
  have hdet_bot : Bbot.det =
      (Y ^ 2 - ca2P) *
        (Y ^ 4 - C (soundSpeedSq dp_dρ dp_de ρ p + magSpeedSq ρ Bx By Bz) * Y ^ 2 +
          C (soundSpeedSq dp_dρ dp_de ρ p * alfvenSpeedSq ρ Bx)) := by
    rw [Matrix.det_fin_three]
    simp only [Bbot, Matrix.of_apply, Fin.isValue, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, cons_val_two]
    have hsum : ca2P + C (By ^ 2 / ρ + Bz ^ 2 / ρ) = C (magSpeedSq ρ Bx By Bz) := by
      simp only [ca2P, ← map_add, soundSpeed_magSpeed_aux]
    have hbyz : cBy * cy + cBz * cz = C (By ^ 2 / ρ + Bz ^ 2 / ρ) := by
      simp only [cBy, cy, cBz, cz, ← map_mul, ← map_add, byz_mul_div_aux]
    calc
      (Y ^ 2 - a2P) * (Y ^ 2 - ca2P) * (Y ^ 2 - ca2P) -
          (Y ^ 2 - a2P) * 0 * 0 -
          -(Y * cBy) * -(Y * cy) * (Y ^ 2 - ca2P) +
          -(Y * cBy) * 0 * -(Y * cz) +
          -(Y * cBz) * -(Y * cy) * 0 -
          -(Y * cBz) * (Y ^ 2 - ca2P) * -(Y * cz)
        = (Y ^ 2 - ca2P) * ((Y ^ 2 - a2P) * (Y ^ 2 - ca2P) -
            (cBy * cy + cBz * cz) * Y ^ 2) := by ring
      _ = (Y ^ 2 - ca2P) * (Y ^ 4 - (a2P + ca2P + C (By ^ 2 / ρ + Bz ^ 2 / ρ)) * Y ^ 2 +
            a2P * ca2P) := by
          rw [hbyz]
          ring
      _ = (Y ^ 2 - ca2P) *
            (Y ^ 4 - C (soundSpeedSq dp_dρ dp_de ρ p + magSpeedSq ρ Bx By Bz) * Y ^ 2 +
              C (soundSpeedSq dp_dρ dp_de ρ p * alfvenSpeedSq ρ Bx)) := by
          rw [add_assoc a2P ca2P, hsum]
          simp only [a2P, ca2P, map_add, map_mul]
  have hdet_prod : (E * M7.charmatrix).det =
      Y ^ 3 * (Y * (Y ^ 2 - ca2P) *
        (Y ^ 4 - C (soundSpeedSq dp_dρ dp_de ρ p + magSpeedSq ρ Bx By Bz) * Y ^ 2 +
          C (soundSpeedSq dp_dρ dp_de ρ p * alfvenSpeedSq ρ Bx))) := by
    have hre : (E * M7.charmatrix).det =
        (Matrix.reindex pe.symm pe.symm (E * M7.charmatrix)).det :=
      (Matrix.det_reindex_self pe.symm (E * M7.charmatrix)).symm
    rw [hre, hprod, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, hdet_bot]
    ring
  have hY3_ne : Y ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 fun h0 ↦ ?_
    have hdeg := congrArg Polynomial.natDegree h0
    simp [Y] at hdeg
  refine mul_left_cancel₀ hY3_ne ?_
  calc
    Y ^ 3 * M7.charmatrix.det = E.det * M7.charmatrix.det := by rw [hdetE]
    _ = (E * M7.charmatrix).det := (Matrix.det_mul E M7.charmatrix).symm
    _ = Y ^ 3 * (Y * (Y ^ 2 - ca2P) *
          (Y ^ 4 - C (soundSpeedSq dp_dρ dp_de ρ p + magSpeedSq ρ Bx By Bz) * Y ^ 2 +
            C (soundSpeedSq dp_dρ dp_de ρ p * alfvenSpeedSq ρ Bx))) := hdet_prod

/-- Exact characteristic polynomial of the full 1D ideal MHD Jacobian `jacobian1D` when `ρ ≠ 0`
(`equ:1DMHD`, `§2`, lines 433–451). -/
theorem charpoly_jacobian1D {ρ : ℝ} (hρ : ρ ≠ 0) (u v w p e Bx By Bz dp_dρ dp_de : ℝ) :
    (jacobian1D ρ u v w p e Bx By Bz dp_dρ dp_de).charpoly =
      X * (X - C u) * ((X - C u) ^ 2 - C (alfvenSpeedSq ρ Bx)) *
        ((X - C u) ^ 4 - C (soundSpeedSq dp_dρ dp_de ρ p + magSpeedSq ρ Bx By Bz) *
          (X - C u) ^ 2 + C (soundSpeedSq dp_dρ dp_de ρ p * alfvenSpeedSq ρ Bx)) := by
  let L := primTransformL u v w Bx By Bz
  let Linv := primTransformLinv u v w Bx By Bz
  let J := jacobian1D ρ u v w p e Bx By Bz dp_dρ dp_de
  have hsim : J.charpoly = (jacobian1DSim ρ u v w p e Bx By Bz dp_dρ dp_de).charpoly := by
    rw [← primTransformL_mul_jacobian1D_mul_Linv hρ, mul_assoc, Matrix.charpoly_mul_comm,
      mul_assoc, primTransformLinv_mul_primTransformL, mul_one]
  let p5 : Fin 1 ⊕ Fin 7 ≃ Fin 8 :=
    { toFun := Sum.elim ![5] ![0, 1, 2, 3, 4, 6, 7]
      invFun := ![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4,
                  Sum.inl 0, Sum.inr 5, Sum.inr 6]
      left_inv := by intro x; rcases x with x | x <;> fin_cases x <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  have hre : (jacobian1DSim ρ u v w p e Bx By Bz dp_dρ dp_de).charpoly =
      (Matrix.reindex p5.symm p5.symm (jacobian1DSim ρ u v w p e Bx By Bz dp_dρ dp_de)).charpoly :=
    (Matrix.charpoly_reindex p5.symm _).symm
  let M7 := jacobian7Reduced ρ u p e Bx By Bz dp_dρ dp_de
  let Ccol : Matrix (Fin 7) (Fin 1) ℝ :=
    Matrix.of fun i j ↦ (jacobian1DSim ρ u v w p e Bx By Bz dp_dρ dp_de) (p5 (Sum.inr i)) 5
  have hblk : Matrix.reindex p5.symm p5.symm (jacobian1DSim ρ u v w p e Bx By Bz dp_dρ dp_de) =
      Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 Ccol M7 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> rfl
  change J.charpoly = _
  rw [hsim, hre, hblk, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero, Fintype.card_fin,
    charpoly_jacobian7Reduced hρ]
  ring

/-- Complete 8-eigenvalue characterization `{0, u, u ± c_a, u ± c_f, u ± c_s}` of the full 1D
ideal MHD Jacobian `jacobian1D` when `0 < ρ` and `0 ≤ a^2` (`main.tex`, lines 433–451). -/
theorem isRoot_charpoly_jacobian1D_iff {ρ : ℝ} (hρ : 0 < ρ)
    (u v w p e Bx By Bz dp_dρ dp_de lam : ℝ)
    (ha2 : 0 ≤ soundSpeedSq dp_dρ dp_de ρ p) :
    (jacobian1D ρ u v w p e Bx By Bz dp_dρ dp_de).charpoly.IsRoot lam ↔
      lam = 0 ∨
      lam = u ∨
      lam = u + alfvenSpeed ρ Bx ∨
      lam = u - alfvenSpeed ρ Bx ∨
      lam = u + Real.sqrt (fastMagnetosonicSpeedSq (soundSpeedSq dp_dρ dp_de ρ p) ρ Bx By Bz) ∨
      lam = u - Real.sqrt (fastMagnetosonicSpeedSq (soundSpeedSq dp_dρ dp_de ρ p) ρ Bx By Bz) ∨
      lam = u + Real.sqrt (slowMagnetosonicSpeedSq (soundSpeedSq dp_dρ dp_de ρ p) ρ Bx By Bz) ∨
      lam = u - Real.sqrt (slowMagnetosonicSpeedSq (soundSpeedSq dp_dρ dp_de ρ p) ρ Bx By Bz) := by
  let a2 := soundSpeedSq dp_dρ dp_de ρ p
  let ca := alfvenSpeed ρ Bx
  let cf2 := fastMagnetosonicSpeedSq a2 ρ Bx By Bz
  let cs2 := slowMagnetosonicSpeedSq a2 ρ Bx By Bz
  have hca_sq : ca ^ 2 = alfvenSpeedSq ρ Bx := alfvenSpeed_sq hρ.le Bx
  have hcf_sq : Real.sqrt cf2 ^ 2 = cf2 :=
    Real.sq_sqrt (fastMagnetosonicSpeedSq_nonneg a2 hρ.le Bx By Bz)
  have hcs_sq : Real.sqrt cs2 ^ 2 = cs2 :=
    Real.sq_sqrt (slowMagnetosonicSpeedSq_nonneg ha2 hρ.le Bx By Bz)
  have hvieta_sum : cf2 + cs2 = magSpeedSq ρ Bx By Bz + a2 :=
    fastMagnetosonicSpeedSq_add_slowMagnetosonicSpeedSq a2 ρ Bx By Bz
  have hvieta_mul : cf2 * cs2 = alfvenSpeedSq ρ Bx * a2 :=
    fastMagnetosonicSpeedSq_mul_slowMagnetosonicSpeedSq ha2 hρ.le Bx By Bz
  rw [charpoly_jacobian1D hρ.ne', Polynomial.IsRoot.def, eval_mul, eval_mul, eval_mul,
    eval_X, eval_sub, eval_X, eval_C, eval_sub, eval_pow, eval_sub, eval_X, eval_C, eval_C,
    eval_add, eval_sub, eval_pow, eval_sub, eval_X, eval_C, eval_mul, eval_C, eval_pow,
    eval_sub, eval_X, eval_C, eval_C]
  have hquartic : (lam - u) ^ 4 - (a2 + magSpeedSq ρ Bx By Bz) * (lam - u) ^ 2 +
      a2 * alfvenSpeedSq ρ Bx =
      ((lam - u) ^ 2 - cf2) * ((lam - u) ^ 2 - cs2) := by
    symm
    calc
      ((lam - u) ^ 2 - cf2) * ((lam - u) ^ 2 - cs2)
        = (lam - u) ^ 4 - (cf2 + cs2) * (lam - u) ^ 2 + cf2 * cs2 := by ring
      _ = (lam - u) ^ 4 - (a2 + magSpeedSq ρ Bx By Bz) * (lam - u) ^ 2 +
            a2 * alfvenSpeedSq ρ Bx := by rw [hvieta_sum, hvieta_mul]; ring
  have hfac_ca : (lam - u) ^ 2 - alfvenSpeedSq ρ Bx =
      (lam - (u + ca)) * (lam - (u - ca)) := by linear_combination hca_sq
  have hfac_cf : (lam - u) ^ 2 - cf2 =
      (lam - (u + Real.sqrt cf2)) * (lam - (u - Real.sqrt cf2)) := by
    linear_combination hcf_sq
  have hfac_cs : (lam - u) ^ 2 - cs2 =
      (lam - (u + Real.sqrt cs2)) * (lam - (u - Real.sqrt cs2)) := by
    linear_combination hcs_sq
  change lam * (lam - u) * ((lam - u) ^ 2 - alfvenSpeedSq ρ Bx) *
      ((lam - u) ^ 4 - (a2 + magSpeedSq ρ Bx By Bz) * (lam - u) ^ 2 +
        a2 * alfvenSpeedSq ρ Bx) = 0 ↔ _
  rw [hquartic, hfac_ca, hfac_cf, hfac_cs]
  simp only [mul_eq_zero, sub_eq_zero]
  tauto

end Papers.arxiv_2608_15837
