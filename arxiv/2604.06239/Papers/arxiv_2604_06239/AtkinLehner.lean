module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "The Domb Ap'ery-limit and a
   proof of the Ramanujan Machine conjecture Z2", arXiv:2604.06239,
   https://arxiv.org/abs/2604.06239. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.BolIdentity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Papers.arxiv_2604_06239.ModularParametrization
public import TauCeti.NumberTheory.ModularForms.Degeneracy

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.ModularForms.Basic

/-!
# Atkin–Lehner Involution, Slash Action, Eisenstein Transformations, and Bol's Identity

Formalizes the Atkin–Lehner matrix $W$, the slash operator $f \mid_k M$ for matrices of positive
determinant, the Atkin–Lehner transformation laws for $\xi$, $A$, $E_4(d\tau)$, and $g$, and
Bol's third-order differential intertwining identity from Sections 3 and 5 of Alex Shvets's
paper *"The Domb Apéry-limit and a proof of the Ramanujan Machine conjecture Z2"*
(`arXiv:2604.06239`) under standard Lean axioms:

1. **Atkin–Lehner involution (`dombW`)**: $W = \begin{pmatrix} 3 & -2 \\ 6 & -3 \end{pmatrix}$
   with $\det W = 3$, $W^2 = -3I$, Möbius action $W(\tau) = \frac{3\tau - 2}{6\tau - 3}$, and
   integral matrix factorizations at levels $1, 2, 3, 6$.
2. **Slash operator (`dombSlash`)**: $(f \mid_k M)(\tau) = (\det M)^{k/2}(c\tau + d)^{-k} f(M\tau)$,
   linearity, relation to Mathlib's slash action, even-weight involution under `dombW`, and
   holomorphy preservation.
3. **Atkin–Lehner transformation laws**: action of `dombW` on `dombC2`, `dombC3`, `dombC6`,
   `dombA0`, `dombX0`, `dombD0`, `dombA`, `dombXi`, $E_4(d\tau)$ ($d \in \{1, 2, 3, 6\}$), and
   anti-invariance $g \mid_4 W = -g$.
4. **Bol's identity (`bol_identity_dombW`, `bol_identity_dombW_coord`)**:
   $D^3(F \mid_{-2} W) = (D^3 F) \mid_4 W$ and the coordinate third-derivative form on $\mathbb{H}$.

## Main declarations

- `dombW`, `dombW_det`, `dombW_sq`, `dombW_smul_dombW`, `coe_dombW_smul`.
- `dombSlash`, `dombSlash_def`, `dombSlash_apply`, `dombSlash_eq_sqrt_det_zpow`,
  `dombSlash_two_mul_apply`, `dombSlash_neg_two_apply`, `dombSlash_two_mul_eq_smul_slash`,
  `dombSlash_dombW_involutive`, `dombSlash_mdifferentiable`.
- `dombC2_slash_dombW`, `dombC3_slash_dombW`, `dombC6_slash_dombW`, `dombA_slash_dombW`,
  `dombA_dombW_smul`, `dombXi_dombW_smul`, `E4_slash_dombW`, `E4_scaleGL_two_slash_dombW`,
  `E4_scaleGL_three_slash_dombW`, `E4_scaleGL_six_slash_dombW`, `dombG_slash_dombW`.
- `iterate_normalizedDerivOfComplex_eq_iteratedDeriv`, `bol_identity_dombW`,
  `bol_identity_dombW_coord`.

## Source correspondence

- `domb_apery_lim.tex`, `\eqref{eq:W-def}`:
  `dombW`, `dombW_det`, `dombW_sq`, `coe_dombW_smul`, `dombSlash`.
- `domb_apery_lim.tex`, `\eqref{eq:xi-A-W}` and
  `\eqref{eq:A-slash-W}`:
  `dombXi_dombW_smul`, `dombA_dombW_smul`, `dombA_slash_dombW`.
- `domb_apery_lim.tex`, `\label{lem:E4-transform}` and
  `\eqref{eq:g-anti}`:
  `E4_slash_dombW`, `E4_scaleGL_two_slash_dombW`, `E4_scaleGL_three_slash_dombW`,
  `E4_scaleGL_six_slash_dombW`, `dombG_slash_dombW`.
- `domb_apery_lim.tex`, `\label{lem:bol}` and
  `\eqref{eq:bol-special}`:
  `bol_identity_dombW`, `bol_identity_dombW_coord`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2604_06239

open UpperHalfPlane hiding I
open Complex Real Filter Matrix Matrix.SpecialLinearGroup ModularForm Derivative TauCeti
open scoped Manifold MatrixGroups ModularForm Topology

/-! ### 1. The Atkin–Lehner Involution $W$ and Integral Matrix Factorizations -/

section AtkinLehnerMatrix

/-- The Atkin–Lehner matrix $W = \begin{pmatrix} 3 & -2 \\ 6 & -3 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{R})$ of determinant $3$. -/
def dombW : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 3 | 0, 1 => -2 | 1, 0 => 6 | 1, 1 => -3)
    (by rw [Matrix.det_fin_two]; norm_num)

@[simp] theorem dombW_apply_zero_zero : dombW 0 0 = 3 := by rfl
@[simp] theorem dombW_apply_zero_one : dombW 0 1 = -2 := by rfl
@[simp] theorem dombW_apply_one_zero : dombW 1 0 = 6 := by rfl
@[simp] theorem dombW_apply_one_one : dombW 1 1 = -3 := by rfl

/-- The determinant of `dombW` is $3$. -/
theorem dombW_det : dombW.val.det = 3 := by
  rw [Matrix.det_fin_two]; norm_num [dombW_apply_zero_zero, dombW_apply_zero_one,
    dombW_apply_one_zero, dombW_apply_one_one]

/-- Positivity of `dombW.val.det`. -/
theorem dombW_det_pos : 0 < dombW.val.det := by rw [dombW_det]; norm_num

/-- Positivity of `dombW.det.val`. -/
theorem dombW_det_val_pos : 0 < dombW.det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]; exact dombW_det_pos

@[simp] theorem num_dombW (z : ℂ) : num dombW z = 3 * z - 2 := by
  simp [num, dombW_apply_zero_zero, dombW_apply_zero_one]; ring

@[simp] theorem denom_dombW (z : ℂ) : denom dombW z = 6 * z - 3 := by
  simp [denom, dombW_apply_one_zero, dombW_apply_one_one]; ring

/-- Möbius action of `dombW` on $\mathbb{H}$: $W(\tau) = \frac{3\tau - 2}{6\tau - 3}$. -/
@[simp] theorem coe_dombW_smul (τ : ℍ) :
    ((dombW • τ : ℍ) : ℂ) = (3 * (τ : ℂ) - 2) / (6 * (τ : ℂ) - 3) := by
  rw [coe_smul_of_det_pos dombW_det_val_pos, num_dombW, denom_dombW]

/-- Matrix identity $W^2 = -3 I_2$ in $\mathrm{GL}_2(\mathbb{R})$. -/
theorem dombW_sq :
    dombW ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (-3) (by norm_num)) := by
  rw [sq]; refine Units.ext ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [dombW, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar] <;>
    norm_num

/-- Involutivity of the Möbius action of `dombW` on $\mathbb{H}$: $W(W\tau) = \tau$. -/
@[simp] theorem dombW_smul_dombW (τ : ℍ) : dombW • (dombW • τ) = τ := by
  rw [← mul_smul, ← sq, dombW_sq, glScalar_smul]

private def mkSL2Z (a b c d : ℤ) (hdet : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d, by
    rw [Matrix.det_fin_two]; exact hdet⟩

private def dombGamma1 : SL(2, ℤ) := mkSL2Z 1 (-2) 2 (-3) (by norm_num)
private def dombGamma2 : SL(2, ℤ) := mkSL2Z 1 (-4) 1 (-3) (by norm_num)
private def dombGamma3 : SL(2, ℤ) := mkSL2Z 3 (-2) 2 (-1) (by norm_num)
private def dombGamma6 : SL(2, ℤ) := mkSL2Z 3 (-4) 1 (-1) (by norm_num)

private lemma dombGamma1_one_zero : dombGamma1 1 0 = 2 := rfl
private lemma dombGamma2_one_zero : dombGamma2 1 0 = 1 := rfl
private lemma dombGamma3_one_zero : dombGamma3 1 0 = 2 := rfl
private lemma dombGamma6_one_zero : dombGamma6 1 0 = 1 := rfl
private lemma dombGamma1_one_one : dombGamma1 1 1 = -3 := rfl
private lemma dombGamma2_one_one : dombGamma2 1 1 = -3 := rfl
private lemma dombGamma3_one_one : dombGamma3 1 1 = -1 := rfl
private lemma dombGamma6_one_one : dombGamma6 1 1 = -1 := rfl

private lemma dombW_eq_gamma1_mul_scale3 : dombW = mapGL ℝ dombGamma1 * scaleGL 3 := by
  refine Units.ext ?_; ext i j
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mapGL_coe_matrix]
  fin_cases i <;> fin_cases j <;>
    simp [dombW, dombGamma1, coe_scaleGL] <;> dsimp [SpecialLinearGroup.map, mkSL2Z] <;> norm_num

private lemma scale2_mul_dombW_eq : scaleGL 2 * dombW = mapGL ℝ dombGamma2 * scaleGL 6 := by
  refine Units.ext ?_; ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mapGL_coe_matrix]
  fin_cases i <;> fin_cases j <;>
    simp [dombW, dombGamma2, coe_scaleGL] <;> dsimp [SpecialLinearGroup.map, mkSL2Z] <;> norm_num

private lemma scale3_mul_dombW_eq :
    scaleGL 3 * dombW =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 3 (by norm_num)) *
        mapGL ℝ dombGamma3 := by
  refine Units.ext ?_; ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mapGL_coe_matrix]
  fin_cases i <;> fin_cases j <;>
    simp [dombW, dombGamma3, coe_scaleGL, Matrix.GeneralLinearGroup.coe_scalar] <;>
    dsimp [SpecialLinearGroup.map, mkSL2Z] <;> norm_num

private lemma scale6_mul_dombW_eq :
    scaleGL 6 * dombW =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 3 (by norm_num)) *
        mapGL ℝ dombGamma6 * scaleGL 2 := by
  refine Units.ext ?_; ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mapGL_coe_matrix]
  fin_cases i <;> fin_cases j <;>
    simp [dombW, dombGamma6, coe_scaleGL, Matrix.GeneralLinearGroup.coe_scalar] <;>
    dsimp [SpecialLinearGroup.map, mkSL2Z] <;> norm_num

end AtkinLehnerMatrix

/-! ### 2. The Slash Operator `dombSlash` -/

section DombSlash

/-- Slash operator $(f \mid_k M)(\tau) = (\det M)^{k/2}(c\tau + d)^{-k} f(M\tau)$ for matrices of
positive determinant, with half-weight exponent `(k : ℂ) / 2`. -/
def dombSlash (k : ℤ) (M : GL (Fin 2) ℝ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (M.val.det : ℂ) ^ ((k : ℂ) / 2) * denom M (τ : ℂ) ^ (-k) * f (M • τ)

/-- Function-level unfolding of `dombSlash`. -/
theorem dombSlash_def (k : ℤ) (M : GL (Fin 2) ℝ) (f : ℍ → ℂ) :
    dombSlash k M f = fun τ : ℍ ↦
      (M.val.det : ℂ) ^ ((k : ℂ) / 2) * denom M (τ : ℂ) ^ (-k) * f (M • τ) := by rfl

@[simp, grind =] theorem dombSlash_apply (k : ℤ) (M : GL (Fin 2) ℝ) (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash k M f τ =
      (M.val.det : ℂ) ^ ((k : ℂ) / 2) * denom M (τ : ℂ) ^ (-k) * f (M • τ) := by rfl

/-- For $\det M > 0$ and every weight $k \in \mathbb{Z}$, the determinant factor
$(\det M)^{k/2}$ in `dombSlash` equals $(\sqrt{\det M})^k$. -/
theorem dombSlash_eq_sqrt_det_zpow (k : ℤ) {M : GL (Fin 2) ℝ} (hM : 0 < M.val.det)
    (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash k M f τ =
      ((Real.sqrt M.val.det : ℝ) : ℂ) ^ k * denom M (τ : ℂ) ^ (-k) * f (M • τ) := by
  rw [dombSlash_apply]
  congr 2
  have hcast : ((k : ℂ) / 2) = (((k : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← Complex.ofReal_cpow hM.le, ← Complex.ofReal_zpow]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hM.le]
  congr 1
  ring

/-- For even weights $2m$, `(det M)^((2m : ℂ) / 2)` reduces to the integer power `(det M)^m`. -/
theorem dombSlash_two_mul_apply (m : ℤ) (M : GL (Fin 2) ℝ) (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash (2 * m) M f τ =
      (M.val.det : ℂ) ^ m * denom M (τ : ℂ) ^ (-(2 * m)) * f (M • τ) := by
  rw [dombSlash_apply, show (((2 * m : ℤ) : ℂ) / 2) = (m : ℂ) by push_cast; ring,
    Complex.cpow_intCast]

private lemma dombSlash_two_apply (M : GL (Fin 2) ℝ) (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash 2 M f τ = (M.val.det : ℂ) * denom M (τ : ℂ) ^ (-2 : ℤ) * f (M • τ) := by
  rw [dombSlash_apply, show (((2 : ℤ) : ℂ) / 2) = (1 : ℂ) by norm_num, Complex.cpow_one]

/-- Explicit weight-$-2$ formula $(f \mid_{-2} M)(\tau) = (\det M)^{-1} (c\tau + d)^2 f(M\tau)$. -/
theorem dombSlash_neg_two_apply (M : GL (Fin 2) ℝ) (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash (-2) M f τ = (M.val.det : ℂ)⁻¹ * denom M (τ : ℂ) ^ 2 * f (M • τ) := by
  rw [dombSlash_apply, show (((-2 : ℤ) : ℂ) / 2) = ((-1 : ℤ) : ℂ) by norm_num,
    Complex.cpow_intCast, _root_.zpow_neg_one, show -(-2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]

private lemma dombSlash_four_apply (M : GL (Fin 2) ℝ) (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash 4 M f τ = (M.val.det : ℂ) ^ 2 * denom M (τ : ℂ) ^ (-4 : ℤ) * f (M • τ) := by
  rw [dombSlash_apply, show (((4 : ℤ) : ℂ) / 2) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

/-- Additivity of `dombSlash` in the function argument. -/
theorem dombSlash_add (k : ℤ) (M : GL (Fin 2) ℝ) (f g : ℍ → ℂ) (τ : ℍ) :
    dombSlash k M (f + g) τ = dombSlash k M f τ + dombSlash k M g τ := by simp [mul_add]

/-- Subtraction compatibility of `dombSlash`. -/
theorem dombSlash_sub (k : ℤ) (M : GL (Fin 2) ℝ) (f g : ℍ → ℂ) (τ : ℍ) :
    dombSlash k M (f - g) τ = dombSlash k M f τ - dombSlash k M g τ := by simp [mul_sub]

/-- Scalar multiplication compatibility of `dombSlash`. -/
theorem dombSlash_smul (k : ℤ) (M : GL (Fin 2) ℝ) (c : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash k M (c • f) τ = c * dombSlash k M f τ := by simp; ring

/-- Negation compatibility of `dombSlash`. -/
theorem dombSlash_neg (k : ℤ) (M : GL (Fin 2) ℝ) (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash k M (-f) τ = -dombSlash k M f τ := by simp

/-- Comparison of `dombSlash (2 * m)` with Mathlib's `ModularForm.slash` for $\det M > 0$:
`dombSlash (2 * m) M f τ = (det M)^(1 - m) * (f ∣[2 * m] M) τ`. -/
theorem dombSlash_two_mul_eq_smul_slash (m : ℤ) {M : GL (Fin 2) ℝ} (hM : 0 < M.val.det)
    (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash (2 * m) M f τ = (M.val.det : ℂ) ^ (1 - m) * (f ∣[2 * m] M) τ := by
  have hdet_pos : 0 < M.det.val := by rwa [Matrix.GeneralLinearGroup.val_det_apply]
  have hdet0 : (M.val.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  rw [dombSlash_two_mul_apply, ModularForm.slash_apply,
    UpperHalfPlane.σ, ite_eq_left hdet_pos, ContinuousAlgEquiv.refl_apply,
    Matrix.GeneralLinearGroup.val_det_apply, abs_of_pos hM]
  have hexp : (M.val.det : ℂ) ^ (1 - m) * (M.val.det : ℂ) ^ (2 * m - 1) =
      (M.val.det : ℂ) ^ m := by rw [← zpow_add₀ hdet0]; congr 1; ring
  calc (M.val.det : ℂ) ^ m * denom M (τ : ℂ) ^ (-(2 * m)) * f (M • τ)
      = ((M.val.det : ℂ) ^ (1 - m) * (M.val.det : ℂ) ^ (2 * m - 1)) *
          denom M (τ : ℂ) ^ (-(2 * m)) * f (M • τ) := by rw [hexp]
    _ = _ := by ring

/-- At weight $2$, `dombSlash 2 M` coincides with Mathlib's `∣[2]` for $\det M > 0$. -/
theorem dombSlash_two_eq_slash {M : GL (Fin 2) ℝ} (hM : 0 < M.val.det) (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash 2 M f τ = (f ∣[(2 : ℤ)] M) τ := by
  simpa using dombSlash_two_mul_eq_smul_slash 1 hM f τ

/-- At weight $4$, `dombSlash 4 M` differs from Mathlib's `∣[4]` by $(\det M)^{-1}$ for
$\det M > 0$. -/
theorem dombSlash_four_eq_inv_det_mul_slash {M : GL (Fin 2) ℝ} (hM : 0 < M.val.det)
    (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash 4 M f τ = (M.val.det : ℂ)⁻¹ * (f ∣[(4 : ℤ)] M) τ := by
  simpa [show (1 - 2 : ℤ) = -1 by norm_num] using dombSlash_two_mul_eq_smul_slash 2 hM f τ

/-- Scalar matrices act trivially under `dombSlash (2 * m)` for every $m \in \mathbb{Z}$. -/
theorem dombSlash_scalar_two_mul (m : ℤ) (u : ℝˣ) (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash (2 * m) (Matrix.GeneralLinearGroup.scalar (Fin 2) u) f τ = f τ := by
  rw [dombSlash_two_mul_apply, glScalar_smul, denom_scalar]
  have hdet : (Matrix.GeneralLinearGroup.scalar (Fin 2) u).val.det = (u : ℝ) ^ 2 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.det_scalar]; simp
  have hu : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr u.ne_zero
  rw [hdet]; push_cast
  have hz : ((u : ℂ) ^ 2) ^ m * (u : ℂ) ^ (-(2 * m)) = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hu]; simp [mul_comm]
  rw [hz, one_mul]

/-- Right action composition law for `dombSlash (2 * m)` when $\det B > 0$. -/
theorem dombSlash_mul_of_det_pos (m : ℤ) {A B : GL (Fin 2) ℝ} (hB : 0 < B.val.det)
    (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash (2 * m) (A * B) f τ = dombSlash (2 * m) B (dombSlash (2 * m) A f) τ := by
  rw [dombSlash_two_mul_apply, dombSlash_two_mul_apply, dombSlash_two_mul_apply,
    Units.val_mul, Matrix.det_mul,
    Complex.ofReal_mul, mul_zpow, denom_cocycle_σ A B τ,
    σ_eq_refl_of_det_pos hB, ContinuousAlgEquiv.refl_apply, mul_zpow, mul_smul]; ring

/-- Involutivity of `dombSlash (2 * m) dombW` for every even weight $2m$. -/
theorem dombSlash_dombW_involutive (m : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    dombSlash (2 * m) dombW (dombSlash (2 * m) dombW f) τ = f τ := by
  rw [← dombSlash_mul_of_det_pos m dombW_det_pos, ← sq, dombW_sq, dombSlash_scalar_two_mul]

/-- `dombSlash k M` preserves holomorphy on $\mathbb{H}$ when $\det M > 0$. -/
theorem dombSlash_mdifferentiable (k : ℤ) {M : GL (Fin 2) ℝ} (hM : 0 < M.val.det)
    {f : ℍ → ℂ} (hf : MDiff f) : MDiff (dombSlash k M f) := by
  have hM_pos : 0 < M.det.val := by rwa [Matrix.GeneralLinearGroup.val_det_apply]
  have hden : MDiff (fun τ : ℍ ↦ denom M (τ : ℂ) ^ (-k)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]; intro z hz
    exact ((hasDerivAt_denom_zpow M (-k) ⟨z, hz⟩).differentiableAt.differentiableWithinAt).congr
      (fun w hw ↦ by simp [ofComplex_apply_of_im_pos hw]) (by simp [ofComplex_apply_of_im_pos hz])
  exact (mdifferentiable_const.mul hden).mul (hf.comp (mdifferentiable_smul hM_pos))

end DombSlash

/-! ### 3. Atkin–Lehner Transformations of $c_2, c_3, c_6, A, \xi, E_4, g$ -/

section Transformations

private lemma scaleGL_det_pos (d : ℕ) [NeZero d] : 0 < (scaleGL d).val.det := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, val_det_scaleGL]
  exact Nat.cast_pos.mpr (NeZero.pos d)

private lemma slash_scalar_two (u : ℝˣ) (f : ℍ → ℂ) :
    f ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.scalar (Fin 2) u = f := by
  ext τ
  have hdet : (Matrix.GeneralLinearGroup.scalar (Fin 2) u).det.val = (u : ℝ) ^ 2 := by
    rw [Matrix.GeneralLinearGroup.det_scalar]; simp
  have hpos : 0 < (u : ℝ) ^ 2 := sq_pos_of_ne_zero u.ne_zero
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left (hdet ▸ hpos),
    ContinuousAlgEquiv.refl_apply, glScalar_smul, denom_scalar, hdet, abs_of_pos hpos]
  push_cast; norm_num

private noncomputable def dombE2Correction (τ : ℍ) : ℂ :=
  (1 / (2 * riemannZeta 2)) * (12 * Real.pi * Complex.I / (6 * (τ : ℂ) - 3))

private lemma dombE2Correction_div_three (τ : ℍ) (hne : (2 * (τ : ℂ) - 1) ≠ 0) :
    (1 / (2 * riemannZeta 2)) * (4 * Real.pi * Complex.I / (2 * (τ : ℂ) - 1)) =
      dombE2Correction τ := by
  simp only [dombE2Correction]
  have hsub : (12 : ℂ) * Real.pi * Complex.I / (6 * (τ : ℂ) - 3) =
      4 * Real.pi * Complex.I / (2 * (τ : ℂ) - 1) := by
    rw [show (6 * (τ : ℂ) - 3) = 3 * (2 * (τ : ℂ) - 1) by ring]; field_simp [hne]; ring
  rw [hsub]

private lemma E2_slash_dombW (τ : ℍ) :
    (_root_.EisensteinSeries.E2 ∣[(2 : ℤ)] dombW) τ =
      3 * _root_.EisensteinSeries.E2 (scaleGL 3 • τ) - dombE2Correction τ := by
  rw [dombW_eq_gamma1_mul_scale3, SlashAction.slash_mul]
  change ((_root_.EisensteinSeries.E2 ∣[(2 : ℤ)] dombGamma1) ∣[(2 : ℤ)] scaleGL 3) τ = _
  rw [_root_.EisensteinSeries.E2_slash_action, SlashAction.sub_slash, ModularForm.smul_slash,
    σ_eq_refl_of_det_pos (scaleGL_det_pos 3), ContinuousAlgEquiv.refl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, slash_scaleGL_apply,
    _root_.EisensteinSeries.D2, dombGamma1_one_zero]
  have hden : denom dombGamma1 (scaleGL 3 • τ : ℍ) = 6 * (τ : ℂ) - 3 := by
    change ((dombGamma1 1 0 : ℤ) : ℂ) * ((scaleGL 3 • τ : ℍ) : ℂ) +
      ((dombGamma1 1 1 : ℤ) : ℂ) = 6 * (τ : ℂ) - 3
    rw [coe_scaleGL_smul, dombGamma1_one_zero, dombGamma1_one_one]; push_cast; ring
  rw [hden]; simp only [dombE2Correction]; push_cast; ring

private lemma E2_scale2_slash_dombW (τ : ℍ) :
    ((fun u ↦ (2 : ℂ) * _root_.EisensteinSeries.E2 (scaleGL 2 • u)) ∣[(2 : ℤ)] dombW) τ =
      6 * _root_.EisensteinSeries.E2 (scaleGL 6 • τ) - dombE2Correction τ := by
  have hfun : (fun u ↦ (2 : ℂ) * _root_.EisensteinSeries.E2 (scaleGL 2 • u)) =
      _root_.EisensteinSeries.E2 ∣[(2 : ℤ)] scaleGL 2 := by ext u; simp [slash_scaleGL_apply]
  rw [hfun, ← SlashAction.slash_mul, scale2_mul_dombW_eq, SlashAction.slash_mul]
  change ((_root_.EisensteinSeries.E2 ∣[(2 : ℤ)] dombGamma2) ∣[(2 : ℤ)] scaleGL 6) τ = _
  rw [_root_.EisensteinSeries.E2_slash_action, SlashAction.sub_slash, ModularForm.smul_slash,
    σ_eq_refl_of_det_pos (scaleGL_det_pos 6), ContinuousAlgEquiv.refl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, slash_scaleGL_apply,
    _root_.EisensteinSeries.D2, dombGamma2_one_zero]
  have hden : denom dombGamma2 (scaleGL 6 • τ : ℍ) = 6 * (τ : ℂ) - 3 := by
    change ((dombGamma2 1 0 : ℤ) : ℂ) * ((scaleGL 6 • τ : ℍ) : ℂ) +
      ((dombGamma2 1 1 : ℤ) : ℂ) = 6 * (τ : ℂ) - 3
    rw [coe_scaleGL_smul, dombGamma2_one_zero, dombGamma2_one_one]; push_cast; ring
  rw [hden]; simp only [dombE2Correction]; push_cast; ring

private lemma E2_scale3_slash_dombW (τ : ℍ) :
    ((fun u ↦ (3 : ℂ) * _root_.EisensteinSeries.E2 (scaleGL 3 • u)) ∣[(2 : ℤ)] dombW) τ =
      _root_.EisensteinSeries.E2 τ - dombE2Correction τ := by
  have hfun : (fun u ↦ (3 : ℂ) * _root_.EisensteinSeries.E2 (scaleGL 3 • u)) =
      _root_.EisensteinSeries.E2 ∣[(2 : ℤ)] scaleGL 3 := by ext u; simp [slash_scaleGL_apply]
  rw [hfun, ← SlashAction.slash_mul, scale3_mul_dombW_eq, SlashAction.slash_mul, slash_scalar_two]
  change (_root_.EisensteinSeries.E2 ∣[(2 : ℤ)] dombGamma3) τ = _
  rw [_root_.EisensteinSeries.E2_slash_action]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, _root_.EisensteinSeries.D2,
    dombGamma3_one_zero]
  have hden : denom dombGamma3 (τ : ℂ) = 2 * (τ : ℂ) - 1 := by
    change ((dombGamma3 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((dombGamma3 1 1 : ℤ) : ℂ) = 2 * (τ : ℂ) - 1
    rw [dombGamma3_one_zero, dombGamma3_one_one]; push_cast; ring
  have hne : (2 * (τ : ℂ) - 1) ≠ 0 := hden ▸ denom_ne_zero dombGamma3 τ
  rw [hden, ← dombE2Correction_div_three τ hne]; push_cast; ring

private lemma E2_scale6_slash_dombW (τ : ℍ) :
    ((fun u ↦ (6 : ℂ) * _root_.EisensteinSeries.E2 (scaleGL 6 • u)) ∣[(2 : ℤ)] dombW) τ =
      2 * _root_.EisensteinSeries.E2 (scaleGL 2 • τ) - dombE2Correction τ := by
  have hfun : (fun u ↦ (6 : ℂ) * _root_.EisensteinSeries.E2 (scaleGL 6 • u)) =
      _root_.EisensteinSeries.E2 ∣[(2 : ℤ)] scaleGL 6 := by ext u; simp [slash_scaleGL_apply]
  rw [hfun, ← SlashAction.slash_mul, scale6_mul_dombW_eq, SlashAction.slash_mul,
    SlashAction.slash_mul, slash_scalar_two]
  change ((_root_.EisensteinSeries.E2 ∣[(2 : ℤ)] dombGamma6) ∣[(2 : ℤ)] scaleGL 2) τ = _
  rw [_root_.EisensteinSeries.E2_slash_action, SlashAction.sub_slash, ModularForm.smul_slash,
    σ_eq_refl_of_det_pos (scaleGL_det_pos 2), ContinuousAlgEquiv.refl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, slash_scaleGL_apply,
    _root_.EisensteinSeries.D2, dombGamma6_one_zero]
  have hden : denom dombGamma6 (scaleGL 2 • τ : ℍ) = 2 * (τ : ℂ) - 1 := by
    change ((dombGamma6 1 0 : ℤ) : ℂ) * ((scaleGL 2 • τ : ℍ) : ℂ) +
      ((dombGamma6 1 1 : ℤ) : ℂ) = 2 * (τ : ℂ) - 1
    rw [coe_scaleGL_smul, dombGamma6_one_zero, dombGamma6_one_one]; push_cast; ring
  have hne : (2 * (τ : ℂ) - 1) ≠ 0 := hden ▸ denom_ne_zero dombGamma6 (scaleGL 2 • τ)
  rw [hden, ← dombE2Correction_div_three τ hne]; push_cast; ring

/-- Action of `dombW` at weight $2$ on `dombC2`: $(c_2 \mid_2 W)(\tau) = c_6(\tau) - c_3(\tau)$. -/
theorem dombC2_slash_dombW (τ : ℍ) :
    dombSlash 2 dombW (⇑dombC2) τ = dombC6 τ - dombC3 τ := by
  have hcoe : (⇑dombC2 : ℍ → ℂ) = _root_.EisensteinSeries.E2 -
      fun u ↦ (2 : ℂ) * _root_.EisensteinSeries.E2 (scaleGL 2 • u) := by
    ext u; simp [dombC2_apply, TauCeti.EisensteinSeries.correctedE2_apply]
  rw [dombSlash_two_eq_slash dombW_det_pos, hcoe, SlashAction.sub_slash, Pi.sub_apply,
    E2_slash_dombW, E2_scale2_slash_dombW, dombC3_apply, dombC6_apply,
    TauCeti.EisensteinSeries.correctedE2_apply, TauCeti.EisensteinSeries.correctedE2_apply]
  push_cast; ring

/-- Action of `dombW` at weight $2$ on `dombC3`: $(c_3 \mid_2 W)(\tau) = -c_3(\tau)$. -/
theorem dombC3_slash_dombW (τ : ℍ) : dombSlash 2 dombW (⇑dombC3) τ = -dombC3 τ := by
  have hcoe : (⇑dombC3 : ℍ → ℂ) = _root_.EisensteinSeries.E2 -
      fun u ↦ (3 : ℂ) * _root_.EisensteinSeries.E2 (scaleGL 3 • u) := by
    ext u; simp [dombC3_apply, TauCeti.EisensteinSeries.correctedE2_apply]
  rw [dombSlash_two_eq_slash dombW_det_pos, hcoe, SlashAction.sub_slash, Pi.sub_apply,
    E2_slash_dombW, E2_scale3_slash_dombW, ← hcoe, dombC3_apply,
    TauCeti.EisensteinSeries.correctedE2_apply]; push_cast; ring

/-- Action of `dombW` at weight $2$ on `dombC6`: $(c_6 \mid_2 W)(\tau) = c_2(\tau) - c_3(\tau)$. -/
theorem dombC6_slash_dombW (τ : ℍ) :
    dombSlash 2 dombW (⇑dombC6) τ = dombC2 τ - dombC3 τ := by
  have hcoe : (⇑dombC6 : ℍ → ℂ) = _root_.EisensteinSeries.E2 -
      fun u ↦ (6 : ℂ) * _root_.EisensteinSeries.E2 (scaleGL 6 • u) := by
    ext u; simp [dombC6_apply, TauCeti.EisensteinSeries.correctedE2_apply]
  rw [dombSlash_two_eq_slash dombW_det_pos, hcoe, SlashAction.sub_slash, Pi.sub_apply,
    E2_slash_dombW, E2_scale6_slash_dombW, dombC2_apply, dombC3_apply,
    TauCeti.EisensteinSeries.correctedE2_apply, TauCeti.EisensteinSeries.correctedE2_apply]
  push_cast; ring

/-- Anti-invariance of `dombA0` under `dombW` at weight $2$. -/
theorem dombA0_slash_dombW (τ : ℍ) : dombSlash 2 dombW (⇑dombA0) τ = -dombA0 τ := by
  have hcoe : (⇑dombA0 : ℍ → ℂ) =
      (1 / 3 : ℂ) • (⇑dombC2) + (1 / 6 : ℂ) • (⇑dombC3) - (1 / 3 : ℂ) • (⇑dombC6) := by
    ext u; simp [dombA0_apply]
  rw [hcoe, dombSlash_sub, dombSlash_add, dombSlash_smul, dombSlash_smul, dombSlash_smul,
    dombC2_slash_dombW, dombC3_slash_dombW, dombC6_slash_dombW, ← hcoe, dombA0_apply]; ring

/-- Anti-invariance of `dombX0` under `dombW` at weight $2$. -/
theorem dombX0_slash_dombW (τ : ℍ) : dombSlash 2 dombW (⇑dombX0) τ = -dombX0 τ := by
  have hcoe : (⇑dombX0 : ℍ → ℂ) =
      (1 / 48 : ℂ) • (⇑dombC2 + (2 : ℂ) • ⇑dombC3 - ⇑dombC6) := by
    ext u; simp [dombX0_apply]
  rw [hcoe, dombSlash_smul, dombSlash_sub, dombSlash_add, dombSlash_smul,
    dombC2_slash_dombW, dombC3_slash_dombW, dombC6_slash_dombW, ← hcoe, dombX0_apply]; ring

/-- Invariance of `dombD0` under `dombW` at weight $2$. -/
theorem dombD0_slash_dombW (τ : ℍ) : dombSlash 2 dombW (⇑dombD0) τ = dombD0 τ := by
  have hcoe : (⇑dombD0 : ℍ → ℂ) =
      (1 / 4 : ℂ) • (-(⇑dombC2) + ⇑dombC3 - ⇑dombC6) := by
    ext u; simp [dombD0_apply]
  rw [hcoe, dombSlash_smul, dombSlash_sub, dombSlash_add, dombSlash_neg,
    dombC2_slash_dombW, dombC3_slash_dombW, dombC6_slash_dombW, ← hcoe, dombD0_apply]; ring

/-- Weight-$2$ Atkin–Lehner anti-invariance $(A \mid_2 W)(\tau) = -A(\tau)$. -/
theorem dombA_slash_dombW (τ : ℍ) : dombSlash 2 dombW dombA τ = -dombA τ := by
  have hfun : dombA = ⇑dombA0 := funext dombA_eq_dombA0; rw [hfun, dombA0_slash_dombW]

/-- Pointwise Atkin–Lehner transformation $A(W\tau) = -\frac{(6\tau - 3)^2}{3} A(\tau)$. -/
theorem dombA_dombW_smul (τ : ℍ) :
    dombA (dombW • τ) = -((6 * (τ : ℂ) - 3) ^ 2 / 3) * dombA τ := by
  have hs := dombA_slash_dombW τ
  rw [dombSlash_two_apply, dombW_det, denom_dombW,
    show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast] at hs
  have hden : (6 * (τ : ℂ) - 3) ≠ 0 := by simpa [denom_dombW] using denom_ne_zero dombW τ
  push_cast at hs; field_simp [hden] at hs ⊢; linear_combination hs

/-- Atkin–Lehner invariance $\xi(W\tau) = \xi(\tau)$ on $\mathbb{H}$. -/
theorem dombXi_dombW_smul (τ : ℍ) : dombXi (dombW • τ) = dombXi τ := by
  rw [dombXi_eq_dombX0_div_dombA, dombXi_eq_dombX0_div_dombA]
  have hX := dombX0_slash_dombW τ
  have hden : (6 * (τ : ℂ) - 3) ≠ 0 := by simpa [denom_dombW] using denom_ne_zero dombW τ
  have hA0 : dombA τ ≠ 0 := dombA_ne_zero τ
  rw [dombSlash_two_apply, dombW_det, denom_dombW,
    show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast] at hX
  push_cast at hX
  have hX' : dombX0 (dombW • τ) = -((6 * (τ : ℂ) - 3) ^ 2 / 3) * dombX0 τ := by
    field_simp [hden] at hX ⊢; linear_combination hX
  rw [hX', dombA_dombW_smul τ]
  have hfac : -((6 * (τ : ℂ) - 3) ^ 2 / 3) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hden) (by norm_num))
  field_simp [hfac, hA0]

/-- Action of `dombW` on $E_4$: $(E_4 \mid_4 W)(\tau) = 9 E_4(3\tau)$. -/
theorem E4_slash_dombW (τ : ℍ) :
    dombSlash 4 dombW (⇑E₄) τ = 9 * E₄ (scaleGL 3 • τ) := by
  have hE4 : (⇑E₄ : ℍ → ℂ) ∣[(4 : ℤ)] mapGL ℝ dombGamma1 = ⇑E₄ :=
    E₄.slash_action_eq' _ ⟨dombGamma1, rfl⟩
  rw [dombSlash_four_eq_inv_det_mul_slash dombW_det_pos, dombW_det,
    dombW_eq_gamma1_mul_scale3, SlashAction.slash_mul, hE4, slash_scaleGL_apply]
  push_cast; ring

/-- Action of `dombW` on $E_4(2\tau)$: $(E_4(2\,\cdot) \mid_4 W)(\tau) = 9 E_4(6\tau)$. -/
theorem E4_scaleGL_two_slash_dombW (τ : ℍ) :
    dombSlash 4 dombW (fun u ↦ E₄ (scaleGL 2 • u)) τ = 9 * E₄ (scaleGL 6 • τ) := by
  have hfun : (fun u ↦ E₄ (scaleGL 2 • u)) =
      (2 : ℂ) ^ (-(3 : ℤ)) • ((⇑E₄ : ℍ → ℂ) ∣[(4 : ℤ)] scaleGL 2) := by
    simpa using (smul_slash_scaleGL_eq (d := 2) (4 : ℤ) (⇑E₄)).symm
  have hE4 : (⇑E₄ : ℍ → ℂ) ∣[(4 : ℤ)] mapGL ℝ dombGamma2 = ⇑E₄ :=
    E₄.slash_action_eq' _ ⟨dombGamma2, rfl⟩
  rw [dombSlash_four_eq_inv_det_mul_slash dombW_det_pos, dombW_det, hfun,
    ModularForm.smul_slash, σ_eq_refl_of_det_pos dombW_det_pos, ContinuousAlgEquiv.refl_apply,
    Pi.smul_apply, smul_eq_mul, ← SlashAction.slash_mul, scale2_mul_dombW_eq,
    SlashAction.slash_mul, hE4, slash_scaleGL_apply]
  push_cast; ring

/-- Action of `dombW` on $E_4(3\tau)$: $(E_4(3\,\cdot) \mid_4 W)(\tau) = \frac{1}{9} E_4(\tau)$. -/
theorem E4_scaleGL_three_slash_dombW (τ : ℍ) :
    dombSlash 4 dombW (fun u ↦ E₄ (scaleGL 3 • u)) τ = (1 / 9 : ℂ) * E₄ τ := by
  have hfun : (fun u ↦ 9 * E₄ (scaleGL 3 • u)) = dombSlash 4 dombW (⇑E₄) :=
    funext fun u ↦ (E4_slash_dombW u).symm
  have hinv := dombSlash_dombW_involutive 2 (⇑E₄) τ
  change dombSlash 4 dombW (dombSlash 4 dombW (⇑E₄)) τ = E₄ τ at hinv; rw [← hfun] at hinv
  have hsm : dombSlash 4 dombW (fun u ↦ 9 * E₄ (scaleGL 3 • u)) τ =
      9 * dombSlash 4 dombW (fun u ↦ E₄ (scaleGL 3 • u)) τ := by
    simpa [smul_eq_mul] using dombSlash_smul 4 dombW (9 : ℂ) (fun u ↦ E₄ (scaleGL 3 • u)) τ
  rw [hsm] at hinv; linear_combination (1 / 9 : ℂ) * hinv

/-- Action of `dombW` on $E_4(6\tau)$:
$(E_4(6\,\cdot) \mid_4 W)(\tau) = \frac{1}{9} E_4(2\tau)$. -/
theorem E4_scaleGL_six_slash_dombW (τ : ℍ) :
    dombSlash 4 dombW (fun u ↦ E₄ (scaleGL 6 • u)) τ = (1 / 9 : ℂ) * E₄ (scaleGL 2 • τ) := by
  have hfun : (fun u ↦ 9 * E₄ (scaleGL 6 • u)) =
      dombSlash 4 dombW (fun v ↦ E₄ (scaleGL 2 • v)) :=
    funext fun u ↦ (E4_scaleGL_two_slash_dombW u).symm
  have hinv := dombSlash_dombW_involutive 2 (fun v ↦ E₄ (scaleGL 2 • v)) τ
  change dombSlash 4 dombW (dombSlash 4 dombW (fun v ↦ E₄ (scaleGL 2 • v))) τ =
    E₄ (scaleGL 2 • τ) at hinv
  rw [← hfun] at hinv
  have hsm : dombSlash 4 dombW (fun u ↦ 9 * E₄ (scaleGL 6 • u)) τ =
      9 * dombSlash 4 dombW (fun u ↦ E₄ (scaleGL 6 • u)) τ := by
    simpa [smul_eq_mul] using dombSlash_smul 4 dombW (9 : ℂ) (fun u ↦ E₄ (scaleGL 6 • u)) τ
  rw [hsm] at hinv; linear_combination (1 / 9 : ℂ) * hinv

/-- Weight-$4$ Atkin–Lehner anti-invariance $(g \mid_4 W)(\tau) = -g(\tau)$. -/
theorem dombG_slash_dombW (τ : ℍ) : dombSlash 4 dombW dombG τ = -dombG τ := by
  have hcoe : dombG = (1 / 240 : ℂ) • ((⇑E₄ : ℍ → ℂ) - (fun u ↦ E₄ (scaleGL 2 • u)) -
      (9 : ℂ) • (fun u ↦ E₄ (scaleGL 3 • u)) + (9 : ℂ) • (fun u ↦ E₄ (scaleGL 6 • u))) := by
    ext u; simp [dombG_apply, div_eq_inv_mul]
  rw [hcoe, dombSlash_smul, dombSlash_add, dombSlash_sub, dombSlash_sub, dombSlash_smul,
    dombSlash_smul, E4_slash_dombW, E4_scaleGL_two_slash_dombW,
    E4_scaleGL_three_slash_dombW, E4_scaleGL_six_slash_dombW, ← hcoe, dombG_apply]; ring

end Transformations

/-! ### 4. Bol's Identity for `dombW` -/

section BolIdentity

/-- Relation between iterated normalized derivatives $D^n F$ on $\mathbb{H}$ and complex
`iteratedDeriv n (F ∘ ofComplex)`: $D^n F(\tau) = (2\pi i)^{-n} F^{(n)}(\tau)$. -/
theorem iterate_normalizedDerivOfComplex_eq_iteratedDeriv {F : ℍ → ℂ} (hF : MDiff F) (n : ℕ)
    (τ : ℍ) :
    D^[n] F τ = (2 * Real.pi * Complex.I)⁻¹ ^ n * iteratedDeriv n (F ∘ ofComplex) (τ : ℂ) := by
  induction n generalizing τ with
  | zero => simp
  | succ n ih =>
    have han : ∀ m : ℕ, AnalyticAt ℂ (iteratedDeriv m (F ∘ ofComplex)) (τ : ℂ) := fun m ↦ by
      induction m with
      | zero => simpa using TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hF τ.im_pos
      | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv
    rw [Function.iterate_succ_apply', normalizedDerivOfComplex]
    have hev : (D^[n] F) ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)]
        fun w : ℂ ↦ (2 * Real.pi * Complex.I)⁻¹ ^ n * iteratedDeriv n (F ∘ ofComplex) w := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw]; exact ih ⟨w, hw⟩
    rw [hev.deriv_eq, deriv_const_mul _ (han n).differentiableAt, ← iteratedDeriv_succ]; ring

/-- Bol's identity in $q$-derivative form: $D^3(F \mid_{-2} W)(\tau) = ((D^3 F) \mid_4 W)(\tau)$
for every holomorphic function $F$ on $\mathbb{H}$. -/
theorem bol_identity_dombW {F : ℍ → ℂ} (hF : MDiff F) (τ : ℍ) :
    D^[3] (dombSlash (-2) dombW F) τ = dombSlash 4 dombW (D^[3] F) τ := by
  have hrel : dombSlash (-2) dombW F =
      (3 : ℂ)⁻¹ • fun w : ℍ ↦ denom dombW (w : ℂ) ^ 2 * F (dombW • w) := by
    ext w
    rw [dombSlash_neg_two_apply, dombW_det, Pi.smul_apply, smul_eq_mul]
    push_cast; simp [mul_assoc]
  have hmd : MDiff (fun w : ℍ ↦ denom dombW (w : ℂ) ^ 2 * F (dombW • w)) :=
    ((UpperHalfPlane.mdifferentiable_denom dombW).pow 2).mul
      (hF.comp (UpperHalfPlane.mdifferentiable_smul dombW_det_val_pos))
  rw [hrel, Derivative.iterate_normalizedDerivOfComplex_smul _ hmd 3, Pi.smul_apply,
    smul_eq_mul, Derivative.bol_identity_moebius hF 2 dombW_det_pos τ, dombW_det,
    dombSlash_four_apply, dombW_det]
  push_cast; ring

/-- Bol's identity in coordinate third-derivative form on $\mathbb{H}$:
$\frac{\mathrm{d}^3}{\mathrm{d}\tau^3}\!\left(\frac{(6\tau - 3)^2}{3} F(W\tau)\right) =
\frac{9}{(6\tau - 3)^4} F^{(3)}(W\tau)$. -/
theorem bol_identity_dombW_coord {F : ℍ → ℂ} (hF : MDiff F) (τ : ℍ) :
    iteratedDeriv 3
        (fun w : ℂ ↦ ((6 * w - 3) ^ 2 / 3) * (F ∘ ofComplex) ((3 * w - 2) / (6 * w - 3)))
        (τ : ℂ) =
      (9 / (6 * (τ : ℂ) - 3) ^ 4) *
        iteratedDeriv 3 (F ∘ ofComplex) ((dombW • τ : ℍ) : ℂ) := by
  have hbol := bol_identity_dombW hF τ
  have hmd_slash : MDiff (dombSlash (-2) dombW F) :=
    dombSlash_mdifferentiable (-2) dombW_det_pos hF
  rw [iterate_normalizedDerivOfComplex_eq_iteratedDeriv hmd_slash 3 τ,
    dombSlash_four_apply,
    iterate_normalizedDerivOfComplex_eq_iteratedDeriv hF 3 (dombW • τ),
    dombW_det, denom_dombW] at hbol
  have hev : (dombSlash (-2) dombW F) ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)]
      fun w : ℂ ↦ ((6 * w - 3) ^ 2 / 3) * (F ∘ ofComplex) ((3 * w - 2) / (6 * w - 3)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have hsm : dombW • (⟨w, hw⟩ : ℍ) = ofComplex ((3 * w - 2) / (6 * w - 3)) := by
      have hcoe : ((dombW • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) = (3 * w - 2) / (6 * w - 3) :=
        coe_dombW_smul ⟨w, hw⟩
      have him : 0 < ((3 * w - 2) / (6 * w - 3)).im :=
        hcoe ▸ (dombW • (⟨w, hw⟩ : ℍ)).im_pos
      rw [ofComplex_apply_of_im_pos him]; exact UpperHalfPlane.ext hcoe
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw, dombSlash_neg_two_apply,
      dombW_det, denom_dombW, hsm, Function.comp_apply]
    congr 1; push_cast; norm_num; ring
  rw [hev.iteratedDeriv_eq 3] at hbol
  have hc : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ 3 ≠ 0 :=
    pow_ne_zero 3 (inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]))
  have hpow4 : (6 * (τ : ℂ) - 3) ^ (-4 : ℤ) = ((6 * (τ : ℂ) - 3) ^ 4)⁻¹ := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast]
  have hbol' : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ 3 *
        iteratedDeriv 3
          (fun w : ℂ ↦ ((6 * w - 3) ^ 2 / 3) * (F ∘ ofComplex) ((3 * w - 2) / (6 * w - 3)))
          (τ : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ 3 *
        ((9 / (6 * (τ : ℂ) - 3) ^ 4) *
          iteratedDeriv 3 (F ∘ ofComplex) ((dombW • τ : ℍ) : ℂ)) := by
    rw [hbol, hpow4]; norm_num; ring
  exact mul_left_cancel₀ hc hbol'

end BolIdentity

end Papers.arxiv_2604_06239

end
