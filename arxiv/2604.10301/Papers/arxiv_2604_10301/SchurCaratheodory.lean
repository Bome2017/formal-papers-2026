module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Shobhit Kumar, "The
   second and third Hankel determinants for certain convex subclass of functions",
   arXiv:2604.10301, https://arxiv.org/abs/2604.10301v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur
import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Hankel Determinants and Fourth-Order Schur–Carathéodory Parameterizations

This module formalizes the Hankel determinant definitions and identities, holomorphic
Taylor-coefficient calculus rules on `Metric.ball (0 : ℂ) 1`, and the fourth-order Schur and
Carathéodory coefficient parameterizations used in Vasudevarao Allu and Shobhit Kumar,
*The second and third Hankel determinants for certain convex subclass of functions*
(`arXiv:2604.10301`).

## Main declarations

- `Papers.arxiv_2604_10301.taylorCoeffZero_const`,
  `Papers.arxiv_2604_10301.taylorCoeffZero_const_mul`,
  `Papers.arxiv_2604_10301.taylorCoeffZero_add`,
  `Papers.arxiv_2604_10301.taylorCoeffZero_sub`,
  `Papers.arxiv_2604_10301.taylorCoeffZero_mul`,
  `Papers.arxiv_2604_10301.taylorCoeffZero_deriv`,
  `Papers.arxiv_2604_10301.taylorCoeffZero_mul_id`,
  `Papers.arxiv_2604_10301.taylorCoeffZero_comp_mul`: Cauchy product, differentiation, index
  shift, linearity, and scaling formulas for `Complex.taylorCoeffZero` on `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_2604_10301.hankelMatrix`, `Papers.arxiv_2604_10301.hankelDet`,
  `Papers.arxiv_2604_10301.secondHankelDet`, `Papers.arxiv_2604_10301.thirdHankelDet`: the
  `q × q` Hankel matrix `H_q(n)`, general Hankel determinant, Fekete–Szegő determinant `H_2(2)`,
  and third Hankel determinant `H_3(1)`.
- `Papers.arxiv_2604_10301.secondHankelDet_eq`,
  `Papers.arxiv_2604_10301.thirdHankelDet_eq`,
  `Papers.arxiv_2604_10301.thirdHankelDet_eq_of_normalized`,
  `Papers.arxiv_2604_10301.secondHankelDet_of_coeff_scale`,
  `Papers.arxiv_2604_10301.thirdHankelDet_of_coeff_scale`: closed-form expansions of `H_2(2)` and
  `H_3(1)` and their rotational/scaling covariance laws.
- `Papers.arxiv_2604_10301.exists_schur_fourth_order_repr`,
  `Papers.arxiv_2604_10301.exists_schur_fourth_order_of_im_zero`: Prokhorov–Szynal fourth-order
  Schur coefficient parameterization of `(c₂, c₃, c₄)` for Schwarz functions in general and under
  `(Complex.taylorCoeffZero ω 1).im = 0`.
- `Papers.arxiv_2604_10301.norm_taylorCoeffZero_one_le_two`,
  `Papers.arxiv_2604_10301.cayleySchwarzMap_taylorCoeffZero_rel`,
  `Papers.arxiv_2604_10301.exists_caratheodory_fourth_order_repr`,
  `Papers.arxiv_2604_10301.exists_caratheodory_fourth_order_of_im_zero`: Carathéodory first
  coefficient bound, fourth-order Cayley–Schwarz Taylor recurrence, and the Libera–Złotkiewicz /
  Kwon–Lecko–Sim fourth-order Carathéodory parameterization of `(p₂, p₃, p₄)`.

## Source correspondence

In `Bern_Con_quad.tex`:

- Eq. (3.1) (lines 440–449): `Papers.arxiv_2604_10301.hankelMatrix`,
  `Papers.arxiv_2604_10301.hankelMatrix_def`, `Papers.arxiv_2604_10301.hankelMatrix_apply`,
  `Papers.arxiv_2604_10301.hankelDet`, `Papers.arxiv_2604_10301.hankelDet_def`.
- Eq. (3.2) (lines 451–453): `Papers.arxiv_2604_10301.secondHankelDet`,
  `Papers.arxiv_2604_10301.secondHankelDet_def`, `Papers.arxiv_2604_10301.secondHankelDet_eq`,
  `Papers.arxiv_2604_10301.secondHankelDet_of_coeff_scale`.
- Eq. (3.3) (lines 455–463): `Papers.arxiv_2604_10301.thirdHankelDet`,
  `Papers.arxiv_2604_10301.thirdHankelDet_def`, `Papers.arxiv_2604_10301.thirdHankelDet_eq`,
  `Papers.arxiv_2604_10301.thirdHankelDet_eq_of_normalized`,
  `Papers.arxiv_2604_10301.thirdHankelDet_of_coeff_scale`.
- Lemma 3.1 (lines 472–485): `Papers.arxiv_2604_10301.norm_taylorCoeffZero_one_le_two`,
  `Papers.arxiv_2604_10301.cayleySchwarzMap_taylorCoeffZero_rel`,
  `Papers.arxiv_2604_10301.exists_caratheodory_fourth_order_repr`,
  `Papers.arxiv_2604_10301.exists_caratheodory_fourth_order_of_im_zero`.
- Lemma 3.3 (lines 811–833): `Papers.arxiv_2604_10301.exists_schur_fourth_order_repr`,
  `Papers.arxiv_2604_10301.exists_schur_fourth_order_of_im_zero`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2604_10301

/-! ### Holomorphic Taylor-coefficient calculus on the open unit disc -/

section TaylorCalculus

/-- Taylor coefficients at `0` of a constant function `fun _ ↦ c`. -/
theorem taylorCoeffZero_const (c : ℂ) (n : ℕ) :
    Complex.taylorCoeffZero (fun _ ↦ c) n = if n = 0 then c else 0 := by
  rw [Complex.taylorCoeffZero_def, iteratedDeriv_const]
  split_ifs with hn
  · subst hn; simp
  · simp

/-- Taylor coefficients at `0` commute with scalar multiplication `z ↦ c * f z`. -/
theorem taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ c * f z) n = c * Complex.taylorCoeffZero f n := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_const_mul_field,
    mul_div_assoc]

/-- Taylor coefficients at `0` of a sum of functions holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_add {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ u z + v z) n =
      Complex.taylorCoeffZero u n + Complex.taylorCoeffZero v n := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hcu : ContDiffAt ℂ n u 0 := (hu.analyticAt h0).contDiffAt
  have hcv : ContDiffAt ℂ n v 0 := (hv.analyticAt h0).contDiffAt
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def,
    iteratedDeriv_fun_add hcu hcv, add_div]

/-- Taylor coefficients at `0` of a difference of functions holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_sub {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ u z - v z) n =
      Complex.taylorCoeffZero u n - Complex.taylorCoeffZero v n := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hcu : ContDiffAt ℂ n u 0 := (hu.analyticAt h0).contDiffAt
  have hcv : ContDiffAt ℂ n v 0 := (hv.analyticAt h0).contDiffAt
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def,
    iteratedDeriv_fun_sub hcu hcv, sub_div]

/-- **Cauchy product formula for Taylor coefficients at `0`.** For `u, v : ℂ → ℂ` complex
differentiable on `Metric.ball (0 : ℂ) 1`, the `n`-th Taylor coefficient of `z ↦ u z * v z` equals
`∑ k ∈ Finset.range (n + 1), taylorCoeffZero u k * taylorCoeffZero v (n - k)`. -/
theorem taylorCoeffZero_mul {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ u z * v z) n =
      ∑ k ∈ Finset.range (n + 1),
        Complex.taylorCoeffZero u k * Complex.taylorCoeffZero v (n - k) := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hcu : ContDiffAt ℂ n u 0 := (hu.analyticAt h0).contDiffAt
  have hcv : ContDiffAt ℂ n v 0 := (hv.analyticAt h0).contDiffAt
  rw [Complex.taylorCoeffZero_def, iteratedDeriv_fun_mul hcu hcv, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac : ((n.factorial : ℕ) : ℂ) =
      (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  have hnf : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : (((n - k).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, div_mul_div_comm,
    div_eq_div_iff hnf (mul_ne_zero hkf hnkf), hfac]
  ring

/-- **Taylor coefficient of `deriv f` at `0`.** For `f : ℂ → ℂ` complex differentiable on
`Metric.ball (0 : ℂ) 1`, `taylorCoeffZero (deriv f) n = (n + 1) * taylorCoeffZero f (n + 1)`. -/
theorem taylorCoeffZero_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (deriv f) n =
      ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 1) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0
  have hcd : ContDiffAt ℂ (n + 1) f 0 := (hf.analyticAt hnhds).contDiffAt
  have hcd' : ContDiffAt ℂ n (deriv f) 0 := ((hf.deriv isOpen_ball).analyticAt hnhds).contDiffAt
  have hev : derivWithin f (Metric.ball 0 1) =ᶠ[𝓝[Metric.ball 0 1] (0 : ℂ)] deriv f :=
    (Filter.eventually_of_mem hnhds fun z hz ↦
      (hf.differentiableAt (isOpen_ball.mem_nhds hz)).derivWithin
        (isOpen_ball.uniqueDiffWithinAt hz)).filter_mono nhdsWithin_le_nhds
  have hit : iteratedDeriv n (deriv f) 0 = iteratedDeriv (n + 1) f 0 := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv isOpen_ball.uniqueDiffOn hcd' h0,
      ← iteratedDerivWithin_eq_iteratedDeriv isOpen_ball.uniqueDiffOn hcd h0,
      iteratedDerivWithin_succ']
    exact (hev.iteratedDerivWithin_eq
      ((hf.differentiableAt hnhds).derivWithin (isOpen_ball.uniqueDiffWithinAt h0))).symm
  have hnf : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsnf : (((n + 1).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, hit, mul_div_assoc',
    div_eq_div_iff hnf hsnf, Nat.factorial_succ]
  push_cast
  ring

/-- **Index-shift formula for multiplication by `z`.** For `g : ℂ → ℂ` complex differentiable on
`Metric.ball (0 : ℂ) 1`, `taylorCoeffZero (fun z ↦ z * g z) (n + 1) = taylorCoeffZero g n`. -/
theorem taylorCoeffZero_mul_id {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ z * g z) (n + 1) = Complex.taylorCoeffZero g n := by
  have hid : DifferentiableOn ℂ (fun z : ℂ ↦ z) (Metric.ball 0 1) := differentiableOn_id
  rw [taylorCoeffZero_mul hid hg (n + 1),
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · rw [Complex.taylorCoeffZero_one, deriv_id'', one_mul, Nat.add_sub_cancel]
  · intro k _ hk1
    rw [Complex.taylorCoeffZero_def, iteratedDeriv_fun_id_zero, ite_eq_right_iff.mpr fun h ↦
      False.elim (hk1 h), zero_div, zero_mul]

/-- **Scaling and rotation law for Taylor coefficients at `0`.** For `f : ℂ → ℂ` complex
differentiable on `Metric.ball (0 : ℂ) 1` and `‖u‖ ≤ 1`,
`taylorCoeffZero (fun z ↦ f (u * z)) n = u ^ n * taylorCoeffZero f n`. -/
theorem taylorCoeffZero_comp_mul {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ f (u * z)) n = u ^ n * Complex.taylorCoeffZero f n := by
  refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z ↦ f (u * z))
    (a := fun k ↦ u ^ k * Complex.taylorCoeffZero f k) (fun z hz ↦ ?_) n
  have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    calc
      ‖u‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
      _ < 1 := by simpa only [one_mul] using mem_ball_zero_iff.mp hz
  exact (Complex.hasSum_taylorCoeffZero_mul_pow hf huz).congr_fun fun k ↦ by
    rw [mul_pow]
    ring

end TaylorCalculus

/-! ### Hankel matrices, Hankel determinants, and rotational scaling -/

section HankelDeterminants

/-- The `q × q` Hankel matrix `H_q(n)` of Taylor coefficients at `0` of `f : ℂ → ℂ`, whose `(i, j)`
entry is `Complex.taylorCoeffZero f (n + i + j)`. -/
noncomputable def hankelMatrix (q n : ℕ) (f : ℂ → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦ Complex.taylorCoeffZero f (n + (i : ℕ) + (j : ℕ))

/-- Definitional formula for `hankelMatrix`. -/
theorem hankelMatrix_def (q n : ℕ) (f : ℂ → ℂ) :
    hankelMatrix q n f =
      Matrix.of fun i j : Fin q ↦ Complex.taylorCoeffZero f (n + (i : ℕ) + (j : ℕ)) := by rfl

/-- Entry evaluation formula for `hankelMatrix`. -/
@[simp, grind =]
theorem hankelMatrix_apply (q n : ℕ) (f : ℂ → ℂ) (i j : Fin q) :
    hankelMatrix q n f i j = Complex.taylorCoeffZero f (n + (i : ℕ) + (j : ℕ)) := by rfl

/-- The `q`-th Hankel determinant `H_q(n)` of `f : ℂ → ℂ` starting at index `n`. -/
noncomputable def hankelDet (q n : ℕ) (f : ℂ → ℂ) : ℂ :=
  (hankelMatrix q n f).det

/-- Definitional formula for `hankelDet`. -/
theorem hankelDet_def (q n : ℕ) (f : ℂ → ℂ) :
    hankelDet q n f = (hankelMatrix q n f).det := by rfl

/-- The second Hankel (Fekete–Szegő) determinant `H_2(2)` of `f : ℂ → ℂ`. -/
noncomputable def secondHankelDet (f : ℂ → ℂ) : ℂ :=
  hankelDet 2 2 f

/-- Definitional formula for `secondHankelDet`. -/
theorem secondHankelDet_def (f : ℂ → ℂ) :
    secondHankelDet f = hankelDet 2 2 f := by rfl

/-- Explicit expansion `H_2(2) = a_2 a_4 - a_3 ^ 2` of `secondHankelDet`. -/
theorem secondHankelDet_eq (f : ℂ → ℂ) :
    secondHankelDet f =
      Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 4 -
        Complex.taylorCoeffZero f 3 ^ 2 := by
  rw [secondHankelDet_def, hankelDet_def, Matrix.det_fin_two]
  simp only [hankelMatrix_apply, Fin.val_zero, Fin.val_one]
  ring

/-- The third Hankel determinant `H_3(1)` of `f : ℂ → ℂ`. -/
noncomputable def thirdHankelDet (f : ℂ → ℂ) : ℂ :=
  hankelDet 3 1 f

/-- Definitional formula for `thirdHankelDet`. -/
theorem thirdHankelDet_def (f : ℂ → ℂ) :
    thirdHankelDet f = hankelDet 3 1 f := by rfl

/-- Cofactor expansion of `thirdHankelDet` along the first row for an arbitrary `f : ℂ → ℂ`. -/
theorem thirdHankelDet_eq (f : ℂ → ℂ) :
    thirdHankelDet f =
      Complex.taylorCoeffZero f 1 *
          (Complex.taylorCoeffZero f 3 * Complex.taylorCoeffZero f 5 -
            Complex.taylorCoeffZero f 4 ^ 2) -
        Complex.taylorCoeffZero f 2 *
          (Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 5 -
            Complex.taylorCoeffZero f 3 * Complex.taylorCoeffZero f 4) +
        Complex.taylorCoeffZero f 3 *
          (Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 4 -
            Complex.taylorCoeffZero f 3 ^ 2) := by
  rw [thirdHankelDet_def, hankelDet_def, Matrix.det_fin_three]
  simp only [hankelMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Normalized cofactor expansion of `thirdHankelDet` when `f ∈ Complex.IsNormalizedAnalytic`
(`a_1 = 1`): `H_3(1) = a_3 (a_2 a_4 - a_3 ^ 2) - a_4 (a_4 - a_2 a_3) + a_5 (a_3 - a_2 ^ 2)`. -/
theorem thirdHankelDet_eq_of_normalized {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    thirdHankelDet f =
      Complex.taylorCoeffZero f 3 *
          (Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 4 -
            Complex.taylorCoeffZero f 3 ^ 2) -
        Complex.taylorCoeffZero f 4 *
          (Complex.taylorCoeffZero f 4 -
            Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3) +
        Complex.taylorCoeffZero f 5 *
          (Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2) := by
  rw [thirdHankelDet_eq, hf.taylorCoeffZero_eq_one]
  ring

/-- Homogeneous degree-`4` covariance of `secondHankelDet` under Taylor-coefficient scaling
`g_k = u ^ (k - 1) * f_k` (`1 ≤ k`). -/
theorem secondHankelDet_of_coeff_scale {f g : ℂ → ℂ} {u : ℂ}
    (h : ∀ k : ℕ, 1 ≤ k →
      Complex.taylorCoeffZero g k = u ^ (k - 1) * Complex.taylorCoeffZero f k) :
    secondHankelDet g = u ^ 4 * secondHankelDet f := by
  rw [secondHankelDet_eq, secondHankelDet_eq, h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  ring

/-- Homogeneous degree-`6` covariance of `thirdHankelDet` under Taylor-coefficient scaling
`g_k = u ^ (k - 1) * f_k` (`1 ≤ k`). -/
theorem thirdHankelDet_of_coeff_scale {f g : ℂ → ℂ} {u : ℂ}
    (h : ∀ k : ℕ, 1 ≤ k →
      Complex.taylorCoeffZero g k = u ^ (k - 1) * Complex.taylorCoeffZero f k) :
    thirdHankelDet g = u ^ 6 * thirdHankelDet f := by
  rw [thirdHankelDet_eq, thirdHankelDet_eq, h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide)]
  ring

end HankelDeterminants

/-! ### Prokhorov–Szynal fourth-order Schur parameterization -/

section SchurFourthOrder

private lemma isSchwarzMap_dslope_taylorCoeffZero {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) ∧
      dslope ω 0 0 = Complex.taylorCoeffZero ω 1 ∧
      ∀ k : ℕ, Complex.taylorCoeffZero ω (k + 1) = Complex.taylorCoeffZero (dslope ω 0) k := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hψ0 : dslope ω 0 0 = Complex.taylorCoeffZero ω 1 := by
    rw [dslope_same, Complex.taylorCoeffZero_one]
  have hω_eq : ∀ z : ℂ, ω z = z * dslope ω 0 z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  refine ⟨hψ_diff, hψ0, fun k ↦ ?_⟩
  conv_lhs => rw [show ω = fun z ↦ z * dslope ω 0 z from funext hω_eq]
  exact taylorCoeffZero_mul_id hψ_diff k

private lemma isSchwarzMap_coeff_eq_zero_of_norm_one {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω)
    (hnorm : ‖Complex.taylorCoeffZero ω 1‖ = 1) {n : ℕ} (hn : 2 ≤ n) :
    Complex.taylorCoeffZero ω n = 0 := by
  obtain ⟨hψ_diff, hψ0, hshift⟩ := isSchwarzMap_dslope_taylorCoeffZero hω
  have hismax : IsMaxOn (norm ∘ dslope ω 0) (Metric.ball 0 1) 0 := fun z hz ↦ by
    change ‖dslope ω 0 z‖ ≤ ‖dslope ω 0 0‖
    rw [hψ0, hnorm]
    exact hω.norm_dslope_le_one hz
  have hconst : Set.EqOn (dslope ω 0) (Function.const ℂ (dslope ω 0 0)) (Metric.ball 0 1) :=
    Complex.eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 = (k + 1) + 1 by omega, hshift (k + 1),
    Complex.taylorCoeffZero_congr_ball hconst (k + 1),
    show Function.const ℂ (dslope ω 0 0) = fun _ ↦ dslope ω 0 0 from rfl, taylorCoeffZero_const]
  simp

private lemma isSchwarzMap_moebius_step_two_three_four {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω)
    (hlt : ‖Complex.taylorCoeffZero ω 1‖ < 1) :
    ∃ g : ℂ → ℂ, Complex.IsSchwarzMap g ∧
      Complex.taylorCoeffZero ω 2 =
        ((1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2 : ℝ) : ℂ) * Complex.taylorCoeffZero g 1 ∧
      Complex.taylorCoeffZero ω 3 =
        ((1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2 : ℝ) : ℂ) *
          (Complex.taylorCoeffZero g 2 -
            starRingEnd ℂ (Complex.taylorCoeffZero ω 1) * Complex.taylorCoeffZero g 1 ^ 2) ∧
      Complex.taylorCoeffZero ω 4 =
        ((1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2 : ℝ) : ℂ) *
          ((starRingEnd ℂ (Complex.taylorCoeffZero ω 1)) ^ 2 * Complex.taylorCoeffZero g 1 ^ 3 -
            2 * starRingEnd ℂ (Complex.taylorCoeffZero ω 1) * Complex.taylorCoeffZero g 1 *
              Complex.taylorCoeffZero g 2 +
            Complex.taylorCoeffZero g 3) := by
  obtain ⟨hψ_diff, hψ0, hshift⟩ := isSchwarzMap_dslope_taylorCoeffZero hω
  let ψ : ℂ → ℂ := dslope ω 0
  let c₁ : ℂ := Complex.taylorCoeffZero ω 1
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_maps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z := fun w hw ↦ by
      change ‖ψ w‖ ≤ ‖ψ z‖
      rw [hmax]
      exact hω.norm_dslope_le_one hw
    have hconst : Set.EqOn ψ (Function.const ℂ (ψ z)) (Metric.ball 0 1) :=
      Complex.eq_const_of_exists_max hψ_diff hz hismax
    have hnorm0 : ‖ψ 0‖ = 1 := by rw [hconst h0]; exact hmax
    rw [show ψ 0 = c₁ from hψ0] at hnorm0
    linarith
  let g : ℂ → ℂ := (fun w ↦ (w - c₁) / (1 - starRingEnd ℂ c₁ * w)) ∘ ψ
  have hg : Complex.IsSchwarzMap g := Complex.isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hlt).comp hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hlt).comp hψ_maps, by
        simp [g, ψ, c₁]⟩
  let F : ℂ → ℂ := fun z ↦ ψ z - c₁
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := hψ_diff.sub (differentiableOn_const c₁)
  have hF0 : Complex.taylorCoeffZero F 0 = 0 := by
    rw [Complex.taylorCoeffZero_zero]; dsimp only [F]; rw [show ψ 0 = c₁ from hψ0, sub_self]
  have hFk : ∀ k : ℕ, 1 ≤ k → Complex.taylorCoeffZero F k = Complex.taylorCoeffZero ω (k + 1) :=
    fun k hk ↦ by
      rw [hshift k, taylorCoeffZero_sub hψ_diff (differentiableOn_const c₁) k,
        taylorCoeffZero_const, ite_eq_right_iff.mpr (by omega), sub_zero]
  let s₁ : ℂ := ((1 - ‖c₁‖ ^ 2 : ℝ) : ℂ)
  have hs₁_eq : 1 - starRingEnd ℂ c₁ * c₁ = s₁ := by
    rw [Complex.conj_mul']
    dsimp only [s₁]
    push_cast
    rfl
  have hrec_on : Set.EqOn F (fun z ↦ s₁ * g z - starRingEnd ℂ c₁ * (F z * g z))
      (Metric.ball 0 1) := fun z hz ↦ by
    have hψz : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
    have hden_ne : 1 - starRingEnd ℂ c₁ * ψ z ≠ 0 := by
      have hprod_lt : ‖starRingEnd ℂ c₁ * ψ z‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        nlinarith [norm_nonneg c₁, norm_nonneg (ψ z)]
      intro h0_den
      have h1 : starRingEnd ℂ c₁ * ψ z = 1 := by linear_combination -h0_den
      have hn : ‖starRingEnd ℂ c₁ * ψ z‖ = 1 := by rw [h1, norm_one]
      linarith
    have hmul : g z * (1 - starRingEnd ℂ c₁ * ψ z) = F z :=
      div_mul_cancel₀ (ψ z - c₁) hden_ne
    dsimp only [F] at hmul ⊢
    rw [← hs₁_eq]
    linear_combination -hmul
  have hg0 : Complex.taylorCoeffZero g 0 = 0 := hg.taylorCoeffZero_zero
  have hs₁g_diff : DifferentiableOn ℂ (fun z ↦ s₁ * g z) (Metric.ball 0 1) :=
    fun z hz ↦ (hg.differentiableOn z hz).const_mul s₁
  have hc₁Fg_diff :
      DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ c₁ * (F z * g z)) (Metric.ball 0 1) :=
    fun z hz ↦ ((hF_diff z hz).mul (hg.differentiableOn z hz)).const_mul (starRingEnd ℂ c₁)
  have hrec_coeff : ∀ n : ℕ,
      Complex.taylorCoeffZero F n =
        s₁ * Complex.taylorCoeffZero g n -
          starRingEnd ℂ c₁ * ∑ k ∈ Finset.range (n + 1),
            Complex.taylorCoeffZero F k * Complex.taylorCoeffZero g (n - k) := fun n ↦ by
    rw [Complex.taylorCoeffZero_congr_ball hrec_on n,
      taylorCoeffZero_sub hs₁g_diff hc₁Fg_diff n,
      taylorCoeffZero_const_mul, taylorCoeffZero_const_mul,
      taylorCoeffZero_mul hF_diff hg.differentiableOn n]
  have hc₂ : Complex.taylorCoeffZero ω 2 = s₁ * Complex.taylorCoeffZero g 1 := by
    have h1 := hrec_coeff 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_self, hF0, hg0, zero_mul, mul_zero] at h1
    rw [← hFk 1 le_rfl, h1]
    ring
  have hc₃ : Complex.taylorCoeffZero ω 3 =
      s₁ * (Complex.taylorCoeffZero g 2 - starRingEnd ℂ c₁ * Complex.taylorCoeffZero g 1 ^ 2) := by
    have h2 := hrec_coeff 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_self, hF0, hg0, zero_mul, mul_zero] at h2
    rw [← hFk 2 (by decide), h2, hFk 1 le_rfl, hc₂]
    ring
  have hc₄ : Complex.taylorCoeffZero ω 4 =
      s₁ * ((starRingEnd ℂ c₁) ^ 2 * Complex.taylorCoeffZero g 1 ^ 3 -
        2 * starRingEnd ℂ c₁ * Complex.taylorCoeffZero g 1 * Complex.taylorCoeffZero g 2 +
        Complex.taylorCoeffZero g 3) := by
    have h3 := hrec_coeff 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_self, hF0, hg0, zero_mul, mul_zero] at h3
    rw [← hFk 3 (by decide), h3, hFk 1 le_rfl, hFk 2 (by decide), hc₂, hc₃]
    ring
  exact ⟨g, hg, hc₂, hc₃, hc₄⟩

private lemma isSchwarzMap_exists_third_order_repr {g : ℂ → ℂ} (hg : Complex.IsSchwarzMap g) :
    ∃ η ρ : ℂ, ‖η‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧
      Complex.taylorCoeffZero g 2 =
        ((1 - ‖Complex.taylorCoeffZero g 1‖ ^ 2 : ℝ) : ℂ) * η ∧
      Complex.taylorCoeffZero g 3 =
        ((1 - ‖Complex.taylorCoeffZero g 1‖ ^ 2 : ℝ) : ℂ) *
          (((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ -
            starRingEnd ℂ (Complex.taylorCoeffZero g 1) * η ^ 2) := by
  have hg1_le : ‖Complex.taylorCoeffZero g 1‖ ≤ 1 := hg.norm_taylorCoeffZero_le_one 1
  rcases hg1_le.eq_or_lt with hg1_eq | hg1_lt
  · refine ⟨0, 0, by norm_num, by norm_num, ?_, ?_⟩
    · rw [isSchwarzMap_coeff_eq_zero_of_norm_one hg hg1_eq (by decide), mul_zero]
    · rw [isSchwarzMap_coeff_eq_zero_of_norm_one hg hg1_eq (by decide)]
      ring
  · have hg1_lt' : ‖deriv g 0‖ < 1 := by rwa [← Complex.taylorCoeffZero_one]
    obtain ⟨h, hh, _, _, hg2, hg3⟩ := hg.exists_schur_coeff_two_three_repr hg1_lt'
    obtain ⟨η, ρ, hη, hρ, hh1, hh2⟩ := hh.exists_deriv_and_second_repr
    refine ⟨η, ρ, hη, hρ, ?_, ?_⟩
    · rw [Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_one, hg2, hh1]
      push_cast
      ring
    · rw [Complex.taylorCoeffZero_three, Complex.taylorCoeffZero_one, hg3, hh1, hh2]
      push_cast
      ring

/-- **Prokhorov–Szynal fourth-order Schur parameterization (complex first coefficient).** For every
Schwarz map `ω ∈ Complex.IsSchwarzMap`, there exist `γ, η, ρ : ℂ` in the closed unit disc
(`‖γ‖ ≤ 1`, `‖η‖ ≤ 1`, `‖ρ‖ ≤ 1`) parameterizing the second, third, and fourth Taylor coefficients
`c₂, c₃, c₄` in terms of `c₁ = Complex.taylorCoeffZero ω 1`. -/
theorem exists_schur_fourth_order_repr {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    ∃ γ η ρ : ℂ, ‖γ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧
      Complex.taylorCoeffZero ω 2 =
        ((1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2 : ℝ) : ℂ) * γ ∧
      Complex.taylorCoeffZero ω 3 =
        ((1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2 : ℝ) : ℂ) *
          (η * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) -
            starRingEnd ℂ (Complex.taylorCoeffZero ω 1) * γ ^ 2) ∧
      Complex.taylorCoeffZero ω 4 =
        ((1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2 : ℝ) : ℂ) *
          ((starRingEnd ℂ (Complex.taylorCoeffZero ω 1)) ^ 2 * γ ^ 3 -
            ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) *
              (2 * starRingEnd ℂ (Complex.taylorCoeffZero ω 1) * γ * η +
                starRingEnd ℂ γ * η ^ 2) +
            ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ) := by
  have hc₁_le : ‖Complex.taylorCoeffZero ω 1‖ ≤ 1 := hω.norm_taylorCoeffZero_le_one 1
  rcases hc₁_le.eq_or_lt with hc₁_eq | hc₁_lt
  · refine ⟨0, 0, 0, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [isSchwarzMap_coeff_eq_zero_of_norm_one hω hc₁_eq (by decide), mul_zero]
    · rw [isSchwarzMap_coeff_eq_zero_of_norm_one hω hc₁_eq (by decide)]
      ring
    · rw [isSchwarzMap_coeff_eq_zero_of_norm_one hω hc₁_eq (by decide)]
      ring
  · obtain ⟨g, hg, hc₂, hc₃, hc₄⟩ := isSchwarzMap_moebius_step_two_three_four hω hc₁_lt
    obtain ⟨η, ρ, hη, hρ, hg₂, hg₃⟩ := isSchwarzMap_exists_third_order_repr hg
    refine ⟨Complex.taylorCoeffZero g 1, η, ρ, hg.norm_taylorCoeffZero_le_one 1, hη, hρ,
      hc₂, ?_, ?_⟩
    · rw [hc₃, hg₂]
      ring
    · rw [hc₄, hg₂, hg₃]
      ring

/-- **Prokhorov–Szynal fourth-order Schur parameterization for real first coefficient.** For every
Schwarz map `ω ∈ Complex.IsSchwarzMap` with `(Complex.taylorCoeffZero ω 1).im = 0`, there exist
`γ, η, ρ : ℂ` with `‖γ‖ ≤ 1`, `‖η‖ ≤ 1`, and `‖ρ‖ ≤ 1` expressing `c₂, c₃, c₄` as unconjugated
polynomials in `c₁ = Complex.taylorCoeffZero ω 1`. -/
theorem exists_schur_fourth_order_of_im_zero {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω)
    (him : (Complex.taylorCoeffZero ω 1).im = 0) :
    ∃ γ η ρ : ℂ, ‖γ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧
      Complex.taylorCoeffZero ω 2 =
        (1 - Complex.taylorCoeffZero ω 1 ^ 2) * γ ∧
      Complex.taylorCoeffZero ω 3 =
        (1 - Complex.taylorCoeffZero ω 1 ^ 2) *
          (η * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) - Complex.taylorCoeffZero ω 1 * γ ^ 2) ∧
      Complex.taylorCoeffZero ω 4 =
        (1 - Complex.taylorCoeffZero ω 1 ^ 2) *
          (Complex.taylorCoeffZero ω 1 ^ 2 * γ ^ 3 -
            ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) *
              (2 * Complex.taylorCoeffZero ω 1 * γ * η + starRingEnd ℂ γ * η ^ 2) +
            ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ) := by
  obtain ⟨γ, η, ρ, hγ, hη, hρ, hc₂, hc₃, hc₄⟩ := exists_schur_fourth_order_repr hω
  let c₁ : ℂ := Complex.taylorCoeffZero ω 1
  have hre : c₁ = (c₁.re : ℂ) := by
    have h := (Complex.re_add_im c₁).symm
    dsimp only [c₁] at h ⊢
    simpa only [him, Complex.ofReal_zero, zero_mul, add_zero] using h
  have hconj : starRingEnd ℂ c₁ = c₁ := by
    conv_lhs => rw [hre, Complex.conj_ofReal]
    exact hre.symm
  have hsq : ((1 - ‖c₁‖ ^ 2 : ℝ) : ℂ) = 1 - c₁ ^ 2 := by
    have hns : ‖c₁‖ ^ 2 = c₁.re ^ 2 := by
      conv_lhs => rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hns, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← hre]
  change ∃ γ' η' ρ' : ℂ, ‖γ'‖ ≤ 1 ∧ ‖η'‖ ≤ 1 ∧ ‖ρ'‖ ≤ 1 ∧
    Complex.taylorCoeffZero ω 2 = (1 - c₁ ^ 2) * γ' ∧
    Complex.taylorCoeffZero ω 3 =
      (1 - c₁ ^ 2) * (η' * ((1 - ‖γ'‖ ^ 2 : ℝ) : ℂ) - c₁ * γ' ^ 2) ∧
    Complex.taylorCoeffZero ω 4 =
      (1 - c₁ ^ 2) * (c₁ ^ 2 * γ' ^ 3 -
        ((1 - ‖γ'‖ ^ 2 : ℝ) : ℂ) * (2 * c₁ * γ' * η' + starRingEnd ℂ γ' * η' ^ 2) +
        ((1 - ‖γ'‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖η'‖ ^ 2 : ℝ) : ℂ) * ρ')
  refine ⟨γ, η, ρ, hγ, hη, hρ, ?_, ?_, ?_⟩
  · simpa only [c₁, hsq] using hc₂
  · simpa only [c₁, hsq, hconj] using hc₃
  · simpa only [c₁, hsq, hconj] using hc₄

end SchurFourthOrder

/-! ### Libera–Złotkiewicz / Kwon–Lecko–Sim fourth-order Carathéodory parameterization -/

section CaratheodoryFourthOrder

/-- **Carathéodory first-coefficient bound.** Every `p ∈ Complex.IsNormalizedCaratheodory` satisfies
`‖Complex.taylorCoeffZero p 1‖ ≤ 2`. -/
theorem norm_taylorCoeffZero_one_le_two {p : ℂ → ℂ} (hp : Complex.IsNormalizedCaratheodory p) :
    ‖Complex.taylorCoeffZero p 1‖ ≤ 2 := by
  simpa only [Complex.taylorCoeffZero_def] using
    hp.norm_iteratedDeriv_zero_div_factorial_le (n := 1) le_rfl

/-- **Fourth-order Cayley–Schwarz Taylor recurrence.** For `p ∈ Complex.IsNormalizedCaratheodory`
and `ω := Complex.cayleySchwarzMap p`, `ω` belongs to `Complex.IsSchwarzMap` and the first four
Taylor coefficients of `p` are expressed polynomially in those of `ω`. -/
theorem cayleySchwarzMap_taylorCoeffZero_rel {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    let ω := Complex.cayleySchwarzMap p
    Complex.IsSchwarzMap ω ∧
      Complex.taylorCoeffZero p 1 = 2 * Complex.taylorCoeffZero ω 1 ∧
      Complex.taylorCoeffZero p 2 =
        2 * Complex.taylorCoeffZero ω 2 + 2 * Complex.taylorCoeffZero ω 1 ^ 2 ∧
      Complex.taylorCoeffZero p 3 =
        2 * Complex.taylorCoeffZero ω 3 +
          4 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
          2 * Complex.taylorCoeffZero ω 1 ^ 3 ∧
      Complex.taylorCoeffZero p 4 =
        2 * Complex.taylorCoeffZero ω 4 +
          4 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 3 +
          2 * Complex.taylorCoeffZero ω 2 ^ 2 +
          6 * Complex.taylorCoeffZero ω 1 ^ 2 * Complex.taylorCoeffZero ω 2 +
          2 * Complex.taylorCoeffZero ω 1 ^ 4 := by
  intro ω
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  have hω : Complex.IsSchwarzMap ω := Complex.isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦
      mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)), hω0⟩
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (Complex.isNormalizedCaratheodory_iff.mp hp).2
  let P : ℂ → ℂ := fun z ↦ p z - 1
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) := hp_diff.sub (differentiableOn_const 1)
  have hP0 : Complex.taylorCoeffZero P 0 = 0 := by
    rw [Complex.taylorCoeffZero_zero]; dsimp only [P]; rw [hp0, sub_self]
  have hPk : ∀ k : ℕ, 1 ≤ k → Complex.taylorCoeffZero P k = Complex.taylorCoeffZero p k :=
    fun k hk ↦ by
      rw [taylorCoeffZero_sub hp_diff (differentiableOn_const 1) k, taylorCoeffZero_const,
        ite_eq_right_iff.mpr (by omega), sub_zero]
  have hω_c0 : Complex.taylorCoeffZero ω 0 = 0 := hω.taylorCoeffZero_zero
  have hrel_on : Set.EqOn P (fun z ↦ 2 * ω z + P z * ω z) (Metric.ball 0 1) := fun z hz ↦ by
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    have hmul : p z * (1 - ω z) = 1 + ω z := by
      rw [hp_eq z hz]
      exact div_mul_cancel₀ (1 + ω z) h1ω
    dsimp only [P]
    linear_combination hmul
  have h2ω_diff : DifferentiableOn ℂ (fun z ↦ 2 * ω z) (Metric.ball 0 1) :=
    fun z hz ↦ (hω_diff z hz).const_mul 2
  have hPω_diff : DifferentiableOn ℂ (fun z ↦ P z * ω z) (Metric.ball 0 1) :=
    fun z hz ↦ (hP_diff z hz).mul (hω_diff z hz)
  have hrel_coeff : ∀ n : ℕ,
      Complex.taylorCoeffZero P n =
        2 * Complex.taylorCoeffZero ω n +
          ∑ k ∈ Finset.range (n + 1),
            Complex.taylorCoeffZero P k * Complex.taylorCoeffZero ω (n - k) := fun n ↦ by
    rw [Complex.taylorCoeffZero_congr_ball hrel_on n,
      taylorCoeffZero_add h2ω_diff hPω_diff n,
      taylorCoeffZero_const_mul, taylorCoeffZero_mul hP_diff hω_diff n]
  have hp₁ : Complex.taylorCoeffZero p 1 = 2 * Complex.taylorCoeffZero ω 1 := by
    have h1 := hrel_coeff 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_self, hP0, hω_c0, zero_mul, mul_zero] at h1
    rw [← hPk 1 le_rfl, h1]
    ring
  have hp₂ : Complex.taylorCoeffZero p 2 =
      2 * Complex.taylorCoeffZero ω 2 + 2 * Complex.taylorCoeffZero ω 1 ^ 2 := by
    have h2 := hrel_coeff 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_self, hP0, hω_c0, zero_mul, mul_zero] at h2
    rw [← hPk 2 (by decide), h2, hPk 1 le_rfl, hp₁]
    ring
  have hp₃ : Complex.taylorCoeffZero p 3 =
      2 * Complex.taylorCoeffZero ω 3 +
        4 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        2 * Complex.taylorCoeffZero ω 1 ^ 3 := by
    have h3 := hrel_coeff 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_self, hP0, hω_c0, zero_mul, mul_zero] at h3
    rw [← hPk 3 (by decide), h3, hPk 1 le_rfl, hPk 2 (by decide), hp₁, hp₂]
    ring
  have hp₄ : Complex.taylorCoeffZero p 4 =
      2 * Complex.taylorCoeffZero ω 4 +
        4 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 3 +
        2 * Complex.taylorCoeffZero ω 2 ^ 2 +
        6 * Complex.taylorCoeffZero ω 1 ^ 2 * Complex.taylorCoeffZero ω 2 +
        2 * Complex.taylorCoeffZero ω 1 ^ 4 := by
    have h4 := hrel_coeff 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_self, hP0, hω_c0, zero_mul, mul_zero] at h4
    rw [← hPk 4 (by decide), h4, hPk 1 le_rfl, hPk 2 (by decide), hPk 3 (by decide), hp₁, hp₂,
      hp₃]
    ring
  exact ⟨hω, hp₁, hp₂, hp₃, hp₄⟩

/-- **Libera–Złotkiewicz / Kwon–Lecko–Sim fourth-order Carathéodory parameterization (complex first
coefficient).** For every `p ∈ Complex.IsNormalizedCaratheodory`, there exist `γ, η, ρ : ℂ` in the
closed unit disc (`‖γ‖ ≤ 1`, `‖η‖ ≤ 1`, `‖ρ‖ ≤ 1`) parameterizing `2 p₂`, `4 p₃`, and `8 p₄` in
terms of `p₁ = Complex.taylorCoeffZero p 1` and `starRingEnd ℂ p₁`. -/
theorem exists_caratheodory_fourth_order_repr {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    ∃ γ η ρ : ℂ, ‖γ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧
      2 * Complex.taylorCoeffZero p 2 =
        Complex.taylorCoeffZero p 1 ^ 2 +
          γ * ((4 - ‖Complex.taylorCoeffZero p 1‖ ^ 2 : ℝ) : ℂ) ∧
      4 * Complex.taylorCoeffZero p 3 =
        Complex.taylorCoeffZero p 1 ^ 3 +
          2 * ((4 - ‖Complex.taylorCoeffZero p 1‖ ^ 2 : ℝ) : ℂ) *
            Complex.taylorCoeffZero p 1 * γ -
          ((4 - ‖Complex.taylorCoeffZero p 1‖ ^ 2 : ℝ) : ℂ) *
            starRingEnd ℂ (Complex.taylorCoeffZero p 1) * γ ^ 2 +
          2 * ((4 - ‖Complex.taylorCoeffZero p 1‖ ^ 2 : ℝ) : ℂ) *
            ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * η ∧
      8 * Complex.taylorCoeffZero p 4 =
        Complex.taylorCoeffZero p 1 ^ 4 +
          ((4 - ‖Complex.taylorCoeffZero p 1‖ ^ 2 : ℝ) : ℂ) * γ *
            ((starRingEnd ℂ (Complex.taylorCoeffZero p 1)) ^ 2 * γ ^ 2 -
              3 * ((‖Complex.taylorCoeffZero p 1‖ ^ 2 : ℝ) : ℂ) * γ +
              3 * Complex.taylorCoeffZero p 1 ^ 2 + 4 * γ) -
          4 * ((4 - ‖Complex.taylorCoeffZero p 1‖ ^ 2 : ℝ) : ℂ) *
            ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) *
            ((starRingEnd ℂ (Complex.taylorCoeffZero p 1) * γ -
                Complex.taylorCoeffZero p 1) * η +
              starRingEnd ℂ γ * η ^ 2 - ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ) := by
  obtain ⟨hω, hp₁, hp₂, hp₃, hp₄⟩ := cayleySchwarzMap_taylorCoeffZero_rel hp
  obtain ⟨γ, η, ρ, hγ, hη, hρ, hc₂, hc₃, hc₄⟩ := exists_schur_fourth_order_repr hω
  let c₁ : ℂ := Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 1
  have h4 : ((4 - ‖Complex.taylorCoeffZero p 1‖ ^ 2 : ℝ) : ℂ) =
      4 * ((1 - ‖c₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [hp₁, norm_mul, Complex.norm_ofNat]
    push_cast
    ring
  have hnorm_p₁ : ((‖Complex.taylorCoeffZero p 1‖ ^ 2 : ℝ) : ℂ) =
      4 * ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [hp₁, norm_mul, Complex.norm_ofNat]
    push_cast
    ring
  have hconj_p₁ : starRingEnd ℂ (Complex.taylorCoeffZero p 1) = 2 * starRingEnd ℂ c₁ := by
    rw [hp₁, map_mul, map_ofNat]
  have hc₁_mul : ((‖c₁‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ c₁ * c₁ := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hsub_c₁ : ((1 - ‖c₁‖ ^ 2 : ℝ) : ℂ) = 1 - starRingEnd ℂ c₁ * c₁ := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, hc₁_mul]
  refine ⟨γ, η, ρ, hγ, hη, hρ, ?_, ?_, ?_⟩
  · rw [h4, hp₁, hp₂, hc₂]
    dsimp only [c₁]
    ring
  · rw [h4, hconj_p₁, hp₁, hp₃, hc₂, hc₃]
    dsimp only [c₁]
    ring
  · rw [h4, hnorm_p₁, hconj_p₁, hp₁, hp₄, hc₂, hc₃, hc₄]
    dsimp only [c₁] at hc₁_mul hsub_c₁ ⊢
    rw [hc₁_mul, hsub_c₁]
    ring

/-- **Libera–Złotkiewicz / Kwon–Lecko–Sim fourth-order Carathéodory parameterization for real first
coefficient.** For every `p ∈ Complex.IsNormalizedCaratheodory` with
`(Complex.taylorCoeffZero p 1).im = 0`, there exist `γ, η, ρ : ℂ` in the closed unit disc
(`‖γ‖ ≤ 1`, `‖η‖ ≤ 1`, `‖ρ‖ ≤ 1`) satisfying the unconjugated fourth-order Carathéodory coefficient
relations for `2 p₂`, `4 p₃`, and `8 p₄`. -/
theorem exists_caratheodory_fourth_order_of_im_zero {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p)
    (him : (Complex.taylorCoeffZero p 1).im = 0) :
    ∃ γ η ρ : ℂ, ‖γ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧
      2 * Complex.taylorCoeffZero p 2 =
        Complex.taylorCoeffZero p 1 ^ 2 +
          γ * (4 - Complex.taylorCoeffZero p 1 ^ 2) ∧
      4 * Complex.taylorCoeffZero p 3 =
        Complex.taylorCoeffZero p 1 ^ 3 +
          2 * (4 - Complex.taylorCoeffZero p 1 ^ 2) *
            Complex.taylorCoeffZero p 1 * γ -
          (4 - Complex.taylorCoeffZero p 1 ^ 2) *
            Complex.taylorCoeffZero p 1 * γ ^ 2 +
          2 * (4 - Complex.taylorCoeffZero p 1 ^ 2) *
            ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * η ∧
      8 * Complex.taylorCoeffZero p 4 =
        Complex.taylorCoeffZero p 1 ^ 4 +
          (4 - Complex.taylorCoeffZero p 1 ^ 2) * γ *
            (Complex.taylorCoeffZero p 1 ^ 2 * (γ ^ 2 - 3 * γ + 3) + 4 * γ) -
          4 * (4 - Complex.taylorCoeffZero p 1 ^ 2) *
            ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) *
            (Complex.taylorCoeffZero p 1 * (γ - 1) * η +
              starRingEnd ℂ γ * η ^ 2 - ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ) := by
  obtain ⟨γ, η, ρ, hγ, hη, hρ, h2, h3, h4⟩ := exists_caratheodory_fourth_order_repr hp
  let p₁ : ℂ := Complex.taylorCoeffZero p 1
  have hre : p₁ = (p₁.re : ℂ) := by
    have h := (Complex.re_add_im p₁).symm
    dsimp only [p₁] at h ⊢
    simpa only [him, Complex.ofReal_zero, zero_mul, add_zero] using h
  have hconj : starRingEnd ℂ p₁ = p₁ := by
    conv_lhs => rw [hre, Complex.conj_ofReal]
    exact hre.symm
  have hns : ((‖p₁‖ ^ 2 : ℝ) : ℂ) = p₁ ^ 2 := by
    have hns_re : ‖p₁‖ ^ 2 = p₁.re ^ 2 := by
      conv_lhs => rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hns_re, Complex.ofReal_pow, ← hre]
  have h4sq : ((4 - ‖p₁‖ ^ 2 : ℝ) : ℂ) = 4 - p₁ ^ 2 := by
    rw [Complex.ofReal_sub, Complex.ofReal_ofNat, hns]
  dsimp only [p₁] at hconj hns h4sq
  refine ⟨γ, η, ρ, hγ, hη, hρ, ?_, ?_, ?_⟩
  · rw [h4sq] at h2
    exact h2
  · rw [h4sq, hconj] at h3
    exact h3
  · rw [h4sq, hns, hconj] at h4
    linear_combination h4

end CaratheodoryFourthOrder

end Papers.arxiv_2604_10301
