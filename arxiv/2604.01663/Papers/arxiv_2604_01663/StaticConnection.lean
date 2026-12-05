module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "One-Parameter
   Family of Elliptic Sine-Gordon Equations", arXiv:2604.01663 (v1),
   https://arxiv.org/abs/2604.01663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Static Sine-Gordon and Sinh-Gordon Correspondence

Formalizes Section II of Khare and Saxena (`arXiv:2604.01663v1`), showing that both the static
sine-Gordon equation `φ'' = sin φ` under `u = cos (φ / 2)` and the static sinh-Gordon equation
`φ'' = sinh φ` under `u = cosh (φ / 2)` map to the single autonomous second-order ODE
`(1 - u ^ 2) * u'' + u * (u') ^ 2 = -u * (1 - u ^ 2) ^ 2`.

## Main declarations

* `Papers.arxiv_2604_01663.IsStaticSineGordon`: predicate `φ'' = sin φ` for twice-differentiable
  `φ : ℝ → ℝ`.
* `Papers.arxiv_2604_01663.IsStaticSinhGordon`: predicate `φ'' = sinh φ` for twice-differentiable
  `φ : ℝ → ℝ`.
* `Papers.arxiv_2604_01663.IsSharedAnsatzODE`: predicate
  `(1 - u ^ 2) * u'' + u * (u') ^ 2 = -u * (1 - u ^ 2) ^ 2`.
* `Papers.arxiv_2604_01663.isSharedAnsatzODE_cos_half`: forward transformation from static
  sine-Gordon via `u = cos (φ / 2)`.
* `Papers.arxiv_2604_01663.isSharedAnsatzODE_cosh_half`: forward transformation from static
  sinh-Gordon via `u = cosh (φ / 2)`.
* `Papers.arxiv_2604_01663.isStaticSineGordon_of_cos_half` and
  `Papers.arxiv_2604_01663.isStaticSinhGordon_of_cosh_half`: converses away from `u ^ 2 = 1`.
* `Papers.arxiv_2604_01663.complex_sin_I_mul`: Wick rotation `sin (I * z) = I * sinh z`.

## Source correspondence

* Equations `(\ref{2})`, `(\ref{3})`, `(\ref{4})`, `(\ref{5})`, `(\ref{6})` in
  `sghg4.tex` (`arXiv:2604.01663v1`).

## Formalization Notes

* None in Section II.
-/

public section

namespace Papers.arxiv_2604_01663

open Real

/-- A twice-differentiable function `φ : ℝ → ℝ` solves the static sine-Gordon equation
`φ''(x) = sin (φ x)`. -/
def IsStaticSineGordon (φ : ℝ → ℝ) : Prop :=
  Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧ ∀ x, deriv (deriv φ) x = sin (φ x)

/-- A twice-differentiable function `φ : ℝ → ℝ` solves the static sinh-Gordon equation
`φ''(x) = sinh (φ x)`. -/
def IsStaticSinhGordon (φ : ℝ → ℝ) : Prop :=
  Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧ ∀ x, deriv (deriv φ) x = sinh (φ x)

/-- A twice-differentiable function `u : ℝ → ℝ` solves the shared nonlinear ODE
`(1 - u(x)^2) u''(x) + u(x) (u'(x))^2 = -u(x) (1 - u(x)^2)^2`. -/
def IsSharedAnsatzODE (u : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
    ∀ x, (1 - u x ^ 2) * deriv (deriv u) x + u x * deriv u x ^ 2 =
      -u x * (1 - u x ^ 2) ^ 2

theorem isStaticSineGordon_def (φ : ℝ → ℝ) :
    IsStaticSineGordon φ ↔
      Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧ ∀ x, deriv (deriv φ) x = sin (φ x) :=
  Iff.rfl

theorem isStaticSinhGordon_def (φ : ℝ → ℝ) :
    IsStaticSinhGordon φ ↔
      Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧ ∀ x, deriv (deriv φ) x = sinh (φ x) :=
  Iff.rfl

theorem isSharedAnsatzODE_def (u : ℝ → ℝ) :
    IsSharedAnsatzODE u ↔
      Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
        ∀ x, (1 - u x ^ 2) * deriv (deriv u) x + u x * deriv u x ^ 2 =
          -u x * (1 - u x ^ 2) ^ 2 :=
  Iff.rfl

private theorem hasDerivAt_cos_half {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (x : ℝ) :
    HasDerivAt (fun y ↦ cos (φ y / 2)) (-(1 / 2) * sin (φ x / 2) * deriv φ x) x := by
  have h1 : HasDerivAt (fun y ↦ φ y / 2) (deriv φ x / 2) x :=
    (hφ x).hasDerivAt.div_const 2
  refine ((hasDerivAt_cos (φ x / 2)).comp x h1).congr_deriv ?_
  ring

private theorem hasDerivAt_deriv_cos_half {φ : ℝ → ℝ}
    (hφ1 : Differentiable ℝ φ) (hφ2 : Differentiable ℝ (deriv φ)) (x : ℝ) :
    HasDerivAt (deriv fun y ↦ cos (φ y / 2))
      (-(1 / 4) * cos (φ x / 2) * deriv φ x ^ 2 -
        (1 / 2) * sin (φ x / 2) * deriv (deriv φ) x) x := by
  have hderiv : deriv (fun y ↦ cos (φ y / 2)) =
      fun y ↦ -(1 / 2) * sin (φ y / 2) * deriv φ y :=
    funext fun y ↦ (hasDerivAt_cos_half hφ1 y).deriv
  rw [hderiv]
  have h1 : HasDerivAt (fun y ↦ φ y / 2) (deriv φ x / 2) x :=
    (hφ1 x).hasDerivAt.div_const 2
  have hsin : HasDerivAt (fun y ↦ -(1 / 2) * sin (φ y / 2))
      (-(1 / 2) * (cos (φ x / 2) * (deriv φ x / 2))) x :=
    ((hasDerivAt_sin (φ x / 2)).comp x h1).const_mul (-(1 / 2))
  refine (hsin.mul (hφ2 x).hasDerivAt).congr_deriv ?_
  ring

private theorem sharedAnsatz_cos_half_identity (a d1 d2 : ℝ) :
    (1 - cos a ^ 2) * (-(1 / 4) * cos a * d1 ^ 2 - (1 / 2) * sin a * d2) +
        cos a * (-(1 / 2) * sin a * d1) ^ 2 + cos a * (1 - cos a ^ 2) ^ 2 =
      -(1 / 2) * sin a ^ 3 * (d2 - sin (2 * a)) := by
  have h1 : 1 - cos a ^ 2 = sin a ^ 2 := by linear_combination -sin_sq_add_cos_sq a
  rw [h1, sin_two_mul a]
  ring

/-- If `φ` solves the static sine-Gordon equation `φ'' = sin φ`, then `u(x) = cos (φ(x) / 2)`
solves `(1 - u^2) u'' + u (u')^2 = -u (1 - u^2)^2`. -/
theorem isSharedAnsatzODE_cos_half {φ : ℝ → ℝ} (h : IsStaticSineGordon φ) :
    IsSharedAnsatzODE (fun x ↦ cos (φ x / 2)) := by
  rcases h with ⟨hφ1, hφ2, heq⟩
  refine ⟨fun x ↦ (hasDerivAt_cos_half hφ1 x).differentiableAt,
    fun x ↦ (hasDerivAt_deriv_cos_half hφ1 hφ2 x).differentiableAt, fun x ↦ ?_⟩
  dsimp only
  rw [(hasDerivAt_cos_half hφ1 x).deriv, (hasDerivAt_deriv_cos_half hφ1 hφ2 x).deriv, heq x]
  have hid := sharedAnsatz_cos_half_identity (φ x / 2) (deriv φ x) (sin (φ x))
  have h2 : 2 * (φ x / 2) = φ x := by ring
  rw [h2] at hid
  linarith

/-- Converse for `u(x) = cos (φ(x) / 2)`: if `φ` is twice differentiable, `u` solves the shared
nonlinear ODE, and `sin (φ(x) / 2) ≠ 0` everywhere, then `φ` solves `φ'' = sin φ`. -/
theorem isStaticSineGordon_of_cos_half {φ : ℝ → ℝ}
    (hφ1 : Differentiable ℝ φ) (hφ2 : Differentiable ℝ (deriv φ))
    (hu : IsSharedAnsatzODE (fun x ↦ cos (φ x / 2)))
    (hsin : ∀ x, sin (φ x / 2) ≠ 0) :
    IsStaticSineGordon φ := by
  refine ⟨hφ1, hφ2, fun x ↦ ?_⟩
  have hux := hu.2.2 x
  dsimp only at hux
  rw [(hasDerivAt_cos_half hφ1 x).deriv, (hasDerivAt_deriv_cos_half hφ1 hφ2 x).deriv] at hux
  have hid := sharedAnsatz_cos_half_identity (φ x / 2) (deriv φ x) (deriv (deriv φ) x)
  have h2 : 2 * (φ x / 2) = φ x := by ring
  rw [h2] at hid
  have hzero : -(1 / 2) * sin (φ x / 2) ^ 3 * (deriv (deriv φ) x - sin (φ x)) = 0 := by
    linarith
  have hne : -(1 / 2) * sin (φ x / 2) ^ 3 ≠ 0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (hsin x))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hne)

private theorem hasDerivAt_cosh_half {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (x : ℝ) :
    HasDerivAt (fun y ↦ cosh (φ y / 2)) ((1 / 2) * sinh (φ x / 2) * deriv φ x) x := by
  have h1 : HasDerivAt (fun y ↦ φ y / 2) (deriv φ x / 2) x :=
    (hφ x).hasDerivAt.div_const 2
  refine ((hasDerivAt_cosh (φ x / 2)).comp x h1).congr_deriv ?_
  ring

private theorem hasDerivAt_deriv_cosh_half {φ : ℝ → ℝ}
    (hφ1 : Differentiable ℝ φ) (hφ2 : Differentiable ℝ (deriv φ)) (x : ℝ) :
    HasDerivAt (deriv fun y ↦ cosh (φ y / 2))
      ((1 / 4) * cosh (φ x / 2) * deriv φ x ^ 2 +
        (1 / 2) * sinh (φ x / 2) * deriv (deriv φ) x) x := by
  have hderiv : deriv (fun y ↦ cosh (φ y / 2)) =
      fun y ↦ (1 / 2) * sinh (φ y / 2) * deriv φ y :=
    funext fun y ↦ (hasDerivAt_cosh_half hφ1 y).deriv
  rw [hderiv]
  have h1 : HasDerivAt (fun y ↦ φ y / 2) (deriv φ x / 2) x :=
    (hφ1 x).hasDerivAt.div_const 2
  have hsinh : HasDerivAt (fun y ↦ (1 / 2) * sinh (φ y / 2))
      ((1 / 2) * (cosh (φ x / 2) * (deriv φ x / 2))) x :=
    ((hasDerivAt_sinh (φ x / 2)).comp x h1).const_mul (1 / 2)
  refine (hsinh.mul (hφ2 x).hasDerivAt).congr_deriv ?_
  ring

private theorem sharedAnsatz_cosh_half_identity (a d1 d2 : ℝ) :
    (1 - cosh a ^ 2) * ((1 / 4) * cosh a * d1 ^ 2 + (1 / 2) * sinh a * d2) +
        cosh a * ((1 / 2) * sinh a * d1) ^ 2 + cosh a * (1 - cosh a ^ 2) ^ 2 =
      -(1 / 2) * sinh a ^ 3 * (d2 - sinh (2 * a)) := by
  have h1 : 1 - cosh a ^ 2 = -sinh a ^ 2 := by linear_combination -cosh_sq_sub_sinh_sq a
  rw [h1, sinh_two_mul a]
  ring

/-- If `φ` solves the static sinh-Gordon equation `φ'' = sinh φ`, then `u(x) = cosh (φ(x) / 2)`
solves `(1 - u^2) u'' + u (u')^2 = -u (1 - u^2)^2`. -/
theorem isSharedAnsatzODE_cosh_half {φ : ℝ → ℝ} (h : IsStaticSinhGordon φ) :
    IsSharedAnsatzODE (fun x ↦ cosh (φ x / 2)) := by
  rcases h with ⟨hφ1, hφ2, heq⟩
  refine ⟨fun x ↦ (hasDerivAt_cosh_half hφ1 x).differentiableAt,
    fun x ↦ (hasDerivAt_deriv_cosh_half hφ1 hφ2 x).differentiableAt, fun x ↦ ?_⟩
  dsimp only
  rw [(hasDerivAt_cosh_half hφ1 x).deriv, (hasDerivAt_deriv_cosh_half hφ1 hφ2 x).deriv, heq x]
  have hid := sharedAnsatz_cosh_half_identity (φ x / 2) (deriv φ x) (sinh (φ x))
  have h2 : 2 * (φ x / 2) = φ x := by ring
  rw [h2] at hid
  linarith

/-- Converse for `u(x) = cosh (φ(x) / 2)`: if `φ` is twice differentiable, `u` solves the shared
nonlinear ODE, and `φ(x) ≠ 0` everywhere, then `φ` solves `φ'' = sinh φ`. -/
theorem isStaticSinhGordon_of_cosh_half {φ : ℝ → ℝ}
    (hφ1 : Differentiable ℝ φ) (hφ2 : Differentiable ℝ (deriv φ))
    (hu : IsSharedAnsatzODE (fun x ↦ cosh (φ x / 2)))
    (hφ0 : ∀ x, φ x ≠ 0) :
    IsStaticSinhGordon φ := by
  refine ⟨hφ1, hφ2, fun x ↦ ?_⟩
  have hux := hu.2.2 x
  dsimp only at hux
  rw [(hasDerivAt_cosh_half hφ1 x).deriv, (hasDerivAt_deriv_cosh_half hφ1 hφ2 x).deriv] at hux
  have hid := sharedAnsatz_cosh_half_identity (φ x / 2) (deriv φ x) (deriv (deriv φ) x)
  have h2 : 2 * (φ x / 2) = φ x := by ring
  rw [h2] at hid
  have hzero : -(1 / 2) * sinh (φ x / 2) ^ 3 * (deriv (deriv φ) x - sinh (φ x)) = 0 := by
    linarith
  have hsinh : sinh (φ x / 2) ≠ 0 :=
    sinh_ne_zero.mpr (div_ne_zero (hφ0 x) two_ne_zero)
  have hne : -(1 / 2) * sinh (φ x / 2) ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hsinh)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hne)

/-- Under the Wick rotation `φ ↦ I * φ`, `sin (I * z) = I * sinh z`, connecting complex static
sine-Gordon solutions to complex static sinh-Gordon solutions. -/
theorem complex_sin_I_mul (z : ℂ) : Complex.sin (Complex.I * z) = Complex.I * Complex.sinh z := by
  rw [mul_comm, Complex.sin_mul_I, mul_comm]

end Papers.arxiv_2604_01663
