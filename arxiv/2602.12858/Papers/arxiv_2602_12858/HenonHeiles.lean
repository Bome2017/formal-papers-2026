module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Felski, Andreas Fring, "Conformal
   bi-Hamiltonian structure and integrability of an interacting Pais-Uhlenbeck oscillator",
   arXiv:2602.12858 (v1), https://arxiv.org/abs/2602.12858. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12858.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Generalised Hénon-Heiles Model and Conformal Bi-Hamiltonian Reduction

Formalizes Section 3 (`The generalised Hénon-Heiles model`, Subsections 3.1, 3.2, and 3.3) of
Felski and Fring (`arXiv:2602.12858v1`):

- **Coupled Euler-Lagrange equations and energy conservation** (Eq. 22-23):
  `hhEulerLagrangeXResidual`, `hhEulerLagrangeYResidual`,
  `hasDerivAt_hamiltonianHH_zero`, `hamiltonianHH_conserved`.
- **Fordy fourth-order reduction in `x(t)` and PU correspondence** (Eq. 23-24):
  `hh_x_fourthOrder_eq` and `hhFourthOrderResidual_eq_puFourthOrderResidual`.
- **Alternative fourth-order scalar ODE for `y(t)`** (Eq. 25): `hhYFourthOrderResidual`,
  `hh_elim_x_of_eulerLagrangeY`, and `hh_y_fourthOrder_eq`.
- **Conformal bi-Hamiltonian structure for `g₁ = -1, g₂ = 6`** (Section 3.1, Eq. 26-31): Fréchet
  derivatives of `hh1Hamiltonian` and `hh2Hamiltonian`, Hamiltonian
  and conformal Hamiltonian vector-field representations, skew-symmetry, Jacobi identities,
  Pfaffians and determinants of `hhPoissonJ1` and `hhPoissonJ2`, and the fourth-order ODE
  `hh2Hamiltonian_fourthOrder_eq` derived from `ℋ₂ = K`.
- **Lie point symmetries** (Section 3.2, Eq. 28-29): Fréchet
  derivatives of `hhSymmetryX1` and `hhSymmetryX2`, commutativity `[X₁, X₂] = 0`, and invariance
  of `ℋ₁` and `ℋ₂`.
- **Hénon-Heiles versus interacting PU Hamiltonian reduction** (Section 3.3, Eq. 32):
  `hh2Hamiltonian_eq_two_hamiltonianPUI_sub`.

## Source correspondence

- `ConformalbiH.tex`, Section 3 (lines 370-504), Subsections 3.1-3.3.

## Formalization Notes

- Section 3.1, Eq. (31): the printed fourth-order ODE from `ℋ₂ = K` omits `-4 x x⁽⁴⁾`,
  omits `-8 y ẋ ẏ = -4 ẋ (x⃛ + α̃ ẋ - 12 x ẋ)`, omits `+48 x ẋ²`, and prints
  `-28 α̃ x ẍ - 10 ẍ²` instead of `-24 α̃ x ẍ - 2 ẍ²`; `hh2Hamiltonian_fourthOrder_eq`
  states and proves the exact identity satisfied along every solution.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_12858

private theorem hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    {k : ℕ} (hk : k < n) (t : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (Nat.cast_lt.mpr hk) t).hasDerivAt

private theorem hasDerivAt_zero_one {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt f (iteratedDeriv 1 f t) t ∧
      HasDerivAt (iteratedDeriv 1 f) (iteratedDeriv 2 f t) t :=
  ⟨by simpa [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv hf (k := 0) (by decide) t,
   hasDerivAt_iteratedDeriv hf (k := 1) (by decide) t⟩

private def projR4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private theorem hasFDerivAt_coord (i : Fin 4) (z : Fin 4 → ℝ) :
    HasFDerivAt (fun w : Fin 4 → ℝ ↦ w i) (projR4 i) z :=
  (projR4 i).hasFDerivAt

private theorem hasFDerivAt_of_eval {f g : (Fin 4 → ℝ) → ℝ} {f' g' : (Fin 4 → ℝ) →L[ℝ] ℝ}
    {z : Fin 4 → ℝ} (hf : HasFDerivAt f f' z) (heq : ∀ w, f w = g w)
    (hdf : ∀ v, f' v = g' v) :
    HasFDerivAt g g' z :=
  (hf.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun w ↦ (heq w).symm))).congr_fderiv
    (ContinuousLinearMap.ext hdf)

/-! ### Coupled Euler-Lagrange equations and energy conservation -/

/-- Residual `ẍ + α̃ x - g₂ x² + g₁ y²` of the `x`-Euler-Lagrange equation
for the generalised Hénon-Heiles model. -/
@[expose] def hhEulerLagrangeXResidual (p : HHParams) (x y ddx : ℝ) : ℝ :=
  ddx + p.αTilde * x - p.g₂ * x ^ 2 + p.g₁ * y ^ 2

/-- Definitional unfolding of `hhEulerLagrangeXResidual`. -/
theorem hhEulerLagrangeXResidual_def (p : HHParams) (x y ddx : ℝ) :
    hhEulerLagrangeXResidual p x y ddx = ddx + p.αTilde * x - p.g₂ * x ^ 2 + p.g₁ * y ^ 2 := rfl

/-- Residual `ÿ + β̃ y + 2 g₁ x y` of the `y`-Euler-Lagrange equation
for the generalised Hénon-Heiles model. -/
@[expose] def hhEulerLagrangeYResidual (p : HHParams) (x y ddy : ℝ) : ℝ :=
  ddy + p.βTilde * y + 2 * p.g₁ * x * y

/-- Definitional unfolding of `hhEulerLagrangeYResidual`. -/
theorem hhEulerLagrangeYResidual_def (p : HHParams) (x y ddy : ℝ) :
    hhEulerLagrangeYResidual p x y ddy = ddy + p.βTilde * y + 2 * p.g₁ * x * y := rfl

/-- Time derivative of `hamiltonianHH` along any pair of `C^2` trajectories `(x, y)` expressed
in terms of the Euler-Lagrange residuals. -/
theorem hasDerivAt_hamiltonianHH_eq_eulerLagrange (p : HHParams) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y) (t : ℝ) :
    HasDerivAt
      (fun s ↦ hamiltonianHH p (x s) (y s) (iteratedDeriv 1 x s) (iteratedDeriv 1 y s))
      (iteratedDeriv 1 x t * hhEulerLagrangeXResidual p (x t) (y t) (iteratedDeriv 2 x t) +
        iteratedDeriv 1 y t * hhEulerLagrangeYResidual p (x t) (y t) (iteratedDeriv 2 y t))
      t := by
  rcases hasDerivAt_zero_one hx t with ⟨hx0, hx1⟩
  rcases hasDerivAt_zero_one hy t with ⟨hy0, hy1⟩
  have h1 := ((hx1.pow 2).const_mul (1 / 2)).add ((hy1.pow 2).const_mul (1 / 2))
  have h2 := h1.add ((hx0.pow 2).const_mul (p.αTilde / 2))
  have h3 := h2.add ((hy0.pow 2).const_mul (p.βTilde / 2))
  have h4 := h3.sub ((hx0.pow 3).const_mul (p.g₂ / 3))
  have h5 := h4.add ((hx0.mul (hy0.pow 2)).const_mul p.g₁)
  refine (h5.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun s ↦ ?_))).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, hamiltonianHH_def]
    ring
  · simp only [Pi.pow_apply, hhEulerLagrangeXResidual_def, hhEulerLagrangeYResidual_def]
    ring

/-- Along any `C^2` solution of the coupled Hénon-Heiles Euler-Lagrange equations, the
time derivative of `hamiltonianHH` vanishes identically. -/
theorem hasDerivAt_hamiltonianHH_zero (p : HHParams) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (heqX : ∀ t, hhEulerLagrangeXResidual p (x t) (y t) (iteratedDeriv 2 x t) = 0)
    (heqY : ∀ t, hhEulerLagrangeYResidual p (x t) (y t) (iteratedDeriv 2 y t) = 0)
    (t : ℝ) :
    HasDerivAt
      (fun s ↦ hamiltonianHH p (x s) (y s) (iteratedDeriv 1 x s) (iteratedDeriv 1 y s))
      0 t := by
  have hd := hasDerivAt_hamiltonianHH_eq_eulerLagrange p hx hy t
  rw [heqX t, heqY t, mul_zero, mul_zero, add_zero] at hd
  exact hd

/-- Conservation of energy `hamiltonianHH` along any `C^2` solution of the coupled
Hénon-Heiles Euler-Lagrange equations. -/
theorem hamiltonianHH_conserved (p : HHParams) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (heqX : ∀ t, hhEulerLagrangeXResidual p (x t) (y t) (iteratedDeriv 2 x t) = 0)
    (heqY : ∀ t, hhEulerLagrangeYResidual p (x t) (y t) (iteratedDeriv 2 y t) = 0)
    (t₁ t₂ : ℝ) :
    hamiltonianHH p (x t₁) (y t₁) (iteratedDeriv 1 x t₁) (iteratedDeriv 1 y t₁) =
      hamiltonianHH p (x t₂) (y t₂) (iteratedDeriv 1 x t₂) (iteratedDeriv 1 y t₂) := by
  have hd := hasDerivAt_hamiltonianHH_zero p hx hy heqX heqY
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) t₁ t₂

/-! ### Fordy fourth-order scalar reduction in `x(t)` and PU correspondence -/

private theorem hh_x_third_deriv (p : HHParams) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 3 x) (hy : ContDiff ℝ 1 y)
    (heqX : ∀ t, hhEulerLagrangeXResidual p (x t) (y t) (iteratedDeriv 2 x t) = 0)
    (t : ℝ) :
    iteratedDeriv 3 x t =
      -p.αTilde * iteratedDeriv 1 x t + 2 * p.g₂ * x t * iteratedDeriv 1 x t -
        2 * p.g₁ * y t * iteratedDeriv 1 y t := by
  have hx0 : HasDerivAt x (iteratedDeriv 1 x t) t := by
    simpa [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv hx (k := 0) (by decide) t
  have hy0 : HasDerivAt y (iteratedDeriv 1 y t) t := by
    simpa [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv hy (k := 0) (by decide) t
  have hx2 : HasDerivAt (iteratedDeriv 2 x) (iteratedDeriv 3 x t) t :=
    hasDerivAt_iteratedDeriv hx (k := 2) (by decide) t
  have hrhs : HasDerivAt
      (fun s ↦ -p.αTilde * x s + p.g₂ * x s ^ 2 - p.g₁ * y s ^ 2)
      (-p.αTilde * iteratedDeriv 1 x t + p.g₂ * (2 * x t ^ 1 * iteratedDeriv 1 x t) -
        p.g₁ * (2 * y t ^ 1 * iteratedDeriv 1 y t)) t :=
    ((hx0.const_mul (-p.αTilde)).add ((hx0.pow 2).const_mul p.g₂)).sub
      ((hy0.pow 2).const_mul p.g₁)
  have heq_fn : iteratedDeriv 2 x =
      fun s ↦ -p.αTilde * x s + p.g₂ * x s ^ 2 - p.g₁ * y s ^ 2 := by
    ext s
    have h := heqX s
    rw [hhEulerLagrangeXResidual_def] at h
    linarith
  rw [heq_fn] at hx2
  have huniq := hx2.unique hrhs
  linarith

private theorem hh_x_fourth_deriv (p : HHParams) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 4 x) (hy : ContDiff ℝ 2 y)
    (heqX : ∀ t, hhEulerLagrangeXResidual p (x t) (y t) (iteratedDeriv 2 x t) = 0)
    (t : ℝ) :
    iteratedDeriv 4 x t =
      -p.αTilde * iteratedDeriv 2 x t +
        2 * p.g₂ * (iteratedDeriv 1 x t ^ 2 + x t * iteratedDeriv 2 x t) -
        2 * p.g₁ * (iteratedDeriv 1 y t ^ 2 + y t * iteratedDeriv 2 y t) := by
  rcases hasDerivAt_zero_one (hx.of_le (by decide)) t with ⟨hx0, hx1⟩
  rcases hasDerivAt_zero_one hy t with ⟨hy0, hy1⟩
  have hx3 : HasDerivAt (iteratedDeriv 3 x) (iteratedDeriv 4 x t) t :=
    hasDerivAt_iteratedDeriv hx (k := 3) (by decide) t
  have hrhs : HasDerivAt
      (fun s ↦ -p.αTilde * iteratedDeriv 1 x s + 2 * p.g₂ * x s * iteratedDeriv 1 x s -
        2 * p.g₁ * y s * iteratedDeriv 1 y s)
      (-p.αTilde * iteratedDeriv 2 x t +
        ((2 * p.g₂ * iteratedDeriv 1 x t) * iteratedDeriv 1 x t +
          (2 * p.g₂ * x t) * iteratedDeriv 2 x t) -
        ((2 * p.g₁ * iteratedDeriv 1 y t) * iteratedDeriv 1 y t +
          (2 * p.g₁ * y t) * iteratedDeriv 2 y t)) t :=
    ((hx1.const_mul (-p.αTilde)).add ((hx0.const_mul (2 * p.g₂)).mul hx1)).sub
      ((hy0.const_mul (2 * p.g₁)).mul hy1)
  have heq_fn : iteratedDeriv 3 x =
      fun s ↦ -p.αTilde * iteratedDeriv 1 x s + 2 * p.g₂ * x s * iteratedDeriv 1 x s -
        2 * p.g₁ * y s * iteratedDeriv 1 y s := by
    ext s
    exact hh_x_third_deriv p (hx.of_le (by decide)) (hy.of_le (by decide)) heqX s
  rw [heq_fn] at hx3
  have huniq := hx3.unique hrhs
  linarith

/-- Fordy fourth-order scalar ODE reduction: eliminating `y`
from the coupled Hénon-Heiles Euler-Lagrange equations at energy `E` yields
`hhFourthOrderResidual p E x ẋ ẍ x⁽⁴⁾ = 0`. -/
theorem hh_x_fourthOrder_eq (p : HHParams) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 4 x) (hy : ContDiff ℝ 2 y)
    (heqX : ∀ t, hhEulerLagrangeXResidual p (x t) (y t) (iteratedDeriv 2 x t) = 0)
    (heqY : ∀ t, hhEulerLagrangeYResidual p (x t) (y t) (iteratedDeriv 2 y t) = 0)
    {E : ℝ} {t : ℝ}
    (hE : hamiltonianHH p (x t) (y t) (iteratedDeriv 1 x t) (iteratedDeriv 1 y t) = E) :
    hhFourthOrderResidual p E (x t) (iteratedDeriv 1 x t)
      (iteratedDeriv 2 x t) (iteratedDeriv 4 x t) = 0 := by
  have h4 := hh_x_fourth_deriv p hx hy heqX t
  have hX := heqX t
  have hY := heqY t
  rw [hhEulerLagrangeXResidual_def] at hX
  rw [hhEulerLagrangeYResidual_def] at hY
  rw [hamiltonianHH_def] at hE
  rw [hhFourthOrderResidual_def]
  linear_combination
    h4 + (4 * p.βTilde + 8 * p.g₁ * x t) * hX - (2 * p.g₁ * y t) * hY - (4 * p.g₁) * hE

/-- Exact parameter correspondence (Section 3, line 396): when `g₁ = -g₂ / 6`, the fourth-order
Hénon-Heiles residual coincides identically with the interacting Pais-Uhlenbeck fourth-order
residual under `p.toPUParams E`. -/
theorem hhFourthOrderResidual_eq_puFourthOrderResidual (p : HHParams)
    (hg : p.g₁ = -p.g₂ / 6) (E x dx ddx ddddx : ℝ) :
    hhFourthOrderResidual p E x dx ddx ddddx =
      puFourthOrderResidual (p.toPUParams E) x dx ddx ddddx := by
  rw [hhFourthOrderResidual_def, puFourthOrderResidual_def, hg]
  simp only [HHParams.toPUParams_α, HHParams.toPUParams_β, HHParams.toPUParams_g,
    HHParams.toPUParams_E]
  ring

/-! ### Alternative fourth-order scalar ODE for `y(t)` -/

/-- Residual of the alternative fourth-order scalar ODE for `y(t)` (Section 3, Eq. 25)
obtained by eliminating `x(t)` from the coupled Hénon-Heiles Euler-Lagrange equations. -/
@[expose] def hhYFourthOrderResidual (p : HHParams) (y dy ddy dddy ddddy : ℝ) : ℝ :=
  (1 / 2) * p.g₂ * y * (y * p.βTilde + ddy) ^ 2 - 2 * p.g₁ ^ 3 * y ^ 5 +
    p.g₁ * ((y ^ 2 * p.αTilde + 2 * dy ^ 2) * ddy - y * ddy ^ 2 +
      y ^ 3 * p.αTilde * p.βTilde - 2 * y * dy * dddy + y ^ 2 * ddddy)

/-- Definitional unfolding of `hhYFourthOrderResidual`. -/
theorem hhYFourthOrderResidual_def (p : HHParams) (y dy ddy dddy ddddy : ℝ) :
    hhYFourthOrderResidual p y dy ddy dddy ddddy =
      (1 / 2) * p.g₂ * y * (y * p.βTilde + ddy) ^ 2 - 2 * p.g₁ ^ 3 * y ^ 5 +
        p.g₁ * ((y ^ 2 * p.αTilde + 2 * dy ^ 2) * ddy - y * ddy ^ 2 +
          y ^ 3 * p.αTilde * p.βTilde - 2 * y * dy * dddy + y ^ 2 * ddddy) := rfl

/-- Algebraic elimination of `x(t)` in terms of `y(t)` and `ÿ(t)` from the `y`-Euler-Lagrange
equation when `g₁ ≠ 0` and `y(t) ≠ 0`. -/
theorem hh_elim_x_of_eulerLagrangeY (p : HHParams) (hg₁ : p.g₁ ≠ 0) {x y : ℝ → ℝ} {t : ℝ}
    (hy : y t ≠ 0)
    (heqY : hhEulerLagrangeYResidual p (x t) (y t) (iteratedDeriv 2 y t) = 0) :
    x t = -(p.βTilde * y t + iteratedDeriv 2 y t) / (2 * p.g₁ * y t) := by
  rw [hhEulerLagrangeYResidual_def] at heqY
  have hden : 2 * p.g₁ * y t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hg₁) hy
  rw [eq_div_iff hden]
  linarith

private theorem hh_y_third_deriv (p : HHParams) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 3 y)
    (heqY : ∀ t, hhEulerLagrangeYResidual p (x t) (y t) (iteratedDeriv 2 y t) = 0)
    (t : ℝ) :
    iteratedDeriv 3 y t =
      -p.βTilde * iteratedDeriv 1 y t -
        2 * p.g₁ * (iteratedDeriv 1 x t * y t + x t * iteratedDeriv 1 y t) := by
  have hx0 : HasDerivAt x (iteratedDeriv 1 x t) t := by
    simpa [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv hx (k := 0) (by decide) t
  have hy0 : HasDerivAt y (iteratedDeriv 1 y t) t := by
    simpa [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv hy (k := 0) (by decide) t
  have hy2 : HasDerivAt (iteratedDeriv 2 y) (iteratedDeriv 3 y t) t :=
    hasDerivAt_iteratedDeriv hy (k := 2) (by decide) t
  have hrhs : HasDerivAt
      (fun s ↦ -p.βTilde * y s - 2 * p.g₁ * x s * y s)
      (-p.βTilde * iteratedDeriv 1 y t -
        ((2 * p.g₁ * iteratedDeriv 1 x t) * y t +
          (2 * p.g₁ * x t) * iteratedDeriv 1 y t)) t :=
    (hy0.const_mul (-p.βTilde)).sub ((hx0.const_mul (2 * p.g₁)).mul hy0)
  have heq_fn : iteratedDeriv 2 y = fun s ↦ -p.βTilde * y s - 2 * p.g₁ * x s * y s := by
    ext s
    have h := heqY s
    rw [hhEulerLagrangeYResidual_def] at h
    linarith
  rw [heq_fn] at hy2
  have huniq := hy2.unique hrhs
  linarith

private theorem hh_y_fourth_deriv (p : HHParams) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 4 y)
    (heqY : ∀ t, hhEulerLagrangeYResidual p (x t) (y t) (iteratedDeriv 2 y t) = 0)
    (t : ℝ) :
    iteratedDeriv 4 y t =
      -p.βTilde * iteratedDeriv 2 y t -
        2 * p.g₁ * (iteratedDeriv 2 x t * y t + 2 * iteratedDeriv 1 x t * iteratedDeriv 1 y t +
          x t * iteratedDeriv 2 y t) := by
  rcases hasDerivAt_zero_one hx t with ⟨hx0, hx1⟩
  rcases hasDerivAt_zero_one (hy.of_le (by decide)) t with ⟨hy0, hy1⟩
  have hy3 : HasDerivAt (iteratedDeriv 3 y) (iteratedDeriv 4 y t) t :=
    hasDerivAt_iteratedDeriv hy (k := 3) (by decide) t
  have hrhs : HasDerivAt
      (fun s ↦ -p.βTilde * iteratedDeriv 1 y s -
        2 * p.g₁ * (iteratedDeriv 1 x s * y s + x s * iteratedDeriv 1 y s))
      (-p.βTilde * iteratedDeriv 2 y t -
        2 * p.g₁ * ((iteratedDeriv 2 x t * y t + iteratedDeriv 1 x t * iteratedDeriv 1 y t) +
          (iteratedDeriv 1 x t * iteratedDeriv 1 y t + x t * iteratedDeriv 2 y t))) t :=
    (hy1.const_mul (-p.βTilde)).sub (((hx1.mul hy0).add (hx0.mul hy1)).const_mul (2 * p.g₁))
  have heq_fn : iteratedDeriv 3 y =
      fun s ↦ -p.βTilde * iteratedDeriv 1 y s -
        2 * p.g₁ * (iteratedDeriv 1 x s * y s + x s * iteratedDeriv 1 y s) := by
    ext s
    exact hh_y_third_deriv p (hx.of_le (by decide)) (hy.of_le (by decide)) heqY s
  rw [heq_fn] at hy3
  have huniq := hy3.unique hrhs
  linarith

/-- Alternative fourth-order scalar ODE for `y(t)` (Section 3, Eq. 25): along any `C^2` `x` and
`C^4` `y` solving both Hénon-Heiles Euler-Lagrange equations, `hhYFourthOrderResidual` vanishes
identically. -/
theorem hh_y_fourthOrder_eq (p : HHParams) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 4 y)
    (heqX : ∀ t, hhEulerLagrangeXResidual p (x t) (y t) (iteratedDeriv 2 x t) = 0)
    (heqY : ∀ t, hhEulerLagrangeYResidual p (x t) (y t) (iteratedDeriv 2 y t) = 0)
    (t : ℝ) :
    hhYFourthOrderResidual p (y t) (iteratedDeriv 1 y t) (iteratedDeriv 2 y t)
      (iteratedDeriv 3 y t) (iteratedDeriv 4 y t) = 0 := by
  have h3 := hh_y_third_deriv p (hx.of_le (by decide)) (hy.of_le (by decide)) heqY t
  have h4 := hh_y_fourth_deriv p hx hy heqY t
  have hX := heqX t
  have hY := heqY t
  rw [hhEulerLagrangeXResidual_def] at hX
  rw [hhEulerLagrangeYResidual_def] at hY
  rw [hhYFourthOrderResidual_def]
  linear_combination
    (-2 * p.g₁ ^ 2 * y t ^ 3) * hX +
    (p.g₁ * (p.αTilde * y t ^ 2 + 2 * iteratedDeriv 1 y t ^ 2 - y t * iteratedDeriv 2 y t) +
      (1 / 2) * p.g₂ * y t * (y t * p.βTilde + iteratedDeriv 2 y t - 2 * p.g₁ * x t * y t)) * hY +
    (-2 * p.g₁ * y t * iteratedDeriv 1 y t) * h3 +
    (p.g₁ * y t ^ 2) * h4

/-! ### Conformal bi-Hamiltonian structure of the integrable Hénon-Heiles system -/

/-- Explicit Fréchet derivative linear functional of `hh1Hamiltonian αTilde βTilde` at `z`. -/
def hh1HamiltonianFDeriv (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (αTilde * z 0 - 6 * z 0 ^ 2 - z 1 ^ 2) • projR4 0 +
    (βTilde * z 1 - 2 * z 0 * z 1) • projR4 1 +
    z 2 • projR4 2 +
    z 3 • projR4 3

/-- Fréchet derivative of the first integrable Hénon-Heiles Hamiltonian `hh1Hamiltonian` on
`Fin 4 → ℝ`. -/
theorem hasFDerivAt_hh1Hamiltonian (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    HasFDerivAt (hh1Hamiltonian αTilde βTilde) (hh1HamiltonianFDeriv αTilde βTilde z) z := by
  have hc0 := hasFDerivAt_coord 0 z
  have hc1 := hasFDerivAt_coord 1 z
  have hc2 := hasFDerivAt_coord 2 z
  have hc3 := hasFDerivAt_coord 3 z
  have h1 := ((hc2.pow 2).const_mul (1 / 2)).add ((hc3.pow 2).const_mul (1 / 2))
  have h2 := h1.add ((hc0.pow 2).const_mul (αTilde / 2))
  have h3 := h2.add ((hc1.pow 2).const_mul (βTilde / 2))
  have h4 := h3.sub ((hc0.pow 3).const_mul 2)
  have h5 := h4.sub (hc0.mul (hc1.pow 2))
  refine hasFDerivAt_of_eval h5 (fun w ↦ by simp [hh1Hamiltonian_def]; ring) fun v ↦ ?_
  simp [hh1HamiltonianFDeriv, projR4, smul_eq_mul]
  ring

private theorem fderiv_hh1Hamiltonian_single (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) (i : Fin 4) :
    fderiv ℝ (hh1Hamiltonian αTilde βTilde) z (Pi.single i 1) =
      hh1HamiltonianFDeriv αTilde βTilde z (Pi.single i 1) := by
  rw [(hasFDerivAt_hh1Hamiltonian αTilde βTilde z).fderiv]

/-- Explicit Fréchet derivative linear functional of `hh2Hamiltonian αTilde βTilde` at `z`. -/
def hh2HamiltonianFDeriv (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (4 * (2 * z 0 * z 1 ^ 2 - z 1 ^ 2 * βTilde + z 3 ^ 2)) • projR4 0 +
    ((4 * βTilde - αTilde) * (2 * βTilde * z 1) +
      4 * (2 * z 0 ^ 2 * z 1 - 2 * z 0 * z 1 * βTilde - z 2 * z 3) + 4 * z 1 ^ 3) • projR4 1 +
    (-4 * z 1 * z 3) • projR4 2 +
    ((4 * βTilde - αTilde) * (2 * z 3) + 4 * (-z 1 * z 2 + 2 * z 0 * z 3)) • projR4 3

/-- Fréchet derivative of the second conserved Hamiltonian `hh2Hamiltonian` on `Fin 4 → ℝ`. -/
theorem hasFDerivAt_hh2Hamiltonian (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    HasFDerivAt (hh2Hamiltonian αTilde βTilde) (hh2HamiltonianFDeriv αTilde βTilde z) z := by
  have hc0 := hasFDerivAt_coord 0 z
  have hc1 := hasFDerivAt_coord 1 z
  have hc2 := hasFDerivAt_coord 2 z
  have hc3 := hasFDerivAt_coord 3 z
  have ha := ((hc3.pow 2).add ((hc1.pow 2).const_mul βTilde)).const_mul (4 * βTilde - αTilde)
  have hb1 := ((hc0.pow 2).mul (hc1.pow 2)).sub ((hc0.mul (hc1.pow 2)).const_mul βTilde)
  have hb2 := hb1.sub ((hc1.mul hc2).mul hc3)
  have hb3 := hb2.add (hc0.mul (hc3.pow 2))
  have h := (ha.add (hb3.const_mul 4)).add (hc1.pow 4)
  refine hasFDerivAt_of_eval h (fun w ↦ by simp [hh2Hamiltonian_def]; ring) fun v ↦ ?_
  simp [hh2HamiltonianFDeriv, projR4, smul_eq_mul]
  ring

private theorem fderiv_hh2Hamiltonian_single (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) (i : Fin 4) :
    fderiv ℝ (hh2Hamiltonian αTilde βTilde) z (Pi.single i 1) =
      hh2HamiltonianFDeriv αTilde βTilde z (Pi.single i 1) := by
  rw [(hasFDerivAt_hh2Hamiltonian αTilde βTilde z).fderiv]

/-- Canonical Hamiltonian vector field representation `J₁ · ∇ℋ₁ = v⃗` (Eq. 29) of the integrable
Hénon-Heiles system. -/
theorem hhPoissonJ1_mulVec_grad_hh1 (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hhPoissonJ1.mulVec (fun i ↦ fderiv ℝ (hh1Hamiltonian αTilde βTilde) z (Pi.single i 1)) =
      hhVectorField αTilde βTilde z := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, fderiv_hh1Hamiltonian_single,
    hh1HamiltonianFDeriv, projR4, hhPoissonJ1_def]
  fin_cases i <;>
    simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] ;
    ring

/-- Conformal Hamiltonian vector field representation `f(y) J₂ · ∇ℋ₂ = v⃗` (Eq. 29) of the
integrable Hénon-Heiles system away from `y = 0`. -/
theorem hhConformalFactor_smul_hhPoissonJ2_mulVec_grad_hh2 (αTilde βTilde : ℝ) {z : Fin 4 → ℝ}
    (hy : z 1 ≠ 0) :
    hhConformalFactor z •
      ((hhPoissonJ2 αTilde βTilde z).mulVec
        (fun i ↦ fderiv ℝ (hh2Hamiltonian αTilde βTilde) z (Pi.single i 1))) =
      hhVectorField αTilde βTilde z := by
  have hy4 : 4 * z 1 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, hhConformalFactor_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, fderiv_hh2Hamiltonian_single, hh2HamiltonianFDeriv, projR4,
    hhPoissonJ2_def]
  fin_cases i <;>
    simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hy4] <;>
    ring

/-- Skew-symmetry of the canonical Poisson tensor `hhPoissonJ1`. -/
theorem hhPoissonJ1_isAlternating : hhPoissonJ1.IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hhPoissonJ1_def]
  · fin_cases i <;> simp [hhPoissonJ1_def]

/-- Skew-symmetry of the second Poisson tensor `hhPoissonJ2`. -/
theorem hhPoissonJ2_isAlternating (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    (hhPoissonJ2 αTilde βTilde z).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hhPoissonJ2_def]
  · fin_cases i <;> simp [hhPoissonJ2_def]

/-- Jacobi identity (Eq. 19) for the constant Poisson tensor `hhPoissonJ1`. -/
theorem hhPoissonJ1_jacobi (z : Fin 4 → ℝ) (i j k : Fin 4) :
    ∑ l : Fin 4,
      (hhPoissonJ1 i l * fderiv ℝ (fun _ : Fin 4 → ℝ ↦ hhPoissonJ1 j k) z (Pi.single l 1) +
        hhPoissonJ1 j l * fderiv ℝ (fun _ : Fin 4 → ℝ ↦ hhPoissonJ1 k i) z (Pi.single l 1) +
        hhPoissonJ1 k l * fderiv ℝ (fun _ : Fin 4 → ℝ ↦ hhPoissonJ1 i j) z (Pi.single l 1)) =
      0 := by
  simp

private lemma forall_fin4_hh {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3

private theorem hasFDerivAt_hhPoissonJ2_entry (αTilde βTilde : ℝ) (a b : Fin 4) (z : Fin 4 → ℝ) :
    HasFDerivAt (fun w : Fin 4 → ℝ ↦ hhPoissonJ2 αTilde βTilde w a b)
      (if (a = 0 ∧ b = 2) then (-2 : ℝ) • projR4 0
       else if (a = 2 ∧ b = 0) then (2 : ℝ) • projR4 0
       else if (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) then (-1 : ℝ) • projR4 1
       else if (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 0) then (1 : ℝ) • projR4 1
       else if (a = 2 ∧ b = 3) then (-1 : ℝ) • projR4 3
       else if (a = 3 ∧ b = 2) then (1 : ℝ) • projR4 3
       else 0) z := by
  have hc0 := hasFDerivAt_coord 0 z
  have hc1 := hasFDerivAt_coord 1 z
  have hc3 := hasFDerivAt_coord 3 z
  fin_cases a <;> fin_cases b
  · exact hasFDerivAt_of_eval (hasFDerivAt_const (0 : ℝ) z)
      (fun w ↦ by simp [hhPoissonJ2_def]) (fun v ↦ by simp)
  · exact hasFDerivAt_of_eval (hasFDerivAt_const (0 : ℝ) z)
      (fun w ↦ by simp [hhPoissonJ2_def]) (fun v ↦ by simp)
  · exact hasFDerivAt_of_eval
      (((hasFDerivAt_const (αTilde / 4 - βTilde) z).sub hc0).const_mul 2)
      (fun w ↦ by simp [hhPoissonJ2_def])
      (fun v ↦ by simp [projR4])
  · exact hasFDerivAt_of_eval hc1.neg
      (fun w ↦ by simp [hhPoissonJ2_def])
      (fun v ↦ by simp [projR4])
  · exact hasFDerivAt_of_eval (hasFDerivAt_const (0 : ℝ) z)
      (fun w ↦ by simp [hhPoissonJ2_def]) (fun v ↦ by simp)
  · exact hasFDerivAt_of_eval (hasFDerivAt_const (0 : ℝ) z)
      (fun w ↦ by simp [hhPoissonJ2_def]) (fun v ↦ by simp)
  · exact hasFDerivAt_of_eval hc1.neg
      (fun w ↦ by simp [hhPoissonJ2_def])
      (fun v ↦ by simp [projR4])
  · exact hasFDerivAt_of_eval (hasFDerivAt_const (0 : ℝ) z)
      (fun w ↦ by simp [hhPoissonJ2_def]) (fun v ↦ by simp)
  · exact hasFDerivAt_of_eval
      ((((hasFDerivAt_const (αTilde / 4 - βTilde) z).sub hc0).const_mul 2).neg)
      (fun w ↦ by simp [hhPoissonJ2_def])
      (fun v ↦ by simp [projR4])
  · exact hasFDerivAt_of_eval hc1
      (fun w ↦ by simp [hhPoissonJ2_def])
      (fun v ↦ by simp [projR4])
  · exact hasFDerivAt_of_eval (hasFDerivAt_const (0 : ℝ) z)
      (fun w ↦ by simp [hhPoissonJ2_def]) (fun v ↦ by simp)
  · exact hasFDerivAt_of_eval hc3.neg
      (fun w ↦ by simp [hhPoissonJ2_def])
      (fun v ↦ by simp [projR4])
  · exact hasFDerivAt_of_eval hc1
      (fun w ↦ by simp [hhPoissonJ2_def])
      (fun v ↦ by simp [projR4])
  · exact hasFDerivAt_of_eval (hasFDerivAt_const (0 : ℝ) z)
      (fun w ↦ by simp [hhPoissonJ2_def]) (fun v ↦ by simp)
  · exact hasFDerivAt_of_eval hc3
      (fun w ↦ by simp [hhPoissonJ2_def])
      (fun v ↦ by simp [projR4])
  · exact hasFDerivAt_of_eval (hasFDerivAt_const (0 : ℝ) z)
      (fun w ↦ by simp [hhPoissonJ2_def]) (fun v ↦ by simp)

private theorem fderiv_hhPoissonJ2_entry_single (αTilde βTilde : ℝ) (a b l : Fin 4)
    (z : Fin 4 → ℝ) :
    fderiv ℝ (fun w : Fin 4 → ℝ ↦ hhPoissonJ2 αTilde βTilde w a b) z (Pi.single l 1) =
      (if (a = 0 ∧ b = 2) then (-2 : ℝ) • projR4 0
       else if (a = 2 ∧ b = 0) then (2 : ℝ) • projR4 0
       else if (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) then (-1 : ℝ) • projR4 1
       else if (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 0) then (1 : ℝ) • projR4 1
       else if (a = 2 ∧ b = 3) then (-1 : ℝ) • projR4 3
       else if (a = 3 ∧ b = 2) then (1 : ℝ) • projR4 3
       else 0) (Pi.single l 1) := by
  rw [(hasFDerivAt_hhPoissonJ2_entry αTilde βTilde a b z).fderiv]

/-- Jacobi identity (Eq. 19) for the field-dependent Poisson tensor `hhPoissonJ2`. -/
theorem hhPoissonJ2_jacobi (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) (i j k : Fin 4) :
    ∑ l : Fin 4,
      (hhPoissonJ2 αTilde βTilde z i l *
          fderiv ℝ (fun w : Fin 4 → ℝ ↦ hhPoissonJ2 αTilde βTilde w j k) z (Pi.single l 1) +
        hhPoissonJ2 αTilde βTilde z j l *
          fderiv ℝ (fun w : Fin 4 → ℝ ↦ hhPoissonJ2 αTilde βTilde w k i) z (Pi.single l 1) +
        hhPoissonJ2 αTilde βTilde z k l *
          fderiv ℝ (fun w : Fin 4 → ℝ ↦ hhPoissonJ2 αTilde βTilde w i j) z (Pi.single l 1)) =
      0 := by
  simp_rw [Fin.sum_univ_four, fderiv_hhPoissonJ2_entry_single]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [hhPoissonJ2_def, projR4, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    ring

/-- Pfaffian `Pf(J₁) = -1` of `hhPoissonJ1` in `(x, y, ẋ, ẏ)` coordinates. -/
theorem hhPoissonJ1_pfaffian :
    @Matrix.IsAlternating.pfaffian ℝ _ 2 hhPoissonJ1 hhPoissonJ1_isAlternating = -1 := by
  rw [Matrix.IsAlternating.pfaffian_two]
  simp [hhPoissonJ1_def]

/-- Determinant `det(J₁) = 1` of `hhPoissonJ1`. -/
theorem hhPoissonJ1_det : hhPoissonJ1.det = 1 := by
  rw [Matrix.det_fin_four]
  simp [hhPoissonJ1_def]

/-- Pfaffian `Pf(J₂) = y²` of `hhPoissonJ2` in `(x, y, ẋ, ẏ)` coordinates. -/
theorem hhPoissonJ2_pfaffian (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    @Matrix.IsAlternating.pfaffian ℝ _ 2 (hhPoissonJ2 αTilde βTilde z)
      (hhPoissonJ2_isAlternating αTilde βTilde z) = z 1 ^ 2 := by
  rw [Matrix.IsAlternating.pfaffian_two]
  simp [hhPoissonJ2_def]
  ring

/-- Determinant `det(J₂) = y⁴` of `hhPoissonJ2`
(satisfying Cayley's identity `Pf(J₂)² = det J₂`). -/
theorem hhPoissonJ2_det (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    (hhPoissonJ2 αTilde βTilde z).det = z 1 ^ 4 := by
  rw [Matrix.det_fin_four]
  simp [hhPoissonJ2_def]
  ring

/-- Fourth-order scalar ODE obtained by eliminating `y` and `ẏ²` from the integrable
Hénon-Heiles equations (`g₁ = -1, g₂ = 6`) via the second conserved integral `ℋ₂ = K`
(Section 3.1, Eq. 31, repaired). -/
theorem hh2Hamiltonian_fourthOrder_eq (αTilde βTilde K : ℝ) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 4 x) (hy : ContDiff ℝ 2 y)
    (heqX : ∀ t, hhEulerLagrangeXResidual ⟨αTilde, βTilde, -1, 6⟩
      (x t) (y t) (iteratedDeriv 2 x t) = 0)
    (heqY : ∀ t, hhEulerLagrangeYResidual ⟨αTilde, βTilde, -1, 6⟩
      (x t) (y t) (iteratedDeriv 2 y t) = 0)
    {t : ℝ} (hK : hh2Hamiltonian αTilde βTilde (hhJet x y t) = K) :
    iteratedDeriv 4 x t * (αTilde - 4 * βTilde - 4 * x t) +
      2 * (K + 2 * iteratedDeriv 1 x t *
        (iteratedDeriv 3 x t + αTilde * iteratedDeriv 1 x t - 12 * x t * iteratedDeriv 1 x t) -
        6 * iteratedDeriv 1 x t ^ 2 * (αTilde - 4 * βTilde) +
        24 * x t * iteratedDeriv 1 x t ^ 2) +
      x t ^ 3 * (56 * αTilde - 96 * βTilde) +
      x t ^ 2 * (96 * βTilde ^ 2 - 6 * αTilde ^ 2 - 8 * αTilde * βTilde) +
      80 * x t ^ 2 * iteratedDeriv 2 x t +
      (αTilde ^ 2 - 16 * βTilde ^ 2) * iteratedDeriv 2 x t +
      x t * (64 * βTilde - 24 * αTilde) * iteratedDeriv 2 x t +
      4 * αTilde * βTilde * x t * (αTilde - 4 * βTilde) -
      2 * iteratedDeriv 2 x t ^ 2 - 120 * x t ^ 4 = 0 := by
  let p : HHParams := ⟨αTilde, βTilde, -1, 6⟩
  have h3 := hh_x_third_deriv p (hx.of_le (by decide)) (hy.of_le (by decide)) heqX t
  have h4 := hh_x_fourth_deriv p hx hy heqX t
  have hX := heqX t
  have hY := heqY t
  rw [hhEulerLagrangeXResidual_def] at hX
  rw [hhEulerLagrangeYResidual_def] at hY
  rw [hh2Hamiltonian_def] at hK
  simp only [hhJet_zero, hhJet_one, hhJet_two, hhJet_three] at hK
  dsimp only [p] at h3 h4 hX hY
  have hy2 : y t ^ 2 = iteratedDeriv 2 x t + αTilde * x t - 6 * x t ^ 2 := by linarith
  have hydy : 2 * y t * iteratedDeriv 1 y t =
      iteratedDeriv 3 x t + αTilde * iteratedDeriv 1 x t - 12 * x t * iteratedDeriv 1 x t := by
    linarith
  have hyddy : y t * iteratedDeriv 2 y t = (2 * x t - βTilde) * y t ^ 2 := by
    linear_combination y t * hY
  have hdy2 : 2 * iteratedDeriv 1 y t ^ 2 =
      iteratedDeriv 4 x t + αTilde * iteratedDeriv 2 x t - 12 * iteratedDeriv 1 x t ^ 2 -
        12 * x t * iteratedDeriv 2 x t -
        2 * (2 * x t - βTilde) * (iteratedDeriv 2 x t + αTilde * x t - 6 * x t ^ 2) := by
    linear_combination -h4 - 2 * hyddy - 2 * (2 * x t - βTilde) * hy2
  linear_combination
    -2 * hK +
    (4 * βTilde - αTilde + 4 * x t) * hdy2 +
    (2 * ((4 * βTilde - αTilde) * βTilde + 4 * x t ^ 2 - 4 * x t * βTilde) +
      2 * (y t ^ 2 + iteratedDeriv 2 x t + αTilde * x t - 6 * x t ^ 2)) * hy2 -
    (4 * iteratedDeriv 1 x t) * hydy

/-! ### Lie point symmetries of the integrable Hénon-Heiles flow -/

/-- Explicit Fréchet derivative linear map of `hhSymmetryX1 αTilde βTilde` at `z`. -/
def hhSymmetryX1FDeriv (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    match i with
    | 0 => projR4 2
    | 1 => projR4 3
    | 2 => (12 * z 0 - αTilde) • projR4 0 + (2 * z 1) • projR4 1
    | 3 => (2 * z 1) • projR4 0 + (2 * z 0 - βTilde) • projR4 1

/-- Fréchet derivative of the first Lie symmetry generator `hhSymmetryX1` on `Fin 4 → ℝ`. -/
theorem hasFDerivAt_hhSymmetryX1 (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    HasFDerivAt (hhSymmetryX1 αTilde βTilde) (hhSymmetryX1FDeriv αTilde βTilde z) z := by
  have hc0 := hasFDerivAt_coord 0 z
  have hc1 := hasFDerivAt_coord 1 z
  have hc2 := hasFDerivAt_coord 2 z
  have hc3 := hasFDerivAt_coord 3 z
  rw [hhSymmetryX1FDeriv, hasFDerivAt_pi]
  intro i
  fin_cases i
  · exact hasFDerivAt_of_eval hc2 (fun w ↦ by simp [hhSymmetryX1_def]) fun v ↦ rfl
  · exact hasFDerivAt_of_eval hc3 (fun w ↦ by simp [hhSymmetryX1_def]) fun v ↦ rfl
  · have h := (((hc0.pow 2).const_mul 6).add (hc1.pow 2)).sub (hc0.const_mul αTilde)
    refine hasFDerivAt_of_eval h (fun w ↦ by simp [hhSymmetryX1_def]) fun v ↦ ?_
    simp [projR4, smul_eq_mul]
    ring
  · have h := ((hc0.mul hc1).const_mul 2).sub (hc1.const_mul βTilde)
    refine hasFDerivAt_of_eval h (fun w ↦ by simp [hhSymmetryX1_def]; ring) fun v ↦ ?_
    simp [projR4, smul_eq_mul]
    ring

/-- Explicit Fréchet derivative linear map of `hhSymmetryX2 αTilde βTilde` at `z`. -/
def hhSymmetryX2FDeriv (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    match i with
    | 0 => (2 * z 3) • projR4 1 + (2 * βTilde) • projR4 2 + (2 * z 1) • projR4 3
    | 1 => (-4 * z 3) • projR4 0 + (2 * z 2) • projR4 1 + (2 * z 1) • projR4 2 +
        (αTilde - 2 * βTilde - 4 * z 0) • projR4 3
    | 2 => (4 * z 1 ^ 2 + 24 * βTilde * z 0 - 2 * αTilde * βTilde) • projR4 0 +
        (8 * z 0 * z 1) • projR4 1 + (4 * z 3) • projR4 3
    | 3 => (8 * z 0 * z 1) • projR4 0 +
        (4 * z 0 ^ 2 + 6 * z 1 ^ 2 - αTilde * βTilde + 2 * βTilde ^ 2) • projR4 1 +
        (-2 * z 3) • projR4 2 + (-2 * z 2) • projR4 3

/-- Fréchet derivative of the second Lie symmetry generator `hhSymmetryX2` on `Fin 4 → ℝ`. -/
theorem hasFDerivAt_hhSymmetryX2 (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    HasFDerivAt (hhSymmetryX2 αTilde βTilde) (hhSymmetryX2FDeriv αTilde βTilde z) z := by
  have hc0 := hasFDerivAt_coord 0 z
  have hc1 := hasFDerivAt_coord 1 z
  have hc2 := hasFDerivAt_coord 2 z
  have hc3 := hasFDerivAt_coord 3 z
  rw [hhSymmetryX2FDeriv, hasFDerivAt_pi]
  refine forall_fin4_hh ?_ ?_ ?_ ?_
  · have h := ((hc2.const_mul βTilde).add (hc1.mul hc3)).const_mul 2
    refine hasFDerivAt_of_eval h (fun w ↦ by simp [hhSymmetryX2_zero]) fun v ↦ ?_
    simp [projR4, smul_eq_mul]
    ring
  · have h := ((hc1.mul hc2).const_mul 2).add
      ((((hasFDerivAt_const (αTilde - 2 * βTilde) z).sub (hc0.const_mul 4)).mul hc3))
    refine hasFDerivAt_of_eval h (fun w ↦ by simp [hhSymmetryX2_one]; ring) fun v ↦ ?_
    simp [projR4, smul_eq_mul]
    ring
  · have h := ((hc0.mul ((((hc1.pow 2).const_mul 2).add (hc0.const_mul (6 * βTilde))).sub
      (hasFDerivAt_const (αTilde * βTilde) z))).add (hc3.pow 2)).const_mul 2
    refine hasFDerivAt_of_eval h (fun w ↦ by
        simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, hhSymmetryX2_two]
        ring)
      fun v ↦ ?_
    simp [projR4, smul_eq_mul]
    ring
  · have h := (((((hc0.pow 2).const_mul 4).add ((hc1.pow 2).const_mul 2)).sub
      (hasFDerivAt_const (αTilde * βTilde) z)).add (hasFDerivAt_const (2 * βTilde ^ 2) z)).mul
      hc1 |>.sub ((hc2.mul hc3).const_mul 2)
    refine hasFDerivAt_of_eval h (fun w ↦ by simp [hhSymmetryX2_three]; ring)
      fun v ↦ ?_
    simp [projR4, smul_eq_mul]
    ring

/-- Commutativity `[X₁, X₂] = 0` (Eq. 29) of the two Lie point symmetry generators of the
integrable Hénon-Heiles flow. -/
theorem lieBracket_hhSymmetryX1_hhSymmetryX2 (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    VectorField.lieBracket ℝ (hhSymmetryX1 αTilde βTilde) (hhSymmetryX2 αTilde βTilde) z = 0 := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [(hasFDerivAt_hhSymmetryX2 αTilde βTilde z).fderiv,
    (hasFDerivAt_hhSymmetryX1 αTilde βTilde z).fderiv]
  ext i
  fin_cases i <;>
    simp [hhSymmetryX1FDeriv, hhSymmetryX2FDeriv, projR4, hhSymmetryX1_def] <;>
    ring

/-- Invariance `X₁(ℋ₁) = 0` (Eq. 29) of the first Hamiltonian under `X₁`. -/
theorem fderiv_hh1Hamiltonian_hhSymmetryX1 (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    fderiv ℝ (hh1Hamiltonian αTilde βTilde) z (hhSymmetryX1 αTilde βTilde z) = 0 := by
  rw [(hasFDerivAt_hh1Hamiltonian αTilde βTilde z).fderiv]
  simp [hh1HamiltonianFDeriv, projR4, hhSymmetryX1_def]
  ring

/-- Invariance `X₁(ℋ₂) = 0` (Eq. 29) of the second Hamiltonian under `X₁`. -/
theorem fderiv_hh2Hamiltonian_hhSymmetryX1 (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    fderiv ℝ (hh2Hamiltonian αTilde βTilde) z (hhSymmetryX1 αTilde βTilde z) = 0 := by
  rw [(hasFDerivAt_hh2Hamiltonian αTilde βTilde z).fderiv]
  simp [hh2HamiltonianFDeriv, projR4, hhSymmetryX1_def]
  ring

/-- Invariance `X₂(ℋ₁) = 0` (Eq. 29) of the first Hamiltonian under `X₂`. -/
theorem fderiv_hh1Hamiltonian_hhSymmetryX2 (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    fderiv ℝ (hh1Hamiltonian αTilde βTilde) z (hhSymmetryX2 αTilde βTilde z) = 0 := by
  rw [(hasFDerivAt_hh1Hamiltonian αTilde βTilde z).fderiv]
  simp [hh1HamiltonianFDeriv, projR4]
  ring

/-- Invariance `X₂(ℋ₂) = 0` (Eq. 29) of the second Hamiltonian under `X₂`. -/
theorem fderiv_hh2Hamiltonian_hhSymmetryX2 (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    fderiv ℝ (hh2Hamiltonian αTilde βTilde) z (hhSymmetryX2 αTilde βTilde z) = 0 := by
  rw [(hasFDerivAt_hh2Hamiltonian αTilde βTilde z).fderiv]
  simp [hh2HamiltonianFDeriv, projR4]
  ring

/-! ### Hénon-Heiles versus interacting Pais-Uhlenbeck Hamiltonian reduction -/

/-- Hamiltonian reduction identity (Section 3.3, Eq. 32): eliminating `(y, ẏ)` along any solution
of the integrable Hénon-Heiles system (`g₁ = -1, g₂ = 6`) at energy `ℋ₁ = E` expresses `ℋ₂`
directly in terms of the interacting Pais-Uhlenbeck Hamiltonian `ℋ_PUI`. -/
theorem hh2Hamiltonian_eq_two_hamiltonianPUI_sub (αTilde βTilde E : ℝ) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 3 x) (hy : ContDiff ℝ 2 y)
    (heqX : ∀ t, hhEulerLagrangeXResidual ⟨αTilde, βTilde, -1, 6⟩
      (x t) (y t) (iteratedDeriv 2 x t) = 0)
    {t : ℝ} (hE : hh1Hamiltonian αTilde βTilde (hhJet x y t) = E) :
    hh2Hamiltonian αTilde βTilde (hhJet x y t) =
      2 * hamiltonianPUI ((HHParams.mk αTilde βTilde (-1) 6).toPUParams E) (puJet x t) -
        2 * (αTilde - 4 * βTilde) * E := by
  let p : HHParams := ⟨αTilde, βTilde, -1, 6⟩
  have h3 := hh_x_third_deriv p hx (hy.of_le (by decide)) heqX t
  have hX := heqX t
  rw [hhEulerLagrangeXResidual_def] at hX
  rw [hh1Hamiltonian_def] at hE
  rw [hh2Hamiltonian_def, hamiltonianPUI_def]
  simp only [hhJet_zero, hhJet_one, hhJet_two, hhJet_three,
    puJet_zero, puJet_one, puJet_two, puJet_three,
    HHParams.toPUParams_α, HHParams.toPUParams_β,
    HHParams.toPUParams_g, HHParams.toPUParams_E] at hE ⊢
  dsimp only [p] at h3 hX
  have hy2 : y t ^ 2 = iteratedDeriv 2 x t + αTilde * x t - 6 * x t ^ 2 := by linarith
  have hydy : 2 * y t * iteratedDeriv 1 y t =
      iteratedDeriv 3 x t + αTilde * iteratedDeriv 1 x t - 12 * x t * iteratedDeriv 1 x t := by
    linarith
  have hdy2 : iteratedDeriv 1 y t ^ 2 =
      2 * E - iteratedDeriv 1 x t ^ 2 - αTilde * x t ^ 2 + 4 * x t ^ 3 +
        (2 * x t - βTilde) * (iteratedDeriv 2 x t + αTilde * x t - 6 * x t ^ 2) := by
    linear_combination 2 * hE + (2 * x t - βTilde) * hy2
  linear_combination
    (4 * βTilde - αTilde + 4 * x t) * hdy2 +
    ((4 * βTilde - αTilde) * βTilde + 4 * x t ^ 2 - 4 * x t * βTilde +
      y t ^ 2 + iteratedDeriv 2 x t + αTilde * x t - 6 * x t ^ 2) * hy2 -
    (2 * iteratedDeriv 1 x t) * hydy

end Papers.arxiv_2602_12858
end
end
