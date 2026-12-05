module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasur Matrasulov, Jambul Yusupov, Matthias
   Ehrhardt, "Transparent Boundary Conditions for the Heat Equation on Metric Graphs",
   arXiv:2608.12937 (v1), https://arxiv.org/abs/2608.12937v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# One-Dimensional Heat Equation and Gaussian Heat Kernel

Formalizes the one-dimensional time-dependent heat equation and its Gaussian fundamental
solution on the real line from Section 2 of Matrasulov, Yusupov, and Ehrhardt
(`arXiv:2608.12937v1`).

## Main declarations

- `HasHeatDeriv1D` / `IsHeatSolution1D`: classical differentiability and PDE satisfaction
  $\partial_t u = \kappa^2 \partial_x^2 u$ on $\mathbb{R} \times (0, \infty)$.
- `gaussianInitial`: Gaussian initial temperature profile $u_0 \exp(-(x - x_0)^2 / (2\sigma^2))$.
- `gaussianHeatKernel`: normalized Gaussian heat kernel with unit spatial integral.
- `gaussianHeatSolution`: general-amplitude Gaussian solution matching `gaussianInitial` at $t = 0$.
- `gaussianHeatSolution_hasHeatDeriv1D` / `gaussianHeatKernel_isHeatSolution1D`: exact PDE
  verification for all $x \in \mathbb{R}$ and $t > 0$.
- `integral_gaussianHeatKernel`: unit total heat conservation $\int_{\mathbb{R}} G(x,t)\,dx = 1$.

## Source correspondence

- `main.tex`, Section 2, Eqs. (`\eqref{eq:heat}`,
  `\eqref{initial_gaussian}`, and Eq. (3) at lines 189–210).

## Formalization Notes

- Eq. (3) (`main.tex`, line 203) omits the prefactor $u_0 \sigma \sqrt{2\pi}$ relative to the
  general initial amplitude $u_0$ in Eq. (`\eqref{initial_gaussian}`), so Eq. (3) corresponds to
  the unit-integral normalization $u_0 = (\sigma\sqrt{2\pi})^{-1}$. Both `gaussianHeatKernel`
  and the general-amplitude `gaussianHeatSolution` are formalized below.
-/

@[expose] public section

namespace Papers.arxiv_2608_12937

open MeasureTheory

/-- Pointwise classical derivatives and satisfaction of the one-dimensional heat equation
$\partial_t u(x, t) = \kappa^2 \partial_x^2 u(x, t)$ at $(x, t)$. -/
def HasHeatDeriv1D (κ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  ∃ ux uxx ut : ℝ,
    HasDerivAt (fun z ↦ u z t) ux x ∧
    HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) uxx x ∧
    HasDerivAt (u x) ut t ∧
    ut = κ ^ 2 * uxx

/-- The pointwise heat equation expressed directly in terms of `deriv`. -/
theorem HasHeatDeriv1D.deriv_eq {κ : ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : HasHeatDeriv1D κ u x t) :
    deriv (u x) t = κ ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by
  rcases h with ⟨_, uxx, ut, _, hxx, ht, heq⟩
  rw [ht.deriv, hxx.deriv, heq]

/-- A function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a classical solution to the
one-dimensional heat equation on $\mathbb{R} \times (0, \infty)$. -/
def IsHeatSolution1D (κ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, 0 < t → HasHeatDeriv1D κ u x t

/-- Gaussian initial temperature profile
$u(x, 0) = u_0 \exp\bigl(-(x - x_0)^2 / (2\sigma^2)\bigr)$. -/
noncomputable def gaussianInitial (u₀ x₀ σ x : ℝ) : ℝ :=
  u₀ * Real.exp (-((x - x₀) ^ 2 / (2 * σ ^ 2)))

theorem gaussianInitial_def (u₀ x₀ σ x : ℝ) :
    gaussianInitial u₀ x₀ σ x = u₀ * Real.exp (-((x - x₀) ^ 2 / (2 * σ ^ 2))) :=
  rfl

/-- Normalized Gaussian heat kernel on the real line with diffusivity $\kappa^2$:
$$G(x, t) = \frac{1}{\sqrt{2\pi(\sigma^2 + 2\kappa^2 t)}}
\exp\!\left(-\frac{(x - x_0)^2}{2(\sigma^2 + 2\kappa^2 t)}\right).$$ -/
noncomputable def gaussianHeatKernel (x₀ σ κ x t : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * (σ ^ 2 + 2 * κ ^ 2 * t))) *
    Real.exp (-((x - x₀) ^ 2 / (2 * (σ ^ 2 + 2 * κ ^ 2 * t))))

theorem gaussianHeatKernel_def (x₀ σ κ x t : ℝ) :
    gaussianHeatKernel x₀ σ κ x t =
      (1 / Real.sqrt (2 * Real.pi * (σ ^ 2 + 2 * κ ^ 2 * t))) *
        Real.exp (-((x - x₀) ^ 2 / (2 * (σ ^ 2 + 2 * κ ^ 2 * t)))) :=
  rfl

/-- General-amplitude Gaussian solution to the one-dimensional heat equation with initial peak
$u_0$, center $x_0$, width $\sigma > 0$, and diffusivity $\kappa^2$. -/
noncomputable def gaussianHeatSolution (u₀ x₀ σ κ x t : ℝ) : ℝ :=
  (u₀ * σ / Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * t)) *
    Real.exp (-((x - x₀) ^ 2 / (2 * (σ ^ 2 + 2 * κ ^ 2 * t))))

theorem gaussianHeatSolution_def (u₀ x₀ σ κ x t : ℝ) :
    gaussianHeatSolution u₀ x₀ σ κ x t =
      (u₀ * σ / Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * t)) *
        Real.exp (-((x - x₀) ^ 2 / (2 * (σ ^ 2 + 2 * κ ^ 2 * t)))) :=
  rfl

/-- `gaussianHeatKernel` is the unit-mass specialization of `gaussianHeatSolution` with
$u_0 = (\sigma\sqrt{2\pi})^{-1}$. -/
theorem gaussianHeatKernel_eq_gaussianHeatSolution {σ : ℝ} (hσ : 0 < σ)
    (x₀ κ x t : ℝ) :
    gaussianHeatKernel x₀ σ κ x t =
      gaussianHeatSolution (1 / (σ * Real.sqrt (2 * Real.pi))) x₀ σ κ x t := by
  rw [gaussianHeatKernel_def, gaussianHeatSolution_def]
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [Real.sqrt_mul hpi]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hsqrt_pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  congr 1
  field_simp [hσ_ne, hsqrt_pi_ne]

/-- At $t = 0$ and $\sigma > 0$, `gaussianHeatSolution` equals `gaussianInitial`. -/
@[simp]
theorem gaussianHeatSolution_zero (u₀ x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ x : ℝ) :
    gaussianHeatSolution u₀ x₀ σ κ x 0 = gaussianInitial u₀ x₀ σ x := by
  rw [gaussianHeatSolution_def, gaussianInitial_def]
  simp [Real.sqrt_sq hσ.le, hσ.ne']

/-- At $t = 0$ and $\sigma > 0$, `gaussianHeatKernel` equals `gaussianInitial` with normalized
peak $(\sigma\sqrt{2\pi})^{-1}$. -/
@[simp]
theorem gaussianHeatKernel_zero (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ x : ℝ) :
    gaussianHeatKernel x₀ σ κ x 0 =
      gaussianInitial (1 / (σ * Real.sqrt (2 * Real.pi))) x₀ σ x := by
  rw [gaussianHeatKernel_eq_gaussianHeatSolution hσ, gaussianHeatSolution_zero _ x₀ hσ]

private lemma hasDerivAt_gaussian_space (u₀ x₀ σ κ t x : ℝ) :
    HasDerivAt (fun z ↦ gaussianHeatSolution u₀ x₀ σ κ z t)
      (-((x - x₀) / (σ ^ 2 + 2 * κ ^ 2 * t)) * gaussianHeatSolution u₀ x₀ σ κ x t) x := by
  unfold gaussianHeatSolution
  have h1 : HasDerivAt (fun z ↦ z - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
  have h2 : HasDerivAt (fun z ↦ (z - x₀) ^ 2) (2 * (x - x₀) ^ 1 * 1) x := h1.pow 2
  have h3 : HasDerivAt (fun z ↦ -((z - x₀) ^ 2 / (2 * (σ ^ 2 + 2 * κ ^ 2 * t))))
      (-(2 * (x - x₀) ^ 1 * 1 / (2 * (σ ^ 2 + 2 * κ ^ 2 * t)))) x :=
    (h2.div_const _).neg
  refine ((h3.exp).const_mul (u₀ * σ / Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * t))).congr_deriv ?_
  have h2_ne : (2 : ℝ) ≠ 0 := two_ne_zero
  field_simp [h2_ne]

private lemma hasDerivAt_gaussian_space_second (u₀ x₀ σ κ t x : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ gaussianHeatSolution u₀ x₀ σ κ z t) y)
      ((((x - x₀) / (σ ^ 2 + 2 * κ ^ 2 * t)) ^ 2 - 1 / (σ ^ 2 + 2 * κ ^ 2 * t)) *
        gaussianHeatSolution u₀ x₀ σ κ x t) x := by
  have hfn : (fun y ↦ deriv (fun z ↦ gaussianHeatSolution u₀ x₀ σ κ z t) y) =
      (fun y ↦ -((y - x₀) / (σ ^ 2 + 2 * κ ^ 2 * t)) * gaussianHeatSolution u₀ x₀ σ κ y t) := by
    ext y
    exact (hasDerivAt_gaussian_space u₀ x₀ σ κ t y).deriv
  rw [hfn]
  have hlin : HasDerivAt (fun y ↦ -((y - x₀) / (σ ^ 2 + 2 * κ ^ 2 * t)))
      (-(1 / (σ ^ 2 + 2 * κ ^ 2 * t))) x := by
    refine (((hasDerivAt_id x).sub_const x₀).div_const _).neg.congr_deriv ?_
    ring
  refine (hlin.mul (hasDerivAt_gaussian_space u₀ x₀ σ κ t x)).congr_deriv ?_
  ring

private lemma hasDerivAt_gaussian_time (u₀ x₀ σ κ x t : ℝ)
    (hV : 0 < σ ^ 2 + 2 * κ ^ 2 * t) :
    HasDerivAt (gaussianHeatSolution u₀ x₀ σ κ x)
      (κ ^ 2 * (((x - x₀) / (σ ^ 2 + 2 * κ ^ 2 * t)) ^ 2 - 1 / (σ ^ 2 + 2 * κ ^ 2 * t)) *
        gaussianHeatSolution u₀ x₀ σ κ x t) t := by
  unfold gaussianHeatSolution
  have hV_deriv : HasDerivAt (fun s ↦ σ ^ 2 + 2 * κ ^ 2 * s) (2 * κ ^ 2) t := by
    refine (((hasDerivAt_id t).const_mul (2 * κ ^ 2)).const_add (σ ^ 2)).congr_deriv ?_
    ring
  have hV_ne : σ ^ 2 + 2 * κ ^ 2 * t ≠ 0 := hV.ne'
  have hsqrt_pos : 0 < Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * t) := Real.sqrt_pos.mpr hV
  have hsqrt_ne : Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * t) ≠ 0 := hsqrt_pos.ne'
  have hsqrt_deriv : HasDerivAt (fun s ↦ Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * s))
      (2 * κ ^ 2 / (2 * Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * t))) t :=
    hV_deriv.sqrt hV_ne
  have hinv_deriv : HasDerivAt (fun s ↦ (Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * s))⁻¹)
      (-(2 * κ ^ 2 / (2 * Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * t))) /
        Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * t) ^ 2) t :=
    hsqrt_deriv.inv hsqrt_ne
  have hamp : HasDerivAt (fun s ↦ u₀ * σ / Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * s))
      ((u₀ * σ) * (-(2 * κ ^ 2 / (2 * Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * t))) /
        Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * t) ^ 2)) t := by
    simpa [div_eq_mul_inv] using hinv_deriv.const_mul (u₀ * σ)
  have h2V_deriv : HasDerivAt (fun s ↦ 2 * (σ ^ 2 + 2 * κ ^ 2 * s)) (2 * (2 * κ ^ 2)) t :=
    hV_deriv.const_mul 2
  have h2V_ne : 2 * (σ ^ 2 + 2 * κ ^ 2 * t) ≠ 0 := by positivity
  have hexp_arg : HasDerivAt (fun s ↦ -((x - x₀) ^ 2 / (2 * (σ ^ 2 + 2 * κ ^ 2 * s))))
      (-((x - x₀) ^ 2 * (-(2 * (2 * κ ^ 2)) / (2 * (σ ^ 2 + 2 * κ ^ 2 * t)) ^ 2))) t := by
    have hinv2 := (h2V_deriv.inv h2V_ne).const_mul ((x - x₀) ^ 2)
    have hneg := hinv2.neg
    convert hneg using 1
    ext s
    simp [div_eq_mul_inv]
  refine (hamp.mul hexp_arg.exp).congr_deriv ?_
  have hsq : Real.sqrt (σ ^ 2 + 2 * κ ^ 2 * t) ^ 2 = σ ^ 2 + 2 * κ ^ 2 * t :=
    Real.sq_sqrt hV.le
  set V := σ ^ 2 + 2 * κ ^ 2 * t
  set S := Real.sqrt V
  have hS_sq : S ^ 2 = V := hsq
  have hV_ne' : V ≠ 0 := hV_ne
  have hS_ne' : S ≠ 0 := hsqrt_ne
  have halg : (u₀ * σ) * (-(2 * κ ^ 2 / (2 * S)) / S ^ 2) =
      -(u₀ * σ * κ ^ 2 / (S * V)) := by
    calc (u₀ * σ) * (-(2 * κ ^ 2 / (2 * S)) / S ^ 2)
        = -(u₀ * σ * κ ^ 2 / (S * S ^ 2)) := by field_simp [hS_ne']
      _ = -(u₀ * σ * κ ^ 2 / (S * V)) := by rw [hS_sq]
  rw [halg]
  field_simp [hV_ne', hS_ne']
  ring

/-- `gaussianHeatSolution` satisfies the one-dimensional heat equation at every $(x, t)$
whenever $\sigma^2 + 2\kappa^2 t > 0$. -/
theorem gaussianHeatSolution_hasHeatDeriv1D (u₀ x₀ σ κ x t : ℝ)
    (hV : 0 < σ ^ 2 + 2 * κ ^ 2 * t) :
    HasHeatDeriv1D κ (gaussianHeatSolution u₀ x₀ σ κ) x t := by
  refine ⟨-((x - x₀) / (σ ^ 2 + 2 * κ ^ 2 * t)) * gaussianHeatSolution u₀ x₀ σ κ x t,
    (((x - x₀) / (σ ^ 2 + 2 * κ ^ 2 * t)) ^ 2 - 1 / (σ ^ 2 + 2 * κ ^ 2 * t)) *
      gaussianHeatSolution u₀ x₀ σ κ x t,
    κ ^ 2 * (((x - x₀) / (σ ^ 2 + 2 * κ ^ 2 * t)) ^ 2 - 1 / (σ ^ 2 + 2 * κ ^ 2 * t)) *
      gaussianHeatSolution u₀ x₀ σ κ x t,
    hasDerivAt_gaussian_space u₀ x₀ σ κ t x,
    hasDerivAt_gaussian_space_second u₀ x₀ σ κ t x,
    hasDerivAt_gaussian_time u₀ x₀ σ κ x t hV,
    by ring⟩

/-- `gaussianHeatSolution` is a global classical solution of the 1D heat equation on
$\mathbb{R} \times (0, \infty)$ for any $\sigma > 0$. -/
theorem gaussianHeatSolution_isHeatSolution1D (u₀ x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    IsHeatSolution1D κ (gaussianHeatSolution u₀ x₀ σ κ) := by
  intro x t ht
  apply gaussianHeatSolution_hasHeatDeriv1D
  have h1 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h2 : 0 ≤ 2 * κ ^ 2 * t := by positivity
  linarith

/-- `gaussianHeatKernel` is a global classical solution of the 1D heat equation on
$\mathbb{R} \times (0, \infty)$ for any $\sigma > 0$. -/
theorem gaussianHeatKernel_isHeatSolution1D (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    IsHeatSolution1D κ (gaussianHeatKernel x₀ σ κ) := by
  intro x t ht
  have heq : gaussianHeatKernel x₀ σ κ =
      gaussianHeatSolution (1 / (σ * Real.sqrt (2 * Real.pi))) x₀ σ κ := by
    ext y s
    exact gaussianHeatKernel_eq_gaussianHeatSolution hσ x₀ κ y s
  rw [heq]
  exact gaussianHeatSolution_isHeatSolution1D _ x₀ hσ κ x t ht

/-- Unit total spatial heat integral $\int_{\mathbb{R}} G(x, t)\,dx = 1$ for $\sigma > 0$
and $t \ge 0$. -/
theorem integral_gaussianHeatKernel (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, gaussianHeatKernel x₀ σ κ x t = 1 := by
  have hV : 0 < σ ^ 2 + 2 * κ ^ 2 * t := by
    have h1 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have h2 : 0 ≤ 2 * κ ^ 2 * t := by positivity
    linarith
  have hshift : (∫ x : ℝ, gaussianHeatKernel x₀ σ κ x t) =
      ∫ y : ℝ, (1 / Real.sqrt (2 * Real.pi * (σ ^ 2 + 2 * κ ^ 2 * t))) *
        Real.exp (-(1 / (2 * (σ ^ 2 + 2 * κ ^ 2 * t))) * y ^ 2) := by
    rw [← integral_add_right_eq_self _ x₀]
    congr 1 with x
    rw [gaussianHeatKernel_def]
    ring_nf
  rw [hshift, integral_const_mul, integral_gaussian (1 / (2 * (σ ^ 2 + 2 * κ ^ 2 * t)))]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi / (1 / (2 * (σ ^ 2 + 2 * κ ^ 2 * t))) =
      2 * Real.pi * (σ ^ 2 + 2 * κ ^ 2 * t) := by
    field_simp [hV.ne']
  rw [h1]
  have hsqrt_ne : Real.sqrt (2 * Real.pi * (σ ^ 2 + 2 * κ ^ 2 * t)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt_ne]

end Papers.arxiv_2608_12937
