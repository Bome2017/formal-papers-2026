module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan K. Zhogolev, Mikhail Y. Petrov,
   Aleksandr O. Makarenko, Mikhail Lapine, Alexey A. Shcherbakov, "Efficient calculation of
   inductive coupling for arrays of wire ring resonators", arXiv:2609.14322 (v1),
   https://arxiv.org/abs/2609.14322. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14322.Defs

import PaperLib.Analysis.RadonTransform.BesselZero
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# First Atkinson--Wilcox Recurrence Term for Parallel Loops (Eqs. 15--16)

Formalization of the first-order far-field Atkinson--Wilcox coefficient
$\mathcal{L}_1^{\|}(\vartheta)$ for two parallel circular wire loops, together with the
geometric angle representation (`eq:Rdr_par`), Bessel--Jacobi--Anger angular integrals,
exact far-field limit (`eq:L1P`), polar vanishing, full $\varphi$-independence of the mutual
inductance and all higher recurrence coefficients, and the missing factor of $k$ in the
intermediate disk-flux expression (`main.tex:204-228`).

## Main declarations

* `Papers.arxiv_2609_14322.exists_angle_deltaB`,
  `Papers.arxiv_2609_14322.dot_R_delta_r_parallel`: polar representation of
  $(\Delta x, \Delta y)$ and Eq. (15) inner product identity.
* `Papers.arxiv_2609_14322.integral_mul_besselJ_zero`,
  `Papers.arxiv_2609_14322.integral_sin_sub_mul_cexp_cos_sub`,
  `Papers.arxiv_2609_14322.integral_cos_sub_mul_cexp_cos_sub`,
  `Papers.arxiv_2609_14322.integral_cos_mul_cexp_cos_sub`,
  `Papers.arxiv_2609_14322.integral_sin_mul_cexp_cos_sub`: radial Bessel integral and angular
  Jacobi--Anger identities.
* `Papers.arxiv_2609_14322.paperEq16MiddleExpr`,
  `Papers.arxiv_2609_14322.paperEq16MiddleExpr_eq`,
  `Papers.arxiv_2609_14322.paperEq16MiddleExpr_mul_k`,
  `Papers.arxiv_2609_14322.paperEq16MiddleExpr_ne_L1Parallel`: intermediate disk-flux formula
  from the paper and proof that it differs from $\mathcal{L}_1^{\|}$ by a factor of $k$.
* `Papers.arxiv_2609_14322.tendsto_farField_mutualInductanceParallel`: far-field limit
  proving $\lim_{R \to \infty} kR e^{-ikR} L_{12}^{\|}(R, \vartheta, \varphi) =
  \mathcal{L}_1^{\|}(\vartheta)$.
* `Papers.arxiv_2609_14322.L1Parallel_zero_polar`,
  `Papers.arxiv_2609_14322.mutualInductanceParallel_indep_phi`,
  `Papers.arxiv_2609_14322.azimuthal_independence_recurrence`: polar vanishing and azimuthal
  independence across the Atkinson--Wilcox recurrence.

## Source correspondence

* `main.tex` (`arXiv:2609.14322v1`):
  * `eq:Rdr_par` (`main.tex:197-200`): `exists_angle_deltaB`, `dot_R_delta_r_parallel`.
  * `eq:L1P` (`main.tex:204-229`): `paperEq16MiddleExpr`, `paperEq16MiddleExpr_eq`,
    `paperEq16MiddleExpr_mul_k`, `paperEq16MiddleExpr_ne_L1Parallel`,
    `tendsto_farField_mutualInductanceParallel`.
  * Azimuthal invariance and polar zeros (`main.tex:231, 292`): `L1Parallel_zero_polar`,
    `mutualInductanceParallel_indep_phi`, `azimuthal_independence_recurrence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_14322

open Filter MeasureTheory Complex Real
open scoped InnerProductSpace Topology

/-! ### Polar representation of transverse displacement and Eq. (15) -/

/-- For any `R : Euclid3`, there exists a planar azimuth `α` such that `R 0 = deltaB R * cos α`
and `R 1 = deltaB R * sin α`. -/
theorem exists_angle_deltaB (R : Euclid3) :
    ∃ α : ℝ, R 0 = deltaB R * Real.cos α ∧ R 1 = deltaB R * Real.sin α := by
  let z : ℂ := ⟨R 0, R 1⟩
  refine ⟨z.arg, ?_⟩
  have hz := Complex.norm_mul_exp_arg_mul_I z
  have hnorm : ‖z‖ = deltaB R := by
    rw [deltaB_def, Complex.norm_eq_sqrt_sq_add_sq]
  have hexp : Complex.exp ((z.arg : ℂ) * Complex.I) =
      (Real.cos z.arg : ℂ) + (Real.sin z.arg : ℂ) * Complex.I :=
    Complex.exp_ofReal_mul_I z.arg
  rw [hnorm, hexp] at hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_mul, zero_add] at hre him
  exact ⟨hre.symm, him.symm⟩

/-- Inner product identity `eq:Rdr_par` for planar displacement vectors between parallel loops. -/
theorem dot_R_delta_r_parallel (R : Euclid3) {α : ℝ}
    (h0 : R 0 = deltaB R * Real.cos α) (h1 : R 1 = deltaB R * Real.sin α)
    (r₂ φ₂ a₁ φ₁ : ℝ) :
    ⟪R, euc3 (r₂ * Real.cos φ₂ - a₁ * Real.cos φ₁)
        (r₂ * Real.sin φ₂ - a₁ * Real.sin φ₁) 0⟫_ℝ =
      deltaB R * (r₂ * Real.cos (φ₂ - α) - a₁ * Real.cos (φ₁ - α)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [euc3_apply_zero, euc3_apply_one, euc3_apply_two, RCLike.inner_apply, conj_trivial,
    zero_mul, add_zero, h0, h1, Real.cos_sub]
  ring

/-! ### Bessel radial integral and Jacobi--Anger angular integrals -/

/-- Radial integral $\int_0^{a_2} r\, J_0(c r)\,dr = \frac{a_2}{c} J_1(c a_2)$ for `c ≠ 0`. -/
theorem integral_mul_besselJ_zero {c : ℝ} (hc : c ≠ 0) (a₂ : ℝ) :
    ∫ r in (0 : ℝ)..a₂, r * Real.besselJ 0 (c * r) = a₂ / c * Real.besselJ 1 (c * a₂) := by
  let F : ℝ → ℝ := fun r ↦ r / c * Real.besselJ 1 (c * r)
  have hderiv : ∀ r ∈ Set.uIcc 0 a₂, HasDerivAt F (r * Real.besselJ 0 (c * r)) r := by
    intro r _
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c r := by
      simpa using (hasDerivAt_id' r).const_mul c
    have hmul : HasDerivAt (fun t ↦ (c * t) * Real.besselJ 1 (c * t))
        ((c * r) * Real.besselJ 0 (c * r) * c) r :=
      (Real.hasDerivAt_mul_besselJ_one (c * r)).comp r hlin
    have hconst : HasDerivAt (fun t ↦ (c ^ 2)⁻¹ * ((c * t) * Real.besselJ 1 (c * t)))
        ((c ^ 2)⁻¹ * ((c * r) * Real.besselJ 0 (c * r) * c)) r := hmul.const_mul (c ^ 2)⁻¹
    have hEq : (fun t ↦ (c ^ 2)⁻¹ * ((c * t) * Real.besselJ 1 (c * t))) = F := by
      ext t
      dsimp only [F]
      field_simp [hc]
    rw [hEq] at hconst
    refine hconst.congr_deriv ?_
    field_simp [hc]
  have hint : IntervalIntegrable (fun r ↦ r * Real.besselJ 0 (c * r)) volume 0 a₂ := by
    refine Continuous.intervalIntegrable ?_ 0 a₂
    have heq : (fun r : ℝ ↦ r * Real.besselJ 0 (c * r)) =
        fun r : ℝ ↦ r * Real.besselJ ((0 : ℕ) : ℝ) (c * r) := by simp
    rw [heq]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- Oddness cancellation
$\int_0^{2\pi} \sin(\phi - \alpha) e^{i x \cos(\phi - \alpha)}\,d\phi = 0$. -/
theorem integral_sin_sub_mul_cexp_cos_sub (x α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Real.sin (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α)) = 0 := by
  let g : ℝ → ℂ := fun u ↦ (Real.sin u : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos u)
  have hper : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    dsimp only [g]
    rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hsub : (∫ φ in (0 : ℝ)..(2 * Real.pi), g (φ - α)) =
      ∫ u in (-α)..(2 * Real.pi - α), g u := by
    simp [intervalIntegral.integral_comp_sub_right g α]
  have hshift := hper.intervalIntegral_add_eq (-α) (-Real.pi)
  rw [show -α + 2 * Real.pi = 2 * Real.pi - α by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  have hodd : ∫ u in (-Real.pi)..Real.pi, g u = 0 := by
    have hneg : ∫ u in (-Real.pi)..Real.pi, g (-u) = ∫ u in (-Real.pi)..Real.pi, g u := by
      simp [intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) g]
    have hgneg : (fun u ↦ g (-u)) = fun u ↦ -g u := funext fun u ↦ by
      dsimp only [g]
      rw [Real.sin_neg, Real.cos_neg]
      simp
    rw [hgneg, intervalIntegral.integral_neg] at hneg
    have h2 : (2 : ℂ) * ∫ u in (-Real.pi)..Real.pi, g u = 0 := by linear_combination -hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact hsub.trans (hshift.trans hodd)

/-- First-order Jacobi--Anger cosine integral
$\int_0^{2\pi} \cos(\phi - \alpha) e^{i x \cos(\phi - \alpha)}\,d\phi = 2\pi i J_1(x)$. -/
theorem integral_cos_sub_mul_cexp_cos_sub (x α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α)) =
      2 * Real.pi * Complex.I * (Real.besselJ 1 x : ℂ) := by
  have hJA := Real.integral_jacobiAnger_sub 1 x α
  have hsin := integral_sin_sub_mul_cexp_cos_sub x α
  have hsplit : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * (φ - α)) *
        Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α))) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α))) +
      Complex.I * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Real.sin (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α)) := by
    have hcongr : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * (φ - α)) *
          Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α))) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((Real.cos (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α)) +
            Complex.I * ((Real.sin (φ - α) : ℂ) *
              Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α)))) := by
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      have harg : Complex.I * ((1 : ℕ) : ℂ) * ((φ : ℂ) - (α : ℂ)) =
          ((φ - α : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I]
      ring
    have hc1 : Continuous fun φ : ℝ ↦
        (Real.cos (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α)) := by
      fun_prop
    have hc2 : Continuous fun φ : ℝ ↦
        Complex.I * ((Real.sin (φ - α) : ℂ) *
          Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α))) := by
      fun_prop
    rw [hcongr, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  rw [hsplit, hsin, mul_zero, add_zero] at hJA
  simpa using hJA

/-- Unshifted cosine character integral
$\int_0^{2\pi} \cos\phi\, e^{i x \cos(\phi - \alpha)}\,d\phi = 2\pi i \cos\alpha\, J_1(x)$. -/
theorem integral_cos_mul_cexp_cos_sub (x α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos φ : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α)) =
      2 * Real.pi * Complex.I * (Real.cos α : ℂ) * (Real.besselJ 1 x : ℂ) := by
  have hcongr : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (Real.cos φ : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α))) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((Real.cos α : ℂ) *
            ((Real.cos (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α))) -
          (Real.sin α : ℂ) *
            ((Real.sin (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α)))) := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hcos : Real.cos φ = Real.cos (φ - α) * Real.cos α - Real.sin (φ - α) * Real.sin α := by
      simpa [sub_add_cancel] using Real.cos_add (φ - α) α
    rw [hcos]
    push_cast
    ring
  have hc1 : Continuous fun φ : ℝ ↦ (Real.cos α : ℂ) *
      ((Real.cos (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α))) := by
    fun_prop
  have hc2 : Continuous fun φ : ℝ ↦ (Real.sin α : ℂ) *
      ((Real.sin (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α))) := by
    fun_prop
  rw [hcongr, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sub_mul_cexp_cos_sub,
    integral_sin_sub_mul_cexp_cos_sub]
  ring

/-- Unshifted sine character integral
$\int_0^{2\pi} \sin\phi\, e^{i x \cos(\phi - \alpha)}\,d\phi = 2\pi i \sin\alpha\, J_1(x)$. -/
theorem integral_sin_mul_cexp_cos_sub (x α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Real.sin φ : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α)) =
      2 * Real.pi * Complex.I * (Real.sin α : ℂ) * (Real.besselJ 1 x : ℂ) := by
  have hcongr : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (Real.sin φ : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α))) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((Real.cos α : ℂ) *
            ((Real.sin (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α))) +
          (Real.sin α : ℂ) *
            ((Real.cos (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α)))) := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hsin : Real.sin φ = Real.sin (φ - α) * Real.cos α + Real.cos (φ - α) * Real.sin α := by
      simpa [sub_add_cancel] using Real.sin_add (φ - α) α
    rw [hsin]
    push_cast
    ring
  have hc1 : Continuous fun φ : ℝ ↦ (Real.cos α : ℂ) *
      ((Real.sin (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α))) := by
    fun_prop
  have hc2 : Continuous fun φ : ℝ ↦ (Real.sin α : ℂ) *
      ((Real.cos (φ - α) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos (φ - α))) := by
    fun_prop
  rw [hcongr, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_sub_mul_cexp_cos_sub,
    integral_cos_sub_mul_cexp_cos_sub]
  ring

/-! ### Intermediate disk-flux expression and missing factor of $k$ (`main.tex:223-226`) -/

/-- Intermediate disk-flux integral from lines 223--224 of `main.tex` (with `Δb / R = sin ϑ`). -/
def paperEq16MiddleExpr (μ₀ k a₁ a₂ ϑ : ℝ) : ℂ :=
  ((μ₀ * Real.sin ϑ * a₁ / (4 * Real.pi) : ℝ) : ℂ) * Complex.I * (k : ℂ) *
    (∫ r₂ in (0 : ℝ)..a₂, (r₂ : ℂ) * ∫ φ₂ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (k : ℂ) * (r₂ : ℂ) * (Real.sin ϑ : ℂ) * (Real.cos φ₂ : ℂ))) *
    ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * (k : ℂ) * (a₁ : ℂ) * (Real.sin ϑ : ℂ) * (Real.cos φ₁ : ℂ)) *
        (Real.cos φ₁ : ℂ)

/-- Definitional unfolding of `paperEq16MiddleExpr`. -/
theorem paperEq16MiddleExpr_def (μ₀ k a₁ a₂ ϑ : ℝ) :
    paperEq16MiddleExpr μ₀ k a₁ a₂ ϑ =
      ((μ₀ * Real.sin ϑ * a₁ / (4 * Real.pi) : ℝ) : ℂ) * Complex.I * (k : ℂ) *
        (∫ r₂ in (0 : ℝ)..a₂, (r₂ : ℂ) * ∫ φ₂ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (k : ℂ) * (r₂ : ℂ) * (Real.sin ϑ : ℂ) * (Real.cos φ₂ : ℂ))) *
        ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (k : ℂ) * (a₁ : ℂ) * (Real.sin ϑ : ℂ) * (Real.cos φ₁ : ℂ)) *
            (Real.cos φ₁ : ℂ) := by
  rw [paperEq16MiddleExpr]

/-- Closed-form evaluation of `paperEq16MiddleExpr` showing that the factor of `k` cancels. -/
theorem paperEq16MiddleExpr_eq (μ₀ k a₁ a₂ ϑ : ℝ) :
    paperEq16MiddleExpr μ₀ k a₁ a₂ ϑ =
      ((Real.pi * μ₀ * a₁ * a₂ *
        Real.besselJ 1 (k * a₁ * Real.sin ϑ) *
        Real.besselJ 1 (k * a₂ * Real.sin ϑ) : ℝ) : ℂ) := by
  rw [paperEq16MiddleExpr_def]
  by_cases hks : k * Real.sin ϑ = 0
  · have hcases : k = 0 ∨ Real.sin ϑ = 0 := mul_eq_zero.mp hks
    rcases hcases with rfl | hsin
    · simp
    · simp [hsin]
  · have hinner2 : (fun r₂ : ℝ ↦ (r₂ : ℂ) * ∫ φ₂ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (k : ℂ) * (r₂ : ℂ) * (Real.sin ϑ : ℂ) * (Real.cos φ₂ : ℂ))) =
        fun r₂ : ℝ ↦
          (2 * Real.pi : ℂ) * ((r₂ * Real.besselJ 0 ((k * Real.sin ϑ) * r₂) : ℝ) : ℂ) := by
      ext r₂
      have harg : (fun φ₂ : ℝ ↦
          Complex.exp (Complex.I * (k : ℂ) * (r₂ : ℂ) * (Real.sin ϑ : ℂ) * (Real.cos φ₂ : ℂ))) =
          fun φ₂ : ℝ ↦
            Complex.exp (Complex.I * ((k * Real.sin ϑ * r₂ : ℝ) : ℂ) * Real.cos (φ₂ - 0)) := by
        ext φ₂; rw [sub_zero]; push_cast; ring_nf
      rw [harg, Real.integral_exp_I_mul_cos_sub]
      push_cast; ring
    have hr2 : (∫ r₂ in (0 : ℝ)..a₂, (r₂ : ℂ) * ∫ φ₂ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (k : ℂ) * (r₂ : ℂ) * (Real.sin ϑ : ℂ) * (Real.cos φ₂ : ℂ))) =
        (2 * Real.pi : ℂ) * ((a₂ / (k * Real.sin ϑ) *
          Real.besselJ 1 (k * a₂ * Real.sin ϑ) : ℝ) : ℂ) := by
      rw [hinner2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        integral_mul_besselJ_zero hks a₂,
        show (k * Real.sin ϑ) * a₂ = k * a₂ * Real.sin ϑ by ring]
    have hphi1 : (∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (k : ℂ) * (a₁ : ℂ) * (Real.sin ϑ : ℂ) * (Real.cos φ₁ : ℂ)) *
          (Real.cos φ₁ : ℂ)) =
        -2 * Real.pi * Complex.I * (Real.besselJ 1 (k * a₁ * Real.sin ϑ) : ℂ) := by
      have harg : (fun φ₁ : ℝ ↦
          Complex.exp (-Complex.I * (k : ℂ) * (a₁ : ℂ) * (Real.sin ϑ : ℂ) * (Real.cos φ₁ : ℂ)) *
            (Real.cos φ₁ : ℂ)) =
          fun φ₁ : ℝ ↦ (Real.cos (φ₁ - 0) : ℂ) *
            Complex.exp (Complex.I * ((-k * a₁ * Real.sin ϑ : ℝ) : ℂ) * Real.cos (φ₁ - 0)) := by
        ext φ₁; rw [sub_zero]; push_cast; ring_nf
      rw [harg, integral_cos_sub_mul_cexp_cos_sub]
      have hodd :
          Real.besselJ 1 (-k * a₁ * Real.sin ϑ) = -Real.besselJ 1 (k * a₁ * Real.sin ϑ) := by
        have ho := Real.odd_besselJ_one (k * a₁ * Real.sin ϑ)
        rwa [show -(k * a₁ * Real.sin ϑ) = -k * a₁ * Real.sin ϑ by ring] at ho
      rw [hodd]
      push_cast; ring
    rw [hr2, hphi1]
    have hk0 : k ≠ 0 := left_ne_zero_of_mul hks
    have hsin0 : Real.sin ϑ ≠ 0 := right_ne_zero_of_mul hks
    calc
      ((μ₀ * Real.sin ϑ * a₁ / (4 * Real.pi) : ℝ) : ℂ) * Complex.I * (k : ℂ) *
          ((2 * Real.pi : ℂ) * ((a₂ / (k * Real.sin ϑ) *
            Real.besselJ 1 (k * a₂ * Real.sin ϑ) : ℝ) : ℂ)) *
          (-2 * Real.pi * Complex.I * (Real.besselJ 1 (k * a₁ * Real.sin ϑ) : ℂ))
          = (((μ₀ * Real.sin ϑ * a₁ / (4 * Real.pi)) * k *
              (2 * Real.pi * (a₂ / (k * Real.sin ϑ) * Real.besselJ 1 (k * a₂ * Real.sin ϑ))) *
              (2 * Real.pi * Real.besselJ 1 (k * a₁ * Real.sin ϑ)) : ℝ) : ℂ) *
            (-(Complex.I * Complex.I)) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
          ring
      _ = ((Real.pi * μ₀ * a₁ * a₂ *
            Real.besselJ 1 (k * a₁ * Real.sin ϑ) * Real.besselJ 1 (k * a₂ * Real.sin ϑ) : ℝ) :
            ℂ) := by
          rw [← sq, Complex.I_sq, neg_neg, mul_one]
          congr 1
          field_simp [Real.pi_ne_zero, hk0, hsin0]
          ring

/-- Multiplying `paperEq16MiddleExpr` by `k` recovers `L1Parallel`. -/
theorem paperEq16MiddleExpr_mul_k (μ₀ k a₁ a₂ ϑ : ℝ) :
    (k : ℂ) * paperEq16MiddleExpr μ₀ k a₁ a₂ ϑ = L1Parallel μ₀ k a₁ a₂ ϑ := by
  rw [paperEq16MiddleExpr_eq, L1Parallel_def]
  push_cast
  ring

private lemma besselJ_one_two_pos : 0 < Real.besselJ 1 2 := by
  let f : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (2 / 2 : ℝ) ^ (2 * j + 1) / (Nat.factorial j * Nat.factorial (j + 1))
  have hs := Real.hasSum_besselJ_natCast 1 2
  have hlim : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (2 * (m + 1)), f j)
      atTop (𝓝 (Real.besselJ 1 2)) := by
    simpa only [f, Nat.cast_one, Function.comp_def] using
      hs.tendsto_sum_nat.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
  have ht0 : (2 / 2 : ℝ) = 1 := div_self two_ne_zero
  have hpair : ∀ m : ℕ, 0 ≤ f (2 * m) + f (2 * m + 1) := by
    intro m
    dsimp only [f]
    have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
    have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
    rw [ht0, one_pow, one_pow, h1, h2]
    have hle : (Nat.factorial (2 * m) * Nat.factorial (2 * m + 1) : ℝ) ≤
        (Nat.factorial (2 * m + 1) * Nat.factorial (2 * m + 2) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.factorial_le (by omega))
    have hpos1 : (0 : ℝ) < (Nat.factorial (2 * m) * Nat.factorial (2 * m + 1) : ℝ) := by
      positivity
    have hinv : (Nat.factorial (2 * m + 1) * Nat.factorial (2 * m + 2) : ℝ)⁻¹ ≤
        (Nat.factorial (2 * m) * Nat.factorial (2 * m + 1) : ℝ)⁻¹ := inv_anti₀ hpos1 hle
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]
    simp only [one_mul, neg_mul, one_div, neg_div]
    linarith
  have hbound : ∀ m : ℕ, (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range (2 * (m + 1)), f j := by
    intro m
    induction m with
    | zero =>
      dsimp only [f]
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    | succ m ih =>
      rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      exact le_add_of_le_of_nonneg ih (hpair (m + 1))
  exact lt_of_lt_of_le (by norm_num) (ge_of_tendsto hlim (Eventually.of_forall hbound))

/-- Counterexample witness showing `paperEq16MiddleExpr` differs from `L1Parallel` at `k = 2`. -/
theorem paperEq16MiddleExpr_ne_L1Parallel :
    paperEq16MiddleExpr 1 2 1 1 (Real.pi / 2) ≠ L1Parallel 1 2 1 1 (Real.pi / 2) := by
  rw [paperEq16MiddleExpr_eq, L1Parallel_def]
  simp only [Real.sin_pi_div_two, mul_one]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re] at hre
  have hpi : 0 < Real.pi := Real.pi_pos
  have hJ : Real.besselJ 1 2 ≠ 0 := besselJ_one_two_pos.ne'
  nlinarith [sq_pos_of_ne_zero hJ]

/-! ### Shared far-field Helmholtz kernel bounds and asymptotics -/

/-- Strict positivity of `‖R • u + Δ‖` for unit `u`, `‖Δ‖ ≤ M`, and `2 * M + 1 ≤ R`. -/
theorem farField_distance_pos {u Δ : Euclid3} (hu : ‖u‖ = 1) {M R : ℝ}
    (hM : 0 ≤ M) (hΔ : ‖Δ‖ ≤ M) (hR : 2 * M + 1 ≤ R) : 0 < ‖R • u + Δ‖ := by
  have hR0 : 0 ≤ R := by linarith
  have htri : R - ‖Δ‖ ≤ ‖R • u + Δ‖ := by
    have h := norm_le_norm_add_norm_sub' (R • u) (-Δ)
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hR0, hu, mul_one] at h
    linarith
  linarith

/-- Uniform far-field bound `‖(kR) e^{-ikR} G_k(‖R u + Δ‖)‖ ≤ 2 |k|` for `R ≥ 2 M + 1`. -/
theorem norm_farField_helmholtz_le {u Δ : Euclid3} (hu : ‖u‖ = 1) {M R k : ℝ}
    (hM : 0 ≤ M) (hΔ : ‖Δ‖ ≤ M) (hR : 2 * M + 1 ≤ R) :
    ‖((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
        helmholtzGreen k ‖R • u + Δ‖‖ ≤ 2 * |k| := by
  have hd_pos : 0 < ‖R • u + Δ‖ := farField_distance_pos hu hM hΔ hR
  have hR0 : 0 ≤ R := by linarith
  have htri : R - M ≤ ‖R • u + Δ‖ := by
    have h := norm_le_norm_add_norm_sub' (R • u) (-Δ)
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hR0, hu, mul_one] at h
    linarith
  have hd_low : R ≤ 2 * ‖R • u + Δ‖ := by linarith
  have hexp1 : ‖Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ))‖ = 1 := by
    rw [show -Complex.I * (k : ℂ) * (R : ℂ) = ((-k * R : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hexp2 : ‖Complex.exp (Complex.I * (k : ℂ) * (‖R • u + Δ‖ : ℂ))‖ = 1 := by
    rw [show Complex.I * (k : ℂ) * (‖R • u + Δ‖ : ℂ) =
        ((k * ‖R • u + Δ‖ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [helmholtzGreen_def, norm_mul, norm_mul, norm_div, hexp1, mul_one, hexp2, one_div,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hd_pos.le,
    abs_mul, abs_of_nonneg hR0]
  calc
    |k| * R * ‖R • u + Δ‖⁻¹ = R * ‖R • u + Δ‖⁻¹ * |k| := by ring
    _ ≤ 2 * |k| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg k)
      rw [← div_eq_mul_inv, div_le_iff₀ hd_pos]
      linarith

/-- Pointwise far-field asymptotics
`k R e^{-ikR} G_k(‖R u + Δ‖) → k e^{ik ⟨u, Δ⟩}` as `R → ∞` for unit `u`. -/
theorem tendsto_farField_helmholtz {u : Euclid3} (hu : ‖u‖ = 1) (Δ : Euclid3) (k : ℝ) :
    Tendsto (fun R : ℝ ↦
        ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
          helmholtzGreen k ‖R • u + Δ‖)
      atTop (𝓝 ((k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (⟪u, Δ⟫_ℝ : ℂ)))) := by
  have hratio : Tendsto (fun R : ℝ ↦ ‖R • u + Δ‖ / R) atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := ‖Δ‖)).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    have hsub : |‖R • u + Δ‖ - R| ≤ ‖Δ‖ := by
      have h := abs_norm_sub_norm_le (R • u + Δ) (R • u)
      simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR0.le, hu] using h
    rw [Real.norm_eq_abs, div_sub_one hR0.ne', abs_div, abs_of_pos hR0]
    exact div_le_div_of_nonneg_right hsub hR0.le
  have hinv_ratio : Tendsto (fun R : ℝ ↦ R / ‖R • u + Δ‖) atTop (𝓝 1) := by
    have hinv := hratio.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R _
    rw [inv_div]
  have hdiff : Tendsto (fun R : ℝ ↦ ‖R • u + Δ‖ - R) atTop (𝓝 ⟪u, Δ⟫_ℝ) := by
    have hnum : Tendsto (fun R : ℝ ↦ 2 * ⟪u, Δ⟫_ℝ + ‖Δ‖ ^ 2 / R) atTop (𝓝 (2 * ⟪u, Δ⟫_ℝ)) := by
      simpa using (tendsto_const_nhds (x := 2 * ⟪u, Δ⟫_ℝ)).add
        ((tendsto_const_nhds (x := ‖Δ‖ ^ 2)).div_atTop tendsto_id)
    have hden : Tendsto (fun R : ℝ ↦ ‖R • u + Δ‖ / R + 1) atTop (𝓝 (1 + 1)) :=
      hratio.add tendsto_const_nhds
    have hdiv := hnum.div hden (by norm_num)
    rw [show (2 * ⟪u, Δ⟫_ℝ) / (1 + 1) = ⟪u, Δ⟫_ℝ by ring] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * ‖Δ‖ + 1)] with R hR
    have hR0 : 0 < R := by linarith [norm_nonneg Δ]
    have hd0 : 0 < ‖R • u + Δ‖ := farField_distance_pos hu (norm_nonneg Δ) le_rfl hR
    have hsum_pos : ‖R • u + Δ‖ + R ≠ 0 := by linarith
    have hsq : ‖R • u + Δ‖ ^ 2 - R ^ 2 = 2 * R * ⟪u, Δ⟫_ℝ + ‖Δ‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hR0.le, hu, mul_one,
        real_inner_smul_left]
      ring
    have hnum_eq : (‖R • u + Δ‖ - R) * (‖R • u + Δ‖ + R) = ‖R • u + Δ‖ ^ 2 - R ^ 2 := by ring
    have hdiv_eq : ‖R • u + Δ‖ - R = (‖R • u + Δ‖ ^ 2 - R ^ 2) / (‖R • u + Δ‖ + R) :=
      eq_div_of_mul_eq hsum_pos hnum_eq
    simp only [Pi.div_apply]
    rw [hdiv_eq, hsq]
    field_simp [hR0.ne', hsum_pos]
  have hlim : Tendsto (fun R : ℝ ↦
      (k : ℂ) * ((R / ‖R • u + Δ‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * ((‖R • u + Δ‖ - R : ℝ) : ℂ)))
      atTop (𝓝 ((k : ℂ) * (1 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (⟪u, Δ⟫_ℝ : ℂ)))) := by
    refine (tendsto_const_nhds.mul
      (Complex.continuous_ofReal.tendsto _ |>.comp hinv_ratio)).mul ?_
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp hdiff))
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * ‖Δ‖ + 1)] with R hR
  rw [helmholtzGreen_def]
  have hexp : Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (‖R • u + Δ‖ : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * ((‖R • u + Δ‖ - R : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (k : ℂ) * ((R / ‖R • u + Δ‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * ((‖R • u + Δ‖ - R : ℝ) : ℂ))
        = ((k * R : ℝ) : ℂ) * (‖R • u + Δ‖ : ℂ)⁻¹ *
            (Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
              Complex.exp (Complex.I * (k : ℂ) * (‖R • u + Δ‖ : ℂ))) := by
          rw [← hexp]
          push_cast
          ring
    _ = ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
          (Complex.exp (Complex.I * (k : ℂ) * (‖R • u + Δ‖ : ℂ)) / (‖R • u + Δ‖ : ℂ)) := by
          rw [div_eq_mul_inv]
          ring

/-! ### Eq. (16) far-field limit for parallel loops -/

private lemma norm_parOffset_le (a₁ a₂ φ₁ φ₂ : ℝ) :
    ‖euc3 (a₂ * Real.cos φ₂ - a₁ * Real.cos φ₁)
      (a₂ * Real.sin φ₂ - a₁ * Real.sin φ₁) 0‖ ≤ |a₁| + |a₂| := by
  have hsplit : euc3 (a₂ * Real.cos φ₂ - a₁ * Real.cos φ₁)
      (a₂ * Real.sin φ₂ - a₁ * Real.sin φ₁) 0 =
      euc3 (a₂ * Real.cos φ₂) (a₂ * Real.sin φ₂) 0 -
        euc3 (a₁ * Real.cos φ₁) (a₁ * Real.sin φ₁) 0 := by
    ext i; fin_cases i <;> simp
  have hnorm_circ : ∀ a φ : ℝ, ‖euc3 (a * Real.cos φ) (a * Real.sin φ) 0‖ = |a| := fun a φ ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_euc3, sq_abs]
    calc
      (a * Real.cos φ) ^ 2 + (a * Real.sin φ) ^ 2 + 0 ^ 2
          = a ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = a ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  calc
    ‖euc3 (a₂ * Real.cos φ₂ - a₁ * Real.cos φ₁) (a₂ * Real.sin φ₂ - a₁ * Real.sin φ₁) 0‖
        ≤ ‖euc3 (a₂ * Real.cos φ₂) (a₂ * Real.sin φ₂) 0‖ +
          ‖euc3 (a₁ * Real.cos φ₁) (a₁ * Real.sin φ₁) 0‖ := by
      rw [hsplit]; exact norm_sub_le _ _
    _ = |a₁| + |a₂| := by rw [hnorm_circ, hnorm_circ, add_comm]

private lemma parRadicand_eq_norm_sq (a₁ a₂ : ℝ) (R : Euclid3) (φ₂ φ₁ : ℝ) :
    coeffAPar a₁ a₂ R φ₂ + coeffBPar a₁ a₂ R φ₂ * Real.cos φ₁ +
        coeffCPar a₁ a₂ R φ₂ * Real.sin φ₁ =
      ‖R + euc3 (a₂ * Real.cos φ₂ - a₁ * Real.cos φ₁)
        (a₂ * Real.sin φ₂ - a₁ * Real.sin φ₁) 0‖ ^ 2 := by
  rw [coeffAPar_def, coeffBPar_def, coeffCPar_def, deltaB_def,
    Real.sq_sqrt (by positivity), norm_add_sq_real, norm_sq_euc3,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [euc3_apply_zero, euc3_apply_one, euc3_apply_two, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  have h1 : (Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2) = 1 := Real.cos_sq_add_sin_sq φ₁
  have h2 : (Real.cos φ₂ ^ 2 + Real.sin φ₂ ^ 2) = 1 := Real.cos_sq_add_sin_sq φ₂
  linear_combination -a₁ ^ 2 * h1 - a₂ ^ 2 * h2

private lemma integral_par_limit_eval (μ₀ k a₁ a₂ ϑ φ : ℝ) :
    ((μ₀ * a₁ * a₂ / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          (Real.cos (φ₂ - φ₁) : ℂ) * ((k : ℂ) * Complex.exp (Complex.I * (k : ℂ) *
            (⟪sphericalUnitVec ϑ φ, euc3 (a₂ * Real.cos φ₂ - a₁ * Real.cos φ₁)
              (a₂ * Real.sin φ₂ - a₁ * Real.sin φ₁) 0⟫_ℝ : ℂ))) =
      L1Parallel μ₀ k a₁ a₂ ϑ := by
  have hinner_dot : ∀ φ₂ φ₁ : ℝ,
      ⟪sphericalUnitVec ϑ φ, euc3 (a₂ * Real.cos φ₂ - a₁ * Real.cos φ₁)
        (a₂ * Real.sin φ₂ - a₁ * Real.sin φ₁) 0⟫_ℝ =
        Real.sin ϑ * (a₂ * Real.cos (φ₂ - φ) - a₁ * Real.cos (φ₁ - φ)) := by
    intro φ₂ φ₁
    rw [sphericalUnitVec_def, inner_euc3, Real.cos_sub, Real.cos_sub]
    ring
  have hinner_int : ∀ φ₂ : ℝ, (∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
      (Real.cos (φ₂ - φ₁) : ℂ) * ((k : ℂ) * Complex.exp (Complex.I * (k : ℂ) *
        (⟪sphericalUnitVec ϑ φ, euc3 (a₂ * Real.cos φ₂ - a₁ * Real.cos φ₁)
          (a₂ * Real.sin φ₂ - a₁ * Real.sin φ₁) 0⟫_ℝ : ℂ)))) =
      (k : ℂ) * Complex.exp (Complex.I * ((k * a₂ * Real.sin ϑ : ℝ) : ℂ) *
          Real.cos (φ₂ - φ)) *
        (Real.cos (φ₂ - φ) : ℂ) *
        (-2 * Real.pi * Complex.I * (Real.besselJ 1 (k * a₁ * Real.sin ϑ) : ℂ)) := by
    intro φ₂
    let E₂ : ℂ := Complex.exp (Complex.I * ((k * a₂ * Real.sin ϑ : ℝ) : ℂ) * Real.cos (φ₂ - φ))
    let E₁ : ℝ → ℂ := fun φ₁ ↦
      Complex.exp (Complex.I * ((-k * a₁ * Real.sin ϑ : ℝ) : ℂ) * Real.cos (φ₁ - φ))
    have hcongr : (∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos (φ₂ - φ₁) : ℂ) * ((k : ℂ) * Complex.exp (Complex.I * (k : ℂ) *
          (⟪sphericalUnitVec ϑ φ, euc3 (a₂ * Real.cos φ₂ - a₁ * Real.cos φ₁)
            (a₂ * Real.sin φ₂ - a₁ * Real.sin φ₁) 0⟫_ℝ : ℂ)))) =
        ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          (((k : ℂ) * E₂ * (Real.cos (φ₂ - φ) : ℂ)) * ((Real.cos (φ₁ - φ) : ℂ) * E₁ φ₁) +
           ((k : ℂ) * E₂ * (Real.sin (φ₂ - φ) : ℂ)) * ((Real.sin (φ₁ - φ) : ℂ) * E₁ φ₁)) := by
      refine intervalIntegral.integral_congr fun φ₁ _ ↦ ?_
      rw [hinner_dot]
      have hcos : Real.cos (φ₂ - φ₁) =
          Real.cos (φ₂ - φ) * Real.cos (φ₁ - φ) + Real.sin (φ₂ - φ) * Real.sin (φ₁ - φ) := by
        simpa [sub_sub_sub_cancel_right] using Real.cos_sub (φ₂ - φ) (φ₁ - φ)
      have hexp : Complex.exp (Complex.I * (k : ℂ) *
          ((Real.sin ϑ * (a₂ * Real.cos (φ₂ - φ) - a₁ * Real.cos (φ₁ - φ)) : ℝ) : ℂ)) =
          E₂ * E₁ φ₁ := by
        dsimp only [E₂, E₁]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hcos, hexp]
      push_cast
      ring
    have hc1 : Continuous fun φ₁ : ℝ ↦
        ((k : ℂ) * E₂ * (Real.cos (φ₂ - φ) : ℂ)) * ((Real.cos (φ₁ - φ) : ℂ) * E₁ φ₁) := by
      fun_prop
    have hc2 : Continuous fun φ₁ : ℝ ↦
        ((k : ℂ) * E₂ * (Real.sin (φ₂ - φ) : ℂ)) * ((Real.sin (φ₁ - φ) : ℂ) * E₁ φ₁) := by
      fun_prop
    rw [hcongr, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_sub_mul_cexp_cos_sub,
      integral_sin_sub_mul_cexp_cos_sub, mul_zero, add_zero]
    have hodd :
        Real.besselJ 1 (-k * a₁ * Real.sin ϑ) = -Real.besselJ 1 (k * a₁ * Real.sin ϑ) := by
      have ho := Real.odd_besselJ_one (k * a₁ * Real.sin ϑ)
      rwa [show -(k * a₁ * Real.sin ϑ) = -k * a₁ * Real.sin ϑ by ring] at ho
    rw [hodd]
    dsimp only [E₂]
    push_cast
    ring
  simp_rw [hinner_int]
  have houter_congr : (∫ φ₂ in (0 : ℝ)..(2 * Real.pi),
      (k : ℂ) * Complex.exp (Complex.I * ((k * a₂ * Real.sin ϑ : ℝ) : ℂ) *
        Real.cos (φ₂ - φ)) * (Real.cos (φ₂ - φ) : ℂ) *
      (-2 * Real.pi * Complex.I * (Real.besselJ 1 (k * a₁ * Real.sin ϑ) : ℂ))) =
      ((k : ℂ) * (-2 * Real.pi * Complex.I * (Real.besselJ 1 (k * a₁ * Real.sin ϑ) : ℂ))) *
        ∫ φ₂ in (0 : ℝ)..(2 * Real.pi),
          (Real.cos (φ₂ - φ) : ℂ) *
            Complex.exp (Complex.I * ((k * a₂ * Real.sin ϑ : ℝ) : ℂ) * Real.cos (φ₂ - φ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ₂ _ ↦ ?_
    ring
  rw [houter_congr, integral_cos_sub_mul_cexp_cos_sub, L1Parallel_def]
  calc
    ((μ₀ * a₁ * a₂ / (4 * Real.pi) : ℝ) : ℂ) *
        ((k : ℂ) * (-2 * Real.pi * Complex.I * (Real.besselJ 1 (k * a₁ * Real.sin ϑ) : ℂ)) *
          (2 * Real.pi * Complex.I * (Real.besselJ 1 (k * a₂ * Real.sin ϑ) : ℂ)))
        = (((μ₀ * a₁ * a₂ / (4 * Real.pi)) * k *
            (2 * Real.pi * Real.besselJ 1 (k * a₁ * Real.sin ϑ)) *
            (2 * Real.pi * Real.besselJ 1 (k * a₂ * Real.sin ϑ)) : ℝ) : ℂ) *
          (-(Complex.I * Complex.I)) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        ring
    _ = ((Real.pi * μ₀ * k * a₁ * a₂ * Real.besselJ 1 (k * a₁ * Real.sin ϑ) *
          Real.besselJ 1 (k * a₂ * Real.sin ϑ) : ℝ) : ℂ) := by
        rw [← sq, Complex.I_sq, neg_neg, mul_one]
        congr 1
        field_simp [Real.pi_ne_zero]
        ring

/-- **Eq. (16) Far-Field Limit for Parallel Loops**:
$\lim_{R \to \infty} k R e^{-ikR} L_{12}^{\|}(R, \vartheta, \varphi) =
\mathcal{L}_1^{\|}(\vartheta)$
for all parameters $\mu_0, k, a_1, a_2, \vartheta, \varphi \in \mathbb{R}$. -/
theorem tendsto_farField_mutualInductanceParallel (μ₀ k a₁ a₂ ϑ φ : ℝ) :
    Tendsto (fun R : ℝ ↦
        ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
          mutualInductanceParallel μ₀ k a₁ a₂ (sphericalVec R ϑ φ))
      atTop (𝓝 (L1Parallel μ₀ k a₁ a₂ ϑ)) := by
  let u := sphericalUnitVec ϑ φ
  have hu : ‖u‖ = 1 := norm_sphericalUnitVec ϑ φ
  let M : ℝ := |a₁| + |a₂|
  have hM : 0 ≤ M := by positivity
  let Δ : ℝ → ℝ → Euclid3 := fun φ₂ φ₁ ↦
    euc3 (a₂ * Real.cos φ₂ - a₁ * Real.cos φ₁) (a₂ * Real.sin φ₂ - a₁ * Real.sin φ₁) 0
  let F : ℝ → ℝ → ℝ → ℂ := fun R φ₂ φ₁ ↦
    (Real.cos (φ₂ - φ₁) : ℂ) * (((k * R : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) * helmholtzGreen k ‖R • u + Δ φ₂ φ₁‖)
  have hF_bound : ∀ {R : ℝ}, 2 * M + 1 ≤ R → ∀ φ₂ φ₁ : ℝ, ‖F R φ₂ φ₁‖ ≤ 2 * |k| := by
    intro R hR φ₂ φ₁
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |Real.cos (φ₂ - φ₁)| * ‖((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
          helmholtzGreen k ‖R • u + Δ φ₂ φ₁‖‖
          ≤ 1 * (2 * |k|) :=
        mul_le_mul (Real.abs_cos_le_one _)
          (norm_farField_helmholtz_le hu hM (norm_parOffset_le a₁ a₂ φ₁ φ₂) hR)
          (norm_nonneg _) zero_le_one
      _ = 2 * |k| := one_mul _
  have hF_cont : ∀ {R : ℝ}, 2 * M + 1 ≤ R → Continuous (fun p : ℝ × ℝ ↦ F R p.1 p.2) := by
    intro R hR
    have hΔ_cont : Continuous (fun p : ℝ × ℝ ↦ Δ p.1 p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ Δ p.1 p.2) = fun p ↦
          (a₂ * Real.cos p.1 - a₁ * Real.cos p.2) • euc3 1 0 0 +
            (a₂ * Real.sin p.1 - a₁ * Real.sin p.2) • euc3 0 1 0 +
            (0 : ℝ) • euc3 0 0 1 := funext fun p ↦ euc3_eq_basis_sum _ _ _
      rw [heq]
      fun_prop
    have hd_cont : Continuous (fun p : ℝ × ℝ ↦ ‖R • u + Δ p.1 p.2‖) :=
      (continuous_const.add hΔ_cont).norm
    have hd_ne : ∀ p : ℝ × ℝ, (‖R • u + Δ p.1 p.2‖ : ℂ) ≠ 0 := fun p ↦
      Complex.ofReal_ne_zero.mpr
        (farField_distance_pos hu hM (norm_parOffset_le a₁ a₂ p.2 p.1) hR).ne'
    have hG_cont : Continuous (fun p : ℝ × ℝ ↦ helmholtzGreen k ‖R • u + Δ p.1 p.2‖) := by
      simp only [helmholtzGreen_def]
      refine Continuous.div ?_ (Complex.continuous_ofReal.comp hd_cont) hd_ne
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hd_cont))
    dsimp only [F]
    exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_fst.sub continuous_snd))).mul (continuous_const.mul hG_cont)
  have hinner_lim : ∀ φ₂ : ℝ, Tendsto (fun R : ℝ ↦ ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), F R φ₂ φ₁)
      atTop (𝓝 (∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos (φ₂ - φ₁) : ℂ) * ((k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (⟪u, Δ φ₂ φ₁⟫_ℝ : ℂ))))) := by
    intro φ₂
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 * |k|) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_ge_atTop (2 * M + 1)] with R hR
      exact ((hF_cont hR).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (2 * M + 1)] with R hR
      exact ae_of_all _ fun φ₁ _ ↦ hF_bound hR φ₂ φ₁
    · refine ae_of_all _ fun φ₁ _ ↦ ?_
      exact tendsto_const_nhds.mul (tendsto_farField_helmholtz hu (Δ φ₂ φ₁) k)
  have houter_lim : Tendsto (fun R : ℝ ↦
      ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), F R φ₂ φ₁)
      atTop (𝓝 (∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos (φ₂ - φ₁) : ℂ) * ((k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (⟪u, Δ φ₂ φ₁⟫_ℝ : ℂ))))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 * |k| * (2 * Real.pi)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_ge_atTop (2 * M + 1)] with R hR
      have hGcont : Continuous (fun φ₂ : ℝ ↦ ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), F R φ₂ φ₁) := by
        refine intervalIntegral.continuous_of_dominated_interval
          (bound := fun _ ↦ 2 * |k|) ?_ ?_ intervalIntegrable_const ?_
        · intro φ₂
          exact ((hF_cont hR).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · intro φ₂
          exact ae_of_all _ fun φ₁ _ ↦ hF_bound hR φ₂ φ₁
        · exact ae_of_all _ fun φ₁ _ ↦ (hF_cont hR).comp (continuous_id.prodMk continuous_const)
      exact hGcont.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (2 * M + 1)] with R hR
      refine ae_of_all _ fun φ₂ _ ↦ ?_
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
        (b := 2 * Real.pi) (C := 2 * |k|) (f := F R φ₂) fun φ₁ _ ↦ hF_bound hR φ₂ φ₁
      simpa [Real.two_pi_pos.le] using hbd
    · exact ae_of_all _ fun φ₂ _ ↦ hinner_lim φ₂
  have hscaled := houter_lim.const_mul ((μ₀ * a₁ * a₂ / (4 * Real.pi) : ℝ) : ℂ)
  rw [integral_par_limit_eval μ₀ k a₁ a₂ ϑ φ] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * M + 1)] with R hR
  rw [mutualInductanceParallel_def]
  let c₀ : ℂ := ((μ₀ * a₁ * a₂ / (4 * Real.pi) : ℝ) : ℂ)
  let cR : ℂ := ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ))
  have hR_rewrite : ∀ φ₂ : ℝ, (∫ φ₁ in (0 : ℝ)..(2 * Real.pi), F R φ₂ φ₁) =
      cR * ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), ((Real.cos (φ₂ - φ₁) : ℝ) : ℂ) *
        helmholtzGreen k (Real.sqrt (coeffAPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ +
          coeffBPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ * Real.cos φ₁ +
          coeffCPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ * Real.sin φ₁)) := by
    intro φ₂
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ₁ _ ↦ ?_
    have hsq : Real.sqrt (coeffAPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ +
        coeffBPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ * Real.cos φ₁ +
        coeffCPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ * Real.sin φ₁) = ‖R • u + Δ φ₂ φ₁‖ := by
      rw [parRadicand_eq_norm_sq, sphericalVec_def, Real.sqrt_sq (norm_nonneg _)]
    rw [hsq]
    dsimp only [F, cR]
    ring
  simp_rw [hR_rewrite, intervalIntegral.integral_const_mul]
  dsimp only [c₀, cR]
  ring

/-! ### Polar vanishing and azimuthal independence (`main.tex:231, 292`) -/

/-- Polar vanishing $\mathcal{L}_1^{\|}(0) = \mathcal{L}_1^{\|}(\pi) = 0$. -/
theorem L1Parallel_zero_polar (μ₀ k a₁ a₂ : ℝ) :
    L1Parallel μ₀ k a₁ a₂ 0 = 0 ∧ L1Parallel μ₀ k a₁ a₂ Real.pi = 0 := by
  simp [L1Parallel_def]

/-- Exact $\varphi$-independence of `mutualInductanceParallel` in spherical coordinates. -/
theorem mutualInductanceParallel_indep_phi (μ₀ k a₁ a₂ R ϑ φ : ℝ) :
    mutualInductanceParallel μ₀ k a₁ a₂ (sphericalVec R ϑ φ) =
      mutualInductanceParallel μ₀ k a₁ a₂ (sphericalVec R ϑ 0) := by
  rw [mutualInductanceParallel_def, mutualInductanceParallel_def]
  congr 1
  let F₀ : ℝ → ℝ → ℂ := fun u₂ u₁ ↦
    ((Real.cos (u₂ - u₁) : ℝ) : ℂ) * helmholtzGreen k
      (Real.sqrt (coeffAPar a₁ a₂ (sphericalVec R ϑ 0) u₂ +
        coeffBPar a₁ a₂ (sphericalVec R ϑ 0) u₂ * Real.cos u₁ +
        coeffCPar a₁ a₂ (sphericalVec R ϑ 0) u₂ * Real.sin u₁))
  have hshift_rad : ∀ φ₂ φ₁ : ℝ,
      coeffAPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ +
          coeffBPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ * Real.cos φ₁ +
          coeffCPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ * Real.sin φ₁ =
        coeffAPar a₁ a₂ (sphericalVec R ϑ 0) (φ₂ - φ) +
          coeffBPar a₁ a₂ (sphericalVec R ϑ 0) (φ₂ - φ) * Real.cos (φ₁ - φ) +
          coeffCPar a₁ a₂ (sphericalVec R ϑ 0) (φ₂ - φ) * Real.sin (φ₁ - φ) := by
    intro φ₂ φ₁
    have hRnorm : ∀ p : ℝ, ‖R • sphericalUnitVec ϑ p‖ ^ 2 = R ^ 2 := fun p ↦ by
      rw [norm_smul, norm_sphericalUnitVec, mul_one, Real.norm_eq_abs, sq_abs]
    rw [parRadicand_eq_norm_sq, parRadicand_eq_norm_sq, sphericalVec_def, sphericalVec_def,
      norm_add_sq_real, norm_add_sq_real, hRnorm φ, hRnorm 0, real_inner_smul_left,
      real_inner_smul_left, sphericalUnitVec_def, sphericalUnitVec_def, inner_euc3, inner_euc3]
    have hnorm_diff :
        ‖euc3 (a₂ * Real.cos φ₂ - a₁ * Real.cos φ₁)
            (a₂ * Real.sin φ₂ - a₁ * Real.sin φ₁) 0‖ ^ 2 =
          ‖euc3 (a₂ * Real.cos (φ₂ - φ) - a₁ * Real.cos (φ₁ - φ))
            (a₂ * Real.sin (φ₂ - φ) - a₁ * Real.sin (φ₁ - φ)) 0‖ ^ 2 := by
      rw [norm_sq_euc3, norm_sq_euc3]
      have h1 : Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₁
      have h2 : Real.cos φ₂ ^ 2 + Real.sin φ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₂
      have h3 : Real.cos (φ₁ - φ) ^ 2 + Real.sin (φ₁ - φ) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (φ₁ - φ)
      have h4 : Real.cos (φ₂ - φ) ^ 2 + Real.sin (φ₂ - φ) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (φ₂ - φ)
      have h5 : Real.cos φ₂ * Real.cos φ₁ + Real.sin φ₂ * Real.sin φ₁ =
          Real.cos (φ₂ - φ) * Real.cos (φ₁ - φ) + Real.sin (φ₂ - φ) * Real.sin (φ₁ - φ) := by
        rw [← Real.cos_sub φ₂ φ₁, ← Real.cos_sub (φ₂ - φ) (φ₁ - φ), sub_sub_sub_cancel_right]
      linear_combination a₁ ^ 2 * (h1 - h3) + a₂ ^ 2 * (h2 - h4) - 2 * a₁ * a₂ * h5
    rw [hnorm_diff, Real.cos_zero, Real.sin_zero]
    have hsub1 : Real.cos φ * Real.cos φ₁ + Real.sin φ * Real.sin φ₁ = Real.cos (φ₁ - φ) := by
      rw [Real.cos_sub]; ring
    have hsub2 : Real.cos φ * Real.cos φ₂ + Real.sin φ * Real.sin φ₂ = Real.cos (φ₂ - φ) := by
      rw [Real.cos_sub]; ring
    linear_combination 2 * R * Real.sin ϑ * a₂ * hsub2 - 2 * R * Real.sin ϑ * a₁ * hsub1
  have hinner : ∀ φ₂ : ℝ,
      (∫ φ₁ in (0 : ℝ)..(2 * Real.pi), ((Real.cos (φ₂ - φ₁) : ℝ) : ℂ) * helmholtzGreen k
        (Real.sqrt (coeffAPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ +
          coeffBPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ * Real.cos φ₁ +
          coeffCPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ * Real.sin φ₁))) =
      ∫ u₁ in (0 : ℝ)..(2 * Real.pi), F₀ (φ₂ - φ) u₁ := by
    intro φ₂
    have hcongr : (∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
        ((Real.cos (φ₂ - φ₁) : ℝ) : ℂ) * helmholtzGreen k
          (Real.sqrt (coeffAPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ +
            coeffBPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ * Real.cos φ₁ +
            coeffCPar a₁ a₂ (sphericalVec R ϑ φ) φ₂ * Real.sin φ₁))) =
        ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), F₀ (φ₂ - φ) (φ₁ - φ) := by
      refine intervalIntegral.integral_congr fun φ₁ _ ↦ ?_
      dsimp only [F₀]
      rw [hshift_rad φ₂ φ₁, sub_sub_sub_cancel_right]
    have hper1 : Function.Periodic (F₀ (φ₂ - φ)) (2 * Real.pi) := fun u₁ ↦ by
      dsimp only [F₀]
      rw [show φ₂ - φ - (u₁ + 2 * Real.pi) = (φ₂ - φ - u₁) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hsub1 : (∫ φ₁ in (0 : ℝ)..(2 * Real.pi), F₀ (φ₂ - φ) (φ₁ - φ)) =
        ∫ u₁ in (-φ)..(2 * Real.pi - φ), F₀ (φ₂ - φ) u₁ := by
      simp [intervalIntegral.integral_comp_sub_right (F₀ (φ₂ - φ)) φ]
    have hshift1 := hper1.intervalIntegral_add_eq (-φ) 0
    rw [show -φ + 2 * Real.pi = 2 * Real.pi - φ by ring, zero_add] at hshift1
    exact hcongr.trans (hsub1.trans hshift1)
  simp_rw [hinner]
  let G : ℝ → ℂ := fun u₂ ↦ ∫ u₁ in (0 : ℝ)..(2 * Real.pi), F₀ u₂ u₁
  have hper2 : Function.Periodic G (2 * Real.pi) := fun u₂ ↦ by
    dsimp only [G]
    refine intervalIntegral.integral_congr fun u₁ _ ↦ ?_
    simp only [F₀, coeffAPar_def, coeffBPar_def, coeffCPar_def,
      show u₂ + 2 * Real.pi - u₁ = (u₂ - u₁) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsub2 : (∫ φ₂ in (0 : ℝ)..(2 * Real.pi), G (φ₂ - φ)) =
      ∫ u₂ in (-φ)..(2 * Real.pi - φ), G u₂ := by
    simp [intervalIntegral.integral_comp_sub_right G φ]
  have hshift2 := hper2.intervalIntegral_add_eq (-φ) 0
  rw [show -φ + 2 * Real.pi = 2 * Real.pi - φ by ring, zero_add] at hshift2
  exact hsub2.trans hshift2

/-- If `L 1` is $\varphi$-independent, every `L n` (`1 ≤ n`) is continuous in $\vartheta$, and
the sequence satisfies the forward Atkinson--Wilcox recurrence away from the poles
`Real.sin ϑ ≠ 0`, then every `L n` (`1 ≤ n`) is $\varphi$-independent for all `ϑ` (`main.tex:231`).
-/
theorem azimuthal_independence_recurrence (L : ℕ → ℝ → ℝ → ℂ)
    (hcont : ∀ n : ℕ, 1 ≤ n → ∀ φ : ℝ, Continuous (fun t ↦ L n t φ))
    (h1 : ∀ ϑ φ₁ φ₂ : ℝ, L 1 ϑ φ₁ = L 1 ϑ φ₂)
    (hrec : ∀ n : ℕ, 1 ≤ n → ∀ ϑ φ : ℝ, Real.sin ϑ ≠ 0 →
      L (n + 1) ϑ φ = atkinsonWilcoxRecurrenceStep (L n) n ϑ φ) :
    ∀ n : ℕ, 1 ≤ n → ∀ ϑ φ₁ φ₂ : ℝ, L n ϑ φ₁ = L n ϑ φ₂ := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    intro hn
    rcases n with _ | m
    · exact h1
    · have ihm : ∀ ϑ φ₁ φ₂ : ℝ, L (m + 1) ϑ φ₁ = L (m + 1) ϑ φ₂ := ih (Nat.succ_pos m)
      have hnonpolar : ∀ ϑ : ℝ, Real.sin ϑ ≠ 0 → ∀ φ₁ φ₂ : ℝ,
          L (m + 2) ϑ φ₁ = L (m + 2) ϑ φ₂ := by
        intro ϑ hsin φ₁ φ₂
        rw [hrec (m + 1) (Nat.succ_pos m) ϑ φ₁ hsin,
          hrec (m + 1) (Nat.succ_pos m) ϑ φ₂ hsin,
          atkinsonWilcoxRecurrenceStep_def, atkinsonWilcoxRecurrenceStep_def,
          angularLaplacian_def, angularLaplacian_def]
        have hL : L (m + 1) ϑ φ₁ = L (m + 1) ϑ φ₂ := ihm ϑ φ₁ φ₂
        have hfun_t : (fun t ↦ L (m + 1) t φ₁) = fun t ↦ L (m + 1) t φ₂ :=
          funext fun t ↦ ihm t φ₁ φ₂
        have hconst_p : (fun p ↦ L (m + 1) ϑ p) = fun _ ↦ L (m + 1) ϑ 0 :=
          funext fun p ↦ ihm ϑ p 0
        have hid2_p : ∀ φ, iteratedDeriv 2 (fun p ↦ L (m + 1) ϑ p) φ = 0 := fun φ ↦ by
          rw [hconst_p, iteratedDeriv_const]; simp
        rw [hL, hfun_t, hid2_p φ₁, hid2_p φ₂]
      intro ϑ φ₁ φ₂
      by_cases hsin : Real.sin ϑ ≠ 0
      · exact hnonpolar ϑ hsin φ₁ φ₂
      · push Not at hsin
        have hcos : Real.cos ϑ ≠ 0 := by
          intro hc
          have h1s := Real.sin_sq_add_cos_sq ϑ
          rw [hsin, hc] at h1s
          norm_num at h1s
        let tseq : ℕ → ℝ := fun j ↦ ϑ + ((j : ℝ) + 1)⁻¹
        have ht_lim : Filter.Tendsto tseq Filter.atTop (𝓝 ϑ) := by
          simpa [tseq] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
        have ht_sin : ∀ j : ℕ, Real.sin (tseq j) ≠ 0 := fun j ↦ by
          have hj_pos : 0 < ((j : ℝ) + 1)⁻¹ := by positivity
          have hj_lt : ((j : ℝ) + 1)⁻¹ < Real.pi := by
            have h1 : ((j : ℝ) + 1)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
            linarith [Real.two_le_pi]
          have hs_pos : 0 < Real.sin ((j : ℝ) + 1)⁻¹ :=
            Real.sin_pos_of_pos_of_lt_pi hj_pos hj_lt
          dsimp [tseq]
          rw [Real.sin_add, hsin, zero_mul, zero_add]
          exact mul_ne_zero hcos hs_pos.ne'
        have hL1 : Filter.Tendsto (fun j : ℕ ↦ L (m + 2) (tseq j) φ₁) Filter.atTop
            (𝓝 (L (m + 2) ϑ φ₁)) :=
          ((hcont (m + 2) hn φ₁).tendsto ϑ).comp ht_lim
        have hL2 : Filter.Tendsto (fun j : ℕ ↦ L (m + 2) (tseq j) φ₂) Filter.atTop
            (𝓝 (L (m + 2) ϑ φ₂)) :=
          ((hcont (m + 2) hn φ₂).tendsto ϑ).comp ht_lim
        have hL1' : Filter.Tendsto (fun j : ℕ ↦ L (m + 2) (tseq j) φ₁) Filter.atTop
            (𝓝 (L (m + 2) ϑ φ₂)) :=
          hL2.congr fun j ↦ (hnonpolar (tseq j) (ht_sin j) φ₁ φ₂).symm
        exact tendsto_nhds_unique hL1 hL1'

end Papers.arxiv_2609_14322

end
