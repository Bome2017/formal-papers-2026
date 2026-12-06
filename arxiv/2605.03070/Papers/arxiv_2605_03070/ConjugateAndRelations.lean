module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nihan Aliyev, Shahin Mamedov, "Solution of
   the boundary problem for the axial-vector field in the hard-wall AdS/QCD model",
   arXiv:2605.03070 (v1), https://arxiv.org/abs/2605.03070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03070.Equation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conjugate Differential Operators and Main Integral Relations

Formalization of Sections 4, 5, 6, 7, and 8 of Nihan Aliyev and Shahin Mamedov, "Solution of the
boundary problem for the axial-vector field in the hard-wall AdS/QCD model"
(`arXiv:2605.03070v1`), constructing the first and second conjugate differential operators, their
variation-of-constants solutions and fundamental kernels, the first and second main integral
relations, the boundary derivative necessity conditions `A'(0) = A'(z₀) = 0`, the repaired
infrared boundary value relation for `A(z₀)`, and the repaired Volterra–Fredholm integral
equation for `A`.

## Main declarations

- Heaviside step function:
  - `Papers.arxiv_2605_03070.heavisideStep`,
    `Papers.arxiv_2605_03070.heavisideStep_def`,
    `Papers.arxiv_2605_03070.heavisideStep_apply`,
    `Papers.arxiv_2605_03070.heavisideStep_pos`,
    `Papers.arxiv_2605_03070.heavisideStep_zero`,
    `Papers.arxiv_2605_03070.heavisideStep_neg`
- First conjugate operator and Lagrange identity:
  - `Papers.arxiv_2605_03070.firstConjugateOp`,
    `Papers.arxiv_2605_03070.firstConjugateOp_def`,
    `Papers.arxiv_2605_03070.firstConjugateOp_apply`,
    `Papers.arxiv_2605_03070.integral_firstConjugateOp_eq`,
    `Papers.arxiv_2605_03070.integral_firstConjugateOp_eq_of_zero_left`
- First fundamental solution and variation of constants:
  - `Papers.arxiv_2605_03070.firstConjugateKernel`,
    `Papers.arxiv_2605_03070.firstConjugateKernel_def`,
    `Papers.arxiv_2605_03070.firstConjugateKernel_apply`,
    `Papers.arxiv_2605_03070.firstConjugateKernel_of_lt`,
    `Papers.arxiv_2605_03070.firstConjugateKernel_of_gt`,
    `Papers.arxiv_2605_03070.firstConjugateKernel_self`,
    `Papers.arxiv_2605_03070.firstConjugateOp_firstConjugateKernel_eq_zero`
  - `Papers.arxiv_2605_03070.firstConjugateSolution`,
    `Papers.arxiv_2605_03070.firstConjugateSolution_def`,
    `Papers.arxiv_2605_03070.firstConjugateSolution_apply`,
    `Papers.arxiv_2605_03070.hasDerivAt_firstConjugateSolution`,
    `Papers.arxiv_2605_03070.firstConjugateOp_firstConjugateSolution_eq`
- First main relation and repaired infrared boundary value relation:
  - `Papers.arxiv_2605_03070.firstMainRelation`,
    `Papers.arxiv_2605_03070.boundaryValueAtIR_of_isAxialRescaledBVP`
- Second conjugate operator and fundamental solution:
  - `Papers.arxiv_2605_03070.secondConjugateOp`,
    `Papers.arxiv_2605_03070.secondConjugateOp_def`,
    `Papers.arxiv_2605_03070.secondConjugateOp_apply`
  - `Papers.arxiv_2605_03070.secondConjugateKernel`,
    `Papers.arxiv_2605_03070.secondConjugateKernel_def`,
    `Papers.arxiv_2605_03070.secondConjugateKernel_apply`,
    `Papers.arxiv_2605_03070.secondConjugateKernel_of_lt`,
    `Papers.arxiv_2605_03070.secondConjugateKernel_of_gt`,
    `Papers.arxiv_2605_03070.secondConjugateKernel_self`,
    `Papers.arxiv_2605_03070.secondConjugateOp_secondConjugateKernel_eq_zero`
  - `Papers.arxiv_2605_03070.secondConjugateSolution`,
    `Papers.arxiv_2605_03070.secondConjugateSolution_def`,
    `Papers.arxiv_2605_03070.secondConjugateSolution_apply`,
    `Papers.arxiv_2605_03070.hasDerivAt_secondConjugateSolution`,
    `Papers.arxiv_2605_03070.secondConjugateOp_secondConjugateSolution_eq`
- Second main relation, necessity conditions, and repaired Volterra–Fredholm equation:
  - `Papers.arxiv_2605_03070.secondMainRelation`,
    `Papers.arxiv_2605_03070.derivWithin_zero_at_left_of_isAxialRescaledBVP`,
    `Papers.arxiv_2605_03070.derivWithin_zero_at_right_of_isAxialRescaledBVP`,
    `Papers.arxiv_2605_03070.volterraFredholmEquation_of_isAxialRescaledBVP`

## Source correspondence

In `main.tex` (`arXiv:2605.03070v1`):
- Section 4 (Eqs. (16)–(17)): `firstConjugateOp`, `integral_firstConjugateOp_eq`.
- Section 5 (Eqs. (18)–(30)): `heavisideStep`, `firstConjugateKernel`,
  `firstConjugateSolution`, `hasDerivAt_firstConjugateSolution`,
  `firstConjugateOp_firstConjugateSolution_eq`, `firstConjugateOp_firstConjugateKernel_eq_zero`.
- Section 6 (Eqs. (31)–(34)): `firstMainRelation`,
  `boundaryValueAtIR_of_isAxialRescaledBVP`.
- Section 7 (Eqs. (67)–(86)): `secondConjugateOp`, `secondConjugateKernel`,
  `secondConjugateSolution`, `hasDerivAt_secondConjugateSolution`,
  `secondConjugateOp_secondConjugateSolution_eq`,
  `secondConjugateOp_secondConjugateKernel_eq_zero`.
- Section 8 (Eqs. (37)–(39)): `secondMainRelation`,
  `derivWithin_zero_at_left_of_isAxialRescaledBVP`,
  `derivWithin_zero_at_right_of_isAxialRescaledBVP`,
  `volterraFredholmEquation_of_isAxialRescaledBVP`.

## Formalization Notes

- In `arXiv:2605.03070v1`, Eq. (17) omits the lower-endpoint integration-by-parts boundary term
  `+ 2 A(0) B(0)` arising from `-A(z) B(z)|_0^{z₀}` and `-A(z)(z B(z))'|_0^{z₀}` when `B(0) ≠ 0`;
  `integral_firstConjugateOp_eq` restores `+ 2 * A 0 * B 0`, and
  `integral_firstConjugateOp_eq_of_zero_left` recovers Eq. (17) under the additional hypothesis
  `B 0 = 0`.
- In `arXiv:2605.03070v1`, Eq. (33) writes `A(z₀) = 1/2 - (1/2) ∫_0^{z₀} f(z) A(z) dz` and
  Eq. (39) correspondingly has constant term `+ 1/2` (from omitting the lower-endpoint contribution
  `2 A(0) B(0, 0) = 1` at `t = 0`); evaluating the first main relation at `t = 0` with `A(0) = 1`
  yields `A(z₀) = 1 - (1/2) ∫_0^{z₀} f(z) A(z) dz` (`boundaryValueAtIR_of_isAxialRescaledBVP`) and
  constant term `+ 1` (`volterraFredholmEquation_of_isAxialRescaledBVP`).
-/

public section

namespace Papers.arxiv_2605_03070

open Filter MeasureTheory Set
open scoped Topology ContDiff

/-! ### 1. Heaviside Step Function -/

/-- Symmetric Heaviside step function taking values `1` on `(0, ∞)`, `1 / 2` at `0`, and `0` on
`(-∞, 0)`. -/
@[nolint defsWithUnderscore]
noncomputable def heavisideStep (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x = 0 then 1 / 2 else 0

/-- Definitional equation for `heavisideStep`. -/
theorem heavisideStep_def :
    heavisideStep = fun x : ℝ ↦ if 0 < x then 1 else if x = 0 then 1 / 2 else 0 := by rfl

/-- Evaluation lemma for `heavisideStep`. -/
@[simp, grind =]
theorem heavisideStep_apply (x : ℝ) :
    heavisideStep x = if 0 < x then 1 else if x = 0 then 1 / 2 else 0 := by rfl

/-- Value of `heavisideStep` at a strictly positive real number. -/
theorem heavisideStep_pos {x : ℝ} (hx : 0 < x) : heavisideStep x = 1 := by
  rw [heavisideStep_apply]
  split_ifs
  rfl

/-- Value of `heavisideStep` at zero. -/
theorem heavisideStep_zero : heavisideStep 0 = 1 / 2 := by
  rw [heavisideStep_apply]
  norm_num

/-- Value of `heavisideStep` at a strictly negative real number. -/
theorem heavisideStep_neg {x : ℝ} (hx : x < 0) : heavisideStep x = 0 := by
  rw [heavisideStep_apply]
  split_ifs with h1 h2
  · exact absurd h1 (not_lt.mpr hx.le)
  · exact absurd h2 hx.ne
  · rfl

/-! ### 2. First Conjugate Operator and Lagrange Identity -/

/-- First formal conjugate differential operator $B \mapsto z B''(z) + 3 B'(z)$ associated with
$A \mapsto z A''(z) - A'(z)$. -/
@[nolint defsWithUnderscore]
noncomputable def firstConjugateOp (B : ℝ → ℝ) (z : ℝ) : ℝ :=
  z * deriv (deriv B) z + 3 * deriv B z

/-- Definitional equation for `firstConjugateOp`. -/
theorem firstConjugateOp_def :
    firstConjugateOp = fun (B : ℝ → ℝ) (z : ℝ) ↦ z * deriv (deriv B) z + 3 * deriv B z := by rfl

/-- Evaluation lemma for `firstConjugateOp`. -/
@[simp, grind =]
theorem firstConjugateOp_apply (B : ℝ → ℝ) (z : ℝ) :
    firstConjugateOp B z = z * deriv (deriv B) z + 3 * deriv B z := by rfl

/-- Lagrange integration-by-parts identity for the first conjugate operator on `[0, z₀]` when
`A'(z₀) = 0`, including the lower-endpoint boundary term `2 * A 0 * B 0`. -/
theorem integral_firstConjugateOp_eq {z₀ : ℝ} (hz₀ : 0 < z₀) {A B : ℝ → ℝ}
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (hAz₀ : deriv A z₀ = 0) :
    ∫ z in (0 : ℝ)..z₀, (z * deriv (deriv A) z - deriv A z) * B z =
      -A z₀ * (deriv B z₀ * z₀ + 2 * B z₀) + 2 * A 0 * B 0 +
        ∫ z in (0 : ℝ)..z₀, A z * firstConjugateOp B z := by
  have hA1 : ContDiff ℝ 1 A := hA.of_le (by norm_num)
  have hB1 : ContDiff ℝ 1 B := hB.of_le (by norm_num)
  have hAd : Differentiable ℝ A := hA1.differentiable (by norm_num)
  have hBd : Differentiable ℝ B := hB1.differentiable (by norm_num)
  have hA'd : Differentiable ℝ (deriv A) := hA.differentiable_deriv_two
  have hB'd : Differentiable ℝ (deriv B) := hB.differentiable_deriv_two
  have hA'cont : Continuous (deriv A) := hA1.continuous_deriv_one
  have hB'cont : Continuous (deriv B) := hB1.continuous_deriv_one
  have hA1' : ContDiff ℝ 1 (deriv A) :=
    (contDiff_succ_iff_deriv.mp (by rw [show (1 : ℕ∞ω) + 1 = 2 from rfl]; exact hA)).2.2
  have hB1' : ContDiff ℝ 1 (deriv B) :=
    (contDiff_succ_iff_deriv.mp (by rw [show (1 : ℕ∞ω) + 1 = 2 from rfl]; exact hB)).2.2
  have hA''cont : Continuous (deriv (deriv A)) := hA1'.continuous_deriv_one
  have hB''cont : Continuous (deriv (deriv B)) := hB1'.continuous_deriv_one
  let F : ℝ → ℝ := fun z ↦ z * deriv A z * B z - A z * (z * deriv B z + 2 * B z)
  have hF_deriv : ∀ z : ℝ, HasDerivAt F
      ((z * deriv (deriv A) z - deriv A z) * B z - A z * firstConjugateOp B z) z := by
    intro z
    have h1 : HasDerivAt (fun y ↦ y * deriv A y * B y)
        ((1 * deriv A z + z * deriv (deriv A) z) * B z +
          (z * deriv A z) * deriv B z) z :=
      ((hasDerivAt_id z).mul (hA'd z).hasDerivAt).mul (hBd z).hasDerivAt
    have h2 : HasDerivAt (fun y ↦ A y * (y * deriv B y + 2 * B y))
        (deriv A z * (z * deriv B z + 2 * B z) +
          A z * ((1 * deriv B z + z * deriv (deriv B) z) + 2 * deriv B z)) z :=
      (hAd z).hasDerivAt.mul
        (((hasDerivAt_id z).mul (hB'd z).hasDerivAt).add ((hBd z).hasDerivAt.const_mul 2))
    refine (h1.sub h2).congr_deriv ?_
    rw [firstConjugateOp_apply]
    ring
  have hInt1 : IntervalIntegrable
      (fun z ↦ (z * deriv (deriv A) z - deriv A z) * B z) volume 0 z₀ :=
    (((continuous_id.mul hA''cont).sub hA'cont).mul hB.continuous).intervalIntegrable 0 z₀
  have hInt2 : IntervalIntegrable (fun z ↦ A z * firstConjugateOp B z) volume 0 z₀ := by
    simp only [firstConjugateOp_def]
    have hcont : Continuous (fun z ↦ A z * (z * deriv (deriv B) z + 3 * deriv B z)) := by
      fun_prop
    exact hcont.intervalIntegrable 0 z₀
  have hFTC : ∫ z in (0 : ℝ)..z₀,
      ((z * deriv (deriv A) z - deriv A z) * B z - A z * firstConjugateOp B z) =
      F z₀ - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz₀.le
      (fun z _ ↦ (hF_deriv z).continuousAt.continuousWithinAt)
      (fun z _ ↦ hF_deriv z) (hInt1.sub hInt2)
  rw [intervalIntegral.integral_sub hInt1 hInt2] at hFTC
  have hFz₀ : F z₀ = -A z₀ * (deriv B z₀ * z₀ + 2 * B z₀) := by
    simp only [F, hAz₀, mul_zero, zero_mul, zero_sub]
    ring
  have hF0 : F 0 = -2 * A 0 * B 0 := by
    simp only [F, zero_mul, zero_add, zero_sub]
    ring
  rw [hFz₀, hF0] at hFTC
  linarith

/-- Lagrange integration-by-parts identity for the first conjugate operator when `B 0 = 0`. -/
theorem integral_firstConjugateOp_eq_of_zero_left {z₀ : ℝ} (hz₀ : 0 < z₀) {A B : ℝ → ℝ}
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (hAz₀ : deriv A z₀ = 0) (hB0 : B 0 = 0) :
    ∫ z in (0 : ℝ)..z₀, (z * deriv (deriv A) z - deriv A z) * B z =
      -A z₀ * (deriv B z₀ * z₀ + 2 * B z₀) +
        ∫ z in (0 : ℝ)..z₀, A z * firstConjugateOp B z := by
  rw [integral_firstConjugateOp_eq hz₀ hA hB hAz₀, hB0]
  ring

/-! ### 3. First Fundamental Solution and Variation of Constants -/

/-- Fundamental kernel $\theta(z - t) \frac{z^2 - t^2}{2 z^2}$ for the first conjugate operator. -/
@[nolint defsWithUnderscore]
noncomputable def firstConjugateKernel (z t : ℝ) : ℝ :=
  heavisideStep (z - t) * ((z ^ 2 - t ^ 2) / (2 * z ^ 2))

/-- Definitional equation for `firstConjugateKernel`. -/
theorem firstConjugateKernel_def :
    firstConjugateKernel = fun z t : ℝ ↦
      heavisideStep (z - t) * ((z ^ 2 - t ^ 2) / (2 * z ^ 2)) := by rfl

/-- Evaluation lemma for `firstConjugateKernel`. -/
@[simp, grind =]
theorem firstConjugateKernel_apply (z t : ℝ) :
    firstConjugateKernel z t =
      heavisideStep (z - t) * ((z ^ 2 - t ^ 2) / (2 * z ^ 2)) := by rfl

/-- Vanishing of `firstConjugateKernel z t` when `z < t`. -/
theorem firstConjugateKernel_of_lt {z t : ℝ} (h : z < t) :
    firstConjugateKernel z t = 0 := by
  rw [firstConjugateKernel_apply, heavisideStep_neg (sub_neg.mpr h), zero_mul]

/-- Explicit formula for `firstConjugateKernel z t` when `t < z`. -/
theorem firstConjugateKernel_of_gt {z t : ℝ} (h : t < z) :
    firstConjugateKernel z t = (z ^ 2 - t ^ 2) / (2 * z ^ 2) := by
  rw [firstConjugateKernel_apply, heavisideStep_pos (sub_pos.mpr h), one_mul]

/-- Vanishing of `firstConjugateKernel` along the diagonal `z = t`. -/
@[grind =]
theorem firstConjugateKernel_self (z : ℝ) : firstConjugateKernel z z = 0 := by
  simp [firstConjugateKernel_apply]

/-- Away from the diagonal (`t < z` and `0 < z`), `y ↦ firstConjugateKernel y t` solves the
homogeneous first conjugate equation at `z`. -/
theorem firstConjugateOp_firstConjugateKernel_eq_zero {z t : ℝ} (hz : 0 < z) (htz : t < z) :
    firstConjugateOp (fun y ↦ firstConjugateKernel y t) z = 0 := by
  let g : ℝ → ℝ := fun y ↦ (y ^ 2 - t ^ 2) / (2 * y ^ 2)
  have hg_deriv : ∀ y : ℝ, y ≠ 0 → HasDerivAt g (t ^ 2 / y ^ 3) y := by
    intro y hy
    have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 - t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).sub_const (t ^ 2)
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * y) y :=
      ((hasDerivAt_pow 2 y).const_mul 2).congr_deriv (by norm_num; ring)
    have hdiv := hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 hy))
    refine hdiv.congr_deriv ?_
    field_simp
    ring
  have hEvK : (fun y ↦ firstConjugateKernel y t) =ᶠ[𝓝 z] g :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds htz)
      fun y hy ↦ firstConjugateKernel_of_gt hy
  have hDz : deriv (fun y ↦ firstConjugateKernel y t) z = t ^ 2 / z ^ 3 := by
    rw [hEvK.deriv_eq]
    exact (hg_deriv z hz.ne').deriv
  have hEvD : deriv (fun y ↦ firstConjugateKernel y t) =ᶠ[𝓝 z] fun y ↦ t ^ 2 / y ^ 3 := by
    refine Filter.eventuallyEq_of_mem ((isOpen_Ioi.inter isOpen_Ioi).mem_nhds ⟨htz, hz⟩) ?_
    rintro y ⟨hy_gt, hy_pos⟩
    have hEvKy : (fun x ↦ firstConjugateKernel x t) =ᶠ[𝓝 y] g :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy_gt)
        fun x hx ↦ firstConjugateKernel_of_gt hx
    rw [hEvKy.deriv_eq]
    exact (hg_deriv y hy_pos.ne').deriv
  have hD2 := ((hasDerivAt_pow 3 z).inv (pow_ne_zero 3 hz.ne')).const_mul (t ^ 2)
  have hDDz : deriv (deriv (fun y ↦ firstConjugateKernel y t)) z =
      t ^ 2 * (-(3 * z ^ 2) / (z ^ 3) ^ 2) := by
    rw [hEvD.deriv_eq]
    refine hD2.deriv.trans ?_
    norm_num
  rw [firstConjugateOp_apply, hDz, hDDz]
  have hz_ne : z ≠ 0 := hz.ne'
  field_simp
  ring

/-- Variation-of-constants solution
$C_2 - \frac{C_1}{2 z^2} + \int_0^z \frac{z^2 - t^2}{2 z^2} h(t) \, dt$
to the inhomogeneous first conjugate differential equation. -/
@[nolint defsWithUnderscore]
noncomputable def firstConjugateSolution (C₁ C₂ : ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  C₂ - C₁ / (2 * z ^ 2) + ∫ t in (0 : ℝ)..z, ((z ^ 2 - t ^ 2) / (2 * z ^ 2)) * h t

/-- Definitional equation for `firstConjugateSolution`. -/
theorem firstConjugateSolution_def :
    firstConjugateSolution = fun (C₁ C₂ : ℝ) (h : ℝ → ℝ) (z : ℝ) ↦
      C₂ - C₁ / (2 * z ^ 2) + ∫ t in (0 : ℝ)..z, ((z ^ 2 - t ^ 2) / (2 * z ^ 2)) * h t := by
  rfl

/-- Evaluation lemma for `firstConjugateSolution`. -/
@[simp, grind =]
theorem firstConjugateSolution_apply (C₁ C₂ : ℝ) (h : ℝ → ℝ) (z : ℝ) :
    firstConjugateSolution C₁ C₂ h z =
      C₂ - C₁ / (2 * z ^ 2) + ∫ t in (0 : ℝ)..z, ((z ^ 2 - t ^ 2) / (2 * z ^ 2)) * h t := by
  rfl

private lemma hasDerivAt_firstConjugateSolution_aux (C₁ C₂ : ℝ) {h : ℝ → ℝ}
    (hh : Continuous h) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (firstConjugateSolution C₁ C₂ h)
      ((C₁ + ∫ t in (0 : ℝ)..z, t ^ 2 * h t) / z ^ 3) z := by
  let I₁ : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, h t
  let I₂ : ℝ → ℝ := fun y ↦ C₁ + ∫ t in (0 : ℝ)..y, t ^ 2 * h t
  have hh2 : Continuous (fun t : ℝ ↦ t ^ 2 * h t) := (continuous_pow 2).mul hh
  have hI₁ : ∀ y : ℝ, HasDerivAt I₁ (h y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right
      (hh.intervalIntegrable 0 y) (hh.stronglyMeasurableAtFilter volume (𝓝 y)) hh.continuousAt
  have hI₂ : ∀ y : ℝ, HasDerivAt I₂ (y ^ 2 * h y) y := fun y ↦
    (intervalIntegral.integral_hasDerivAt_right
      (hh2.intervalIntegrable 0 y) (hh2.stronglyMeasurableAtFilter volume (𝓝 y))
      hh2.continuousAt).const_add C₁
  let G : ℝ → ℝ := fun y ↦ C₂ + (1 / 2 : ℝ) * I₁ y - (2 * y ^ 2)⁻¹ * I₂ y
  have hEq : ∀ y : ℝ, y ≠ 0 → firstConjugateSolution C₁ C₂ h y = G y := by
    intro y hy
    have hCon : ∫ t in (0 : ℝ)..y, ((y ^ 2 - t ^ 2) / (2 * y ^ 2)) * h t =
        ∫ t in (0 : ℝ)..y, ((1 / 2 : ℝ) * h t - (1 / (2 * y ^ 2)) * (t ^ 2 * h t)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      field_simp
    have hi1 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * h t) volume 0 y :=
      (continuous_const.mul hh).intervalIntegrable 0 y
    have hi2 : IntervalIntegrable (fun t ↦ (1 / (2 * y ^ 2)) * (t ^ 2 * h t)) volume 0 y :=
      (continuous_const.mul hh2).intervalIntegrable 0 y
    rw [firstConjugateSolution_apply, hCon, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [G, I₁, I₂, one_div]
    ring
  have hEv : firstConjugateSolution C₁ C₂ h =ᶠ[𝓝 z] G :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz) hEq
  have hG1 : HasDerivAt (fun y ↦ C₂ + (1 / 2 : ℝ) * I₁ y) ((1 / 2 : ℝ) * h z) z :=
    ((hI₁ z).const_mul (1 / 2 : ℝ)).const_add C₂
  have hDen : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * z) z :=
    ((hasDerivAt_pow 2 z).const_mul 2).congr_deriv (by norm_num; ring)
  have hInv : HasDerivAt (fun y : ℝ ↦ (2 * y ^ 2)⁻¹) (-(4 * z) / (2 * z ^ 2) ^ 2) z :=
    hDen.inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 hz))
  have hG2 : HasDerivAt (fun y ↦ (2 * y ^ 2)⁻¹ * I₂ y)
      ((-(4 * z) / (2 * z ^ 2) ^ 2) * I₂ z + (2 * z ^ 2)⁻¹ * (z ^ 2 * h z)) z :=
    hInv.mul (hI₂ z)
  have hG : HasDerivAt G ((C₁ + ∫ t in (0 : ℝ)..z, t ^ 2 * h t) / z ^ 3) z := by
    refine (hG1.sub hG2).congr_deriv ?_
    simp only [I₂]
    field_simp
    ring
  exact hG.congr_of_eventuallyEq hEv

/-- First derivative of `firstConjugateSolution C₁ C₂ h` for continuous `h` away from `0`. -/
theorem hasDerivAt_firstConjugateSolution (C₁ C₂ : ℝ) {h : ℝ → ℝ}
    (hh : Continuous h) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (firstConjugateSolution C₁ C₂ h)
      (C₁ / z ^ 3 + ∫ t in (0 : ℝ)..z, (t ^ 2 / z ^ 3) * h t) z := by
  refine (hasDerivAt_firstConjugateSolution_aux C₁ C₂ hh hz).congr_deriv ?_
  rw [add_div, ← intervalIntegral.integral_div]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- `firstConjugateSolution C₁ C₂ h` solves the inhomogeneous first conjugate differential
equation `z B''(z) + 3 B'(z) = h(z)` for continuous `h` and `z ≠ 0`. -/
theorem firstConjugateOp_firstConjugateSolution_eq (C₁ C₂ : ℝ) {h : ℝ → ℝ}
    (hh : Continuous h) {z : ℝ} (hz : z ≠ 0) :
    firstConjugateOp (firstConjugateSolution C₁ C₂ h) z = h z := by
  let I₂ : ℝ → ℝ := fun y ↦ C₁ + ∫ t in (0 : ℝ)..y, t ^ 2 * h t
  have hh2 : Continuous (fun t : ℝ ↦ t ^ 2 * h t) := (continuous_pow 2).mul hh
  have hI₂ : HasDerivAt I₂ (z ^ 2 * h z) z :=
    (intervalIntegral.integral_hasDerivAt_right
      (hh2.intervalIntegrable 0 z) (hh2.stronglyMeasurableAtFilter volume (𝓝 z))
      hh2.continuousAt).const_add C₁
  have hDz : deriv (firstConjugateSolution C₁ C₂ h) z = I₂ z / z ^ 3 :=
    (hasDerivAt_firstConjugateSolution_aux C₁ C₂ hh hz).deriv
  have hEvD : deriv (firstConjugateSolution C₁ C₂ h) =ᶠ[𝓝 z] fun y ↦ I₂ y * (y ^ 3)⁻¹ := by
    refine Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz) fun y hy ↦ ?_
    rw [(hasDerivAt_firstConjugateSolution_aux C₁ C₂ hh hy).deriv, div_eq_mul_inv]
  have hInv : HasDerivAt (fun y : ℝ ↦ (y ^ 3)⁻¹) (-(3 * z ^ 2) / (z ^ 3) ^ 2) z := by
    refine ((hasDerivAt_pow 3 z).inv (pow_ne_zero 3 hz)).congr_deriv ?_
    norm_num
  have hDDz : deriv (deriv (firstConjugateSolution C₁ C₂ h)) z =
      (z ^ 2 * h z) * (z ^ 3)⁻¹ + I₂ z * (-(3 * z ^ 2) / (z ^ 3) ^ 2) := by
    rw [hEvD.deriv_eq]
    exact (hI₂.mul hInv).deriv
  rw [firstConjugateOp_apply, hDz, hDDz]
  field_simp
  ring

/-! ### 4. First Main Relation and Infrared Boundary Value Relation -/

private lemma firstMainRelation_Ioo {q g₅ m_q σ a z₀ : ℝ} {A : ℝ → ℝ}
    (hBVP : IsAxialRescaledBVP q g₅ m_q σ a z₀ A) {t : ℝ} (ht : t ∈ Set.Ioo 0 z₀) :
    A t = (∫ z in t..z₀,
      axialPotential q g₅ m_q σ a z * A z * ((z ^ 2 - t ^ 2) / (2 * z ^ 2))) + A z₀ := by
  rw [isAxialRescaledBVP_iff] at hBVP
  rcases hBVP with ⟨hCont, hDCont, hHasD, _, hAz₀, hODE⟩
  let D : ℝ → ℝ := derivWithin A (Set.Icc 0 z₀)
  let W : ℝ → ℝ := fun z ↦ D z * ((z ^ 2 - t ^ 2) / (2 * z)) - A z
  have hSub : Set.Icc t z₀ ⊆ Set.Icc 0 z₀ := Set.Icc_subset_Icc ht.1.le le_rfl
  have hK_cont : ContinuousOn (fun z : ℝ ↦ (z ^ 2 - t ^ 2) / (2 * z)) (Set.Icc t z₀) := by
    refine ContinuousOn.div ((continuous_pow 2).sub continuous_const).continuousOn
      (continuous_const.mul continuous_id).continuousOn fun z hz ↦ ?_
    exact mul_ne_zero two_ne_zero (ht.1.trans_le hz.1).ne'
  have hW_cont : ContinuousOn W (Set.Icc t z₀) :=
    ((hDCont.mono hSub).mul hK_cont).sub (hCont.mono hSub)
  have hW_deriv : ∀ z ∈ Set.Ioo t z₀, HasDerivAt W
      (axialPotential q g₅ m_q σ a z * A z * ((z ^ 2 - t ^ 2) / (2 * z ^ 2))) z := by
    intro z hz
    have hz0 : z ∈ Set.Ioo 0 z₀ := ⟨ht.1.trans hz.1, hz.2⟩
    have hAz : HasDerivAt A (D z) z :=
      (hHasD z (Set.Ioo_subset_Icc_self hz0)).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz0) Set.Ioo_subset_Icc_self)
    have hDz : HasDerivAt D (deriv D z) z := (hODE z hz0).1
    have hDen : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 z := by
      simpa using (hasDerivAt_id z).const_mul 2
    have hNum : HasDerivAt (fun y : ℝ ↦ y ^ 2 - t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).sub_const (t ^ 2)
    have hKz : HasDerivAt (fun y : ℝ ↦ (y ^ 2 - t ^ 2) / (2 * y))
        ((z ^ 2 + t ^ 2) / (2 * z ^ 2)) z := by
      refine (hNum.div hDen (mul_ne_zero two_ne_zero hz0.1.ne')).congr_deriv ?_
      field_simp [hz0.1.ne']
      ring
    refine ((hDz.mul hKz).sub hAz).congr_deriv ?_
    have halg : deriv D z * ((z ^ 2 - t ^ 2) / (2 * z)) +
        D z * ((z ^ 2 + t ^ 2) / (2 * z ^ 2)) - D z =
        (z * deriv D z - D z) * ((z ^ 2 - t ^ 2) / (2 * z ^ 2)) := by
      field_simp [hz0.1.ne']
      ring
    rw [halg, (hODE z hz0).2]
  have hg_cont : ContinuousOn
      (fun z ↦ axialPotential q g₅ m_q σ a z * A z * ((z ^ 2 - t ^ 2) / (2 * z ^ 2)))
      (Set.Icc t z₀) := by
    refine (((continuous_axialPotential q g₅ m_q σ a).continuousOn.mul
      (hCont.mono hSub)).mul ?_)
    refine ContinuousOn.div ((continuous_pow 2).sub continuous_const).continuousOn
      (continuous_const.mul (continuous_pow 2)).continuousOn fun z hz ↦ ?_
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (ht.1.trans_le hz.1).ne')
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le hW_cont hW_deriv
    (hg_cont.intervalIntegrable_of_Icc ht.2.le)
  have hWz₀ : W z₀ = -A z₀ := by simp [W, D, hAz₀]
  have hWt : W t = -A t := by simp [W]
  rw [hWz₀, hWt] at hFTC
  linarith

private lemma firstMainRelation_zero {q g₅ m_q σ a z₀ : ℝ} (hz₀ : 0 < z₀) {A : ℝ → ℝ}
    (hBVP : IsAxialRescaledBVP q g₅ m_q σ a z₀ A) :
    A 0 = (∫ z in (0 : ℝ)..z₀,
      axialPotential q g₅ m_q σ a z * A z * ((z ^ 2 - (0 : ℝ) ^ 2) / (2 * z ^ 2))) + A z₀ := by
  have hCont : ContinuousOn A (Set.Icc 0 z₀) := by
    have hBVP' := hBVP
    rw [isAxialRescaledBVP_iff] at hBVP'
    exact hBVP'.1
  let F : ℝ → ℝ → ℝ := fun s z ↦
    axialPotential q g₅ m_q σ a z * A z * ((z ^ 2 - s ^ 2) / (2 * z ^ 2))
  let G : ℝ → ℝ → ℝ := fun s z ↦ if s ≤ z then F s z else 0
  let s : ℕ → ℝ := fun n ↦ z₀ / ((n : ℝ) + 2)
  have hs_mem : ∀ n : ℕ, s n ∈ Set.Ioo 0 z₀ := by
    intro n
    have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn0 : (0 : ℝ) < (n : ℝ) + 2 := zero_lt_one.trans hn1
    exact ⟨div_pos hz₀ hn0, div_lt_self hz₀ hn1⟩
  have hs_tendsto : Tendsto s atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hG_int : ∀ n : ℕ, IntervalIntegrable (G (s n)) volume 0 z₀ ∧
      ∫ z in (0 : ℝ)..z₀, G (s n) z = ∫ z in s n..z₀, F (s n) z := by
    intro n
    have hsn := hs_mem n
    have hLeft_ae : ∀ᵐ z ∂volume, z ∈ Set.uIoc 0 (s n) → G (s n) z = 0 := by
      rw [Set.uIoc_of_le hsn.1.le]
      have hne : ∀ᵐ z ∂volume, z ≠ s n := ae_iff.mpr (by simp)
      filter_upwards [hne] with z hzne hzIoc
      have hlt : z < s n := lt_of_le_of_ne hzIoc.2 hzne
      change (if s n ≤ z then F (s n) z else 0) = 0
      split_ifs with hle
      · exact absurd hle (not_le.mpr hlt)
      · rfl
    have hLeft_int : IntervalIntegrable (G (s n)) volume 0 (s n) :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr
          (hLeft_ae.mono fun z hz hmem ↦ (hz hmem).symm))
    have hLeft_eq : ∫ z in (0 : ℝ)..s n, G (s n) z = 0 := by
      rw [intervalIntegral.integral_congr_ae hLeft_ae, intervalIntegral.integral_zero]
    have hF_cont : ContinuousOn (F (s n)) (Set.Icc (s n) z₀) := by
      refine ((continuous_axialPotential q g₅ m_q σ a).continuousOn.mul
        (hCont.mono (Set.Icc_subset_Icc hsn.1.le le_rfl))).mul ?_
      refine ContinuousOn.div ((continuous_pow 2).sub continuous_const).continuousOn
        (continuous_const.mul (continuous_pow 2)).continuousOn fun z hz ↦ ?_
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hsn.1.trans_le hz.1).ne')
    have hF_int : IntervalIntegrable (F (s n)) volume (s n) z₀ :=
      hF_cont.intervalIntegrable_of_Icc hsn.2.le
    have hRight_ae : ∀ᵐ z ∂volume, z ∈ Set.uIoc (s n) z₀ → G (s n) z = F (s n) z := by
      rw [Set.uIoc_of_le hsn.2.le]
      refine ae_of_all volume fun z hzIoc ↦ ?_
      change (if s n ≤ z then F (s n) z else 0) = F (s n) z
      split_ifs with hle
      · rfl
      · exact absurd hzIoc.1.le hle
    have hRight_int : IntervalIntegrable (G (s n)) volume (s n) z₀ :=
      hF_int.congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr
          (hRight_ae.mono fun z hz hmem ↦ (hz hmem).symm))
    have hRight_eq : ∫ z in s n..z₀, G (s n) z = ∫ z in s n..z₀, F (s n) z :=
      intervalIntegral.integral_congr_ae hRight_ae
    refine ⟨hLeft_int.trans hRight_int, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hLeft_int hRight_int, hLeft_eq, zero_add,
      hRight_eq]
  let bound : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖axialPotential q g₅ m_q σ a z * A z‖
  have hBound_int : IntervalIntegrable bound volume 0 z₀ := by
    have hbc : ContinuousOn bound (Set.Icc 0 z₀) :=
      continuousOn_const.mul
        ((continuous_axialPotential q g₅ m_q σ a).continuousOn.mul hCont).norm
    exact hbc.intervalIntegrable_of_Icc hz₀.le
  have hBound_intOn : Integrable bound (volume.restrict (Set.Ioc 0 z₀)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hz₀.le).mp hBound_int
  have hDom : ∀ n : ℕ, ∀ᵐ z ∂(volume.restrict (Set.Ioc 0 z₀)), ‖G (s n) z‖ ≤ bound z := by
    intro n
    refine ae_of_all _ fun z ↦ ?_
    change ‖if s n ≤ z then F (s n) z else 0‖ ≤ bound z
    split_ifs with hle
    · have hz_pos : 0 < z := (hs_mem n).1.trans_le hle
      have hsq : s n ^ 2 ≤ z ^ 2 := sq_le_sq' (by linarith [(hs_mem n).1]) hle
      have hk_nonneg : 0 ≤ (z ^ 2 - s n ^ 2) / (2 * z ^ 2) :=
        div_nonneg (sub_nonneg.mpr hsq) (by positivity)
      have hk_le : (z ^ 2 - s n ^ 2) / (2 * z ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [sq_nonneg (s n)]
      calc
        ‖F (s n) z‖
            = ‖axialPotential q g₅ m_q σ a z * A z‖ * ((z ^ 2 - s n ^ 2) / (2 * z ^ 2)) := by
          rw [norm_mul, Real.norm_of_nonneg hk_nonneg]
        _ ≤ ‖axialPotential q g₅ m_q σ a z * A z‖ * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hk_le (norm_nonneg _)
        _ = bound z := by simp only [bound, mul_comm]
    · rw [norm_zero]
      positivity
  have hLim : ∀ᵐ z ∂(volume.restrict (Set.Ioc 0 z₀)),
      Tendsto (fun n ↦ G (s n) z) atTop (𝓝 (F 0 z)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun z hzIoc ↦ ?_
    have hz_pos : 0 < z := hzIoc.1
    have hEv_le : ∀ᶠ n in atTop, s n ≤ z :=
      (hs_tendsto.eventually (Iio_mem_nhds hz_pos)).mono fun _ h ↦ h.le
    have hF_cont_s : Continuous (fun r : ℝ ↦ F r z) := by
      simp only [F]
      fun_prop
    have hTend : Tendsto (fun n ↦ F (s n) z) atTop (𝓝 (F 0 z)) :=
      (hF_cont_s.tendsto 0).comp hs_tendsto
    refine hTend.congr' (hEv_le.mono fun n hn ↦ ?_)
    change F (s n) z = if s n ≤ z then F (s n) z else 0
    split_ifs
    rfl
  have hMeas : ∀ n : ℕ, AEStronglyMeasurable (G (s n)) (volume.restrict (Set.Ioc 0 z₀)) := by
    intro n
    have hm := (hG_int n).1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz₀.le] at hm
    exact hm.aestronglyMeasurable
  have hInt_tendsto :
      Tendsto (fun n ↦ ∫ z in (0 : ℝ)..z₀, G (s n) z) atTop
        (𝓝 (∫ z in (0 : ℝ)..z₀, F 0 z)) := by
    simp_rw [intervalIntegral.integral_of_le hz₀.le]
    exact MeasureTheory.tendsto_integral_of_dominated_convergence bound
      hMeas hBound_intOn hDom hLim
  have hA_tendsto : Tendsto (fun n ↦ A (s n)) atTop (𝓝 (A 0)) :=
    (hCont 0 ⟨le_rfl, hz₀.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tendsto
        (Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hs_mem n)))
  have hRHS_tendsto :
      Tendsto (fun n ↦ (∫ z in (0 : ℝ)..z₀, G (s n) z) + A z₀) atTop
        (𝓝 ((∫ z in (0 : ℝ)..z₀, F 0 z) + A z₀)) :=
    hInt_tendsto.add tendsto_const_nhds
  have hEqSeq : (fun n ↦ A (s n)) = (fun n ↦ (∫ z in (0 : ℝ)..z₀, G (s n) z) + A z₀) := by
    ext n
    rw [firstMainRelation_Ioo hBVP (hs_mem n), (hG_int n).2]
  rw [hEqSeq] at hA_tendsto
  exact tendsto_nhds_unique hA_tendsto hRHS_tendsto

/-- First main integral relation for solutions of `IsAxialRescaledBVP` on `[0, z₀]`. -/
theorem firstMainRelation {q g₅ m_q σ a z₀ : ℝ} (hz₀ : 0 < z₀) {A : ℝ → ℝ}
    (hBVP : IsAxialRescaledBVP q g₅ m_q σ a z₀ A) {t : ℝ} (ht : t ∈ Set.Icc 0 z₀) :
    A t = (∫ z in t..z₀,
      axialPotential q g₅ m_q σ a z * A z * ((z ^ 2 - t ^ 2) / (2 * z ^ 2))) + A z₀ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact firstMainRelation_zero hz₀ hBVP
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simp
    · exact firstMainRelation_Ioo hBVP ⟨ht_pos, ht_lt⟩

/-- Repaired infrared boundary value relation $A(z_0) = 1 - \frac{1}{2} \int_0^{z_0} f(z) A(z)\,dz$
for any solution of `IsAxialRescaledBVP` on `[0, z₀]`. -/
theorem boundaryValueAtIR_of_isAxialRescaledBVP {q g₅ m_q σ a z₀ : ℝ} (hz₀ : 0 < z₀)
    {A : ℝ → ℝ} (hBVP : IsAxialRescaledBVP q g₅ m_q σ a z₀ A) :
    A z₀ = 1 - (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..z₀, axialPotential q g₅ m_q σ a z * A z := by
  have h0 := firstMainRelation hz₀ hBVP ⟨le_rfl, hz₀.le⟩
  rw [isAxialRescaledBVP_iff] at hBVP
  rw [hBVP.2.2.2.1] at h0
  have hCon : ∫ z in (0 : ℝ)..z₀,
      axialPotential q g₅ m_q σ a z * A z * ((z ^ 2 - (0 : ℝ) ^ 2) / (2 * z ^ 2)) =
      (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..z₀, axialPotential q g₅ m_q σ a z * A z := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    by_cases hz : z = 0
    · subst hz
      simp
    · field_simp
      ring
  rw [hCon] at h0
  linarith

/-! ### 5. Second Conjugate Operator and Fundamental Solution -/

/-- Second formal conjugate differential operator $B \mapsto z B''(z) + 2 B'(z)$. -/
@[nolint defsWithUnderscore]
noncomputable def secondConjugateOp (B : ℝ → ℝ) (z : ℝ) : ℝ :=
  z * deriv (deriv B) z + 2 * deriv B z

/-- Definitional equation for `secondConjugateOp`. -/
theorem secondConjugateOp_def :
    secondConjugateOp = fun (B : ℝ → ℝ) (z : ℝ) ↦ z * deriv (deriv B) z + 2 * deriv B z := by rfl

/-- Evaluation lemma for `secondConjugateOp`. -/
@[simp, grind =]
theorem secondConjugateOp_apply (B : ℝ → ℝ) (z : ℝ) :
    secondConjugateOp B z = z * deriv (deriv B) z + 2 * deriv B z := by rfl

/-- Fundamental kernel $\theta(z - t) \left(1 - \frac{t}{z}\right)$ for the second conjugate
operator. -/
@[nolint defsWithUnderscore]
noncomputable def secondConjugateKernel (z t : ℝ) : ℝ :=
  heavisideStep (z - t) * (1 - t / z)

/-- Definitional equation for `secondConjugateKernel`. -/
theorem secondConjugateKernel_def :
    secondConjugateKernel = fun z t : ℝ ↦ heavisideStep (z - t) * (1 - t / z) := by rfl

/-- Evaluation lemma for `secondConjugateKernel`. -/
@[simp, grind =]
theorem secondConjugateKernel_apply (z t : ℝ) :
    secondConjugateKernel z t = heavisideStep (z - t) * (1 - t / z) := by rfl

/-- Vanishing of `secondConjugateKernel z t` when `z < t`. -/
theorem secondConjugateKernel_of_lt {z t : ℝ} (h : z < t) :
    secondConjugateKernel z t = 0 := by
  rw [secondConjugateKernel_apply, heavisideStep_neg (sub_neg.mpr h), zero_mul]

/-- Explicit formula for `secondConjugateKernel z t` when `t < z`. -/
theorem secondConjugateKernel_of_gt {z t : ℝ} (h : t < z) :
    secondConjugateKernel z t = 1 - t / z := by
  rw [secondConjugateKernel_apply, heavisideStep_pos (sub_pos.mpr h), one_mul]

/-- Vanishing of `secondConjugateKernel z z` for `z ≠ 0`. -/
theorem secondConjugateKernel_self {z : ℝ} (hz : z ≠ 0) :
    secondConjugateKernel z z = 0 := by
  simp [secondConjugateKernel_apply, hz]

/-- Away from the diagonal (`t < z` and `0 < z`), `y ↦ secondConjugateKernel y t` solves the
homogeneous second conjugate equation at `z`. -/
theorem secondConjugateOp_secondConjugateKernel_eq_zero {z t : ℝ} (hz : 0 < z) (htz : t < z) :
    secondConjugateOp (fun y ↦ secondConjugateKernel y t) z = 0 := by
  let g : ℝ → ℝ := fun y ↦ 1 - t / y
  have hg_deriv : ∀ y : ℝ, y ≠ 0 → HasDerivAt g (t / y ^ 2) y := by
    intro y hy
    have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(y ^ 2)⁻¹) y := by
      simpa using hasDerivAt_inv hy
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - t * x⁻¹) (0 - t * (-(y ^ 2)⁻¹)) y :=
      (hasDerivAt_const y 1).sub (hinv.const_mul t)
    refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · simp [g, div_eq_mul_inv]
    · ring_nf
  have hEvK : (fun y ↦ secondConjugateKernel y t) =ᶠ[𝓝 z] g :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds htz)
      fun y hy ↦ secondConjugateKernel_of_gt hy
  have hDz : deriv (fun y ↦ secondConjugateKernel y t) z = t / z ^ 2 := by
    rw [hEvK.deriv_eq]
    exact (hg_deriv z hz.ne').deriv
  have hEvD : deriv (fun y ↦ secondConjugateKernel y t) =ᶠ[𝓝 z] fun y ↦ t / y ^ 2 := by
    refine Filter.eventuallyEq_of_mem ((isOpen_Ioi.inter isOpen_Ioi).mem_nhds ⟨htz, hz⟩) ?_
    rintro y ⟨hy_gt, hy_pos⟩
    have hEvKy : (fun x ↦ secondConjugateKernel x t) =ᶠ[𝓝 y] g :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy_gt)
        fun x hx ↦ secondConjugateKernel_of_gt hx
    rw [hEvKy.deriv_eq]
    exact (hg_deriv y hy_pos.ne').deriv
  have hD2 := ((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz.ne')).const_mul t
  have hDDz : deriv (deriv (fun y ↦ secondConjugateKernel y t)) z =
      t * (-(2 * z) / (z ^ 2) ^ 2) := by
    rw [hEvD.deriv_eq]
    refine hD2.deriv.trans ?_
    norm_num
  rw [secondConjugateOp_apply, hDz, hDDz]
  have hz_ne : z ≠ 0 := hz.ne'
  field_simp
  ring

/-- Variation-of-constants solution
$C_2 - \frac{C_1}{z} + \int_0^z \left(1 - \frac{t}{z}\right) h(t) \, dt$
to the inhomogeneous second conjugate differential equation. -/
@[nolint defsWithUnderscore]
noncomputable def secondConjugateSolution (C₁ C₂ : ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  C₂ - C₁ / z + ∫ t in (0 : ℝ)..z, (1 - t / z) * h t

/-- Definitional equation for `secondConjugateSolution`. -/
theorem secondConjugateSolution_def :
    secondConjugateSolution = fun (C₁ C₂ : ℝ) (h : ℝ → ℝ) (z : ℝ) ↦
      C₂ - C₁ / z + ∫ t in (0 : ℝ)..z, (1 - t / z) * h t := by rfl

/-- Evaluation lemma for `secondConjugateSolution`. -/
@[simp, grind =]
theorem secondConjugateSolution_apply (C₁ C₂ : ℝ) (h : ℝ → ℝ) (z : ℝ) :
    secondConjugateSolution C₁ C₂ h z =
      C₂ - C₁ / z + ∫ t in (0 : ℝ)..z, (1 - t / z) * h t := by rfl

private lemma hasDerivAt_secondConjugateSolution_aux (C₁ C₂ : ℝ) {h : ℝ → ℝ}
    (hh : Continuous h) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (secondConjugateSolution C₁ C₂ h)
      ((C₁ + ∫ t in (0 : ℝ)..z, t * h t) / z ^ 2) z := by
  let J₁ : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, h t
  let J₂ : ℝ → ℝ := fun y ↦ C₁ + ∫ t in (0 : ℝ)..y, t * h t
  have hh1 : Continuous (fun t : ℝ ↦ t * h t) := continuous_id.mul hh
  have hJ₁ : ∀ y : ℝ, HasDerivAt J₁ (h y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right
      (hh.intervalIntegrable 0 y) (hh.stronglyMeasurableAtFilter volume (𝓝 y)) hh.continuousAt
  have hJ₂ : ∀ y : ℝ, HasDerivAt J₂ (y * h y) y := fun y ↦
    (intervalIntegral.integral_hasDerivAt_right
      (hh1.intervalIntegrable 0 y) (hh1.stronglyMeasurableAtFilter volume (𝓝 y))
      hh1.continuousAt).const_add C₁
  let G : ℝ → ℝ := fun y ↦ C₂ + J₁ y - y⁻¹ * J₂ y
  have hEq : ∀ y : ℝ, y ≠ 0 → secondConjugateSolution C₁ C₂ h y = G y := by
    intro y hy
    have hCon : ∫ t in (0 : ℝ)..y, (1 - t / y) * h t =
        ∫ t in (0 : ℝ)..y, (h t - (1 / y) * (t * h t)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      field_simp
    have hi2 : IntervalIntegrable (fun t ↦ (1 / y) * (t * h t)) volume 0 y :=
      (continuous_const.mul hh1).intervalIntegrable 0 y
    rw [secondConjugateSolution_apply, hCon,
      intervalIntegral.integral_sub (hh.intervalIntegrable 0 y) hi2,
      intervalIntegral.integral_const_mul]
    simp only [G, J₁, J₂, one_div]
    ring
  have hEv : secondConjugateSolution C₁ C₂ h =ᶠ[𝓝 z] G :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz) hEq
  have hG1 : HasDerivAt (fun y ↦ C₂ + J₁ y) (h z) z := (hJ₁ z).const_add C₂
  have hInv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(z ^ 2)⁻¹) z := by
    simpa using hasDerivAt_inv hz
  have hG2 : HasDerivAt (fun y ↦ y⁻¹ * J₂ y)
      ((-(z ^ 2)⁻¹) * J₂ z + z⁻¹ * (z * h z)) z :=
    hInv.mul (hJ₂ z)
  have hG : HasDerivAt G ((C₁ + ∫ t in (0 : ℝ)..z, t * h t) / z ^ 2) z := by
    refine (hG1.sub hG2).congr_deriv ?_
    simp only [J₂]
    field_simp
    ring
  exact hG.congr_of_eventuallyEq hEv

/-- First derivative of `secondConjugateSolution C₁ C₂ h` for continuous `h` away from `0`. -/
theorem hasDerivAt_secondConjugateSolution (C₁ C₂ : ℝ) {h : ℝ → ℝ}
    (hh : Continuous h) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (secondConjugateSolution C₁ C₂ h)
      (C₁ / z ^ 2 + ∫ t in (0 : ℝ)..z, (t / z ^ 2) * h t) z := by
  refine (hasDerivAt_secondConjugateSolution_aux C₁ C₂ hh hz).congr_deriv ?_
  rw [add_div, ← intervalIntegral.integral_div]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- `secondConjugateSolution C₁ C₂ h` solves the inhomogeneous second conjugate differential
equation `z B''(z) + 2 B'(z) = h(z)` for continuous `h` and `0 < z`. -/
theorem secondConjugateOp_secondConjugateSolution_eq (C₁ C₂ : ℝ) {h : ℝ → ℝ}
    (hh : Continuous h) {z : ℝ} (hz : 0 < z) :
    secondConjugateOp (secondConjugateSolution C₁ C₂ h) z = h z := by
  have hz_ne : z ≠ 0 := hz.ne'
  let J₂ : ℝ → ℝ := fun y ↦ C₁ + ∫ t in (0 : ℝ)..y, t * h t
  have hh1 : Continuous (fun t : ℝ ↦ t * h t) := continuous_id.mul hh
  have hJ₂ : HasDerivAt J₂ (z * h z) z :=
    (intervalIntegral.integral_hasDerivAt_right
      (hh1.intervalIntegrable 0 z) (hh1.stronglyMeasurableAtFilter volume (𝓝 z))
      hh1.continuousAt).const_add C₁
  have hDz : deriv (secondConjugateSolution C₁ C₂ h) z = J₂ z / z ^ 2 :=
    (hasDerivAt_secondConjugateSolution_aux C₁ C₂ hh hz_ne).deriv
  have hEvD : deriv (secondConjugateSolution C₁ C₂ h) =ᶠ[𝓝 z] fun y ↦ J₂ y * (y ^ 2)⁻¹ := by
    refine Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz_ne) fun y hy ↦ ?_
    rw [(hasDerivAt_secondConjugateSolution_aux C₁ C₂ hh hy).deriv, div_eq_mul_inv]
  have hInv : HasDerivAt (fun y : ℝ ↦ (y ^ 2)⁻¹) (-(2 * z) / (z ^ 2) ^ 2) z := by
    refine ((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz_ne)).congr_deriv ?_
    norm_num
  have hDDz : deriv (deriv (secondConjugateSolution C₁ C₂ h)) z =
      (z * h z) * (z ^ 2)⁻¹ + J₂ z * (-(2 * z) / (z ^ 2) ^ 2) := by
    rw [hEvD.deriv_eq]
    exact (hJ₂.mul hInv).deriv
  rw [secondConjugateOp_apply, hDz, hDDz]
  field_simp
  ring

/-! ### 6. Second Main Relation, Necessity Conditions, and Volterra–Fredholm Equation -/

/-- Second main integral relation expressing `A'(t)` on `(0, z₀)` for any solution of
`IsAxialRescaledBVP` on `[0, z₀]`. -/
theorem secondMainRelation {q g₅ m_q σ a z₀ : ℝ} (hz₀ : 0 < z₀) {A : ℝ → ℝ}
    (hBVP : IsAxialRescaledBVP q g₅ m_q σ a z₀ A) {t : ℝ} (ht : t ∈ Set.Ioo 0 z₀) :
    derivWithin A (Set.Icc 0 z₀) t =
      - ∫ z in t..z₀, axialPotential q g₅ m_q σ a z * A z * (t / z ^ 2) := by
  rw [isAxialRescaledBVP_iff] at hBVP
  rcases hBVP with ⟨hCont, hDCont, _, _, hAz₀, hODE⟩
  let D : ℝ → ℝ := derivWithin A (Set.Icc 0 z₀)
  let V : ℝ → ℝ := fun z ↦ t * D z / z
  have hSub : Set.Icc t z₀ ⊆ Set.Icc 0 z₀ := Set.Icc_subset_Icc ht.1.le le_rfl
  have hV_cont : ContinuousOn V (Set.Icc t z₀) := by
    refine ContinuousOn.div (continuousOn_const.mul (hDCont.mono hSub))
      continuousOn_id fun z hz ↦ (ht.1.trans_le hz.1).ne'
  have hV_deriv : ∀ z ∈ Set.Ioo t z₀, HasDerivAt V
      (axialPotential q g₅ m_q σ a z * A z * (t / z ^ 2)) z := by
    intro z hz
    have hz0 : z ∈ Set.Ioo 0 z₀ := ⟨ht.1.trans hz.1, hz.2⟩
    have hDz : HasDerivAt D (deriv D z) z := (hODE z hz0).1
    have hDiv := (hDz.const_mul t).div (hasDerivAt_id z) hz0.1.ne'
    refine hDiv.congr_deriv ?_
    simp only [id_eq]
    have halg : (t * deriv D z * z - t * D z * 1) / z ^ 2 =
        (z * deriv D z - D z) * (t / z ^ 2) := by
      field_simp [hz0.1.ne']
    rw [halg, (hODE z hz0).2]
  have hg_cont : ContinuousOn
      (fun z ↦ axialPotential q g₅ m_q σ a z * A z * (t / z ^ 2)) (Set.Icc t z₀) := by
    refine ((continuous_axialPotential q g₅ m_q σ a).continuousOn.mul
      (hCont.mono hSub)).mul ?_
    exact ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn
      fun z hz ↦ pow_ne_zero 2 (ht.1.trans_le hz.1).ne'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le hV_cont hV_deriv
    (hg_cont.intervalIntegrable_of_Icc ht.2.le)
  have hVz₀ : V z₀ = 0 := by
    simp only [V, D, hAz₀]
    field_simp [hz₀.ne']
    ring
  have hVt : V t = D t := by
    simp only [V]
    exact mul_div_cancel_left₀ (D t) ht.1.ne'
  rw [hVz₀, hVt, zero_sub] at hFTC
  linarith

/-- Necessary ultraviolet derivative condition `A'(0) = 0` for any solution of
`IsAxialRescaledBVP` on `[0, z₀]`. -/
theorem derivWithin_zero_at_left_of_isAxialRescaledBVP {q g₅ m_q σ a z₀ : ℝ}
    (hz₀ : 0 < z₀) {A : ℝ → ℝ} (hBVP : IsAxialRescaledBVP q g₅ m_q σ a z₀ A) :
    derivWithin A (Set.Icc 0 z₀) 0 = 0 := by
  have hBVP' := hBVP
  rw [isAxialRescaledBVP_iff] at hBVP'
  rcases hBVP' with ⟨hCont, hDCont, _, _, _, _⟩
  let D : ℝ → ℝ := derivWithin A (Set.Icc 0 z₀)
  let h : ℝ → ℝ := fun z ↦ axialReducedFactor q g₅ m_q σ a z * A z
  have hh_cont : ContinuousOn h (Set.Icc 0 z₀) :=
    (continuous_axialReducedFactor q g₅ m_q σ a).continuousOn.mul hCont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
  have hBound_Ioo : ∀ t ∈ Set.Ioo 0 z₀, ‖D t‖ ≤ (M * t) * Real.log (z₀ / t) := by
    intro t ht
    change ‖derivWithin A (Set.Icc 0 z₀) t‖ ≤ (M * t) * Real.log (z₀ / t)
    rw [secondMainRelation hz₀ hBVP ht, norm_neg]
    have hSub : Set.Icc t z₀ ⊆ Set.Icc 0 z₀ := Set.Icc_subset_Icc ht.1.le le_rfl
    have hf_cont : ContinuousOn
        (fun z ↦ axialPotential q g₅ m_q σ a z * A z * (t / z ^ 2)) (Set.Icc t z₀) := by
      refine ((continuous_axialPotential q g₅ m_q σ a).continuousOn.mul
        (hCont.mono hSub)).mul ?_
      exact ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn
        fun z hz ↦ pow_ne_zero 2 (ht.1.trans_le hz.1).ne'
    have hg_cont : ContinuousOn (fun z : ℝ ↦ (M * t) * z⁻¹) (Set.Icc t z₀) :=
      continuousOn_const.mul (continuousOn_id.inv₀ fun z hz ↦ (ht.1.trans_le hz.1).ne')
    have hMono := intervalIntegral.integral_mono_on ht.2.le
      (hf_cont.norm.intervalIntegrable_of_Icc (μ := volume) ht.2.le)
      (hg_cont.intervalIntegrable_of_Icc (μ := volume) ht.2.le) ?_
    · have hInt_inv : ∫ z in t..z₀, (M * t) * z⁻¹ = (M * t) * Real.log (z₀ / t) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht.1 hz₀]
      exact (intervalIntegral.norm_integral_le_integral_norm ht.2.le).trans
        (hMono.trans_eq hInt_inv)
    · intro z hz
      have hz_pos : 0 < z := ht.1.trans_le hz.1
      have hEq : axialPotential q g₅ m_q σ a z * A z * (t / z ^ 2) = h z * (t * z⁻¹) := by
        simp only [h, axialPotential_apply]
        field_simp
      have htz_nonneg : 0 ≤ t * z⁻¹ := mul_nonneg ht.1.le (inv_nonneg.mpr hz_pos.le)
      rw [hEq, norm_mul, Real.norm_of_nonneg htz_nonneg]
      calc
        ‖h z‖ * (t * z⁻¹) ≤ M * (t * z⁻¹) :=
          mul_le_mul_of_nonneg_right (hM z (hSub hz)) htz_nonneg
        _ = (M * t) * z⁻¹ := by ring
  let t : ℕ → ℝ := fun n ↦ z₀ * Real.exp (-((n : ℝ) + 1))
  have ht_mem : ∀ n : ℕ, t n ∈ Set.Ioo 0 z₀ := by
    intro n
    have hneg : -((n : ℝ) + 1) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hexp_lt : Real.exp (-((n : ℝ) + 1)) < 1 := Real.exp_lt_one_iff.mpr hneg
    exact ⟨mul_pos hz₀ (Real.exp_pos _),
      (mul_lt_mul_of_pos_left hexp_lt hz₀).trans_eq (mul_one z₀)⟩
  have ht_tendsto : Tendsto t atTop (𝓝 0) := by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [t] using tendsto_const_nhds.mul hexp
  have hUpper_tendsto :
      Tendsto (fun n ↦ (M * t n) * Real.log (z₀ / t n)) atTop (𝓝 0) := by
    have hEq : (fun n : ℕ ↦ (M * t n) * Real.log (z₀ / t n)) =
        fun n : ℕ ↦ (M * z₀) * (((n : ℝ) + 1) ^ 1 * Real.exp (-((n : ℝ) + 1))) := by
      ext n
      have hdiv : z₀ / t n = Real.exp ((n : ℝ) + 1) := by
        simp only [t]
        rw [div_mul_cancel_left₀ hz₀.ne', ← Real.exp_neg, neg_neg]
      rw [hdiv, Real.log_exp]
      simp only [t, pow_one]
      ring
    rw [hEq]
    have hPowExp :
        Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 1 * Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa using (tendsto_const_nhds (x := M * z₀)).mul hPowExp
  have hNorm_tendsto : Tendsto (fun n ↦ ‖D (t n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ norm_nonneg (D (t n)))
      (fun n ↦ hBound_Ioo (t n) (ht_mem n)) hUpper_tendsto
  have hD_zero : Tendsto (fun n ↦ D (t n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hNorm_tendsto
  have hD_self : Tendsto (fun n ↦ D (t n)) atTop (𝓝 (D 0)) :=
    (hDCont 0 ⟨le_rfl, hz₀.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_tendsto
        (Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (ht_mem n)))
  exact tendsto_nhds_unique hD_self hD_zero

/-- Necessary infrared derivative condition `A'(z₀) = 0` for any solution of
`IsAxialRescaledBVP` on `[0, z₀]`. -/
theorem derivWithin_zero_at_right_of_isAxialRescaledBVP {q g₅ m_q σ a z₀ : ℝ}
    (hz₀ : 0 < z₀) {A : ℝ → ℝ} (hBVP : IsAxialRescaledBVP q g₅ m_q σ a z₀ A) :
    derivWithin A (Set.Icc 0 z₀) z₀ = 0 := by
  have hBVP' := hBVP
  rw [isAxialRescaledBVP_iff] at hBVP'
  rcases hBVP' with ⟨hCont, hDCont, _, _, _, _⟩
  let D : ℝ → ℝ := derivWithin A (Set.Icc 0 z₀)
  let t : ℕ → ℝ := fun n ↦ z₀ * (1 - 1 / ((n : ℝ) + 2))
  have ht_ge : ∀ n : ℕ, z₀ / 2 ≤ t n := by
    intro n
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn
    have hsub : 1 / 2 ≤ 1 - 1 / ((n : ℝ) + 2) := by linarith
    simpa [t, div_eq_mul_inv] using mul_le_mul_of_nonneg_left hsub hz₀.le
  have ht_mem : ∀ n : ℕ, t n ∈ Set.Ioo 0 z₀ := by
    intro n
    have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn0
    have hlt : t n < z₀ := by
      simpa [t] using mul_lt_mul_of_pos_left (sub_lt_self 1 hdiv_pos) hz₀
    exact ⟨lt_of_lt_of_le (half_pos hz₀) (ht_ge n), hlt⟩
  have ht_tendsto : Tendsto t atTop (𝓝 z₀) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hdiv
    simpa [t] using tendsto_const_nhds.mul hsub
  have hg_cont : ContinuousOn
      (fun z ↦ ‖axialPotential q g₅ m_q σ a z * A z‖ * (z₀ / (z₀ / 2) ^ 2))
      (Set.Icc (z₀ / 2) z₀) := by
    have hSub : Set.Icc (z₀ / 2) z₀ ⊆ Set.Icc 0 z₀ :=
      Set.Icc_subset_Icc (half_pos hz₀).le le_rfl
    exact ((continuous_axialPotential q g₅ m_q σ a).continuousOn.mul
      (hCont.mono hSub)).norm.mul continuousOn_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hM_nonneg : 0 ≤ M := by
    have h0 := hM z₀ ⟨(half_lt_self hz₀).le, le_rfl⟩
    exact (norm_nonneg _).trans h0
  have hNorm_bound : ∀ n : ℕ, ‖D (t n)‖ ≤ M * (z₀ - t n) := by
    intro n
    have htn := ht_mem n
    change ‖derivWithin A (Set.Icc 0 z₀) (t n)‖ ≤ M * (z₀ - t n)
    rw [secondMainRelation hz₀ hBVP htn, norm_neg]
    have hLe : ∀ z ∈ Set.Ioc (t n) z₀,
        ‖axialPotential q g₅ m_q σ a z * A z * (t n / z ^ 2)‖ ≤ M := by
      intro z hz
      have hz_ge : z₀ / 2 ≤ z := (ht_ge n).trans hz.1.le
      have hz_mem : z ∈ Set.Icc (z₀ / 2) z₀ := ⟨hz_ge, hz.2⟩
      have hz_pos : 0 < z := (half_pos hz₀).trans_le hz_ge
      have htz_nonneg : 0 ≤ t n / z ^ 2 := div_nonneg htn.1.le (sq_nonneg z)
      have htz_le : t n / z ^ 2 ≤ z₀ / (z₀ / 2) ^ 2 :=
        div_le_div₀ hz₀.le htn.2.le (sq_pos_of_pos (half_pos hz₀))
          (sq_le_sq' (by linarith [half_pos hz₀]) hz_ge)
      rw [norm_mul, Real.norm_of_nonneg htz_nonneg]
      calc
        ‖axialPotential q g₅ m_q σ a z * A z‖ * (t n / z ^ 2)
            ≤ ‖axialPotential q g₅ m_q σ a z * A z‖ * (z₀ / (z₀ / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left htz_le (norm_nonneg _)
        _ ≤ ‖‖axialPotential q g₅ m_q σ a z * A z‖ * (z₀ / (z₀ / 2) ^ 2)‖ := le_abs_self _
        _ ≤ M := hM z hz_mem
    have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t n) (b := z₀) (C := M)
      (fun z hz ↦ hLe z (by rwa [Set.uIoc_of_le htn.2.le] at hz))
    rwa [abs_of_nonneg (sub_nonneg.mpr htn.2.le)] at hInt
  have hUpper_tendsto : Tendsto (fun n : ℕ ↦ M * (z₀ - t n)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ z₀ - t n) atTop (𝓝 (z₀ - z₀)) :=
      tendsto_const_nhds.sub ht_tendsto
    simpa using tendsto_const_nhds.mul hsub
  have hNorm_tendsto : Tendsto (fun n ↦ ‖D (t n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ norm_nonneg (D (t n))) hNorm_bound hUpper_tendsto
  have hD_zero : Tendsto (fun n ↦ D (t n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hNorm_tendsto
  have hD_self : Tendsto (fun n ↦ D (t n)) atTop (𝓝 (D z₀)) :=
    (hDCont z₀ ⟨hz₀.le, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_tendsto
        (Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (ht_mem n)))
  exact tendsto_nhds_unique hD_self hD_zero

/-- Repaired mixed Volterra–Fredholm integral equation satisfied by any solution of
`IsAxialRescaledBVP` on `[0, z₀]`. -/
theorem volterraFredholmEquation_of_isAxialRescaledBVP {q g₅ m_q σ a z₀ : ℝ}
    (hz₀ : 0 < z₀) {A : ℝ → ℝ} (hBVP : IsAxialRescaledBVP q g₅ m_q σ a z₀ A)
    {t : ℝ} (ht : t ∈ Set.Icc 0 z₀) :
    A t = (∫ z in t..z₀,
        axialPotential q g₅ m_q σ a z * ((z ^ 2 - t ^ 2) / (2 * z ^ 2)) * A z) -
      (1 / 2 : ℝ) * (∫ z in (0 : ℝ)..z₀, axialPotential q g₅ m_q σ a z * A z) + 1 := by
  have h1 := firstMainRelation hz₀ hBVP ht
  have h2 := boundaryValueAtIR_of_isAxialRescaledBVP hz₀ hBVP
  have hCon : ∫ z in t..z₀,
      axialPotential q g₅ m_q σ a z * A z * ((z ^ 2 - t ^ 2) / (2 * z ^ 2)) =
      ∫ z in t..z₀,
        axialPotential q g₅ m_q σ a z * ((z ^ 2 - t ^ 2) / (2 * z ^ 2)) * A z :=
    intervalIntegral.integral_congr fun z _ ↦ mul_right_comm _ _ _
  rw [h1, hCon, h2]
  ring

end Papers.arxiv_2605_03070
