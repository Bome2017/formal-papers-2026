module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irfan Mahmood, Adeena Iqbal, Sohail Mumtaz,
   "Stochastic Analysis of Fifth-Order KdV Soliton in Damping Regime and Reduction to Painlevé
   Second Equation", arXiv:2601.16854 (v1), https://arxiv.org/abs/2601.16854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.ODE.Riccati

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# Core Definitions and Hyperbolic Integrals for `arXiv:2601.16854v1`

Canonical definitions for the fifth-order Kaup–Kupershmidt I (KK-I) equation, its damped and
randomly forced variant, the one-soliton `sech^2` profile and $L^2$-momentum, the momentum
Riccati ODE and its integrating-factor/binomial solutions, the stochastic moment approximations,
the quadratic Riccati ODE, the parameterized Painlevé II equation, and exact `sech^4`/`sech^6`
integrals built on `TauCeti.MeasureTheory.Integral.Cosh` and `PaperLib.Analysis.ODE.Riccati`.

## Main declarations

- **KK-I equations & soliton profile**: `kkIResidual`, `IsKKISolution`, `dampedKKIResidual`,
  `IsDampedKKISolution`, `sechSq`, `sechSqProfile`, `paperSolitonAnsatz`, `solitonMomentum`.
- **Hyperbolic integrals**: `integral_sechSq`, `integral_sechSq_sq`, `integral_sechSq_cube`.
- **Momentum Riccati ODE & approximations**: `IsMomentumRiccatiSolution`,
  `isMomentumRiccatiSolution_iff_isRiccatiSolOn`, `expIntegralFactor`, `riccatiDenomIntegral`,
  `riccatiBernoulliRepaired`, `riccatiBernoulliLiteral`, `riccatiBinomialApprox`,
  `paperMomentApprox`, `paperMomentLinear`.
- **Quadratic Riccati & Painlevé II**: `IsRiccatiQuadraticOn`,
  `isRiccatiQuadraticOn_iff_isRiccatiSolOn`, `IsPainleveIIOn`.

## Source correspondence

- Source preprint: `arXiv:2601.16854v1` (`main.tex`).
- Eq. `\ref{eq:KK1}` (`main.tex:108`): `kkIResidual`, `IsKKISolution`.
- Eq. `\ref{2}` (`main.tex:113`): `dampedKKIResidual`, `IsDampedKKISolution`.
- Eq. `\ref{3}` (`main.tex:124-127`): `sechSq`, `sechSqProfile`, `paperSolitonAnsatz`.
- Momentum $P$ (`main.tex:149-151`): `solitonMomentum`, `integral_sechSq_sq`.
- Eq. `\ref{c}` (`main.tex:173-174`): `integral_sechSq_cube`.
- Eqs. `\ref{T3}`–`\ref{T5}` (`main.tex:183-191`, Eqs. (10)–(12)): `IsMomentumRiccatiSolution`,
  `riccatiBernoulliRepaired`, `riccatiBernoulliLiteral`, `riccatiBinomialApprox`.
- Eqs. (14), (16) (`main.tex:210, 235`): `paperMomentApprox`, `paperMomentLinear`.
- Riccati-to-Painlevé II (`main.tex:265, 290` `\ref{r2}`, Eq. (18)): `IsRiccatiQuadraticOn`,
  `IsPainleveIIOn`.

## Formalization Notes

See `README.md#formalization-notes` and the downstream modules for formal counterexamples and
repairs.
-/

public section

namespace Papers.arxiv_2601_16854

open MeasureTheory Filter Set Real
open scoped Topology

/-! ### 1. Hyperbolic Squared Secant and Exact Integrals -/

/-- Squared hyperbolic secant $\mathrm{sech}^2 \eta = (\cosh \eta)^{-2}$. -/
noncomputable def sechSq (η : ℝ) : ℝ := (Real.cosh η)⁻¹ ^ 2

lemma sechSq_def : sechSq = fun η ↦ (Real.cosh η)⁻¹ ^ 2 := by rfl

lemma sechSq_apply (η : ℝ) : sechSq η = (Real.cosh η)⁻¹ ^ 2 := by rfl

/-- Positivity of `sechSq η` for all `η : ℝ`. -/
theorem sechSq_pos (η : ℝ) : 0 < sechSq η := by
  rw [sechSq_apply]
  exact sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos η))

/-- Nonnegativity of `sechSq η` for all `η : ℝ`. -/
theorem sechSq_nonneg (η : ℝ) : 0 ≤ sechSq η := (sechSq_pos η).le

/-- Uniform upper bound `sechSq η ≤ 1`. -/
theorem sechSq_le_one (η : ℝ) : sechSq η ≤ 1 := by
  rw [sechSq_apply]
  have hc : 1 ≤ Real.cosh η := Real.one_le_cosh η
  have hinv : (Real.cosh η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  have hinv0 : 0 ≤ (Real.cosh η)⁻¹ := (inv_pos.mpr (Real.cosh_pos η)).le
  nlinarith

/-- Value of `sechSq` at zero. -/
@[simp]
theorem sechSq_zero : sechSq 0 = 1 := by simp [sechSq_apply]

/-- Even symmetry `sechSq (-η) = sechSq η`. -/
@[simp]
theorem sechSq_neg (η : ℝ) : sechSq (-η) = sechSq η := by simp [sechSq_apply]

/-- Smoothness of `sechSq`. -/
theorem contDiff_sechSq {n : WithTop ℕ∞} : ContDiff ℝ n sechSq := by
  have h1 : ContDiff ℝ n (fun η ↦ (Real.cosh η)⁻¹) :=
    Real.contDiff_cosh.inv (fun η ↦ (Real.cosh_pos η).ne')
  simpa [sechSq_def] using h1.pow 2

/-- Continuity of `sechSq`. -/
theorem continuous_sechSq : Continuous sechSq :=
  (contDiff_sechSq (n := 0)).continuous

/-- Fundamental identity `1 - tanh η ^ 2 = sechSq η`. -/
theorem one_sub_tanh_sq_eq_sechSq (η : ℝ) : 1 - Real.tanh η ^ 2 = sechSq η := by
  rw [Real.one_sub_tanh_sq, one_div, sechSq_apply, inv_pow]

/-- Derivative of `sechSq`: `HasDerivAt sechSq (-2 * tanh η * sechSq η) η`. -/
theorem hasDerivAt_sechSq (η : ℝ) :
    HasDerivAt sechSq (-2 * Real.tanh η * sechSq η) η := by
  have hinv : HasDerivAt (fun y ↦ (Real.cosh y)⁻¹) (-Real.tanh η * (Real.cosh η)⁻¹) η :=
    Real.hasDerivAt_inv_cosh η
  have hsq := hinv.fun_pow 2
  convert hsq using 1
  · funext y; simp [sechSq_apply]
  · rw [sechSq_apply]; ring

/-- Derivative of `tanh` expressed via `sechSq`. -/
theorem hasDerivAt_tanh_sechSq (η : ℝ) : HasDerivAt Real.tanh (sechSq η) η := by
  simpa [one_div, inv_pow, sechSq_apply] using Real.hasDerivAt_tanh η

/-- Integrability of `sechSq` on `ℝ`. -/
theorem integrable_sechSq : Integrable sechSq := by
  simpa [sechSq_def, one_div, inv_pow] using TauCeti.integrable_one_div_cosh_sq

/-- Integrability of `sechSq η ^ k` on `ℝ` for every `k ≥ 1`. -/
theorem integrable_sechSq_pow {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun η ↦ sechSq η ^ k) := by
  refine integrable_sechSq.mono' ((continuous_sechSq.pow k).aestronglyMeasurable) ?_
  filter_upwards with η
  have h0 : 0 ≤ sechSq η := sechSq_nonneg η
  have h1 : sechSq η ≤ 1 := sechSq_le_one η
  rw [Real.norm_of_nonneg (pow_nonneg h0 k)]
  have hle : sechSq η ^ k ≤ sechSq η ^ 1 := pow_le_pow_of_le_one h0 h1 hk
  simpa using hle

/-- Exact integral $\int_{-\infty}^{\infty} \mathrm{sech}^2 \eta \, d\eta = 2$. -/
theorem integral_sechSq : (∫ η : ℝ, sechSq η) = 2 := by
  simpa [sechSq_def, one_div, inv_pow] using TauCeti.integral_one_div_cosh_sq

private theorem tendsto_sechSq_atTop : Tendsto sechSq atTop (𝓝 0) := by
  have h := (Real.tendsto_tanh_atTop.pow 2).const_sub 1
  have h0 : (1 : ℝ) - 1 ^ 2 = 0 := by norm_num
  rw [h0] at h
  refine h.congr fun η ↦ one_sub_tanh_sq_eq_sechSq η

private theorem tendsto_sechSq_atBot : Tendsto sechSq atBot (𝓝 0) := by
  have h := (Real.tendsto_tanh_atBot.pow 2).const_sub 1
  have h0 : (1 : ℝ) - (-1 : ℝ) ^ 2 = 0 := by norm_num
  rw [h0] at h
  refine h.congr fun η ↦ one_sub_tanh_sq_eq_sechSq η

/-- Exact integral $\int_{-\infty}^{\infty} \mathrm{sech}^4 \eta \, d\eta = 4/3$. -/
theorem integral_sechSq_sq : (∫ η : ℝ, sechSq η ^ 2) = 4 / 3 := by
  let F : ℝ → ℝ := fun η ↦ (1 / 3 : ℝ) * Real.tanh η * sechSq η + (2 / 3 : ℝ) * Real.tanh η
  have hderiv : ∀ η : ℝ, HasDerivAt F (sechSq η ^ 2) η := by
    intro η
    have h1 := ((hasDerivAt_tanh_sechSq η).const_mul (1 / 3 : ℝ)).mul (hasDerivAt_sechSq η)
    have h2 := (hasDerivAt_tanh_sechSq η).const_mul (2 / 3 : ℝ)
    convert h1.add h2 using 1
    have hth : Real.tanh η ^ 2 = 1 - sechSq η := by linarith [one_sub_tanh_sq_eq_sechSq η]
    linear_combination (2 / 3 : ℝ) * sechSq η * hth
  have hbot : Tendsto F atBot (𝓝 (-(2 / 3 : ℝ))) := by
    have h := (((Real.tendsto_tanh_atBot.const_mul (1 / 3 : ℝ)).mul tendsto_sechSq_atBot).add
      (Real.tendsto_tanh_atBot.const_mul (2 / 3 : ℝ)))
    convert h using 2
    norm_num
  have htop : Tendsto F atTop (𝓝 (2 / 3 : ℝ)) := by
    have h := (((Real.tendsto_tanh_atTop.const_mul (1 / 3 : ℝ)).mul tendsto_sechSq_atTop).add
      (Real.tendsto_tanh_atTop.const_mul (2 / 3 : ℝ)))
    convert h using 2
    norm_num
  have hint : Integrable (fun η ↦ sechSq η ^ 2) := integrable_sechSq_pow (by norm_num)
  have hres := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  linarith

/-- Exact integral $\int_{-\infty}^{\infty} \mathrm{sech}^6 \eta \, d\eta = 16/15$. -/
theorem integral_sechSq_cube : (∫ η : ℝ, sechSq η ^ 3) = 16 / 15 := by
  let F : ℝ → ℝ := fun η ↦
    (1 / 5 : ℝ) * Real.tanh η * sechSq η ^ 2 +
      (4 / 15 : ℝ) * Real.tanh η * sechSq η + (8 / 15 : ℝ) * Real.tanh η
  have hderiv : ∀ η : ℝ, HasDerivAt F (sechSq η ^ 3) η := by
    intro η
    have hsq := (hasDerivAt_sechSq η).fun_pow 2
    have h1 := ((hasDerivAt_tanh_sechSq η).const_mul (1 / 5 : ℝ)).mul hsq
    have h2 := ((hasDerivAt_tanh_sechSq η).const_mul (4 / 15 : ℝ)).mul (hasDerivAt_sechSq η)
    have h3 := (hasDerivAt_tanh_sechSq η).const_mul (8 / 15 : ℝ)
    convert (h1.add h2).add h3 using 1
    have hth : Real.tanh η ^ 2 = 1 - sechSq η := by linarith [one_sub_tanh_sq_eq_sechSq η]
    linear_combination ((4 / 5 : ℝ) * sechSq η ^ 2 + (8 / 15 : ℝ) * sechSq η) * hth
  have hbot : Tendsto F atBot (𝓝 (-(8 / 15 : ℝ))) := by
    have h :=
      ((((Real.tendsto_tanh_atBot.const_mul (1 / 5 : ℝ)).mul (tendsto_sechSq_atBot.pow 2)).add
        ((Real.tendsto_tanh_atBot.const_mul (4 / 15 : ℝ)).mul tendsto_sechSq_atBot)).add
          (Real.tendsto_tanh_atBot.const_mul (8 / 15 : ℝ)))
    convert h using 2
    norm_num
  have htop : Tendsto F atTop (𝓝 (8 / 15 : ℝ)) := by
    have h :=
      ((((Real.tendsto_tanh_atTop.const_mul (1 / 5 : ℝ)).mul (tendsto_sechSq_atTop.pow 2)).add
        ((Real.tendsto_tanh_atTop.const_mul (4 / 15 : ℝ)).mul tendsto_sechSq_atTop)).add
          (Real.tendsto_tanh_atTop.const_mul (8 / 15 : ℝ)))
    convert h using 2
    norm_num
  have hint : Integrable (fun η ↦ sechSq η ^ 3) := integrable_sechSq_pow (by norm_num)
  have hres := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  linarith

/-! ### 2. Kaup–Kupershmidt I PDEs, Soliton Ansatz, and Momentum -/

/-- Left-hand-side differential expression of the unperturbed fifth-order KK-I equation
$u_t + 4 u^2 u_x - \frac{75}{2} u_x u_{xx} - 15 u u_{xxx} + u_{xxxxx}$. -/
noncomputable def kkIResidual (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) t + 4 * (u t x) ^ 2 * deriv (u t) x -
    (75 / 2 : ℝ) * deriv (u t) x * iteratedDeriv 2 (u t) x -
    15 * u t x * iteratedDeriv 3 (u t) x + iteratedDeriv 5 (u t) x

lemma kkIResidual_def (u : ℝ → ℝ → ℝ) :
    kkIResidual u = fun t x ↦
      deriv (fun s ↦ u s x) t + 4 * (u t x) ^ 2 * deriv (u t) x -
        (75 / 2 : ℝ) * deriv (u t) x * iteratedDeriv 2 (u t) x -
        15 * u t x * iteratedDeriv 3 (u t) x + iteratedDeriv 5 (u t) x := by rfl

@[simp]
lemma kkIResidual_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    kkIResidual u t x =
      deriv (fun s ↦ u s x) t + 4 * (u t x) ^ 2 * deriv (u t) x -
        (75 / 2 : ℝ) * deriv (u t) x * iteratedDeriv 2 (u t) x -
        15 * u t x * iteratedDeriv 3 (u t) x + iteratedDeriv 5 (u t) x := by rfl

/-- Predicate stating that `u : ℝ → ℝ → ℝ` is a classical solution of the unperturbed fifth-order
KK-I equation $u_t + 4 u^2 u_x - \frac{75}{2} u_x u_{xx} - 15 u u_{xxx} + u_{xxxxx} = 0$. -/
def IsKKISolution (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ t : ℝ, ContDiff ℝ 5 (u t)) ∧
    ∀ t x : ℝ, kkIResidual u t x = 0

lemma isKKISolution_def (u : ℝ → ℝ → ℝ) :
    IsKKISolution u =
      ((∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (u t)) ∧
        ∀ t x : ℝ, kkIResidual u t x = 0) := by rfl

@[simp]
lemma isKKISolution_iff {u : ℝ → ℝ → ℝ} :
    IsKKISolution u ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (u t)) ∧
        ∀ t x : ℝ, kkIResidual u t x = 0 := by exact Iff.rfl

/-- Residual of the damped and randomly forced fifth-order KK-I equation
$u_t + 4 u^2 u_x - \frac{75}{2} u_x u_{xx} - 15 u u_{xxx} + u_{xxxxx} - \alpha(t) u - \beta u_{xx}$.
-/
noncomputable def dampedKKIResidual (α : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  kkIResidual u t x - (α t * u t x + β * iteratedDeriv 2 (u t) x)

lemma dampedKKIResidual_def (α : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ → ℝ) :
    dampedKKIResidual α β u = fun t x ↦
      kkIResidual u t x - (α t * u t x + β * iteratedDeriv 2 (u t) x) := by rfl

@[simp]
lemma dampedKKIResidual_apply (α : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    dampedKKIResidual α β u t x =
      kkIResidual u t x - (α t * u t x + β * iteratedDeriv 2 (u t) x) := by rfl

/-- Predicate stating that `u : ℝ → ℝ → ℝ` is a classical solution of the modified damped KK-I
equation with time-dependent coefficient `α` and damping parameter `β`. -/
def IsDampedKKISolution (α : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ t : ℝ, ContDiff ℝ 5 (u t)) ∧
    ∀ t x : ℝ, dampedKKIResidual α β u t x = 0

lemma isDampedKKISolution_def (α : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ → ℝ) :
    IsDampedKKISolution α β u =
      ((∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (u t)) ∧
        ∀ t x : ℝ, dampedKKIResidual α β u t x = 0) := by rfl

@[simp]
lemma isDampedKKISolution_iff {α : ℝ → ℝ} {β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsDampedKKISolution α β u ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (u t)) ∧
        ∀ t x : ℝ, dampedKKIResidual α β u t x = 0 := by exact Iff.rfl

/-- General time-modulated $\mathrm{sech}^2$ wave profile
$u(t, x) = A(t) \mathrm{sech}^2(\chi(t)(x + V(t) t))$. -/
noncomputable def sechSqProfile (A χ V : ℝ → ℝ) (t x : ℝ) : ℝ :=
  A t * sechSq (χ t * (x + V t * t))

lemma sechSqProfile_def (A χ V : ℝ → ℝ) :
    sechSqProfile A χ V = fun t x ↦ A t * sechSq (χ t * (x + V t * t)) := by rfl

@[simp]
lemma sechSqProfile_apply (A χ V : ℝ → ℝ) (t x : ℝ) :
    sechSqProfile A χ V t x = A t * sechSq (χ t * (x + V t * t)) := by rfl

/-- One-soliton ansatz of the source paper with amplitude $A(t) = -2 k(t)^{3/2}$,
width $\chi(t) = k(t)^{1/3}$, and speed $V(t) = k(t)^2 / 4$. -/
noncomputable def paperSolitonAnsatz (k : ℝ → ℝ) (t x : ℝ) : ℝ :=
  sechSqProfile (fun s ↦ -2 * k s ^ (3 / 2 : ℝ)) (fun s ↦ k s ^ (1 / 3 : ℝ))
    (fun s ↦ k s ^ 2 / 4) t x

lemma paperSolitonAnsatz_def (k : ℝ → ℝ) :
    paperSolitonAnsatz k = fun t x ↦
      (-2 * k t ^ (3 / 2 : ℝ)) * sechSq (k t ^ (1 / 3 : ℝ) * (x + k t ^ 2 / 4 * t)) := by rfl

@[simp]
lemma paperSolitonAnsatz_apply (k : ℝ → ℝ) (t x : ℝ) :
    paperSolitonAnsatz k t x =
      (-2 * k t ^ (3 / 2 : ℝ)) * sechSq (k t ^ (1 / 3 : ℝ) * (x + k t ^ 2 / 4 * t)) := by rfl

/-- Soliton $L^2$-momentum $P(t) = \int_{-\infty}^{+\infty} u(t, x)^2 \, dx$. -/
noncomputable def solitonMomentum (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, (u t x) ^ 2

lemma solitonMomentum_def (u : ℝ → ℝ → ℝ) :
    solitonMomentum u = fun t ↦ ∫ x : ℝ, (u t x) ^ 2 := by rfl

@[simp]
lemma solitonMomentum_apply (u : ℝ → ℝ → ℝ) (t : ℝ) :
    solitonMomentum u t = ∫ x : ℝ, (u t x) ^ 2 := by rfl

/-- Nonnegativity of the soliton $L^2$-momentum. -/
theorem solitonMomentum_nonneg (u : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ solitonMomentum u t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-! ### 3. Momentum Riccati ODE, Integrating Factor, and Moment Approximations -/

/-- Classical solution on an open set `s ⊆ ℝ` of the momentum Riccati ODE
$k'(t) = \alpha(t) k(t) - \frac{4}{5}\beta k(t)^2$. -/
def IsMomentumRiccatiSolution (α : ℝ → ℝ) (β : ℝ) (k : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ DifferentiableOn ℝ k s ∧
    ∀ t ∈ s, deriv k t = α t * k t - (4 / 5 : ℝ) * β * (k t) ^ 2

lemma isMomentumRiccatiSolution_def (α : ℝ → ℝ) (β : ℝ) (k : ℝ → ℝ) (s : Set ℝ) :
    IsMomentumRiccatiSolution α β k s =
      (IsOpen s ∧ DifferentiableOn ℝ k s ∧
        ∀ t ∈ s, deriv k t = α t * k t - (4 / 5 : ℝ) * β * (k t) ^ 2) := by rfl

@[simp]
lemma isMomentumRiccatiSolution_iff {α : ℝ → ℝ} {β : ℝ} {k : ℝ → ℝ} {s : Set ℝ} :
    IsMomentumRiccatiSolution α β k s ↔
      IsOpen s ∧ DifferentiableOn ℝ k s ∧
        ∀ t ∈ s, deriv k t = α t * k t - (4 / 5 : ℝ) * β * (k t) ^ 2 := by exact Iff.rfl

/-- Equivalence between `IsMomentumRiccatiSolution` and the canonical `ODE.IsRiccatiSolOn`
predicate on open sets. -/
theorem isMomentumRiccatiSolution_iff_isRiccatiSolOn {α : ℝ → ℝ} {β : ℝ} {k : ℝ → ℝ}
    {s : Set ℝ} :
    IsMomentumRiccatiSolution α β k s ↔
      IsOpen s ∧ ODE.IsRiccatiSolOn 0 α (fun _ ↦ -(4 / 5 : ℝ) * β) k s := by
  rw [isMomentumRiccatiSolution_iff, ODE.isRiccatiSolOn_iff]
  constructor
  · rintro ⟨hs, hdiff, hode⟩
    refine ⟨hs, fun t ht ↦ ?_⟩
    have hda := (hdiff.differentiableAt (hs.mem_nhds ht)).hasDerivAt
    rw [hode t ht] at hda
    simpa [Pi.zero_apply, zero_add, neg_mul, sub_eq_add_neg] using hda.hasDerivWithinAt
  · rintro ⟨hs, hric⟩
    refine ⟨hs, fun t ht ↦ (hric t ht).differentiableWithinAt, fun t ht ↦ ?_⟩
    have hda := (hric t ht).hasDerivAt (hs.mem_nhds ht)
    simpa [Pi.zero_apply, zero_add, neg_mul, sub_eq_add_neg] using hda.deriv

/-- Integrating factor $\exp(\int_0^t \alpha(s)\,ds)$. -/
noncomputable def expIntegralFactor (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, α s)

lemma expIntegralFactor_def (α : ℝ → ℝ) :
    expIntegralFactor α = fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, α s) := by rfl

lemma expIntegralFactor_apply (α : ℝ → ℝ) (t : ℝ) :
    expIntegralFactor α t = Real.exp (∫ s in (0 : ℝ)..t, α s) := by rfl

/-- Positivity of `expIntegralFactor`. -/
theorem expIntegralFactor_pos (α : ℝ → ℝ) (t : ℝ) : 0 < expIntegralFactor α t :=
  Real.exp_pos _

/-- Value of `expIntegralFactor` at `t = 0`. -/
@[simp]
theorem expIntegralFactor_zero (α : ℝ → ℝ) : expIntegralFactor α 0 = 1 := by
  simp [expIntegralFactor_apply]

/-- Derivative of `expIntegralFactor α` when `α` is continuous. -/
theorem hasDerivAt_expIntegralFactor {α : ℝ → ℝ} (hα : Continuous α) (t : ℝ) :
    HasDerivAt (expIntegralFactor α) (α t * expIntegralFactor α t) t := by
  have hint : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, α s) (α t) t :=
    intervalIntegral.integral_hasDerivAt_right (hα.intervalIntegrable 0 t)
      hα.stronglyMeasurable.stronglyMeasurableAtFilter hα.continuousAt
  simpa [expIntegralFactor_def, mul_comm] using hint.exp

/-- Primitive $F(t) = \int_0^t \exp(\int_0^s \alpha(u)\,du)\,ds$. -/
noncomputable def riccatiDenomIntegral (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, expIntegralFactor α s

lemma riccatiDenomIntegral_def (α : ℝ → ℝ) :
    riccatiDenomIntegral α = fun t ↦ ∫ s in (0 : ℝ)..t, expIntegralFactor α s := by rfl

lemma riccatiDenomIntegral_apply (α : ℝ → ℝ) (t : ℝ) :
    riccatiDenomIntegral α t = ∫ s in (0 : ℝ)..t, expIntegralFactor α s := by rfl

/-- Value of `riccatiDenomIntegral` at `t = 0`. -/
@[simp]
theorem riccatiDenomIntegral_zero (α : ℝ → ℝ) : riccatiDenomIntegral α 0 = 0 := by
  simp [riccatiDenomIntegral_apply]

/-- Continuity of `expIntegralFactor α` when `α` is continuous. -/
theorem continuous_expIntegralFactor {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous (expIntegralFactor α) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hint : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, α s) (α t) t :=
    intervalIntegral.integral_hasDerivAt_right (hα.intervalIntegrable 0 t)
      hα.stronglyMeasurable.stronglyMeasurableAtFilter hα.continuousAt
  exact (hint.exp.continuousAt).congr (Filter.Eventually.of_forall fun τ ↦ rfl)

/-- Derivative of `riccatiDenomIntegral α` when `α` is continuous. -/
theorem hasDerivAt_riccatiDenomIntegral {α : ℝ → ℝ} (hα : Continuous α) (t : ℝ) :
    HasDerivAt (riccatiDenomIntegral α) (expIntegralFactor α t) t := by
  have hc := continuous_expIntegralFactor hα
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Repaired exact integrating-factor solution of the momentum Riccati ODE, including `k₀` inside
the denominator $1 + \frac{4}{5}\beta k_0 F(t)$. -/
noncomputable def riccatiBernoulliRepaired (α : ℝ → ℝ) (β k₀ t : ℝ) : ℝ :=
  k₀ * expIntegralFactor α t * (1 + (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t)⁻¹

lemma riccatiBernoulliRepaired_def (α : ℝ → ℝ) (β k₀ : ℝ) :
    riccatiBernoulliRepaired α β k₀ = fun t ↦
      k₀ * expIntegralFactor α t *
        (1 + (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t)⁻¹ := by rfl

@[simp]
lemma riccatiBernoulliRepaired_apply (α : ℝ → ℝ) (β k₀ t : ℝ) :
    riccatiBernoulliRepaired α β k₀ t =
      k₀ * expIntegralFactor α t *
        (1 + (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t)⁻¹ := by rfl

/-- Literal formula omitting `k₀` in the denominator $1 + \frac{4}{5}\beta F(t)$. -/
noncomputable def riccatiBernoulliLiteral (α : ℝ → ℝ) (β k₀ t : ℝ) : ℝ :=
  k₀ * expIntegralFactor α t * (1 + (4 / 5 : ℝ) * β * riccatiDenomIntegral α t)⁻¹

lemma riccatiBernoulliLiteral_def (α : ℝ → ℝ) (β k₀ : ℝ) :
    riccatiBernoulliLiteral α β k₀ = fun t ↦
      k₀ * expIntegralFactor α t *
        (1 + (4 / 5 : ℝ) * β * riccatiDenomIntegral α t)⁻¹ := by rfl

@[simp]
lemma riccatiBernoulliLiteral_apply (α : ℝ → ℝ) (β k₀ t : ℝ) :
    riccatiBernoulliLiteral α β k₀ t =
      k₀ * expIntegralFactor α t *
        (1 + (4 / 5 : ℝ) * β * riccatiDenomIntegral α t)⁻¹ := by rfl

/-- First-order small-damping binomial approximation
$k_0 e^{\int_0^t \alpha(s)\,ds} \bigl(1 - \frac{4}{5}\beta k_0 \int_0^t e^{\int_0^s \alpha(u)\,du}
\,ds\bigr)$. -/
noncomputable def riccatiBinomialApprox (α : ℝ → ℝ) (β k₀ t : ℝ) : ℝ :=
  k₀ * expIntegralFactor α t * (1 - (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t)

lemma riccatiBinomialApprox_def (α : ℝ → ℝ) (β k₀ : ℝ) :
    riccatiBinomialApprox α β k₀ = fun t ↦
      k₀ * expIntegralFactor α t *
        (1 - (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t) := by rfl

@[simp]
lemma riccatiBinomialApprox_apply (α : ℝ → ℝ) (β k₀ t : ℝ) :
    riccatiBinomialApprox α β k₀ t =
      k₀ * expIntegralFactor α t *
        (1 - (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t) := by rfl

/-- Closed-form damped second-moment expression
$k_0^2 e^{2\sigma^2 t}\bigl(1 - \frac{4}{5}\frac{\beta k_0}{\sigma^2}(e^{2\sigma^2 t} - 1)\bigr)$.
-/
noncomputable def paperMomentApprox (k₀ σ β t : ℝ) : ℝ :=
  k₀ ^ 2 * Real.exp (2 * σ ^ 2 * t) *
    (1 - (4 / 5 : ℝ) * (β * k₀ / σ ^ 2) * (Real.exp (2 * σ ^ 2 * t) - 1))

lemma paperMomentApprox_def (k₀ σ β : ℝ) :
    paperMomentApprox k₀ σ β = fun t ↦
      k₀ ^ 2 * Real.exp (2 * σ ^ 2 * t) *
        (1 - (4 / 5 : ℝ) * (β * k₀ / σ ^ 2) * (Real.exp (2 * σ ^ 2 * t) - 1)) := by rfl

@[simp]
lemma paperMomentApprox_apply (k₀ σ β t : ℝ) :
    paperMomentApprox k₀ σ β t =
      k₀ ^ 2 * Real.exp (2 * σ ^ 2 * t) *
        (1 - (4 / 5 : ℝ) * (β * k₀ / σ ^ 2) * (Real.exp (2 * σ ^ 2 * t) - 1)) := by rfl

/-- Small-time linearized second-moment expression
$k_0^2 \bigl(1 + 2(\sigma^2 - \frac{4}{5}\beta k_0)t\bigr)$. -/
noncomputable def paperMomentLinear (k₀ σ β t : ℝ) : ℝ :=
  k₀ ^ 2 * (1 + 2 * (σ ^ 2 - (4 / 5 : ℝ) * β * k₀) * t)

lemma paperMomentLinear_def (k₀ σ β : ℝ) :
    paperMomentLinear k₀ σ β = fun t ↦
      k₀ ^ 2 * (1 + 2 * (σ ^ 2 - (4 / 5 : ℝ) * β * k₀) * t) := by rfl

@[simp]
lemma paperMomentLinear_apply (k₀ σ β t : ℝ) :
    paperMomentLinear k₀ σ β t =
      k₀ ^ 2 * (1 + 2 * (σ ^ 2 - (4 / 5 : ℝ) * β * k₀) * t) := by rfl

/-! ### 4. Quadratic Riccati ODE and Painlevé II -/

/-- Classical solution on an open set `s ⊆ ℝ` of the time-linear Riccati ODE
$k'(t) = n + m t + \lambda k(t)^2$. -/
def IsRiccatiQuadraticOn (n m lam : ℝ) (k : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ DifferentiableOn ℝ k s ∧
    ∀ t ∈ s, deriv k t = n + m * t + lam * (k t) ^ 2

lemma isRiccatiQuadraticOn_def (n m lam : ℝ) (k : ℝ → ℝ) (s : Set ℝ) :
    IsRiccatiQuadraticOn n m lam k s =
      (IsOpen s ∧ DifferentiableOn ℝ k s ∧
        ∀ t ∈ s, deriv k t = n + m * t + lam * (k t) ^ 2) := by rfl

@[simp]
lemma isRiccatiQuadraticOn_iff {n m lam : ℝ} {k : ℝ → ℝ} {s : Set ℝ} :
    IsRiccatiQuadraticOn n m lam k s ↔
      IsOpen s ∧ DifferentiableOn ℝ k s ∧
        ∀ t ∈ s, deriv k t = n + m * t + lam * (k t) ^ 2 := by exact Iff.rfl

/-- Equivalence between `IsRiccatiQuadraticOn` and `ODE.IsRiccatiSolOn` on open sets. -/
theorem isRiccatiQuadraticOn_iff_isRiccatiSolOn {n m lam : ℝ} {k : ℝ → ℝ} {s : Set ℝ} :
    IsRiccatiQuadraticOn n m lam k s ↔
      IsOpen s ∧ ODE.IsRiccatiSolOn (fun t ↦ n + m * t) 0 (fun _ ↦ lam) k s := by
  rw [isRiccatiQuadraticOn_iff, ODE.isRiccatiSolOn_iff]
  constructor
  · rintro ⟨hs, hdiff, hode⟩
    refine ⟨hs, fun t ht ↦ ?_⟩
    have hda := (hdiff.differentiableAt (hs.mem_nhds ht)).hasDerivAt
    rw [hode t ht] at hda
    simpa [Pi.zero_apply, zero_mul, add_zero] using hda.hasDerivWithinAt
  · rintro ⟨hs, hric⟩
    refine ⟨hs, fun t ht ↦ (hric t ht).differentiableWithinAt, fun t ht ↦ ?_⟩
    have hda := (hric t ht).hasDerivAt (hs.mem_nhds ht)
    simpa [Pi.zero_apply, zero_mul, add_zero] using hda.deriv

/-- Classical $C^2$ solution on an open set `s ⊆ ℝ` of the second Painlevé ODE
$q''(z) = z q(z) + 2 q(z)^3 + \delta$. -/
def IsPainleveIIOn (δ : ℝ) (q : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 q s ∧
    ∀ z ∈ s, deriv (deriv q) z = z * q z + 2 * (q z) ^ 3 + δ

lemma isPainleveIIOn_def (δ : ℝ) (q : ℝ → ℝ) (s : Set ℝ) :
    IsPainleveIIOn δ q s =
      (IsOpen s ∧ ContDiffOn ℝ 2 q s ∧
        ∀ z ∈ s, deriv (deriv q) z = z * q z + 2 * (q z) ^ 3 + δ) := by rfl

@[simp]
lemma isPainleveIIOn_iff {δ : ℝ} {q : ℝ → ℝ} {s : Set ℝ} :
    IsPainleveIIOn δ q s ↔
      IsOpen s ∧ ContDiffOn ℝ 2 q s ∧
        ∀ z ∈ s, deriv (deriv q) z = z * q z + 2 * (q z) ^ 3 + δ := by exact Iff.rfl

end Papers.arxiv_2601_16854
