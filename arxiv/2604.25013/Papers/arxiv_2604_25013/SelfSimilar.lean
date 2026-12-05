module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Moreno-Insertis, E. R. Priest, D.
   Nóbrega-Siverio, "The Singular Behaviour of Ambipolar Diffusion Revealed by 1D Cartesian
   Solutions", arXiv:2604.25013 (v1), https://arxiv.org/abs/2604.25013v1, DOI:
   https://doi.org/10.1051/0004-6361/202659489. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_25013.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Self-Similar Solutions and Scaling Laws

Formalization under standard Lean axioms of the general self-similar reduction for the 1D
Cartesian purely ambipolar induction equation: PDE/flux separation, power-law temporal separation
and uniqueness, stretched-coordinate spatial ODE equivalence, piecewise-smooth symmetric
boundary-condition integral relations (covering both the fundamental mode and higher harmonics
with internal nulls), lobe magnetic flux scaling, local asymptotics near internal nulls and outer
fronts, and antisymmetric amplitude normalization.

## Main declarations

- `Papers.arxiv_2604_25013.selfSimilarField`, `selfSimilarFluxProfile`,
  `selfSimilar_diffusiveFlux_eq`, `selfSimilar_pde_iff`: self-similar ansatz, diffusive flux
  separation, and reduction of the 1D purely ambipolar PDE.
- `Papers.arxiv_2604_25013.tauSelfSimilar`, `alphaExponent`, `gammaExponent`,
  `tauSelfSimilar_solves_separationODE`, `separationODE_unique`,
  `selfSimilar_powerLaw_isAmbipolarOhmicSol`, `stretched_powerLaw_isAmbipolarOhmicSol`:
  power-law temporal separation ODEs, uniqueness, and direct PDE bridge.
- `Papers.arxiv_2604_25013.SatisfiesSelfSimilarODE`, `SatisfiesStretchedODE`,
  `SatisfiesPiecewiseSelfSimilarODE`, `satisfiesSelfSimilarODE_iff_stretched`: spatial self-similar
  ODE, stretched scaling, and piecewise-smooth flux-continuous ODE predicate across interior nulls.
- `Papers.arxiv_2604_25013.symmetric_ode_integral_eq`, `symmetric_ode_zero_flux_edge`,
  `symmetric_ode_zero_edge_flux_eq`: boundary-condition integral identity and flux selection laws.
- `Papers.arxiv_2604_25013.selfSimilar_lobeFlux_eq`, `selfSimilar_lobeFlux_strictAnti`:
  lobe magnetic flux evolution law.
- `Papers.arxiv_2604_25013.internalNull_cube_div_tendsto`, `outerFront_sq_div_tendsto`:
  local $x^{1/3}$ and $|2 H \delta|^{1/2}$ asymptotic scaling laws.
- `Papers.arxiv_2604_25013.antisymmetric_amplitude_eq`,
  `antisymmetric_amplitude_literal_counterexample`: repaired antisymmetric amplitude formula and
  refutation of the literal expression in `sec:antisymmetric_eqs` (line 1103).

## Source correspondence

- `ambipolar_diffusion_accepted.tex`, Sections 3.2, 3.3, 3.4, and 5.1 (`arXiv:2604.25013v1`):
  Eqs. (32)--(45), lines 787--1110, and lines 1548--1556.

## Source adjustments

1. In `ambipolar_diffusion_accepted.tex`, Section 3.2, Eq. (35) (`\label{eq:K_def}`, line 823)
   writes `- (L / B)^2 (B' / B) = -K`, whereas Eqs. (33) and (36)--(39) require
   `- (L / B)^2 (B' / B) = K`. Both the repaired ODE/uniqueness theorems and an explicit
   counterexample (`separationODE_literal_counterexample`) are proved below.
2. In `ambipolar_diffusion_accepted.tex`, Section 3.4.1 (`\label{sec:antisymmetric_eqs}`, line
   1103) writes `Bcal(t) = [-(F_d)_0(t) * chi_a * Lcal(t) / H^(1/2)]^(1/3)`, placing `chi_a` in the
   numerator rather than the denominator. Both the sharp repair (`antisymmetric_amplitude_eq`) and
   an explicit counterexample (`antisymmetric_amplitude_literal_counterexample`) are proved below.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_25013

open Real Filter Set MeasureTheory
open scoped Topology Interval

/-! ### Self-similar ansatz and PDE/flux reduction (Eqs. 32--34) -/

/-- Self-similar magnetic field ansatz $B(x, t) = \mathcal{B}(t)\, f(x / \mathcal{L}(t))$. -/
def selfSimilarField (Bcal Lcal f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Bcal t * f (x / Lcal t)

theorem selfSimilarField_def (Bcal Lcal f : ℝ → ℝ) (x t : ℝ) :
    selfSimilarField Bcal Lcal f x t = Bcal t * f (x / Lcal t) := by rfl

/-- Dimensionless self-similar diffusive flux profile $D(\xi) = -f(\xi)^2 f'(\xi)$. -/
def selfSimilarFluxProfile (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -(f ξ ^ 2 * deriv f ξ)

theorem selfSimilarFluxProfile_def (f : ℝ → ℝ) (ξ : ℝ) :
    selfSimilarFluxProfile f ξ = -(f ξ ^ 2 * deriv f ξ) := by rfl

private lemma deriv_comp_div_const {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (y : ℝ) :
    deriv (fun z ↦ f (z / c)) y = deriv f (y / c) / c := by
  by_cases hd : DifferentiableAt ℝ f (y / c)
  · have hdiv : HasDerivAt (fun z ↦ z / c) c⁻¹ y := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id y).mul_const c⁻¹
    have hcomp : HasDerivAt (fun z ↦ f (z / c)) (deriv f (y / c) * c⁻¹) y :=
      hd.hasDerivAt.comp y hdiv
    rw [hcomp.deriv, ← div_eq_mul_inv]
  · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ f (z / c)) y := by
      intro hcomp
      let g : ℝ → ℝ := fun z ↦ f (z / c)
      have hmul : DifferentiableAt ℝ (fun u ↦ u * c) (y / c) := differentiableAt_id.mul_const c
      have hcomp' : DifferentiableAt ℝ g ((y / c) * c) := by
        simpa [g, div_mul_cancel₀ y hc] using hcomp
      have hcomp_mul : DifferentiableAt ℝ (g ∘ fun u ↦ u * c) (y / c) :=
        DifferentiableAt.comp (y / c) hcomp' hmul
      have heq : g ∘ (fun u ↦ u * c) = f := by
        ext u; simp [g, mul_div_cancel_right₀ u hc]
      rw [heq] at hcomp_mul
      exact hd hcomp_mul
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, zero_div]

private lemma deriv_const_mul_comp_div {a c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (y : ℝ) :
    deriv (fun z ↦ a * f (z / c)) y = (a / c) * deriv f (y / c) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hd : DifferentiableAt ℝ (fun z ↦ f (z / c)) y
    · have hmul : HasDerivAt (fun z ↦ a * f (z / c))
          (a * deriv (fun z ↦ f (z / c)) y) y := hd.hasDerivAt.const_mul a
      rw [hmul.deriv, deriv_comp_div_const hc]; ring
    · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ a * f (z / c)) y := by
        intro hmul
        have heq : (fun z ↦ f (z / c)) = fun z ↦ a⁻¹ * (a * f (z / c)) := by
          ext z; simp [inv_mul_cancel_left₀ ha]
        rw [heq] at hd
        exact hd (hmul.const_mul a⁻¹)
      have hdf : ¬ DifferentiableAt ℝ f (y / c) := by
        intro hf; exact hd (hf.comp y (differentiableAt_id.div_const c))
      rw [deriv_zero_of_not_differentiableAt hnd,
        deriv_zero_of_not_differentiableAt hdf, mul_zero]

private lemma deriv_comp_mul_left {c : ℝ} (hc : c ≠ 0) (fhat : ℝ → ℝ) (u : ℝ) :
    deriv (fun z ↦ fhat (c * z)) u = c * deriv fhat (c * u) := by
  have heq : (fun z ↦ fhat (c * z)) = fun z ↦ fhat (z / c⁻¹) := by
    ext z; simp [div_eq_mul_inv, mul_comm]
  rw [heq, deriv_comp_div_const (inv_ne_zero hc)]
  simp [div_eq_mul_inv, mul_comm]

/-- Separation of the purely ambipolar diffusive flux for `Lcal t ≠ 0`. -/
theorem selfSimilar_diffusiveFlux_eq_of_ne_zero {χ_a : ℝ} {Bcal Lcal f : ℝ → ℝ} {x t : ℝ}
    (hL : Lcal t ≠ 0) :
    diffusiveFlux 0 χ_a (selfSimilarField Bcal Lcal f) x t =
      χ_a * (Bcal t ^ 3 / Lcal t) * selfSimilarFluxProfile f (x / Lcal t) := by
  rw [diffusiveFlux_pure, selfSimilarFluxProfile_def]
  simp only [selfSimilarField_def]
  rw [deriv_const_mul_comp_div hL]; ring

/-- Separation of the purely ambipolar diffusive flux for `0 < Lcal t`. -/
theorem selfSimilar_diffusiveFlux_eq {χ_a : ℝ} {Bcal Lcal f : ℝ → ℝ} {x t : ℝ}
    (hL : 0 < Lcal t) :
    diffusiveFlux 0 χ_a (selfSimilarField Bcal Lcal f) x t =
      χ_a * (Bcal t ^ 3 / Lcal t) * selfSimilarFluxProfile f (x / Lcal t) :=
  selfSimilar_diffusiveFlux_eq_of_ne_zero hL.ne'

/-- Pointwise equivalence between the 1D purely ambipolar induction PDE and the separated
self-similar equation at `(x, t)`. -/
theorem selfSimilar_pde_iff {χ_a : ℝ} {Bcal Lcal f : ℝ → ℝ} {x t Bcal' Lcal' f' w : ℝ}
    (hB : Bcal t ≠ 0) (hL : 0 < Lcal t) (hBd : HasDerivAt Bcal Bcal' t)
    (hLd : HasDerivAt Lcal Lcal' t) (hf : HasDerivAt f f' (x / Lcal t))
    (hw : HasDerivAt (fun u ↦ f u ^ 2 * deriv f u) w (x / Lcal t)) :
    let bt := deriv (fun s ↦ selfSimilarField Bcal Lcal f x s) t
    (HasDerivAt (fun s ↦ selfSimilarField Bcal Lcal f x s) bt t ∧
      HasDerivAt (fun y ↦ diffusiveFlux 0 χ_a (selfSimilarField Bcal Lcal f) y t) (-bt) x) ↔
      -(Lcal t / Bcal t) ^ 2 * (Bcal' / Bcal t) * f (x / Lcal t) +
        (Lcal t / Bcal t) ^ 2 * (Lcal' / Lcal t) * (x / Lcal t) * f' + χ_a * w = 0 := by
  intro bt
  let B := selfSimilarField Bcal Lcal f
  change (HasDerivAt (fun s ↦ B x s) bt t ∧
      HasDerivAt (fun y ↦ diffusiveFlux 0 χ_a B y t) (-bt) x) ↔ _
  have hLne : Lcal t ≠ 0 := hL.ne'
  have harg_t : HasDerivAt (fun s ↦ x / Lcal s) (-x * Lcal' / Lcal t ^ 2) t := by
    simpa [div_eq_mul_inv] using
      ((hLd.inv hLne).const_mul x).congr_deriv (by field_simp [hLne])
  have hBt_val : HasDerivAt (fun s ↦ B x s)
      (Bcal' * f (x / Lcal t) + Bcal t * (f' * (-x * Lcal' / Lcal t ^ 2))) t := by
    refine (hBd.mul (hf.comp t harg_t)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp [B, selfSimilarField_def]
  have hbt_eq : bt = Bcal' * f (x / Lcal t) - Bcal t * (Lcal' / Lcal t) * (x / Lcal t) * f' := by
    dsimp [bt]; rw [hBt_val.deriv]; field_simp [hLne]; ring
  have harg_x : HasDerivAt (fun y ↦ y / Lcal t) (1 / Lcal t) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (Lcal t)⁻¹
  have hflux_x : HasDerivAt (fun y ↦ diffusiveFlux 0 χ_a B y t)
      (-χ_a * (Bcal t ^ 3 / Lcal t ^ 2) * w) x := by
    refine (((hw.comp x harg_x).const_mul (-(χ_a * (Bcal t ^ 3 / Lcal t)))).congr_deriv
      ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    · field_simp [hLne]
    · dsimp [B]; rw [selfSimilar_diffusiveFlux_eq hL, selfSimilarFluxProfile_def]; ring
  constructor
  · rintro ⟨_, hfx⟩
    have heq := hfx.unique hflux_x
    rw [hbt_eq] at heq
    have hmul : (-(Lcal t / Bcal t) ^ 2 * (Bcal' / Bcal t) * f (x / Lcal t) +
        (Lcal t / Bcal t) ^ 2 * (Lcal' / Lcal t) * (x / Lcal t) * f' + χ_a * w) *
        (Bcal t ^ 3 / Lcal t ^ 2) = 0 := by
      field_simp [hB, hLne] at heq ⊢; linarith
    rcases mul_eq_zero.mp hmul with h0 | hpow
    · exact h0
    · exact absurd hpow (div_ne_zero (pow_ne_zero 3 hB) (pow_ne_zero 2 hLne))
  · intro hode
    refine ⟨hBt_val.congr_deriv (by rw [hbt_eq]; ring), hflux_x.congr_deriv ?_⟩
    rw [hbt_eq]
    have hmul : (-(Lcal t / Bcal t) ^ 2 * (Bcal' / Bcal t) * f (x / Lcal t) +
        (Lcal t / Bcal t) ^ 2 * (Lcal' / Lcal t) * (x / Lcal t) * f' + χ_a * w) *
        (Bcal t ^ 3 / Lcal t ^ 2) = 0 := by rw [hode, zero_mul]
    field_simp [hB, hLne] at hmul ⊢; linarith

/-! ### Temporal separation ODE, uniqueness, and power laws (Eqs. 35--38) -/

/-- Self-similar temporal factor $\tau_s(t) = 1 + 2 (H + K) (t - t_{00})$. -/
def tauSelfSimilar (H K t₀₀ t : ℝ) : ℝ :=
  1 + 2 * (H + K) * (t - t₀₀)

theorem tauSelfSimilar_def (H K t₀₀ t : ℝ) :
    tauSelfSimilar H K t₀₀ t = 1 + 2 * (H + K) * (t - t₀₀) := by rfl

@[simp]
theorem tauSelfSimilar_self (H K t₀₀ : ℝ) : tauSelfSimilar H K t₀₀ t₀₀ = 1 := by
  simp [tauSelfSimilar_def]

/-- Magnetic field decay exponent $\alpha = -K / (2 K + 2 H)$. -/
def alphaExponent (H K : ℝ) : ℝ :=
  -K / (2 * K + 2 * H)

theorem alphaExponent_def (H K : ℝ) : alphaExponent H K = -K / (2 * K + 2 * H) := by rfl

/-- Length scale expansion exponent $\gamma = H / (2 K + 2 H)$. -/
def gammaExponent (H K : ℝ) : ℝ :=
  H / (2 * K + 2 * H)

theorem gammaExponent_def (H K : ℝ) : gammaExponent H K = H / (2 * K + 2 * H) := by rfl

theorem hasDerivAt_tauSelfSimilar (H K t₀₀ t : ℝ) :
    HasDerivAt (tauSelfSimilar H K t₀₀) (2 * (H + K)) t := by
  have h : tauSelfSimilar H K t₀₀ = fun s ↦ 1 + 2 * (H + K) * (s - t₀₀) :=
    funext (tauSelfSimilar_def H K t₀₀)
  rw [h]
  simpa using (((hasDerivAt_id t).sub_const t₀₀).const_mul (2 * (H + K))).const_add 1

theorem alphaExponent_mul_two_add {H K : ℝ} (hHK : H + K ≠ 0) :
    alphaExponent H K * (2 * (H + K)) = -K := by
  rw [alphaExponent_def, show 2 * K + 2 * H = 2 * (H + K) by ring]
  field_simp [hHK]

theorem gammaExponent_mul_two_add {H K : ℝ} (hHK : H + K ≠ 0) :
    gammaExponent H K * (2 * (H + K)) = H := by
  rw [gammaExponent_def, show 2 * K + 2 * H = 2 * (H + K) by ring]
  field_simp [hHK]

theorem gammaExponent_sub_alphaExponent {H K : ℝ} (hHK : H + K ≠ 0) :
    gammaExponent H K - alphaExponent H K = 1 / 2 := by
  rw [gammaExponent_def, alphaExponent_def, show 2 * K + 2 * H = 2 * (H + K) by ring]
  field_simp [hHK]; ring

theorem alphaExponent_add_gammaExponent {H K : ℝ} (hH : H ≠ 0) (hHK : H + K ≠ 0) :
    alphaExponent H K + gammaExponent H K = (1 - K / H) / (2 * (1 + K / H)) := by
  rw [alphaExponent_def, gammaExponent_def, show 2 * K + 2 * H = 2 * (H + K) by ring]
  have h1 : 1 + K / H ≠ 0 := fun h ↦ hHK (by
    have hmul : (1 + K / H) * H = 0 := by rw [h, zero_mul]
    field_simp [hH] at hmul; linarith)
  field_simp [hH, hHK, h1]; ring

theorem hasDerivAt_tauSelfSimilar_alpha {H K t₀₀ t : ℝ} (hHK : H + K ≠ 0)
    (hτ : 0 < tauSelfSimilar H K t₀₀ t) :
    HasDerivAt (fun s ↦ tauSelfSimilar H K t₀₀ s ^ alphaExponent H K)
      (-K * tauSelfSimilar H K t₀₀ t ^ (alphaExponent H K - 1)) t := by
  refine ((hasDerivAt_tauSelfSimilar H K t₀₀ t).rpow_const
    (p := alphaExponent H K) (Or.inl hτ.ne')).congr_deriv ?_
  calc
    2 * (H + K) * alphaExponent H K * tauSelfSimilar H K t₀₀ t ^ (alphaExponent H K - 1)
      = (alphaExponent H K * (2 * (H + K))) *
          tauSelfSimilar H K t₀₀ t ^ (alphaExponent H K - 1) := by ring
    _ = -K * tauSelfSimilar H K t₀₀ t ^ (alphaExponent H K - 1) := by
          rw [alphaExponent_mul_two_add hHK]

theorem hasDerivAt_tauSelfSimilar_gamma {H K t₀₀ t : ℝ} (hHK : H + K ≠ 0)
    (hτ : 0 < tauSelfSimilar H K t₀₀ t) :
    HasDerivAt (fun s ↦ tauSelfSimilar H K t₀₀ s ^ gammaExponent H K)
      (H * tauSelfSimilar H K t₀₀ t ^ (gammaExponent H K - 1)) t := by
  refine ((hasDerivAt_tauSelfSimilar H K t₀₀ t).rpow_const
    (p := gammaExponent H K) (Or.inl hτ.ne')).congr_deriv ?_
  calc
    2 * (H + K) * gammaExponent H K * tauSelfSimilar H K t₀₀ t ^ (gammaExponent H K - 1)
      = (gammaExponent H K * (2 * (H + K))) *
          tauSelfSimilar H K t₀₀ t ^ (gammaExponent H K - 1) := by ring
    _ = H * tauSelfSimilar H K t₀₀ t ^ (gammaExponent H K - 1) := by
          rw [gammaExponent_mul_two_add hHK]

/-- The power-law functions $\tau_s(t)^\alpha$ and $\tau_s(t)^\gamma$ normalize to `1` at `t₀₀`
and satisfy the repaired separation ODEs `-(L/B)^2 (B'/B) = K` and `(L/B)^2 (L'/L) = H` on
`{t | 0 < tauSelfSimilar H K t₀₀ t}` when `H + K ≠ 0`. -/
theorem tauSelfSimilar_solves_separationODE {H K t₀₀ t : ℝ} (hHK : H + K ≠ 0)
    (hτ : 0 < tauSelfSimilar H K t₀₀ t) :
    let Bcal : ℝ → ℝ := fun s ↦ tauSelfSimilar H K t₀₀ s ^ alphaExponent H K
    let Lcal : ℝ → ℝ := fun s ↦ tauSelfSimilar H K t₀₀ s ^ gammaExponent H K
    Bcal t₀₀ = 1 ∧ Lcal t₀₀ = 1 ∧
      -(Lcal t / Bcal t) ^ 2 * (deriv Bcal t / Bcal t) = K ∧
      (Lcal t / Bcal t) ^ 2 * (deriv Lcal t / Lcal t) = H := by
  intro Bcal Lcal
  have hBpos : 0 < Bcal t := Real.rpow_pos_of_pos hτ _
  have hLpos : 0 < Lcal t := Real.rpow_pos_of_pos hτ _
  have hratio : (Lcal t / Bcal t) ^ 2 = tauSelfSimilar H K t₀₀ t := by
    dsimp [Bcal, Lcal]
    rw [← Real.rpow_sub hτ, gammaExponent_sub_alphaExponent hHK, ← Real.rpow_natCast,
      ← Real.rpow_mul hτ.le]
    norm_num
  have hBquo : deriv Bcal t / Bcal t = -K / tauSelfSimilar H K t₀₀ t := by
    rw [(hasDerivAt_tauSelfSimilar_alpha hHK hτ).deriv]
    dsimp [Bcal]
    rw [sub_eq_add_neg, Real.rpow_add hτ, Real.rpow_neg_one]
    field_simp [hBpos.ne', hτ.ne']
  have hLquo : deriv Lcal t / Lcal t = H / tauSelfSimilar H K t₀₀ t := by
    rw [(hasDerivAt_tauSelfSimilar_gamma hHK hτ).deriv]
    dsimp [Lcal]
    rw [sub_eq_add_neg, Real.rpow_add hτ, Real.rpow_neg_one]
    field_simp [hLpos.ne', hτ.ne']
  refine ⟨by simp [Bcal], by simp [Lcal], ?_, ?_⟩
  · rw [hratio, hBquo]; field_simp [hτ.ne']
  · rw [hratio, hLquo]; field_simp [hτ.ne']

/-- Explicit counterexample showing that the literal relation `-(L/B)^2 (B'/B) = -K`
is violated by the self-similar power-law solution at `H = 1`, `K = 1`, `t₀₀ = 0`, `t = 0`. -/
theorem separationODE_literal_counterexample :
    let H : ℝ := 1
    let K : ℝ := 1
    let t₀₀ : ℝ := 0
    let Bcal : ℝ → ℝ := fun s ↦ tauSelfSimilar H K t₀₀ s ^ alphaExponent H K
    let Lcal : ℝ → ℝ := fun s ↦ tauSelfSimilar H K t₀₀ s ^ gammaExponent H K
    0 < tauSelfSimilar H K t₀₀ 0 ∧ Bcal t₀₀ = 1 ∧ Lcal t₀₀ = 1 ∧
      (Lcal 0 / Bcal 0) ^ 2 * (deriv Lcal 0 / Lcal 0) = H ∧
      -(Lcal 0 / Bcal 0) ^ 2 * (deriv Bcal 0 / Bcal 0) = 1 ∧
      -(Lcal 0 / Bcal 0) ^ 2 * (deriv Bcal 0 / Bcal 0) ≠ -K := by
  intro H K t₀₀ Bcal Lcal
  have hHK : H + K ≠ 0 := by norm_num [H, K]
  have hτ : 0 < tauSelfSimilar H K t₀₀ 0 := by norm_num [tauSelfSimilar_def, H, K, t₀₀]
  obtain ⟨hB0, hL0, hodeB, hodeL⟩ := tauSelfSimilar_solves_separationODE hHK hτ
  exact ⟨hτ, hB0, hL0, hodeL, by simpa [K] using hodeB, by rw [hodeB]; norm_num [K]⟩

/-- Uniqueness of positive solutions to the repaired temporal separation ODEs on any
open connected interval `I` containing `t₀₀` with `H + K ≠ 0`. -/
theorem separationODE_unique {I : Set ℝ} {H K t₀₀ : ℝ} {Bcal Lcal Bcal' Lcal' : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (ht₀₀ : t₀₀ ∈ I) (hHK : H + K ≠ 0)
    (hpos : ∀ t ∈ I, 0 < Bcal t ∧ 0 < Lcal t)
    (hder : ∀ t ∈ I, HasDerivAt Bcal (Bcal' t) t ∧ HasDerivAt Lcal (Lcal' t) t)
    (hB₀ : Bcal t₀₀ = 1) (hL₀ : Lcal t₀₀ = 1)
    (hodeB : ∀ t ∈ I, -(Lcal t / Bcal t) ^ 2 * (Bcal' t / Bcal t) = K)
    (hodeL : ∀ t ∈ I, (Lcal t / Bcal t) ^ 2 * (Lcal' t / Lcal t) = H) :
    ∀ t ∈ I, 0 < tauSelfSimilar H K t₀₀ t ∧
      Bcal t = tauSelfSimilar H K t₀₀ t ^ alphaExponent H K ∧
      Lcal t = tauSelfSimilar H K t₀₀ t ^ gammaExponent H K := by
  let g : ℝ → ℝ := fun t ↦ (Lcal t / Bcal t) ^ 2 - tauSelfSimilar H K t₀₀ t
  have hg_der : ∀ t ∈ I, HasDerivAt g 0 t := fun t ht ↦ by
    obtain ⟨hBp, hLp⟩ := hpos t ht
    obtain ⟨hBd, hLd⟩ := hder t ht
    have hsq := ((hLd.div hBd hBp.ne').fun_pow 2).sub (hasDerivAt_tauSelfSimilar H K t₀₀ t)
    refine hsq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.div_apply]
    have hB_ode := hodeB t ht
    have hL_ode := hodeL t ht
    field_simp [hBp.ne', hLp.ne'] at hB_ode hL_ode ⊢
    linear_combination 2 * Bcal t * hL_ode + 2 * hB_ode
  have htau_eq : ∀ t ∈ I, (Lcal t / Bcal t) ^ 2 = tauSelfSimilar H K t₀₀ t := fun t ht ↦ by
    have hconst := hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun s hs ↦ (hg_der s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hg_der s hs).deriv) ht ht₀₀
    have hg0 : g t₀₀ = 0 := by simp [g, hB₀, hL₀]
    exact sub_eq_zero.mp (hconst.trans hg0)
  have htau_pos : ∀ t ∈ I, 0 < tauSelfSimilar H K t₀₀ t := fun t ht ↦ by
    obtain ⟨hBp, hLp⟩ := hpos t ht
    rw [← htau_eq t ht]; positivity
  let u : ℝ → ℝ := fun t ↦ Bcal t * tauSelfSimilar H K t₀₀ t ^ (-alphaExponent H K)
  have hu_der : ∀ t ∈ I, HasDerivAt u 0 t := fun t ht ↦ by
    have hτ := htau_pos t ht
    obtain ⟨hBp, _⟩ := hpos t ht
    obtain ⟨hBd, _⟩ := hder t ht
    have hrpow : HasDerivAt (fun s ↦ tauSelfSimilar H K t₀₀ s ^ (-alphaExponent H K))
        (K * tauSelfSimilar H K t₀₀ t ^ (-alphaExponent H K - 1)) t := by
      refine ((hasDerivAt_tauSelfSimilar H K t₀₀ t).rpow_const
        (p := -alphaExponent H K) (Or.inl hτ.ne')).congr_deriv ?_
      have hmul : -alphaExponent H K * (2 * (H + K)) = K := by
        linarith [alphaExponent_mul_two_add hHK]
      calc
        2 * (H + K) * (-alphaExponent H K) *
            tauSelfSimilar H K t₀₀ t ^ (-alphaExponent H K - 1)
          = (-alphaExponent H K * (2 * (H + K))) *
              tauSelfSimilar H K t₀₀ t ^ (-alphaExponent H K - 1) := by ring
        _ = K * tauSelfSimilar H K t₀₀ t ^ (-alphaExponent H K - 1) := by rw [hmul]
    refine (hBd.mul hrpow).congr_deriv ?_
    have hB_ode := hodeB t ht
    rw [htau_eq t ht] at hB_ode
    have hB' : Bcal' t = -K * Bcal t / tauSelfSimilar H K t₀₀ t := by
      field_simp [hBp.ne'] at hB_ode
      field_simp [hτ.ne']; linarith
    rw [hB', sub_eq_add_neg, Real.rpow_add hτ, Real.rpow_neg_one]
    field_simp [hτ.ne']; ring
  let v : ℝ → ℝ := fun t ↦ Lcal t * tauSelfSimilar H K t₀₀ t ^ (-gammaExponent H K)
  have hv_der : ∀ t ∈ I, HasDerivAt v 0 t := fun t ht ↦ by
    have hτ := htau_pos t ht
    obtain ⟨_, hLp⟩ := hpos t ht
    obtain ⟨_, hLd⟩ := hder t ht
    have hrpow : HasDerivAt (fun s ↦ tauSelfSimilar H K t₀₀ s ^ (-gammaExponent H K))
        (-H * tauSelfSimilar H K t₀₀ t ^ (-gammaExponent H K - 1)) t := by
      refine ((hasDerivAt_tauSelfSimilar H K t₀₀ t).rpow_const
        (p := -gammaExponent H K) (Or.inl hτ.ne')).congr_deriv ?_
      have hmul : -gammaExponent H K * (2 * (H + K)) = -H := by
        linarith [gammaExponent_mul_two_add hHK]
      calc
        2 * (H + K) * (-gammaExponent H K) *
            tauSelfSimilar H K t₀₀ t ^ (-gammaExponent H K - 1)
          = (-gammaExponent H K * (2 * (H + K))) *
              tauSelfSimilar H K t₀₀ t ^ (-gammaExponent H K - 1) := by ring
        _ = -H * tauSelfSimilar H K t₀₀ t ^ (-gammaExponent H K - 1) := by rw [hmul]
    refine (hLd.mul hrpow).congr_deriv ?_
    have hL_ode := hodeL t ht
    rw [htau_eq t ht] at hL_ode
    have hL' : Lcal' t = H * Lcal t / tauSelfSimilar H K t₀₀ t := by
      field_simp [hLp.ne'] at hL_ode
      field_simp [hτ.ne']; linarith
    rw [hL', sub_eq_add_neg, Real.rpow_add hτ, Real.rpow_neg_one]
    field_simp [hτ.ne']; ring
  intro t ht
  have hτ := htau_pos t ht
  have hu_eq : u t = 1 := by
    have hconst := hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun s hs ↦ (hu_der s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hu_der s hs).deriv) ht ht₀₀
    simpa [u, hB₀] using hconst
  have hv_eq : v t = 1 := by
    have hconst := hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun s hs ↦ (hv_der s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hv_der s hs).deriv) ht ht₀₀
    simpa [v, hL₀] using hconst
  refine ⟨hτ, ?_, ?_⟩
  · calc
      Bcal t = u t * tauSelfSimilar H K t₀₀ t ^ alphaExponent H K := by
        dsimp [u]; rw [mul_assoc, ← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero, mul_one]
      _ = tauSelfSimilar H K t₀₀ t ^ alphaExponent H K := by rw [hu_eq, one_mul]
  · calc
      Lcal t = v t * tauSelfSimilar H K t₀₀ t ^ gammaExponent H K := by
        dsimp [v]; rw [mul_assoc, ← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero, mul_one]
      _ = tauSelfSimilar H K t₀₀ t ^ gammaExponent H K := by rw [hv_eq, one_mul]

/-! ### Spatial self-similar ODE and stretched-coordinate equivalence (Eqs. 39 and 45) -/

/-- Spatial self-similar ODE predicate $K f + H \xi f' + (f^2 f')' = 0$ on `S : Set ℝ`. -/
def SatisfiesSelfSimilarODE (K H : ℝ) (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ξ ∈ S, ∃ f' w,
    HasDerivAt f f' ξ ∧ HasDerivAt (fun u ↦ f u ^ 2 * deriv f u) w ξ ∧
      K * f ξ + H * ξ * f' + w = 0

theorem satisfiesSelfSimilarODE_iff (K H : ℝ) (f : ℝ → ℝ) (S : Set ℝ) :
    SatisfiesSelfSimilarODE K H f S ↔
      ∀ ξ ∈ S, ∃ f' w,
        HasDerivAt f f' ξ ∧ HasDerivAt (fun u ↦ f u ^ 2 * deriv f u) w ξ ∧
          K * f ξ + H * ξ * f' + w = 0 := Iff.rfl

/-- Stretched-coordinate spatial ODE $\hat{K} f + \hat{\xi} df/d\hat{\xi} +
d(f^2 df/d\hat{\xi})/d\hat{\xi} = 0$ on `S : Set ℝ`. -/
def SatisfiesStretchedODE (Khat : ℝ) (fhat : ℝ → ℝ) (S : Set ℝ) : Prop :=
  SatisfiesSelfSimilarODE Khat 1 fhat S

theorem satisfiesStretchedODE_def (Khat : ℝ) (fhat : ℝ → ℝ) (S : Set ℝ) :
    SatisfiesStretchedODE Khat fhat S = SatisfiesSelfSimilarODE Khat 1 fhat S := by rfl

theorem satisfiesStretchedODE_iff (Khat : ℝ) (fhat : ℝ → ℝ) (S : Set ℝ) :
    SatisfiesStretchedODE Khat fhat S ↔
      ∀ y ∈ S, ∃ f' w,
        HasDerivAt fhat f' y ∧ HasDerivAt (fun u ↦ fhat u ^ 2 * deriv fhat u) w y ∧
          Khat * fhat y + 1 * y * f' + w = 0 := Iff.rfl

/-- Equivalence between the spatial self-similar ODE for
$f(\xi) = \hat{f}(\sqrt{H}\,\xi)$ and the stretched ODE for $\hat{f}$ with
$\hat{K} = K / H$ when `0 < H`. -/
theorem satisfiesSelfSimilarODE_iff_stretched {K H : ℝ} {fhat : ℝ → ℝ} {S : Set ℝ} (hH : 0 < H) :
    SatisfiesSelfSimilarODE K H (fun ξ ↦ fhat (√H * ξ)) S ↔
      SatisfiesStretchedODE (K / H) fhat ((fun ξ ↦ √H * ξ) '' S) := by
  let c : ℝ := √H
  have hcne : c ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
  have hc2 : c ^ 2 = H := Real.sq_sqrt hH.le
  have hG : (fun u ↦ fhat (c * u) ^ 2 * deriv (fun z ↦ fhat (c * z)) u) =
      fun u ↦ c * (fhat (c * u) ^ 2 * deriv fhat (c * u)) := by
    ext u; rw [deriv_comp_mul_left hcne fhat u]; ring
  rw [satisfiesSelfSimilarODE_iff, satisfiesStretchedODE_iff]
  constructor
  · intro h y hy
    rcases hy with ⟨ξ, hξ, rfl⟩
    rcases h ξ hξ with ⟨f', w, hf, hw, hode⟩
    refine ⟨f' / c, w / H, ?_, ?_, ?_⟩
    · have hdiv : HasDerivAt (fun x ↦ x / c) c⁻¹ (c * ξ) := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id (c * ξ)).mul_const c⁻¹
      have hf0 : HasDerivAt (fun u ↦ fhat (c * u)) f' (c * ξ / c) := by
        simpa [c, mul_div_cancel_left₀ _ hcne] using hf
      refine (hf0.comp (c * ξ) hdiv).congr_deriv (by rw [div_eq_mul_inv])
        |>.congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by simp [mul_div_cancel₀ _ hcne])
    · have hdiv : HasDerivAt (fun x ↦ x / c) c⁻¹ (c * ξ) := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id (c * ξ)).mul_const c⁻¹
      rw [hG] at hw
      have hw0 : HasDerivAt (fun u ↦ c * (fhat (c * u) ^ 2 * deriv fhat (c * u)))
          w (c * ξ / c) := by
        simpa [mul_div_cancel_left₀ _ hcne] using hw
      refine ((hw0.comp (c * ξ) hdiv).const_mul c⁻¹).congr_deriv ?_
        |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
          simp [mul_div_cancel₀ _ hcne, inv_mul_cancel_left₀ hcne])
      calc
        c⁻¹ * (w * c⁻¹) = w / c ^ 2 := by ring
        _ = w / H := by rw [hc2]
    · have hmul : (K / H * fhat (c * ξ) + 1 * (c * ξ) * (f' / c) + w / H) * H = 0 := by
        calc
          (K / H * fhat (c * ξ) + 1 * (c * ξ) * (f' / c) + w / H) * H
            = K * fhat (c * ξ) + H * ξ * f' + w := by field_simp [hH.ne', hcne]
          _ = 0 := hode
      exact (mul_eq_zero.mp hmul).resolve_right hH.ne'
  · intro h ξ hξ
    rcases h (c * ξ) (mem_image_of_mem _ hξ) with ⟨fhat', what, hfhat, hwhat, hode⟩
    refine ⟨c * fhat', H * what, ?_, ?_, ?_⟩
    · exact (hfhat.comp ξ (by simpa using (hasDerivAt_id ξ).const_mul c)).congr_deriv (by ring)
    · rw [hG]
      refine ((hwhat.comp ξ (by simpa using (hasDerivAt_id ξ).const_mul c)).const_mul
        c).congr_deriv (by rw [← hc2]; ring)
    · calc
        K * fhat (c * ξ) + H * ξ * (c * fhat') + H * what
          = H * (K / H * fhat (c * ξ) + 1 * (c * ξ) * fhat' + what) := by
              field_simp [hH.ne', hcne]
        _ = 0 := by rw [hode, mul_zero]

/-- Forward implication from `SatisfiesStretchedODE` to `SatisfiesSelfSimilarODE` on the rescaled
spatial domain `{ξ | √H * ξ ∈ S}`. -/
theorem satisfiesSelfSimilarODE_of_stretched {Khat H : ℝ} {fhat : ℝ → ℝ} {S : Set ℝ}
    (hH : 0 < H) (h : SatisfiesStretchedODE Khat fhat S) :
    SatisfiesSelfSimilarODE (Khat * H) H (fun ξ ↦ fhat (√H * ξ)) {ξ | √H * ξ ∈ S} := by
  rw [satisfiesSelfSimilarODE_iff_stretched hH, mul_div_cancel_right₀ Khat hH.ne',
    satisfiesStretchedODE_iff]
  rintro y ⟨ξ, hξ, rfl⟩
  exact h (√H * ξ) hξ

/-- Direct PDE bridge: a self-similar field constructed from a spatial solution of
`SatisfiesSelfSimilarODE K H f S` and the physical-time power laws `Bcal t = B₀₀ * τ_s^α`,
`Lcal t = L₀₀ * τ_s^γ` with `t₀ = ambipolarTimescale L₀₀ χ_a B₀₀` solves
`IsAmbipolarOhmicSol 0 χ_a` on `U`. -/
theorem selfSimilar_powerLaw_isAmbipolarOhmicSol {χ_a B₀₀ L₀₀ H K t₀₀ : ℝ}
    {f : ℝ → ℝ} {S : Set ℝ} {U : Set (ℝ × ℝ)}
    (hχ : χ_a ≠ 0) (hB₀ : B₀₀ ≠ 0) (hL₀ : 0 < L₀₀) (hHK : H + K ≠ 0)
    (hode : SatisfiesSelfSimilarODE K H f S)
    (hU : ∀ x t, (x, t) ∈ U →
      let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
      let τ := tauSelfSimilar H K t₀₀ (t / t₀)
      0 < τ ∧ x / (L₀₀ * τ ^ gammaExponent H K) ∈ S) :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    let Bcal : ℝ → ℝ := fun t ↦ B₀₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ alphaExponent H K
    let Lcal : ℝ → ℝ := fun t ↦ L₀₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ gammaExponent H K
    IsAmbipolarOhmicSol 0 χ_a (selfSimilarField Bcal Lcal f) U := by
  intro t₀ Bcal Lcal
  rw [isAmbipolarOhmicSol_iff]
  intro x t hxU
  obtain ⟨hτ, hξS⟩ := hU x t hxU
  change 0 < tauSelfSimilar H K t₀₀ (t / t₀) at hτ
  change x / (L₀₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ gammaExponent H K) ∈ S at hξS
  have ht₀ : t₀ ≠ 0 := by
    dsimp [t₀]; rw [ambipolarTimescale_def]
    exact div_ne_zero (pow_ne_zero 2 hL₀.ne') (mul_ne_zero hχ (pow_ne_zero 2 hB₀))
  have hB_ne : Bcal t ≠ 0 := mul_ne_zero hB₀ (Real.rpow_pos_of_pos hτ _).ne'
  have hL_pos : 0 < Lcal t := mul_pos hL₀ (Real.rpow_pos_of_pos hτ _)
  have hτ_div : HasDerivAt (fun s ↦ tauSelfSimilar H K t₀₀ (s / t₀))
      (2 * (H + K) / t₀) t := by
    have hdiv : HasDerivAt (fun s ↦ s / t₀) t₀⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const t₀⁻¹
    refine ((hasDerivAt_tauSelfSimilar H K t₀₀ (t / t₀)).comp t hdiv).congr_deriv ?_
    rw [div_eq_mul_inv]
  have hBd : HasDerivAt Bcal
      (B₀₀ * (-K / t₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ (alphaExponent H K - 1))) t := by
    refine ((hτ_div.rpow_const
      (p := alphaExponent H K) (Or.inl hτ.ne')).const_mul B₀₀).congr_deriv ?_
    have hmul : 2 * (H + K) / t₀ * alphaExponent H K *
        tauSelfSimilar H K t₀₀ (t / t₀) ^ (alphaExponent H K - 1) =
      -K / t₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ (alphaExponent H K - 1) := by
      calc
        2 * (H + K) / t₀ * alphaExponent H K *
            tauSelfSimilar H K t₀₀ (t / t₀) ^ (alphaExponent H K - 1)
          = (alphaExponent H K * (2 * (H + K))) / t₀ *
              tauSelfSimilar H K t₀₀ (t / t₀) ^ (alphaExponent H K - 1) := by ring
        _ = -K / t₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ (alphaExponent H K - 1) := by
              rw [alphaExponent_mul_two_add hHK]
    rw [hmul]
  have hLd : HasDerivAt Lcal
      (L₀₀ * (H / t₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ (gammaExponent H K - 1))) t := by
    refine ((hτ_div.rpow_const
      (p := gammaExponent H K) (Or.inl hτ.ne')).const_mul L₀₀).congr_deriv ?_
    have hmul : 2 * (H + K) / t₀ * gammaExponent H K *
        tauSelfSimilar H K t₀₀ (t / t₀) ^ (gammaExponent H K - 1) =
      H / t₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ (gammaExponent H K - 1) := by
      calc
        2 * (H + K) / t₀ * gammaExponent H K *
            tauSelfSimilar H K t₀₀ (t / t₀) ^ (gammaExponent H K - 1)
          = (gammaExponent H K * (2 * (H + K))) / t₀ *
              tauSelfSimilar H K t₀₀ (t / t₀) ^ (gammaExponent H K - 1) := by ring
        _ = H / t₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ (gammaExponent H K - 1) := by
              rw [gammaExponent_mul_two_add hHK]
    rw [hmul]
  rcases hode (x / Lcal t) hξS with ⟨f', w, hf, hw, hode_pt⟩
  have harg_x : HasDerivAt (fun y ↦ y / Lcal t) (1 / Lcal t) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (Lcal t)⁻¹
  have hBx : DifferentiableAt ℝ (fun y ↦ selfSimilarField Bcal Lcal f y t) x :=
    (((hf.comp x harg_x).const_mul (Bcal t)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (selfSimilarField_def Bcal Lcal f y t).symm)).differentiableAt
  refine ⟨hBx, (selfSimilar_pde_iff (χ_a := χ_a) hB_ne hL_pos hBd hLd hf hw).mpr ?_⟩
  have hτ_eq : (Lcal t / Bcal t) ^ 2 = (L₀₀ / B₀₀) ^ 2 * tauSelfSimilar H K t₀₀ (t / t₀) := by
    have hpow : (tauSelfSimilar H K t₀₀ (t / t₀) ^ gammaExponent H K /
        tauSelfSimilar H K t₀₀ (t / t₀) ^ alphaExponent H K) ^ 2 =
        tauSelfSimilar H K t₀₀ (t / t₀) := by
      rw [← Real.rpow_sub hτ, gammaExponent_sub_alphaExponent hHK, ← Real.rpow_natCast,
        ← Real.rpow_mul hτ.le]
      norm_num
    calc
      (Lcal t / Bcal t) ^ 2
        = (L₀₀ / B₀₀) ^ 2 * (tauSelfSimilar H K t₀₀ (t / t₀) ^ gammaExponent H K /
            tauSelfSimilar H K t₀₀ (t / t₀) ^ alphaExponent H K) ^ 2 := by
            dsimp [Bcal, Lcal]; ring
      _ = (L₀₀ / B₀₀) ^ 2 * tauSelfSimilar H K t₀₀ (t / t₀) := by rw [hpow]
  have hLBχ : (L₀₀ / B₀₀) ^ 2 / t₀ = χ_a := by
    dsimp [t₀]; rw [ambipolarTimescale_def]; field_simp [hL₀.ne', hB₀, hχ]
  have hBquo : (B₀₀ * (-K / t₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ (alphaExponent H K - 1))) /
      Bcal t = -K / (t₀ * tauSelfSimilar H K t₀₀ (t / t₀)) := by
    dsimp [Bcal]
    rw [sub_eq_add_neg, Real.rpow_add hτ, Real.rpow_neg_one]
    have hp : tauSelfSimilar H K t₀₀ (t / t₀) ^ alphaExponent H K ≠ 0 :=
      (Real.rpow_pos_of_pos hτ _).ne'
    have hτne : tauSelfSimilar H K t₀₀ (t / t₀) ≠ 0 := hτ.ne'
    generalize tauSelfSimilar H K t₀₀ (t / t₀) = τ at hτne hp ⊢
    field_simp [hB₀, ht₀, hτne, hp]
  have hLquo : (L₀₀ * (H / t₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ (gammaExponent H K - 1))) /
      Lcal t = H / (t₀ * tauSelfSimilar H K t₀₀ (t / t₀)) := by
    dsimp [Lcal]
    rw [sub_eq_add_neg, Real.rpow_add hτ, Real.rpow_neg_one]
    have hp : tauSelfSimilar H K t₀₀ (t / t₀) ^ gammaExponent H K ≠ 0 :=
      (Real.rpow_pos_of_pos hτ _).ne'
    have hτne : tauSelfSimilar H K t₀₀ (t / t₀) ≠ 0 := hτ.ne'
    generalize tauSelfSimilar H K t₀₀ (t / t₀) = τ at hτne hp ⊢
    field_simp [hL₀.ne', ht₀, hτne, hp]
  calc
    -(Lcal t / Bcal t) ^ 2 *
        ((B₀₀ * (-K / t₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ (alphaExponent H K - 1))) / Bcal t) *
        f (x / Lcal t) +
      (Lcal t / Bcal t) ^ 2 *
        ((L₀₀ * (H / t₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ (gammaExponent H K - 1))) / Lcal t) *
        (x / Lcal t) * f' + χ_a * w
      = ((L₀₀ / B₀₀) ^ 2 / t₀) * (K * f (x / Lcal t) + H * (x / Lcal t) * f') + χ_a * w := by
          rw [hτ_eq, hBquo, hLquo]
          have hτne : tauSelfSimilar H K t₀₀ (t / t₀) ≠ 0 := hτ.ne'
          generalize tauSelfSimilar H K t₀₀ (t / t₀) = τ at hτne ⊢
          field_simp [ht₀, hτne]
    _ = χ_a * (K * f (x / Lcal t) + H * (x / Lcal t) * f' + w) := by rw [hLBχ]; ring
    _ = 0 := by rw [hode_pt, mul_zero]

/-- Stretched-coordinate PDE bridge: a solution `fhat` of `SatisfiesStretchedODE (K / H) fhat S`
produces a solution of `IsAmbipolarOhmicSol 0 χ_a` via
`B(x, t) = Bcal t * fhat (√H * x / Lcal t)`. -/
theorem stretched_powerLaw_isAmbipolarOhmicSol {χ_a B₀₀ L₀₀ H K t₀₀ : ℝ}
    {fhat : ℝ → ℝ} {S : Set ℝ} {U : Set (ℝ × ℝ)}
    (hχ : χ_a ≠ 0) (hB₀ : B₀₀ ≠ 0) (hL₀ : 0 < L₀₀) (hH : 0 < H) (hHK : H + K ≠ 0)
    (hode : SatisfiesStretchedODE (K / H) fhat S)
    (hU : ∀ x t, (x, t) ∈ U →
      let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
      let τ := tauSelfSimilar H K t₀₀ (t / t₀)
      0 < τ ∧ √H * x / (L₀₀ * τ ^ gammaExponent H K) ∈ S) :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    let Bcal : ℝ → ℝ := fun t ↦ B₀₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ alphaExponent H K
    let Lcal : ℝ → ℝ := fun t ↦ L₀₀ * tauSelfSimilar H K t₀₀ (t / t₀) ^ gammaExponent H K
    IsAmbipolarOhmicSol 0 χ_a
      (selfSimilarField Bcal Lcal (fun ξ ↦ fhat (√H * ξ))) U := by
  have hode_self : SatisfiesSelfSimilarODE K H (fun ξ ↦ fhat (√H * ξ)) {ξ | √H * ξ ∈ S} := by
    simpa [div_mul_cancel₀ K hH.ne'] using satisfiesSelfSimilarODE_of_stretched hH hode
  refine selfSimilar_powerLaw_isAmbipolarOhmicSol hχ hB₀ hL₀ hHK hode_self fun x t hxU ↦ ?_
  obtain ⟨hτ, hmem⟩ := hU x t hxU
  exact ⟨hτ, by simpa [mul_div_assoc] using hmem⟩

/-! ### Piecewise-smooth symmetric boundary-condition integral theorem (Eqs. 40--44) -/

/-- Equivalence between `f^2 f'` having a left limit `L` and `(f^3)'` having left limit `3 * L`
when `f` is eventually differentiable on `𝓝[<] a`. -/
theorem flux_tendsto_iff_deriv_cube_tendsto {f : ℝ → ℝ} {a L : ℝ}
    (hd : ∀ᶠ ξ in 𝓝[<] a, DifferentiableAt ℝ f ξ) :
    Tendsto (fun ξ ↦ f ξ ^ 2 * deriv f ξ) (𝓝[<] a) (𝓝 L) ↔
      Tendsto (deriv (fun ξ ↦ f ξ ^ 3)) (𝓝[<] a) (𝓝 (3 * L)) := by
  have heq : deriv (fun ξ ↦ f ξ ^ 3) =ᶠ[𝓝[<] a] fun ξ ↦ 3 * (f ξ ^ 2 * deriv f ξ) := by
    filter_upwards [hd] with ξ hξ
    have hcomp := (hξ.hasDerivAt.fun_pow 3).congr_deriv (by
      change (3 : ℕ) * f ξ ^ (3 - 1) * deriv f ξ = 3 * (f ξ ^ 2 * deriv f ξ); ring)
    exact hcomp.deriv
  rw [tendsto_congr' heq]
  exact ⟨fun h ↦ by simpa using h.const_mul (3 : ℝ),
    fun h ↦ by simpa using h.const_mul ((3 : ℝ)⁻¹)⟩

private lemma flux_tendsto_zero_iff_deriv_cube_tendsto_zero {f : ℝ → ℝ} {a : ℝ}
    (hd : ∀ᶠ ξ in 𝓝[<] a, DifferentiableAt ℝ f ξ) :
    Tendsto (fun ξ ↦ f ξ ^ 2 * deriv f ξ) (𝓝[<] a) (𝓝 0) ↔
      Tendsto (deriv (fun ξ ↦ f ξ ^ 3)) (𝓝[<] a) (𝓝 0) := by
  simpa using flux_tendsto_iff_deriv_cube_tendsto (L := 0) hd

private lemma selfSimilarODE_primitive_eq {K H : ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hode : SatisfiesSelfSimilarODE K H f (Icc a b)) :
    (f b ^ 2 * deriv f b + H * b * f b) - (f a ^ 2 * deriv f a + H * a * f a) =
      (H - K) * ∫ ξ in a..b, f ξ := by
  let F : ℝ → ℝ := fun ξ ↦ f ξ ^ 2 * deriv f ξ + H * ξ * f ξ
  have hF_der : ∀ ξ ∈ uIcc a b, HasDerivAt F ((H - K) * f ξ) ξ := fun ξ hξ ↦ by
    rw [uIcc_of_le hab] at hξ
    rcases hode ξ hξ with ⟨f', w, hf, hw, hrel⟩
    have hlin : HasDerivAt (fun u ↦ H * u * f u) (H * f ξ + H * ξ * f') ξ :=
      (((hasDerivAt_id ξ).const_mul H).mul hf).congr_deriv (by simp)
    exact (hw.add hlin).congr_deriv (by linarith)
  have hint : IntervalIntegrable (fun ξ ↦ (H - K) * f ξ) volume a b := by
    rw [← uIcc_of_le hab] at hcont
    exact (continuousOn_const.mul hcont).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hF_der hint,
    intervalIntegral.integral_const_mul]

/-- Piecewise-smooth self-similar ODE solution on `[0, 1]` with a finite set `Z ⊆ (0, 1)` of
interior null crossings/singularities: `f` is continuous on `[0, 1]`, satisfies
`K f + H ξ f' + (f^2 f')' = 0` classically on `(0, 1) \ Z`, and has continuous diffusive flux
across `(0, 1)` via a continuous extension `Φ` agreeing with `f^2 f'` on `(0, 1) \ Z`. -/
def SatisfiesPiecewiseSelfSimilarODE (K H : ℝ) (f : ℝ → ℝ) (Z : Finset ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ (Z : Set ℝ) ⊆ Ioo 0 1 ∧
    SatisfiesSelfSimilarODE K H f (Ioo 0 1 \ (Z : Set ℝ)) ∧
    ∃ Φ : ℝ → ℝ, ContinuousOn Φ (Ioo 0 1) ∧
      ∀ ξ ∈ Ioo 0 1 \ (Z : Set ℝ), Φ ξ = f ξ ^ 2 * deriv f ξ

theorem satisfiesPiecewiseSelfSimilarODE_iff (K H : ℝ) (f : ℝ → ℝ) (Z : Finset ℝ) :
    SatisfiesPiecewiseSelfSimilarODE K H f Z ↔
      ContinuousOn f (Icc 0 1) ∧ (Z : Set ℝ) ⊆ Ioo 0 1 ∧
        SatisfiesSelfSimilarODE K H f (Ioo 0 1 \ (Z : Set ℝ)) ∧
        ∃ Φ : ℝ → ℝ, ContinuousOn Φ (Ioo 0 1) ∧
          ∀ ξ ∈ Ioo 0 1 \ (Z : Set ℝ), Φ ξ = f ξ ^ 2 * deriv f ξ := Iff.rfl

/-- Any globally smooth solution of `SatisfiesSelfSimilarODE K H f (Ioo 0 1)` that is continuous
on `[0, 1]` satisfies `SatisfiesPiecewiseSelfSimilarODE K H f ∅`. -/
theorem satisfiesPiecewiseSelfSimilarODE_empty {K H : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 1)) (hode : SatisfiesSelfSimilarODE K H f (Ioo 0 1)) :
    SatisfiesPiecewiseSelfSimilarODE K H f ∅ := by
  refine ⟨hcont, by simp, by simpa using hode,
    ⟨fun ξ ↦ f ξ ^ 2 * deriv f ξ, fun ξ hξ ↦ ?_, fun _ _ ↦ rfl⟩⟩
  rcases hode ξ hξ with ⟨_, _, _, hw, _⟩
  exact hw.continuousAt.continuousWithinAt

private lemma integral_eq_sub_of_hasDerivAt_off_finset {Z : Finset ℝ} {F F' : ℝ → ℝ} :
    ∀ (n : ℕ) {a b : ℝ},
      a ≤ b →
      (Z.filter (fun z ↦ a < z ∧ z < b)).card ≤ n →
      ContinuousOn F (Icc a b) →
      (∀ x ∈ Ioo a b, x ∉ Z → HasDerivAt F (F' x) x) →
      IntervalIntegrable F' volume a b →
      ∫ x in a..b, F' x = F b - F a := by
  intro n
  induction n with
  | zero =>
    intro a b hab hcard hcont hderiv hint
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont ?_ hint
    intro x hx
    exact hderiv x hx (fun hxZ ↦ hcard hxZ hx)
  | succ n ih =>
    intro a b hab hcard hcont hderiv hint
    let Z' := Z.filter (fun z ↦ a < z ∧ z < b)
    by_cases hZ' : Z'.Nonempty
    · let c : ℝ := Z'.min' hZ'
      have hc_mem : c ∈ Z' := Finset.min'_mem Z' hZ'
      have hcb_mem : a < c ∧ c < b := (Finset.mem_filter.mp hc_mem).2
      have hac : a ≤ c := hcb_mem.1.le
      have hcb : c ≤ b := hcb_mem.2.le
      have hleft_empty : (Z.filter (fun z ↦ a < z ∧ z < c)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz hzc
        have hzZ' : z ∈ Z' := Finset.mem_filter.mpr ⟨hz, hzc.1, hzc.2.trans hcb_mem.2⟩
        exact (Finset.min'_le Z' z hzZ').not_gt hzc.2
      have hright_sub : Z.filter (fun z ↦ c < z ∧ z < b) ⊆ Z'.erase c := by
        intro z hz
        rw [Finset.mem_filter] at hz
        refine Finset.mem_erase.mpr ⟨hz.2.1.ne', Finset.mem_filter.mpr
          ⟨hz.1, hcb_mem.1.trans hz.2.1, hz.2.2⟩⟩
      have hright_card : (Z.filter (fun z ↦ c < z ∧ z < b)).card ≤ n := by
        have hle := Finset.card_le_card hright_sub
        rw [Finset.card_erase_of_mem hc_mem] at hle
        have hZ'_pos : 0 < Z'.card := Finset.card_pos.mpr ⟨c, hc_mem⟩
        have hZ'_le : Z'.card ≤ n + 1 := hcard
        omega
      have hint_left : IntervalIntegrable F' volume a c :=
        hint.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hac]; exact Icc_subset_Icc le_rfl hcb)
      have hint_right : IntervalIntegrable F' volume c b :=
        hint.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hcb]; exact Icc_subset_Icc hac le_rfl)
      have hleft := ih hac (by omega) (hcont.mono (Icc_subset_Icc le_rfl hcb))
        (fun x hx hxZ ↦ hderiv x ⟨hx.1, hx.2.trans hcb_mem.2⟩ hxZ) hint_left
      have hright := ih hcb hright_card (hcont.mono (Icc_subset_Icc hac le_rfl))
        (fun x hx hxZ ↦ hderiv x ⟨hcb_mem.1.trans hx.1, hx.2⟩ hxZ) hint_right
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hZ'
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont ?_ hint
      intro x hx
      exact hderiv x hx (fun hxZ ↦ hZ' hxZ hx)

private lemma exists_null_free_margins {Z : Finset ℝ} (hZ : (Z : Set ℝ) ⊆ Ioo 0 1) :
    ∃ l0 r1 : ℝ, 0 < l0 ∧ l0 < 1 ∧ 0 < r1 ∧ r1 < 1 ∧
      (∀ ξ ∈ Ioo 0 l0, ξ ∉ Z) ∧ (∀ ξ ∈ Ioo r1 1, ξ ∉ Z) := by
  by_cases hZ_ne : Z.Nonempty
  · refine ⟨Z.min' hZ_ne, Z.max' hZ_ne, (hZ (Finset.min'_mem Z hZ_ne)).1,
      (hZ (Finset.min'_mem Z hZ_ne)).2, (hZ (Finset.max'_mem Z hZ_ne)).1,
      (hZ (Finset.max'_mem Z hZ_ne)).2, ?_, ?_⟩
    · intro ξ hξ hξZ; exact (Finset.min'_le Z ξ hξZ).not_gt hξ.2
    · intro ξ hξ hξZ; exact (Finset.le_max' Z ξ hξZ).not_gt hξ.1
  · rw [Finset.not_nonempty_iff_eq_empty] at hZ_ne
    subst hZ_ne
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp, by simp⟩

/-- Symmetric boundary-condition integral identity for piecewise-smooth solutions off finite
internal nulls `Z ⊆ (0, 1)`: under `HasDerivAt f 0 0` and `f 1 = 0`, the outer diffusive flux
`f^2 f'` necessarily tends to `(H - K) * ∫_0^1 f` as `ξ → 1⁻` (Eqs. 39--44). -/
theorem symmetric_ode_integral_eq {K H : ℝ} {f : ℝ → ℝ} {Z : Finset ℝ}
    (hode : SatisfiesPiecewiseSelfSimilarODE K H f Z)
    (h0' : HasDerivAt f 0 0) (hf1 : f 1 = 0) :
    Tendsto (fun ξ ↦ f ξ ^ 2 * deriv f ξ) (𝓝[<] 1)
      (𝓝 ((H - K) * ∫ ξ in (0 : ℝ)..1, f ξ)) := by
  rcases (satisfiesPiecewiseSelfSimilarODE_iff K H f Z).mp hode with
    ⟨hcont, hZ, hode_off, Φ, hΦ_cont, hΦ_eq⟩
  obtain ⟨l0, r1, hl0_pos, hl0_lt, hr1_pos, hr1_lt, hl0_free, hr1_free⟩ :=
    exists_null_free_margins hZ
  let F : ℝ → ℝ := fun ξ ↦ Φ ξ + H * ξ * f ξ
  have hF_id : ∀ a b, 0 < a → a ≤ b → b < 1 →
      F b - F a = (H - K) * ∫ ξ in a..b, f ξ := by
    intro a b ha hab hb
    have hsub_oo : Icc a b ⊆ Ioo 0 1 := fun ξ hξ ↦ ⟨ha.trans_le hξ.1, hξ.2.trans_lt hb⟩
    have hsub_cc : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.le hb.le
    have hF_cont : ContinuousOn F (Icc a b) :=
      (hΦ_cont.mono hsub_oo).add
        ((continuousOn_const.mul continuousOn_id).mul (hcont.mono hsub_cc))
    have hF_der : ∀ ξ ∈ Ioo a b, ξ ∉ Z → HasDerivAt F ((H - K) * f ξ) ξ := by
      intro ξ hξ hξZ
      have hξ01 : ξ ∈ Ioo (0 : ℝ) 1 := hsub_oo ⟨hξ.1.le, hξ.2.le⟩
      have hmem : ξ ∈ Ioo (0 : ℝ) 1 \ (Z : Set ℝ) := ⟨hξ01, hξZ⟩
      rcases hode_off ξ hmem with ⟨f', w, hf, hw, hrel⟩
      have hev : Φ =ᶠ[𝓝 ξ] fun u ↦ f u ^ 2 * deriv f u := by
        have hopen : IsOpen (Ioo (0 : ℝ) 1 \ (Z : Set ℝ)) :=
          isOpen_Ioo.sdiff Z.finite_toSet.isClosed
        filter_upwards [hopen.mem_nhds hmem] with u hu
        exact hΦ_eq u hu
      have hΦ_der : HasDerivAt Φ w ξ := hw.congr_of_eventuallyEq hev
      have hlin : HasDerivAt (fun u ↦ H * u * f u) (H * f ξ + H * ξ * f') ξ :=
        (((hasDerivAt_id ξ).const_mul H).mul hf).congr_deriv (by simp)
      exact (hΦ_der.add hlin).congr_deriv (by linarith)
    have hint : IntervalIntegrable (fun ξ ↦ (H - K) * f ξ) volume a b :=
      (continuousOn_const.mul (hcont.mono hsub_cc)).intervalIntegrable_of_Icc hab
    have hftc := integral_eq_sub_of_hasDerivAt_off_finset Z.card hab (Z.card_filter_le _)
      hF_cont hF_der hint
    rw [← hftc, intervalIntegral.integral_const_mul]
  let c : ℝ := l0 / 2
  have hc_pos : 0 < c := by positivity
  have hc_lt_l0 : c < l0 := by dsimp [c]; linarith
  have hc_lt_1 : c < 1 := hc_lt_l0.trans hl0_lt
  have hf_int : IntegrableOn f (Icc 0 1) := hcont.integrableOn_Icc
  have hprim_left : ContinuousOn (fun a ↦ ∫ ξ in a..c, f ξ) (Icc 0 c) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (a := 0) (b := c)
      (uIcc_of_le hc_pos.le ▸ hf_int.mono_set (Icc_subset_Icc le_rfl hc_lt_1.le))
    rwa [uIcc_of_le hc_pos.le] at h
  have hlim_int_left : Tendsto (fun a ↦ ∫ ξ in a..c, f ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ in (0 : ℝ)..c, f ξ)) :=
    (hprim_left 0 (left_mem_Icc.mpr hc_pos.le)).tendsto.mono_left <|
      nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsGT hc_pos) Ioo_subset_Icc_self)
  let G : ℝ → ℝ := fun ξ ↦ f ξ ^ 2 * deriv f ξ
  have hG_left_lim : ∃ L₀, Tendsto G (𝓝[>] 0) (𝓝 L₀) := by
    refine ⟨F c - (H - K) * ∫ ξ in (0 : ℝ)..c, f ξ, ?_⟩
    have heq : G =ᶠ[𝓝[>] 0] fun a ↦
        F c - H * a * f a - (H - K) * ∫ ξ in a..c, f ξ := by
      filter_upwards [Ioo_mem_nhdsGT hc_pos] with a ha
      have ha_l0 : a ∈ Ioo 0 l0 := ⟨ha.1, ha.2.trans hc_lt_l0⟩
      have ha_mem : a ∈ Ioo (0 : ℝ) 1 \ (Z : Set ℝ) :=
        ⟨⟨ha.1, ha.2.trans hc_lt_1⟩, hl0_free a ha_l0⟩
      have h := hF_id a c ha.1 ha.2.le hc_lt_1
      have hΦa : Φ a = G a := hΦ_eq a ha_mem
      dsimp [F, G] at h hΦa ⊢
      linarith
    rw [tendsto_congr' heq]
    have hHa : Tendsto (fun a ↦ H * a * f a) (𝓝[>] 0) (𝓝 (H * 0 * f 0)) :=
      ((tendsto_const_nhds.mul tendsto_id).mul h0'.continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    simpa [mul_zero, zero_mul, sub_zero] using
      (tendsto_const_nhds.sub hHa).sub (tendsto_const_nhds.mul hlim_int_left)
  rcases hG_left_lim with ⟨L₀, hL₀⟩
  have hL₀_zero : L₀ = 0 := by
    have hcube_der : ∀ᶠ x in 𝓝[>] 0,
        HasDerivAt (fun u ↦ f u ^ 3 - f 0 ^ 3) (3 * G x) x := by
      filter_upwards [Ioo_mem_nhdsGT hl0_pos] with x hx
      have hx_mem : x ∈ Ioo (0 : ℝ) 1 \ (Z : Set ℝ) :=
        ⟨⟨hx.1, hx.2.trans hl0_lt⟩, hl0_free x hx⟩
      rcases hode_off x hx_mem with ⟨f', _, hf, _⟩
      refine ((hf.fun_pow 3).sub_const (f 0 ^ 3)).congr_deriv ?_
      have hfx : deriv f x = f' := hf.deriv
      dsimp [G]; rw [hfx]; ring
    have hslope_lhop : Tendsto (fun x ↦ (f x ^ 3 - f 0 ^ 3) / x) (𝓝[>] 0) (𝓝 (3 * L₀)) := by
      refine HasDerivAt.lhopital_zero_nhdsGT hcube_der
        (Eventually.of_forall fun x ↦ hasDerivAt_id x)
        (Eventually.of_forall fun _ ↦ one_ne_zero) ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
        (by simpa using hL₀.const_mul 3)
      have hc0 := (h0'.continuousAt.fun_pow 3).sub_const (f 0 ^ 3)
      dsimp only at hc0
      rw [sub_self] at hc0
      exact hc0.mono_left nhdsWithin_le_nhds
    have hcube0 : HasDerivAt (fun u ↦ f u ^ 3) 0 0 := by simpa using h0'.fun_pow 3
    have hslope_zero : Tendsto (fun x ↦ (f x ^ 3 - f 0 ^ 3) / x) (𝓝[>] 0) (𝓝 0) := by
      have hs := hcube0.tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) fun (_ : ℝ) (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)
      simpa [sub_zero, div_eq_inv_mul] using hs
    linarith [tendsto_nhds_unique hslope_lhop hslope_zero]
  have hF_c_eq : F c = (H - K) * ∫ ξ in (0 : ℝ)..c, f ξ := by
    have ht1 : Tendsto (fun a ↦ F c - F a) (𝓝[>] 0) (𝓝 (F c)) := by
      have hG0 : Tendsto G (𝓝[>] 0) (𝓝 0) := hL₀_zero ▸ hL₀
      have hΦ0 : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
        refine hG0.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hl0_pos] with a ha
        exact (hΦ_eq a ⟨⟨ha.1, ha.2.trans hl0_lt⟩, hl0_free a ha⟩).symm
      have hHa : Tendsto (fun a ↦ H * a * f a) (𝓝[>] 0) (𝓝 0) := by
        simpa using (((tendsto_const_nhds.mul tendsto_id).mul
          h0'.continuousAt.tendsto).mono_left nhdsWithin_le_nhds :
            Tendsto (fun a ↦ H * a * f a) (𝓝[>] 0) (𝓝 (H * 0 * f 0)))
      simpa using tendsto_const_nhds.sub (hΦ0.add hHa)
    have ht2 : Tendsto (fun a ↦ F c - F a) (𝓝[>] 0)
        (𝓝 ((H - K) * ∫ ξ in (0 : ℝ)..c, f ξ)) := by
      refine (tendsto_const_nhds.mul hlim_int_left).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hc_pos] with a ha
      exact (hF_id a c ha.1 ha.2.le hc_lt_1).symm
    exact tendsto_nhds_unique ht1 ht2
  let m : ℝ := max c r1
  have hm_lt : m < 1 := max_lt hc_lt_1 hr1_lt
  have hG_formula : G =ᶠ[𝓝[<] 1] fun b ↦ (H - K) * (∫ ξ in (0 : ℝ)..b, f ξ) - H * b * f b := by
    filter_upwards [Ioo_mem_nhdsLT hm_lt] with b hb
    have hcb : c ≤ b := (le_max_left c r1).trans hb.1.le
    have hbr1 : r1 < b := (le_max_right c r1).trans_lt hb.1
    have hb0 : 0 < b := hc_pos.trans_le hcb
    have hb_mem : b ∈ Ioo (0 : ℝ) 1 \ (Z : Set ℝ) := ⟨⟨hb0, hb.2⟩, hr1_free b ⟨hbr1, hb.2⟩⟩
    have hFb := hF_id c b hc_pos hcb hb.2
    have hadd : (∫ ξ in (0 : ℝ)..c, f ξ) + ∫ ξ in c..b, f ξ = ∫ ξ in (0 : ℝ)..b, f ξ :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (Icc_subset_Icc le_rfl hc_lt_1.le)).intervalIntegrable_of_Icc hc_pos.le)
        ((hcont.mono (Icc_subset_Icc hc_pos.le hb.2.le)).intervalIntegrable_of_Icc hcb)
    have hΦb : Φ b = G b := hΦ_eq b hb_mem
    have hF_b_eq : F b = (H - K) * ∫ ξ in (0 : ℝ)..b, f ξ := by
      have hmul : (H - K) * (∫ ξ in (0 : ℝ)..c, f ξ) + (H - K) * ∫ ξ in c..b, f ξ =
          (H - K) * ∫ ξ in (0 : ℝ)..b, f ξ := by rw [← mul_add, hadd]
      linarith [hF_c_eq, hFb, hmul]
    dsimp [F, G] at hF_b_eq hΦb ⊢
    linarith
  rw [tendsto_congr' hG_formula]
  have hprim_01 : ContinuousOn (fun b ↦ ∫ ξ in (0 : ℝ)..b, f ξ) (Icc 0 1) := by
    rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.continuousOn_primitive_interval
      (by rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])
  have hlim_int : Tendsto (fun b ↦ ∫ ξ in (0 : ℝ)..b, f ξ) (𝓝[<] 1)
      (𝓝 (∫ ξ in (0 : ℝ)..1, f ξ)) :=
    (hprim_01 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left <|
      nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
  have h1c : Tendsto f (𝓝[<] 1) (𝓝 0) := by
    rw [← hf1]
    exact (hcont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left <|
      nhdsWithin_le_of_mem
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
  have hHb : Tendsto (fun b ↦ H * b * f b) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul h1c
  simpa using (tendsto_const_nhds.mul hlim_int).sub hHb

/-- Zero net flux on symmetric solutions normalized by `f 0 = 1, f' 0 = 0, f 1 = 0` (Eqs. 40,
43--44) yields `f^2 f' → 0`, `(f^3)' → 0` as `ξ → 1⁻`, and guarantees at least one interior null
point in `(0, 1)`. -/
theorem symmetric_ode_zero_flux_edge {K H : ℝ} {f : ℝ → ℝ} {Z : Finset ℝ}
    (hode : SatisfiesPiecewiseSelfSimilarODE K H f Z)
    (hf0 : f 0 = 1) (h0' : HasDerivAt f 0 0) (hf1 : f 1 = 0)
    (hint : ∫ ξ in (0 : ℝ)..1, f ξ = 0) :
    Tendsto (fun ξ ↦ f ξ ^ 2 * deriv f ξ) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (deriv (fun ξ ↦ f ξ ^ 3)) (𝓝[<] 1) (𝓝 0) ∧
      ∃ ξ₀ ∈ Ioo (0 : ℝ) 1, f ξ₀ = 0 := by
  have hlim0 : Tendsto (fun ξ ↦ f ξ ^ 2 * deriv f ξ) (𝓝[<] 1) (𝓝 0) := by
    simpa [hint] using symmetric_ode_integral_eq hode h0' hf1
  rcases (satisfiesPiecewiseSelfSimilarODE_iff K H f Z).mp hode with ⟨hcont, hZ, hode_off, _⟩
  obtain ⟨_, r1, _, _, hr1_pos, hr1_lt, _, hr1_free⟩ := exists_null_free_margins hZ
  have hd : ∀ᶠ ξ in 𝓝[<] 1, DifferentiableAt ℝ f ξ := by
    filter_upwards [Ioo_mem_nhdsLT hr1_lt] with ξ hξ
    rcases hode_off ξ ⟨⟨hr1_pos.trans hξ.1, hξ.2⟩, hr1_free ξ hξ⟩ with ⟨_, _, hf, _⟩
    exact hf.differentiableAt
  have hnull : ∃ ξ₀ ∈ Ioo (0 : ℝ) 1, f ξ₀ = 0 := by
    by_contra hno
    have hpos : ∀ ξ ∈ Ioo (0 : ℝ) 1, 0 < f ξ := by
      intro ξ hξ
      rcases lt_trichotomy (f ξ) 0 with hlt | heq | hgt
      · have h0mem : (0 : ℝ) ∈ Icc (f ξ) (f 0) := ⟨hlt.le, by rw [hf0]; norm_num⟩
        obtain ⟨ξ₀, hξ₀, hfξ₀⟩ := intermediate_value_Icc' hξ.1.le
          (hcont.mono (Icc_subset_Icc le_rfl hξ.2.le)) h0mem
        have hξ₀_ne0 : ξ₀ ≠ 0 := fun h0 ↦ by rw [h0, hf0] at hfξ₀; norm_num at hfξ₀
        have hξ₀_neξ : ξ₀ ≠ ξ := fun hq ↦ by rw [hq] at hfξ₀; linarith
        exact False.elim (hno ⟨ξ₀, ⟨lt_of_le_of_ne hξ₀.1 hξ₀_ne0.symm,
          (lt_of_le_of_ne hξ₀.2 hξ₀_neξ).trans hξ.2⟩, hfξ₀⟩)
      · exact False.elim (hno ⟨ξ, hξ, heq⟩)
      · exact hgt
    have hpos_int : 0 < ∫ ξ in (0 : ℝ)..1, f ξ :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (hcont.intervalIntegrable_of_Icc zero_le_one) hpos zero_lt_one
    linarith [hint]
  exact ⟨hlim0, (flux_tendsto_zero_iff_deriv_cube_tendsto_zero hd).mp hlim0, hnull⟩

/-- Nonzero total flux with vanishing outer diffusive flux forces `K = H` (Eq. 42). -/
theorem symmetric_ode_zero_edge_flux_eq {K H : ℝ} {f : ℝ → ℝ} {Z : Finset ℝ}
    (hode : SatisfiesPiecewiseSelfSimilarODE K H f Z)
    (h0' : HasDerivAt f 0 0) (hf1 : f 1 = 0)
    (hlim : Tendsto (fun ξ ↦ f ξ ^ 2 * deriv f ξ) (𝓝[<] 1) (𝓝 0))
    (hint : ∫ ξ in (0 : ℝ)..1, f ξ ≠ 0) : K = H := by
  have heq := tendsto_nhds_unique hlim (symmetric_ode_integral_eq hode h0' hf1)
  rcases mul_eq_zero.mp heq.symm with hHK | h0
  · linarith
  · exact absurd h0 hint

/-- Corollary of `symmetric_ode_zero_edge_flux_eq`: `K / H = 1` when `H ≠ 0`. -/
theorem symmetric_ode_zero_edge_flux_ratio {K H : ℝ} {f : ℝ → ℝ} {Z : Finset ℝ}
    (hH : H ≠ 0) (hode : SatisfiesPiecewiseSelfSimilarODE K H f Z)
    (h0' : HasDerivAt f 0 0) (hf1 : f 1 = 0)
    (hlim : Tendsto (fun ξ ↦ f ξ ^ 2 * deriv f ξ) (𝓝[<] 1) (𝓝 0))
    (hint : ∫ ξ in (0 : ℝ)..1, f ξ ≠ 0) : K / H = 1 := by
  rw [symmetric_ode_zero_edge_flux_eq hode h0' hf1 hlim hint, div_self hH]

/-! ### Lobe magnetic flux scaling law (Section 5.1, lines 1548--1556) -/

/-- Generic lobe flux scaling identity for a positive self-similar factor `τ > 0`. -/
theorem lobeFlux_scaling_of_pos {B₀₀ L₀₀ H K τ ξ₁ ξ₂ : ℝ}
    (hτ : 0 < τ) (hL₀ : 0 < L₀₀) (hH : 0 < H) (hHK : H + K ≠ 0) (f : ℝ → ℝ) :
    let Bcal : ℝ := B₀₀ * τ ^ alphaExponent H K
    let Lcal : ℝ := L₀₀ * τ ^ gammaExponent H K
    let Khat : ℝ := K / H
    ∫ x in (ξ₁ * Lcal)..(ξ₂ * Lcal), Bcal * f (x / Lcal) =
      B₀₀ * L₀₀ * τ ^ ((1 - Khat) / (2 * (1 + Khat))) * ∫ ξ in ξ₁..ξ₂, f ξ := by
  intro Bcal Lcal Khat
  have hLcal : Lcal ≠ 0 := (mul_pos hL₀ (Real.rpow_pos_of_pos hτ _)).ne'
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div f hLcal,
    mul_div_cancel_right₀ _ hLcal, mul_div_cancel_right₀ _ hLcal, smul_eq_mul]
  have hexp : τ ^ alphaExponent H K * τ ^ gammaExponent H K =
      τ ^ ((1 - Khat) / (2 * (1 + Khat))) := by
    rw [← Real.rpow_add hτ, alphaExponent_add_gammaExponent hH.ne' hHK]
  calc
    Bcal * (Lcal * ∫ ξ in ξ₁..ξ₂, f ξ)
      = B₀₀ * L₀₀ * (τ ^ alphaExponent H K * τ ^ gammaExponent H K) *
          ∫ ξ in ξ₁..ξ₂, f ξ := by dsimp [Bcal, Lcal]; ring
    _ = B₀₀ * L₀₀ * τ ^ ((1 - Khat) / (2 * (1 + Khat))) * ∫ ξ in ξ₁..ξ₂, f ξ := by rw [hexp]

/-- Lobe magnetic flux evolution for self-similar solutions:
$\int_{\xi_1 \mathcal{L}(t)}^{\xi_2 \mathcal{L}(t)} B(x, t)\,dx =
B_{00} L_{00} \tau_s(t)^{(1 - \hat{K}) / (2(1 + \hat{K}))} \int_{\xi_1}^{\xi_2} f(\xi)\,d\xi$. -/
theorem selfSimilar_lobeFlux_eq {B₀₀ L₀₀ H K t₀₀ t ξ₁ ξ₂ : ℝ}
    (hτ : 0 < tauSelfSimilar H K t₀₀ t) (hL₀ : 0 < L₀₀) (hH : 0 < H) (hHK : H + K ≠ 0)
    (f : ℝ → ℝ) :
    let τ := tauSelfSimilar H K t₀₀ t
    let Bcal : ℝ → ℝ := fun s ↦ B₀₀ * tauSelfSimilar H K t₀₀ s ^ alphaExponent H K
    let Lcal : ℝ → ℝ := fun s ↦ L₀₀ * tauSelfSimilar H K t₀₀ s ^ gammaExponent H K
    let Khat : ℝ := K / H
    ∫ x in (ξ₁ * L₀₀ * τ ^ gammaExponent H K)..(ξ₂ * L₀₀ * τ ^ gammaExponent H K),
        selfSimilarField Bcal Lcal f x t =
      B₀₀ * L₀₀ * τ ^ ((1 - Khat) / (2 * (1 + Khat))) * ∫ ξ in ξ₁..ξ₂, f ξ := by
  intro τ Bcal Lcal Khat
  simpa [τ, Bcal, Lcal, Khat, selfSimilarField_def, mul_assoc] using
    lobeFlux_scaling_of_pos (B₀₀ := B₀₀) (L₀₀ := L₀₀) (H := H) (K := K) hτ hL₀ hH hHK f
      (ξ₁ := ξ₁) (ξ₂ := ξ₂)

/-- Lobe magnetic flux is constant in time when $\hat{K} = 1$ (ZKBP mode) or when the lobe
profile integral vanishes. -/
theorem selfSimilar_lobeFlux_const {B₀₀ L₀₀ H K t₀₀ t ξ₁ ξ₂ : ℝ}
    (hτ : 0 < tauSelfSimilar H K t₀₀ t) (hL₀ : 0 < L₀₀) (hH : 0 < H) (hHK : H + K ≠ 0)
    (f : ℝ → ℝ) (hconst : K / H = 1 ∨ ∫ ξ in ξ₁..ξ₂, f ξ = 0) :
    let τ := tauSelfSimilar H K t₀₀ t
    let Bcal : ℝ → ℝ := fun s ↦ B₀₀ * tauSelfSimilar H K t₀₀ s ^ alphaExponent H K
    let Lcal : ℝ → ℝ := fun s ↦ L₀₀ * tauSelfSimilar H K t₀₀ s ^ gammaExponent H K
    ∫ x in (ξ₁ * L₀₀ * τ ^ gammaExponent H K)..(ξ₂ * L₀₀ * τ ^ gammaExponent H K),
        selfSimilarField Bcal Lcal f x t =
      B₀₀ * L₀₀ * ∫ ξ in ξ₁..ξ₂, f ξ := by
  intro τ Bcal Lcal
  rw [selfSimilar_lobeFlux_eq hτ hL₀ hH hHK f]
  rcases hconst with hratio | hint
  · rw [hratio]; norm_num
  · rw [hint, mul_zero, mul_zero]

/-- Lobe magnetic flux is strictly decreasing in time when $\hat{K} = K/H > 1$, $H > 0$,
$B_{00} > 0$, $L_{00} > 0$, and $\int_{\xi_1}^{\xi_2} f(\xi)\,d\xi > 0$. -/
theorem selfSimilar_lobeFlux_strictAnti {B₀₀ L₀₀ H K t₀₀ t₁ t₂ ξ₁ ξ₂ : ℝ}
    (hB₀ : 0 < B₀₀) (hL₀ : 0 < L₀₀) (hH : 0 < H) (hKhat : 1 < K / H)
    (hτ₁ : 0 < tauSelfSimilar H K t₀₀ t₁) (hτ₂ : 0 < tauSelfSimilar H K t₀₀ t₂)
    (ht : t₁ < t₂) (f : ℝ → ℝ) (hf_int : 0 < ∫ ξ in ξ₁..ξ₂, f ξ) :
    let Bcal : ℝ → ℝ := fun s ↦ B₀₀ * tauSelfSimilar H K t₀₀ s ^ alphaExponent H K
    let Lcal : ℝ → ℝ := fun s ↦ L₀₀ * tauSelfSimilar H K t₀₀ s ^ gammaExponent H K
    ∫ x in (ξ₁ * L₀₀ * tauSelfSimilar H K t₀₀ t₂ ^ gammaExponent H K)..
          (ξ₂ * L₀₀ * tauSelfSimilar H K t₀₀ t₂ ^ gammaExponent H K),
        selfSimilarField Bcal Lcal f x t₂ <
      ∫ x in (ξ₁ * L₀₀ * tauSelfSimilar H K t₀₀ t₁ ^ gammaExponent H K)..
            (ξ₂ * L₀₀ * tauSelfSimilar H K t₀₀ t₁ ^ gammaExponent H K),
        selfSimilarField Bcal Lcal f x t₁ := by
  intro Bcal Lcal
  have hK_gt_H : H < K := (one_lt_div hH).mp hKhat
  have hHK : H + K ≠ 0 := by linarith
  rw [selfSimilar_lobeFlux_eq hτ₁ hL₀ hH hHK f, selfSimilar_lobeFlux_eq hτ₂ hL₀ hH hHK f]
  have hτ_lt : tauSelfSimilar H K t₀₀ t₁ < tauSelfSimilar H K t₀₀ t₂ := by
    rw [tauSelfSimilar_def, tauSelfSimilar_def]; nlinarith
  have hp_neg : (1 - K / H) / (2 * (1 + K / H)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hrpow_lt : tauSelfSimilar H K t₀₀ t₂ ^ ((1 - K / H) / (2 * (1 + K / H))) <
      tauSelfSimilar H K t₀₀ t₁ ^ ((1 - K / H) / (2 * (1 + K / H))) :=
    Real.rpow_lt_rpow_of_neg hτ₁ hτ_lt hp_neg
  have hpref : 0 < B₀₀ * L₀₀ * ∫ ξ in ξ₁..ξ₂, f ξ := mul_pos (mul_pos hB₀ hL₀) hf_int
  calc
    B₀₀ * L₀₀ * tauSelfSimilar H K t₀₀ t₂ ^ ((1 - K / H) / (2 * (1 + K / H))) *
        ∫ ξ in ξ₁..ξ₂, f ξ
      = (B₀₀ * L₀₀ * ∫ ξ in ξ₁..ξ₂, f ξ) *
          tauSelfSimilar H K t₀₀ t₂ ^ ((1 - K / H) / (2 * (1 + K / H))) := by ring
    _ < (B₀₀ * L₀₀ * ∫ ξ in ξ₁..ξ₂, f ξ) *
          tauSelfSimilar H K t₀₀ t₁ ^ ((1 - K / H) / (2 * (1 + K / H))) :=
        mul_lt_mul_of_pos_left hrpow_lt hpref
    _ = B₀₀ * L₀₀ * tauSelfSimilar H K t₀₀ t₁ ^ ((1 - K / H) / (2 * (1 + K / H))) *
          ∫ ξ in ξ₁..ξ₂, f ξ := by ring

/-! ### Local asymptotics near internal nulls and outer fronts (lines 993--997) -/

/-- Right-sided $x^{1/3}$ local scaling near a zero $\xi_0$:
`fhat u ^ 3 / (u - ξ₀) → -3 * D₀` along `𝓝[>] ξ₀`. -/
theorem internalNull_cube_div_tendsto_nhdsGT {fhat : ℝ → ℝ} {ξ₀ D₀ : ℝ}
    (hc : ContinuousWithinAt fhat (Ici ξ₀) ξ₀)
    (hd : ∀ᶠ u in 𝓝[>] ξ₀, DifferentiableAt ℝ fhat u)
    (hz : fhat ξ₀ = 0)
    (hlim : Tendsto (fun u ↦ fhat u ^ 2 * deriv fhat u) (𝓝[>] ξ₀) (𝓝 (-D₀))) :
    Tendsto (fun u ↦ fhat u ^ 3 / (u - ξ₀)) (𝓝[>] ξ₀) (𝓝 (-3 * D₀)) := by
  refine HasDerivAt.lhopital_zero_nhdsGT
    (f' := fun u ↦ 3 * fhat u ^ 2 * deriv fhat u) ?_
    (Eventually.of_forall fun u ↦ (hasDerivAt_id u).sub_const ξ₀)
    (Eventually.of_forall fun _ ↦ one_ne_zero) ?_ ?_ ?_
  · filter_upwards [hd] with u hu
    exact (hu.hasDerivAt.fun_pow 3).congr_deriv (by
      change (3 : ℕ) * fhat u ^ (3 - 1) * deriv fhat u = 3 * fhat u ^ 2 * deriv fhat u; ring)
  · have hc3 : Tendsto (fun u ↦ fhat u ^ 3) (𝓝[>] ξ₀) (𝓝 (fhat ξ₀ ^ 3)) :=
      ((hc.mono Ioi_subset_Ici_self).tendsto).pow 3
    simpa [hz] using hc3
  · have hsub : Tendsto (fun u : ℝ ↦ u - ξ₀) (𝓝[>] ξ₀) (𝓝 (ξ₀ - ξ₀)) :=
      (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    simpa [sub_self] using hsub
  · simpa [div_one, mul_assoc, mul_neg] using hlim.const_mul (3 : ℝ)

/-- Left-sided $x^{1/3}$ local scaling near a zero $\xi_0$:
`fhat u ^ 3 / (u - ξ₀) → -3 * D₀` along `𝓝[<] ξ₀`. -/
theorem internalNull_cube_div_tendsto_nhdsLT {fhat : ℝ → ℝ} {ξ₀ D₀ : ℝ}
    (hc : ContinuousWithinAt fhat (Iic ξ₀) ξ₀)
    (hd : ∀ᶠ u in 𝓝[<] ξ₀, DifferentiableAt ℝ fhat u)
    (hz : fhat ξ₀ = 0)
    (hlim : Tendsto (fun u ↦ fhat u ^ 2 * deriv fhat u) (𝓝[<] ξ₀) (𝓝 (-D₀))) :
    Tendsto (fun u ↦ fhat u ^ 3 / (u - ξ₀)) (𝓝[<] ξ₀) (𝓝 (-3 * D₀)) := by
  refine HasDerivAt.lhopital_zero_nhdsLT
    (f' := fun u ↦ 3 * fhat u ^ 2 * deriv fhat u) ?_
    (Eventually.of_forall fun u ↦ (hasDerivAt_id u).sub_const ξ₀)
    (Eventually.of_forall fun _ ↦ one_ne_zero) ?_ ?_ ?_
  · filter_upwards [hd] with u hu
    exact (hu.hasDerivAt.fun_pow 3).congr_deriv (by
      change (3 : ℕ) * fhat u ^ (3 - 1) * deriv fhat u = 3 * fhat u ^ 2 * deriv fhat u; ring)
  · have hc3 : Tendsto (fun u ↦ fhat u ^ 3) (𝓝[<] ξ₀) (𝓝 (fhat ξ₀ ^ 3)) :=
      ((hc.mono Iio_subset_Iic_self).tendsto).pow 3
    simpa [hz] using hc3
  · have hsub : Tendsto (fun u : ℝ ↦ u - ξ₀) (𝓝[<] ξ₀) (𝓝 (ξ₀ - ξ₀)) :=
      (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    simpa [sub_self] using hsub
  · simpa [div_one, mul_assoc, mul_neg] using hlim.const_mul (3 : ℝ)

/-- Two-sided $x^{1/3}$ scaling at an internal null $\xi_0$:
`fhat u ^ 3 / (u - ξ₀) → -3 * D₀` along `𝓝[≠] ξ₀` (lines 993--995). -/
theorem internalNull_cube_div_tendsto {fhat : ℝ → ℝ} {ξ₀ D₀ : ℝ}
    (hc : ContinuousAt fhat ξ₀)
    (hd : ∀ᶠ u in 𝓝[≠] ξ₀, DifferentiableAt ℝ fhat u)
    (hz : fhat ξ₀ = 0)
    (hlim : Tendsto (fun u ↦ fhat u ^ 2 * deriv fhat u) (𝓝[≠] ξ₀) (𝓝 (-D₀))) :
    Tendsto (fun u ↦ fhat u ^ 3 / (u - ξ₀)) (𝓝[≠] ξ₀) (𝓝 (-3 * D₀)) := by
  have hlt : 𝓝[<] ξ₀ ≤ 𝓝[≠] ξ₀ := nhdsWithin_mono ξ₀ fun _ hx ↦ ne_of_lt hx
  have hgt : 𝓝[>] ξ₀ ≤ 𝓝[≠] ξ₀ := nhdsWithin_mono ξ₀ fun _ hx ↦ ne_of_gt hx
  rw [← Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
  exact ⟨internalNull_cube_div_tendsto_nhdsLT hc.continuousWithinAt (hd.filter_mono hlt) hz
      (hlim.mono_left hlt),
    internalNull_cube_div_tendsto_nhdsGT hc.continuousWithinAt (hd.filter_mono hgt) hz
      (hlim.mono_left hgt)⟩

/-- General outer-front $|2 H \delta|^{1/2}$ scaling under the little-o integral condition
`Tendsto (fun ξ ↦ (∫ s in ξ..1, f s) / f ξ) (𝓝[<] 1) (𝓝 0)` (lines 995--997). -/
theorem outerFront_sq_div_tendsto_of_integral_ratio {ε K H : ℝ} {f : ℝ → ℝ}
    (hε : 0 < ε) (hH : 0 < H) (hcont : ContinuousOn f (Icc (1 - ε) 1))
    (hode : SatisfiesSelfSimilarODE K H f (Ioo (1 - ε) 1)) (hf1 : f 1 = 0)
    (hfpos : ∀ ξ ∈ Ioo (1 - ε) 1, 0 < f ξ)
    (hedge : Tendsto (fun ξ ↦ f ξ ^ 2 * deriv f ξ) (𝓝[<] 1) (𝓝 0))
    (hsmall : Tendsto (fun ξ ↦ (∫ s in ξ..1, f s) / f ξ) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (fun ξ ↦ f ξ ^ 2 / (2 * H * (1 - ξ))) (𝓝[<] 1) (𝓝 1) := by
  have h1e : 1 - ε < 1 := by linarith
  have hf_int : IntegrableOn f (Icc (1 - ε) 1) := hcont.integrableOn_Icc
  have h1c : Tendsto f (𝓝[<] 1) (𝓝 0) := by
    rw [← hf1]
    exact (hcont 1 (right_mem_Icc.mpr h1e.le)).tendsto.mono_left <|
      nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsLT h1e) Ioo_subset_Icc_self)
  have hflux_eq : ∀ ξ ∈ Ioo (1 - ε) 1,
      f ξ ^ 2 * deriv f ξ + H * ξ * f ξ = (K - H) * ∫ s in ξ..1, f s := fun ξ hξ ↦ by
    have hF_id : ∀ r ∈ Ioo ξ 1,
        (f r ^ 2 * deriv f r + H * r * f r) - (f ξ ^ 2 * deriv f ξ + H * ξ * f ξ) =
          (H - K) * ∫ s in ξ..r, f s := fun r hr ↦
      selfSimilarODE_primitive_eq hr.1.le (hcont.mono (Icc_subset_Icc hξ.1.le hr.2.le))
        (fun s hs ↦ hode s ⟨hξ.1.trans_le hs.1, hs.2.trans_lt hr.2⟩)
    have hprim : ContinuousOn (fun r ↦ ∫ s in ξ..r, f s) (Icc ξ 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval (a := ξ) (b := 1)
        (uIcc_of_le hξ.2.le ▸ hf_int.mono_set (Icc_subset_Icc hξ.1.le le_rfl))
      rwa [uIcc_of_le hξ.2.le] at h
    have hlim_int : Tendsto (fun r ↦ ∫ s in ξ..r, f s) (𝓝[<] 1) (𝓝 (∫ s in ξ..1, f s)) :=
      (hprim 1 (right_mem_Icc.mpr hξ.2.le)).tendsto.mono_left <|
        nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsLT hξ.2) Ioo_subset_Icc_self)
    have hF1 : Tendsto (fun r ↦ (f r ^ 2 * deriv f r + H * r * f r) -
        (f ξ ^ 2 * deriv f ξ + H * ξ * f ξ)) (𝓝[<] 1)
        (𝓝 (-(f ξ ^ 2 * deriv f ξ + H * ξ * f ξ))) := by
      have hHr : Tendsto (fun r ↦ H * r * f r) (𝓝[<] 1) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul h1c
      convert (hedge.add hHr).sub tendsto_const_nhds using 2; ring
    have hF2 : Tendsto (fun r ↦ (f r ^ 2 * deriv f r + H * r * f r) -
        (f ξ ^ 2 * deriv f ξ + H * ξ * f ξ)) (𝓝[<] 1)
        (𝓝 ((H - K) * ∫ s in ξ..1, f s)) := by
      refine (tendsto_const_nhds.mul hlim_int).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hξ.2] with r hr
      exact (hF_id r hr).symm
    linarith [tendsto_nhds_unique hF1 hF2]
  have hderiv_sq : ∀ᶠ ξ in 𝓝[<] 1,
      HasDerivAt (fun u ↦ f u ^ 2) (2 * f ξ * deriv f ξ) ξ := by
    filter_upwards [Ioo_mem_nhdsLT h1e] with ξ hξ
    rcases hode ξ hξ with ⟨f', _, hf, _⟩
    exact (hf.fun_pow 2).congr_deriv (by
      rw [← hf.deriv]; change (2 : ℕ) * f ξ ^ (2 - 1) * deriv f ξ = 2 * f ξ * deriv f ξ; ring)
  have hderiv_sq_lim : Tendsto (fun ξ ↦ 2 * f ξ * deriv f ξ) (𝓝[<] 1) (𝓝 (-2 * H)) := by
    have heq : (fun ξ ↦ 2 * f ξ * deriv f ξ) =ᶠ[𝓝[<] 1]
        fun ξ ↦ -2 * H * ξ + 2 * (K - H) * ((∫ s in ξ..1, f s) / f ξ) := by
      filter_upwards [Ioo_mem_nhdsLT h1e] with ξ hξ
      have hfne : f ξ ≠ 0 := (hfpos ξ hξ).ne'
      have h := hflux_eq ξ hξ
      field_simp [hfne] at h ⊢; linarith
    rw [tendsto_congr' heq]
    have h1 : Tendsto (fun ξ : ℝ ↦ -2 * H * ξ) (𝓝[<] 1) (𝓝 (-2 * H)) := by
      simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun ξ : ℝ ↦ -2 * H * ξ) (𝓝[<] 1) (𝓝 (-2 * H * 1)))
    simpa using h1.add (hsmall.const_mul (2 * (K - H)))
  refine HasDerivAt.lhopital_zero_nhdsLT hderiv_sq
    (Eventually.of_forall fun ξ ↦ by
      simpa using ((hasDerivAt_id ξ).const_sub 1).const_mul (2 * H))
    (Eventually.of_forall fun _ ↦ by linarith)
    (by simpa using h1c.pow 2) ?_ ?_
  · have hd0 : Tendsto (fun ξ : ℝ ↦ 2 * H * (1 - ξ)) (𝓝[<] 1) (𝓝 (2 * H * (1 - 1))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
    simpa [sub_self] using hd0
  · have hdiv : Tendsto (fun ξ ↦ (2 * f ξ * deriv f ξ) / (-2 * H)) (𝓝[<] 1)
        (𝓝 ((-2 * H) / (-2 * H))) := hderiv_sq_lim.div_const (-2 * H)
    have hne : (-2 * H : ℝ) ≠ 0 := by linarith
    rw [div_self hne] at hdiv
    refine hdiv.congr' (Eventually.of_forall fun ξ ↦ ?_)
    ring

/-- Outer-front $|2 H \delta|^{1/2}$ scaling under `AntitoneOn f (Icc (1 - ε) 1)`:
`f ξ ^ 2 / (2 * H * (1 - ξ)) → 1` as `ξ → 1⁻` (lines 995--997). -/
theorem outerFront_sq_div_tendsto {ε K H : ℝ} {f : ℝ → ℝ}
    (hε : 0 < ε) (hH : 0 < H) (hcont : ContinuousOn f (Icc (1 - ε) 1))
    (hanti : AntitoneOn f (Icc (1 - ε) 1))
    (hode : SatisfiesSelfSimilarODE K H f (Ioo (1 - ε) 1)) (hf1 : f 1 = 0)
    (hfpos : ∀ ξ ∈ Ioo (1 - ε) 1, 0 < f ξ)
    (hedge : Tendsto (fun ξ ↦ f ξ ^ 2 * deriv f ξ) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (fun ξ ↦ f ξ ^ 2 / (2 * H * (1 - ξ))) (𝓝[<] 1) (𝓝 1) := by
  refine outerFront_sq_div_tendsto_of_integral_ratio hε hH hcont hode hf1 hfpos hedge ?_
  have h1e : 1 - ε < 1 := by linarith
  have h0_le : ∀ᶠ ξ in 𝓝[<] 1, (0 : ℝ) ≤ (∫ s in ξ..1, f s) / f ξ := by
    filter_upwards [Ioo_mem_nhdsLT h1e] with ξ hξ
    have hf_int_nn : 0 ≤ ∫ s in ξ..1, f s := by
      refine intervalIntegral.integral_nonneg hξ.2.le fun s hs ↦ ?_
      rcases lt_or_eq_of_le hs.2 with hslt | rfl
      · exact (hfpos s ⟨hξ.1.trans_le hs.1, hslt⟩).le
      · rw [hf1]
    exact div_nonneg hf_int_nn (hfpos ξ hξ).le
  have hle_dist : ∀ᶠ ξ in 𝓝[<] 1, (∫ s in ξ..1, f s) / f ξ ≤ 1 - ξ := by
    filter_upwards [Ioo_mem_nhdsLT h1e] with ξ hξ
    have hf_le : ∫ s in ξ..1, f s ≤ ∫ _ in ξ..1, f ξ := by
      refine intervalIntegral.integral_mono_on hξ.2.le
        ((hcont.mono (Icc_subset_Icc hξ.1.le le_rfl)).intervalIntegrable_of_Icc hξ.2.le)
        intervalIntegrable_const fun s hs ↦
          hanti ⟨hξ.1.le, hξ.2.le⟩ ⟨hξ.1.le.trans hs.1, hs.2⟩ hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hf_le
    exact (div_le_iff₀ (hfpos ξ hξ)).mpr hf_le
  have hlim_dist : Tendsto (fun ξ : ℝ ↦ 1 - ξ) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun ξ : ℝ ↦ 1 - ξ) (𝓝[<] 1) (𝓝 (1 - 1 : ℝ)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa [sub_self] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_dist h0_le hle_dist

/-! ### Antisymmetric amplitude normalization and adjustment (lines 1102--1104) -/

/-- Repaired antisymmetric amplitude normalization:
`Bcal t = Real.signedCbrt (-Fd0 * Lcal t / (χ_a * √H))` when
`B(x, t) = Bcal t * fhat (√H * x / Lcal t)` with `fhat^2 dfhat/dy → 1` at `0⁺` and
`F_d(x, t) → Fd0` as `x → 0⁺`. -/
theorem antisymmetric_amplitude_eq {χ_a H Fd0 : ℝ} {Bcal Lcal fhat : ℝ → ℝ} {t : ℝ}
    (hχ : 0 < χ_a) (hH : 0 < H) (hL : 0 < Lcal t)
    (hnorm : Tendsto (fun y ↦ fhat y ^ 2 * deriv fhat y) (𝓝[>] 0) (𝓝 1))
    (hflux : Tendsto
      (fun x ↦ diffusiveFlux 0 χ_a (selfSimilarField Bcal Lcal (fun ξ ↦ fhat (√H * ξ))) x t)
      (𝓝[>] 0) (𝓝 Fd0)) :
    Bcal t = Real.signedCbrt (-Fd0 * Lcal t / (χ_a * √H)) := by
  let c : ℝ := √H
  have hc : 0 < c := Real.sqrt_pos.mpr hH
  have heq : (fun x ↦
      diffusiveFlux 0 χ_a (selfSimilarField Bcal Lcal (fun ξ ↦ fhat (√H * ξ))) x t) =
      fun x ↦ -(χ_a * Bcal t ^ 3 * c / Lcal t) *
        (fhat (c * (x / Lcal t)) ^ 2 * deriv fhat (c * (x / Lcal t))) := by
    ext x
    rw [selfSimilar_diffusiveFlux_eq hL, selfSimilarFluxProfile_def,
      deriv_comp_mul_left hc.ne' fhat (x / Lcal t)]; ring
  have harg : Tendsto (fun x ↦ c * (x / Lcal t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hid : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
      simpa using ((hid.mono_left nhdsWithin_le_nhds).div_const (Lcal t)).const_mul c
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_pos hc (div_pos hx hL)
  have hflux_lim : Tendsto
      (fun x ↦ diffusiveFlux 0 χ_a (selfSimilarField Bcal Lcal (fun ξ ↦ fhat (√H * ξ))) x t)
      (𝓝[>] 0) (𝓝 (-(χ_a * Bcal t ^ 3 * c / Lcal t))) := by
    rw [heq]; simpa using tendsto_const_nhds.mul (hnorm.comp harg)
  have hFd0 : Fd0 = -(χ_a * Bcal t ^ 3 * c / Lcal t) := tendsto_nhds_unique hflux hflux_lim
  have hcube : Bcal t ^ 3 = -Fd0 * Lcal t / (χ_a * c) := by
    rw [hFd0]; field_simp [hχ.ne', hc.ne', hL.ne']
  rw [← Real.signedCbrt_cube (Bcal t), hcube]

/-- Explicit counterexample refuting the amplitude formula
`Real.signedCbrt (-Fd0 * χ_a * L₀₀ / √H)` with `χ_a` in the numerator at `χ_a = 2`, `B₀₀ = 1`,
`L₀₀ = 1`, `H = 2 * √6 / 3` using `fhat y = Real.signedCbrt (3 * y)`. -/
theorem antisymmetric_amplitude_literal_counterexample :
    let χ_a : ℝ := 2
    let B₀₀ : ℝ := 1
    let L₀₀ : ℝ := 1
    let H : ℝ := 2 * √6 / 3
    let fhat : ℝ → ℝ := fun y ↦ Real.signedCbrt (3 * y)
    let Fd0 : ℝ := -χ_a * B₀₀ ^ 3 * √H / L₀₀
    0 < χ_a ∧ 0 < L₀₀ ∧ 0 < H ∧
      Tendsto (fun y ↦ fhat y ^ 2 * deriv fhat y) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto
        (fun x ↦ diffusiveFlux 0 χ_a
          (selfSimilarField (fun _ ↦ B₀₀) (fun _ ↦ L₀₀) (fun ξ ↦ fhat (√H * ξ))) x 0)
        (𝓝[>] 0) (𝓝 Fd0) ∧
      Real.signedCbrt (-Fd0 * χ_a * L₀₀ / √H) = Real.signedCbrt 4 ∧
      Real.signedCbrt (-Fd0 * χ_a * L₀₀ / √H) ≠ B₀₀ := by
  intro χ_a B₀₀ L₀₀ H fhat Fd0
  have hχ : 0 < χ_a := by norm_num [χ_a]
  have hL : 0 < L₀₀ := by norm_num [L₀₀]
  have hH : 0 < H := by positivity
  have hnorm : Tendsto (fun y ↦ fhat y ^ 2 * deriv fhat y) (𝓝[>] 0) (𝓝 1) := by
    have heq : (fun y ↦ fhat y ^ 2 * deriv fhat y) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      have hd : HasDerivAt fhat (3 / (3 * Real.signedCbrt (3 * y) ^ 2)) y :=
        ((Real.hasDerivAt_signedCbrt (by linarith)).comp y
          (by simpa using (hasDerivAt_id y).const_mul (3 : ℝ))).congr_deriv (by ring)
      have hne : Real.signedCbrt (3 * y) ≠ 0 :=
        (Real.signedCbrt_pos_iff.mpr (by linarith)).ne'
      dsimp [fhat]; rw [hd.deriv]; field_simp [hne]
    rw [tendsto_congr' heq]; exact tendsto_const_nhds
  have hflux : Tendsto
      (fun x ↦ diffusiveFlux 0 χ_a
        (selfSimilarField (fun _ ↦ B₀₀) (fun _ ↦ L₀₀) (fun ξ ↦ fhat (√H * ξ))) x 0)
      (𝓝[>] 0) (𝓝 Fd0) := by
    have heq : (fun x ↦ diffusiveFlux 0 χ_a
        (selfSimilarField (fun _ ↦ B₀₀) (fun _ ↦ L₀₀) (fun ξ ↦ fhat (√H * ξ))) x 0) =
        fun x ↦ Fd0 * (fhat (√H * (x / L₀₀)) ^ 2 * deriv fhat (√H * (x / L₀₀))) := by
      ext x
      rw [selfSimilar_diffusiveFlux_eq hL, selfSimilarFluxProfile_def,
        deriv_comp_mul_left (Real.sqrt_pos.mpr hH).ne' fhat (x / L₀₀)]
      dsimp [Fd0]; ring
    have harg : Tendsto (fun x ↦ √H * (x / L₀₀)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hid : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
        simpa using ((hid.mono_left nhdsWithin_le_nhds).div_const L₀₀).const_mul √H
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact mul_pos (Real.sqrt_pos.mpr hH) (div_pos hx hL)
    rw [heq]; simpa using tendsto_const_nhds.mul (hnorm.comp harg)
  have h4 : Real.signedCbrt (-Fd0 * χ_a * L₀₀ / √H) = Real.signedCbrt 4 := by
    have hsqrt : √H ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
    have hcalc : -Fd0 * χ_a * L₀₀ / √H = 4 := by
      dsimp [Fd0, χ_a, B₀₀, L₀₀]; field_simp [hsqrt]; norm_num
    rw [hcalc]
  have hne : Real.signedCbrt (-Fd0 * χ_a * L₀₀ / √H) ≠ B₀₀ := by
    rw [h4]
    have hlt : Real.signedCbrt 1 < Real.signedCbrt 4 :=
      Real.strictMono_signedCbrt (by norm_num)
    rw [Real.signedCbrt_one] at hlt
    exact hlt.ne'.trans_eq (by norm_num [B₀₀])
  exact ⟨hχ, hL, hH, hnorm, hflux, h4, hne⟩

end Papers.arxiv_2604_25013
