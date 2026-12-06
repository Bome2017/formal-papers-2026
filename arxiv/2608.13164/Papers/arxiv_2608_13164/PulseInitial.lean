module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_13164.Defs
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Pulse-Induced Initial Conditions for Fourier and MCV Heat Conduction

This module formalizes Appendix B (`FTinitial`) and the flash-pulse initial-condition derivation of
Subsection III.B (`flashinitcond`) of Mátyás Szücs and Tamás Fülöp, *Exact analytical solution for
the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer
boundary condition* (`arXiv:2608.13164v1`), under standard Lean axioms:

* Pre-pulse vanishing derivatives, temperature excess `tempShift`, pulse dimensionless coordinates
  `pulseDimlessTime` and `pulseTauRatio`, derivative chain rules, and dimensionless energy balance.
* Fourier short-pulse analysis: dimensionless Fourier law, pulse heat PDE, perturbation and power
  series leading-order extraction in `t_p / t_diff`, `fourierPulseTheta`, `fourierPulseFlux`, and
  dimensional change-of-variables formulas.
* MCV short-pulse analysis: integrating-factor identity, eliminated damped-wave PDE, ODE chain to
  `mcvPulseFluxDouble`, integration by parts to `mcvPulseFlux`, moving-upper-limit Leibniz
  derivative with vanishing boundary term, temperature balance, and dimensional formulas.
* Flash Dirac and finite-width short-pulse limits: `heavisideStep`, Dirac evaluation of post-pulse
  temperature and flux, and profile-independent `t_p → 0⁺` vanishing of MCV post-pulse heat flux.

## Main declarations

* `Papers.arxiv_2608_13164.tempShift`, `pulseDimlessTime`, `pulseTauRatio`
* `Papers.arxiv_2608_13164.pulseEnergyBalance_dimless_iff`, `fourierPulse_theta_balance`
* `Papers.arxiv_2608_13164.fourierPulseTheta`, `fourierPulseFlux`, `fourierPulseTheta_iff_ode`
* `Papers.arxiv_2608_13164.mcv_integrating_factor`, `mcvPulse_eliminated_wave_eq`
* `Papers.arxiv_2608_13164.mcvPulseFluxDouble`, `mcvPulseFlux`,
  `mcvPulseFlux_upper_boundary_zero`, `mcvPulseFlux_iff_ode_Ici`
* `Papers.arxiv_2608_13164.heavisideStep`, `flash_pulse_theta_dirac`, `flash_pulse_flux_dirac`,
  `flash_pulse_flux_tendsto_zero`, `mcvPulseFlux_short_pulse_tendsto_zero`

## Source correspondence

* `mcv-dual.tex`, Subsection III.B (`flashinitcond`), eqs. `eq:q_V-flash`, `eq:IC-T-flash`,
  `eq:IC-q-flash` (lines 1470–1508)
* `mcv-dual.tex`, Appendix B (`FTinitial`–`FTinitialMCV`), eqs. `pulseshorterthanFourier`–`HeaB`
  (lines 1932–2285)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13164

open MeasureTheory Filter Set intervalIntegral
open scoped Topology

/-! ### Preparatory shifts and pulse dimensionless scaling -/

/-- Pre-pulse equilibrium (`T(t, x) = T₀` and `q(t, x) = 0` for `t ≤ 0`) implies vanishing time
derivatives for `t < 0` and in the left-hand limit at `t = 0`. -/
theorem prePulse_deriv_eq_zero {T q : ℝ → ℝ → ℝ} {T₀ x : ℝ}
    (hpre : ∀ t ≤ 0, T t x = T₀ ∧ q t x = 0) :
    (∀ t < 0, HasDerivAt (fun s ↦ T s x) 0 t ∧ HasDerivAt (fun s ↦ q s x) 0 t) ∧
      HasDerivWithinAt (fun s ↦ T s x) 0 (Iic 0) 0 ∧
      HasDerivWithinAt (fun s ↦ q s x) 0 (Iic 0) 0 ∧
      Tendsto (fun t ↦ deriv (fun s ↦ T s x) t) (𝓝[<] 0) (𝓝 0) ∧
      Tendsto (fun t ↦ deriv (fun s ↦ q s x) t) (𝓝[<] 0) (𝓝 0) := by
  have hlt : ∀ t < 0, HasDerivAt (fun s ↦ T s x) 0 t ∧ HasDerivAt (fun s ↦ q s x) 0 t := fun t ht ↦
    ⟨(hasDerivAt_const t T₀).congr_of_eventuallyEq <| Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iio 0, Iio_mem_nhds ht, fun s hs ↦ (hpre s hs.le).1⟩,
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iio 0, Iio_mem_nhds ht, fun s hs ↦ (hpre s hs.le).2⟩⟩
  exact ⟨hlt,
    (hasDerivWithinAt_const 0 (Iic 0) T₀).congr (fun s hs ↦ (hpre s hs).1) (hpre 0 le_rfl).1,
    (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr (fun s hs ↦ (hpre s hs).2) (hpre 0 le_rfl).2,
    tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr <|
      Filter.Eventually.of_forall fun t ht ↦ ((hlt t ht).1.deriv).symm),
    tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr <|
      Filter.Eventually.of_forall fun t ht ↦ ((hlt t ht).2.deriv).symm)⟩

/-- Pulse-induced temperature excess `Θ(t, x) = T(t, x) - T₀` relative to baseline `T₀`. -/
@[nolint defsWithUnderscore]
def tempShift (T₀ : ℝ) (T : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := T t x - T₀

theorem tempShift_def (T₀ : ℝ) (T : ℝ → ℝ → ℝ) : tempShift T₀ T = fun t x ↦ T t x - T₀ := by rfl

@[simp] theorem tempShift_apply (T₀ : ℝ) (T : ℝ → ℝ → ℝ) (t x : ℝ) :
    tempShift T₀ T t x = T t x - T₀ := by rfl

/-- Temporal partial derivatives of `tempShift T₀ T` coincide with those of `T`. -/
theorem tempShift_deriv_time (T₀ : ℝ) (T : ℝ → ℝ → ℝ) (t x : ℝ) :
    deriv (fun s ↦ tempShift T₀ T s x) t = deriv (fun s ↦ T s x) t := by
  simp only [tempShift_apply, deriv_sub_const]

/-- Spatial partial derivatives of `tempShift T₀ T` coincide with those of `T`. -/
theorem tempShift_deriv_space (T₀ : ℝ) (T : ℝ → ℝ → ℝ) (t x : ℝ) :
    deriv (fun y ↦ tempShift T₀ T t y) x = deriv (fun y ↦ T t y) x := by
  simp only [tempShift_apply, deriv_sub_const]

/-- Domain-restricted temporal derivatives of `tempShift T₀ T` coincide with those of `T`. -/
theorem tempShift_derivWithin_time {S : Set ℝ} {T₀ t x : ℝ} {T : ℝ → ℝ → ℝ}
    (hU : UniqueDiffWithinAt ℝ S t) (hd : DifferentiableWithinAt ℝ (fun s ↦ T s x) S t) :
    DifferentiableWithinAt ℝ (fun s ↦ tempShift T₀ T s x) S t ∧
      derivWithin (fun s ↦ tempShift T₀ T s x) S t = derivWithin (fun s ↦ T s x) S t :=
  ⟨(hd.hasDerivWithinAt.sub_const T₀).differentiableWithinAt,
    (hd.hasDerivWithinAt.sub_const T₀).derivWithin hU⟩

/-- Domain-restricted spatial derivatives of `tempShift T₀ T` coincide with those of `T`. -/
theorem tempShift_derivWithin_space {S : Set ℝ} {T₀ t x : ℝ} {T : ℝ → ℝ → ℝ}
    (hU : UniqueDiffWithinAt ℝ S x) (hd : DifferentiableWithinAt ℝ (fun y ↦ T t y) S x) :
    DifferentiableWithinAt ℝ (fun y ↦ tempShift T₀ T t y) S x ∧
      derivWithin (fun y ↦ tempShift T₀ T t y) S x = derivWithin (fun y ↦ T t y) S x :=
  ⟨(hd.hasDerivWithinAt.sub_const T₀).differentiableWithinAt,
    (hd.hasDerivWithinAt.sub_const T₀).derivWithin hU⟩

/-- Pulse-scaled dimensionless time `t / t_p` normalized by the pulse duration `t_p`. -/
@[nolint defsWithUnderscore]
noncomputable def pulseDimlessTime (tp t : ℝ) : ℝ := t / tp

theorem pulseDimlessTime_def (tp : ℝ) : pulseDimlessTime tp = fun t ↦ t / tp := by rfl

@[simp] theorem pulseDimlessTime_apply (tp t : ℝ) : pulseDimlessTime tp t = t / tp := by rfl

/-- Ratio `τ / t_p` of the MCV relaxation time `τ` to the pulse duration `t_p`. -/
@[nolint defsWithUnderscore]
noncomputable def pulseTauRatio (τ tp : ℝ) : ℝ := τ / tp

theorem pulseTauRatio_def (τ tp : ℝ) : pulseTauRatio τ tp = τ / tp := by rfl

@[simp] theorem pulseTauRatio_apply (τ tp : ℝ) : pulseTauRatio τ tp = τ / tp := by rfl

/-- Positivity of `pulseTauRatio τ tp` for positive relaxation time and pulse duration. -/
theorem pulseTauRatio_pos {τ tp : ℝ} (hτ : 0 < τ) (htp : 0 < tp) : 0 < pulseTauRatio τ tp :=
  div_pos hτ htp

private theorem differentiableAt_comp_mul_iff (f : ℝ → ℝ) {k z : ℝ} (hk : k ≠ 0) :
    DifferentiableAt ℝ f (z * k) ↔ DifferentiableAt ℝ (fun s ↦ f (s * k)) z := by
  refine ⟨fun hf ↦ hf.comp z ((differentiableAt_id).mul_const k), fun hf ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ f (s * k)
  have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ t / k) (z * k) := (differentiableAt_id).div_const k
  have hf' : DifferentiableAt ℝ g ((z * k) / k) := by
    dsimp [g]; rwa [mul_div_cancel_right₀ z hk]
  exact (hf'.comp (z * k) h1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by dsimp [g]; rw [div_mul_cancel₀ t hk])

private theorem deriv_comp_mul_eq {f : ℝ → ℝ} {k z : ℝ} (hf : DifferentiableAt ℝ f (z * k)) :
    deriv (fun s ↦ f (s * k)) z = deriv f (z * k) * k :=
  (hf.hasDerivAt.comp z (by simpa using (hasDerivAt_id z).mul_const k)).deriv

/-- Temporal chain-rule scaling between dimensional time `t` and pulse-scaled time `t / t_p`. -/
theorem pulse_chain_rule_time {tp t xHat : ℝ} (htp : 0 < tp) (FHat : ℝ → ℝ → ℝ) :
    (DifferentiableAt ℝ (fun t' ↦ FHat (pulseDimlessTime tp t') xHat) t ↔
        DifferentiableAt ℝ (fun s ↦ FHat s xHat) (pulseDimlessTime tp t)) ∧
      (DifferentiableAt ℝ (fun s ↦ FHat s xHat) (pulseDimlessTime tp t) →
        deriv (fun t' ↦ FHat (pulseDimlessTime tp t') xHat) t =
          (1 / tp) * deriv (fun s ↦ FHat s xHat) (pulseDimlessTime tp t)) := by
  have hdiv : HasDerivAt (pulseDimlessTime tp) (1 / tp) t :=
    (show HasDerivAt (fun t' : ℝ ↦ t' / tp) (1 / tp) t by
      simpa [one_div] using (hasDerivAt_id t).div_const tp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t' ↦ pulseDimlessTime_apply tp t')
  refine ⟨⟨fun hd ↦ ?_, fun hd ↦ (hd.hasDerivAt.comp t hdiv).differentiableAt⟩, fun hd ↦ ?_⟩
  · have hm : DifferentiableAt ℝ (fun s : ℝ ↦ s * tp) (pulseDimlessTime tp t) :=
      (differentiableAt_id).mul_const tp
    have hd' : DifferentiableAt ℝ (fun t' ↦ FHat (pulseDimlessTime tp t') xHat)
        (pulseDimlessTime tp t * tp) := by
      simpa [pulseDimlessTime_apply, div_mul_cancel₀ _ htp.ne'] using hd
    exact (hd'.comp (pulseDimlessTime tp t) hm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        simp [pulseDimlessTime_apply, mul_div_cancel_right₀ s htp.ne'])
  · have hcomp : HasDerivAt (fun t' ↦ FHat (pulseDimlessTime tp t') xHat)
        (deriv (fun s ↦ FHat s xHat) (pulseDimlessTime tp t) * (1 / tp)) t :=
      hd.hasDerivAt.comp t hdiv
    rw [hcomp.deriv, mul_comm]

/-- Spatial chain-rule scaling between dimensional position `x` and dimensionless position
`x / X`. -/
theorem pulse_chain_rule_space {X tCheck x : ℝ} (hX : 0 < X) (FHat : ℝ → ℝ → ℝ) :
    (DifferentiableAt ℝ (fun x' ↦ FHat tCheck (dimlessPos X x')) x ↔
        DifferentiableAt ℝ (fun y ↦ FHat tCheck y) (dimlessPos X x)) ∧
      (DifferentiableAt ℝ (fun y ↦ FHat tCheck y) (dimlessPos X x) →
        deriv (fun x' ↦ FHat tCheck (dimlessPos X x')) x =
          (1 / X) * deriv (fun y ↦ FHat tCheck y) (dimlessPos X x)) := by
  have hdiv : HasDerivAt (dimlessPos X) (1 / X) x :=
    (show HasDerivAt (fun x' : ℝ ↦ x' / X) (1 / X) x by
      simpa [one_div] using (hasDerivAt_id x).div_const X).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' ↦ dimlessPos_apply X x')
  refine ⟨⟨fun hd ↦ ?_, fun hd ↦ (hd.hasDerivAt.comp x hdiv).differentiableAt⟩, fun hd ↦ ?_⟩
  · have hm : DifferentiableAt ℝ (fun y : ℝ ↦ y * X) (dimlessPos X x) :=
      (differentiableAt_id).mul_const X
    have hd' : DifferentiableAt ℝ (fun x' ↦ FHat tCheck (dimlessPos X x'))
        (dimlessPos X x * X) := by
      simpa [dimlessPos_apply, div_mul_cancel₀ _ hX.ne'] using hd
    exact (hd'.comp (dimlessPos X x) hm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp [dimlessPos_apply, mul_div_cancel_right₀ y hX.ne'])
  · have hcomp : HasDerivAt (fun x' ↦ FHat tCheck (dimlessPos X x'))
        (deriv (fun y ↦ FHat tCheck y) (dimlessPos X x) * (1 / X)) x :=
      hd.hasDerivAt.comp x hdiv
    rw [hcomp.deriv, mul_comm]

/-- Equivalence between the dimensional volumetric energy balance `ρ c ∂_t T = -∂_x q + q_V` and
its pulse-scaled dimensionless form at `(tCheck * tp, xHat * X)`. -/
theorem pulseEnergyBalance_dimless_iff {ρ c tp X : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (htp : 0 < tp) (hX : 0 < X)
    (T q qV : ℝ → ℝ → ℝ) (tCheck xHat : ℝ) :
    (DifferentiableAt ℝ (fun t ↦ T t (xHat * X)) (tCheck * tp) ∧
      DifferentiableAt ℝ (fun x ↦ q (tCheck * tp) x) (xHat * X) ∧
      ρ * c * deriv (fun t ↦ T t (xHat * X)) (tCheck * tp) =
        -deriv (fun x ↦ q (tCheck * tp) x) (xHat * X) + qV (tCheck * tp) (xHat * X)) ↔
    (DifferentiableAt ℝ (fun s ↦ T (s * tp) (xHat * X)) tCheck ∧
      DifferentiableAt ℝ (fun y ↦ q (tCheck * tp) (y * X)) xHat ∧
      deriv (fun s ↦ T (s * tp) (xHat * X)) tCheck =
        -(tp / X) * (1 / (ρ * c)) * deriv (fun y ↦ q (tCheck * tp) (y * X)) xHat +
          (tp / (ρ * c)) * qV (tCheck * tp) (xHat * X)) := by
  have hρ' := hρ.ne'; have hc' := hc.ne'; have htp' := htp.ne'; have hX' := hX.ne'
  set qv := qV (tCheck * tp) (xHat * X)
  constructor
  · rintro ⟨hdT, hdq, hbal⟩
    refine ⟨(differentiableAt_comp_mul_iff _ htp').mp hdT,
      (differentiableAt_comp_mul_iff _ hX').mp hdq, ?_⟩
    rw [deriv_comp_mul_eq hdT, deriv_comp_mul_eq hdq]
    set dT := deriv (fun t ↦ T t (xHat * X)) (tCheck * tp)
    set dq := deriv (fun x ↦ q (tCheck * tp) x) (xHat * X)
    field_simp; linarith
  · rintro ⟨hdT', hdq', hbal⟩
    have hdT := (differentiableAt_comp_mul_iff (fun t ↦ T t (xHat * X)) htp').mpr hdT'
    have hdq := (differentiableAt_comp_mul_iff (fun x ↦ q (tCheck * tp) x) hX').mpr hdq'
    refine ⟨hdT, hdq, ?_⟩
    rw [deriv_comp_mul_eq hdT, deriv_comp_mul_eq hdq] at hbal
    set dT := deriv (fun t ↦ T t (xHat * X)) (tCheck * tp)
    set dq := deriv (fun x ↦ q (tCheck * tp) x) (xHat * X)
    field_simp at hbal; linarith

/-! ### Fourier short-pulse analysis -/

/-- Equivalence between dimensional Fourier heat conduction `q = -λ ∂_x T` and its dimensionless
spatial form `q = -(λ / X) ∂_{\hat{x}} T`. -/
theorem fourierLaw_dimless_iff {lam X : ℝ} (hX : 0 < X) (T q : ℝ → ℝ → ℝ) (t xHat : ℝ) :
    (DifferentiableAt ℝ (fun x ↦ T t x) (xHat * X) ∧
      q t (xHat * X) = -lam * deriv (fun x ↦ T t x) (xHat * X)) ↔
    (DifferentiableAt ℝ (fun y ↦ T t (y * X)) xHat ∧
      q t (xHat * X) = -(lam / X) * deriv (fun y ↦ T t (y * X)) xHat) := by
  have hX' := hX.ne'
  constructor
  · rintro ⟨hdT, hq⟩
    refine ⟨(differentiableAt_comp_mul_iff _ hX').mp hdT, ?_⟩
    rw [deriv_comp_mul_eq hdT, hq]; field_simp
  · rintro ⟨hdT', hq⟩
    have hdT := (differentiableAt_comp_mul_iff (fun x ↦ T t x) hX').mpr hdT'
    refine ⟨hdT, ?_⟩
    rw [deriv_comp_mul_eq hdT] at hq; rw [hq]; field_simp

/-- Exact pulse-scaled Fourier heat equation for the temperature excess `ΘHat`, expressing the
diffusive prefactor both as `a t_p / X^2` and as `t_p / t_diff`. -/
theorem fourierPulse_theta_balance {ρ c lam tp X : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hlam : 0 < lam) (hX : 0 < X)
    {ΘHat qHat qVHat : ℝ → ℝ → ℝ} {tCheck xHat : ℝ}
    (hd2 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ΘHat tCheck z) y) xHat)
    (hq : ∀ y, qHat tCheck y = -(lam / X) * deriv (fun z ↦ ΘHat tCheck z) y)
    (hbal : deriv (fun s ↦ ΘHat s xHat) tCheck =
      -(tp / X) * (1 / (ρ * c)) * deriv (fun y ↦ qHat tCheck y) xHat +
        (tp / (ρ * c)) * qVHat tCheck xHat) :
    deriv (fun s ↦ ΘHat s xHat) tCheck =
        (thermalDiffusivity ρ c lam * tp / X ^ 2) *
          deriv (fun y ↦ deriv (fun z ↦ ΘHat tCheck z) y) xHat +
          (tp / (ρ * c)) * qVHat tCheck xHat ∧
      deriv (fun s ↦ ΘHat s xHat) tCheck =
        (tp / diffusiveTimeScale ρ c lam X) *
          deriv (fun y ↦ deriv (fun z ↦ ΘHat tCheck z) y) xHat +
          (tp / (ρ * c)) * qVHat tCheck xHat := by
  have hdq : HasDerivAt (fun y ↦ qHat tCheck y)
      (-(lam / X) * deriv (fun y ↦ deriv (fun z ↦ ΘHat tCheck z) y) xHat) xHat :=
    (hd2.hasDerivAt.const_mul (-(lam / X))).congr_of_eventuallyEq (Filter.Eventually.of_forall hq)
  rw [hdq.deriv] at hbal
  have hρ' := hρ.ne'; have hc' := hc.ne'; have hlam' := hlam.ne'; have hX' := hX.ne'
  set d2Θ := deriv (fun y ↦ deriv (fun z ↦ ΘHat tCheck z) y) xHat
  exact ⟨by rw [hbal, thermalDiffusivity_apply]; field_simp,
    by rw [hbal, diffusiveTimeScale_apply, thermalDiffusivity_apply]; field_simp⟩

/-- Perturbation extraction of the leading-order pulse equation as `η = t_p / t_diff → 0⁺` for an
asymptotic expansion `Θ_η = Θ₀ + η R_η` with locally bounded remainder derivative and diffusion
term. -/
theorem fourierPulse_leading_order_of_remainder {Θ R : ℝ → ℝ → ℝ → ℝ} {Θ₀ : ℝ → ℝ → ℝ}
    {D₂ : ℝ → ℝ} {src tCheck xHat M : ℝ}
    (hexp : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ s, Θ η s xHat = Θ₀ s xHat + η * R η s xHat)
    (hd0 : DifferentiableAt ℝ (fun s ↦ Θ₀ s xHat) tCheck)
    (hdR : ∀ᶠ η in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (fun s ↦ R η s xHat) tCheck)
    (hbnd : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      |deriv (fun s ↦ R η s xHat) tCheck| ≤ M ∧ |D₂ η| ≤ M)
    (hpde : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      deriv (fun s ↦ Θ η s xHat) tCheck = η * D₂ η + src) :
    deriv (fun s ↦ Θ₀ s xHat) tCheck = src := by
  have heq : (fun _ : ℝ ↦ deriv (fun s ↦ Θ₀ s xHat) tCheck - src) =ᶠ[𝓝[>] 0]
      fun η : ℝ ↦ η * (D₂ η - deriv (fun s ↦ R η s xHat) tCheck) := by
    filter_upwards [hexp, hdR, hpde] with η hΘ hR hP
    have hdΘ : HasDerivAt (fun s ↦ Θ η s xHat)
        (deriv (fun s ↦ Θ₀ s xHat) tCheck + η * deriv (fun s ↦ R η s xHat) tCheck) tCheck :=
      (hd0.hasDerivAt.add (hR.hasDerivAt.const_mul η)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hΘ)
    rw [hdΘ.deriv] at hP; linarith
  have hzero : Tendsto (fun η : ℝ ↦ η * (D₂ η - deriv (fun s ↦ R η s xHat) tCheck))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun η : ℝ ↦ |η| * (2 * |M|) := by fun_prop
    refine squeeze_zero_norm' ?_
      (by simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hbnd] with η ⟨hbR, hbD⟩
    rw [Real.norm_eq_abs, abs_mul]
    have htri : |D₂ η - deriv (fun s ↦ R η s xHat) tCheck| ≤ 2 * |M| :=
      (abs_sub _ _).trans (by linarith [hbR.trans (le_abs_self M), hbD.trans (le_abs_self M)])
    exact mul_le_mul_of_nonneg_left htri (abs_nonneg η)
  linarith [tendsto_nhds_unique tendsto_const_nhds (hzero.congr' heq.symm)]

private theorem tendsto_powerSeries_nhdsGT_zero {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable fun k ↦ |a k| * r ^ k) :
    Tendsto (fun η : ℝ ↦ ∑' k, η ^ k * a k) (𝓝[>] 0) (𝓝 (a 0)) := by
  have hdom : Tendsto (fun η : ℝ ↦ ∑' k, η ^ k * a k) (𝓝[Ioo 0 r] 0)
      (𝓝 (∑' k : ℕ, if k = 0 then a 0 else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun k ↦ ?_) ?_
    · by_cases hk : k = 0
      · subst hk; simp [tendsto_const_nhds]
      · simp only [hk, ↓reduceIte]
        have hc : Continuous fun η : ℝ ↦ η ^ k := continuous_pow k
        have hp : Tendsto (fun η : ℝ ↦ η ^ k) (𝓝[Ioo 0 r] 0) (𝓝 0) := by
          simpa [zero_pow hk] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        simpa using hp.mul_const (a k)
    · refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun η hη k ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hη.1 k), mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.1.le hη.2.le k) (abs_nonneg _)
  rw [tsum_ite_eq] at hdom
  exact hdom.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hr))

/-- Power-series coefficient extraction in `η = t_p / t_diff`: if `∂_{\check{t}} Θ_η` and `D₂(η)`
admit convergent power series on `(0, r)` satisfying
`∂_{\check{t}} Θ_η = η D₂(η) + (t_p / (ρ c)) q_V`, then the zeroth-order coefficient satisfies
`∂_{\check{t}} Θ₀ = (t_p / (ρ c)) q_V`. -/
theorem fourierPulse_powerSeries_leading_order {Θk : ℕ → ℝ → ℝ → ℝ} {D₂k : ℕ → ℝ}
    {ρ c tp r tCheck xHat : ℝ} {qVHat : ℝ → ℝ → ℝ} (hr : 0 < r)
    (hsum_t : Summable fun k ↦ |deriv (fun s ↦ Θk k s xHat) tCheck| * r ^ k)
    (hsum_x : Summable fun k ↦ |D₂k k| * r ^ k)
    (hpde : ∀ η ∈ Ioo (0 : ℝ) r,
      (∑' k, η ^ k * deriv (fun s ↦ Θk k s xHat) tCheck) =
        η * (∑' k, η ^ k * D₂k k) + (tp / (ρ * c)) * qVHat tCheck xHat) :
    deriv (fun s ↦ Θk 0 s xHat) tCheck = (tp / (ρ * c)) * qVHat tCheck xHat := by
  have htend_b : Tendsto (fun η : ℝ ↦ η * ∑' k, η ^ k * D₂k k) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul
      (tendsto_powerSeries_nhdsGT_zero hr hsum_x)
  have htend_rhs : Tendsto
      (fun η : ℝ ↦ η * (∑' k, η ^ k * D₂k k) + (tp / (ρ * c)) * qVHat tCheck xHat)
      (𝓝[>] 0) (𝓝 ((tp / (ρ * c)) * qVHat tCheck xHat)) := by
    simpa using htend_b.add tendsto_const_nhds
  have heq : (fun η : ℝ ↦ ∑' k, η ^ k * deriv (fun s ↦ Θk k s xHat) tCheck) =ᶠ[𝓝[>] 0]
      fun η : ℝ ↦ η * (∑' k, η ^ k * D₂k k) + (tp / (ρ * c)) * qVHat tCheck xHat := by
    filter_upwards [Ioo_mem_nhdsGT hr] with η hη using hpde η hη
  exact tendsto_nhds_unique (tendsto_powerSeries_nhdsGT_zero hr hsum_t)
    (htend_rhs.congr' heq.symm)

/-- Leading-order pulse temperature excess `Θ₀(tCheck, xHat) = (t_p / (ρ c)) ∫_0^{tCheck} q_V`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierPulseTheta (ρ c tp : ℝ) (qV : ℝ → ℝ → ℝ) (tCheck xHat : ℝ) : ℝ :=
  (tp / (ρ * c)) * ∫ s in (0 : ℝ)..tCheck, qV s xHat

theorem fourierPulseTheta_def (ρ c tp : ℝ) (qV : ℝ → ℝ → ℝ) :
    fourierPulseTheta ρ c tp qV =
      fun tCheck xHat ↦ (tp / (ρ * c)) * ∫ s in (0 : ℝ)..tCheck, qV s xHat := by rfl

@[simp] theorem fourierPulseTheta_apply (ρ c tp : ℝ) (qV : ℝ → ℝ → ℝ) (tCheck xHat : ℝ) :
    fourierPulseTheta ρ c tp qV tCheck xHat =
      (tp / (ρ * c)) * ∫ s in (0 : ℝ)..tCheck, qV s xHat := by rfl

/-- Vanishing of `fourierPulseTheta` at the pulse onset `tCheck = 0`. -/
theorem fourierPulseTheta_zero (ρ c tp : ℝ) (qV : ℝ → ℝ → ℝ) (xHat : ℝ) :
    fourierPulseTheta ρ c tp qV 0 xHat = 0 := by simp [fourierPulseTheta_apply]

/-- Leading-order Fourier heat flux `-(a t_p / X) ∫_0^{tCheck} ∂_{\hat{x}} q_V`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierPulseFlux (ρ c lam X tp : ℝ) (dqVdx : ℝ → ℝ → ℝ)
    (tCheck xHat : ℝ) : ℝ :=
  -(thermalDiffusivity ρ c lam * tp / X) * ∫ s in (0 : ℝ)..tCheck, dqVdx s xHat

theorem fourierPulseFlux_def (ρ c lam X tp : ℝ) (dqVdx : ℝ → ℝ → ℝ) :
    fourierPulseFlux ρ c lam X tp dqVdx = fun tCheck xHat ↦
      -(thermalDiffusivity ρ c lam * tp / X) * ∫ s in (0 : ℝ)..tCheck, dqVdx s xHat := by rfl

@[simp] theorem fourierPulseFlux_apply (ρ c lam X tp : ℝ) (dqVdx : ℝ → ℝ → ℝ) (tCheck xHat : ℝ) :
    fourierPulseFlux ρ c lam X tp dqVdx tCheck xHat =
      -(thermalDiffusivity ρ c lam * tp / X) * ∫ s in (0 : ℝ)..tCheck, dqVdx s xHat := by rfl

/-- Vanishing of `fourierPulseFlux` at the pulse onset `tCheck = 0`. -/
theorem fourierPulseFlux_zero (ρ c lam X tp : ℝ) (dqVdx : ℝ → ℝ → ℝ) (xHat : ℝ) :
    fourierPulseFlux ρ c lam X tp dqVdx 0 xHat = 0 := by simp [fourierPulseFlux_apply]

/-- Time derivative of `fourierPulseTheta` for continuous temporal heating profiles. -/
theorem fourierPulseTheta_hasDerivAt {ρ c tp tCheck xHat : ℝ} {qV : ℝ → ℝ → ℝ}
    (hqV : Continuous fun s ↦ qV s xHat) :
    HasDerivAt (fun s ↦ fourierPulseTheta ρ c tp qV s xHat)
      ((tp / (ρ * c)) * qV tCheck xHat) tCheck :=
  (((hqV.integral_hasStrictDerivAt 0 tCheck).hasDerivAt).const_mul
    (tp / (ρ * c))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (fourierPulseTheta_apply ρ c tp qV s xHat).symm)

/-- Exact initial-value characterization of `fourierPulseTheta` via the Fundamental Theorem of
Calculus. -/
theorem fourierPulseTheta_iff_ode {ρ c tp xHat : ℝ} {qV Θ₀ : ℝ → ℝ → ℝ}
    (hqV : Continuous fun s ↦ qV s xHat) :
    (Differentiable ℝ (fun s ↦ Θ₀ s xHat) ∧ Θ₀ 0 xHat = 0 ∧
      ∀ tCheck, deriv (fun s ↦ Θ₀ s xHat) tCheck = (tp / (ρ * c)) * qV tCheck xHat) ↔
      ∀ tCheck, Θ₀ tCheck xHat = fourierPulseTheta ρ c tp qV tCheck xHat := by
  constructor
  · rintro ⟨hd, h0, hode⟩ tCheck
    have hftc : ∫ s in (0 : ℝ)..tCheck, (tp / (ρ * c)) * qV s xHat =
        Θ₀ tCheck xHat - Θ₀ 0 xHat :=
      integral_eq_sub_of_hasDerivAt (fun s _ ↦ hode s ▸ (hd s).hasDerivAt)
        ((hqV.const_mul (tp / (ρ * c))).intervalIntegrable 0 tCheck)
    rw [h0, sub_zero, intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm.trans (fourierPulseTheta_apply ρ c tp qV tCheck xHat).symm
  · intro heq
    have hd : ∀ tCheck, HasDerivAt (fun s ↦ Θ₀ s xHat)
        ((tp / (ρ * c)) * qV tCheck xHat) tCheck := fun tCheck ↦
      (fourierPulseTheta_hasDerivAt hqV).congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
    exact ⟨fun s ↦ (hd s).differentiableAt, by rw [heq 0, fourierPulseTheta_zero],
      fun s ↦ (hd s).deriv⟩

private theorem hasDerivAt_param_intervalIntegral {F F' : ℝ → ℝ → ℝ} {tCheck x₀ : ℝ}
    (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ s y, HasDerivAt (fun z ↦ F s z) (F' s y) y) :
    HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..tCheck, F s y)
      (∫ s in (0 : ℝ)..tCheck, F' s x₀) x₀ := by
  have h := hasDerivAt_integral_upper_of_continuousOn (F := F) (Ft := F')
    (s := fun _ ↦ tCheck) (A := min 0 tCheck) (B := max 0 tCheck) (δ := 1)
    (a := 0) (t₀ := x₀) (s' := 0) one_pos hF.continuousOn hF'.continuousOn
    (fun s _ y _ ↦ hd s y) ⟨min_le_left _ _, le_max_left _ _⟩
    (Filter.Eventually.of_forall fun _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩)
    (hasDerivAt_const x₀ tCheck)
  simpa using h

/-- Applying the dimensionless Fourier law `-(λ / X) ∂_{\hat{x}}` to `fourierPulseTheta` yields
`fourierPulseFlux`. -/
theorem fourierPulseFlux_eq_neg_fourier_deriv {ρ c lam X tp tCheck xHat : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hX : 0 < X) {qV dqVdx : ℝ → ℝ → ℝ}
    (hqV : Continuous (Function.uncurry qV)) (hdqV : Continuous (Function.uncurry dqVdx))
    (hderiv : ∀ s y, HasDerivAt (fun z ↦ qV s z) (dqVdx s y) y) :
    -(lam / X) * deriv (fun y ↦ fourierPulseTheta ρ c tp qV tCheck y) xHat =
      fourierPulseFlux ρ c lam X tp dqVdx tCheck xHat := by
  have hdint : HasDerivAt (fun y ↦ fourierPulseTheta ρ c tp qV tCheck y)
      ((tp / (ρ * c)) * ∫ s in (0 : ℝ)..tCheck, dqVdx s xHat) xHat :=
    ((hasDerivAt_param_intervalIntegral hqV hdqV hderiv).const_mul
      (tp / (ρ * c))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (fourierPulseTheta_apply ρ c tp qV tCheck y).symm)
  rw [hdint.deriv, fourierPulseFlux_apply, thermalDiffusivity_apply]
  have hρ' := hρ.ne'; have hc' := hc.ne'; have hX' := hX.ne'; field_simp

/-- Change-of-variables rewrite of `fourierPulseTheta` and `fourierPulseFlux` back to dimensional
coordinates `(t, x)`. -/
theorem fourierPulse_dimensional_rewrite {ρ c lam X tp t x : ℝ}
    (htp : 0 < tp) (hX : 0 < X) (qV dqVdx : ℝ → ℝ → ℝ) :
    fourierPulseTheta ρ c tp (fun s y ↦ qV (s * tp) (y * X))
        (pulseDimlessTime tp t) (dimlessPos X x) =
      (1 / (ρ * c)) * (∫ t' in (0 : ℝ)..t, qV t' x) ∧
    fourierPulseFlux ρ c lam X tp (fun s y ↦ X * dqVdx (s * tp) (y * X))
        (pulseDimlessTime tp t) (dimlessPos X x) =
      -thermalDiffusivity ρ c lam * ∫ t' in (0 : ℝ)..t, dqVdx t' x := by
  have htp' := htp.ne'; have hX' := hX.ne'
  have hx : dimlessPos X x * X = x := by simp [dimlessPos_apply, div_mul_cancel₀ _ hX']
  constructor
  · rw [fourierPulseTheta_apply, hx, pulseDimlessTime_apply]
    have hmul := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := t / tp) (c := tp)
      (f := fun t' ↦ qV t' x)
    rw [zero_mul, div_mul_cancel₀ t htp'] at hmul
    calc (tp / (ρ * c)) * (∫ s in (0 : ℝ)..(t / tp), qV (s * tp) x)
        = (1 / (ρ * c)) * (tp * ∫ s in (0 : ℝ)..(t / tp), qV (s * tp) x) := by ring
      _ = (1 / (ρ * c)) * ∫ t' in (0 : ℝ)..t, qV t' x := by rw [hmul]
  · rw [fourierPulseFlux_apply, hx, pulseDimlessTime_apply, intervalIntegral.integral_const_mul]
    have hmul := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := t / tp) (c := tp)
      (f := fun t' ↦ dqVdx t' x)
    rw [zero_mul, div_mul_cancel₀ t htp'] at hmul
    calc -(thermalDiffusivity ρ c lam * tp / X) * (X * ∫ s in (0 : ℝ)..(t / tp), dqVdx (s * tp) x)
        = -thermalDiffusivity ρ c lam * (tp * ∫ s in (0 : ℝ)..(t / tp), dqVdx (s * tp) x) := by
            field_simp
      _ = -thermalDiffusivity ρ c lam * ∫ t' in (0 : ℝ)..t, dqVdx t' x := by rw [hmul]

/-! ### MCV short-pulse analysis -/

private theorem exp_neg_div_mul_exp_div (t τ : ℝ) :
    Real.exp (-t / τ) * Real.exp (t / τ) = 1 := by
  rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

/-- Exponential integrating-factor identity `q + τ q' = τ e^{-t / τ} (e^{t / τ} q)'`. -/
theorem mcv_integrating_factor {q : ℝ → ℝ} {τ t : ℝ} (hτ : τ ≠ 0) (hq : DifferentiableAt ℝ q t) :
    DifferentiableAt ℝ (fun s ↦ Real.exp (s / τ) * q s) t ∧
      q t + τ * deriv q t =
        τ * Real.exp (-t / τ) * deriv (fun s ↦ Real.exp (s / τ) * q s) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (s / τ)) (Real.exp (t / τ) * (1 / τ)) t := by
    simpa [one_div] using ((hasDerivAt_id t).div_const τ).exp
  have hprod : HasDerivAt (fun s ↦ Real.exp (s / τ) * q s)
      (Real.exp (t / τ) * (1 / τ) * q t + Real.exp (t / τ) * deriv q t) t :=
    hexp.mul hq.hasDerivAt
  refine ⟨hprod.differentiableAt, ?_⟩
  rw [hprod.deriv]
  calc q t + τ * deriv q t
      = (Real.exp (-t / τ) * Real.exp (t / τ)) * (q t + τ * deriv q t) := by
          rw [exp_neg_div_mul_exp_div, one_mul]
    _ = τ * Real.exp (-t / τ) *
          (Real.exp (t / τ) * (1 / τ) * q t + Real.exp (t / τ) * deriv q t) := by field_simp

/-- Domain-restricted exponential integrating-factor identity on `Ici 0`. -/
theorem mcv_integrating_factor_within_Ici {q : ℝ → ℝ} {τ t : ℝ} (hτ : τ ≠ 0)
    (ht : t ∈ Ici (0 : ℝ)) (hq : DifferentiableWithinAt ℝ q (Ici 0) t) :
    DifferentiableWithinAt ℝ (fun s ↦ Real.exp (s / τ) * q s) (Ici 0) t ∧
      q t + τ * derivWithin q (Ici 0) t =
        τ * Real.exp (-t / τ) * derivWithin (fun s ↦ Real.exp (s / τ) * q s) (Ici 0) t := by
  have hexp : HasDerivWithinAt (fun s ↦ Real.exp (s / τ))
      (Real.exp (t / τ) * (1 / τ)) (Ici 0) t := by
    simpa [one_div] using (((hasDerivAt_id t).div_const τ).exp).hasDerivWithinAt
  have hprod : HasDerivWithinAt (fun s ↦ Real.exp (s / τ) * q s)
      (Real.exp (t / τ) * (1 / τ) * q t + Real.exp (t / τ) * derivWithin q (Ici 0) t) (Ici 0) t :=
    hexp.mul hq.hasDerivWithinAt
  refine ⟨hprod.differentiableWithinAt, ?_⟩
  rw [hprod.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  calc q t + τ * derivWithin q (Ici 0) t
      = (Real.exp (-t / τ) * Real.exp (t / τ)) * (q t + τ * derivWithin q (Ici 0) t) := by
          rw [exp_neg_div_mul_exp_div, one_mul]
    _ = τ * Real.exp (-t / τ) *
          (Real.exp (t / τ) * (1 / τ) * q t + Real.exp (t / τ) * derivWithin q (Ici 0) t) := by
          field_simp

/-- Equivalence between dimensional MCV heat conduction `q + τ ∂_t q = -λ ∂_x T` and its
pulse-scaled dimensionless form `q + (τ / t_p) ∂_{\check{t}} q = -(λ / X) ∂_{\hat{x}} T`. -/
theorem mcvLaw_pulse_dimless_iff {τ lam tp X : ℝ} (htp : 0 < tp) (hX : 0 < X)
    (T q : ℝ → ℝ → ℝ) (tCheck xHat : ℝ) :
    (DifferentiableAt ℝ (fun t ↦ q t (xHat * X)) (tCheck * tp) ∧
      DifferentiableAt ℝ (fun x ↦ T (tCheck * tp) x) (xHat * X) ∧
      q (tCheck * tp) (xHat * X) + τ * deriv (fun t ↦ q t (xHat * X)) (tCheck * tp) =
        -lam * deriv (fun x ↦ T (tCheck * tp) x) (xHat * X)) ↔
    (DifferentiableAt ℝ (fun s ↦ q (s * tp) (xHat * X)) tCheck ∧
      DifferentiableAt ℝ (fun y ↦ T (tCheck * tp) (y * X)) xHat ∧
      q (tCheck * tp) (xHat * X) +
        pulseTauRatio τ tp * deriv (fun s ↦ q (s * tp) (xHat * X)) tCheck =
        -(lam / X) * deriv (fun y ↦ T (tCheck * tp) (y * X)) xHat) := by
  have htp' := htp.ne'; have hX' := hX.ne'
  set qv := q (tCheck * tp) (xHat * X)
  constructor
  · rintro ⟨hdq, hdT, hmcv⟩
    refine ⟨(differentiableAt_comp_mul_iff _ htp').mp hdq,
      (differentiableAt_comp_mul_iff _ hX').mp hdT, ?_⟩
    rw [deriv_comp_mul_eq hdq, deriv_comp_mul_eq hdT, pulseTauRatio_apply]
    set dq := deriv (fun t ↦ q t (xHat * X)) (tCheck * tp)
    set dT := deriv (fun x ↦ T (tCheck * tp) x) (xHat * X)
    field_simp; linarith
  · rintro ⟨hdq', hdT', hmcv⟩
    have hdq := (differentiableAt_comp_mul_iff (fun t ↦ q t (xHat * X)) htp').mpr hdq'
    have hdT := (differentiableAt_comp_mul_iff (fun x ↦ T (tCheck * tp) x) hX').mpr hdT'
    refine ⟨hdq, hdT, ?_⟩
    rw [deriv_comp_mul_eq hdq, deriv_comp_mul_eq hdT, pulseTauRatio_apply] at hmcv
    set dq := deriv (fun t ↦ q t (xHat * X)) (tCheck * tp)
    set dT := deriv (fun x ↦ T (tCheck * tp) x) (xHat * X)
    field_simp at hmcv; linarith

/-- Elimination of temperature from the pulse-scaled MCV constitutive law and energy balance under
commuting mixed partial derivatives of `THat`, yielding the damped-wave PDE for `qHat`. -/
theorem mcvPulse_eliminated_wave_eq {ρ c τ lam tp X : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hlam : 0 < lam) (hX : 0 < X)
    {THat qHat qVHat : ℝ → ℝ → ℝ} {tCheck xHat : ℝ}
    (hdTx_t : DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ THat s y) xHat) tCheck)
    (hd2q : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ qHat tCheck z) y) xHat)
    (hdqV : DifferentiableAt ℝ (fun y ↦ qVHat tCheck y) xHat)
    (hmcv : ∀ s, qHat s xHat + pulseTauRatio τ tp * deriv (fun r ↦ qHat r xHat) s =
      -(lam / X) * deriv (fun y ↦ THat s y) xHat)
    (hbal : ∀ y, deriv (fun s ↦ THat s y) tCheck =
      -(tp / X) * (1 / (ρ * c)) * deriv (fun z ↦ qHat tCheck z) y +
        (tp / (ρ * c)) * qVHat tCheck y)
    (hcomm : deriv (fun s ↦ deriv (fun y ↦ THat s y) xHat) tCheck =
      deriv (fun y ↦ deriv (fun s ↦ THat s y) tCheck) xHat) :
    deriv (fun s ↦ qHat s xHat + pulseTauRatio τ tp * deriv (fun r ↦ qHat r xHat) s) tCheck =
      (tp / diffusiveTimeScale ρ c lam X) *
        deriv (fun y ↦ deriv (fun z ↦ qHat tCheck z) y) xHat -
        (thermalDiffusivity ρ c lam * tp / X) * deriv (fun y ↦ qVHat tCheck y) xHat := by
  have hdlhs : HasDerivAt
      (fun s ↦ qHat s xHat + pulseTauRatio τ tp * deriv (fun r ↦ qHat r xHat) s)
      (-(lam / X) * deriv (fun s ↦ deriv (fun y ↦ THat s y) xHat) tCheck) tCheck :=
    (hdTx_t.hasDerivAt.const_mul (-(lam / X))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hmcv)
  have hdrhs : HasDerivAt (fun y ↦ deriv (fun s ↦ THat s y) tCheck)
      (-(tp / X) * (1 / (ρ * c)) * deriv (fun y ↦ deriv (fun z ↦ qHat tCheck z) y) xHat +
        (tp / (ρ * c)) * deriv (fun y ↦ qVHat tCheck y) xHat) xHat :=
    ((hd2q.hasDerivAt.const_mul (-(tp / X) * (1 / (ρ * c)))).add
      (hdqV.hasDerivAt.const_mul (tp / (ρ * c)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hbal)
  rw [hdlhs.deriv, hcomm, hdrhs.deriv, diffusiveTimeScale_apply, thermalDiffusivity_apply]
  have hρ' := hρ.ne'; have hc' := hc.ne'; have hlam' := hlam.ne'; have hX' := hX.ne'
  field_simp; ring

private theorem mixed_deriv_commute_of_contDiff {F : ℝ → ℝ → ℝ} {t₀ x₀ : ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) :
    DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ F s y) x₀) t₀ ∧
      deriv (fun s ↦ deriv (fun y ↦ F s y) x₀) t₀ =
        deriv (fun y ↦ deriv (fun s ↦ F s y) t₀) x₀ := by
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry F) (t₀, x₀) :=
    (hF.contDiffAt (x := (t₀, x₀))).isSymmSndFDerivAt (by simp)
  have hd_all : Differentiable ℝ (Function.uncurry F) := hF.differentiable (by simp)
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry F)) (t₀, x₀) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (t₀, x₀)
  have hslice_y : ∀ s, deriv (fun z ↦ F s z) x₀ = fderiv ℝ (Function.uncurry F) (s, x₀) (0, 1) :=
    fun s ↦ by
      have hp : HasDerivAt (fun z : ℝ ↦ (s, z)) (0, 1) x₀ :=
        (hasDerivAt_const x₀ s).prodMk (hasDerivAt_id x₀)
      simpa [Function.comp_def] using ((hd_all (s, x₀)).hasFDerivAt.comp_hasDerivAt x₀ hp).deriv
  have hslice_s : ∀ y, deriv (fun r ↦ F r y) t₀ = fderiv ℝ (Function.uncurry F) (t₀, y) (1, 0) :=
    fun y ↦ by
      have hp : HasDerivAt (fun r : ℝ ↦ (r, y)) (1, 0) t₀ :=
        (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ y)
      simpa [Function.comp_def] using ((hd_all (t₀, y)).hasFDerivAt.comp_hasDerivAt t₀ hp).deriv
  have hp1 : HasDerivAt (fun s : ℝ ↦ (s, x₀)) (1, 0) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
  have hp2 : HasDerivAt (fun y : ℝ ↦ (t₀, y)) (0, 1) x₀ :=
    (hasDerivAt_const x₀ t₀).prodMk (hasDerivAt_id x₀)
  have hd1 := (((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt t₀
    (hdf_diff.hasFDerivAt.comp_hasDerivAt t₀ hp1))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hslice_y)
  have hd2 := (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasDerivAt x₀
    (hdf_diff.hasFDerivAt.comp_hasDerivAt x₀ hp2))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hslice_s)
  refine ⟨hd1.differentiableAt, ?_⟩
  rw [hd1.deriv, hd2.deriv]
  simp only [ContinuousLinearMap.apply_apply]
  exact hsymm.eq (1, 0) (0, 1)

/-- Eliminated pulse-scaled MCV damped-wave equation for `C^2` temperature fields `THat`,
discharging mixed-partial symmetry via Schwarz's theorem. -/
theorem mcvPulse_eliminated_wave_eq_of_contDiff {ρ c τ lam tp X : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hlam : 0 < lam) (hX : 0 < X)
    {THat qHat qVHat : ℝ → ℝ → ℝ} {tCheck xHat : ℝ}
    (hTHat : ContDiff ℝ 2 (Function.uncurry THat))
    (hd2q : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ qHat tCheck z) y) xHat)
    (hdqV : DifferentiableAt ℝ (fun y ↦ qVHat tCheck y) xHat)
    (hmcv : ∀ s, qHat s xHat + pulseTauRatio τ tp * deriv (fun r ↦ qHat r xHat) s =
      -(lam / X) * deriv (fun y ↦ THat s y) xHat)
    (hbal : ∀ y, deriv (fun s ↦ THat s y) tCheck =
      -(tp / X) * (1 / (ρ * c)) * deriv (fun z ↦ qHat tCheck z) y +
        (tp / (ρ * c)) * qVHat tCheck y) :
    deriv (fun s ↦ qHat s xHat + pulseTauRatio τ tp * deriv (fun r ↦ qHat r xHat) s) tCheck =
      (tp / diffusiveTimeScale ρ c lam X) *
        deriv (fun y ↦ deriv (fun z ↦ qHat tCheck z) y) xHat -
        (thermalDiffusivity ρ c lam * tp / X) * deriv (fun y ↦ qVHat tCheck y) xHat := by
  obtain ⟨hdTx_t, hcomm⟩ := mixed_deriv_commute_of_contDiff (t₀ := tCheck) (x₀ := xHat) hTHat
  exact mcvPulse_eliminated_wave_eq hρ hc hlam hX hdTx_t hd2q hdqV hmcv hbal hcomm

/-- Double-integral representation of the leading-order MCV heat flux during a short pulse. -/
@[nolint defsWithUnderscore]
noncomputable def mcvPulseFluxDouble (a tp τCheck X : ℝ) (dqVdx : ℝ → ℝ → ℝ)
    (tCheck xHat : ℝ) : ℝ :=
  -(a * tp / (τCheck * X)) * ∫ u in (0 : ℝ)..tCheck,
    Real.exp ((u - tCheck) / τCheck) * ∫ s in (0 : ℝ)..u, dqVdx s xHat

theorem mcvPulseFluxDouble_def (a tp τCheck X : ℝ) (dqVdx : ℝ → ℝ → ℝ) :
    mcvPulseFluxDouble a tp τCheck X dqVdx = fun tCheck xHat ↦
      -(a * tp / (τCheck * X)) * ∫ u in (0 : ℝ)..tCheck,
        Real.exp ((u - tCheck) / τCheck) * ∫ s in (0 : ℝ)..u, dqVdx s xHat := by rfl

@[simp] theorem mcvPulseFluxDouble_apply (a tp τCheck X : ℝ) (dqVdx : ℝ → ℝ → ℝ) (tCheck xHat : ℝ) :
    mcvPulseFluxDouble a tp τCheck X dqVdx tCheck xHat =
      -(a * tp / (τCheck * X)) * ∫ u in (0 : ℝ)..tCheck,
        Real.exp ((u - tCheck) / τCheck) * ∫ s in (0 : ℝ)..u, dqVdx s xHat := by rfl

/-- Vanishing of `mcvPulseFluxDouble` at the pulse onset `tCheck = 0`. -/
theorem mcvPulseFluxDouble_zero (a tp τCheck X : ℝ) (dqVdx : ℝ → ℝ → ℝ) (xHat : ℝ) :
    mcvPulseFluxDouble a tp τCheck X dqVdx 0 xHat = 0 := by simp [mcvPulseFluxDouble_apply]

/-- Single-integral representation of the leading-order MCV heat flux during a short pulse:
`(a t_p / X) ∫_0^{tCheck} (e^{(s - tCheck) / τCheck} - 1) (∂_{\hat{x}} q_V)(s, xHat) ds`. -/
@[nolint defsWithUnderscore]
noncomputable def mcvPulseFlux (a tp τCheck X : ℝ) (dqVdx : ℝ → ℝ → ℝ)
    (tCheck xHat : ℝ) : ℝ :=
  (a * tp / X) * ∫ s in (0 : ℝ)..tCheck,
    (Real.exp ((s - tCheck) / τCheck) - 1) * dqVdx s xHat

theorem mcvPulseFlux_def (a tp τCheck X : ℝ) (dqVdx : ℝ → ℝ → ℝ) :
    mcvPulseFlux a tp τCheck X dqVdx = fun tCheck xHat ↦
      (a * tp / X) * ∫ s in (0 : ℝ)..tCheck,
        (Real.exp ((s - tCheck) / τCheck) - 1) * dqVdx s xHat := by rfl

@[simp] theorem mcvPulseFlux_apply (a tp τCheck X : ℝ) (dqVdx : ℝ → ℝ → ℝ) (tCheck xHat : ℝ) :
    mcvPulseFlux a tp τCheck X dqVdx tCheck xHat =
      (a * tp / X) * ∫ s in (0 : ℝ)..tCheck,
        (Real.exp ((s - tCheck) / τCheck) - 1) * dqVdx s xHat := by rfl

/-- Vanishing of `mcvPulseFlux` at the pulse onset `tCheck = 0`. -/
theorem mcvPulseFlux_zero (a tp τCheck X : ℝ) (dqVdx : ℝ → ℝ → ℝ) (xHat : ℝ) :
    mcvPulseFlux a tp τCheck X dqVdx 0 xHat = 0 := by simp [mcvPulseFlux_apply]

/-- Integration-by-parts identity on `[0, tCheck]` in the form
`∫_0^{tCheck} f' g = f(tCheck) g(tCheck) - f(0) g(0) - ∫_0^{tCheck} f g'`. -/
theorem pulse_integration_by_parts {f f' g g' : ℝ → ℝ} {tCheck : ℝ}
    (hf : ∀ u ∈ uIcc 0 tCheck, HasDerivAt f (f' u) u)
    (hg : ∀ u ∈ uIcc 0 tCheck, HasDerivAt g (g' u) u)
    (hf' : IntervalIntegrable f' volume 0 tCheck)
    (hg' : IntervalIntegrable g' volume 0 tCheck) :
    (∫ u in (0 : ℝ)..tCheck, f' u * g u) =
      f tCheck * g tCheck - f 0 * g 0 - ∫ u in (0 : ℝ)..tCheck, f u * g' u := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg hf hg' hf'
  have h1 : (∫ u in (0 : ℝ)..tCheck, f' u * g u) = ∫ u in (0 : ℝ)..tCheck, g u * f' u :=
    intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
  have h2 : (∫ u in (0 : ℝ)..tCheck, g' u * f u) = ∫ u in (0 : ℝ)..tCheck, f u * g' u :=
    intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
  rw [h1, hibp, h2]; ring

/-- Reduction of the double integral `mcvPulseFluxDouble` to the single integral `mcvPulseFlux`
via integration by parts. -/
theorem mcvPulseFluxDouble_eq_mcvPulseFlux {a tp τCheck X tCheck xHat : ℝ} (hτ : τCheck ≠ 0)
    {dqVdx : ℝ → ℝ → ℝ} (hdqV : Continuous fun s ↦ dqVdx s xHat) :
    mcvPulseFluxDouble a tp τCheck X dqVdx tCheck xHat =
      mcvPulseFlux a tp τCheck X dqVdx tCheck xHat := by
  set f : ℝ → ℝ := fun u ↦ τCheck * Real.exp ((u - tCheck) / τCheck)
  set f' : ℝ → ℝ := fun u ↦ Real.exp ((u - tCheck) / τCheck)
  set g : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, dqVdx s xHat
  have hf : ∀ u ∈ uIcc 0 tCheck, HasDerivAt f (f' u) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun r ↦ (r - tCheck) / τCheck) (1 / τCheck) u := by
      simpa [one_div] using ((hasDerivAt_id u).sub_const tCheck).div_const τCheck
    exact (hlin.exp.const_mul τCheck).congr_deriv (by simp only [f']; field_simp)
  have hg : ∀ u ∈ uIcc 0 tCheck, HasDerivAt g (dqVdx u xHat) u :=
    fun u _ ↦ (hdqV.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hf'_cont : Continuous f' := by change Continuous fun u ↦ Real.exp _; fun_prop
  have hg' : IntervalIntegrable (fun s ↦ dqVdx s xHat) volume 0 tCheck :=
    hdqV.intervalIntegrable 0 tCheck
  have hibp := pulse_integration_by_parts hf hg (hf'_cont.intervalIntegrable 0 tCheck) hg'
  have hg0 : g 0 = 0 := by simp [g]
  have hft : f tCheck = τCheck := by simp [f]
  rw [mcvPulseFluxDouble_apply, hibp, hg0, mul_zero, sub_zero, hft]
  have hf_pull : (∫ s in (0 : ℝ)..tCheck, f s * dqVdx s xHat) =
      τCheck * ∫ s in (0 : ℝ)..tCheck, Real.exp ((s - tCheck) / τCheck) * dqVdx s xHat := by
    simp only [f, mul_assoc, intervalIntegral.integral_const_mul]
  have hdiff : (∫ s in (0 : ℝ)..tCheck, (Real.exp ((s - tCheck) / τCheck) - 1) * dqVdx s xHat) =
      (∫ s in (0 : ℝ)..tCheck, Real.exp ((s - tCheck) / τCheck) * dqVdx s xHat) - g tCheck := by
    simp only [sub_mul, one_mul, g]
    exact intervalIntegral.integral_sub ((hf'_cont.mul hdqV).intervalIntegrable 0 tCheck) hg'
  rw [mcvPulseFlux_apply, hf_pull, hdiff]; field_simp; ring

/-- Vanishing of the upper-limit integrand `(e^{(tCheck - tCheck) / τCheck} - 1) ∂_{\hat{x}} q_V`
when differentiating `mcvPulseFlux` with respect to its upper integration limit `tCheck`. -/
theorem mcvPulseFlux_upper_boundary_zero (τCheck tCheck xHat : ℝ) (dqVdx : ℝ → ℝ → ℝ) :
    (Real.exp ((tCheck - tCheck) / τCheck) - 1) * dqVdx tCheck xHat = 0 := by simp

/-- Direct moving-upper-limit Leibniz differentiation of `mcvPulseFlux` with respect to `tCheck`,
explicitly exhibiting the vanishing upper-limit boundary contribution alongside the interior
exponential integral. -/
theorem mcvPulseFlux_hasDerivAt {a tp τCheck X tCheck xHat : ℝ} (hτ : τCheck ≠ 0)
    {dqVdx : ℝ → ℝ → ℝ} (hdqV : Continuous fun s ↦ dqVdx s xHat) :
    HasDerivAt (fun t ↦ mcvPulseFlux a tp τCheck X dqVdx t xHat)
      ((a * tp / X) *
        (((Real.exp ((tCheck - tCheck) / τCheck) - 1) * dqVdx tCheck xHat) * 1 +
          ∫ s in (0 : ℝ)..tCheck,
            -(1 / τCheck) * Real.exp ((s - tCheck) / τCheck) * dqVdx s xHat)) tCheck ∧
    HasDerivAt (fun t ↦ mcvPulseFlux a tp τCheck X dqVdx t xHat)
      (-(a * tp / (τCheck * X)) * ∫ s in (0 : ℝ)..tCheck,
        Real.exp ((s - tCheck) / τCheck) * dqVdx s xHat) tCheck := by
  set F : ℝ → ℝ → ℝ := fun s t ↦ (Real.exp ((s - t) / τCheck) - 1) * dqVdx s xHat
  set Ft : ℝ → ℝ → ℝ := fun s t ↦ -(1 / τCheck) * Real.exp ((s - t) / τCheck) * dqVdx s xHat
  set A : ℝ := min 0 (tCheck - 1); set B : ℝ := max 0 (tCheck + 1)
  have hmem : ∀ᶠ t in 𝓝 tCheck, t ∈ Icc A B :=
    Icc_mem_nhds (lt_of_le_of_lt (min_le_right 0 (tCheck - 1)) (by linarith))
      (lt_of_lt_of_le (by linarith) (le_max_right 0 (tCheck + 1)))
  have hF_cont : Continuous (Function.uncurry F) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp ((p.1 - p.2) / τCheck) - 1).mul
      (hdqV.comp continuous_fst)
  have hFt_cont : Continuous (Function.uncurry Ft) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      -(1 / τCheck) * Real.exp ((p.1 - p.2) / τCheck)).mul (hdqV.comp continuous_fst)
  have hderiv : ∀ s ∈ Icc A B, ∀ t ∈ Icc (tCheck - 1) (tCheck + 1),
      HasDerivAt (fun r ↦ F s r) (Ft s t) t := fun s _ t _ ↦ by
    have hsub : HasDerivAt (fun r ↦ s - r) (0 - 1) t :=
      (hasDerivAt_const t s).sub (hasDerivAt_id t)
    exact (((hsub.div_const τCheck).exp.sub_const 1).mul_const
      (dqVdx s xHat)).congr_deriv (by simp only [Ft]; ring)
  have hleib : HasDerivAt (fun t ↦ mcvPulseFlux a tp τCheck X dqVdx t xHat)
      ((a * tp / X) * (F tCheck tCheck * 1 + ∫ s in (0 : ℝ)..tCheck, Ft s tCheck)) tCheck :=
    ((hasDerivAt_integral_upper_of_continuousOn one_pos hF_cont.continuousOn hFt_cont.continuousOn
      hderiv ⟨min_le_left _ _, le_max_left _ _⟩ hmem
      (hasDerivAt_id tCheck)).const_mul (a * tp / X)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (mcvPulseFlux_apply a tp τCheck X dqVdx t xHat).symm)
  refine ⟨hleib, hleib.congr_deriv ?_⟩
  have hF0 : F tCheck tCheck = 0 := by simp [F]
  rw [hF0, zero_mul, zero_add]
  simp only [Ft, mul_assoc, intervalIntegral.integral_const_mul]; field_simp

/-- Explicit formula for the pulse-time derivative of `mcvPulseFlux`. -/
theorem mcvPulseFlux_deriv {a tp τCheck X tCheck xHat : ℝ} (hτ : τCheck ≠ 0)
    {dqVdx : ℝ → ℝ → ℝ} (hdqV : Continuous fun s ↦ dqVdx s xHat) :
    deriv (fun t ↦ mcvPulseFlux a tp τCheck X dqVdx t xHat) tCheck =
      -(a * tp / (τCheck * X)) * ∫ s in (0 : ℝ)..tCheck,
        Real.exp ((s - tCheck) / τCheck) * dqVdx s xHat :=
  (mcvPulseFlux_hasDerivAt hτ hdqV).2.deriv

/-- First-integral relation
`(q + τCheck ∂_{\check{t}} q) = -(a t_p / X) ∫_0^{tCheck} ∂_{\hat{x}} q_V`
satisfied by `mcvPulseFlux`. -/
theorem mcvPulseFlux_first_integral {a tp τCheck X tCheck xHat : ℝ} (hτ : τCheck ≠ 0)
    {dqVdx : ℝ → ℝ → ℝ} (hdqV : Continuous fun s ↦ dqVdx s xHat) :
    mcvPulseFlux a tp τCheck X dqVdx tCheck xHat +
        τCheck * deriv (fun t ↦ mcvPulseFlux a tp τCheck X dqVdx t xHat) tCheck =
      -(a * tp / X) * ∫ s in (0 : ℝ)..tCheck, dqVdx s xHat := by
  rw [mcvPulseFlux_apply, mcvPulseFlux_deriv hτ hdqV]
  have hc : Continuous fun s ↦ Real.exp ((s - tCheck) / τCheck) := by fun_prop
  have hsub : (∫ s in (0 : ℝ)..tCheck, (Real.exp ((s - tCheck) / τCheck) - 1) * dqVdx s xHat) =
      (∫ s in (0 : ℝ)..tCheck, Real.exp ((s - tCheck) / τCheck) * dqVdx s xHat) -
        ∫ s in (0 : ℝ)..tCheck, dqVdx s xHat := by
    simp only [sub_mul, one_mul]
    exact intervalIntegral.integral_sub ((hc.mul hdqV).intervalIntegrable 0 tCheck)
      (hdqV.intervalIntegrable 0 tCheck)
  rw [hsub]; field_simp; ring

private theorem integral_derivWithin_Ici_eq_sub {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg : DifferentiableOn ℝ g (Ici 0))
    (hint : IntervalIntegrable (derivWithin g (Ici 0)) volume 0 t) :
    (∫ s in (0 : ℝ)..t, derivWithin g (Ici 0) s) = g t - g 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hg.continuousOn.mono fun _ hs ↦ hs.1)
    (fun s hs ↦ (hg s hs.1.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hs.1)) hint

/-- Complete existence and uniqueness equivalence on `Ici 0` for the leading-order MCV pulse flux
initial-value ODE `(q + τCheck q')' = -(a t_p / X) ∂_{\hat{x}} q_V` with `q(0) = 0` and
`q'(0) = 0`. -/
theorem mcvPulseFlux_iff_ode_Ici {a tp τCheck X xHat : ℝ} (hτ : τCheck ≠ 0)
    {dqVdx : ℝ → ℝ → ℝ} (hdqV : Continuous fun s ↦ dqVdx s xHat) (q : ℝ → ℝ) :
    (DifferentiableOn ℝ q (Ici 0) ∧ q 0 = 0 ∧ derivWithin q (Ici 0) 0 = 0 ∧
      DifferentiableOn ℝ (fun s ↦ q s + τCheck * derivWithin q (Ici 0) s) (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ),
        derivWithin (fun s ↦ q s + τCheck * derivWithin q (Ici 0) s) (Ici 0) t =
          -(a * tp / X) * dqVdx t xHat) ↔
      ∀ t ∈ Ici (0 : ℝ), q t = mcvPulseFlux a tp τCheck X dqVdx t xHat := by
  constructor
  · rintro ⟨hdq, hq0, hdq0, hdw, hode⟩ t ht
    set w : ℝ → ℝ := fun s ↦ q s + τCheck * derivWithin q (Ici 0) s
    have hw0 : w 0 = 0 := by simp [w, hq0, hdq0]
    have hw_eq : ∀ s ∈ Ici (0 : ℝ), w s = -(a * tp / X) * ∫ r in (0 : ℝ)..s, dqVdx r xHat := by
      intro s hs
      have hint_w : IntervalIntegrable (derivWithin w (Ici 0)) volume 0 s :=
        ((hdqV.const_mul (-(a * tp / X))).intervalIntegrable 0 s).congr fun r hr ↦ by
          rw [uIoc_of_le hs] at hr; exact (hode r hr.1.le).symm
      have hftc := integral_derivWithin_Ici_eq_sub hs hdw hint_w
      have hcongr : (∫ r in (0 : ℝ)..s, derivWithin w (Ici 0) r) =
          ∫ r in (0 : ℝ)..s, -(a * tp / X) * dqVdx r xHat :=
        intervalIntegral.integral_congr fun r hr ↦ by rw [uIcc_of_le hs] at hr; exact hode r hr.1
      rw [hcongr, hw0, sub_zero, intervalIntegral.integral_const_mul] at hftc
      exact hftc.symm
    set z : ℝ → ℝ := fun r ↦ Real.exp (r / τCheck) * q r
    have hdz : DifferentiableOn ℝ z (Ici 0) := fun r hr ↦
      (mcv_integrating_factor_within_Ici hτ hr (hdq r hr)).1
    have hz0 : z 0 = 0 := by simp [z, hq0]
    have hdz_eq : ∀ r ∈ Ici (0 : ℝ), derivWithin z (Ici 0) r =
        -(a * tp / (τCheck * X)) * Real.exp (r / τCheck) * ∫ s in (0 : ℝ)..r, dqVdx s xHat := by
      intro r hr
      have hif := (mcv_integrating_factor_within_Ici hτ hr (hdq r hr)).2
      change w r = _ at hif; rw [hw_eq r hr] at hif
      have hexp_inv : Real.exp (r / τCheck) * Real.exp (-r / τCheck) = 1 := by
        rw [mul_comm]; exact exp_neg_div_mul_exp_div r τCheck
      calc derivWithin z (Ici 0) r
          = (Real.exp (r / τCheck) * Real.exp (-r / τCheck)) * derivWithin z (Ici 0) r := by
              rw [hexp_inv, one_mul]
        _ = (Real.exp (r / τCheck) / τCheck) *
              (τCheck * Real.exp (-r / τCheck) * derivWithin z (Ici 0) r) := by field_simp
        _ = (Real.exp (r / τCheck) / τCheck) *
              (-(a * tp / X) * ∫ s in (0 : ℝ)..r, dqVdx s xHat) := by rw [← hif]
        _ = -(a * tp / (τCheck * X)) * Real.exp (r / τCheck) *
              ∫ s in (0 : ℝ)..r, dqVdx s xHat := by field_simp
    have hcont_zrhs : Continuous fun u ↦ -(a * tp / (τCheck * X)) * Real.exp (u / τCheck) *
        ∫ s in (0 : ℝ)..u, dqVdx s xHat :=
      (by fun_prop : Continuous fun u ↦ -(a * tp / (τCheck * X)) * Real.exp (u / τCheck)).mul
        (continuous_iff_continuousAt.mpr fun u ↦
          ((hdqV.integral_hasStrictDerivAt 0 u).hasDerivAt).continuousAt)
    have hint_z : IntervalIntegrable (derivWithin z (Ici 0)) volume 0 t :=
      (hcont_zrhs.intervalIntegrable 0 t).congr fun u hu ↦ by
        rw [uIoc_of_le ht] at hu; exact (hdz_eq u hu.1.le).symm
    have hftc_z := integral_derivWithin_Ici_eq_sub ht hdz hint_z
    have hcongr_z : (∫ u in (0 : ℝ)..t, derivWithin z (Ici 0) u) =
        ∫ u in (0 : ℝ)..t, -(a * tp / (τCheck * X)) * Real.exp (u / τCheck) *
          ∫ s in (0 : ℝ)..u, dqVdx s xHat :=
      intervalIntegral.integral_congr fun u hu ↦ by rw [uIcc_of_le ht] at hu; exact hdz_eq u hu.1
    rw [hcongr_z, hz0, sub_zero] at hftc_z
    have hqt : q t = mcvPulseFluxDouble a tp τCheck X dqVdx t xHat := by
      calc q t = Real.exp (-t / τCheck) * z t := by
            simp only [z, ← mul_assoc, exp_neg_div_mul_exp_div, one_mul]
        _ = Real.exp (-t / τCheck) * ∫ u in (0 : ℝ)..t, -(a * tp / (τCheck * X)) *
              Real.exp (u / τCheck) * ∫ s in (0 : ℝ)..u, dqVdx s xHat := by rw [← hftc_z]
        _ = mcvPulseFluxDouble a tp τCheck X dqVdx t xHat := by
            rw [mcvPulseFluxDouble_apply, ← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            have hexp_sub : Real.exp (-t / τCheck) * Real.exp (u / τCheck) =
                Real.exp ((u - t) / τCheck) := by rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (-t / τCheck) * (-(a * tp / (τCheck * X)) * Real.exp (u / τCheck) *
                    ∫ s in (0 : ℝ)..u, dqVdx s xHat)
                = -(a * tp / (τCheck * X)) * (Real.exp (-t / τCheck) * Real.exp (u / τCheck)) *
                    ∫ s in (0 : ℝ)..u, dqVdx s xHat := by ring
              _ = -(a * tp / (τCheck * X)) *
                    (Real.exp ((u - t) / τCheck) * ∫ s in (0 : ℝ)..u, dqVdx s xHat) := by
                    rw [hexp_sub, mul_assoc]
    rw [hqt, mcvPulseFluxDouble_eq_mcvPulseFlux hτ hdqV]
  · intro heq
    set qM : ℝ → ℝ := fun t ↦ mcvPulseFlux a tp τCheck X dqVdx t xHat
    have hdq_within : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt q (deriv qM t) (Ici 0) t := fun t ht ↦
      (((mcvPulseFlux_hasDerivAt hτ hdqV).2.differentiableAt).hasDerivAt.hasDerivWithinAt).congr
        (fun s hs ↦ heq s hs) (heq t ht)
    have hdq_eq : ∀ t ∈ Ici (0 : ℝ), derivWithin q (Ici 0) t = deriv qM t :=
      fun t ht ↦ (hdq_within t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hw_eq : ∀ s ∈ Ici (0 : ℝ), q s + τCheck * derivWithin q (Ici 0) s =
        -(a * tp / X) * ∫ r in (0 : ℝ)..s, dqVdx r xHat := fun s hs ↦ by
      rw [heq s hs, hdq_eq s hs]; exact mcvPulseFlux_first_integral hτ hdqV
    have hdw_within : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ q s + τCheck * derivWithin q (Ici 0) s)
          (-(a * tp / X) * dqVdx t xHat) (Ici 0) t := fun t ht ↦
      ((((hdqV.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul
        (-(a * tp / X))).hasDerivWithinAt).congr (fun s hs ↦ hw_eq s hs) (hw_eq t ht)
    have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
    refine ⟨fun t ht ↦ (hdq_within t ht).differentiableWithinAt,
      by rw [heq 0 h0_mem, mcvPulseFlux_zero],
      by rw [hdq_eq 0 h0_mem]; simpa [qM] using mcvPulseFlux_deriv (tCheck := 0) hτ hdqV,
      fun t ht ↦ (hdw_within t ht).differentiableWithinAt,
      fun t ht ↦ (hdw_within t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)⟩

/-- Substitution of `mcvPulseFlux` into the pulse-scaled energy balance for `ΘHat`, isolating the
`t_p / t_diff` diffusion correction alongside the local heating rate `(t_p / (ρ c)) q_V`. -/
theorem mcvPulse_theta_balance {ρ c lam tp τCheck X tCheck xHat : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hlam : 0 < lam) (hX : 0 < X)
    {ΘHat qVHat dqVdx d2qVdx2 : ℝ → ℝ → ℝ}
    (hdqV : Continuous (Function.uncurry dqVdx))
    (hd2qV : Continuous (Function.uncurry d2qVdx2))
    (hderiv : ∀ s y, HasDerivAt (fun z ↦ dqVdx s z) (d2qVdx2 s y) y)
    (hbal : deriv (fun s ↦ ΘHat s xHat) tCheck =
      -(tp / X) * (1 / (ρ * c)) *
        deriv (fun y ↦ mcvPulseFlux (thermalDiffusivity ρ c lam) tp τCheck X dqVdx tCheck y)
          xHat + (tp / (ρ * c)) * qVHat tCheck xHat) :
    deriv (fun s ↦ ΘHat s xHat) tCheck =
      (tp / (ρ * c)) *
        (-(tp / diffusiveTimeScale ρ c lam X) *
          (∫ s in (0 : ℝ)..tCheck,
            (Real.exp ((s - tCheck) / τCheck) - 1) * d2qVdx2 s xHat) +
          qVHat tCheck xHat) := by
  set F : ℝ → ℝ → ℝ := fun s y ↦ (Real.exp ((s - tCheck) / τCheck) - 1) * dqVdx s y
  set F' : ℝ → ℝ → ℝ := fun s y ↦ (Real.exp ((s - tCheck) / τCheck) - 1) * d2qVdx2 s y
  have hker : Continuous fun p : ℝ × ℝ ↦ Real.exp ((p.1 - tCheck) / τCheck) - 1 := by fun_prop
  have hF_cont : Continuous (Function.uncurry F) := hker.mul hdqV
  have hF'_cont : Continuous (Function.uncurry F') := hker.mul hd2qV
  have hd_F : ∀ s y, HasDerivAt (fun z ↦ F s z) (F' s y) y :=
    fun s y ↦ (hderiv s y).const_mul (Real.exp ((s - tCheck) / τCheck) - 1)
  have hdint : HasDerivAt
      (fun y ↦ mcvPulseFlux (thermalDiffusivity ρ c lam) tp τCheck X dqVdx tCheck y)
      ((thermalDiffusivity ρ c lam * tp / X) * ∫ s in (0 : ℝ)..tCheck, F' s xHat) xHat :=
    ((hasDerivAt_param_intervalIntegral hF_cont hF'_cont hd_F).const_mul
      (thermalDiffusivity ρ c lam * tp / X)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦
        (mcvPulseFlux_apply (thermalDiffusivity ρ c lam) tp τCheck X dqVdx tCheck y).symm)
  rw [hdint.deriv] at hbal
  rw [hbal, diffusiveTimeScale_apply, thermalDiffusivity_apply]
  have hρ' := hρ.ne'; have hc' := hc.ne'; have hlam' := hlam.ne'; have hX' := hX.ne'
  simp only [F']; field_simp

/-- Change-of-variables rewrite of `mcvPulseFlux` back to dimensional coordinates `(t, x)`. -/
theorem mcvPulseFlux_dimensional_rewrite {a tp τ X t x : ℝ}
    (htp : 0 < tp) (hτ : 0 < τ) (hX : 0 < X) (dqVdx : ℝ → ℝ → ℝ) :
    mcvPulseFlux a tp (pulseTauRatio τ tp) X (fun s y ↦ X * dqVdx (s * tp) (y * X))
        (pulseDimlessTime tp t) (dimlessPos X x) =
      a * ∫ t' in (0 : ℝ)..t, (Real.exp ((t' - t) / τ) - 1) * dqVdx t' x := by
  have htp' := htp.ne'; have hτ' := hτ.ne'; have hX' := hX.ne'
  have hx : dimlessPos X x * X = x := by simp [dimlessPos_apply, div_mul_cancel₀ _ hX']
  rw [mcvPulseFlux_apply, hx]
  have hcongr : (∫ s in (0 : ℝ)..pulseDimlessTime tp t,
        (Real.exp ((s - pulseDimlessTime tp t) / pulseTauRatio τ tp) - 1) *
          (X * dqVdx (s * tp) x)) =
      X * ∫ s in (0 : ℝ)..(t / tp), (Real.exp ((s * tp - t) / τ) - 1) * dqVdx (s * tp) x := by
    rw [pulseDimlessTime_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp_arg : (s - t / tp) / pulseTauRatio τ tp = (s * tp - t) / τ := by
      rw [pulseTauRatio_apply]; field_simp
    rw [hexp_arg]; ring
  rw [hcongr]
  have hmul := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := t / tp) (c := tp)
    (f := fun t' ↦ (Real.exp ((t' - t) / τ) - 1) * dqVdx t' x)
  rw [zero_mul, div_mul_cancel₀ t htp'] at hmul
  calc (a * tp / X) * (X * ∫ s in (0 : ℝ)..(t / tp),
          (Real.exp ((s * tp - t) / τ) - 1) * dqVdx (s * tp) x)
      = a * (tp * ∫ s in (0 : ℝ)..(t / tp),
          (Real.exp ((s * tp - t) / τ) - 1) * dqVdx (s * tp) x) := by field_simp
    _ = a * ∫ t' in (0 : ℝ)..t, (Real.exp ((t' - t) / τ) - 1) * dqVdx t' x := by rw [hmul]

/-! ### Flash pulse Dirac evaluation and short-pulse limits -/

/-- Heaviside unit step function `H(u) = 1` for `u > 0` and `0` for `u ≤ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def heavisideStep (u : ℝ) : ℝ :=
  Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) u

theorem heavisideStep_def :
    heavisideStep = Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by rfl

@[simp] theorem heavisideStep_of_pos {u : ℝ} (hu : 0 < u) : heavisideStep u = 1 :=
  Set.indicator_of_mem hu _

@[simp] theorem heavisideStep_of_nonpos {u : ℝ} (hu : u ≤ 0) : heavisideStep u = 0 :=
  Set.indicator_of_notMem (not_lt.mpr hu) _

/-- Scale invariance of `heavisideStep` under division by a positive length `X > 0`. -/
theorem heavisideStep_div_pos {u X : ℝ} (hX : 0 < X) :
    heavisideStep (u / X) = heavisideStep u := by
  by_cases hu : 0 < u
  · rw [heavisideStep_of_pos hu, heavisideStep_of_pos (div_pos hu hX)]
  · have hu' : u ≤ 0 := not_lt.mp hu
    rw [heavisideStep_of_nonpos hu',
      heavisideStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu' hX.le)]

/-- Total absorbed flash energy `Q = q_A A` obtained by integrating the volumetric flash heating
density over `x ∈ [0, X_p]` and `t' ∈ [0, t_p]` against `Measure.dirac 0`. -/
theorem flash_pulse_total_energy_dirac {QA A Xp tp : ℝ} (hXp : 0 < Xp) (htp : 0 < tp) :
    (∫ _t' in Icc (0 : ℝ) tp, (∫ _x in (0 : ℝ)..Xp, (QA / Xp) * A) ∂Measure.dirac (0 : ℝ)) =
      QA * A := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) tp := ⟨le_rfl, htp.le⟩
  rw [MeasureTheory.setIntegral_dirac, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
    intervalIntegral.integral_const, smul_eq_mul]
  have hXp' := hXp.ne'; field_simp; ring

/-- Post-pulse temperature rise `(q_A / (ρ c X_p)) (1 - H(x - X_p))` generated by a temporal Dirac
flash source at `t' = 0`. -/
theorem flash_pulse_theta_dirac {ρ c QA Xp tp x : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hXp : 0 < Xp) (htp : 0 < tp) :
    (1 / (ρ * c)) *
      (∫ _t' in Icc (0 : ℝ) tp,
        (QA / Xp) * (1 - heavisideStep (x - Xp)) ∂Measure.dirac (0 : ℝ)) =
      (QA / (ρ * c * Xp)) * (1 - heavisideStep (x - Xp)) := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) tp := ⟨le_rfl, htp.le⟩
  rw [MeasureTheory.setIntegral_dirac, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
  have hρ' := hρ.ne'; have hc' := hc.ne'; have hXp' := hXp.ne'; field_simp

/-- Dimensionless flash initial temperature profile `(1 / (X_p / X)) (1 - H(x / X - X_p / X))`
obtained from `T_∞ + (q_A / (ρ c X_p)) (1 - H(x - X_p))` under `Θ_u = q_A / (ρ c X)`. -/
theorem flash_initial_temp_dimless {ρ c QA Xp X T_inf x : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hQA : QA ≠ 0) (hXp : 0 < Xp) (hX : 0 < X) :
    dimlessTemp T_inf (QA / (ρ * c * X))
      (T_inf + (QA / (ρ * c * Xp)) * (1 - heavisideStep (x - Xp))) =
      (1 / dimlessPos X Xp) * (1 - heavisideStep (dimlessPos X x - dimlessPos X Xp)) := by
  have hstep : heavisideStep (dimlessPos X x - dimlessPos X Xp) = heavisideStep (x - Xp) := by
    simp only [dimlessPos_apply, ← sub_div, heavisideStep_div_pos hX]
  rw [hstep, dimlessTemp_apply, dimlessPos_apply]
  have hρ' := hρ.ne'; have hc' := hc.ne'; have hXp' := hXp.ne'; have hX' := hX.ne'
  field_simp; ring

private theorem notMem_tsupport_deriv_eq_zero {φ : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport φ) :
    deriv φ x = 0 := by
  have hnhds : φ =ᶠ[𝓝 x] 0 := by
    refine Filter.Eventually.mono ((isOpen_compl_iff.mpr (isClosed_tsupport (f := φ))).mem_nhds hx)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  simpa using hnhds.deriv_eq

/-- Post-pulse MCV heat flux generated by a temporal Dirac flash source at `t' = 0` (`Eq. HeaD`,
`mcv-dual.tex:2270-2272`): paired against any compactly supported `C¹` spatial test function `φ`,
the distributional derivative of `1 - H(x - X_p)` equals `-∂_x H(x - X_p) = -δ(x - X_p)`,
yielding `a (q_A / X_p) (1 - e^{-t_p / τ}) ∫ φ dδ_{X_p}` with positive factor
`(1 - e^{-t_p / τ}) / X_p`. -/
theorem flash_pulse_flux_dirac {a QA Xp τ tp : ℝ}
    (hXp : 0 < Xp) (hτ : 0 < τ) (htp : 0 < tp)
    {φ : ℝ → ℝ} (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    0 < (1 - Real.exp (-tp / τ)) / Xp ∧
      (-∫ x : ℝ, heavisideStep (x - Xp) * deriv φ x =
        ∫ x : ℝ, φ x ∂Measure.dirac Xp) ∧
      (-∫ x : ℝ, (1 - heavisideStep (x - Xp)) * deriv φ x =
        -(∫ x : ℝ, φ x ∂Measure.dirac Xp)) ∧
      a * (∫ t' in Icc (0 : ℝ) tp,
          (Real.exp ((t' - tp) / τ) - 1) * (QA / Xp) *
            (-∫ x : ℝ, (1 - heavisideStep (x - Xp)) * deriv φ x) ∂Measure.dirac (0 : ℝ)) =
        a * (QA / Xp) * (1 - Real.exp (-tp / τ)) *
          (-∫ x : ℝ, heavisideStep (x - Xp) * deriv φ x) := by
  classical
  obtain ⟨R, hR⟩ := hφ_supp.isCompact.isBounded.subset_closedBall 0
  let a₀ : ℝ := min (Xp - 1) (-|R| - 1)
  let b₀ : ℝ := max (Xp + 1) (|R| + 1)
  have ha_lt : a₀ < Xp := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlt_b : Xp < b₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hmem_bounds : ∀ x ∈ tsupport φ, -|R| ≤ x ∧ x ≤ |R| := fun x hx ↦ by
    have hmem := Metric.mem_closedBall.mp (hR hx)
    rw [Real.dist_eq, sub_zero] at hmem
    have h1 := abs_le.mp hmem
    exact ⟨by linarith [le_abs_self R, neg_le_abs R], by linarith [le_abs_self R]⟩
  have ha_not : a₀ ∉ tsupport φ := fun h ↦ by
    have ha_le : a₀ ≤ -|R| - 1 := min_le_right _ _
    linarith [(hmem_bounds a₀ h).1]
  have hb_not : b₀ ∉ tsupport φ := fun h ↦ by
    have hb_ge : |R| + 1 ≤ b₀ := le_max_right _ _
    linarith [(hmem_bounds b₀ h).2]
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (deriv φ x) x := fun x ↦
    (hφ_diff.differentiable one_ne_zero x).hasDerivAt
  have hφ_int : ∀ u v : ℝ, IntervalIntegrable (deriv φ) volume u v := fun u v ↦
    (hφ_diff.continuous_deriv le_rfl).intervalIntegrable u v
  have hI_heav : (fun x : ℝ ↦ heavisideStep (x - Xp) * deriv φ x) =
      Set.indicator (Ioc Xp b₀) (deriv φ) := by
    ext x
    by_cases hx1 : x ≤ Xp
    · have h1 : heavisideStep (x - Xp) = 0 := heavisideStep_of_nonpos (sub_nonpos.mpr hx1)
      have h2 : x ∉ Ioc Xp b₀ := fun h ↦ not_lt.mpr hx1 h.1
      simp [h1, Set.indicator_of_notMem h2]
    · have hx1' : Xp < x := not_le.mp hx1
      have h1 : heavisideStep (x - Xp) = 1 := heavisideStep_of_pos (sub_pos.mpr hx1')
      by_cases hx2 : x ≤ b₀
      · rw [h1, one_mul, Set.indicator_of_mem (⟨hx1', hx2⟩ : x ∈ Ioc Xp b₀)]
      · have hx_not : x ∉ tsupport φ := fun h ↦ by
          have hb_ge : |R| + 1 ≤ b₀ := le_max_right _ _
          linarith [(hmem_bounds x h).2, not_le.mp hx2]
        have hd0 : deriv φ x = 0 := notMem_tsupport_deriv_eq_zero hx_not
        have h2 : x ∉ Ioc Xp b₀ := fun h ↦ hx2 h.2
        simp [hd0, Set.indicator_of_notMem h2]
  have hI_one_sub : (fun x : ℝ ↦ (1 - heavisideStep (x - Xp)) * deriv φ x) =
      Set.indicator (Ioc a₀ Xp) (deriv φ) := by
    ext x
    by_cases hx1 : x ≤ Xp
    · have h1 : heavisideStep (x - Xp) = 0 := heavisideStep_of_nonpos (sub_nonpos.mpr hx1)
      by_cases hx2 : a₀ < x
      · rw [h1, sub_zero, one_mul, Set.indicator_of_mem (⟨hx2, hx1⟩ : x ∈ Ioc a₀ Xp)]
      · have hx_le : x ≤ a₀ := not_lt.mp hx2
        have hx_not : x ∉ tsupport φ := fun h ↦ by
          have ha_le : a₀ ≤ -|R| - 1 := min_le_right _ _
          linarith [(hmem_bounds x h).1]
        have hd0 : deriv φ x = 0 := notMem_tsupport_deriv_eq_zero hx_not
        have h2 : x ∉ Ioc a₀ Xp := fun h ↦ hx2 h.1
        simp [hd0, Set.indicator_of_notMem h2]
    · have hx1' : Xp < x := not_le.mp hx1
      have h1 : heavisideStep (x - Xp) = 1 := heavisideStep_of_pos (sub_pos.mpr hx1')
      have h2 : x ∉ Ioc a₀ Xp := fun h ↦ not_le.mpr hx1' h.2
      simp [h1, Set.indicator_of_notMem h2]
  have hdirac : (∫ x : ℝ, φ x ∂Measure.dirac Xp) = φ Xp :=
    MeasureTheory.integral_dirac φ Xp
  have hderiv_heav : -∫ x : ℝ, heavisideStep (x - Xp) * deriv φ x =
      ∫ x : ℝ, φ x ∂Measure.dirac Xp := by
    rw [hI_heav, MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hlt_b.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hφ_deriv x) (hφ_int Xp b₀),
      image_eq_zero_of_notMem_tsupport hb_not, zero_sub, neg_neg, hdirac]
  have hderiv_one_sub : -∫ x : ℝ, (1 - heavisideStep (x - Xp)) * deriv φ x =
      -(∫ x : ℝ, φ x ∂Measure.dirac Xp) := by
    rw [hI_one_sub, MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le ha_lt.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hφ_deriv x) (hφ_int a₀ Xp),
      image_eq_zero_of_notMem_tsupport ha_not, sub_zero, hdirac]
  have hneg : -tp / τ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr htp) hτ
  have hpos : 0 < (1 - Real.exp (-tp / τ)) / Xp :=
    div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)) hXp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) tp := ⟨le_rfl, htp.le⟩
  refine ⟨hpos, hderiv_heav, hderiv_one_sub, ?_⟩
  rw [MeasureTheory.setIntegral_dirac, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), zero_sub,
    hderiv_one_sub, hderiv_heav]
  ring

/-- Vanishing of the post-pulse MCV heat flux `a (q_A / X_p) (1 - e^{-t_p / τ}) dSdx → 0` as
`t_p → 0⁺` for any relaxation time `τ > 0` and any spatial penetration profile derivative `dSdx`. -/
theorem flash_pulse_flux_tendsto_zero (a QA Xp : ℝ) {τ : ℝ} (hτ : 0 < τ) (dSdx : ℝ) :
    (∀ tp > 0, 0 < 1 - Real.exp (-tp / τ)) ∧
      Tendsto (fun tp ↦ a * (QA / Xp) * (1 - Real.exp (-tp / τ)) * dSdx) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun tp htp ↦ sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr htp) hτ)), ?_⟩
  have hcont : Continuous fun tp : ℝ ↦ a * (QA / Xp) * (1 - Real.exp (-tp / τ)) * dSdx := by
    fun_prop
  have hval : a * (QA / Xp) * (1 - Real.exp (-(0 : ℝ) / τ)) * dSdx = 0 := by simp
  simpa [hval] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- Spatial-profile-independent short-pulse vanishing of the dimensional MCV heat flux: for any
relaxation time `τ > 0`, any spatial gradient value `dSdx`, and any family of integrable temporal
pulse densities `δ_{t_p}` on `[0, t_p]` with `∫_0^{t_p} |δ_{t_p}(t')| dt' ≤ 1`, the MCV flux at the
end of the pulse `t = t_p` converges to `0` as `t_p → 0⁺`. -/
theorem mcvPulseFlux_short_pulse_tendsto_zero (a dSdx : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {δ : ℝ → ℝ → ℝ}
    (hδ_int : ∀ tp > 0, IntervalIntegrable (δ tp) volume 0 tp)
    (hδ_norm : ∀ tp > 0, (∫ t' in (0 : ℝ)..tp, |δ tp t'|) ≤ 1) :
    Tendsto (fun tp ↦ a * ∫ t' in (0 : ℝ)..tp,
      (Real.exp ((t' - tp) / τ) - 1) * (δ tp t' * dSdx)) (𝓝[>] 0) (𝓝 0) := by
  have hub : Tendsto (fun tp : ℝ ↦ |a| * ((1 - Real.exp (-tp / τ)) * |dSdx|))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun tp : ℝ ↦ |a| * ((1 - Real.exp (-tp / τ)) * |dSdx|) := by fun_prop
    have h0 : |a| * ((1 - Real.exp (-(0 : ℝ) / τ)) * |dSdx|) = 0 := by simp
    simpa [h0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hub
  filter_upwards [self_mem_nhdsWithin] with tp (htp : 0 < tp)
  rw [Real.norm_eq_abs, abs_mul]
  have h1_nonneg : 0 ≤ 1 - Real.exp (-tp / τ) :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr htp) hτ))).le
  have hdom_int : IntervalIntegrable
      (fun t' ↦ (1 - Real.exp (-tp / τ)) * |dSdx| * |δ tp t'|) volume 0 tp :=
    (hδ_int tp htp).abs.const_mul ((1 - Real.exp (-tp / τ)) * |dSdx|)
  have hint_le : ‖∫ t' in (0 : ℝ)..tp, (Real.exp ((t' - tp) / τ) - 1) * (δ tp t' * dSdx)‖ ≤
      ∫ t' in (0 : ℝ)..tp, (1 - Real.exp (-tp / τ)) * |dSdx| * |δ tp t'| := by
    refine intervalIntegral.norm_integral_le_of_norm_le htp.le ?_ hdom_int
    refine Filter.Eventually.of_forall fun t' ht' ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hexp_le1 : Real.exp ((t' - tp) / τ) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht'.2) hτ.le)
    have hexp_ge : Real.exp (-tp / τ) ≤ Real.exp ((t' - tp) / τ) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [ht'.1]) hτ.le)
    have habs_ker : |Real.exp ((t' - tp) / τ) - 1| ≤ 1 - Real.exp (-tp / τ) := by
      rw [abs_of_nonpos (by linarith)]; linarith
    calc |Real.exp ((t' - tp) / τ) - 1| * (|δ tp t'| * |dSdx|)
        ≤ (1 - Real.exp (-tp / τ)) * (|δ tp t'| * |dSdx|) :=
          mul_le_mul_of_nonneg_right habs_ker (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (1 - Real.exp (-tp / τ)) * |dSdx| * |δ tp t'| := by ring
  rw [intervalIntegral.integral_const_mul] at hint_le
  have hint_abs : |∫ t' in (0 : ℝ)..tp, (Real.exp ((t' - tp) / τ) - 1) * (δ tp t' * dSdx)| ≤
      (1 - Real.exp (-tp / τ)) * |dSdx| * ∫ t' in (0 : ℝ)..tp, |δ tp t'| := by
    simpa [Real.norm_eq_abs] using hint_le
  have hnorm_le : |∫ t' in (0 : ℝ)..tp, (Real.exp ((t' - tp) / τ) - 1) * (δ tp t' * dSdx)| ≤
      (1 - Real.exp (-tp / τ)) * |dSdx| :=
    hint_abs.trans
      ((mul_le_mul_of_nonneg_left (hδ_norm tp htp) (mul_nonneg h1_nonneg (abs_nonneg _))).trans_eq
        (mul_one _))
  exact mul_le_mul_of_nonneg_left hnorm_le (abs_nonneg a)

end Papers.arxiv_2608_13164

end
