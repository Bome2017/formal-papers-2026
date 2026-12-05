module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Falcó, Rebecca M. Crossley, Martina
   Conte, Tommaso Lorenzi, "Speed and stability of segregated waves in a pressure-based model of
   heterogeneous cell populations", arXiv:2609.09043 (v1), https://arxiv.org/abs/2609.09043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Leading-Order Dynamics of Incompressible Segregated Circular Waves

This module formalizes the leading-order (`O(1)`) radially symmetric free-boundary problem for
incompressible segregated circular waves in two spatial dimensions.

## Main declarations

* `circular_area_conservation_rate`: relation `dR̃₀/dt = (R₀ / R̃₀) dR₀/dt` from area conservation
  `R̃₀² - R₀² = A`.
* `outerLeadingPressure`: harmonic pressure `p₀(r) = -(R₀ Ṙ₀ / ν) log(r / R̃₀)` in the outer
  annulus `(R₀, R̃₀)`, satisfying `p₀(R̃₀) = 0`, `ν ∂_r p₀(R₀⁺) = -Ṙ₀`, and
  `ν ∂_r² p₀(R₀⁺) = Ṙ₀ / R₀`.
* `inner_radial_curvature_at_interface`, `inner_radial_flux_compatibility`: radial curvature
  `μ ∂_r² p₀(R₀⁻) = -G(p₀(R₀⁻)) + Ṙ₀ / R₀` and integral speed compatibility
  `Ṙ₀ = (1 / R₀) ∫_0^{R₀} r G(p₀(r)) dr`.
* `besselI_modified_ode`: second-order modified Bessel ODE
  `x² I_ν''(x) + x I_ν'(x) - (x² + ν²) I_ν(x) = 0` derived from `TauCeti`'s `Real.besselI`.
* `innerLogisticLeadingPressure`, `circularLogisticSpeed`: closed-form Bessel `I₀ / I₁` leading
  pressure profile and explicit interface speed `Ṙ₀ > 0` for logistic growth `G(p) = 1 - p / p̄`.

## Source correspondence

* Section 4.2 (`sec:stab2d`, Eqs. `eq: R asymptotic`–`eq: R0dot`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_2609_09043

/-- Area conservation `R̃₀(t)² - R₀(t)² = A` of the non-proliferative annulus implies
`dR̃₀/dt = (R₀ / R̃₀) dR₀/dt` (`eq: R0tilde dot`). -/
theorem circular_area_conservation_rate {R₀ Rtilde₀ : ℝ → ℝ} {A t dR₀ dRtilde₀ : ℝ}
    (harea : ∀ s, Rtilde₀ s ^ 2 - R₀ s ^ 2 = A)
    (hR : HasDerivAt R₀ dR₀ t) (hRt : HasDerivAt Rtilde₀ dRtilde₀ t)
    (hRt_ne : Rtilde₀ t ≠ 0) :
    dRtilde₀ = (R₀ t / Rtilde₀ t) * dR₀ := by
  have h1 : HasDerivAt (fun s => Rtilde₀ s ^ 2 - R₀ s ^ 2)
      (2 * Rtilde₀ t * dRtilde₀ - 2 * R₀ t * dR₀) t := by
    refine ((hRt.pow 2).sub (hR.pow 2)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun _ : ℝ => A) 0 t := hasDerivAt_const t A
  have h3 : (fun s => Rtilde₀ s ^ 2 - R₀ s ^ 2) = (fun _ : ℝ => A) := funext harea
  rw [h3] at h1
  have heq : 2 * Rtilde₀ t * dRtilde₀ - 2 * R₀ t * dR₀ = 0 := h1.unique h2
  field_simp [hRt_ne]
  linarith

/-- Leading-order harmonic pressure in the outer non-proliferative annulus `r ∈ (R₀, R̃₀)`:
`p₀(r) = -(R₀ Ṙ₀ / ν) log(r / R̃₀)` (`main.tex:769`). -/
def outerLeadingPressure (nu R₀ Rtilde₀ dR₀ r : ℝ) : ℝ :=
  -(R₀ * dR₀ / nu) * Real.log (r / Rtilde₀)

theorem outerLeadingPressure_def (nu R₀ Rtilde₀ dR₀ r : ℝ) :
    outerLeadingPressure nu R₀ Rtilde₀ dR₀ r = -(R₀ * dR₀ / nu) * Real.log (r / Rtilde₀) := by
  unfold outerLeadingPressure; rfl

/-- Outer boundary condition `p₀(R̃₀) = 0` (`main.tex:745`). -/
@[simp]
theorem outerLeadingPressure_at_outer (nu R₀ dR₀ : ℝ) {Rtilde₀ : ℝ} (hRt : Rtilde₀ ≠ 0) :
    outerLeadingPressure nu R₀ Rtilde₀ dR₀ Rtilde₀ = 0 := by
  simp [outerLeadingPressure_def, div_self hRt]

/-- Interface value `p₀(R₀⁺) = -(R₀ Ṙ₀ / ν) log(R₀ / R̃₀) = (R₀ Ṙ₀ / ν) log(R̃₀ / R₀)`
(`main.tex:773`). -/
theorem outerLeadingPressure_at_inner (nu dR₀ R₀ Rtilde₀ : ℝ) :
    outerLeadingPressure nu R₀ Rtilde₀ dR₀ R₀ =
      (R₀ * dR₀ / nu) * Real.log (Rtilde₀ / R₀) := by
  unfold outerLeadingPressure
  have hinv : R₀ / Rtilde₀ = (Rtilde₀ / R₀)⁻¹ := (inv_div Rtilde₀ R₀).symm
  rw [hinv, Real.log_inv]
  ring

/-- Radial derivative `∂_r p₀(r) = -(R₀ Ṙ₀) / (ν r)` on `(0, ∞)`. -/
theorem hasDerivAt_outerLeadingPressure (nu R₀ dR₀ : ℝ) {Rtilde₀ r : ℝ}
    (hRt : 0 < Rtilde₀) (hr : 0 < r) :
    HasDerivAt (outerLeadingPressure nu R₀ Rtilde₀ dR₀) (-(R₀ * dR₀) / (nu * r)) r := by
  unfold outerLeadingPressure
  have hdiv : HasDerivAt (fun x => x / Rtilde₀) (1 / Rtilde₀) r :=
    (hasDerivAt_id' r).div_const Rtilde₀
  have hlog := hdiv.log (div_pos hr hRt).ne'
  refine (hlog.const_mul (-(R₀ * dR₀ / nu))).congr_deriv ?_
  field_simp [hRt.ne', hr.ne']

/-- `p₀` is radially harmonic (`(1/r) ∂_r(r ∂_r p₀) = 0`), satisfies `ν ∂_r p₀(R₀⁺) = -Ṙ₀`,
and satisfies `ν ∂_r² p₀(R₀⁺) = Ṙ₀ / R₀` (`eq: p0 solution outer`). -/
theorem outerLeadingPressure_harmonic_and_interface {nu R₀ : ℝ} (dR₀ : ℝ)
    (hnu : nu ≠ 0) (hR₀ : 0 < R₀) :
    (∀ {r : ℝ}, 0 < r → HasDerivAt (fun x => x * (-(R₀ * dR₀) / (nu * x))) 0 r) ∧
      nu * (-(R₀ * dR₀) / (nu * R₀)) = -dR₀ ∧
      HasDerivAt (fun x => -(R₀ * dR₀) / (nu * x)) (dR₀ / (nu * R₀)) R₀ ∧
      nu * (dR₀ / (nu * R₀)) = dR₀ / R₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have heq :
        EqOn (fun x => x * (-(R₀ * dR₀) / (nu * x))) (fun _ => -(R₀ * dR₀) / nu) (Ioi 0) := by
      intro x hx
      field_simp [hnu, hx.ne']
    exact (hasDerivAt_const r (-(R₀ * dR₀) / nu)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioi_mem_nhds hr) heq)
  · field_simp [hnu, hR₀.ne']
  · have hden : HasDerivAt (fun x => nu * x) nu R₀ := by
      simpa using (hasDerivAt_id' R₀).const_mul nu
    have hfun : (fun x => -(R₀ * dR₀) / (nu * x)) = (fun x => -(R₀ * dR₀) * (nu * x)⁻¹) := by
      ext x; ring
    rw [hfun]
    refine ((hden.inv (mul_ne_zero hnu hR₀.ne')).const_mul (-(R₀ * dR₀))).congr_deriv ?_
    field_simp [hnu, hR₀.ne']
  · field_simp [hnu, hR₀.ne']

/-- Inner radial curvature at `r = R₀⁻` (`eq: p0 solution inner`): from
`-μ (p₀''(r) + (1/r) p₀'(r)) = G(p₀(r))` and `μ p₀'(R₀⁻) = -Ṙ₀`, we obtain
`μ p₀''(R₀⁻) = -G(p₀(R₀⁻)) + Ṙ₀ / R₀`. -/
theorem inner_radial_curvature_at_interface {mu R₀ dR₀ dp₀Val d2p₀Val gVal : ℝ}
    (hR₀ : R₀ ≠ 0)
    (hode : -mu * (d2p₀Val + (1 / R₀) * dp₀Val) = gVal)
    (hflux : mu * dp₀Val = -dR₀) :
    mu * d2p₀Val = -gVal + dR₀ / R₀ := by
  have h1 : mu * d2p₀Val = -gVal - (mu * dp₀Val) / R₀ := by
    field_simp [hR₀] at hode ⊢
    linarith
  rw [h1, hflux]
  ring

/-- Integral compatibility condition for the leading-order interface speed (`eq: compatibility`):
from `-μ (r p₀'(r))' = r G(p₀(r))` on `(0, R₀)`, regularity `lim_{r → 0⁺} r p₀'(r) = 0`,
and `μ p₀'(R₀) = -Ṙ₀`, integrating over `[0, R₀]` gives `Ṙ₀ = (1 / R₀) ∫_0^{R₀} r G(p₀(r)) dr`. -/
theorem inner_radial_flux_compatibility {p₀ dp₀ G : ℝ → ℝ} {mu R₀ dR₀ : ℝ}
    (hR₀ : 0 < R₀)
    (hcont_flux : ContinuousOn (fun r => r * dp₀ r) (Icc 0 R₀))
    (hzero : 0 * dp₀ 0 = 0)
    (hode : ∀ r ∈ Ioo 0 R₀, HasDerivAt (fun x => x * dp₀ x) (-r * G (p₀ r) / mu) r)
    (hfluxR : mu * dp₀ R₀ = -dR₀)
    (hmu : mu ≠ 0)
    (hint : IntervalIntegrable (fun r => r * G (p₀ r)) volume 0 R₀) :
    dR₀ = (1 / R₀) * ∫ r in (0 : ℝ)..R₀, r * G (p₀ r) := by
  have hint' : IntervalIntegrable (fun r => -r * G (p₀ r) / mu) volume 0 R₀ := by
    have heq : (fun r => -r * G (p₀ r) / mu) = (fun r => (-1 / mu) * (r * G (p₀ r))) := by
      ext r; ring
    rw [heq]
    exact hint.const_mul (-1 / mu)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR₀.le hcont_flux hode hint'
  rw [hzero, sub_zero] at hftc
  have hmul : ∫ r in (0 : ℝ)..R₀, -r * G (p₀ r) / mu =
      (-1 / mu) * ∫ r in (0 : ℝ)..R₀, r * G (p₀ r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => by ring
  rw [hmul] at hftc
  have hR_flux : mu * (R₀ * dp₀ R₀) = -R₀ * dR₀ := by
    calc
      mu * (R₀ * dp₀ R₀) = R₀ * (mu * dp₀ R₀) := by ring
      _ = R₀ * (-dR₀) := by rw [hfluxR]
      _ = -R₀ * dR₀ := by ring
  have hftc_mul := congrArg (fun x => mu * x) hftc
  rw [hR_flux] at hftc_mul
  have hcancel : mu * (-1 / mu * ∫ r in (0 : ℝ)..R₀, r * G (p₀ r)) =
      -∫ r in (0 : ℝ)..R₀, r * G (p₀ r) := by
    field_simp [hmu]
  rw [hcancel] at hftc_mul
  have hR_eq : R₀ * dR₀ = ∫ r in (0 : ℝ)..R₀, r * G (p₀ r) := by linarith
  calc
    dR₀ = (R₀ * dR₀) / R₀ := by field_simp [hR₀.ne']
    _ = (1 / R₀) * ∫ r in (0 : ℝ)..R₀, r * G (p₀ r) := by rw [hR_eq]; ring

/-- First-order derivative formula for `Real.besselI ν` written in standard form:
`I_ν'(x) = I_{ν+1}(x) + (ν / x) I_ν(x)` for `x ≠ 0`. -/
def besselIDeriv (ν x : ℝ) : ℝ :=
  Real.besselI (ν + 1) x + (ν / x) * Real.besselI ν x

theorem besselIDeriv_def (ν x : ℝ) :
    besselIDeriv ν x = Real.besselI (ν + 1) x + (ν / x) * Real.besselI ν x := by
  unfold besselIDeriv; rfl

theorem hasDerivAt_besselI_eq_besselIDeriv (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (Real.besselI ν) (besselIDeriv ν x) x :=
  Real.hasDerivAt_besselI ν hx

/-- At order `ν = 0`, `I_0'(x) = I_1(x)` for all `x ≠ 0`. -/
theorem hasDerivAt_besselI_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (Real.besselI 0) (Real.besselI 1 x) x := by
  simpa using Real.hasDerivAt_besselI 0 hx

/-- Second-order modified Bessel differential equation for `Real.besselI ν` at any `x ≠ 0`:
`x² I_ν''(x) + x I_ν'(x) - (x² + ν²) I_ν(x) = 0`. -/
theorem besselI_modified_ode (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselIDeriv ν)
      ((1 + ν ^ 2 / x ^ 2) * Real.besselI ν x - (1 / x) * besselIDeriv ν x) x := by
  have hd1 := Real.hasDerivAt_besselI (ν + 1) hx
  have hd0 := Real.hasDerivAt_besselI ν hx
  have hinv : HasDerivAt (fun t => ν / t) (-ν / x ^ 2) x := by
    have hfun : (fun t => ν / t) = (fun t => ν * t⁻¹) := by ext t; ring
    rw [hfun]
    refine ((hasDerivAt_id' x).inv hx |>.const_mul ν).congr_deriv ?_
    field_simp [hx]
  have hprod := hinv.mul hd0
  have hcomb : HasDerivAt (fun t => Real.besselI (ν + 1) t + (ν / t) * Real.besselI ν t)
      ((Real.besselI (ν + 1 + 1) x + (ν + 1) / x * Real.besselI (ν + 1) x) +
        ((-ν / x ^ 2) * Real.besselI ν x + (ν / x) *
          (Real.besselI (ν + 1) x + ν / x * Real.besselI ν x))) x :=
    hd1.add hprod
  have hrec := Real.besselI_sub_besselI (ν + 1) hx
  have hsub : ν + 1 - 1 = ν := by ring
  have hadd : ν + 1 + 1 = ν + 2 := by ring
  rw [hsub, hadd] at hrec
  have hI2 : Real.besselI (ν + 1 + 1) x =
      Real.besselI ν x - 2 * (ν + 1) / x * Real.besselI (ν + 1) x := by
    rw [hadd]; linarith
  have hfun_eq :
      (fun t => Real.besselI (ν + 1) t + (ν / t) * Real.besselI ν t) = besselIDeriv ν := by
    ext t; exact (besselIDeriv_def ν t).symm
  rw [hfun_eq] at hcomb
  refine hcomb.congr_deriv ?_
  rw [hI2]
  unfold besselIDeriv
  field_simp [hx]
  ring

/-- Special case `ν = 0` of the modified Bessel ODE: `I_1'(x) = I_0(x) - (1 / x) I_1(x)` for
`x ≠ 0`. -/
theorem hasDerivAt_besselI_one {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (Real.besselI 1) (Real.besselI 0 x - (1 / x) * Real.besselI 1 x) x := by
  have hd := Real.hasDerivAt_besselI 1 hx
  have hrec := Real.besselI_sub_besselI 1 hx
  have h12 : (1 + 1 : ℝ) = 2 := by norm_num
  norm_num at hrec
  refine hd.congr_deriv ?_
  rw [h12]
  field_simp [hx] at hrec ⊢
  linarith

/-- Closed-form leading-order pressure in the inner proliferative disc `r ∈ [0, R₀]` for the
logistic net growth rate `G(p) = 1 - p / p̄` (`eq: pressure leading order`):
`p₀(r) = p̄ (1 - (Ṙ₀ / √(μ p̄)) (I₀(r / √(μ p̄)) / I₁(R₀ / √(μ p̄))))`. -/
def innerLogisticLeadingPressure (mu pBar R₀ dR₀ r : ℝ) : ℝ :=
  let β := 1 / Real.sqrt (mu * pBar)
  pBar * (1 - (dR₀ * β) * (Real.besselI 0 (β * r) / Real.besselI 1 (β * R₀)))

theorem innerLogisticLeadingPressure_def (mu pBar R₀ dR₀ r : ℝ) :
    innerLogisticLeadingPressure mu pBar R₀ dR₀ r =
      let β := 1 / Real.sqrt (mu * pBar)
      pBar * (1 - (dR₀ * β) * (Real.besselI 0 (β * r) / Real.besselI 1 (β * R₀))) := by
  unfold innerLogisticLeadingPressure; rfl

/-- Verification that `innerLogisticLeadingPressure` satisfies the inner radial PDE
`-μ (p₀''(r) + (1/r) p₀'(r)) = 1 - p₀(r) / p̄` on `(0, R₀)` and the interface velocity
boundary condition `μ p₀'(R₀) = -Ṙ₀` (`eq: pressure leading order`). -/
theorem innerLogisticLeadingPressure_solves_ode {mu pBar R₀ dR₀ : ℝ}
    (hmu : 0 < mu) (hpBar : 0 < pBar) (hR₀ : 0 < R₀) :
    let β := 1 / Real.sqrt (mu * pBar)
    let dp₀ := fun r : ℝ =>
      -pBar * (dR₀ * β) * (β * Real.besselI 1 (β * r) / Real.besselI 1 (β * R₀))
    let d2p₀ := fun r : ℝ =>
      -pBar * (dR₀ * β) *
        (β ^ 2 * (Real.besselI 0 (β * r) - (1 / (β * r)) * Real.besselI 1 (β * r)) /
          Real.besselI 1 (β * R₀))
    (∀ {r : ℝ}, 0 < r →
      HasDerivAt (innerLogisticLeadingPressure mu pBar R₀ dR₀) (dp₀ r) r ∧
      HasDerivAt dp₀ (d2p₀ r) r ∧
      -mu * (d2p₀ r + (1 / r) * dp₀ r) =
        1 - innerLogisticLeadingPressure mu pBar R₀ dR₀ r / pBar) ∧
    mu * dp₀ R₀ = -dR₀ := by
  intro β dp₀ d2p₀
  have hsqrt : 0 < Real.sqrt (mu * pBar) := Real.sqrt_pos.mpr (mul_pos hmu hpBar)
  have hβ : 0 < β := one_div_pos.mpr hsqrt
  have hβR : 0 < β * R₀ := mul_pos hβ hR₀
  have hI1R : Real.besselI 1 (β * R₀) ≠ 0 :=
    (Real.besselI_pos (by norm_num) hβR).ne'
  have hβsq : β ^ 2 = 1 / (mu * pBar) := by
    dsimp [β]
    rw [div_pow, one_pow, Real.sq_sqrt (mul_pos hmu hpBar).le]
  refine ⟨?_, ?_⟩
  · intro r hr
    have hβr : 0 < β * r := mul_pos hβ hr
    have hdI0 : HasDerivAt (fun x => Real.besselI 0 (β * x)) (Real.besselI 1 (β * r) * β) r :=
      (hasDerivAt_besselI_zero hβr.ne').comp r
        (by simpa using (hasDerivAt_id' r).const_mul β)
    have hdp : HasDerivAt (innerLogisticLeadingPressure mu pBar R₀ dR₀) (dp₀ r) r := by
      unfold innerLogisticLeadingPressure
      dsimp only [dp₀]
      refine (((hdI0.div_const (Real.besselI 1 (β * R₀))).const_mul (dR₀ * β)).const_sub 1
        |>.const_mul pBar).congr_deriv ?_
      ring
    have hdI1 : HasDerivAt (fun x => Real.besselI 1 (β * x))
        ((Real.besselI 0 (β * r) - (1 / (β * r)) * Real.besselI 1 (β * r)) * β) r :=
      (hasDerivAt_besselI_one hβr.ne').comp r
        (by simpa using (hasDerivAt_id' r).const_mul β)
    have hd2p : HasDerivAt dp₀ (d2p₀ r) r := by
      dsimp only [dp₀, d2p₀]
      refine (((hdI1.const_mul β).div_const (Real.besselI 1 (β * R₀))).const_mul
        (-pBar * (dR₀ * β))).congr_deriv ?_
      ring
    have hode : -mu * (d2p₀ r + (1 / r) * dp₀ r) =
        1 - innerLogisticLeadingPressure mu pBar R₀ dR₀ r / pBar := by
      unfold innerLogisticLeadingPressure
      dsimp only [dp₀, d2p₀]
      have h1 :
          1 - (pBar * (1 - dR₀ * β * (Real.besselI 0 (β * r) / Real.besselI 1 (β * R₀)))) / pBar =
            dR₀ * β * (Real.besselI 0 (β * r) / Real.besselI 1 (β * R₀)) := by
        field_simp [hpBar.ne']
        ring
      rw [h1]
      have h2 : -mu * (-pBar * (dR₀ * β) *
          (β ^ 2 * (Real.besselI 0 (β * r) - 1 / (β * r) * Real.besselI 1 (β * r)) /
            Real.besselI 1 (β * R₀)) +
          1 / r * (-pBar * (dR₀ * β) * (β * Real.besselI 1 (β * r) / Real.besselI 1 (β * R₀)))) =
          (mu * pBar * β ^ 2) * (dR₀ * β * (Real.besselI 0 (β * r) / Real.besselI 1 (β * R₀))) := by
        field_simp [hβ.ne', hr.ne', hI1R]
        ring
      rw [h2, hβsq]
      field_simp [hmu.ne', hpBar.ne']
    exact ⟨hdp, hd2p, hode⟩
  · dsimp only [dp₀]
    have h1 : mu * (-pBar * (dR₀ * β) * (β * Real.besselI 1 (β * R₀) / Real.besselI 1 (β * R₀))) =
        -(mu * pBar * β ^ 2) * dR₀ := by
      field_simp [hI1R]
    rw [h1, hβsq]
    field_simp [hmu.ne', hpBar.ne']

/-- Explicit leading-order inner interface velocity `Ṙ₀` for logistic growth `G(p) = 1 - p / p̄`
(`eq: R0dot`). -/
def circularLogisticSpeed (mu nu pBar R₀ Rtilde₀ : ℝ) : ℝ :=
  let β := 1 / Real.sqrt (mu * pBar)
  1 / ((Real.besselI 0 (β * R₀) / (Real.besselI 1 (β * R₀) * Real.sqrt (mu * pBar))) +
    (R₀ / (nu * pBar)) * Real.log (Rtilde₀ / R₀))

theorem circularLogisticSpeed_def (mu nu pBar R₀ Rtilde₀ : ℝ) :
    circularLogisticSpeed mu nu pBar R₀ Rtilde₀ =
      let β := 1 / Real.sqrt (mu * pBar)
      1 / ((Real.besselI 0 (β * R₀) / (Real.besselI 1 (β * R₀) * Real.sqrt (mu * pBar))) +
        (R₀ / (nu * pBar)) * Real.log (Rtilde₀ / R₀)) := by
  unfold circularLogisticSpeed; rfl

/-- The leading-order circular interface speed `Ṙ₀` is strictly positive whenever `μ, ν, p̄ > 0`
and `0 < R₀ < R̃₀` (`main.tex:816`). -/
theorem circularLogisticSpeed_pos {mu nu pBar R₀ Rtilde₀ : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (hpBar : 0 < pBar) (hR₀ : 0 < R₀) (hRt : R₀ < Rtilde₀) :
    0 < circularLogisticSpeed mu nu pBar R₀ Rtilde₀ := by
  unfold circularLogisticSpeed
  dsimp only
  have hsqrt : 0 < Real.sqrt (mu * pBar) := Real.sqrt_pos.mpr (mul_pos hmu hpBar)
  have hβR : 0 < (1 / Real.sqrt (mu * pBar)) * R₀ := mul_pos (one_div_pos.mpr hsqrt) hR₀
  have hI0 : 0 < Real.besselI 0 ((1 / Real.sqrt (mu * pBar)) * R₀) :=
    Real.besselI_zero_left_pos _
  have hI1 : 0 < Real.besselI 1 ((1 / Real.sqrt (mu * pBar)) * R₀) :=
    Real.besselI_pos (by norm_num) hβR
  have hlog : 0 < Real.log (Rtilde₀ / R₀) := Real.log_pos ((one_lt_div hR₀).mpr hRt)
  have hden : 0 < Real.besselI 0 ((1 / Real.sqrt (mu * pBar)) * R₀) /
      (Real.besselI 1 ((1 / Real.sqrt (mu * pBar)) * R₀) * Real.sqrt (mu * pBar)) +
      (R₀ / (nu * pBar)) * Real.log (Rtilde₀ / R₀) := by
    positivity
  exact one_div_pos.mpr hden

/-- Continuity of leading-order pressure `p₀(R₀⁻) = p₀(R₀⁺)` uniquely determines `Ṙ₀` via
`circularLogisticSpeed` (`eq: R0dot`). -/
theorem circularLogisticSpeed_iff_pressure_match {mu nu pBar R₀ Rtilde₀ dR₀ : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (hpBar : 0 < pBar) (hR₀ : 0 < R₀) (hRt : R₀ < Rtilde₀) :
    innerLogisticLeadingPressure mu pBar R₀ dR₀ R₀ =
        outerLeadingPressure nu R₀ Rtilde₀ dR₀ R₀ ↔
      dR₀ = circularLogisticSpeed mu nu pBar R₀ Rtilde₀ := by
  rw [outerLeadingPressure_at_inner nu dR₀ R₀ Rtilde₀]
  unfold innerLogisticLeadingPressure circularLogisticSpeed
  dsimp only
  set s := Real.sqrt (mu * pBar)
  set β := 1 / s
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hmu hpBar)
  have hβR : 0 < β * R₀ := mul_pos (one_div_pos.mpr hs) hR₀
  have hI0 : 0 < Real.besselI 0 (β * R₀) := Real.besselI_zero_left_pos _
  have hI1 : 0 < Real.besselI 1 (β * R₀) := Real.besselI_pos (by norm_num) hβR
  have hlog : 0 < Real.log (Rtilde₀ / R₀) := Real.log_pos ((one_lt_div hR₀).mpr hRt)
  set D := Real.besselI 0 (β * R₀) / (Real.besselI 1 (β * R₀) * s) +
    (R₀ / (nu * pBar)) * Real.log (Rtilde₀ / R₀)
  have hD : 0 < D := by dsimp [D]; positivity
  have hrewrite : pBar * (1 - dR₀ * β * (Real.besselI 0 (β * R₀) / Real.besselI 1 (β * R₀))) -
      (R₀ * dR₀ / nu) * Real.log (Rtilde₀ / R₀) = pBar * (1 - dR₀ * D) := by
    dsimp [D, β]
    field_simp [hpBar.ne', hnu.ne', hs.ne', hI1.ne']
    ring
  constructor
  · intro heq
    have h0 : pBar * (1 - dR₀ * D) = 0 := by rw [← hrewrite, heq, sub_self]
    have h1 : 1 - dR₀ * D = 0 := (mul_eq_zero.mp h0).resolve_left hpBar.ne'
    field_simp [hD.ne'] at h1 ⊢
    linarith
  · intro hd
    rw [← sub_eq_zero, hrewrite, hd]
    field_simp [hD.ne']
    ring

end Papers.arxiv_2609_09043
