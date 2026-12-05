module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Hajji, Lars Sjöberg,
   "Electromagnetic Characterization of Magnetic Ring: Case of Circular Cross-Section Shape",
   arXiv:2606.18270 (v1), https://arxiv.org/abs/2606.18270. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_18270.Geometry

import PaperLib.Analysis.CylinderFunction.OrderAsymptotics
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Cylindrical Bessel Solutions, Non-Vanishing, Internal Fields, and Magnetic Flux

Formalizes Sections 4.4 and 4.5 (Eqs. 195–221 and L252) of `arXiv:2606.18270v1`:

1. **Order-0 radial Bessel ODE and Wronskian completeness (L195)**: verifies that
   `C₁ J₀(k ρ) + C₂ Y₀(k ρ)` solves the radial order-0 Bessel ODE on `Complex.slitPlane` (and
   globally on `ℝ` for `J₀`), computes the radial Lommel Wronskian, and proves Wronskian
   completeness for `C²` solutions on `(0, ∞)`.
2. **Singularity of `Y₀(k ρ)` as `ρ → 0⁺` (L195)**: proves `‖Y₀(k ρ)‖ → ∞` as `ρ → 0⁺` for
   `k ≠ 0` from the integer-order derivative series, forcing `C₂ = 0` for bounded solutions.
3. **Energy identity, boundary non-vanishing, and BVP uniqueness**: proves the
   integration-by-parts energy identity on `[0, a]`, deduces `J₀(z) ≠ 0` whenever `z² ∉ (0, ∞)`
   and hence unconditionally for physical core parameters (`ω, σ, a > 0`, `μ' > 0` or
   `μ' = 0, μ'' ≥ 0`), and establishes uniqueness for the radial boundary-value problem.
4. **Internal fields and Maxwell relations (Eqs. 199, 203, 206, L252)**: defines `H_surf`,
   `H_z(ρ)`, `B_z(ρ)`, and `E_φ(ρ)` and verifies the boundary condition, Ampère path integral,
   both radial Maxwell curl equations, and `k ↦ -k` sign invariance.
5. **Bessel integral identity and magnetic flux theorem (Eqs. 212–221)**: proves
   `∫₀ᵃ ρ J₀(k ρ) dρ = (a / k) J₁(k a)` and evaluates the 2D circular cross-sectional disk
   integral `Φ = ∫_{B(0, a)} B_z(‖z‖) dz` via polar coordinates.

All declarations are proved under standard Lean axioms (`#print axioms`).

## Source correspondence

* `main.tex`:
  * Section 4.4 (L195, Eqs. 199, 203, 206): `besselJ_zero_ode_radial`, `besselY_zero_ode_radial`,
    `eq_add_besselY_zero_of_ode_Ioi`, `tendsto_norm_besselY_zero_nhdsGT_zero`,
    `coeff_secondKind_eq_zero_of_bounded`, `bessel_energy_identity`,
    `besselJ_zero_ne_zero_of_sq_not_mem_Ioi`, `besselJ_zero_waveNumber_ne_zero`,
    `eq_besselJ_zero_div_of_ode_boundary`, `surfaceMagneticField`, `magneticFieldHz`,
    `magneticFluxDensityBz`, `magneticFieldHz_crossRadius`,
    `meanPathLength_mul_magneticFieldHz_crossRadius`.
  * Section 4.5 (Eqs. 212–221): `hasDerivAt_mul_besselJ_one`, `integral_mul_besselJ_zero`,
    `magneticFluxPhi`, `magneticFluxPhi_eq_two_pi_mul_integral`, `magneticFluxPhi_eq`.
  * Section 4.7 (L252): `inducedElectricFieldEphi`, `hasDerivAt_magneticFieldHz`,
    `hasDerivAt_mul_inducedElectricFieldEphi`.

## Formalization Notes

None for Sections 4.4–4.5.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18270

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### 1. General Order-0 Complex Bessel Solution & Wronskian Completeness -/

private lemma mul_ofReal_mem_slitPlane {k : ℂ} (hk : k ∈ Complex.slitPlane)
    {ρ : ℝ} (hρ : 0 < ρ) : k * (ρ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hk ⊢
  rcases hk with hre | him
  · left
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using mul_pos hre hρ
  · right
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using mul_ne_zero him hρ.ne'

private lemma hasDerivAt_radial_comp {f : ℂ → ℂ} {f' k : ℂ} {ρ : ℝ}
    (hf : HasDerivAt f f' (k * (ρ : ℂ))) :
    HasDerivAt (fun r : ℝ ↦ f (k * (r : ℂ))) (k * f') ρ := by
  have hline : HasDerivAt (fun w : ℂ ↦ k * w) k (ρ : ℂ) := by
    simpa using (hasDerivAt_id' (ρ : ℂ)).const_mul k
  simpa [Function.comp_def, mul_comm] using (hf.comp (ρ : ℂ) hline).comp_ofReal

private lemma deriv_deriv_radial_comp {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : AnalyticOnNhd ℂ f s) (k : ℂ) {ρ : ℝ} (hz : k * (ρ : ℂ) ∈ s) :
    deriv (fun r : ℝ ↦ f (k * (r : ℂ))) ρ = k * deriv f (k * (ρ : ℂ)) ∧
      deriv (deriv (fun r : ℝ ↦ f (k * (r : ℂ)))) ρ =
        k ^ 2 * deriv (deriv f) (k * (ρ : ℂ)) := by
  have hop : IsOpen {r : ℝ | k * (r : ℂ) ∈ s} :=
    hs.preimage (continuous_const.mul Complex.continuous_ofReal)
  have h1_mem (r : ℝ) (hr : k * (r : ℂ) ∈ s) :
      HasDerivAt (fun t : ℝ ↦ f (k * (t : ℂ))) (k * deriv f (k * (r : ℂ))) r :=
    hasDerivAt_radial_comp (hf (k * (r : ℂ)) hr).differentiableAt.hasDerivAt
  have hev : deriv (fun t : ℝ ↦ f (k * (t : ℂ))) =ᶠ[𝓝 ρ]
      fun r : ℝ ↦ k * deriv f (k * (r : ℂ)) := by
    filter_upwards [hop.mem_nhds hz] with r hr
    exact (h1_mem r hr).deriv
  have hd2 : HasDerivAt (fun r : ℝ ↦ k * deriv f (k * (r : ℂ)))
      (k * (k * deriv (deriv f) (k * (ρ : ℂ)))) ρ :=
    (hasDerivAt_radial_comp (hf (k * (ρ : ℂ)) hz).deriv.differentiableAt.hasDerivAt).const_mul k
  refine ⟨(h1_mem ρ hz).deriv, ?_⟩
  rw [(hd2.congr_of_eventuallyEq hev).deriv]
  ring

private lemma differentiableAt_deriv_besselJ_zero_radial (k : ℂ) (ρ : ℝ) :
    DifferentiableAt ℝ (deriv fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ))) ρ := by
  have hev : deriv (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ))) =
      fun r : ℝ ↦ k * deriv (Complex.besselJ 0) (k * (r : ℂ)) := by
    ext r
    simpa only [Int.cast_zero] using (deriv_deriv_radial_comp isOpen_univ
      (Complex.analyticOnNhd_besselJ_int 0) k (mem_univ _)).1
  rw [hev]
  have hA : AnalyticAt ℂ (Complex.besselJ 0) (k * (ρ : ℂ)) := by
    simpa only [Int.cast_zero] using
      Complex.analyticOnNhd_besselJ_int 0 (k * (ρ : ℂ)) (mem_univ _)
  exact (hasDerivAt_radial_comp hA.deriv.differentiableAt.hasDerivAt).const_mul k
    |>.differentiableAt

private lemma differentiableAt_deriv_besselY_zero_radial {k : ℂ} {ρ : ℝ}
    (hz : k * (ρ : ℂ) ∈ Complex.slitPlane) :
    DifferentiableAt ℝ (deriv fun r : ℝ ↦ Complex.besselY 0 (k * (r : ℂ))) ρ := by
  have hop : IsOpen {r : ℝ | k * (r : ℂ) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_const.mul Complex.continuous_ofReal)
  have hev : deriv (fun r : ℝ ↦ Complex.besselY 0 (k * (r : ℂ))) =ᶠ[𝓝 ρ]
      fun r : ℝ ↦ k * deriv (Complex.besselY 0) (k * (r : ℂ)) := by
    filter_upwards [hop.mem_nhds hz] with r hr
    exact (deriv_deriv_radial_comp Complex.isOpen_slitPlane (Complex.analyticOnNhd_besselY 0) k
      hr).1
  have hA := Complex.analyticOnNhd_besselY 0 (k * (ρ : ℂ)) hz
  exact ((hasDerivAt_radial_comp hA.deriv.differentiableAt.hasDerivAt).const_mul k)
    |>.congr_of_eventuallyEq hev |>.differentiableAt

/-- First radial derivative `(d/dρ) J₀(k ρ) = -k J₁(k ρ)` for all `k : ℂ` and `ρ : ℝ`. -/
theorem hasDerivAt_besselJ_zero_radial (k : ℂ) (ρ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ)))
      (-k * Complex.besselJ 1 (k * (ρ : ℂ))) ρ := by
  have hd : HasDerivAt (Complex.besselJ 0) (-Complex.besselJ 1 (k * (ρ : ℂ))) (k * (ρ : ℂ)) := by
    have h0 := Complex.hasDerivAt_besselJ_int 0 (k * (ρ : ℂ))
    have hneg := Complex.besselJ_neg_int 1 (k * (ρ : ℂ))
    simp only [Int.cast_one, zpow_one, neg_mul, one_mul] at hneg
    simp only [Int.cast_zero, zero_sub, zero_add] at h0
    rw [hneg] at h0
    exact h0.congr_deriv (by ring)
  simpa [mul_neg, neg_mul] using hasDerivAt_radial_comp hd

/-- First radial derivative `(d/dρ) Y₀(k ρ) = -k Y₁(k ρ)` when `k * ρ ∈ Complex.slitPlane`. -/
theorem hasDerivAt_besselY_zero_radial {k : ℂ} {ρ : ℝ}
    (hz : k * (ρ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun r : ℝ ↦ Complex.besselY 0 (k * (r : ℂ)))
      (-k * Complex.besselY 1 (k * (ρ : ℂ))) ρ := by
  have hd : HasDerivAt (Complex.besselY 0) (-Complex.besselY 1 (k * (ρ : ℂ))) (k * (ρ : ℂ)) := by
    simpa using Complex.hasDerivAt_besselY 0 hz
  simpa [mul_neg, neg_mul] using hasDerivAt_radial_comp hd

/-- Radial order-0 Bessel ODE for `J₀(k ρ)`: `ρ u'' + u' + k² ρ u = 0` for all `k : ℂ`,
`ρ : ℝ`. -/
theorem besselJ_zero_ode_radial (k : ℂ) (ρ : ℝ) :
    (ρ : ℂ) * deriv (deriv (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ)))) ρ +
        deriv (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ))) ρ +
        k ^ 2 * (ρ : ℂ) * Complex.besselJ 0 (k * (ρ : ℂ)) = 0 := by
  have hcomp := deriv_deriv_radial_comp isOpen_univ (Complex.analyticOnNhd_besselJ_int 0) k
    (ρ := ρ) (mem_univ _)
  simp only [Int.cast_zero] at hcomp
  rw [hcomp.1, hcomp.2]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rcases eq_or_ne ρ 0 with rfl | hρ
  · have hd0 : deriv (Complex.besselJ 0) 0 = 0 := by
      have h0 := (hasDerivAt_besselJ_zero_radial 1 0).deriv
      have h1 : deriv (fun r : ℝ ↦ Complex.besselJ 0 (1 * (r : ℂ))) 0 =
          1 * deriv (Complex.besselJ 0) 0 := by
        simpa using (deriv_deriv_radial_comp isOpen_univ (Complex.analyticOnNhd_besselJ_int 0) 1
          (ρ := 0) (mem_univ _)).1
      rw [h1, one_mul] at h0
      simpa [Complex.besselJ_zero] using h0
    simp [hd0]
  have hz0 : k * (ρ : ℂ) ≠ 0 := mul_ne_zero hk (Complex.ofReal_ne_zero.mpr hρ)
  have hode := Complex.sq_mul_deriv_deriv_besselJ_int_add 0 (k * (ρ : ℂ))
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hode
  have hdiv : (k * (ρ : ℂ)) * deriv (deriv (Complex.besselJ 0)) (k * (ρ : ℂ)) +
      deriv (Complex.besselJ 0) (k * (ρ : ℂ)) +
      (k * (ρ : ℂ)) * Complex.besselJ 0 (k * (ρ : ℂ)) = 0 := by
    apply mul_left_cancel₀ hz0
    linear_combination hode
  linear_combination k * hdiv

/-- Divided radial order-0 Bessel ODE for `J₀(k ρ)` at `ρ ≠ 0`: `u'' + u'/ρ + k² u = 0`. -/
theorem besselJ_zero_ode_radial_div (k : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (deriv (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ)))) ρ +
        deriv (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ))) ρ / (ρ : ℂ) +
        k ^ 2 * Complex.besselJ 0 (k * (ρ : ℂ)) = 0 := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  apply mul_left_cancel₀ hρc
  rw [mul_add, mul_add, mul_div_cancel₀ _ hρc, mul_zero]
  linear_combination besselJ_zero_ode_radial k ρ

/-- Radial order-0 Bessel ODE for `Y₀(k ρ)` on `Complex.slitPlane`: `ρ u'' + u' + k² ρ u = 0`. -/
theorem besselY_zero_ode_radial {k : ℂ} {ρ : ℝ} (hz : k * (ρ : ℂ) ∈ Complex.slitPlane) :
    (ρ : ℂ) * deriv (deriv (fun r : ℝ ↦ Complex.besselY 0 (k * (r : ℂ)))) ρ +
        deriv (fun r : ℝ ↦ Complex.besselY 0 (k * (r : ℂ))) ρ +
        k ^ 2 * (ρ : ℂ) * Complex.besselY 0 (k * (ρ : ℂ)) = 0 := by
  have hcomp := deriv_deriv_radial_comp Complex.isOpen_slitPlane (Complex.analyticOnNhd_besselY 0)
    k hz
  rw [hcomp.1, hcomp.2]
  have hz0 : k * (ρ : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hz
  have hode := Complex.sq_mul_deriv_deriv_besselY_add 0 hz
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hode
  have hdiv : (k * (ρ : ℂ)) * deriv (deriv (Complex.besselY 0)) (k * (ρ : ℂ)) +
      deriv (Complex.besselY 0) (k * (ρ : ℂ)) +
      (k * (ρ : ℂ)) * Complex.besselY 0 (k * (ρ : ℂ)) = 0 := by
    apply mul_left_cancel₀ hz0
    linear_combination hode
  linear_combination k * hdiv

/-- Divided radial order-0 Bessel ODE for `Y₀(k ρ)` on `Complex.slitPlane`. -/
theorem besselY_zero_ode_radial_div {k : ℂ} {ρ : ℝ} (hz : k * (ρ : ℂ) ∈ Complex.slitPlane) :
    deriv (deriv (fun r : ℝ ↦ Complex.besselY 0 (k * (r : ℂ)))) ρ +
        deriv (fun r : ℝ ↦ Complex.besselY 0 (k * (r : ℂ))) ρ / (ρ : ℂ) +
        k ^ 2 * Complex.besselY 0 (k * (ρ : ℂ)) = 0 := by
  have hρc : (ρ : ℂ) ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hz)
  apply mul_left_cancel₀ hρc
  rw [mul_add, mul_add, mul_div_cancel₀ _ hρc, mul_zero]
  linear_combination besselY_zero_ode_radial hz

private lemma hasDerivAt_ofReal_mul {g : ℝ → ℂ} {r : ℝ} (hg : DifferentiableAt ℝ g r) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) * g t) ((r : ℂ) * deriv g r + g r) r := by
  have hm := ((hasDerivAt_id' r).ofReal_comp).mul hg.hasDerivAt
  change HasDerivAt (fun t : ℝ ↦ (t : ℂ) * g t) _ r at hm
  exact hm.congr_deriv (by simp [add_comm])

/-- The general linear combination `u(ρ) = C₁ J₀(k ρ) + C₂ Y₀(k ρ)` satisfies the radial order-0
Bessel ODE on `Complex.slitPlane` (L195). -/
theorem bessel_zero_linearComb_ode_radial (C₁ C₂ k : ℂ) {ρ : ℝ}
    (hz : k * (ρ : ℂ) ∈ Complex.slitPlane) :
    let u : ℝ → ℂ := fun r ↦ C₁ * Complex.besselJ 0 (k * (r : ℂ)) +
      C₂ * Complex.besselY 0 (k * (r : ℂ))
    deriv (deriv u) ρ + deriv u ρ / (ρ : ℂ) + k ^ 2 * u ρ = 0 ∧
      deriv (fun r : ℝ ↦ (r : ℂ) * deriv u r) ρ + k ^ 2 * (ρ : ℂ) * u ρ = 0 := by
  intro u
  set j : ℝ → ℂ := fun r ↦ Complex.besselJ 0 (k * (r : ℂ))
  set y : ℝ → ℂ := fun r ↦ Complex.besselY 0 (k * (r : ℂ))
  have hop : IsOpen {r : ℝ | k * (r : ℂ) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_const.mul Complex.continuous_ofReal)
  have hu_deriv : deriv u =ᶠ[𝓝 ρ] fun r : ℝ ↦ C₁ * deriv j r + C₂ * deriv y r := by
    filter_upwards [hop.mem_nhds hz] with r hr
    exact (((hasDerivAt_besselJ_zero_radial k r).differentiableAt.hasDerivAt.const_mul C₁).add
      ((hasDerivAt_besselY_zero_radial hr).differentiableAt.hasDerivAt.const_mul C₂)).deriv
  have hj2 := differentiableAt_deriv_besselJ_zero_radial k ρ
  have hy2 := differentiableAt_deriv_besselY_zero_radial hz
  have hu_d1 : deriv u ρ = C₁ * deriv j ρ + C₂ * deriv y ρ := hu_deriv.eq_of_nhds
  have hu_d2 : deriv (deriv u) ρ = C₁ * deriv (deriv j) ρ + C₂ * deriv (deriv y) ρ :=
    (((hj2.hasDerivAt.const_mul C₁).add (hy2.hasDerivAt.const_mul C₂)).congr_of_eventuallyEq
      hu_deriv).deriv
  have hu_diff_d : DifferentiableAt ℝ (deriv u) ρ :=
    ((hj2.const_mul C₁).add (hy2.const_mul C₂)).congr_of_eventuallyEq hu_deriv
  have hu_prod : deriv (fun r : ℝ ↦ (r : ℂ) * deriv u r) ρ =
      (ρ : ℂ) * deriv (deriv u) ρ + deriv u ρ :=
    (hasDerivAt_ofReal_mul hu_diff_d).deriv
  have hρc : (ρ : ℂ) ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hz)
  have hdiv : deriv (deriv u) ρ + deriv u ρ / (ρ : ℂ) + k ^ 2 * u ρ = 0 := by
    rw [hu_d2, hu_d1]
    have hJ := besselJ_zero_ode_radial_div k (Complex.ofReal_ne_zero.mp hρc)
    have hY := besselY_zero_ode_radial_div hz
    linear_combination C₁ * hJ + C₂ * hY
  refine ⟨hdiv, ?_⟩
  rw [hu_prod]
  calc (ρ : ℂ) * deriv (deriv u) ρ + deriv u ρ + k ^ 2 * (ρ : ℂ) * u ρ
      = (ρ : ℂ) * (deriv (deriv u) ρ + deriv u ρ / (ρ : ℂ) + k ^ 2 * u ρ) := by
          field_simp [hρc]
    _ = 0 := by rw [hdiv, mul_zero]

/-- Radial Lommel Wronskian `ρ (J₀(k ρ) (Y₀(k ρ))' - (J₀(k ρ))' Y₀(k ρ)) = 2 / π` on
`Complex.slitPlane`. -/
theorem bessel_zero_wronskian_radial {k : ℂ} {ρ : ℝ}
    (hz : k * (ρ : ℂ) ∈ Complex.slitPlane) :
    (ρ : ℂ) * (Complex.besselJ 0 (k * (ρ : ℂ)) *
          deriv (fun r : ℝ ↦ Complex.besselY 0 (k * (r : ℂ))) ρ -
        deriv (fun r : ℝ ↦ Complex.besselJ 0 (k * (r : ℂ))) ρ *
          Complex.besselY 0 (k * (ρ : ℂ))) = 2 / (Real.pi : ℂ) := by
  have hk : k ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hz)
  have hρc : (ρ : ℂ) ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hz)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [(hasDerivAt_besselJ_zero_radial k ρ).deriv, (hasDerivAt_besselY_zero_radial hz).deriv]
  have hW := Complex.besselJ_mul_besselY_sub 0 hz
  simp only [zero_add] at hW
  calc (ρ : ℂ) * (Complex.besselJ 0 (k * (ρ : ℂ)) * (-k * Complex.besselY 1 (k * (ρ : ℂ))) -
        (-k * Complex.besselJ 1 (k * (ρ : ℂ))) * Complex.besselY 0 (k * (ρ : ℂ)))
      = -k * (ρ : ℂ) * (Complex.besselJ 0 (k * (ρ : ℂ)) * Complex.besselY 1 (k * (ρ : ℂ)) -
          Complex.besselJ 1 (k * (ρ : ℂ)) * Complex.besselY 0 (k * (ρ : ℂ))) := by ring
    _ = -k * (ρ : ℂ) * (-2 / (Real.pi * (k * (ρ : ℂ)))) := by rw [hW]
    _ = 2 / (Real.pi : ℂ) := by field_simp [hk, hρc, hpi]

/-- **Wronskian completeness on `(0, ∞)` (L195)**: for `k ∈ Complex.slitPlane`, every
`ContDiffOn ℝ 2 u (Set.Ioi 0)` solving `ρ u'' + u' + k² ρ u = 0` on `(0, ∞)` is a linear
combination `C₁ J₀(k ρ) + C₂ Y₀(k ρ)` on `(0, ∞)`. -/
theorem eq_add_besselY_zero_of_ode_Ioi {u : ℝ → ℂ} {k : ℂ} (hk : k ∈ Complex.slitPlane)
    (hu : ContDiffOn ℝ 2 u (Set.Ioi 0))
    (hode : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      (ρ : ℂ) * deriv (deriv u) ρ + deriv u ρ + k ^ 2 * (ρ : ℂ) * u ρ = 0) :
    ∃ C₁ C₂ : ℂ, ∀ ρ ∈ Set.Ioi (0 : ℝ),
      u ρ = C₁ * Complex.besselJ 0 (k * (ρ : ℂ)) + C₂ * Complex.besselY 0 (k * (ρ : ℂ)) := by
  set j : ℝ → ℂ := fun r ↦ Complex.besselJ 0 (k * (r : ℂ))
  set y : ℝ → ℂ := fun r ↦ Complex.besselY 0 (k * (r : ℂ))
  set w₁ : ℝ → ℂ := fun r ↦ (r : ℂ) * (u r * deriv y r - deriv u r * y r)
  set w₂ : ℝ → ℂ := fun r ↦ (r : ℂ) * (j r * deriv u r - deriv j r * u r)
  have hu_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ u r := fun r hr ↦
    (hu.differentiableOn (by simp) r hr).differentiableAt (isOpen_Ioi.mem_nhds hr)
  have hu'_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv u) r := fun r hr ↦
    ((hu.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).differentiableOn
      (by simp) r hr).differentiableAt (isOpen_Ioi.mem_nhds hr)
  have hw₁_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt w₁ 0 r := fun r hr ↦ by
    have hkr := mul_ofReal_mem_slitPlane hk hr
    have hp1 := hasDerivAt_ofReal_mul (differentiableAt_deriv_besselY_zero_radial hkr)
    have hp2 := hasDerivAt_ofReal_mul (hu'_diff r hr)
    have hy_d := (hasDerivAt_besselY_zero_radial hkr).differentiableAt.hasDerivAt
    have hmul := ((hu_diff r hr).hasDerivAt.mul hp1).sub (hp2.mul hy_d)
    change HasDerivAt (fun t : ℝ ↦ u t * ((t : ℂ) * deriv y t) - ((t : ℂ) * deriv u t) * y t)
      _ r at hmul
    have hmain : HasDerivAt w₁ _ r :=
      hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp [w₁]; ring)
    refine hmain.congr_deriv ?_
    linear_combination u r * besselY_zero_ode_radial hkr - y r * hode r hr
  have hw₂_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt w₂ 0 r := fun r hr ↦ by
    have hp1 := hasDerivAt_ofReal_mul (hu'_diff r hr)
    have hp2 := hasDerivAt_ofReal_mul (differentiableAt_deriv_besselJ_zero_radial k r)
    have hj_d := (hasDerivAt_besselJ_zero_radial k r).differentiableAt.hasDerivAt
    have hmul := (hj_d.mul hp1).sub (hp2.mul (hu_diff r hr).hasDerivAt)
    change HasDerivAt (fun t : ℝ ↦ j t * ((t : ℂ) * deriv u t) - ((t : ℂ) * deriv j t) * u t)
      _ r at hmul
    have hmain : HasDerivAt w₂ _ r :=
      hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp [w₂]; ring)
    refine hmain.congr_deriv ?_
    linear_combination j r * hode r hr - u r * besselJ_zero_ode_radial k r
  refine ⟨(Real.pi / 2 : ℂ) * w₁ 1, (Real.pi / 2 : ℂ) * w₂ 1, fun ρ hρ ↦ ?_⟩
  have hsub : Set.uIcc (1 : ℝ) ρ ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦
    lt_of_lt_of_le (lt_min one_pos hρ) ht.1
  have hw₁_eq : w₁ ρ = w₁ 1 := sub_eq_zero.mp (by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hw₁_deriv t (hsub ht)) intervalIntegrable_const).symm)
  have hw₂_eq : w₂ ρ = w₂ 1 := sub_eq_zero.mp (by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hw₂_deriv t (hsub ht)) intervalIntegrable_const).symm)
  have hW := bessel_zero_wronskian_radial (mul_ofReal_mem_slitPlane hk hρ)
  have halg : u ρ * ((ρ : ℂ) * (j ρ * deriv y ρ - deriv j ρ * y ρ)) =
      j ρ * w₁ ρ + y ρ * w₂ ρ := by
    dsimp [w₁, w₂]; ring
  rw [hW, hw₁_eq, hw₂_eq] at halg
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change u ρ * (2 / (Real.pi : ℂ)) =
    Complex.besselJ 0 (k * (ρ : ℂ)) * w₁ 1 + Complex.besselY 0 (k * (ρ : ℂ)) * w₂ 1 at halg
  have hsol : u ρ = (u ρ * (2 / (Real.pi : ℂ))) * ((Real.pi : ℂ) / 2) := by
    field_simp [hpi]
  rw [hsol, halg]; ring

/-! ### 2. Singularity of `Y₀(k ρ)` as `ρ → 0⁺` -/

/-- Integer-order evaluation `Y₀(z) = (2 / π) ∂_ν J_ν(z)|_{ν = 0}` for `z ≠ 0`. -/
theorem besselY_zero_eq_two_div_pi_mul_deriv_order {z : ℂ} (hz : z ≠ 0) :
    Complex.besselY 0 z = (2 / (Real.pi : ℂ)) * deriv (fun κ : ℂ ↦ Complex.besselJ κ z) 0 := by
  have h := Complex.besselY_intCast 0 hz
  simp only [Int.cast_zero, zpow_zero, neg_zero, one_mul] at h
  rw [h]; ring

private lemma harmonic_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  have hrat : harmonic n ≤ (n : ℚ) := by
    rw [harmonic]
    calc ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℚ)⁻¹
        ≤ ∑ _ ∈ Finset.range n, (1 : ℚ) := Finset.sum_le_sum fun i _ ↦
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ i.zero_le)
      _ = n := by simp
  exact_mod_cast hrat

private lemma harmonic_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  exact_mod_cast (by rw [harmonic]; exact Finset.sum_nonneg fun i _ ↦ by positivity : (0 : ℚ) ≤ _)

private lemma besselY_zero_series_split {z : ℂ} (hz : z ≠ 0) (hle : ‖z / 2‖ ≤ 1) :
    ∃ T : ℂ, deriv (fun κ : ℂ ↦ Complex.besselJ κ z) 0 =
        Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ) + T ∧
      ‖T‖ ≤ (1 + Real.pi + |Real.eulerMascheroniConstant| + 1) * Real.exp 1 := by
  set γ : ℝ := Real.eulerMascheroniConstant
  set r : ℝ := ‖z / 2‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (div_ne_zero hz two_ne_zero)
  have htail := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_deriv_order_besselJ_natCast hz 0)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero, zero_add, one_mul,
    Nat.factorial_zero, Nat.cast_one, mul_one, div_one, harmonic_zero, Rat.cast_zero,
    sub_zero, Nat.cast_zero] at htail
  set T : ℂ := ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * (z / 2) ^ (2 * (m + 1) + 0) /
    ((((m + 1).factorial : ℂ) * ((m + 1 + 0).factorial : ℂ))) *
    (Complex.log (z / 2) + (γ : ℂ) - harmonic (m + 1 + 0))
  refine ⟨T, by linear_combination -htail.tsum_eq, ?_⟩
  have hlog_bound : ‖Complex.log (z / 2)‖ ≤ |Real.log r| + Real.pi := by
    have hre : (Complex.log (z / 2)).re = Real.log r := Complex.log_re (z / 2)
    have him : |(Complex.log (z / 2)).im| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩
    calc ‖Complex.log (z / 2)‖
        = ‖((Complex.log (z / 2)).re : ℂ) + ((Complex.log (z / 2)).im : ℂ) * Complex.I‖ := by
          rw [Complex.re_add_im]
      _ ≤ |(Complex.log (z / 2)).re| + |(Complex.log (z / 2)).im| :=
          (norm_add_le _ _).trans_eq (by simp)
      _ ≤ |Real.log r| + Real.pi := by rw [hre]; gcongr
  have hr_log : r ^ 2 * |Real.log r| ≤ 1 := by
    have h1 : Real.log (1 / r) ≤ 1 / r - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hr_pos)
    have h3 : |Real.log r| = Real.log (1 / r) := by
      rw [abs_of_nonpos (Real.log_nonpos hr_pos.le hle), one_div, Real.log_inv]
    calc r ^ 2 * |Real.log r| ≤ r ^ 2 * (1 / r) := by gcongr; linarith
      _ = r := by field_simp [hr_pos.ne']
      _ ≤ 1 := hle
  have hexp : HasSum (fun m : ℕ ↦ (1 : ℝ) / (m.factorial : ℝ)) (Real.exp 1) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  have hdom : HasSum (fun m : ℕ ↦ (r ^ 2 * (‖Complex.log (z / 2)‖ + |γ| + 1)) *
        ((1 : ℝ) / (m.factorial : ℝ)))
      ((r ^ 2 * (‖Complex.log (z / 2)‖ + |γ| + 1)) * Real.exp 1) :=
    hexp.mul_left _
  have hterm_le (m : ℕ) :
      ‖(-1 : ℂ) ^ (m + 1) * (z / 2) ^ (2 * (m + 1) + 0) /
          ((((m + 1).factorial : ℂ) * ((m + 1 + 0).factorial : ℂ))) *
          (Complex.log (z / 2) + (γ : ℂ) - harmonic (m + 1 + 0))‖ ≤
        (r ^ 2 * (‖Complex.log (z / 2)‖ + |γ| + 1)) * ((1 : ℝ) / (m.factorial : ℝ)) := by
    have hpow_le : r ^ (2 * (m + 1)) ≤ r ^ 2 := by
      rw [mul_add, mul_one, pow_add]
      exact mul_le_of_le_one_left (sq_nonneg r) (pow_le_one₀ hr_pos.le hle)
    have hharm : ‖Complex.log (z / 2) + (γ : ℂ) - harmonic (m + 1)‖ ≤
        ‖Complex.log (z / 2)‖ + |γ| + (m + 1 : ℝ) := by
      have hhn : ‖(harmonic (m + 1) : ℂ)‖ ≤ (m + 1 : ℝ) := by
        rw [Complex.norm_ratCast, abs_of_nonneg (harmonic_nonneg (m + 1))]
        simpa only [Nat.cast_add, Nat.cast_one] using harmonic_le_nat (m + 1)
      calc ‖Complex.log (z / 2) + (γ : ℂ) - (harmonic (m + 1) : ℂ)‖
          ≤ ‖Complex.log (z / 2)‖ + ‖(γ : ℂ)‖ + ‖(harmonic (m + 1) : ℂ)‖ :=
            (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ ‖Complex.log (z / 2)‖ + |γ| + (m + 1 : ℝ) := by
            rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have hfac1 : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
      calc (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.le_succ m)
        _ ≤ ((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ) :=
            le_mul_of_one_le_right (by positivity) h1
    have hfac2 : ((m + 1 : ℝ) * (m.factorial : ℝ)) ≤
        ((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ) := by
      have hnat : (m + 1) * m.factorial ≤ (m + 1).factorial * (m + 1).factorial := by
        rw [← Nat.factorial_succ]
        exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      exact_mod_cast hnat
    have hfrac : (‖Complex.log (z / 2)‖ + |γ| + (m + 1 : ℝ)) /
          (((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) ≤
        (‖Complex.log (z / 2)‖ + |γ| + 1) * ((1 : ℝ) / (m.factorial : ℝ)) := by
      rw [add_div]
      have hA : (‖Complex.log (z / 2)‖ + |γ|) /
            (((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) ≤
          (‖Complex.log (z / 2)‖ + |γ|) / (m.factorial : ℝ) := by gcongr
      have hB : (m + 1 : ℝ) / (((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) ≤
          (1 : ℝ) / (m.factorial : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact hfac2
      linarith [show ((‖Complex.log (z / 2)‖ + |γ|) / (m.factorial : ℝ) +
        1 / (m.factorial : ℝ)) =
        (‖Complex.log (z / 2)‖ + |γ| + 1) * ((1 : ℝ) / (m.factorial : ℝ)) by ring]
    have hnorm_lhs :
        ‖(-1 : ℂ) ^ (m + 1) * (z / 2) ^ (2 * (m + 1) + 0) /
            ((((m + 1).factorial : ℂ) * ((m + 1 + 0).factorial : ℂ))) *
            (Complex.log (z / 2) + (γ : ℂ) - harmonic (m + 1 + 0))‖ =
          r ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) *
            ‖Complex.log (z / 2) + (γ : ℂ) - harmonic (m + 1)‖ := by
      simp only [Nat.add_zero]
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, norm_mul, Complex.norm_natCast]
    rw [hnorm_lhs]
    calc r ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) *
          ‖Complex.log (z / 2) + (γ : ℂ) - harmonic (m + 1)‖
        ≤ r ^ 2 * ((‖Complex.log (z / 2)‖ + |γ| + (m + 1 : ℝ)) /
            (((m + 1).factorial : ℝ) * ((m + 1).factorial : ℝ))) := by
          rw [mul_div_assoc', div_mul_eq_mul_div]; gcongr
      _ ≤ r ^ 2 * ((‖Complex.log (z / 2)‖ + |γ| + 1) * ((1 : ℝ) / (m.factorial : ℝ))) := by
          gcongr
      _ = (r ^ 2 * (‖Complex.log (z / 2)‖ + |γ| + 1)) * ((1 : ℝ) / (m.factorial : ℝ)) := by
          ring
  have hsumm : Summable fun m : ℕ ↦ ‖(-1 : ℂ) ^ (m + 1) * (z / 2) ^ (2 * (m + 1) + 0) /
      ((((m + 1).factorial : ℂ) * ((m + 1 + 0).factorial : ℂ))) *
      (Complex.log (z / 2) + (γ : ℂ) - harmonic (m + 1 + 0))‖ :=
    hdom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have h1 : ‖T‖ ≤ (r ^ 2 * (‖Complex.log (z / 2)‖ + |γ| + 1)) * Real.exp 1 :=
    (norm_tsum_le_tsum_norm hsumm).trans
      ((hsumm.tsum_le_tsum hterm_le hdom.summable).trans hdom.tsum_eq.le)
  have h2 : r ^ 2 * (‖Complex.log (z / 2)‖ + |γ| + 1) ≤ 1 + Real.pi + |γ| + 1 := by
    calc r ^ 2 * (‖Complex.log (z / 2)‖ + |γ| + 1)
        ≤ r ^ 2 * (|Real.log r| + Real.pi + |γ| + 1) := by gcongr
      _ = r ^ 2 * |Real.log r| + r ^ 2 * (Real.pi + |γ| + 1) := by ring
      _ ≤ 1 + 1 * (Real.pi + |γ| + 1) := by gcongr; exact pow_le_one₀ hr_pos.le hle
      _ = 1 + Real.pi + |γ| + 1 := by ring
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le)

/-- Singularity of `Y₀(k ρ)` at the center `ρ = 0`: `‖Y₀(k ρ)‖ → ∞` as `ρ → 0⁺` whenever `k ≠ 0`
(L195). -/
theorem tendsto_norm_besselY_zero_nhdsGT_zero {k : ℂ} (hk : k ≠ 0) :
    Filter.Tendsto (fun ρ : ℝ ↦ ‖Complex.besselY 0 (k * (ρ : ℂ))‖) (𝓝[>] 0) Filter.atTop := by
  set γ : ℝ := Real.eulerMascheroniConstant
  set C₀ : ℝ := (1 + Real.pi + |γ| + 1) * Real.exp 1
  have hlow : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      (2 / Real.pi) * (|Real.log (‖k‖ * ρ / 2)| - |γ| - C₀) ≤
        ‖Complex.besselY 0 (k * (ρ : ℂ))‖ := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos two_pos (norm_pos_iff.mpr hk))] with ρ ⟨hρ_pos, hρ_lt⟩
    set z : ℂ := k * (ρ : ℂ)
    have hz : z ≠ 0 := mul_ne_zero hk (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
    have hr_eq : ‖z / 2‖ = ‖k‖ * ρ / 2 := by
      simp [z, Real.norm_of_nonneg hρ_pos.le]
    have hle : ‖z / 2‖ ≤ 1 := by
      rw [hr_eq, div_le_one two_pos]
      calc ‖k‖ * ρ ≤ ‖k‖ * (2 / ‖k‖) := by gcongr
        _ = 2 := mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hk)
    obtain ⟨T, hT_eq, hT_bound⟩ := besselY_zero_series_split hz hle
    have hlog_re_lb : |Real.log (‖k‖ * ρ / 2)| ≤ ‖Complex.log (z / 2)‖ := by
      rw [← hr_eq, ← Complex.log_re (z / 2)]
      exact Complex.abs_re_le_norm _
    have htri1 : ‖Complex.log (z / 2)‖ - |γ| ≤ ‖Complex.log (z / 2) + (γ : ℂ)‖ := by
      have h := norm_add_le (Complex.log (z / 2) + (γ : ℂ)) (-(γ : ℂ))
      rw [add_neg_cancel_right, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h
      linarith
    have htri2 : ‖Complex.log (z / 2) + (γ : ℂ)‖ - ‖T‖ ≤
        ‖Complex.log (z / 2) + (γ : ℂ) + T‖ := by
      have h := norm_add_le (Complex.log (z / 2) + (γ : ℂ) + T) (-T)
      rw [add_neg_cancel_right, norm_neg] at h
      linarith
    rw [besselY_zero_eq_two_div_pi_mul_deriv_order hz, hT_eq, norm_mul, norm_div,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have harg_tend : Filter.Tendsto (fun ρ : ℝ ↦ ‖k‖ * ρ / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((by fun_prop :
      Continuous fun ρ : ℝ ↦ ‖k‖ * ρ / 2).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun ρ hρ ↦
        div_pos (mul_pos (norm_pos_iff.mpr hk) hρ) two_pos⟩
  have hlog_tend : Filter.Tendsto (fun ρ : ℝ ↦ |Real.log (‖k‖ * ρ / 2)|) (𝓝[>] 0) Filter.atTop :=
    tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp harg_tend)
  exact Filter.tendsto_atTop_mono' _ hlow (Filter.Tendsto.const_mul_atTop (by positivity)
    ((hlog_tend.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds))

/-- If `C₁ J₀(k ρ) + C₂ Y₀(k ρ)` is bounded on `(0, δ)` (`δ > 0`) and `k ≠ 0`, then `C₂ = 0`
(L195). -/
theorem coeff_secondKind_eq_zero_of_bounded {C₁ C₂ k : ℂ} {δ : ℝ} (hδ : 0 < δ) (hk : k ≠ 0)
    (hbdd : ∃ M : ℝ, ∀ ρ ∈ Set.Ioo 0 δ,
      ‖C₁ * Complex.besselJ 0 (k * (ρ : ℂ)) + C₂ * Complex.besselY 0 (k * (ρ : ℂ))‖ ≤ M) :
    C₂ = 0 := by
  by_contra hC₂
  obtain ⟨M, hM⟩ := hbdd
  have hJ_cont : Continuous (fun ρ : ℝ ↦ Complex.besselJ 0 (k * (ρ : ℂ))) := by
    have hJ : Continuous (Complex.besselJ 0) := by
      simpa only [Int.cast_zero] using (Complex.analyticOnNhd_besselJ_int 0).continuous
    exact hJ.comp (continuous_const.mul Complex.continuous_ofReal)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_cont.continuousOn
  have hY_bdd : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ‖Complex.besselY 0 (k * (ρ : ℂ))‖ ≤ (M + ‖C₁‖ * M₁) / ‖C₂‖ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
    have htri : ‖C₂ * Complex.besselY 0 (k * (ρ : ℂ))‖ ≤ M + ‖C₁‖ * M₁ := by
      calc ‖C₂ * Complex.besselY 0 (k * (ρ : ℂ))‖
          = ‖(C₁ * Complex.besselJ 0 (k * (ρ : ℂ)) + C₂ * Complex.besselY 0 (k * (ρ : ℂ))) -
              C₁ * Complex.besselJ 0 (k * (ρ : ℂ))‖ := by ring_nf
        _ ≤ ‖C₁ * Complex.besselJ 0 (k * (ρ : ℂ)) + C₂ * Complex.besselY 0 (k * (ρ : ℂ))‖ +
              ‖C₁‖ * ‖Complex.besselJ 0 (k * (ρ : ℂ))‖ :=
            (norm_sub_le _ _).trans (by rw [norm_mul])
        _ ≤ M + ‖C₁‖ * M₁ := by
          gcongr
          · exact hM ρ hρ
          · exact hM₁ ρ (Ioo_subset_Icc_self hρ)
    rw [norm_mul] at htri
    exact (le_div_iff₀' (norm_pos_iff.mpr hC₂)).mpr htri
  obtain ⟨_, hle, hgt⟩ := (hY_bdd.and
    ((tendsto_norm_besselY_zero_nhdsGT_zero hk).eventually_gt_atTop
      ((M + ‖C₁‖ * M₁) / ‖C₂‖))).exists
  linarith

/-! ### 3. Energy Identity, Uniqueness, and Non-Vanishing of `J₀(k a)` -/

/-- Integration-by-parts energy identity (`derivWithin` boundary form) on `[0, a]` (`a > 0`) for
any `ContDiffOn ℝ 2 u (Icc 0 a)` solving `(ρ u')' + k² ρ u = 0` on `(0, a)`. -/
theorem bessel_energy_identity_within {u : ℝ → ℂ} {k : ℂ} {a : ℝ} (ha : 0 < a)
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 a))
    (hode : ∀ ρ ∈ Set.Ioo 0 a,
      deriv (fun r : ℝ ↦ (r : ℂ) * deriv u r) ρ + k ^ 2 * (ρ : ℂ) * u ρ = 0) :
    (a : ℂ) * derivWithin u (Set.Icc 0 a) a * starRingEnd ℂ (u a) =
      (∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * ((‖deriv u ρ‖ ^ 2 : ℝ) : ℂ)) -
        k ^ 2 * ∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * ((‖u ρ‖ ^ 2 : ℝ) : ℂ) := by
  set v : ℝ → ℂ := derivWithin u (Set.Icc 0 a)
  have hv : ContDiffOn ℝ 1 v (Set.Icc 0 a) :=
    hu.derivWithin (uniqueDiffOn_Icc ha) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hu_cont : ContinuousOn u (Set.Icc 0 a) := hu.continuousOn
  have hv_cont : ContinuousOn v (Set.Icc 0 a) := hv.continuousOn
  set F : ℝ → ℂ := fun ρ ↦ (ρ : ℂ) * v ρ * starRingEnd ℂ (u ρ)
  have hF_cont : ContinuousOn F (Set.Icc 0 a) :=
    (Complex.continuous_ofReal.continuousOn.mul hv_cont).mul
      (Complex.continuous_conj.comp_continuousOn hu_cont)
  have hF_deriv : ∀ ρ ∈ Set.Ioo 0 a,
      HasDerivAt F ((ρ : ℂ) * ((‖v ρ‖ ^ 2 : ℝ) : ℂ) -
        k ^ 2 * (ρ : ℂ) * ((‖u ρ‖ ^ 2 : ℝ) : ℂ)) ρ := by
    intro ρ hρ
    have hu_diff : DifferentiableAt ℝ u ρ :=
      (hu.differentiableOn (by simp) ρ (Ioo_subset_Icc_self hρ)).differentiableAt
        (Icc_mem_nhds hρ.1 hρ.2)
    have hu'_diff : DifferentiableAt ℝ (deriv u) ρ :=
      (((hu.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
        (by norm_num)).differentiableOn (by simp) ρ hρ).differentiableAt
        (isOpen_Ioo.mem_nhds hρ)
    have hv_ev : v =ᶠ[𝓝 ρ] deriv u := by
      filter_upwards [isOpen_Ioo.mem_nhds hρ] with r hr
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
    have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * deriv u r) (-k ^ 2 * (ρ : ℂ) * u ρ) ρ := by
      refine (hasDerivAt_ofReal_mul hu'_diff).congr_deriv ?_
      have hd_eq := (hasDerivAt_ofReal_mul hu'_diff).deriv
      linear_combination -hd_eq + hode ρ hρ
    have h2 : HasDerivAt (fun r : ℝ ↦ starRingEnd ℂ (u r)) (starRingEnd ℂ (deriv u ρ)) ρ :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt ρ hu_diff.hasDerivAt
    have hF_ev : F =ᶠ[𝓝 ρ] fun r : ℝ ↦ ((r : ℂ) * deriv u r) * starRingEnd ℂ (u r) := by
      filter_upwards [hv_ev] with r hr; simp only [F, hr]
    refine (h1.mul h2).congr_of_eventuallyEq hF_ev |>.congr_deriv ?_
    have hcu : u ρ * starRingEnd ℂ (u ρ) = ((‖u ρ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcv : v ρ * starRingEnd ℂ (v ρ) = ((‖v ρ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← hv_ev.eq_of_nhds]
    linear_combination -k ^ 2 * (ρ : ℂ) * hcu + (ρ : ℂ) * hcv
  have hg1_int : IntervalIntegrable (fun ρ : ℝ ↦ (ρ : ℂ) * ((‖v ρ‖ ^ 2 : ℝ) : ℂ)) volume 0 a :=
    (Complex.continuous_ofReal.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      ((hv_cont.norm).pow 2))).intervalIntegrable_of_Icc ha.le
  have hg2_int : IntervalIntegrable (fun ρ : ℝ ↦ k ^ 2 * (ρ : ℂ) * ((‖u ρ‖ ^ 2 : ℝ) : ℂ))
      volume 0 a :=
    ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((hu_cont.norm).pow 2))).intervalIntegrable_of_Icc ha.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hF_cont hF_deriv
    (hg1_int.sub hg2_int)
  rw [intervalIntegral.integral_sub hg1_int hg2_int, show F 0 = 0 by simp [F], sub_zero] at hftc
  have hI1 : ∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * ((‖v ρ‖ ^ 2 : ℝ) : ℂ) =
      ∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * ((‖deriv u ρ‖ ^ 2 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := a))] with ρ hρ hmem
    rw [Set.uIoc_of_le ha.le] at hmem
    rw [show v ρ = deriv u ρ from derivWithin_of_mem_nhds
      (Icc_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 hρ))]
  have hI2 : ∫ ρ in (0 : ℝ)..a, k ^ 2 * (ρ : ℂ) * ((‖u ρ‖ ^ 2 : ℝ) : ℂ) =
      k ^ 2 * ∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * ((‖u ρ‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hI1, hI2] at hftc
  exact hftc.symm

/-- **Integration-by-parts energy identity** on `[0, a]` (`a > 0`): for
`ContDiffOn ℝ 2 u (Icc 0 a)` differentiable at `a` and solving `(ρ u')' + k² ρ u = 0` on `(0, a)`,
`a u'(a) conj(u(a)) = ∫₀ᵃ ρ |u'(ρ)|² dρ - k² ∫₀ᵃ ρ |u(ρ)|² dρ`. -/
theorem bessel_energy_identity {u : ℝ → ℂ} {k : ℂ} {a : ℝ} (ha : 0 < a)
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 a)) (hua : DifferentiableAt ℝ u a)
    (hode : ∀ ρ ∈ Set.Ioo 0 a,
      deriv (fun r : ℝ ↦ (r : ℂ) * deriv u r) ρ + k ^ 2 * (ρ : ℂ) * u ρ = 0) :
    (a : ℂ) * deriv u a * starRingEnd ℂ (u a) =
      (∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * ((‖deriv u ρ‖ ^ 2 : ℝ) : ℂ)) -
        k ^ 2 * ∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * ((‖u ρ‖ ^ 2 : ℝ) : ℂ) := by
  have hdw : derivWithin u (Set.Icc 0 a) a = deriv u a :=
    hua.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha a ⟨ha.le, le_rfl⟩)
  simpa only [hdw] using bessel_energy_identity_within ha hu hode

/-- Energy identity variant taking the expanded ODE `ρ u'' + u' + k² ρ u = 0` on `(0, a)`. -/
theorem bessel_energy_identity_of_ode {u : ℝ → ℂ} {k : ℂ} {a : ℝ} (ha : 0 < a)
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 a)) (hua : DifferentiableAt ℝ u a)
    (hode : ∀ ρ ∈ Set.Ioo 0 a,
      (ρ : ℂ) * deriv (deriv u) ρ + deriv u ρ + k ^ 2 * (ρ : ℂ) * u ρ = 0) :
    (a : ℂ) * deriv u a * starRingEnd ℂ (u a) =
      (∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * ((‖deriv u ρ‖ ^ 2 : ℝ) : ℂ)) -
        k ^ 2 * ∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * ((‖u ρ‖ ^ 2 : ℝ) : ℂ) := by
  refine bessel_energy_identity ha hu hua fun ρ hρ ↦ ?_
  have hu'_diff : DifferentiableAt ℝ (deriv u) ρ :=
    (((hu.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
      (by norm_num)).differentiableOn (by simp) ρ hρ).differentiableAt (isOpen_Ioo.mem_nhds hρ)
  rw [(hasDerivAt_ofReal_mul hu'_diff).deriv]
  exact hode ρ hρ

/-- **Unconditional non-vanishing of `J₀(z)` outside positive real `z²`**: if
`Im(z²) ≠ 0 ∨ Re(z²) ≤ 0`, then `Complex.besselJ 0 z ≠ 0`. -/
theorem besselJ_zero_ne_zero_of_sq_not_mem_Ioi {z : ℂ}
    (hz : (z ^ 2).im ≠ 0 ∨ (z ^ 2).re ≤ 0) : Complex.besselJ 0 z ≠ 0 := by
  intro hJz
  set u : ℝ → ℂ := fun ρ ↦ Complex.besselJ 0 (z * (ρ : ℂ))
  have hu_cd : ContDiff ℝ 2 u := by
    have hC : ContDiff ℂ 2 (Complex.besselJ 0) := by
      simpa only [Int.cast_zero] using (Complex.analyticOnNhd_besselJ_int 0).contDiff
    exact (hC.restrict_scalars ℝ).comp
      (ContinuousLinearMap.mul ℝ ℂ z |>.comp Complex.ofRealCLM).contDiff
  have hen := bessel_energy_identity_of_ode zero_lt_one hu_cd.contDiffOn
    (hu_cd.differentiable (by simp) 1) fun ρ _ ↦ besselJ_zero_ode_radial z ρ
  have hu1 : u 1 = 0 := by simpa [u] using hJz
  rw [hu1, map_zero, mul_zero] at hen
  set I₁ : ℝ := ∫ ρ in (0 : ℝ)..1, ρ * ‖deriv u ρ‖ ^ 2
  set I₀ : ℝ := ∫ ρ in (0 : ℝ)..1, ρ * ‖u ρ‖ ^ 2
  have hcd1 : Continuous (deriv u) := hu_cd.continuous_deriv (by norm_num)
  have hI₁_eq : ∫ ρ in (0 : ℝ)..1, (ρ : ℂ) * ((‖deriv u ρ‖ ^ 2 : ℝ) : ℂ) = (I₁ : ℂ) := by
    have heq : (fun ρ : ℝ ↦ (ρ : ℂ) * ((‖deriv u ρ‖ ^ 2 : ℝ) : ℂ)) =
        fun ρ : ℝ ↦ Complex.ofRealCLM (ρ * ‖deriv u ρ‖ ^ 2) := by ext; simp
    rw [heq, Complex.ofRealCLM.intervalIntegral_comp_comm
      ((by fun_prop : Continuous fun ρ : ℝ ↦ ρ * ‖deriv u ρ‖ ^ 2).intervalIntegrable 0 1)]
    rfl
  have hI₀_eq : ∫ ρ in (0 : ℝ)..1, (ρ : ℂ) * ((‖u ρ‖ ^ 2 : ℝ) : ℂ) = (I₀ : ℂ) := by
    have heq : (fun ρ : ℝ ↦ (ρ : ℂ) * ((‖u ρ‖ ^ 2 : ℝ) : ℂ)) =
        fun ρ : ℝ ↦ Complex.ofRealCLM (ρ * ‖u ρ‖ ^ 2) := by ext; simp
    rw [heq, Complex.ofRealCLM.intervalIntegral_comp_comm
      ((by fun_prop : Continuous fun ρ : ℝ ↦ ρ * ‖u ρ‖ ^ 2).intervalIntegrable 0 1)]
    rfl
  rw [hI₁_eq, hI₀_eq] at hen
  have hrel : z ^ 2 * (I₀ : ℂ) = (I₁ : ℂ) := (sub_eq_zero.mp hen.symm).symm
  have hI₁_nonneg : 0 ≤ I₁ :=
    intervalIntegral.integral_nonneg zero_le_one fun ρ hρ ↦ mul_nonneg hρ.1 (sq_nonneg _)
  have hI₀_pos : 0 < I₀ := by
    have hu0 : ‖u 0‖ = 1 := by simp [u, Complex.besselJ_zero]
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
      hu_cd.continuous.norm.continuousAt (1 / 2) (by norm_num)
    set δ' : ℝ := min (δ / 2) 1
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) zero_lt_one
    have hδ'_le : δ' ≤ 1 := min_le_right _ _
    have hlb : ∀ ρ ∈ Set.Icc (δ' / 2) δ', (δ' / 2) * (1 / 4 : ℝ) ≤ ρ * ‖u ρ‖ ^ 2 := by
      intro ρ hρ
      have hρ_mem := Set.mem_Icc.mp hρ
      have hdist : dist ρ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hρ_mem.1])]
        have hle_half : ρ ≤ δ / 2 := le_trans hρ_mem.2 (min_le_left _ _)
        linarith
      have hnorm : (1 / 2 : ℝ) ≤ ‖u ρ‖ := by
        have hd := hδ_ball hdist
        rw [hu0, Real.dist_eq, abs_lt] at hd
        linarith
      calc (δ' / 2) * (1 / 4 : ℝ) ≤ ρ * (1 / 2 : ℝ) ^ 2 := by nlinarith [hρ_mem.1]
        _ ≤ ρ * ‖u ρ‖ ^ 2 := by gcongr; nlinarith [hnorm, hρ_mem.1]
    have hint_g : Continuous (fun ρ : ℝ ↦ ρ * ‖u ρ‖ ^ 2) := by
      have hu_cont : Continuous u := hu_cd.continuous
      fun_prop
    have h1 : (δ' / 2) * ((δ' / 2) * (1 / 4 : ℝ)) ≤ ∫ ρ in (δ' / 2)..δ', ρ * ‖u ρ‖ ^ 2 := by
      have hc := intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_const (μ := volume)) (hint_g.intervalIntegrable _ _) hlb
      rw [intervalIntegral.integral_const, smul_eq_mul] at hc
      linarith [show (δ' - δ' / 2) * ((δ' / 2) * (1 / 4 : ℝ)) =
        (δ' / 2) * ((δ' / 2) * (1 / 4 : ℝ)) by ring]
    have h2 : 0 ≤ ∫ ρ in (0 : ℝ)..(δ' / 2), ρ * ‖u ρ‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun ρ hρ ↦ mul_nonneg hρ.1 (sq_nonneg _)
    have h3 : 0 ≤ ∫ ρ in δ'..1, ρ * ‖u ρ‖ ^ 2 :=
      intervalIntegral.integral_nonneg hδ'_le fun ρ hρ ↦
        mul_nonneg (le_trans hδ'_pos.le hρ.1) (sq_nonneg _)
    have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hint_g.intervalIntegrable 0 (δ' / 2)) (hint_g.intervalIntegrable (δ' / 2) δ')
    have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hint_g.intervalIntegrable 0 δ') (hint_g.intervalIntegrable δ' 1)
    linarith [show 0 < (δ' / 2) * ((δ' / 2) * (1 / 4 : ℝ)) by positivity]
  have him : (z ^ 2).im = 0 := by
    have him0 : (z ^ 2 * (I₀ : ℂ)).im = 0 := by rw [hrel, Complex.ofReal_im]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him0
    exact (mul_eq_zero.mp him0).resolve_right hI₀_pos.ne'
  have hre_nonneg : 0 ≤ (z ^ 2).re := by
    have hre0 : (z ^ 2 * (I₀ : ℂ)).re = I₁ := by rw [hrel, Complex.ofReal_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre0
    exact nonneg_of_mul_nonneg_left (hre0 ▸ hI₁_nonneg) hI₀_pos
  have hz_zero : z = 0 :=
    sq_eq_zero_iff.mp
      (Complex.ext (le_antisymm (hz.resolve_left (not_not.mpr him)) hre_nonneg) him)
  rw [hz_zero, Complex.besselJ_zero] at hJz
  simp at hJz

/-- Non-vanishing of `J₀(k a)` for any `k` satisfying `k² = -j ω μ σ` under physical parameters
`a, ω, σ > 0` and `μ' > 0 ∨ (μ' = 0 ∧ μ'' ≥ 0)`. -/
theorem besselJ_zero_ne_zero_of_sq_eq_waveNumberSq {a ω σ : ℝ} {μ k : ℂ}
    (ha : 0 < a) (hω : 0 < ω) (hσ : 0 < σ) (hμ : 0 < μ.re ∨ (μ.re = 0 ∧ μ.im ≤ 0))
    (hk : k ^ 2 = waveNumberSq ω μ σ) :
    Complex.besselJ 0 (k * (a : ℂ)) ≠ 0 := by
  apply besselJ_zero_ne_zero_of_sq_not_mem_Ioi
  have hsq : (k * (a : ℂ)) ^ 2 = ((a ^ 2 : ℝ) : ℂ) * waveNumberSq ω μ σ := by
    rw [mul_pow, hk]; push_cast; ring
  have hreim := waveNumberSq_re_im ω μ σ
  rw [hsq]
  rcases hμ with hre | ⟨_, him⟩
  · left
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hreim.2]
    rw [show a ^ 2 * (-ω * μ.re * σ) = -(a ^ 2 * ω * μ.re * σ) by ring, neg_ne_zero]
    positivity
  · right
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hreim.1]
    have hprod : ω * μ.im * σ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hω.le him) hσ.le
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hprod

/-- **Unconditional non-vanishing of `J₀(k a)`** for the canonical wave number
`k = √(-j ω μ_c σ)` under physical parameters `a, ω, σ > 0` and `μ' > 0 ∨ (μ' = 0 ∧ μ'' ≥ 0)`. -/
theorem besselJ_zero_waveNumber_ne_zero {a ω σ : ℝ} {μ : ℂ}
    (ha : 0 < a) (hω : 0 < ω) (hσ : 0 < σ) (hμ : 0 < μ.re ∨ (μ.re = 0 ∧ μ.im ≤ 0)) :
    Complex.besselJ 0 (canonicalWaveNumber ω μ σ * (a : ℂ)) ≠ 0 :=
  besselJ_zero_ne_zero_of_sq_eq_waveNumberSq ha hω hσ hμ (canonicalWaveNumber_sq ω μ σ)

/-- **BVP uniqueness (L195–203)**: any `C²` solution on `(0, ∞)` bounded near `0⁺` satisfying
`u(a) = H_surf` (`a > 0`, `k ∈ slitPlane`, `J₀(k a) ≠ 0`) equals
`H_surf * J₀(k ρ) / J₀(k a)` on `(0, ∞)`. -/
theorem eq_besselJ_zero_div_of_ode_boundary {u : ℝ → ℂ} {k H_surf : ℂ} {a : ℝ}
    (ha : 0 < a) (hk : k ∈ Complex.slitPlane) (hJ : Complex.besselJ 0 (k * (a : ℂ)) ≠ 0)
    (hu : ContDiffOn ℝ 2 u (Set.Ioi 0))
    (hode : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      (ρ : ℂ) * deriv (deriv u) ρ + deriv u ρ + k ^ 2 * (ρ : ℂ) * u ρ = 0)
    (hbdd : ∃ δ > 0, ∃ M : ℝ, ∀ ρ ∈ Set.Ioo 0 δ, ‖u ρ‖ ≤ M)
    (hbc : u a = H_surf) :
    ∀ ρ ∈ Set.Ioi (0 : ℝ),
      u ρ = H_surf * Complex.besselJ 0 (k * (ρ : ℂ)) / Complex.besselJ 0 (k * (a : ℂ)) := by
  obtain ⟨C₁, C₂, hsol⟩ := eq_add_besselY_zero_of_ode_Ioi hk hu hode
  obtain ⟨δ, hδ, M, hM⟩ := hbdd
  have hC₂ : C₂ = 0 := coeff_secondKind_eq_zero_of_bounded hδ (Complex.slitPlane_ne_zero hk)
    ⟨M, fun ρ hρ ↦ by rw [← hsol ρ hρ.1]; exact hM ρ hρ⟩
  have hC₁ : C₁ = H_surf / Complex.besselJ 0 (k * (a : ℂ)) := by
    have ha_eq := hsol a ha
    rw [hbc, hC₂, zero_mul, add_zero] at ha_eq
    exact (eq_div_iff hJ).mpr ha_eq.symm
  intro ρ hρ
  rw [hsol ρ hρ, hC₁, hC₂, zero_mul, add_zero]
  ring

/-! ### 4. Field Definitions & Boundary Conditions (Eqs. 199, 203, 206, L252) -/

/-- Surface magnetic field `H_surf = N₁ I / l_m` at the circular boundary `ρ = a` (Eq. 199). -/
def surfaceMagneticField (c : ToroidalCore) (N₁ : ℕ) (I : ℂ) : ℂ :=
  (N₁ : ℂ) * I / (c.meanPathLength : ℂ)

lemma surfaceMagneticField_def (c : ToroidalCore) (N₁ : ℕ) (I : ℂ) :
    surfaceMagneticField c N₁ I = (N₁ : ℂ) * I / (c.meanPathLength : ℂ) := by rfl

/-- Axial internal magnetic field `H_z(ρ) = (N₁ I / l_m) J₀(k ρ) / J₀(k a)` (Eq. 203). -/
def magneticFieldHz (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) (ρ : ℝ) : ℂ :=
  surfaceMagneticField c N₁ I * Complex.besselJ 0 (k * (ρ : ℂ)) /
    Complex.besselJ 0 (k * (c.crossRadius : ℂ))

lemma magneticFieldHz_def (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) (ρ : ℝ) :
    magneticFieldHz c N₁ I k ρ =
      surfaceMagneticField c N₁ I * Complex.besselJ 0 (k * (ρ : ℂ)) /
        Complex.besselJ 0 (k * (c.crossRadius : ℂ)) := by rfl

/-- Axial internal magnetic flux density `B_z(ρ) = μ_c H_z(ρ)` (Eq. 206). -/
def magneticFluxDensityBz (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) (ρ : ℝ) : ℂ :=
  c.permeability * magneticFieldHz c N₁ I k ρ

lemma magneticFluxDensityBz_def (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) (ρ : ℝ) :
    magneticFluxDensityBz c N₁ I k ρ = c.permeability * magneticFieldHz c N₁ I k ρ := by rfl

/-- Induced azimuthal electric field `E_φ(ρ) = (k H_surf / σ) J₁(k ρ) / J₀(k a)` (L252). -/
def inducedElectricFieldEphi (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) (ρ : ℝ) : ℂ :=
  (k * surfaceMagneticField c N₁ I / (c.conductivity : ℂ)) *
    Complex.besselJ 1 (k * (ρ : ℂ)) / Complex.besselJ 0 (k * (c.crossRadius : ℂ))

lemma inducedElectricFieldEphi_def (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) (ρ : ℝ) :
    inducedElectricFieldEphi c N₁ I k ρ =
      (k * surfaceMagneticField c N₁ I / (c.conductivity : ℂ)) *
        Complex.besselJ 1 (k * (ρ : ℂ)) / Complex.besselJ 0 (k * (c.crossRadius : ℂ)) := by rfl

/-- Boundary value `H_z(a) = H_surf` at `ρ = c.crossRadius` when `J₀(k a) ≠ 0` (Eq. 199). -/
theorem magneticFieldHz_crossRadius (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ)
    (hJ : Complex.besselJ 0 (k * (c.crossRadius : ℂ)) ≠ 0) :
    magneticFieldHz c N₁ I k c.crossRadius = surfaceMagneticField c N₁ I := by
  rw [magneticFieldHz_def, mul_div_cancel_right₀ _ hJ]

/-- Ampère's circuital law along the mean path: `l_m * H_z(a) = N₁ I` when `J₀(k a) ≠ 0`. -/
theorem meanPathLength_mul_magneticFieldHz_crossRadius (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ)
    (hJ : Complex.besselJ 0 (k * (c.crossRadius : ℂ)) ≠ 0) :
    (c.meanPathLength : ℂ) * magneticFieldHz c N₁ I k c.crossRadius = (N₁ : ℂ) * I := by
  rw [magneticFieldHz_crossRadius c N₁ I k hJ, surfaceMagneticField_def]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr c.meanPathLength_pos.ne')

/-- Smoothness (`C^∞`) of the axial magnetic field `ρ ↦ H_z(ρ)` on `ℝ`. -/
theorem contDiff_magneticFieldHz (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (magneticFieldHz c N₁ I k) := by
  have heq : magneticFieldHz c N₁ I k = fun ρ : ℝ ↦
      (surfaceMagneticField c N₁ I / Complex.besselJ 0 (k * (c.crossRadius : ℂ))) *
        Complex.besselJ 0 (k * (ρ : ℂ)) := by
    ext ρ; rw [magneticFieldHz_def]; ring
  rw [heq]
  have hC : ContDiff ℂ (⊤ : ℕ∞) (Complex.besselJ 0) := by
    simpa only [Int.cast_zero] using (Complex.analyticOnNhd_besselJ_int 0).contDiff
  exact contDiff_const.mul ((hC.restrict_scalars ℝ).comp
    (ContinuousLinearMap.mul ℝ ℂ k |>.comp Complex.ofRealCLM).contDiff)

/-- Radial Ampère law `H_z'(ρ) = -σ E_φ(ρ)` for all `ρ : ℝ` (L167, L252). -/
theorem hasDerivAt_magneticFieldHz (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) (ρ : ℝ) :
    HasDerivAt (magneticFieldHz c N₁ I k)
      (-(c.conductivity : ℂ) * inducedElectricFieldEphi c N₁ I k ρ) ρ := by
  have heq : magneticFieldHz c N₁ I k = fun r : ℝ ↦
      (surfaceMagneticField c N₁ I / Complex.besselJ 0 (k * (c.crossRadius : ℂ))) *
        Complex.besselJ 0 (k * (r : ℂ)) := by
    ext r; rw [magneticFieldHz_def]; ring
  rw [heq]
  refine ((hasDerivAt_besselJ_zero_radial k ρ).const_mul _).congr_deriv ?_
  rw [inducedElectricFieldEphi_def]
  field_simp [Complex.ofReal_ne_zero.mpr c.conductivity_pos.ne']

/-- Bessel ladder derivative `(z J₁(z))' = z J₀(z)` for all `z : ℂ` (Eq. 214). -/
theorem hasDerivAt_mul_besselJ_one (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w * Complex.besselJ 1 w) (z * Complex.besselJ 0 z) z := by
  have hd := (hasDerivAt_id' z).mul (Complex.hasDerivAt_besselJ_int 1 z)
  have htwo := Complex.two_mul_self_mul_besselJ 1 z
  simp only [mul_one, Int.cast_one, sub_self, one_add_one_eq_two] at htwo hd
  exact hd.congr_deriv (by linear_combination htwo / 2)

/-- Radial Faraday curl law `(ρ E_φ(ρ))' = -j ω ρ B_z(ρ)` whenever `k² = -j ω μ_c σ` (L168). -/
theorem hasDerivAt_mul_inducedElectricFieldEphi (c : ToroidalCore) (N₁ : ℕ) (I : ℂ)
    {ω : ℝ} {k : ℂ} (hk : k ^ 2 = waveNumberSq ω c.permeability c.conductivity) (ρ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) * inducedElectricFieldEphi c N₁ I k r)
      (-Complex.I * (ω : ℂ) * (ρ : ℂ) * magneticFluxDensityBz c N₁ I k ρ) ρ := by
  have hcomp := hasDerivAt_radial_comp (hasDerivAt_mul_besselJ_one (k * (ρ : ℂ)))
  have heq : (fun r : ℝ ↦ (r : ℂ) * inducedElectricFieldEphi c N₁ I k r) =
      fun r : ℝ ↦ (surfaceMagneticField c N₁ I / ((c.conductivity : ℂ) *
        Complex.besselJ 0 (k * (c.crossRadius : ℂ)))) *
        ((k * (r : ℂ)) * Complex.besselJ 1 (k * (r : ℂ))) := by
    ext r; rw [inducedElectricFieldEphi_def]; ring
  rw [heq]
  refine (hcomp.const_mul _).congr_deriv ?_
  rw [magneticFluxDensityBz_def, magneticFieldHz_def, waveNumberSq_def] at *
  have hσ : (c.conductivity : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.conductivity_pos.ne'
  calc (surfaceMagneticField c N₁ I / ((c.conductivity : ℂ) *
        Complex.besselJ 0 (k * (c.crossRadius : ℂ)))) *
        (k * (k * (ρ : ℂ) * Complex.besselJ 0 (k * (ρ : ℂ))))
      = k ^ 2 / (c.conductivity : ℂ) * (ρ : ℂ) *
          (surfaceMagneticField c N₁ I * Complex.besselJ 0 (k * (ρ : ℂ)) /
            Complex.besselJ 0 (k * (c.crossRadius : ℂ))) := by ring
    _ = -Complex.I * (ω : ℂ) * (ρ : ℂ) * (c.permeability *
          (surfaceMagneticField c N₁ I * Complex.besselJ 0 (k * (ρ : ℂ)) /
            Complex.besselJ 0 (k * (c.crossRadius : ℂ)))) := by
        rw [hk]; field_simp [hσ]

private lemma besselJ_zero_neg (z : ℂ) : Complex.besselJ 0 (-z) = Complex.besselJ 0 z := by
  simpa using Complex.besselJ_int_neg 0 z

private lemma besselJ_one_neg (z : ℂ) : Complex.besselJ 1 (-z) = -Complex.besselJ 1 z := by
  simpa using Complex.besselJ_int_neg 1 z

/-- Sign invariance `H_z(-k, ρ) = H_z(k, ρ)`. -/
theorem magneticFieldHz_neg (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) (ρ : ℝ) :
    magneticFieldHz c N₁ I (-k) ρ = magneticFieldHz c N₁ I k ρ := by
  simp only [magneticFieldHz_def, neg_mul, besselJ_zero_neg]

/-- Sign invariance `B_z(-k, ρ) = B_z(k, ρ)`. -/
theorem magneticFluxDensityBz_neg (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) (ρ : ℝ) :
    magneticFluxDensityBz c N₁ I (-k) ρ = magneticFluxDensityBz c N₁ I k ρ := by
  simp only [magneticFluxDensityBz_def, magneticFieldHz_neg]

/-- Sign invariance `E_φ(-k, ρ) = E_φ(k, ρ)`. -/
theorem inducedElectricFieldEphi_neg (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) (ρ : ℝ) :
    inducedElectricFieldEphi c N₁ I (-k) ρ = inducedElectricFieldEphi c N₁ I k ρ := by
  simp only [inducedElectricFieldEphi_def, neg_mul, besselJ_one_neg, besselJ_zero_neg]
  ring

/-! ### 5. Bessel Integral Identity & Magnetic Flux Theorem (Eqs. 212–221) -/

/-- Bessel integral identity `∫₀ᵃ ρ J₀(k ρ) dρ = (a / k) J₁(k a)` for `k ≠ 0` (Eq. 214). -/
theorem integral_mul_besselJ_zero (k : ℂ) (hk : k ≠ 0) (a : ℝ) :
    ∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * Complex.besselJ 0 (k * (ρ : ℂ)) =
      (a : ℂ) / k * Complex.besselJ 1 (k * (a : ℂ)) := by
  set F : ℝ → ℂ := fun ρ ↦ (k ^ 2)⁻¹ * ((k * (ρ : ℂ)) * Complex.besselJ 1 (k * (ρ : ℂ)))
  have hF_deriv : ∀ ρ ∈ Set.uIcc 0 a,
      HasDerivAt F ((ρ : ℂ) * Complex.besselJ 0 (k * (ρ : ℂ))) ρ := fun ρ _ ↦ by
    have hc := (hasDerivAt_radial_comp (hasDerivAt_mul_besselJ_one (k * (ρ : ℂ)))).const_mul
      (k ^ 2)⁻¹
    refine hc.congr_deriv ?_
    field_simp [hk]
  have hJ_cont : Continuous (fun ρ : ℝ ↦ Complex.besselJ 0 (k * (ρ : ℂ))) := by
    have hJ : Continuous (Complex.besselJ 0) := by
      simpa only [Int.cast_zero] using (Complex.analyticOnNhd_besselJ_int 0).continuous
    exact hJ.comp (continuous_const.mul Complex.continuous_ofReal)
  have hint : IntervalIntegrable (fun ρ : ℝ ↦ (ρ : ℂ) * Complex.besselJ 0 (k * (ρ : ℂ)))
      volume 0 a := (Complex.continuous_ofReal.mul hJ_cont).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  simp only [F, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
  field_simp [hk]

/-- Total magnetic flux `Φ = ∫_{B(0, a)} B_z(‖z‖) dz` over the circular cross-section
(Eq. 212). -/
def magneticFluxPhi (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) : ℂ :=
  ∫ z in Metric.ball (0 : ℂ) c.crossRadius, magneticFluxDensityBz c N₁ I k ‖z‖

lemma magneticFluxPhi_def (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) :
    magneticFluxPhi c N₁ I k =
      ∫ z in Metric.ball (0 : ℂ) c.crossRadius, magneticFluxDensityBz c N₁ I k ‖z‖ := by rfl

private lemma integral_ball_radial {a : ℝ} (ha : 0 < a) (g : ℝ → ℂ) :
    ∫ z in Metric.ball (0 : ℂ) a, g ‖z‖ =
      (2 * Real.pi : ℂ) * ∫ ρ in (0 : ℝ)..a, (ρ : ℂ) * g ρ := by
  rw [← MeasureTheory.integral_indicator measurableSet_ball,
    ← Complex.integral_comp_polarCoord_symm]
  have heq : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (Metric.ball (0 : ℂ) a).indicator (fun z ↦ g ‖z‖)
        (Complex.polarCoord.symm p))
      ((Set.Ioo 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * g p.1))
      polarCoord.target := by
    intro p hp
    dsimp only
    rw [polarCoord_target, Set.mem_prod, Set.mem_Ioi] at hp
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    have hmem_ball : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) a ↔ p.1 < a := by
      rw [Metric.mem_ball, dist_zero_right, hnorm]
    by_cases hpa : p.1 < a
    · have h1 : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) a := hmem_ball.mpr hpa
      have h2 : p ∈ Set.Ioo 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hpa⟩, hp.2⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hnorm, Complex.real_smul]
    · have h1 : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) a := by rwa [hmem_ball]
      have h2 : p ∉ Set.Ioo 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hpa h.1.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, smul_zero]
  rw [MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet heq,
    MeasureTheory.setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hinter : polarCoord.target ∩ (Set.Ioo 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi) =
      Set.Ioo 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    apply Set.inter_eq_right.mpr
    rw [polarCoord_target]
    exact Set.prod_mono Set.Ioo_subset_Ioi_self subset_rfl
  rw [hinter, Measure.volume_eq_prod]
  have hprod := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (fun ρ : ℝ ↦ (ρ : ℂ) * g ρ) (fun _ : ℝ ↦ (1 : ℂ))
    (Set.Ioo 0 a) (Set.Ioo (-Real.pi) Real.pi)
  simp only [mul_one] at hprod
  rw [hprod, MeasureTheory.setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
    Complex.real_smul, mul_one, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha.le]
  push_cast
  ring

/-- Polar-coordinate reduction of the cross-sectional magnetic flux (Eq. 212):
`Φ = 2 π ∫₀ᵃ ρ B_z(ρ) dρ`. -/
theorem magneticFluxPhi_eq_two_pi_mul_integral (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) :
    magneticFluxPhi c N₁ I k = (2 * Real.pi : ℂ) *
      ∫ ρ in (0 : ℝ)..c.crossRadius, (ρ : ℂ) * magneticFluxDensityBz c N₁ I k ρ :=
  integral_ball_radial c.crossRadius_pos _

/-- **Closed-form magnetic flux theorem (Eq. 220)**:
`Φ = μ_c (N₁ I A / l_m) (2 J₁(k a) / (k a J₀(k a)))` for `k ≠ 0`. -/
theorem magneticFluxPhi_eq (c : ToroidalCore) (N₁ : ℕ) (I : ℂ) {k : ℂ} (hk : k ≠ 0) :
    magneticFluxPhi c N₁ I k =
      c.permeability * ((N₁ : ℂ) * I * (c.crossArea : ℂ) / (c.meanPathLength : ℂ)) *
        (2 * Complex.besselJ 1 (k * (c.crossRadius : ℂ)) /
          (k * (c.crossRadius : ℂ) * Complex.besselJ 0 (k * (c.crossRadius : ℂ)))) := by
  rw [magneticFluxPhi_eq_two_pi_mul_integral]
  have heq : (fun ρ : ℝ ↦ (ρ : ℂ) * magneticFluxDensityBz c N₁ I k ρ) =
      fun ρ : ℝ ↦ (c.permeability * surfaceMagneticField c N₁ I /
        Complex.besselJ 0 (k * (c.crossRadius : ℂ))) *
        ((ρ : ℂ) * Complex.besselJ 0 (k * (ρ : ℂ))) := by
    ext ρ; rw [magneticFluxDensityBz_def, magneticFieldHz_def]; ring
  rw [heq, intervalIntegral.integral_const_mul, integral_mul_besselJ_zero k hk c.crossRadius,
    surfaceMagneticField_def, c.crossArea_def]
  have ha : (c.crossRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.crossRadius_pos.ne'
  push_cast
  field_simp [hk, ha]

/-- Sign invariance `Φ(-k) = Φ(k)` of the magnetic flux under `k ↦ -k`. -/
theorem magneticFluxPhi_neg (c : ToroidalCore) (N₁ : ℕ) (I k : ℂ) :
    magneticFluxPhi c N₁ I (-k) = magneticFluxPhi c N₁ I k := by
  simp only [magneticFluxPhi_def, magneticFluxDensityBz_neg]

end Papers.arxiv_2606_18270
