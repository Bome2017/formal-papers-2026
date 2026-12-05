module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmed Abbas Jaber Al-Furaiji, Ghorbanali Haghighatdoost, and Mustafa Bazghandi,
"Lie symmetry analysis of a (2+1)-dimensional flux-limited Keller--Segel system",
arXiv:2606.25113 (2026-06-23), https://arxiv.org/abs/2606.25113.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_25113.TravellingWavesChi0
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Zero-Flux Travelling-Wave Integral Representation for General `\chi`

This module formalizes Section 5.4.2 (Theorem 3, ) of `arXiv:2606.25113`
(2026-06-23) for travelling-wave solutions of the (2+1)-dimensional flux-limited Keller--Segel
(FLKS) system `\eqref{eq:FLKS}` with general chemotactic sensitivity `\chi : \mathbb{R}`.

## Main declarations

* `Papers.arxiv_2606_25113.tw_zeroFlux_rep_of_const_eq_zero`: exponential integral
  representation from the zero-flux first integral `A = 0`.
* `Papers.arxiv_2606_25113.tw_zeroFlux_rep_of_tendsto`: representation from asymptotic
  zero flux at `+∞`.
* `Papers.arxiv_2606_25113.tw_zeroFlux_rep_of_tendsto_deriv`: representation from decay
  `U(ξ) → 0` and `U'(ξ) → 0` as `ξ → +∞`.
* `Papers.arxiv_2606_25113.isFLKSSolutionOn_tw_zeroFlux_rep`: derivation directly from
  the full 2D FLKS PDE `\eqref{eq:FLKS}`.
* `Papers.arxiv_2606_25113.tw_zeroFlux_rep_converse`: converse regularity and first-integral
  verification for any `C²` profile `V` on `ℝ`.

## Source correspondence

* Section 5.4.2, Theorem 3 (, lines 900--929):
  `tw_zeroFlux_rep_of_const_eq_zero`, `tw_zeroFlux_rep_of_tendsto`,
  `tw_zeroFlux_rep_of_tendsto_deriv`, `isFLKSSolutionOn_tw_zeroFlux_rep`,
  `tw_zeroFlux_rep_converse`.

## Formalization Notes

* Section 5.4.2, Theorem 3 (, lines 921 and 927): the integral representation
  $$U(\xi) = U(0)\exp\left(\chi \int_0^\xi \frac{V'(s)}{\sqrt{1 + V'(s)^2}}\,ds - c\xi\right)$$
  on line 921 holds under zero-flux conditions at infinity (`tw_zeroFlux_rep_of_tendsto`),
  whereas the claimed equivalent closed form on line 927 involving $\mathrm{arsinh}(V'(\xi))$
  fails in general because $\frac{d}{ds}\mathrm{arsinh}(V'(s)) = V''(s) / \sqrt{1 + V'(s)^2}$
  has $V''(s)$ rather than $V'(s)$ in the numerator (disproved in `ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2606_25113

open Filter MeasureTheory Set
open scoped ContDiff Topology

private lemma contDiffOn_unitFlux_tw {V : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hV : ContDiffOn ℝ 2 V J) :
    ContDiffOn ℝ 1 (fun s ↦ deriv V s / Real.sqrt (1 + deriv V s ^ 2)) J := by
  have hdV : ContDiffOn ℝ 1 (deriv V) J := hV.deriv_of_isOpen hJ le_rfl
  have hpos : ∀ s ∈ J, 1 + deriv V s ^ 2 ≠ 0 := fun s _ ↦ by positivity
  have hsqrt : ContDiffOn ℝ 1 (fun s ↦ Real.sqrt (1 + deriv V s ^ 2)) J :=
    (contDiffOn_const.add (hdV.pow 2)).sqrt hpos
  exact hdV.div hsqrt fun s hs ↦ Real.sqrt_ne_zero'.mpr (by positivity)

/-- **Zero-flux travelling-wave integral representation (given zero first integral).**
Every `C²` pair `(U, V)` satisfying `U' - χ U V' / √(1 + V'²) + c U = 0` on `ℝ` satisfies
`U ξ = U 0 * exp (χ * ∫₀^ξ V' / √(1 + V'²) - c ξ)`. -/
theorem tw_zeroFlux_rep_of_const_eq_zero {χ c : ℝ} {U V : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hzero : ∀ ξ : ℝ,
      deriv U ξ - χ * U ξ * deriv V ξ / Real.sqrt (1 + deriv V ξ ^ 2) + c * U ξ = 0)
    (ξ : ℝ) :
    U ξ = U 0 * Real.exp
      (χ * (∫ s in (0 : ℝ)..ξ, deriv V s / Real.sqrt (1 + deriv V s ^ 2)) - c * ξ) := by
  let g : ℝ → ℝ := fun s ↦ χ * (deriv V s / Real.sqrt (1 + deriv V s ^ 2)) - c
  have hq : ContDiff ℝ 1 (fun s ↦ deriv V s / Real.sqrt (1 + deriv V s ^ 2)) := by
    rw [← contDiffOn_univ]
    exact contDiffOn_unitFlux_tw isOpen_univ hV.contDiffOn
  have hg_cont : ContinuousOn g univ :=
    (continuous_const.mul hq.continuous).sub continuous_const |>.continuousOn
  have hU_diff : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hU_has : ∀ s ∈ (univ : Set ℝ), HasDerivWithinAt U (g s • U s) univ s := by
    intro s _
    have hs := hzero s
    have hderiv_eq : deriv U s = g s * U s := by
      have h1 : deriv U s = χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2) - c * U s := by
        linarith
      rw [h1]
      simp only [g]
      ring
    rw [smul_eq_mul, ← hderiv_eq]
    exact (hU_diff s).hasDerivAt.hasDerivWithinAt
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ
    hg_cont hU_has (mem_univ 0) (mem_univ ξ)
  have hint_sub : ∫ s in (0 : ℝ)..ξ, g s =
      χ * (∫ s in (0 : ℝ)..ξ, deriv V s / Real.sqrt (1 + deriv V s ^ 2)) - c * ξ := by
    have hi1 : IntervalIntegrable
        (fun s ↦ χ * (deriv V s / Real.sqrt (1 + deriv V s ^ 2))) volume 0 ξ :=
      (continuous_const.mul hq.continuous).intervalIntegrable 0 ξ
    have hi2 : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 ξ := intervalIntegrable_const
    simp only [g]
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm ξ c]
  rw [smul_eq_mul, mul_comm, hint_sub] at hsol
  exact hsol

/-- **Zero-flux travelling-wave representation via asymptotic zero flux.**
If `(U, V)` is `C²`, satisfies the first 1D travelling-wave ODE on `ℝ`, and satisfies the
zero-flux limit `U' - χ U V' / √(1 + V'²) + c U → 0` as `ξ → +∞`, then the first-integral
constant vanishes and `U` admits the exponential integral representation. -/
theorem tw_zeroFlux_rep_of_tendsto {χ c : ℝ} {U V : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hode : ∀ ξ : ℝ, -c * deriv U ξ = deriv (fun s ↦ deriv U s -
      χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)) ξ)
    (hflux : Tendsto
      (fun ξ ↦ deriv U ξ - χ * U ξ * deriv V ξ / Real.sqrt (1 + deriv V ξ ^ 2) + c * U ξ)
      atTop (𝓝 0))
    (ξ : ℝ) :
    U ξ = U 0 * Real.exp
      (χ * (∫ s in (0 : ℝ)..ξ, deriv V s / Real.sqrt (1 + deriv V s ^ 2)) - c * ξ) := by
  obtain ⟨A, hA⟩ := tw1d_firstIntegral hU hV hode
  have hAtend : Tendsto (fun _ : ℝ ↦ A) atTop (𝓝 0) := hflux.congr hA
  have hA0 : A = 0 := tendsto_nhds_unique tendsto_const_nhds hAtend
  rw [hA0] at hA
  exact tw_zeroFlux_rep_of_const_eq_zero hU hV hA ξ

/-- **Travelling-wave integral representation under decay of `U` and `U'`.** Because the flux
limiter satisfies `|V' / √(1 + V'²)| ≤ 1`, decay `U(ξ) → 0` and `U'(ξ) → 0` as `ξ → +∞`
automatically forces the zero-flux condition at `+∞` and yields the integral representation. -/
theorem tw_zeroFlux_rep_of_tendsto_deriv {χ c : ℝ} {U V : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hode : ∀ ξ : ℝ, -c * deriv U ξ = deriv (fun s ↦ deriv U s -
      χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)) ξ)
    (hU0 : Tendsto U atTop (𝓝 0)) (hdU0 : Tendsto (deriv U) atTop (𝓝 0)) (ξ : ℝ) :
    U ξ = U 0 * Real.exp
      (χ * (∫ s in (0 : ℝ)..ξ, deriv V s / Real.sqrt (1 + deriv V s ^ 2)) - c * ξ) := by
  have hbound : ∀ s : ℝ,
      ‖χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)‖ ≤ |χ| * ‖U s‖ := by
    intro s
    have hpos : 0 < Real.sqrt (1 + deriv V s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hratio : |deriv V s| / Real.sqrt (1 + deriv V s ^ 2) ≤ 1 := by
      rw [div_le_one hpos]
      exact Real.abs_le_sqrt (le_add_of_nonneg_left zero_le_one)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, abs_mul, abs_mul, Real.norm_eq_abs,
      mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) hratio
  have hlim_mid : Tendsto
      (fun s ↦ χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)) atTop (𝓝 0) :=
    squeeze_zero_norm hbound (by simpa using (tendsto_const_nhds (x := |χ|)).mul hU0.norm)
  have hcU0 : Tendsto (fun s ↦ c * U s) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hU0
  have hflux : Tendsto
      (fun s ↦ deriv U s - χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2) + c * U s)
      atTop (𝓝 0) := by
    simpa using (hdU0.sub hlim_mid).add hcU0
  exact tw_zeroFlux_rep_of_tendsto hU hV hode hflux ξ

/-- **Zero-flux travelling-wave representation from the full 2D FLKS PDE.** A global
travelling-wave classical solution `(U(x - ct), V(x - ct))` on `Set.univ` satisfying the
zero-flux limit at `+∞` admits the exponential integral representation. -/
theorem isFLKSSolutionOn_tw_zeroFlux_rep {χ c : ℝ} {U V : ℝ → ℝ}
    (hsol : IsFLKSSolutionOn χ (fun pt ↦ U (pt.1 0 - c * pt.2))
      (fun pt ↦ V (pt.1 0 - c * pt.2)) univ)
    (hflux : Tendsto
      (fun ξ ↦ deriv U ξ - χ * U ξ * deriv V ξ / Real.sqrt (1 + deriv V ξ ^ 2) + c * U ξ)
      atTop (𝓝 0))
    (ξ : ℝ) :
    U ξ = U 0 * Real.exp
      (χ * (∫ s in (0 : ℝ)..ξ, deriv V s / Real.sqrt (1 + deriv V s ^ 2)) - c * ξ) := by
  obtain ⟨hU, hV, hode⟩ := (isFLKSSolutionOn_tw_iff χ c U V).mp hsol
  exact tw_zeroFlux_rep_of_tendsto hU hV (fun s ↦ (hode s).1) hflux ξ

/-- **Converse of the zero-flux travelling-wave representation.** For any `C²` profile `V` on
`ℝ` and constants `χ, c, U₀ : ℝ`, the exponential integral formula produces a `C²` function `U`
satisfying the zero-flux first integral and hence the first 1D travelling-wave ODE. -/
theorem tw_zeroFlux_rep_converse (χ c U₀ : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 2 V) :
    let U : ℝ → ℝ := fun ξ ↦ U₀ * Real.exp
      (χ * (∫ s in (0 : ℝ)..ξ, deriv V s / Real.sqrt (1 + deriv V s ^ 2)) - c * ξ)
    ContDiff ℝ 2 U ∧
    (∀ ξ : ℝ,
      deriv U ξ - χ * U ξ * deriv V ξ / Real.sqrt (1 + deriv V ξ ^ 2) + c * U ξ = 0) ∧
    (∀ ξ : ℝ, -c * deriv U ξ = deriv (fun s ↦ deriv U s -
      χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)) ξ) := by
  let q : ℝ → ℝ := fun s ↦ deriv V s / Real.sqrt (1 + deriv V s ^ 2)
  let I : ℝ → ℝ := fun ξ ↦ ∫ s in (0 : ℝ)..ξ, q s
  let U : ℝ → ℝ := fun ξ ↦ U₀ * Real.exp (χ * I ξ - c * ξ)
  have hq_cd : ContDiff ℝ 1 q := by
    rw [← contDiffOn_univ]
    exact contDiffOn_unitFlux_tw isOpen_univ hV.contDiffOn
  have hI_has : ∀ ξ, HasDerivAt I (q ξ) ξ := fun ξ ↦
    (hq_cd.continuous.integral_hasStrictDerivAt 0 ξ).hasDerivAt
  have hI_cd : ContDiff ℝ 2 I := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun ξ ↦ (hI_has ξ).differentiableAt, fun h ↦ by simp at h, ?_⟩
    simpa [show deriv I = q from funext fun ξ ↦ (hI_has ξ).deriv] using hq_cd
  have hU_cd : ContDiff ℝ 2 U :=
    contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_const.mul hI_cd).sub
      (contDiff_const.mul contDiff_id)))
  have hU_deriv : ∀ ξ, deriv U ξ = U ξ * (χ * q ξ - c) := by
    intro ξ
    have harg : HasDerivAt (fun s ↦ χ * I s - c * s) (χ * q ξ - c) ξ :=
      ((hI_has ξ).const_mul χ).fun_sub ((hasDerivAt_id ξ).const_mul c) |>.congr_deriv (by ring)
    have hUd : HasDerivAt U (U₀ * Real.exp (χ * I ξ - c * ξ) * (χ * q ξ - c)) ξ :=
      (harg.exp.const_mul U₀).congr_deriv (by ring)
    exact hUd.deriv
  have hzero : ∀ ξ : ℝ,
      deriv U ξ - χ * U ξ * deriv V ξ / Real.sqrt (1 + deriv V ξ ^ 2) + c * U ξ = 0 := by
    intro ξ
    rw [hU_deriv ξ]
    simp only [q]
    ring
  have hU_diff : Differentiable ℝ U := hU_cd.differentiable (by norm_num)
  refine ⟨hU_cd, hzero, fun ξ ↦ ?_⟩
  have hfun : (fun s ↦ deriv U s - χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)) =
      fun s ↦ -(c * U s) := funext fun s ↦ by linarith [hzero s]
  rw [hfun, (((hU_diff ξ).hasDerivAt.const_mul c).fun_neg).deriv]
  ring

end Papers.arxiv_2606_25113
