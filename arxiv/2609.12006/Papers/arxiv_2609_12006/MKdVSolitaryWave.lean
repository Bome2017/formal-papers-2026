module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Papers.arxiv_2609_12006.MKdVPeriodicWave

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.NhdsWithin
import Papers.arxiv_2609_12006.PeriodDivergence
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# Solitary-Wave Degeneration Limit and Three-Period IVP Stability for Focusing mKdV

Degenerate `E = 0` homoclinic solitary-wave limit `U(z) = √s sech(√s z)` of the periodic focusing
mKdV `dn` family as `E → 0⁻` (`Δ = 0` and divergent period integral), together with a posteriori
Grönwall stability and initial-value-problem uniqueness over `[0, 3 T]`
(`T = 2 K(3 / 4) / √(8 / 5)`) for `U(0) = √(8 / 5)`, `U'(0) = 0`.

## Main declarations

* `Papers.arxiv_2609_12006.mkdvSolitaryWave`, `mkdvSolitaryWave_def`,
  `contDiff_mkdvSolitaryWave`, `mkdvSolitaryWave_solves_all`: smooth homoclinic pulse
  `U(z) = √s sech(√s z)` solving the focusing mKdV traveling-wave ODE, zero-energy curve
  `(U')^2 = U^2 (s - U^2)`, and focusing mKdV PDE.
* `Papers.arxiv_2609_12006.mkdvSolitaryWave_double_root_degeneration`,
  `tendsto_mkdvPeriodicFamily_nhdsLT_zero`: double-root vanishing of the Weierstrass discriminant
  `Δ = 0`, non-integrability of the zero-energy period integral, and pointwise `E → 0⁻` convergence
  of `mkdvPeriodicFamily s E` to `mkdvSolitaryWave s`.
* `Papers.arxiv_2609_12006.mkdvExampleIVP_error_bound`, `mkdvExampleIVP_unique`: rigorous
  Grönwall defect-to-error bound and IVP uniqueness on `[0, 3 T]`.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 7.2: `mkdvSolitaryWave`, `mkdvSolitaryWave_solves_all`,
    `mkdvSolitaryWave_double_root_degeneration`, `tendsto_mkdvPeriodicFamily_nhdsLT_zero`.
  * Section 8: `mkdvExampleIVP_error_bound`, `mkdvExampleIVP_unique`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set TauCeti TauCeti.Real
open scoped ContDiff Topology

namespace Papers.arxiv_2609_12006

/-! ### 1. Degenerate Solitary-Wave Limit (`E = 0`) -/

section SolitaryWaveLimit

/-- Homoclinic solitary wave `U(z) = √s sech(√s z)` for focusing mKdV at `E = 0` (`s > 0`). -/
def mkdvSolitaryWave (s z : ℝ) : ℝ :=
  √s / Real.cosh (√s * z)

/-- Definitional expansion of `mkdvSolitaryWave`. -/
theorem mkdvSolitaryWave_def (s z : ℝ) :
    mkdvSolitaryWave s z = √s / Real.cosh (√s * z) := by rfl

/-- Smoothness (`C^∞`) of the solitary wave `mkdvSolitaryWave s` for all `s : ℝ`. -/
theorem contDiff_mkdvSolitaryWave (s : ℝ) : ContDiff ℝ ∞ (mkdvSolitaryWave s) := by
  have hcosh_ne : ∀ z : ℝ, Real.cosh (√s * z) ≠ 0 := fun z ↦
    (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh (√s * z))).ne'
  exact contDiff_const.div (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)) hcosh_ne

private lemma deriv_mkdvSolitaryWave (s z : ℝ) :
    deriv (mkdvSolitaryWave s) z = -s * Real.sinh (√s * z) / Real.cosh (√s * z) ^ 2 := by
  have hne : Real.cosh (√s * z) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh (√s * z))).ne'
  have hinner : HasDerivAt (fun w : ℝ ↦ √s * w) (√s) z := by
    simpa using (hasDerivAt_id z).const_mul √s
  have hcosh : HasDerivAt (fun w : ℝ ↦ Real.cosh (√s * w)) (Real.sinh (√s * z) * √s) z :=
    (Real.hasDerivAt_cosh (√s * z)).comp z hinner
  have hdiv : HasDerivAt (mkdvSolitaryWave s)
      ((0 * Real.cosh (√s * z) - √s * (Real.sinh (√s * z) * √s)) / Real.cosh (√s * z) ^ 2) z :=
    (hasDerivAt_const z √s).div hcosh hne
  rw [hdiv.deriv]
  by_cases hs : 0 ≤ s
  · have hsq : √s * √s = s := Real.mul_self_sqrt hs
    calc (0 * Real.cosh (√s * z) - √s * (Real.sinh (√s * z) * √s)) / Real.cosh (√s * z) ^ 2
        = -(√s * √s) * Real.sinh (√s * z) / Real.cosh (√s * z) ^ 2 := by ring
      _ = -s * Real.sinh (√s * z) / Real.cosh (√s * z) ^ 2 := by rw [hsq]
  · have hs0 : √s = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hs)
    simp [hs0]

private lemma second_deriv_mkdvSolitaryWave {s : ℝ} (hs : 0 < s) (z : ℝ) :
    iteratedDeriv 2 (mkdvSolitaryWave s) z =
      s * mkdvSolitaryWave s z - 2 * mkdvSolitaryWave s z ^ 3 := by
  have hne : Real.cosh (√s * z) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh (√s * z))).ne'
  have hinner : HasDerivAt (fun w : ℝ ↦ √s * w) (√s) z := by
    simpa using (hasDerivAt_id z).const_mul √s
  have hcosh : HasDerivAt (fun w : ℝ ↦ Real.cosh (√s * w)) (Real.sinh (√s * z) * √s) z :=
    (Real.hasDerivAt_cosh (√s * z)).comp z hinner
  have hnum : HasDerivAt (fun w : ℝ ↦ -s * Real.sinh (√s * w))
      (-s * (Real.cosh (√s * z) * √s)) z :=
    ((Real.hasDerivAt_sinh (√s * z)).comp z hinner).const_mul (-s)
  have hden : HasDerivAt (fun w : ℝ ↦ Real.cosh (√s * w) ^ 2)
      (2 * Real.cosh (√s * z) * (Real.sinh (√s * z) * √s)) z := by
    convert hcosh.pow 2 using 1
    ring
  have hdiv := hnum.div hden (pow_ne_zero 2 hne)
  have hd2 : HasDerivAt (deriv (mkdvSolitaryWave s))
      ((-s * (Real.cosh (√s * z) * √s) * Real.cosh (√s * z) ^ 2 -
          -s * Real.sinh (√s * z) * (2 * Real.cosh (√s * z) * (Real.sinh (√s * z) * √s))) /
        (Real.cosh (√s * z) ^ 2) ^ 2) z :=
    hdiv.congr_of_eventuallyEq (Eventually.of_forall (deriv_mkdvSolitaryWave s))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs.le
  have hid : Real.sinh (√s * z) ^ 2 = Real.cosh (√s * z) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (√s * z)]
  simp only [mkdvSolitaryWave]
  field_simp [hne]
  rw [hid, hsq]
  ring

/-- For any `s > 0`, `mkdvSolitaryWave s` solves `U'' - s U + 2 U^3 = 0`, has zero energy
`(U')^2 = U^2 (s - U^2)` (`E = 0`), and defines a smooth solution of
`u_t + 6 u^2 u_x + u_{xxx} = 0`. -/
theorem mkdvSolitaryWave_solves_all {s : ℝ} (hs : 0 < s) :
    IsIntegratedTravelingWaveODE mkdvCharPoly 1 s 0 (mkdvSolitaryWave s) ∧
    HasTravelingEnergy mkdvCharPoly 1 s 0 0 (mkdvSolitaryWave s) ∧
    IsPgKdVSolution mkdvCharPoly 1 (travelingWave (mkdvSolitaryWave s) s) := by
  have hode : IsIntegratedTravelingWaveODE mkdvCharPoly 1 s 0 (mkdvSolitaryWave s) := by
    rw [isIntegratedTravelingWaveODE_mkdv_iff]
    refine ⟨(contDiff_mkdvSolitaryWave s).of_le (by norm_num), fun z ↦ ?_⟩
    rw [second_deriv_mkdvSolitaryWave hs z]
    ring
  have henergy : HasTravelingEnergy mkdvCharPoly 1 s 0 0 (mkdvSolitaryWave s) := by
    rw [hasTravelingEnergy_mkdv_iff]
    intro z
    rw [deriv_mkdvSolitaryWave s z]
    have hne : Real.cosh (√s * z) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh (√s * z))).ne'
    have hsq : √s ^ 2 = s := Real.sq_sqrt hs.le
    have hid : Real.sinh (√s * z) ^ 2 = Real.cosh (√s * z) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (√s * z)]
    simp only [mkdvSolitaryWave]
    field_simp [hne]
    rw [hid, hsq]
    ring
  have hpde : IsPgKdVSolution mkdvCharPoly 1 (travelingWave (mkdvSolitaryWave s) s) :=
    (isPgKdVSolution_travelingWave_iff_exists_integratedODE mkdvCharPoly 1 s
      (mkdvSolitaryWave s)).mpr ⟨0, hode⟩
  exact ⟨hode, henergy, hpde⟩

/-- At `E = 0` (`s > 0`), `U₀ = 0` is a double root of `R_4(U) = U^2 (s - U^2)`, the elliptic
discriminant vanishes (`Δ = 0`), and the orbit period integral `∫₀^{√s} dU / √(U^2 (s - U^2))`
diverges (not interval integrable). -/
theorem mkdvSolitaryWave_double_root_degeneration {s : ℝ} (hs : 0 < s) :
    let R0 := travelingCurvePoly mkdvCharPoly 1 s 0 0
    (∀ U : ℝ, R0.eval U = U ^ 2 * (s - U ^ 2)) ∧
    R0.eval 0 = 0 ∧
    R0.derivative.eval 0 = 0 ∧
    weierstrassDiscriminant (quarticWeierstrassG2 R0 0) (quarticWeierstrassG3 R0 0) = 0 ∧
    ¬ IntervalIntegrable (fun U : ℝ ↦ (√(R0.eval U))⁻¹) volume 0 √s := by
  intro R0
  have hR0_eval : ∀ U : ℝ, R0.eval U = U ^ 2 * (s - U ^ 2) := fun U ↦ by
    rw [travelingCurvePoly_eval_mkdv]
    ring
  have hR0_0 : R0.eval 0 = 0 := by
    rw [hR0_eval]
    ring
  have hd1 : R0.derivative.eval 0 = 0 := by
    have h := (R0.hasDerivAt 0).congr_of_eventuallyEq
      (Eventually.of_forall fun U ↦ (hR0_eval U).symm)
    have h0 : HasDerivAt (fun U : ℝ ↦ U ^ 2 * (s - U ^ 2)) 0 0 := by
      have h1 : HasDerivAt (fun U : ℝ ↦ U ^ 2) (2 * (0 : ℝ) ^ 1) 0 := hasDerivAt_pow 2 0
      have h2 : HasDerivAt (fun U : ℝ ↦ s - U ^ 2) (-(2 * (0 : ℝ) ^ 1)) 0 :=
        (hasDerivAt_pow 2 0).const_sub s
      convert h1.mul h2 using 1
      ring
    exact h.unique h0
  have hΔ : weierstrassDiscriminant (quarticWeierstrassG2 R0 0) (quarticWeierstrassG3 R0 0) = 0 :=
    weierstrassDiscriminant_eq_zero_of_double_root_at hd1
  have hpos : ∀ U ∈ Ioo (0 : ℝ) √s, 0 < R0.eval U := by
    intro U hU
    rw [hR0_eval]
    have hU2_pos : 0 < U ^ 2 := sq_pos_of_pos hU.1
    have hU2_lt : U ^ 2 < s := by
      have hsq : U ^ 2 < √s ^ 2 := by nlinarith [hU.1, hU.2]
      rwa [Real.sq_sqrt hs.le] at hsq
    exact mul_pos hU2_pos (sub_pos.mpr hU2_lt)
  have hnot_int := not_intervalIntegrable_inv_sqrt_of_double_root
    (Real.sqrt_pos.mpr hs) hR0_0 hd1 hpos
  exact ⟨hR0_eval, hR0_0, hd1, hΔ, hnot_int⟩

/-- **Homoclinic solitary-wave limit (`E → 0⁻`)**: for any fixed wave speed `s > 0` and phase
coordinate `z : ℝ`, the periodic Jacobi-`dn` family `mkdvPeriodicFamily s E z` converges to the
solitary wave `mkdvSolitaryWave s z = √s sech(√s z)` as `E → 0⁻`. -/
theorem tendsto_mkdvPeriodicFamily_nhdsLT_zero {s : ℝ} (hs : 0 < s) (z : ℝ) :
    Tendsto (fun E ↦ mkdvPeriodicFamily s E z) (𝓝[<] 0) (𝓝 (mkdvSolitaryWave s z)) := by
  have hmem_ioo : Ioo (-(s ^ 2) / 8) 0 ∈ 𝓝[<] (0 : ℝ) :=
    inter_mem
      (nhdsWithin_le_nhds (Ioi_mem_nhds (by nlinarith [sq_pos_of_pos hs] : -(s ^ 2) / 8 < 0)))
      self_mem_nhdsWithin
  have hδ_lim : Tendsto (fun E : ℝ ↦ √(s ^ 2 + 8 * E)) (𝓝[<] 0) (𝓝 s) := by
    have hcont : ContinuousAt (fun E : ℝ ↦ √(s ^ 2 + 8 * E)) 0 :=
      (continuous_const.add (continuous_const.mul continuous_id)).sqrt.continuousAt
    simpa [Real.sqrt_sq hs.le] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hb_lim : Tendsto (mkdvMaxRoot s) (𝓝[<] 0) (𝓝 √s) := by
    rw [show mkdvMaxRoot s = fun E ↦ √((s + √(s ^ 2 + 8 * E)) / 2) from
      funext (mkdvMaxRoot_def s)]
    have hinner : Tendsto (fun E : ℝ ↦ (s + √(s ^ 2 + 8 * E)) / 2) (𝓝[<] 0) (𝓝 s) := by
      simpa [show (s + s) / 2 = s by ring] using
        ((tendsto_const_nhds (x := s)).add hδ_lim).div_const 2
    exact hinner.sqrt
  have ha_lim : Tendsto (mkdvMinRoot s) (𝓝[<] 0) (𝓝 0) := by
    rw [show mkdvMinRoot s = fun E ↦ √((s - √(s ^ 2 + 8 * E)) / 2) from
      funext (mkdvMinRoot_def s)]
    have hinner : Tendsto (fun E : ℝ ↦ (s - √(s ^ 2 + 8 * E)) / 2) (𝓝[<] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := s)).sub hδ_lim).div_const 2
    have h := hinner.sqrt
    rwa [Real.sqrt_zero] at h
  have hk_lim_nhds : Tendsto (mkdvModulus s) (𝓝[<] 0) (𝓝 1) := by
    have hratio : Tendsto (fun E : ℝ ↦ mkdvMinRoot s E ^ 2 / mkdvMaxRoot s E ^ 2)
        (𝓝[<] 0) (𝓝 (0 ^ 2 / √s ^ 2)) :=
      (ha_lim.pow 2).div (hb_lim.pow 2) (sq_pos_of_pos (Real.sqrt_pos.mpr hs)).ne'
    have hrad : Tendsto (fun E : ℝ ↦ 1 - mkdvMinRoot s E ^ 2 / mkdvMaxRoot s E ^ 2)
        (𝓝[<] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
    rw [show mkdvModulus s = fun E ↦ √(1 - mkdvMinRoot s E ^ 2 / mkdvMaxRoot s E ^ 2) from
      funext (mkdvModulus_def s)]
    have h := hrad.sqrt
    rwa [Real.sqrt_one] at h
  have hk_lt1 : ∀ᶠ E in 𝓝[<] (0 : ℝ), mkdvModulus s E < 1 := by
    filter_upwards [hmem_ioo] with E hE
    obtain ⟨_, _, _, hk2, _, _⟩ := mkdv_turning_point_bounds hs hE.1 hE.2
    nlinarith [sq_nonneg (mkdvModulus s E - 1)]
  have hk_nhdsLT : Tendsto (mkdvModulus s) (𝓝[<] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk_lim_nhds hk_lt1
  have hdn_fixed : Tendsto (fun E : ℝ ↦ jacobiDn (mkdvModulus s E) (√s * z))
      (𝓝[<] 0) (𝓝 (1 / Real.cosh (√s * z))) :=
    (tendsto_jacobiDn_nhdsLT_one (√s * z)).comp hk_nhdsLT
  have hdn_lip : ∀ E ∈ Ioo (-(s ^ 2) / 8) 0,
      LipschitzWith 1 (jacobiDn (mkdvModulus s E)) := by
    intro E hE
    obtain ⟨_, _, _, hk2, _, _⟩ := mkdv_turning_point_bounds hs hE.1 hE.2
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun u ↦ (hasDerivAt_jacobiDn hk2 u).differentiableAt) fun u ↦ ?_
    rw [(hasDerivAt_jacobiDn hk2 u).deriv]
    set k := mkdvModulus s E
    have hsn : |jacobiSn k u| ≤ 1 := by
      simpa [jacobiSn_def] using Real.abs_sin_le_one (jacobiAm k u)
    have hcn : |jacobiCn k u| ≤ 1 := by
      simpa [jacobiCn_def] using Real.abs_cos_le_one (jacobiAm k u)
    have hk_le : k ^ 2 ≤ 1 := hk2.le
    have hnorm : ‖-k ^ 2 * jacobiSn k u * jacobiCn k u‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_sq]
      calc k ^ 2 * |jacobiSn k u| * |jacobiCn k u|
          ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    exact_mod_cast hnorm
  have hdiff_lim : Tendsto (fun E : ℝ ↦ dist (jacobiDn (mkdvModulus s E) (mkdvMaxRoot s E * z))
      (jacobiDn (mkdvModulus s E) (√s * z))) (𝓝[<] 0) (𝓝 0) := by
    have harg_dist : Tendsto (fun E : ℝ ↦ dist (mkdvMaxRoot s E * z) (√s * z))
        (𝓝[<] 0) (𝓝 0) := by
      simpa using (hb_lim.mul_const z).dist (tendsto_const_nhds (x := √s * z))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ harg_dist
    filter_upwards [hmem_ioo] with E hE
    simpa only [NNReal.coe_one, one_mul] using
      (hdn_lip E hE).dist_le_mul (mkdvMaxRoot s E * z) (√s * z)
  have hdn_moving : Tendsto (fun E : ℝ ↦ jacobiDn (mkdvModulus s E) (mkdvMaxRoot s E * z))
      (𝓝[<] 0) (𝓝 (1 / Real.cosh (√s * z))) := by
    have hsum_lim : Tendsto (fun E : ℝ ↦
        dist (jacobiDn (mkdvModulus s E) (mkdvMaxRoot s E * z))
            (jacobiDn (mkdvModulus s E) (√s * z)) +
          dist (jacobiDn (mkdvModulus s E) (√s * z)) (1 / Real.cosh (√s * z)))
        (𝓝[<] 0) (𝓝 0) := by
      simpa using hdiff_lim.add (tendsto_iff_dist_tendsto_zero.mp hdn_fixed)
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hsum_lim)
    exact Eventually.of_forall fun E ↦
      dist_triangle (jacobiDn (mkdvModulus s E) (mkdvMaxRoot s E * z))
        (jacobiDn (mkdvModulus s E) (√s * z)) (1 / Real.cosh (√s * z))
  rw [mkdvSolitaryWave_def, div_eq_mul_one_div]
  simp_rw [mkdvPeriodicFamily_def]
  exact hb_lim.mul hdn_moving

end SolitaryWaveLimit

/-! ### 2. Three-Period IVP Uniqueness and A Posteriori Verification Bound -/

section ThreePeriodIVP

/-- **A posteriori Grönwall error bound for IVP verification over `[0, 3 T]`**: let
`T = 2 K(3 / 4) / √(8 / 5)` be the exact orbit period of `mkdvPeriodicWave`. If any `C^2`
trajectory `V : ℝ → ℝ` on `I = [0, 3 T]` satisfies
1. initial state error `‖((V 0 - √(8 / 5), derivWithin V I 0) : ℝ × ℝ)‖ ≤ δ`,
2. state envelope `∀ z ∈ I, |V z| ≤ M`, and
3. pointwise ODE residual
   `∀ z ∈ I, |iteratedDerivWithin 2 V I z - 2 * V z + 2 * V z ^ 3| ≤ ε`,

then for `K = 2 + 6 * (max M √(8 / 5)) ^ 2` and every `z ∈ I`,
`|V z - mkdvPeriodicWave z| ≤ (δ + ε * z) * Real.exp (K * z)`. -/
theorem mkdvExampleIVP_error_bound
    {V : ℝ → ℝ} {M δ ε : ℝ}
    (hVdiff : ContDiffOn ℝ 2 V (Icc 0 (3 * (2 * legendreK √(3 / 4) / √(8 / 5)))))
    (hM : ∀ z ∈ Icc 0 (3 * (2 * legendreK √(3 / 4) / √(8 / 5))), |V z| ≤ M)
    (hinit : ‖((V 0 - √(8 / 5),
      derivWithin V (Icc 0 (3 * (2 * legendreK √(3 / 4) / √(8 / 5)))) 0) : ℝ × ℝ)‖ ≤ δ)
    (hdefect : ∀ z ∈ Icc 0 (3 * (2 * legendreK √(3 / 4) / √(8 / 5))),
      |iteratedDerivWithin 2 V (Icc 0 (3 * (2 * legendreK √(3 / 4) / √(8 / 5)))) z -
        2 * V z + 2 * V z ^ 3| ≤ ε) :
    let T := 2 * legendreK √(3 / 4) / √(8 / 5)
    let K := 2 + 6 * (max M √(8 / 5)) ^ 2
    ∀ z ∈ Icc 0 (3 * T),
      |V z - mkdvPeriodicWave z| ≤ (δ + ε * z) * Real.exp (K * z) := by
  intro T K z hz
  set I : Set ℝ := Icc 0 (3 * T)
  have hT_pos : 0 < T := mkdvPeriodicWave_period.2.2.2.1
  have hI_uniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by positivity)
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, by positivity⟩
  have hε_nn : 0 ≤ ε := (abs_nonneg _).trans (hdefect 0 h0I)
  obtain ⟨hUsmooth, _, hUode2, _⟩ := mkdvPeriodicWave_solves_all
  have hU_bounds := mkdvPeriodicWave_period.1
  have hU0 : mkdvPeriodicWave 0 = √(8 / 5) := mkdvPeriodicWave_period.2.1
  have hdU0 : deriv mkdvPeriodicWave 0 = 0 := mkdvPeriodicWave_period.2.2.1
  set e : ℝ → ℝ × ℝ :=
    fun w ↦ (V w - mkdvPeriodicWave w, derivWithin V I w - deriv mkdvPeriodicWave w)
  set e' : ℝ → ℝ × ℝ :=
    fun w ↦ (derivWithin V I w - deriv mkdvPeriodicWave w,
      iteratedDerivWithin 2 V I w - iteratedDeriv 2 mkdvPeriodicWave w)
  have he_deriv : ∀ w ∈ I, HasDerivWithinAt e (e' w) I w := by
    intro w hw
    have hVw : HasDerivWithinAt V (derivWithin V I w) I w :=
      ((hVdiff.differentiableOn (by norm_num)) w hw).hasDerivWithinAt
    have hdVw : HasDerivWithinAt (derivWithin V I) (iteratedDerivWithin 2 V I w) I w := by
      rw [iteratedDerivWithin_succ, ← iteratedDerivWithin_one]
      exact ((hVdiff.differentiableOn_iteratedDerivWithin (by norm_num) hI_uniq)
        w hw).hasDerivWithinAt
    have hUw : HasDerivWithinAt mkdvPeriodicWave (deriv mkdvPeriodicWave w) I w :=
      ((hUsmooth.differentiable (by norm_num)) w).hasDerivAt.hasDerivWithinAt
    have hdUw : HasDerivWithinAt (deriv mkdvPeriodicWave)
        (iteratedDeriv 2 mkdvPeriodicWave w) I w := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (((hUsmooth.iterate_deriv 1).differentiable
        (by norm_num)) w).hasDerivAt.hasDerivWithinAt
    exact (hVw.sub hUw).prodMk (hdVw.sub hdUw)
  have he_init : ‖e 0‖ ≤ δ := by
    simpa [e, hU0, hdU0] using hinit
  have he_bound : ∀ w ∈ I, ‖e' w‖ ≤ K * ‖e w‖ + ε := by
    intro w hw
    set R := max M √(8 / 5)
    have hVw_R : |V w| ≤ R := (hM w hw).trans (le_max_left _ _)
    have hUw_R : |mkdvPeriodicWave w| ≤ R := by
      have hpos : 0 ≤ mkdvPeriodicWave w :=
        (Real.sqrt_nonneg (2 / 5)).trans (hU_bounds w).1
      rw [abs_of_nonneg hpos]
      exact (hU_bounds w).2.trans (le_max_right _ _)
    have hK_ge1 : 1 ≤ K := by
      have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
      linarith
    have hcomp1 : ‖(e' w).1‖ ≤ K * ‖e w‖ + ε := by
      have h1 : ‖(e' w).1‖ ≤ ‖e w‖ := le_max_right _ _
      have h2 : ‖e w‖ ≤ K * ‖e w‖ := le_mul_of_one_le_left (norm_nonneg _) hK_ge1
      linarith
    have hcomp2 : ‖(e' w).2‖ ≤ K * ‖e w‖ + ε := by
      set r := iteratedDerivWithin 2 V I w - 2 * V w + 2 * V w ^ 3
      have hV2 : iteratedDerivWithin 2 V I w = 2 * V w - 2 * V w ^ 3 + r := by
        dsimp [r]
        ring
      have hU2 : iteratedDeriv 2 mkdvPeriodicWave w =
          2 * mkdvPeriodicWave w - 2 * mkdvPeriodicWave w ^ 3 := by
        linarith [hUode2 w]
      have hdiff_id : (e' w).2 =
          2 * (V w - mkdvPeriodicWave w) *
            (1 - (V w ^ 2 + V w * mkdvPeriodicWave w + mkdvPeriodicWave w ^ 2)) + r := by
        simp only [e', hV2, hU2]
        ring
      have hpoly_le : |1 - (V w ^ 2 + V w * mkdvPeriodicWave w + mkdvPeriodicWave w ^ 2)| ≤
          1 + 3 * R ^ 2 := by
        calc |1 - (V w ^ 2 + V w * mkdvPeriodicWave w + mkdvPeriodicWave w ^ 2)|
            ≤ |1| + |V w ^ 2 + V w * mkdvPeriodicWave w + mkdvPeriodicWave w ^ 2| :=
              abs_sub _ _
          _ ≤ 1 + (|V w| ^ 2 + |V w| * |mkdvPeriodicWave w| + |mkdvPeriodicWave w| ^ 2) := by
              have h1 : |V w ^ 2 + V w * mkdvPeriodicWave w + mkdvPeriodicWave w ^ 2| ≤
                  |V w ^ 2 + V w * mkdvPeriodicWave w| + |mkdvPeriodicWave w ^ 2| :=
                abs_add_le _ _
              have h2 : |V w ^ 2 + V w * mkdvPeriodicWave w| ≤
                  |V w ^ 2| + |V w * mkdvPeriodicWave w| :=
                abs_add_le _ _
              simp only [abs_sq, abs_mul] at h1 h2
              norm_num
              linarith
          _ ≤ 1 + (R ^ 2 + R * R + R ^ 2) := by gcongr
          _ = 1 + 3 * R ^ 2 := by ring
      have hVU_le : |V w - mkdvPeriodicWave w| ≤ ‖e w‖ := le_max_left _ _
      calc ‖(e' w).2‖
          = |2 * (V w - mkdvPeriodicWave w) *
              (1 - (V w ^ 2 + V w * mkdvPeriodicWave w + mkdvPeriodicWave w ^ 2)) + r| := by
              rw [Real.norm_eq_abs, hdiff_id]
        _ ≤ |2 * (V w - mkdvPeriodicWave w) *
              (1 - (V w ^ 2 + V w * mkdvPeriodicWave w + mkdvPeriodicWave w ^ 2))| + |r| :=
              abs_add_le _ _
        _ = 2 * |V w - mkdvPeriodicWave w| *
              |1 - (V w ^ 2 + V w * mkdvPeriodicWave w + mkdvPeriodicWave w ^ 2)| + |r| := by
              rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        _ ≤ 2 * ‖e w‖ * (1 + 3 * R ^ 2) + ε := by
              gcongr
              exact hdefect w hw
        _ = K * ‖e w‖ + ε := by
              dsimp [K, R]
              ring
    rw [Prod.norm_def]
    exact max_le hcomp1 hcomp2
  have hgron := norm_le_gronwallBound_of_norm_derivWithin_le h0I he_deriv he_init he_bound z hz
  have hz_nn : 0 ≤ z := hz.1
  have habs_z : |z - 0| = z := by
    rw [sub_zero, abs_of_nonneg hz_nn]
  have hK_pos : 0 < K := by
    have hR2 : 0 ≤ (max M √(8 / 5)) ^ 2 := sq_nonneg _
    linarith
  rw [habs_z, gronwallBound_of_K_ne_0 hK_pos.ne'] at hgron
  have hexp_le : Real.exp (K * z) - 1 ≤ K * z * Real.exp (K * z) := by
    have h1 := Real.add_one_le_exp (-(K * z))
    have h2 : (1 - K * z) * Real.exp (K * z) ≤ Real.exp (-(K * z)) * Real.exp (K * z) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  have hrem_le : (ε / K) * (Real.exp (K * z) - 1) ≤ ε * z * Real.exp (K * z) := by
    calc (ε / K) * (Real.exp (K * z) - 1)
        ≤ (ε / K) * (K * z * Real.exp (K * z)) :=
          mul_le_mul_of_nonneg_left hexp_le (div_nonneg hε_nn hK_pos.le)
      _ = ε * z * Real.exp (K * z) := by
          field_simp [hK_pos.ne']
  have hval_le : |V z - mkdvPeriodicWave z| ≤ ‖e z‖ := le_max_left _ _
  linarith

/-- **Three-period IVP uniqueness**: any `C^2` solution `V` of `U'' - 2 U + 2 U^3 = 0` on
`I = [0, 3 T]` (`T = 2 K(3 / 4) / √(8 / 5)`) with `V 0 = √(8 / 5)` and `derivWithin V I 0 = 0`
agrees identically with `mkdvPeriodicWave` on `[0, 3 T]`. -/
theorem mkdvExampleIVP_unique
    {V : ℝ → ℝ}
    (hVdiff : ContDiffOn ℝ 2 V (Icc 0 (3 * (2 * legendreK √(3 / 4) / √(8 / 5)))))
    (hV0 : V 0 = √(8 / 5))
    (hdV0 : derivWithin V (Icc 0 (3 * (2 * legendreK √(3 / 4) / √(8 / 5)))) 0 = 0)
    (hVode : ∀ z ∈ Icc 0 (3 * (2 * legendreK √(3 / 4) / √(8 / 5))),
      iteratedDerivWithin 2 V (Icc 0 (3 * (2 * legendreK √(3 / 4) / √(8 / 5)))) z -
        2 * V z + 2 * V z ^ 3 = 0) :
    let T := 2 * legendreK √(3 / 4) / √(8 / 5)
    ∀ z ∈ Icc 0 (3 * T), V z = mkdvPeriodicWave z := by
  intro T z hz
  have hT_pos : 0 < T := mkdvPeriodicWave_period.2.2.2.1
  obtain ⟨zmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr (by positivity)⟩
    hVdiff.continuousOn.abs
  have hinit : ‖((V 0 - √(8 / 5),
      derivWithin V (Icc 0 (3 * (2 * legendreK √(3 / 4) / √(8 / 5)))) 0) : ℝ × ℝ)‖ ≤ 0 := by
    rw [hV0, hdV0, sub_self, Prod.norm_def, norm_zero, max_self]
  have hdefect : ∀ w ∈ Icc 0 (3 * T),
      |iteratedDerivWithin 2 V (Icc 0 (3 * T)) w - 2 * V w + 2 * V w ^ 3| ≤ 0 := fun w hw ↦ by
    rw [hVode w hw, abs_zero]
  have herr := mkdvExampleIVP_error_bound hVdiff (fun w hw ↦ hmax hw) hinit hdefect z hz
  simp only [zero_add, zero_mul, abs_nonpos_iff, sub_eq_zero] at herr
  exact herr

end ThreePeriodIVP

end Papers.arxiv_2609_12006
