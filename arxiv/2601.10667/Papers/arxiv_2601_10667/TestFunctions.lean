module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuxing Zhou, "Stable
   evaluation of derivatives for barycentric and continued fraction representations of rational
   functions", arXiv:2601.10667 (v2), https://arxiv.org/abs/2601.10667, DOI:
   https://doi.org/10.1007/s40687-026-00655-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2601_10667.BarycentricHigherDeriv
public import Papers.arxiv_2601_10667.ThieleHigherDeriv

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Section 4 Test Functions, Derivative Normalization, Grids, and Error Functionals

Formalization of the Section 4 numerical-experiment setup from Tobin A. Driscoll and Yuxing Zhou,
*Stable evaluation of derivatives for barycentric and continued fraction representations of rational
functions* (`arXiv:2601.10667v2`, `main.tex`,
, compiled lines 272--376): domains `[-1, 1]` and the unit circle, the
scaling wrapper `scaledFun`, Table 1 and Table 2 test functions with regularity and complex
singularity characterizations, max-norm derivative normalization `derivInfNorm`, uniform and
near-node test grids `T_f`, exact error functionals (including the Schneider--Werner
first-derivative formula error), zero-error self-evaluation theorems for Algorithms 1, 2, and
Schneider--Werner, and a 3-node sanity witness.

Scope note: empirical Julia/`Double64` benchmark numbers in Tables 3--4
(`main.tex`, compiled lines 321--357), Figures 2--3
(compiled lines 363--375), and Section 5 empirical stability remarks (,
compiled lines 378--384) lie outside formalization scope.

## Main declarations

* **Domains**: `Papers.arxiv_2601_10667.intervalDomain`,
  `Papers.arxiv_2601_10667.isCompact_intervalDomain`,
  `Papers.arxiv_2601_10667.nonempty_intervalDomain`,
  `Papers.arxiv_2601_10667.unitCircleDomain`,
  `Papers.arxiv_2601_10667.isCompact_unitCircleDomain`,
  `Papers.arxiv_2601_10667.nonempty_unitCircleDomain`.
* **Scaling & Table 1**: `Papers.arxiv_2601_10667.scaledFun`,
  `Papers.arxiv_2601_10667.iteratedDeriv_scaledFun`,
  `Papers.arxiv_2601_10667.intervalExpSinRaw`,
  `Papers.arxiv_2601_10667.intervalCos20Raw`,
  `Papers.arxiv_2601_10667.intervalTanhRaw`,
  `Papers.arxiv_2601_10667.intervalLogRaw`,
  `Papers.arxiv_2601_10667.intervalArctanRaw`, regularity lemmas,
  `Papers.arxiv_2601_10667.cosh_div_eq_zero_iff`,
  `Papers.arxiv_2601_10667.cosh_div_ne_zero_of_abs_im_lt`,
  `Papers.arxiv_2601_10667.intervalTanhRaw_nearest_poles`,
  `Papers.arxiv_2601_10667.analyticAt_complexTanhDiv`,
  `Papers.arxiv_2601_10667.logTestArg_eq_zero_iff`,
  `Papers.arxiv_2601_10667.arctanTestSing_eq_zero_iff`,
  `Papers.arxiv_2601_10667.analyticAt_complexArctanDiv`.
* **Table 2**: `Papers.arxiv_2601_10667.circleExpSinRaw`,
  `Papers.arxiv_2601_10667.circleCosPow10Raw`,
  `Papers.arxiv_2601_10667.circleLogRaw`,
  `Papers.arxiv_2601_10667.circleSqrtRaw`,
  `Papers.arxiv_2601_10667.circleTanInvPow4Raw`, regularity on `unitCircleDomain`,
  `Papers.arxiv_2601_10667.cos_zpow_neg_four_ne_zero`,
  `Papers.arxiv_2601_10667.circleSqrtArg_eq_zero_iff`,
  `Papers.arxiv_2601_10667.cos_zpow_neg_four_eq_zero_iff`,
  `Papers.arxiv_2601_10667.sin_ne_zero_of_cos_eq_zero`,
  `Papers.arxiv_2601_10667.circleTanInvPow4Raw_poles_accum_zero`.
* **Normalization**: `Papers.arxiv_2601_10667.derivInfNorm`,
  `Papers.arxiv_2601_10667.isGreatest_derivInfNorm`,
  `Papers.arxiv_2601_10667.derivInfNorm_scaledFun`,
  `Papers.arxiv_2601_10667.exists_pos_derivInfNorm_scaled_eq_one`,
  and `m = 1, 2` witnesses for `intervalExpSinRaw`, `intervalCos20Raw`, `circleExpSinRaw`.
* **Grids, errors & witness**: `Papers.arxiv_2601_10667.intervalUniformGrid`,
  `Papers.arxiv_2601_10667.circleUniformGrid`,
  `Papers.arxiv_2601_10667.nearNodeOffset`,
  `Papers.arxiv_2601_10667.intervalNearNodes`,
  `Papers.arxiv_2601_10667.circleNearNodes`,
  `Papers.arxiv_2601_10667.intervalTestSet`,
  `Papers.arxiv_2601_10667.circleTestSet`,
  `Papers.arxiv_2601_10667.baryFormulaError`,
  `Papers.arxiv_2601_10667.tcfFormulaError`,
  `Papers.arxiv_2601_10667.swDerivEval`,
  `Papers.arxiv_2601_10667.swDerivEval_eq_deriv`,
  `Papers.arxiv_2601_10667.swFirstDerivError`,
  `Papers.arxiv_2601_10667.baryFormulaError_self_eq_zero`,
  `Papers.arxiv_2601_10667.tcfFormulaError_self_eq_zero`,
  `Papers.arxiv_2601_10667.swFirstDerivError_self_eq_zero`,
  `Papers.arxiv_2601_10667.section4_three_node_witness`.

## Source correspondence

In `main.tex` (`arXiv:2601.10667v2`, ,
lines 272--376):
* Setup & scaling (lines 275, 288, 303): `Papers.arxiv_2601_10667.intervalDomain`,
  `Papers.arxiv_2601_10667.unitCircleDomain`,
  `Papers.arxiv_2601_10667.scaledFun`,
  `Papers.arxiv_2601_10667.derivInfNorm`,
  `Papers.arxiv_2601_10667.exists_pos_derivInfNorm_scaled_eq_one`.
* Table 1 (, lines 277--290): $f_E$ (`intervalExpSinRaw`), $f_C$
  (`intervalCos20Raw`), $f_T$ (`intervalTanhRaw`, `cosh_div_eq_zero_iff`,
  `cosh_div_ne_zero_of_abs_im_lt`, `intervalTanhRaw_nearest_poles`, `analyticAt_complexTanhDiv`),
  $f_L$ (`intervalLogRaw`, `logTestArg_eq_zero_iff`), $f_A$ (`intervalArctanRaw`,
  `arctanTestSing_eq_zero_iff`, `analyticAt_complexArctanDiv`), with `analyticAt_*` and
  `contDiffAt_*`.
* Table 2 (, lines 292--305): $f_E$ (`circleExpSinRaw`), $f_O$
  (`circleCosPow10Raw`), $f_L$ (`circleLogRaw`, `logTestArg_eq_zero_iff`), $f_S$ (`circleSqrtRaw`,
  `circleSqrtArg_eq_zero_iff`), $f_M$ (`circleTanInvPow4Raw`, `cos_zpow_neg_four_ne_zero`,
  `cos_zpow_neg_four_eq_zero_iff`, `sin_ne_zero_of_cos_eq_zero`,
  `circleTanInvPow4Raw_poles_accum_zero`), with `analyticAt_*` and `contDiffAt_*`.
* Test set $T_f$ & errors (lines 307--319): `intervalUniformGrid`, `circleUniformGrid`,
  `nearNodeOffset`, `intervalNearNodes`, `circleNearNodes`, `intervalTestSet`, `circleTestSet`,
  `baryFormulaError`, `tcfFormulaError`, `swDerivEval`, `swDerivEval_eq_deriv`,
  `swFirstDerivError`, `*_self_eq_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10667

open Filter Set Topology

/-! ### Section 4 Domains -/

section Domains

/-- Real closed interval domain `[-1, 1]`. -/
def intervalDomain : Set ℝ := Set.Icc (-1 : ℝ) 1
theorem intervalDomain_def : intervalDomain = Set.Icc (-1 : ℝ) 1 := by rfl
@[simp] theorem mem_intervalDomain_iff (x : ℝ) : x ∈ intervalDomain ↔ -1 ≤ x ∧ x ≤ 1 := by
  rw [intervalDomain_def, Set.mem_Icc]
/-- Compactness of `Papers.arxiv_2601_10667.intervalDomain`. -/
theorem isCompact_intervalDomain : IsCompact intervalDomain := by
  rw [intervalDomain_def]; exact isCompact_Icc
/-- Nonemptiness of `Papers.arxiv_2601_10667.intervalDomain`. -/
theorem nonempty_intervalDomain : intervalDomain.Nonempty := ⟨0, by norm_num [intervalDomain_def]⟩

/-- Complex unit circle domain `{z : ℂ | ‖z‖ = 1}`. -/
noncomputable def unitCircleDomain : Set ℂ := Metric.sphere (0 : ℂ) 1
theorem unitCircleDomain_def : unitCircleDomain = Metric.sphere (0 : ℂ) 1 := by rfl
@[simp] theorem mem_unitCircleDomain_iff (ζ : ℂ) : ζ ∈ unitCircleDomain ↔ ‖ζ‖ = 1 := by
  simp [unitCircleDomain_def]
/-- Compactness of `Papers.arxiv_2601_10667.unitCircleDomain`. -/
theorem isCompact_unitCircleDomain : IsCompact unitCircleDomain := by
  rw [unitCircleDomain_def]; exact isCompact_sphere 0 1
/-- Nonemptiness of `Papers.arxiv_2601_10667.unitCircleDomain`. -/
theorem nonempty_unitCircleDomain : unitCircleDomain.Nonempty :=
  ⟨1, by simp [mem_unitCircleDomain_iff]⟩
/-- Every point of `Papers.arxiv_2601_10667.unitCircleDomain` is nonzero. -/
theorem unitCircleDomain_ne_zero {ζ : ℂ} (hζ : ζ ∈ unitCircleDomain) : ζ ≠ 0 := by
  intro h0; rw [h0, mem_unitCircleDomain_iff, norm_zero] at hζ; exact zero_ne_one hζ

end Domains

/-! ### Scaled Function Wrapper -/

section ScaledWrapper

/-- Constant-multiple scaling wrapper `z ↦ c * g z` representing `f = c · g`. -/
def scaledFun {𝕜 : Type*} [Mul 𝕜] (c : 𝕜) (g : 𝕜 → 𝕜) (z : 𝕜) : 𝕜 := c * g z
theorem scaledFun_def {𝕜 : Type*} [Mul 𝕜] (c : 𝕜) (g : 𝕜 → 𝕜) (z : 𝕜) :
    scaledFun c g z = c * g z := by rfl
@[simp] theorem scaledFun_one {𝕜 : Type*} [MulOneClass 𝕜] (g : 𝕜 → 𝕜) :
    scaledFun (1 : 𝕜) g = g := by ext z; simp [scaledFun_def]
@[simp] theorem scaledFun_zero {𝕜 : Type*} [MulZeroClass 𝕜] (g : 𝕜 → 𝕜) :
    scaledFun (0 : 𝕜) g = 0 := by ext z; simp [scaledFun_def]
@[simp] theorem scaledFun_fun_zero {𝕜 : Type*} [MulZeroClass 𝕜] (c : 𝕜) :
    scaledFun c (0 : 𝕜 → 𝕜) = 0 := by ext z; simp [scaledFun_def]
/-- Linearity of `iteratedDeriv` under constant scaling
`Papers.arxiv_2601_10667.scaledFun`. -/
theorem iteratedDeriv_scaledFun {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (c : 𝕜) (g : 𝕜 → 𝕜) (m : ℕ) (z : 𝕜) :
    iteratedDeriv m (scaledFun c g) z = c * iteratedDeriv m g z := by
  rw [show scaledFun c g = fun x ↦ c * g x from funext (scaledFun_def c g)]
  exact iteratedDeriv_const_mul_field c g
/-- Constant scaling preserves `AnalyticAt`. -/
theorem analyticAt_scaledFun {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {c : 𝕜} {g : 𝕜 → 𝕜} {z : 𝕜} (hg : AnalyticAt 𝕜 g z) : AnalyticAt 𝕜 (scaledFun c g) z := by
  rw [show scaledFun c g = fun x ↦ c * g x from funext (scaledFun_def c g)]
  exact analyticAt_const.mul hg
/-- Constant scaling preserves `ContDiffAt`. -/
theorem contDiffAt_scaledFun {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {s : WithTop ℕ∞} {c : 𝕜} {g : 𝕜 → 𝕜} {z : 𝕜} (hg : ContDiffAt 𝕜 s g z) :
    ContDiffAt 𝕜 s (scaledFun c g) z := by
  rw [show scaledFun c g = fun x ↦ c * g x from funext (scaledFun_def c g)]
  exact contDiffAt_const.mul hg

end ScaledWrapper

/-! ### Table 1: Interval Test Functions on `[-1, 1]` -/

section IntervalTestFunctions

/-- Unscaled entire real test function `x ↦ exp (sin x)`. -/
noncomputable def intervalExpSinRaw (x : ℝ) : ℝ := Real.exp (Real.sin x)
theorem intervalExpSinRaw_def (x : ℝ) : intervalExpSinRaw x = Real.exp (Real.sin x) := by rfl

/-- Unscaled oscillatory real test function `x ↦ cos (20 * x)`. -/
noncomputable def intervalCos20Raw (x : ℝ) : ℝ := Real.cos (20 * x)
theorem intervalCos20Raw_def (x : ℝ) : intervalCos20Raw x = Real.cos (20 * x) := by rfl

/-- Unscaled meromorphic real test function `x ↦ tanh (x / ε)`. -/
noncomputable def intervalTanhRaw (ε x : ℝ) : ℝ := Real.tanh (x / ε)
theorem intervalTanhRaw_def (ε x : ℝ) : intervalTanhRaw ε x = Real.tanh (x / ε) := by rfl

/-- Unscaled logarithmic branch-point real test function `x ↦ log (1 + ε - x)`. -/
noncomputable def intervalLogRaw (ε x : ℝ) : ℝ := Real.log (1 + ε - x)
theorem intervalLogRaw_def (ε x : ℝ) : intervalLogRaw ε x = Real.log (1 + ε - x) := by rfl

/-- Unscaled arctangent branch-point real test function `x ↦ arctan (x / ε)`. -/
noncomputable def intervalArctanRaw (ε x : ℝ) : ℝ := Real.arctan (x / ε)
theorem intervalArctanRaw_def (ε x : ℝ) : intervalArctanRaw ε x = Real.arctan (x / ε) := by rfl

/-- Complex pole locus of `z ↦ tanh (z / ε)` for `ε ≠ 0`: `cosh (z / ε) = 0` iff
`z = (2 * k + 1) * (π * ε / 2) * I` for some `k : ℤ`. -/
theorem cosh_div_eq_zero_iff {ε : ℝ} (hε : ε ≠ 0) (z : ℂ) :
    Complex.cosh (z / ε) = 0 ↔ ∃ k : ℤ, z = (2 * k + 1) * (Real.pi * ε / 2) * Complex.I := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hcosh : Complex.cosh (z / ε) = Complex.cos ((z / ε) * Complex.I) := by
    rw [← Complex.cosh_neg (z / ε)]
    have hmul : -(z / ε) = ((z / ε) * Complex.I) * Complex.I := by
      rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
    rw [hmul, Complex.cosh_mul_I]
  rw [hcosh, Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k - 1, ?_⟩
    have hmul : z / ε = ((z / ε) * Complex.I) * (-Complex.I) := by
      rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    rw [hk] at hmul
    rw [(div_eq_iff hεc).mp hmul]
    push_cast; ring
  · rintro ⟨k, rfl⟩
    refine ⟨-k - 1, ?_⟩
    push_cast
    calc ((2 * (k : ℂ) + 1) * ((Real.pi : ℂ) * (ε : ℂ) / 2) * Complex.I / (ε : ℂ)) *
          Complex.I
        = ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2) * ((ε : ℂ) / (ε : ℂ)) *
            (Complex.I * Complex.I) := by ring
      _ = (2 * (-(k : ℂ) - 1) + 1) * (Real.pi : ℂ) / 2 := by
          rw [div_self hεc, Complex.I_mul_I]; ring

/-- Complex branch-point characterization for `z ↦ log (1 + ε - z)`. -/
theorem logTestArg_eq_zero_iff (ε : ℝ) (z : ℂ) : 1 + (ε : ℂ) - z = 0 ↔ z = 1 + ε :=
  sub_eq_zero.trans eq_comm

/-- Complex branch-point characterization for `z ↦ arctan (z / ε)` when `ε ≠ 0`. -/
theorem arctanTestSing_eq_zero_iff {ε : ℝ} (hε : ε ≠ 0) (z : ℂ) :
    1 + (z / (ε : ℂ)) ^ 2 = 0 ↔ z = Complex.I * ε ∨ z = -(Complex.I * ε) := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have h1 : 1 + (z / (ε : ℂ)) ^ 2 = 0 ↔ (z / (ε : ℂ)) ^ 2 = Complex.I ^ 2 := by
    rw [Complex.I_sq]; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [h1, sq_eq_sq_iff_eq_or_eq_neg, div_eq_iff hεc, div_eq_iff hεc, neg_mul]

/-- Real analyticity of `Papers.arxiv_2601_10667.intervalExpSinRaw` everywhere on `ℝ`. -/
theorem analyticAt_intervalExpSinRaw (x : ℝ) : AnalyticAt ℝ intervalExpSinRaw x := by
  rw [show intervalExpSinRaw = fun t ↦ Real.exp (Real.sin t) from funext intervalExpSinRaw_def]
  exact analyticAt_rexp.comp Real.analyticAt_sin

/-- Arbitrary-order smoothness of `Papers.arxiv_2601_10667.intervalExpSinRaw` on `ℝ`. -/
theorem contDiffAt_intervalExpSinRaw (s : WithTop ℕ∞) (x : ℝ) :
    ContDiffAt ℝ s intervalExpSinRaw x := (analyticAt_intervalExpSinRaw x).contDiffAt

/-- Real analyticity of `Papers.arxiv_2601_10667.intervalCos20Raw` everywhere on `ℝ`. -/
theorem analyticAt_intervalCos20Raw (x : ℝ) : AnalyticAt ℝ intervalCos20Raw x := by
  rw [show intervalCos20Raw = fun t ↦ Real.cos (20 * t) from funext intervalCos20Raw_def]
  exact Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)

/-- Arbitrary-order smoothness of `Papers.arxiv_2601_10667.intervalCos20Raw` on `ℝ`. -/
theorem contDiffAt_intervalCos20Raw (s : WithTop ℕ∞) (x : ℝ) :
    ContDiffAt ℝ s intervalCos20Raw x := (analyticAt_intervalCos20Raw x).contDiffAt

/-- Nonvanishing of `Complex.cosh (z / ε)` on the horizontal strip
`|z.im| < Real.pi * |ε| / 2` for `ε ≠ 0`. -/
theorem cosh_div_ne_zero_of_abs_im_lt {ε : ℝ} (hε : ε ≠ 0) {z : ℂ}
    (hz : |z.im| < Real.pi * |ε| / 2) : Complex.cosh (z / ε) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := (cosh_div_eq_zero_iff hε z).mp h0
  have him : z.im = (2 * (k : ℝ) + 1) * (Real.pi * ε / 2) := by
    rw [hk]
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hk_ge : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    have hk_int : (1 : ℤ) ≤ |2 * k + 1| := by
      rcases le_or_gt 0 k with hk0 | hk0
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    exact_mod_cast hk_int
  have habs : Real.pi * |ε| / 2 ≤ |z.im| := by
    rw [him, abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact le_mul_of_one_le_left (by positivity) hk_ge
  linarith

/-- Nearest complex poles of `z ↦ tanh (z / ε)` for `ε ≠ 0`: every zero of `cosh (z / ε)` has
nonzero numerator `sinh (z / ε) ≠ 0` and norm at least `π * |ε| / 2`, and `± (π * ε / 2) * I`
attain `cosh = 0` with norm `π * |ε| / 2`. -/
theorem intervalTanhRaw_nearest_poles {ε : ℝ} (hε : ε ≠ 0) :
    (∀ z : ℂ, Complex.cosh (z / ε) = 0 → Complex.sinh (z / ε) ≠ 0 ∧ Real.pi * |ε| / 2 ≤ ‖z‖) ∧
      Complex.cosh (((Real.pi * ε / 2 : ℝ) * Complex.I) / ε) = 0 ∧
      Complex.cosh ((-((Real.pi * ε / 2 : ℝ) * Complex.I)) / ε) = 0 ∧
      ‖((Real.pi * ε / 2 : ℝ) * Complex.I)‖ = Real.pi * |ε| / 2 := by
  refine ⟨fun z hz ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro hsinh
    have h1 := Complex.cosh_sq_sub_sinh_sq (z / ε)
    rw [hz, hsinh] at h1
    norm_num at h1
  · exact le_trans (not_lt.mp fun hlt ↦ cosh_div_ne_zero_of_abs_im_lt hε hlt hz)
      (Complex.abs_im_le_norm z)
  · rw [cosh_div_eq_zero_iff hε]
    exact ⟨0, by push_cast; ring⟩
  · rw [cosh_div_eq_zero_iff hε]
    exact ⟨-1, by push_cast; ring⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Complex analyticity of `z ↦ Complex.tanh (z / ε)` on the horizontal strip
`|z.im| < Real.pi * |ε| / 2` for `ε ≠ 0`. -/
theorem analyticAt_complexTanhDiv {ε : ℝ} (hε : ε ≠ 0) {z : ℂ}
    (hz : |z.im| < Real.pi * |ε| / 2) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.tanh (w / ε)) z := by
  rw [show (fun w : ℂ ↦ Complex.tanh (w / ε)) =
      fun w ↦ Complex.sinh (w / ε) / Complex.cosh (w / ε) from
    funext fun w ↦ Complex.tanh_eq_sinh_div_cosh _]
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ w / (ε : ℂ)) z := analyticAt_id.div_const
  exact (Complex.analyticAt_sinh.comp hlin).div (Complex.analyticAt_cosh.comp hlin)
    (cosh_div_ne_zero_of_abs_im_lt hε hz)

/-- Real analyticity of `Papers.arxiv_2601_10667.intervalTanhRaw ε` on `ℝ` for `ε ≠ 0`. -/
theorem analyticAt_intervalTanhRaw {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    AnalyticAt ℝ (intervalTanhRaw ε) x := by
  have hstrip : |(x : ℂ).im| < Real.pi * |ε| / 2 := by
    rw [Complex.ofReal_im, abs_zero]
    exact div_pos (mul_pos Real.pi_pos (abs_pos.mpr hε)) two_pos
  rw [show intervalTanhRaw ε = fun t : ℝ ↦ (Complex.tanh ((t : ℂ) / ε)).re from by
    funext t
    rw [intervalTanhRaw_def, ← Complex.ofReal_re (Real.tanh (t / ε)), Complex.ofReal_tanh,
      Complex.ofReal_div]]
  exact (analyticAt_complexTanhDiv hε hstrip).re_ofReal

/-- Arbitrary-order smoothness of `Papers.arxiv_2601_10667.intervalTanhRaw ε` on `ℝ` for
`ε ≠ 0`. -/
theorem contDiffAt_intervalTanhRaw {ε : ℝ} (hε : ε ≠ 0) (s : WithTop ℕ∞) (x : ℝ) :
    ContDiffAt ℝ s (intervalTanhRaw ε) x := (analyticAt_intervalTanhRaw hε x).contDiffAt

/-- Real analyticity of `Papers.arxiv_2601_10667.intervalLogRaw ε` on `intervalDomain` for
`0 < ε`. -/
theorem analyticAt_intervalLogRaw {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ intervalDomain) :
    AnalyticAt ℝ (intervalLogRaw ε) x := by
  rw [show intervalLogRaw ε = fun t ↦ Real.log (1 + ε - t) from funext (intervalLogRaw_def ε)]
  have hx1 : x ≤ 1 := (mem_intervalDomain_iff x).mp hx |>.2
  exact (analyticAt_const.sub analyticAt_id).log (by change 0 < 1 + ε - x; linarith)

/-- Arbitrary-order smoothness of `Papers.arxiv_2601_10667.intervalLogRaw ε` on `intervalDomain`
for `0 < ε`. -/
theorem contDiffAt_intervalLogRaw {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ intervalDomain)
    (s : WithTop ℕ∞) : ContDiffAt ℝ s (intervalLogRaw ε) x :=
  (analyticAt_intervalLogRaw hε hx).contDiffAt

private lemma arctanTestArg_mem_slitPlane_of_abs_im_lt {ε : ℝ} (hε : ε ≠ 0) {z : ℂ}
    (hz : |z.im| < |ε|) :
    1 - (z / (ε : ℂ)) * Complex.I ≠ 0 ∧
      (1 + (z / (ε : ℂ)) * Complex.I) / (1 - (z / (ε : ℂ)) * Complex.I) ∈ Complex.slitPlane := by
  set u : ℝ := z.re / ε
  set v : ℝ := z.im / ε
  have hw_re : (z / (ε : ℂ)).re = u := by
    simp [u, div_eq_mul_inv, Complex.mul_re, ← Complex.ofReal_inv]
  have hw_im : (z / (ε : ℂ)).im = v := by
    simp [v, div_eq_mul_inv, Complex.mul_im, ← Complex.ofReal_inv]
  have hv_abs : |v| < 1 := by
    rw [show v = z.im / ε from rfl, abs_div]
    exact (div_lt_one (abs_pos.mpr hε)).mpr hz
  have hv1 : 0 < 1 + v := by linarith [(abs_lt.mp hv_abs).1]
  have h1v : 0 < 1 - v := by linarith [(abs_lt.mp hv_abs).2]
  have hden : 1 - (z / (ε : ℂ)) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, hw_im, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, Complex.zero_re] at hre
    linarith
  refine ⟨hden, ?_⟩
  rw [Complex.mem_slitPlane_iff]
  by_cases hu : u = 0
  · left
    have hw_eq : z / (ε : ℂ) = (v : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hw_re, hw_im, hu]
    have hquot : (1 + (z / (ε : ℂ)) * Complex.I) / (1 - (z / (ε : ℂ)) * Complex.I) =
        (((1 - v) / (1 + v) : ℝ) : ℂ) := by
      rw [hw_eq]
      have hmul : (v : ℂ) * Complex.I * Complex.I = -(v : ℂ) := by
        rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
      rw [hmul, ← sub_eq_add_neg, sub_neg_eq_add]
      push_cast; rfl
    rw [hquot, Complex.ofReal_re]
    exact div_pos h1v hv1
  · right
    have him : ((1 + (z / (ε : ℂ)) * Complex.I) /
        (1 - (z / (ε : ℂ)) * Complex.I)).im = (2 * u) / ((1 + v) ^ 2 + u ^ 2) := by
      rw [Complex.div_im]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, hw_re, hw_im, Complex.I_re,
        mul_zero, Complex.I_im, mul_one, Complex.add_im, Complex.one_im, Complex.mul_im,
        zero_add, Complex.sub_re, Complex.sub_im, zero_sub, Complex.normSq_apply]
      ring
    rw [him]
    exact div_ne_zero (mul_ne_zero two_ne_zero hu) (by positivity)

/-- Complex analyticity of `z ↦ Complex.arctan (z / ε)` on the horizontal strip
`|z.im| < |ε|` for `ε ≠ 0`. -/
theorem analyticAt_complexArctanDiv {ε : ℝ} (hε : ε ≠ 0) {z : ℂ} (hz : |z.im| < |ε|) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.arctan (w / ε)) z := by
  obtain ⟨hden, hslit⟩ := arctanTestArg_mem_slitPlane_of_abs_im_lt hε hz
  rw [show (fun w : ℂ ↦ Complex.arctan (w / ε)) =
      fun w ↦ (-Complex.I / 2) *
        Complex.log ((1 + (w / ε) * Complex.I) / (1 - (w / ε) * Complex.I)) from rfl]
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ w / (ε : ℂ)) z := analyticAt_id.div_const
  exact analyticAt_const.mul (AnalyticAt.clog
    ((analyticAt_const.add (hlin.mul analyticAt_const)).div
      (analyticAt_const.sub (hlin.mul analyticAt_const)) hden) hslit)

/-- Real analyticity of `Papers.arxiv_2601_10667.intervalArctanRaw ε` on `ℝ` for `ε ≠ 0`. -/
theorem analyticAt_intervalArctanRaw {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    AnalyticAt ℝ (intervalArctanRaw ε) x := by
  have hstrip : |(x : ℂ).im| < |ε| := by
    rw [Complex.ofReal_im, abs_zero]
    exact abs_pos.mpr hε
  rw [show intervalArctanRaw ε = fun t : ℝ ↦ (Complex.arctan ((t : ℂ) / ε)).re from by
    funext t
    rw [intervalArctanRaw_def, ← Complex.ofReal_re (Real.arctan (t / ε)), Complex.ofReal_arctan,
      Complex.ofReal_div]]
  exact (analyticAt_complexArctanDiv hε hstrip).re_ofReal

/-- Arbitrary-order smoothness of `Papers.arxiv_2601_10667.intervalArctanRaw ε` on `ℝ` for
`ε ≠ 0`. -/
theorem contDiffAt_intervalArctanRaw {ε : ℝ} (hε : ε ≠ 0) (s : WithTop ℕ∞) (x : ℝ) :
    ContDiffAt ℝ s (intervalArctanRaw ε) x := (analyticAt_intervalArctanRaw hε x).contDiffAt

end IntervalTestFunctions

/-! ### Table 2: Unit Circle Test Functions -/

section CircleTestFunctions

/-- Unscaled entire complex test function `z ↦ exp (sin z)`. -/
noncomputable def circleExpSinRaw (z : ℂ) : ℂ := Complex.exp (Complex.sin z)
theorem circleExpSinRaw_def (z : ℂ) : circleExpSinRaw z = Complex.exp (Complex.sin z) := by rfl

/-- Unscaled oscillatory complex test function `z ↦ cos (z ^ 10)`. -/
noncomputable def circleCosPow10Raw (z : ℂ) : ℂ := Complex.cos (z ^ 10)
theorem circleCosPow10Raw_def (z : ℂ) : circleCosPow10Raw z = Complex.cos (z ^ 10) := by rfl

/-- Unscaled logarithmic branch-point complex test function `z ↦ log (1 + ε - z)`. -/
noncomputable def circleLogRaw (ε : ℝ) (z : ℂ) : ℂ := Complex.log (1 + (ε : ℂ) - z)
theorem circleLogRaw_def (ε : ℝ) (z : ℂ) :
    circleLogRaw ε z = Complex.log (1 + (ε : ℂ) - z) := by rfl

/-- Unscaled square-root branch-point complex test function
`z ↦ (1 - ((1 - ε) / z) ^ 2) ^ (1 / 2)`. -/
noncomputable def circleSqrtRaw (ε : ℝ) (z : ℂ) : ℂ :=
  (1 - ((1 - (ε : ℂ)) / z) ^ 2) ^ (1 / 2 : ℂ)
theorem circleSqrtRaw_def (ε : ℝ) (z : ℂ) :
    circleSqrtRaw ε z = (1 - ((1 - (ε : ℂ)) / z) ^ 2) ^ (1 / 2 : ℂ) := by rfl

/-- Unscaled meromorphic complex test function `z ↦ tan (z ^ (-4))` with essential singularity
at `0`. -/
noncomputable def circleTanInvPow4Raw (z : ℂ) : ℂ := Complex.tan (z ^ (-4 : ℤ))
theorem circleTanInvPow4Raw_def (z : ℂ) :
    circleTanInvPow4Raw z = Complex.tan (z ^ (-4 : ℤ)) := by rfl

/-- Complex analyticity of `Papers.arxiv_2601_10667.circleExpSinRaw` everywhere on `ℂ`. -/
theorem analyticAt_circleExpSinRaw (z : ℂ) : AnalyticAt ℂ circleExpSinRaw z := by
  rw [show circleExpSinRaw = fun w ↦ Complex.exp (Complex.sin w) from funext circleExpSinRaw_def]
  exact analyticAt_cexp.comp Complex.analyticAt_sin

/-- Arbitrary-order complex smoothness of `Papers.arxiv_2601_10667.circleExpSinRaw` on
`ℂ`. -/
theorem contDiffAt_circleExpSinRaw (s : WithTop ℕ∞) (z : ℂ) :
    ContDiffAt ℂ s circleExpSinRaw z := (analyticAt_circleExpSinRaw z).contDiffAt

/-- Complex analyticity of `Papers.arxiv_2601_10667.circleCosPow10Raw` everywhere on `ℂ`. -/
theorem analyticAt_circleCosPow10Raw (z : ℂ) : AnalyticAt ℂ circleCosPow10Raw z := by
  rw [show circleCosPow10Raw = fun w ↦ Complex.cos (w ^ 10) from funext circleCosPow10Raw_def]
  exact Complex.analyticAt_cos.comp (analyticAt_id.pow 10)

/-- Arbitrary-order complex smoothness of `Papers.arxiv_2601_10667.circleCosPow10Raw` on
`ℂ`. -/
theorem contDiffAt_circleCosPow10Raw (s : WithTop ℕ∞) (z : ℂ) :
    ContDiffAt ℂ s circleCosPow10Raw z := (analyticAt_circleCosPow10Raw z).contDiffAt

/-- Complex analyticity of `Papers.arxiv_2601_10667.circleLogRaw ε` on `unitCircleDomain` for
`0 < ε`. -/
theorem analyticAt_circleLogRaw {ε : ℝ} (hε : 0 < ε) {ζ : ℂ} (hζ : ζ ∈ unitCircleDomain) :
    AnalyticAt ℂ (circleLogRaw ε) ζ := by
  rw [show circleLogRaw ε = fun w ↦ Complex.log (1 + (ε : ℂ) - w) from
    funext (circleLogRaw_def ε)]
  have hnorm : ‖ζ‖ = 1 := (mem_unitCircleDomain_iff ζ).mp hζ
  have hre : ζ.re ≤ 1 := (le_abs_self ζ.re).trans ((Complex.abs_re_le_norm ζ).trans_eq hnorm)
  have hslit : 1 + (ε : ℂ) - ζ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]; linarith
  exact (analyticAt_const.sub analyticAt_id).clog hslit

/-- Arbitrary-order complex smoothness of `Papers.arxiv_2601_10667.circleLogRaw ε` on
`unitCircleDomain` for `0 < ε`. -/
theorem contDiffAt_circleLogRaw {ε : ℝ} (hε : 0 < ε) {ζ : ℂ} (hζ : ζ ∈ unitCircleDomain)
    (s : WithTop ℕ∞) : ContDiffAt ℂ s (circleLogRaw ε) ζ :=
  (analyticAt_circleLogRaw hε hζ).contDiffAt

/-- Complex analyticity of `Papers.arxiv_2601_10667.circleSqrtRaw ε` on `unitCircleDomain`
for `0 < ε < 2`. -/
theorem analyticAt_circleSqrtRaw {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) {ζ : ℂ}
    (hζ : ζ ∈ unitCircleDomain) : AnalyticAt ℂ (circleSqrtRaw ε) ζ := by
  rw [show circleSqrtRaw ε = fun w ↦ (1 - ((1 - (ε : ℂ)) / w) ^ 2) ^ (1 / 2 : ℂ) from
    funext (circleSqrtRaw_def ε)]
  have hnorm : ‖ζ‖ = 1 := (mem_unitCircleDomain_iff ζ).mp hζ
  have hlt1 : ‖-((1 - (ε : ℂ)) / ζ) ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow, norm_div, hnorm, div_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have habs : |1 - ε| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (1 - ε)]
  have hslit : 1 - ((1 - (ε : ℂ)) / ζ) ^ 2 ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]; exact Complex.mem_slitPlane_of_norm_lt_one hlt1
  have hbase : AnalyticAt ℂ (fun w : ℂ ↦ 1 - ((1 - (ε : ℂ)) / w) ^ 2) ζ :=
    analyticAt_const.sub ((analyticAt_const.div analyticAt_id (unitCircleDomain_ne_zero hζ)).pow 2)
  exact hbase.cpow analyticAt_const hslit

/-- Arbitrary-order complex smoothness of `Papers.arxiv_2601_10667.circleSqrtRaw ε` on
`unitCircleDomain` for `0 < ε < 2`. -/
theorem contDiffAt_circleSqrtRaw {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) {ζ : ℂ}
    (hζ : ζ ∈ unitCircleDomain) (s : WithTop ℕ∞) : ContDiffAt ℂ s (circleSqrtRaw ε) ζ :=
  (analyticAt_circleSqrtRaw hε0 hε2 hζ).contDiffAt

/-- Nonvanishing of `Complex.cos (ζ ^ (-4 : ℤ))` everywhere on `unitCircleDomain`. -/
theorem cos_zpow_neg_four_ne_zero {ζ : ℂ} (hζ : ζ ∈ unitCircleDomain) :
    Complex.cos (ζ ^ (-4 : ℤ)) ≠ 0 := by
  intro hcos; rw [Complex.cos_eq_zero_iff] at hcos; obtain ⟨k, hk⟩ := hcos
  have hnorm1 : ‖ζ ^ (-4 : ℤ)‖ = 1 := by
    rw [norm_zpow, (mem_unitCircleDomain_iff ζ).mp hζ, one_zpow]
  have hnorm_pole : ‖((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2)‖ > 1 := by
    have hreal : (2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2 =
        (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hk_ge : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
      have hk_int : (1 : ℤ) ≤ |2 * k + 1| := by
        rcases le_or_gt 0 k with hk0 | hk0
        · rw [abs_of_nonneg (by omega)]; omega
        · rw [abs_of_neg (by omega)]; omega
      exact_mod_cast hk_int
    nlinarith [Real.pi_gt_three]
  rw [hk] at hnorm1; linarith

private lemma zpow_neg_four_eq (w : ℂ) : w ^ (-4 : ℤ) = (w ^ 4)⁻¹ := by
  rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]

/-- Complex analyticity of `Papers.arxiv_2601_10667.circleTanInvPow4Raw` on
`unitCircleDomain`. -/
theorem analyticAt_circleTanInvPow4Raw {ζ : ℂ} (hζ : ζ ∈ unitCircleDomain) :
    AnalyticAt ℂ circleTanInvPow4Raw ζ := by
  have hfun : circleTanInvPow4Raw = fun w ↦ Complex.sin ((w ^ 4)⁻¹) / Complex.cos ((w ^ 4)⁻¹) := by
    funext w; rw [circleTanInvPow4Raw_def, Complex.tan_eq_sin_div_cos, zpow_neg_four_eq]
  rw [hfun]
  have hpow : AnalyticAt ℂ (fun w : ℂ ↦ (w ^ 4)⁻¹) ζ :=
    (analyticAt_id.pow 4).inv (pow_ne_zero 4 (unitCircleDomain_ne_zero hζ))
  have hcos : Complex.cos ((ζ ^ 4)⁻¹) ≠ 0 := by
    rw [← zpow_neg_four_eq]; exact cos_zpow_neg_four_ne_zero hζ
  exact (Complex.analyticAt_sin.comp hpow).div (Complex.analyticAt_cos.comp hpow) hcos

/-- Arbitrary-order complex smoothness of `Papers.arxiv_2601_10667.circleTanInvPow4Raw` on
`unitCircleDomain`. -/
theorem contDiffAt_circleTanInvPow4Raw {ζ : ℂ} (hζ : ζ ∈ unitCircleDomain) (s : WithTop ℕ∞) :
    ContDiffAt ℂ s circleTanInvPow4Raw ζ := by
  have hfun : circleTanInvPow4Raw = fun w ↦ Complex.tan ((w ^ 4)⁻¹) := by
    funext w; rw [circleTanInvPow4Raw_def, zpow_neg_four_eq]
  rw [hfun]
  have htan : ContDiffAt ℂ s Complex.tan ((ζ ^ 4)⁻¹) := by
    rw [Complex.contDiffAt_tan, ← zpow_neg_four_eq]; exact cos_zpow_neg_four_ne_zero hζ
  exact htan.comp ζ ((contDiffAt_id.pow 4).inv (pow_ne_zero 4 (unitCircleDomain_ne_zero hζ)))

/-- Complex branch-point characterization for `Papers.arxiv_2601_10667.circleSqrtRaw ε` at
`z ≠ 0`. -/
theorem circleSqrtArg_eq_zero_iff (ε : ℝ) {z : ℂ} (hz : z ≠ 0) :
    1 - ((1 - (ε : ℂ)) / z) ^ 2 = 0 ↔ z = 1 - ε ∨ z = -(1 - ε) := by
  have h1 : 1 - ((1 - (ε : ℂ)) / z) ^ 2 = 0 ↔ ((1 - (ε : ℂ)) / z) ^ 2 = (1 : ℂ) ^ 2 := by
    rw [one_pow, sub_eq_zero, eq_comm]
  rw [h1, sq_eq_sq_iff_eq_or_eq_neg, div_eq_iff hz, div_eq_iff hz, one_mul, neg_one_mul]
  constructor
  · rintro (h | h)
    · left; exact h.symm
    · right; linear_combination h
  · rintro (rfl | rfl)
    · left; rfl
    · right; ring

/-- Pole locus characterization for `z ↦ tan (z ^ (-4))`. -/
theorem cos_zpow_neg_four_eq_zero_iff (z : ℂ) :
    Complex.cos (z ^ (-4 : ℤ)) = 0 ↔ ∃ k : ℤ, z ^ (-4 : ℤ) = (2 * k + 1) * Real.pi / 2 :=
  Complex.cos_eq_zero_iff

/-- Nonvanishing of `Complex.sin w` whenever `Complex.cos w = 0`. -/
theorem sin_ne_zero_of_cos_eq_zero {w : ℂ} (hw : Complex.cos w = 0) : Complex.sin w ≠ 0 := by
  intro hsin
  have h1 := Complex.sin_sq_add_cos_sq w
  rw [hsin, hw] at h1
  norm_num at h1

/-- Accumulation of poles of `z ↦ tan (z ^ (-4))` arbitrarily close to `0`. -/
theorem circleTanInvPow4Raw_poles_accum_zero :
    ∀ δ : ℝ, 0 < δ → ∃ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ < δ ∧
      Complex.cos (z ^ (-4 : ℤ)) = 0 ∧ Complex.sin (z ^ (-4 : ℤ)) ≠ 0 := by
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt ((δ ^ 4)⁻¹)
  let M : ℝ := (2 * (k : ℝ) + 1) * Real.pi / 2
  have hM_gt : (δ ^ 4)⁻¹ < M := by
    dsimp only [M]; have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith [Real.pi_gt_three]
  have hM_pos : 0 < M := lt_trans (by positivity) hM_gt
  let r : ℝ := (M⁻¹) ^ ((1 : ℝ) / 4)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr hM_pos) _
  have hr4 : r ^ 4 = M⁻¹ := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hM_pos.le)]; norm_num
  have hr_lt : r < δ :=
    lt_of_pow_lt_pow_left₀ 4 hδ.le (by rw [hr4]; exact inv_lt_of_inv_lt₀ (by positivity) hM_gt)
  have hcos : Complex.cos ((r : ℂ) ^ (-4 : ℤ)) = 0 := by
    rw [cos_zpow_neg_four_eq_zero_iff]; refine ⟨(k : ℤ), ?_⟩
    rw [zpow_neg_four_eq, ← Complex.ofReal_pow, hr4, Complex.ofReal_inv, inv_inv]
    dsimp only [M]; push_cast; ring
  refine ⟨(r : ℂ), ?_, ?_, hcos, sin_ne_zero_of_cos_eq_zero hcos⟩
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hr_pos
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hr_lt

end CircleTestFunctions

/-! ### Max-Norm Derivative Normalization -/

section DerivInfNorm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Domain supremum norm `‖f^{(m)}‖_∞ = sSup {‖iteratedDeriv m f z‖ | z ∈ D}`. -/
noncomputable def derivInfNorm (m : ℕ) (D : Set 𝕜) (f : 𝕜 → 𝕜) : ℝ :=
  sSup ((fun z ↦ ‖iteratedDeriv m f z‖) '' D)

theorem derivInfNorm_def (m : ℕ) (D : Set 𝕜) (f : 𝕜 → 𝕜) :
    derivInfNorm m D f = sSup ((fun z ↦ ‖iteratedDeriv m f z‖) '' D) := by rfl

/-- Nonnegativity of `Papers.arxiv_2601_10667.derivInfNorm`. -/
theorem derivInfNorm_nonneg (m : ℕ) (D : Set 𝕜) (f : 𝕜 → 𝕜) : 0 ≤ derivInfNorm m D f := by
  rw [derivInfNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)

/-- Compact attainment (`IsGreatest`) of `derivInfNorm` on compact nonempty `D`. -/
theorem isGreatest_derivInfNorm {m : ℕ} {D : Set 𝕜} {f : 𝕜 → 𝕜} (hD : IsCompact D)
    (hne : D.Nonempty) (hcont : ContinuousOn (iteratedDeriv m f) D) :
    IsGreatest ((fun z ↦ ‖iteratedDeriv m f z‖) '' D) (derivInfNorm m D f) := by
  obtain ⟨z₀, hz₀, hmax⟩ := hD.exists_isMaxOn hne hcont.norm
  have hgt : IsGreatest ((fun z ↦ ‖iteratedDeriv m f z‖) '' D) ‖iteratedDeriv m f z₀‖ :=
    ⟨⟨z₀, hz₀, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩
  rwa [derivInfNorm_def, hgt.csSup_eq]

/-- Pointwise upper bound `‖iteratedDeriv m f z‖ ≤ derivInfNorm m D f` for `z ∈ D` on compact
`D` with continuous `m`-th derivative. -/
theorem le_derivInfNorm_of_mem {m : ℕ} {D : Set 𝕜} {f : 𝕜 → 𝕜} (hD : IsCompact D)
    (hcont : ContinuousOn (iteratedDeriv m f) D) {z : 𝕜} (hz : z ∈ D) :
    ‖iteratedDeriv m f z‖ ≤ derivInfNorm m D f :=
  (isGreatest_derivInfNorm hD ⟨z, hz⟩ hcont).2 ⟨z, hz, rfl⟩

/-- Positivity of `derivInfNorm m D f` when `iteratedDeriv m f` is continuous on compact `D` and
nonzero at some `z₀ ∈ D`. -/
theorem derivInfNorm_pos_of_ne_zero {m : ℕ} {D : Set 𝕜} {f : 𝕜 → 𝕜} (hD : IsCompact D)
    (hcont : ContinuousOn (iteratedDeriv m f) D) {z₀ : 𝕜} (hz₀ : z₀ ∈ D)
    (hne : iteratedDeriv m f z₀ ≠ 0) : 0 < derivInfNorm m D f :=
  lt_of_lt_of_le (norm_pos_iff.mpr hne) (le_derivInfNorm_of_mem hD hcont hz₀)

/-- Scaling law `derivInfNorm m D (scaledFun c g) = ‖c‖ * derivInfNorm m D g`. -/
theorem derivInfNorm_scaledFun {m : ℕ} {D : Set 𝕜} (c : 𝕜) {g : 𝕜 → 𝕜} (hD : IsCompact D)
    (hne : D.Nonempty) (hcont : ContinuousOn (iteratedDeriv m g) D) :
    derivInfNorm m D (scaledFun c g) = ‖c‖ * derivInfNorm m D g := by
  have hcont_scaled : ContinuousOn (iteratedDeriv m (scaledFun c g)) D := by
    rw [show iteratedDeriv m (scaledFun c g) = fun z ↦ c * iteratedDeriv m g z from
      funext (iteratedDeriv_scaledFun c g m)]
    exact continuousOn_const.mul hcont
  obtain ⟨z₁, hz₁, hz₁_eq⟩ := (isGreatest_derivInfNorm hD hne hcont_scaled).1
  obtain ⟨z₂, hz₂, hz₂_eq⟩ := (isGreatest_derivInfNorm hD hne hcont).1
  dsimp only at hz₁_eq hz₂_eq
  refine le_antisymm ?_ ?_
  · rw [← hz₁_eq, iteratedDeriv_scaledFun, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_derivInfNorm_of_mem hD hcont hz₁) (norm_nonneg c)
  · rw [← hz₂_eq, ← norm_mul, ← iteratedDeriv_scaledFun c g m z₂]
    exact le_derivInfNorm_of_mem hD hcont_scaled hz₂

/-- Existence of a positive real normalization constant `c > 0` achieving unit supremum norm
`derivInfNorm m D (fun x ↦ c * g x) = 1` on compact nonempty `D`. -/
theorem exists_pos_derivInfNorm_scaled_eq_one {𝕜' : Type*} [RCLike 𝕜']
    {m : ℕ} {D : Set 𝕜'} {g : 𝕜' → 𝕜'} (hD : IsCompact D) (hne : D.Nonempty)
    (hcont : ContinuousOn (iteratedDeriv m g) D)
    (hnontriv : ∃ z₀ ∈ D, iteratedDeriv m g z₀ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ derivInfNorm m D (fun x ↦ (c : 𝕜') * g x) = 1 ∧
      IsGreatest ((fun z ↦ ‖iteratedDeriv m (fun x ↦ (c : 𝕜') * g x) z‖) '' D) 1 := by
  obtain ⟨z₀, hz₀, hz₀_ne⟩ := hnontriv
  have hM_pos : 0 < derivInfNorm m D g := derivInfNorm_pos_of_ne_zero hD hcont hz₀ hz₀_ne
  let c : ℝ := (derivInfNorm m D g)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hM_pos
  have hnorm1 : derivInfNorm m D (fun x ↦ (c : 𝕜') * g x) = 1 := by
    have hscale := derivInfNorm_scaledFun (c : 𝕜') hD hne hcont
    have hnorm_c : ‖(c : 𝕜')‖ = c := by rw [RCLike.norm_ofReal, abs_of_pos hc_pos]
    rw [show scaledFun (c : 𝕜') g = fun x ↦ (c : 𝕜') * g x from funext (scaledFun_def _ g)]
      at hscale
    rw [hscale, hnorm_c]; exact inv_mul_cancel₀ hM_pos.ne'
  have hcont_c : ContinuousOn (iteratedDeriv m (fun x ↦ (c : 𝕜') * g x)) D := by
    rw [show iteratedDeriv m (fun x ↦ (c : 𝕜') * g x) =
      fun z ↦ (c : 𝕜') * iteratedDeriv m g z from funext fun z ↦ iteratedDeriv_const_mul_field _ g]
    exact continuousOn_const.mul hcont
  exact ⟨c, hc_pos, hnorm1, hnorm1 ▸ isGreatest_derivInfNorm hD hne hcont_c⟩

end DerivInfNorm

/-! ### Concrete Nontriviality and Normalization Witnesses (`m = 1, 2`) -/

section ConcreteNormalization

private lemma contDiff_intervalExpSinRaw : ContDiff ℝ ⊤ intervalExpSinRaw :=
  contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_intervalExpSinRaw ⊤ x

private lemma contDiff_intervalCos20Raw : ContDiff ℝ ⊤ intervalCos20Raw :=
  contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_intervalCos20Raw ⊤ x

private lemma contDiff_circleExpSinRaw : ContDiff ℂ ⊤ circleExpSinRaw :=
  contDiff_iff_contDiffAt.mpr fun z ↦ contDiffAt_circleExpSinRaw ⊤ z

private lemma exists_pos_interval_norm {g : ℝ → ℝ} (hcont : ContDiff ℝ ⊤ g) (m : ℕ)
    (h0 : ∃ x ∈ intervalDomain, iteratedDeriv m g x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ derivInfNorm m intervalDomain (fun x ↦ c * g x) = 1 := by
  obtain ⟨c, hc, h, _⟩ := exists_pos_derivInfNorm_scaled_eq_one isCompact_intervalDomain
    nonempty_intervalDomain
    (hcont.of_le le_top |>.continuous_iteratedDeriv' (m := m)).continuousOn h0
  exact ⟨c, hc, h⟩

private lemma deriv_intervalExpSinRaw_eq :
    deriv intervalExpSinRaw = fun x ↦ Real.cos x * Real.exp (Real.sin x) := by
  funext x
  rw [show intervalExpSinRaw = fun t ↦ Real.exp (Real.sin t) from funext intervalExpSinRaw_def]
  rw [((Real.hasDerivAt_sin x).exp).deriv, mul_comm]

/-- Nonvanishing of the first derivative of `Papers.arxiv_2601_10667.intervalExpSinRaw` at
`0 ∈ [-1, 1]`. -/
theorem intervalExpSinRaw_iteratedDeriv_one_ne_zero :
    (0 : ℝ) ∈ intervalDomain ∧ iteratedDeriv 1 intervalExpSinRaw 0 ≠ 0 := by
  refine ⟨by norm_num [mem_intervalDomain_iff], ?_⟩
  rw [iteratedDeriv_one, deriv_intervalExpSinRaw_eq]; simp

/-- Nonvanishing of the second derivative of `Papers.arxiv_2601_10667.intervalExpSinRaw` at
`0 ∈ [-1, 1]`. -/
theorem intervalExpSinRaw_iteratedDeriv_two_ne_zero :
    (0 : ℝ) ∈ intervalDomain ∧ iteratedDeriv 2 intervalExpSinRaw 0 ≠ 0 := by
  refine ⟨by norm_num [mem_intervalDomain_iff], ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_intervalExpSinRaw_eq,
    ((Real.hasDerivAt_cos 0).fun_mul (Real.hasDerivAt_sin 0).exp).deriv]
  norm_num

/-- Existence of positive unit-max-norm scaling constants for the first and second derivatives of
`Papers.arxiv_2601_10667.intervalExpSinRaw` on `intervalDomain`. -/
theorem exists_pos_derivInfNorm_intervalExpSinRaw :
    (∃ c : ℝ, 0 < c ∧ derivInfNorm 1 intervalDomain (fun x ↦ c * intervalExpSinRaw x) = 1) ∧
      (∃ c : ℝ, 0 < c ∧ derivInfNorm 2 intervalDomain (fun x ↦ c * intervalExpSinRaw x) = 1) :=
  ⟨exists_pos_interval_norm contDiff_intervalExpSinRaw 1
      ⟨0, intervalExpSinRaw_iteratedDeriv_one_ne_zero⟩,
    exists_pos_interval_norm contDiff_intervalExpSinRaw 2
      ⟨0, intervalExpSinRaw_iteratedDeriv_two_ne_zero⟩⟩

private lemma deriv_intervalCos20Raw_eq :
    deriv intervalCos20Raw = fun x ↦ -20 * Real.sin (20 * x) := by
  funext x
  have hmul : HasDerivAt (fun t : ℝ ↦ 20 * t) 20 x := by
    simpa using (hasDerivAt_const x (20 : ℝ)).fun_mul (hasDerivAt_id x)
  rw [show intervalCos20Raw = fun t ↦ Real.cos (20 * t) from funext intervalCos20Raw_def]
  rw [(hmul.cos).deriv]; ring

/-- Nonvanishing of the first derivative of `Papers.arxiv_2601_10667.intervalCos20Raw` at
`π / 40 ∈ [-1, 1]`. -/
theorem intervalCos20Raw_iteratedDeriv_one_ne_zero :
    Real.pi / 40 ∈ intervalDomain ∧ iteratedDeriv 1 intervalCos20Raw (Real.pi / 40) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [mem_intervalDomain_iff]
    constructor <;> linarith [Real.pi_pos, Real.pi_lt_four]
  rw [iteratedDeriv_one, deriv_intervalCos20Raw_eq]; dsimp only
  rw [show 20 * (Real.pi / 40) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num

/-- Nonvanishing of the second derivative of `Papers.arxiv_2601_10667.intervalCos20Raw` at
`0 ∈ [-1, 1]`. -/
theorem intervalCos20Raw_iteratedDeriv_two_ne_zero :
    (0 : ℝ) ∈ intervalDomain ∧ iteratedDeriv 2 intervalCos20Raw 0 ≠ 0 := by
  refine ⟨by norm_num [mem_intervalDomain_iff], ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_intervalCos20Raw_eq]
  have hmul : HasDerivAt (fun t : ℝ ↦ 20 * t) 20 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (20 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
  rw [((hmul.sin).const_mul (-20 : ℝ)).deriv]; norm_num

/-- Existence of positive unit-max-norm scaling constants for the first and second derivatives of
`Papers.arxiv_2601_10667.intervalCos20Raw` on `intervalDomain`. -/
theorem exists_pos_derivInfNorm_intervalCos20Raw :
    (∃ c : ℝ, 0 < c ∧ derivInfNorm 1 intervalDomain (fun x ↦ c * intervalCos20Raw x) = 1) ∧
      (∃ c : ℝ, 0 < c ∧ derivInfNorm 2 intervalDomain (fun x ↦ c * intervalCos20Raw x) = 1) :=
  ⟨exists_pos_interval_norm contDiff_intervalCos20Raw 1
      ⟨Real.pi / 40, intervalCos20Raw_iteratedDeriv_one_ne_zero⟩,
    exists_pos_interval_norm contDiff_intervalCos20Raw 2
      ⟨0, intervalCos20Raw_iteratedDeriv_two_ne_zero⟩⟩

private lemma deriv_circleExpSinRaw_eq :
    deriv circleExpSinRaw = fun z ↦ Complex.cos z * Complex.exp (Complex.sin z) := by
  funext z
  rw [show circleExpSinRaw = fun w ↦ Complex.exp (Complex.sin w) from funext circleExpSinRaw_def]
  rw [((Complex.hasDerivAt_sin z).cexp).deriv, mul_comm]

/-- Nonvanishing of the first derivative of `Papers.arxiv_2601_10667.circleExpSinRaw` at `I`
on the unit circle. -/
theorem circleExpSinRaw_iteratedDeriv_one_ne_zero :
    Complex.I ∈ unitCircleDomain ∧ iteratedDeriv 1 circleExpSinRaw Complex.I ≠ 0 := by
  refine ⟨by simp [mem_unitCircleDomain_iff], ?_⟩
  rw [iteratedDeriv_one, deriv_circleExpSinRaw_eq]; dsimp only
  have hcos : Complex.cos Complex.I ≠ 0 := by
    rw [← one_mul Complex.I, Complex.cos_mul_I, ← Complex.ofReal_one, ← Complex.ofReal_cosh,
      Complex.ofReal_ne_zero]
    exact (Real.cosh_pos 1).ne'
  exact mul_ne_zero hcos (Complex.exp_ne_zero _)

/-- Nonvanishing of the second derivative of `Papers.arxiv_2601_10667.circleExpSinRaw` at `I`
on the unit circle. -/
theorem circleExpSinRaw_iteratedDeriv_two_ne_zero :
    Complex.I ∈ unitCircleDomain ∧ iteratedDeriv 2 circleExpSinRaw Complex.I ≠ 0 := by
  refine ⟨by simp [mem_unitCircleDomain_iff], ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_circleExpSinRaw_eq,
    ((Complex.hasDerivAt_cos Complex.I).fun_mul (Complex.hasDerivAt_sin Complex.I).cexp).deriv]
  have hfac :
      (-Complex.sin Complex.I) * Complex.exp (Complex.sin Complex.I) +
        Complex.cos Complex.I * (Complex.exp (Complex.sin Complex.I) * Complex.cos Complex.I) =
      (Complex.cos Complex.I ^ 2 - Complex.sin Complex.I) *
        Complex.exp (Complex.sin Complex.I) := by ring
  rw [hfac]
  refine mul_ne_zero (fun hzero ↦ ?_) (Complex.exp_ne_zero _)
  have him := congrArg Complex.im hzero
  have hcos : Complex.cos Complex.I = (Real.cosh 1 : ℂ) := by
    rw [← one_mul Complex.I, Complex.cos_mul_I, ← Complex.ofReal_one, ← Complex.ofReal_cosh]
  have hsin : Complex.sin Complex.I = (Real.sinh 1 : ℂ) * Complex.I := by
    rw [← one_mul Complex.I, Complex.sin_mul_I]; simp [Complex.ofReal_sinh]
  rw [hcos, hsin, ← Complex.ofReal_pow] at him
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, Complex.zero_im] at him
  linarith [Real.sinh_pos_iff.mpr one_pos]

/-- Existence of positive unit-max-norm scaling constants for the first and second derivatives of
`Papers.arxiv_2601_10667.circleExpSinRaw` on `unitCircleDomain`. -/
theorem exists_pos_derivInfNorm_circleExpSinRaw :
    (∃ c : ℝ, 0 < c ∧ derivInfNorm 1 unitCircleDomain (fun z ↦ (c : ℂ) * circleExpSinRaw z) = 1) ∧
      (∃ c : ℝ, 0 < c ∧
        derivInfNorm 2 unitCircleDomain (fun z ↦ (c : ℂ) * circleExpSinRaw z) = 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, h, _⟩ := exists_pos_derivInfNorm_scaled_eq_one isCompact_unitCircleDomain
      nonempty_unitCircleDomain
      (contDiff_circleExpSinRaw.of_le le_top |>.continuous_iteratedDeriv' (m := 1)).continuousOn
      ⟨Complex.I, circleExpSinRaw_iteratedDeriv_one_ne_zero⟩
    exact ⟨c, hc, h⟩
  · obtain ⟨c, hc, h, _⟩ := exists_pos_derivInfNorm_scaled_eq_one isCompact_unitCircleDomain
      nonempty_unitCircleDomain
      (contDiff_circleExpSinRaw.of_le le_top |>.continuous_iteratedDeriv' (m := 2)).continuousOn
      ⟨Complex.I, circleExpSinRaw_iteratedDeriv_two_ne_zero⟩
    exact ⟨c, hc, h⟩

end ConcreteNormalization

/-! ### Section 4 Test Point Sets `T_f` and Error Functionals -/

section TestSetsAndErrors

/-- Uniformly spaced grid of `K` points on `[-1, 1]` (empty for `K ≤ 1`). -/
noncomputable def intervalUniformGrid (K : ℕ) : Finset ℝ :=
  if 2 ≤ K then
    (Finset.univ : Finset (Fin K)).image fun i ↦ -1 + 2 * (i.1 : ℝ) / ((K : ℝ) - 1)
  else ∅
theorem intervalUniformGrid_def (K : ℕ) :
    intervalUniformGrid K = if 2 ≤ K then
      (Finset.univ : Finset (Fin K)).image fun i ↦ -1 + 2 * (i.1 : ℝ) / ((K : ℝ) - 1)
    else ∅ := by rfl
/-- Every point of `Papers.arxiv_2601_10667.intervalUniformGrid K` lies in `intervalDomain`. -/
theorem mem_intervalDomain_of_mem_intervalUniformGrid {K : ℕ} {x : ℝ}
    (hx : x ∈ intervalUniformGrid K) : x ∈ intervalDomain := by
  rw [intervalUniformGrid_def] at hx; split_ifs at hx with hK
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; rw [mem_intervalDomain_iff]
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
    have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
    have hi_lt : (i.1 : ℝ) + 1 ≤ K := by exact_mod_cast i.isLt
    have h1 : 0 ≤ 2 * (i.1 : ℝ) / ((K : ℝ) - 1) := div_nonneg (by linarith) hK1.le
    have h2 : 2 * (i.1 : ℝ) / ((K : ℝ) - 1) ≤ 2 := (div_le_iff₀ hK1).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  · exact (Finset.notMem_empty x hx).elim
/-- Nonemptiness of `Papers.arxiv_2601_10667.intervalUniformGrid K` for `2 ≤ K`. -/
theorem intervalUniformGrid_nonempty {K : ℕ} (hK : 2 ≤ K) : (intervalUniformGrid K).Nonempty := by
  rw [intervalUniformGrid_def]; split_ifs
  exact ⟨-1, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩⟩

/-- Uniformly spaced grid of `K` points on the unit circle. -/
noncomputable def circleUniformGrid (K : ℕ) : Finset ℂ :=
  (Finset.univ : Finset (Fin K)).image fun i ↦
    Complex.exp (2 * Real.pi * Complex.I * (i.1 : ℂ) / (K : ℂ))
theorem circleUniformGrid_def (K : ℕ) :
    circleUniformGrid K = (Finset.univ : Finset (Fin K)).image fun i ↦
      Complex.exp (2 * Real.pi * Complex.I * (i.1 : ℂ) / (K : ℂ)) := by rfl
/-- Every point of `Papers.arxiv_2601_10667.circleUniformGrid K` lies on `unitCircleDomain`. -/
theorem mem_unitCircleDomain_of_mem_circleUniformGrid {K : ℕ} {ζ : ℂ}
    (hζ : ζ ∈ circleUniformGrid K) : ζ ∈ unitCircleDomain := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (circleUniformGrid_def K ▸ hζ)
  rw [mem_unitCircleDomain_iff]
  have harg : (2 : ℂ) * Real.pi * Complex.I * (i.1 : ℂ) / (K : ℂ) =
      (((2 * Real.pi * (i.1 : ℝ) / (K : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]
/-- Nonemptiness of `Papers.arxiv_2601_10667.circleUniformGrid K` for `1 ≤ K`. -/
theorem circleUniformGrid_nonempty {K : ℕ} (hK : 1 ≤ K) : (circleUniformGrid K).Nonempty := by
  rw [circleUniformGrid_def]
  exact ⟨1, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩⟩

/-- Logarithmically spaced near-node offset `10 ^ (-3 - j / 10)` for `j : Fin 131`. -/
noncomputable def nearNodeOffset (j : Fin 131) : ℝ := (10 : ℝ) ^ (-(3 : ℝ) - (j.1 : ℝ) / 10)
theorem nearNodeOffset_def (j : Fin 131) :
    nearNodeOffset j = (10 : ℝ) ^ (-(3 : ℝ) - (j.1 : ℝ) / 10) := by rfl
/-- Positivity of `Papers.arxiv_2601_10667.nearNodeOffset j`. -/
theorem nearNodeOffset_pos (j : Fin 131) : 0 < nearNodeOffset j := by
  rw [nearNodeOffset_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- Near-node perturbation points `z_k ± 10 ^ (-3 - j / 10)` restricted to `intervalDomain`. -/
noncomputable def intervalNearNodes {n : ℕ} (z : Fin (n + 1) → ℝ) : Finset ℝ :=
  @Finset.filter ℝ (· ∈ intervalDomain) (Classical.decPred _)
    (Finset.univ.biUnion fun k : Fin (n + 1) ↦
      Finset.univ.biUnion fun j : Fin 131 ↦ {z k + nearNodeOffset j, z k - nearNodeOffset j})
theorem intervalNearNodes_def {n : ℕ} (z : Fin (n + 1) → ℝ) :
    intervalNearNodes z = @Finset.filter ℝ (· ∈ intervalDomain) (Classical.decPred _)
      (Finset.univ.biUnion fun k : Fin (n + 1) ↦
        Finset.univ.biUnion fun j : Fin 131 ↦ {z k + nearNodeOffset j, z k - nearNodeOffset j}) :=
  by rfl
/-- Membership characterization for `Papers.arxiv_2601_10667.intervalNearNodes`. -/
theorem mem_intervalNearNodes {n : ℕ} (z : Fin (n + 1) → ℝ) (x : ℝ) :
    x ∈ intervalNearNodes z ↔ x ∈ intervalDomain ∧ ∃ (k : Fin (n + 1)) (j : Fin 131),
      x = z k + nearNodeOffset j ∨ x = z k - nearNodeOffset j := by
  rw [intervalNearNodes_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_biUnion]
  simp [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, and_comm]
/-- Every point of `Papers.arxiv_2601_10667.intervalNearNodes z` lies in `intervalDomain`. -/
theorem mem_intervalDomain_of_mem_intervalNearNodes {n : ℕ} (z : Fin (n + 1) → ℝ) {x : ℝ}
    (hx : x ∈ intervalNearNodes z) : x ∈ intervalDomain := ((mem_intervalNearNodes z x).mp hx).1

/-- Angular near-node perturbations `z_k * exp (± i * 10 ^ (-3 - j / 10))` on the unit circle. -/
noncomputable def circleNearNodes {n : ℕ} (z : Fin (n + 1) → ℂ) : Finset ℂ :=
  Finset.univ.biUnion fun k : Fin (n + 1) ↦ Finset.univ.biUnion fun j : Fin 131 ↦
    {z k * Complex.exp (Complex.I * nearNodeOffset j),
      z k * Complex.exp (-Complex.I * nearNodeOffset j)}
theorem circleNearNodes_def {n : ℕ} (z : Fin (n + 1) → ℂ) :
    circleNearNodes z = Finset.univ.biUnion fun k : Fin (n + 1) ↦
      Finset.univ.biUnion fun j : Fin 131 ↦
        {z k * Complex.exp (Complex.I * nearNodeOffset j),
          z k * Complex.exp (-Complex.I * nearNodeOffset j)} := by rfl
/-- Membership characterization for `Papers.arxiv_2601_10667.circleNearNodes`. -/
theorem mem_circleNearNodes {n : ℕ} (z : Fin (n + 1) → ℂ) (ζ : ℂ) :
    ζ ∈ circleNearNodes z ↔ ∃ (k : Fin (n + 1)) (j : Fin 131),
      ζ = z k * Complex.exp (Complex.I * nearNodeOffset j) ∨
        ζ = z k * Complex.exp (-Complex.I * nearNodeOffset j) := by
  rw [circleNearNodes_def, Finset.mem_biUnion]
  simp [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
/-- Every point of `Papers.arxiv_2601_10667.circleNearNodes z` lies on `unitCircleDomain`
whenever all nodes `z k` do. -/
theorem mem_unitCircleDomain_of_mem_circleNearNodes {n : ℕ} {z : Fin (n + 1) → ℂ}
    (hz : ∀ k, z k ∈ unitCircleDomain) {ζ : ℂ} (hζ : ζ ∈ circleNearNodes z) :
    ζ ∈ unitCircleDomain := by
  obtain ⟨k, j, rfl | rfl⟩ := (mem_circleNearNodes z ζ).mp hζ
  · rw [mem_unitCircleDomain_iff, norm_mul, (mem_unitCircleDomain_iff (z k)).mp (hz k), one_mul,
      mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I (nearNodeOffset j)
  · rw [mem_unitCircleDomain_iff, norm_mul, (mem_unitCircleDomain_iff (z k)).mp (hz k), one_mul]
    have harg : -Complex.I * (nearNodeOffset j : ℂ) =
        (((-nearNodeOffset j : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [harg]; exact Complex.norm_exp_ofReal_mul_I (-nearNodeOffset j)

/-- Combined real test set `T_f` on `[-1, 1]` uniting 5000 uniform points, interpolation nodes,
and near-node perturbations. -/
noncomputable def intervalTestSet {n : ℕ} (z : Fin (n + 1) → ℝ) : Finset ℝ :=
  intervalUniformGrid 5000 ∪ Finset.univ.image z ∪ intervalNearNodes z
theorem intervalTestSet_def {n : ℕ} (z : Fin (n + 1) → ℝ) :
    intervalTestSet z = intervalUniformGrid 5000 ∪ Finset.univ.image z ∪ intervalNearNodes z :=
  by rfl
/-- Nonemptiness of `Papers.arxiv_2601_10667.intervalTestSet z`. -/
theorem intervalTestSet_nonempty {n : ℕ} (z : Fin (n + 1) → ℝ) :
    (intervalTestSet z).Nonempty := by
  obtain ⟨x, hx⟩ := intervalUniformGrid_nonempty (K := 5000) (by decide)
  rw [intervalTestSet_def]
  exact ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ hx)⟩
/-- Every interpolation node `z k` belongs to `Papers.arxiv_2601_10667.intervalTestSet z`. -/
theorem node_mem_intervalTestSet {n : ℕ} (z : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    z k ∈ intervalTestSet z := by
  rw [intervalTestSet_def]
  exact Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem z (Finset.mem_univ k)))
/-- Every point of `Papers.arxiv_2601_10667.intervalTestSet z` lies in `intervalDomain`
whenever all nodes `z k` do. -/
theorem mem_intervalDomain_of_mem_intervalTestSet {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ k, z k ∈ intervalDomain) (x : ℝ) (hx : x ∈ intervalTestSet z) :
    x ∈ intervalDomain := by
  rw [intervalTestSet_def] at hx
  rcases Finset.mem_union.mp hx with hx1 | hx2
  · rcases Finset.mem_union.mp hx1 with h_unif | h_node
    · exact mem_intervalDomain_of_mem_intervalUniformGrid h_unif
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h_node; exact hz k
  · exact mem_intervalDomain_of_mem_intervalNearNodes z hx2

/-- Combined complex test set `T_f` on the unit circle uniting 5000 uniform points, interpolation
nodes, and angular near-node perturbations. -/
noncomputable def circleTestSet {n : ℕ} (z : Fin (n + 1) → ℂ) : Finset ℂ :=
  circleUniformGrid 5000 ∪ Finset.univ.image z ∪ circleNearNodes z
theorem circleTestSet_def {n : ℕ} (z : Fin (n + 1) → ℂ) :
    circleTestSet z = circleUniformGrid 5000 ∪ Finset.univ.image z ∪ circleNearNodes z := by rfl
/-- Nonemptiness of `Papers.arxiv_2601_10667.circleTestSet z`. -/
theorem circleTestSet_nonempty {n : ℕ} (z : Fin (n + 1) → ℂ) : (circleTestSet z).Nonempty := by
  obtain ⟨ζ, hζ⟩ := circleUniformGrid_nonempty (K := 5000) (by decide)
  rw [circleTestSet_def]
  exact ⟨ζ, Finset.mem_union_left _ (Finset.mem_union_left _ hζ)⟩
/-- Every interpolation node `z k` belongs to `Papers.arxiv_2601_10667.circleTestSet z`. -/
theorem node_mem_circleTestSet {n : ℕ} (z : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    z k ∈ circleTestSet z := by
  rw [circleTestSet_def]
  exact Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem z (Finset.mem_univ k)))
/-- Every point of `Papers.arxiv_2601_10667.circleTestSet z` lies on `unitCircleDomain`
whenever all nodes `z k` do. -/
theorem mem_unitCircleDomain_of_mem_circleTestSet {n : ℕ} {z : Fin (n + 1) → ℂ}
    (hz : ∀ k, z k ∈ unitCircleDomain) (ζ : ℂ) (hζ : ζ ∈ circleTestSet z) :
    ζ ∈ unitCircleDomain := by
  rw [circleTestSet_def] at hζ
  rcases Finset.mem_union.mp hζ with hζ1 | hζ2
  · rcases Finset.mem_union.mp hζ1 with h_unif | h_node
    · exact mem_unitCircleDomain_of_mem_circleUniformGrid h_unif
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h_node; exact hz k
  · exact mem_unitCircleDomain_of_mem_circleNearNodes hz hζ2

section ErrorFunctionals

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Maximum over `T` of the barycentric derivative formula error
`‖iteratedDeriv m f ζ - baryDerivAlg z f_vals w ζ m‖`. -/
noncomputable def baryFormulaError {n : ℕ} (m : ℕ) (f : 𝕜 → 𝕜)
    (z f_vals w : Fin (n + 1) → 𝕜) (T : Finset 𝕜) : ℝ :=
  if hT : T.Nonempty then
    T.sup' hT fun ζ ↦ ‖iteratedDeriv m f ζ - baryDerivAlg z f_vals w ζ m‖
  else 0
theorem baryFormulaError_def {n : ℕ} (m : ℕ) (f : 𝕜 → 𝕜)
    (z f_vals w : Fin (n + 1) → 𝕜) (T : Finset 𝕜) :
    baryFormulaError m f z f_vals w T = if hT : T.Nonempty then
      T.sup' hT fun ζ ↦ ‖iteratedDeriv m f ζ - baryDerivAlg z f_vals w ζ m‖ else 0 := by rfl
/-- Nonnegativity of `Papers.arxiv_2601_10667.baryFormulaError`. -/
theorem baryFormulaError_nonneg {n : ℕ} (m : ℕ) (f : 𝕜 → 𝕜)
    (z f_vals w : Fin (n + 1) → 𝕜) (T : Finset 𝕜) : 0 ≤ baryFormulaError m f z f_vals w T := by
  rw [baryFormulaError_def]; split_ifs with hT
  · exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun ζ ↦ ‖iteratedDeriv m f ζ - baryDerivAlg z f_vals w ζ m‖) hT.choose_spec)
  · exact le_rfl
theorem baryFormulaError_le_iff {n : ℕ} (m : ℕ) (f : 𝕜 → 𝕜)
    (z f_vals w : Fin (n + 1) → 𝕜) {T : Finset 𝕜} (hT : T.Nonempty) (ε : ℝ) :
    baryFormulaError m f z f_vals w T ≤ ε ↔
      ∀ ζ ∈ T, ‖iteratedDeriv m f ζ - baryDerivAlg z f_vals w ζ m‖ ≤ ε := by
  rw [baryFormulaError_def, dite_eq_left_of_eq_true (eq_true hT), Finset.sup'_le_iff]

/-- Maximum over `T` of the Thiele continued fraction derivative formula error
`‖iteratedDeriv m f ζ - tcfDerivAlg z w ζ m‖`. -/
noncomputable def tcfFormulaError {n : ℕ} (m : ℕ) (f : 𝕜 → 𝕜)
    (z w : Fin (n + 1) → 𝕜) (T : Finset 𝕜) : ℝ :=
  if hT : T.Nonempty then T.sup' hT fun ζ ↦ ‖iteratedDeriv m f ζ - tcfDerivAlg z w ζ m‖ else 0
theorem tcfFormulaError_def {n : ℕ} (m : ℕ) (f : 𝕜 → 𝕜)
    (z w : Fin (n + 1) → 𝕜) (T : Finset 𝕜) :
    tcfFormulaError m f z w T = if hT : T.Nonempty then
      T.sup' hT fun ζ ↦ ‖iteratedDeriv m f ζ - tcfDerivAlg z w ζ m‖ else 0 := by rfl
/-- Nonnegativity of `Papers.arxiv_2601_10667.tcfFormulaError`. -/
theorem tcfFormulaError_nonneg {n : ℕ} (m : ℕ) (f : 𝕜 → 𝕜)
    (z w : Fin (n + 1) → 𝕜) (T : Finset 𝕜) : 0 ≤ tcfFormulaError m f z w T := by
  rw [tcfFormulaError_def]; split_ifs with hT
  · exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun ζ ↦ ‖iteratedDeriv m f ζ - tcfDerivAlg z w ζ m‖) hT.choose_spec)
  · exact le_rfl
theorem tcfFormulaError_le_iff {n : ℕ} (m : ℕ) (f : 𝕜 → 𝕜)
    (z w : Fin (n + 1) → 𝕜) {T : Finset 𝕜} (hT : T.Nonempty) (ε : ℝ) :
    tcfFormulaError m f z w T ≤ ε ↔
      ∀ ζ ∈ T, ‖iteratedDeriv m f ζ - tcfDerivAlg z w ζ m‖ ≤ ε := by
  rw [tcfFormulaError_def, dite_eq_left_of_eq_true (eq_true hT), Finset.sup'_le_iff]

/-- First-derivative evaluation via the classical Schneider--Werner formula
`(N'(ζ) - r(ζ) * D'(ζ)) / D(ζ)`. -/
noncomputable def swDerivEval {n : ℕ} (z f_vals w : Fin (n + 1) → 𝕜) (ζ : 𝕜) : 𝕜 :=
  (deriv (baryNum z f_vals w) ζ - baryEval z f_vals w ζ * deriv (baryDen z w) ζ) / baryDen z w ζ

theorem swDerivEval_def {n : ℕ} (z f_vals w : Fin (n + 1) → 𝕜) (ζ : 𝕜) :
    swDerivEval z f_vals w ζ =
      (deriv (baryNum z f_vals w) ζ - baryEval z f_vals w ζ * deriv (baryDen z w) ζ) /
        baryDen z w ζ := by rfl

/-- Exact agreement of `Papers.arxiv_2601_10667.swDerivEval` with
`deriv (baryEval z f_vals w) ζ` away from interpolation nodes when `baryDen z w ζ ≠ 0`. -/
theorem swDerivEval_eq_deriv {n : ℕ} {z f_vals w : Fin (n + 1) → 𝕜} {ζ : 𝕜}
    (hζ : ∀ k, ζ ≠ z k) (hden : baryDen z w ζ ≠ 0) :
    swDerivEval z f_vals w ζ = deriv (baryEval z f_vals w) ζ := by
  rw [swDerivEval_def, deriv_baryEval_eq_schneiderWerner hζ hden]

/-- Maximum over `T` of the Schneider--Werner first-derivative formula error
`‖deriv f ζ - swDerivEval z f_vals w ζ‖`. -/
noncomputable def swFirstDerivError {n : ℕ} (f : 𝕜 → 𝕜)
    (z f_vals w : Fin (n + 1) → 𝕜) (T : Finset 𝕜) : ℝ :=
  if hT : T.Nonempty then T.sup' hT fun ζ ↦ ‖deriv f ζ - swDerivEval z f_vals w ζ‖ else 0

theorem swFirstDerivError_def {n : ℕ} (f : 𝕜 → 𝕜)
    (z f_vals w : Fin (n + 1) → 𝕜) (T : Finset 𝕜) :
    swFirstDerivError f z f_vals w T = if hT : T.Nonempty then
      T.sup' hT fun ζ ↦ ‖deriv f ζ - swDerivEval z f_vals w ζ‖ else 0 := by rfl

/-- Nonnegativity of `Papers.arxiv_2601_10667.swFirstDerivError`. -/
theorem swFirstDerivError_nonneg {n : ℕ} (f : 𝕜 → 𝕜)
    (z f_vals w : Fin (n + 1) → 𝕜) (T : Finset 𝕜) :
    0 ≤ swFirstDerivError f z f_vals w T := by
  rw [swFirstDerivError_def]; split_ifs with hT
  · exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun ζ ↦ ‖deriv f ζ - swDerivEval z f_vals w ζ‖) hT.choose_spec)
  · exact le_rfl

theorem swFirstDerivError_le_iff {n : ℕ} (f : 𝕜 → 𝕜)
    (z f_vals w : Fin (n + 1) → 𝕜) {T : Finset 𝕜} (hT : T.Nonempty) (ε : ℝ) :
    swFirstDerivError f z f_vals w T ≤ ε ↔
      ∀ ζ ∈ T, ‖deriv f ζ - swDerivEval z f_vals w ζ‖ ≤ ε := by
  rw [swFirstDerivError_def, dite_eq_left_of_eq_true (eq_true hT), Finset.sup'_le_iff]

/-- Exact zero-error benchmark theorem for `Papers.arxiv_2601_10667.baryDerivAlg` on
`baryEval z f_vals w`. -/
theorem baryFormulaError_self_eq_zero {n : ℕ} (m : ℕ) {z f_vals w : Fin (n + 1) → 𝕜}
    (hz : Function.Injective z) (T : Finset 𝕜)
    (hden : ∀ ζ ∈ T, baryShiftedDen z w (closestNodeIdx z ζ) ζ ≠ 0) :
    baryFormulaError m (baryEval z f_vals w) z f_vals w T = 0 := by
  by_cases hT : T.Nonempty
  · refine le_antisymm ?_ (baryFormulaError_nonneg m (baryEval z f_vals w) z f_vals w T)
    rw [baryFormulaError_le_iff m (baryEval z f_vals w) z f_vals w hT 0]
    intro ζ hζ; rw [baryDerivAlg_eq_iteratedDeriv hz (hden ζ hζ) m, sub_self, norm_zero]
  · rw [baryFormulaError_def]; split_ifs; rfl

/-- Zero-error benchmark corollary for `Papers.arxiv_2601_10667.baryDerivAlg` under off-node
and nodal admissibility on `T`. -/
theorem baryFormulaError_self_eq_zero_of_admissible {n : ℕ} (m : ℕ)
    {z f_vals w : Fin (n + 1) → 𝕜} (hz : Function.Injective z) (T : Finset 𝕜)
    (hadm : ∀ ζ ∈ T, ((∀ k, ζ ≠ z k) ∧ baryDen z w ζ ≠ 0) ∨ (∃ i, ζ = z i ∧ w i ≠ 0)) :
    baryFormulaError m (baryEval z f_vals w) z f_vals w T = 0 :=
  baryFormulaError_self_eq_zero m hz T fun ζ hζ ↦ baryShiftedDen_closest_ne_zero hz w (hadm ζ hζ)

/-- Exact zero-error benchmark theorem for `Papers.arxiv_2601_10667.tcfDerivAlg` on
`tcfEval z w`. -/
theorem tcfFormulaError_self_eq_zero {n : ℕ} (m : ℕ) {z w : Fin (n + 1) → 𝕜} (T : Finset 𝕜)
    (hden : ∀ ζ ∈ T, ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) :
    tcfFormulaError m (tcfEval z w) z w T = 0 := by
  by_cases hT : T.Nonempty
  · refine le_antisymm ?_ (tcfFormulaError_nonneg m (tcfEval z w) z w T)
    rw [tcfFormulaError_le_iff m (tcfEval z w) z w hT 0]
    intro ζ hζ; rw [tcfDerivAlg_eq_iteratedDeriv z w m (hden ζ hζ), sub_self, norm_zero]
  · rw [tcfFormulaError_def]; split_ifs; rfl

/-- Exact zero-error benchmark theorem for `Papers.arxiv_2601_10667.swDerivEval` on
`baryEval z f_vals w` away from interpolation nodes when `baryDen z w ζ ≠ 0`. -/
theorem swFirstDerivError_self_eq_zero {n : ℕ} {z f_vals w : Fin (n + 1) → 𝕜} (T : Finset 𝕜)
    (hadm : ∀ ζ ∈ T, (∀ k, ζ ≠ z k) ∧ baryDen z w ζ ≠ 0) :
    swFirstDerivError (baryEval z f_vals w) z f_vals w T = 0 := by
  by_cases hT : T.Nonempty
  · refine le_antisymm ?_ (swFirstDerivError_nonneg (baryEval z f_vals w) z f_vals w T)
    rw [swFirstDerivError_le_iff (baryEval z f_vals w) z f_vals w hT 0]
    intro ζ hζ
    rw [swDerivEval_eq_deriv (hadm ζ hζ).1 (hadm ζ hζ).2, sub_self, norm_zero]
  · rw [swFirstDerivError_def]; split_ifs; rfl

end ErrorFunctionals

end TestSetsAndErrors

/-! ### Non-Degenerate Three-Node Sanity Witness -/

section Witness

private lemma witness_tcf_weights :
    tcfCoeffsFromValues (![0, 1 / 2, 1] : Fin 3 → ℝ) ![1, 3, 2] = ![1, 1 / 4, 2 / 3] := by
  let z : Fin 3 → ℝ := ![0, 1 / 2, 1]
  let f : Fin 3 → ℝ := ![1, 3, 2]
  have hw0 : tcfCoeffsFromValues z f 0 = 1 := by rw [tcfCoeffsFromValues_zero]; norm_num [f]
  have ht1_0 : tcfInnerSeq z f 1 0 = 3 := by rw [tcfInnerSeq_zero]; norm_num [f]
  have hw1 : tcfCoeffsFromValues z f 1 = 1 / 4 := by
    rw [tcfCoeffsFromValues_def]; change tcfInnerSeq z f 1 (0 + 1) = 1 / 4
    rw [tcfInnerSeq_succ_of_lt z f 1 (by decide)]
    change (z 1 - z 0) / (-tcfCoeffsFromValues z f 0 + tcfInnerSeq z f 1 0) = 1 / 4
    rw [hw0, ht1_0]; norm_num [z]
  have ht2_0 : tcfInnerSeq z f 2 0 = 2 := by rw [tcfInnerSeq_zero]; norm_num [f]
  have ht2_1 : tcfInnerSeq z f 2 1 = 1 := by
    rw [tcfInnerSeq_succ_of_lt z f 2 (by decide)]
    change (z 2 - z 0) / (-tcfCoeffsFromValues z f 0 + tcfInnerSeq z f 2 0) = 1
    rw [hw0, ht2_0]; norm_num [z]
  have hw2 : tcfCoeffsFromValues z f 2 = 2 / 3 := by
    rw [tcfCoeffsFromValues_def]; change tcfInnerSeq z f 2 (1 + 1) = 2 / 3
    rw [tcfInnerSeq_succ_of_lt z f 2 (by decide)]
    change (z 2 - z 1) / (-tcfCoeffsFromValues z f 1 + tcfInnerSeq z f 2 1) = 2 / 3
    rw [hw1, ht2_1]; norm_num [z]
  ext k; fin_cases k
  · exact hw0
  · simpa [z, f] using hw1
  · simpa [z, f] using hw2

/-- Non-degenerate 3-node sanity witness over `intervalDomain` and `unitCircleDomain` verifying
test-set containment and exact zero derivative formula errors. -/
theorem section4_three_node_witness :
    let z_bary : Fin 3 → ℝ := ![-1, 0, 1]
    let f_bary : Fin 3 → ℝ := ![0, 1, 3]
    let w_bary : Fin 3 → ℝ := ![1, 2, 3]
    let T_bary : Finset ℝ := {-1, 0, 1 / 2, 1}
    let z_tcf : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let f_tcf : Fin 3 → ℝ := ![1, 3, 2]
    let w_tcf := tcfCoeffsFromValues z_tcf f_tcf
    let T_tcf : Finset ℝ := {0, 1 / 2, 1}
    let z_circ : Fin 3 → ℂ := ![1, Complex.I, -1]
    Function.Injective z_bary ∧
      (∀ k, z_bary k ∈ intervalDomain) ∧
      (∀ x ∈ T_bary, x ∈ intervalDomain) ∧
      (intervalTestSet z_bary).Nonempty ∧
      (∀ x ∈ intervalTestSet z_bary, x ∈ intervalDomain) ∧
      (∀ m : ℕ, baryFormulaError m (baryEval z_bary f_bary w_bary) z_bary f_bary w_bary T_bary =
        0) ∧
      swFirstDerivError (baryEval z_bary f_bary w_bary) z_bary f_bary w_bary
        ({1 / 2} : Finset ℝ) = 0 ∧
      Function.Injective z_tcf ∧
      (∀ k, z_tcf k ∈ intervalDomain) ∧
      (∀ m : ℕ, tcfFormulaError m (tcfEval z_tcf w_tcf) z_tcf w_tcf T_tcf = 0) ∧
      Function.Injective z_circ ∧
      (∀ k, z_circ k ∈ unitCircleDomain) ∧
      (circleTestSet z_circ).Nonempty ∧
      (∀ ζ ∈ circleTestSet z_circ, ζ ∈ unitCircleDomain) := by
  intro z_bary f_bary w_bary T_bary z_tcf f_tcf w_tcf T_tcf z_circ
  have hz_bary : Function.Injective z_bary := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [z_bary] at hab
  have hdom_bary : ∀ k, z_bary k ∈ intervalDomain := fun k ↦ by
    fin_cases k <;> norm_num [mem_intervalDomain_iff, z_bary]
  have hT_bary : ∀ x ∈ T_bary, x ∈ intervalDomain := fun x hx ↦ by
    simp only [T_bary, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num [mem_intervalDomain_iff]
  have hw_bary : ∀ k, w_bary k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [w_bary]
  have hadm_half : (∀ k, (1 / 2 : ℝ) ≠ z_bary k) ∧ baryDen z_bary w_bary (1 / 2) ≠ 0 := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [z_bary], ?_⟩
    rw [baryDen_def, Fin.sum_univ_three]; norm_num [z_bary, w_bary]
  have hadm_bary : ∀ ζ ∈ T_bary,
      ((∀ k, ζ ≠ z_bary k) ∧ baryDen z_bary w_bary ζ ≠ 0) ∨
        (∃ i, ζ = z_bary i ∧ w_bary i ≠ 0) := by
    intro ζ hζ
    simp only [T_bary, Finset.mem_insert, Finset.mem_singleton] at hζ
    rcases hζ with rfl | rfl | rfl | rfl
    · right; exact ⟨0, by norm_num [z_bary], hw_bary 0⟩
    · right; exact ⟨1, by norm_num [z_bary], hw_bary 1⟩
    · left; exact hadm_half
    · right; exact ⟨2, by norm_num [z_bary], hw_bary 2⟩
  have hsw_half :
      swFirstDerivError (baryEval z_bary f_bary w_bary) z_bary f_bary w_bary
        ({1 / 2} : Finset ℝ) = 0 :=
    swFirstDerivError_self_eq_zero ({1 / 2} : Finset ℝ) fun ζ hζ ↦ by
      rw [Finset.mem_singleton.mp hζ]; exact hadm_half
  have hz_tcf : Function.Injective z_tcf := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [z_tcf] at hab
  have hdom_tcf : ∀ k, z_tcf k ∈ intervalDomain := fun k ↦ by
    fin_cases k <;> norm_num [mem_intervalDomain_iff, z_tcf]
  have hden_tcf : ∀ ζ ∈ T_tcf, ∀ j : ℕ, 1 ≤ j → j ≤ 2 → tcfTailEval z_tcf w_tcf ζ j ≠ 0 := by
    intro ζ hζ j hj1 hj2
    have hw_eq : w_tcf = ![1, 1 / 4, 2 / 3] := witness_tcf_weights
    rw [hw_eq]; simp only [T_tcf, Finset.mem_insert, Finset.mem_singleton] at hζ
    rcases hζ with rfl | rfl | rfl <;> interval_cases j
    · rw [tcfTailEval_of_lt z_tcf _ 0 (by omega), tcfTailEval_last]; norm_num [z_tcf]
    · rw [tcfTailEval_last]; norm_num
    · rw [tcfTailEval_of_lt z_tcf _ (1 / 2) (by omega), tcfTailEval_last]; norm_num [z_tcf]
    · rw [tcfTailEval_last]; norm_num
    · rw [tcfTailEval_of_lt z_tcf _ 1 (by omega), tcfTailEval_last]; norm_num [z_tcf]
    · rw [tcfTailEval_last]; norm_num
  have hz_circ : Function.Injective z_circ := fun a b hab ↦ by
    have hre (k : Fin 3) : (z_circ k).re = ![1, 0, -1] k := by fin_cases k <;> simp [z_circ]
    have hr := (hre a).symm.trans ((congrArg Complex.re hab).trans (hre b))
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num at hr
  have hdom_circ : ∀ k, z_circ k ∈ unitCircleDomain := fun k ↦ by
    fin_cases k <;> simp [mem_unitCircleDomain_iff, z_circ]
  exact ⟨hz_bary, hdom_bary, hT_bary, intervalTestSet_nonempty z_bary,
    @mem_intervalDomain_of_mem_intervalTestSet 2 z_bary hdom_bary,
    fun m ↦ baryFormulaError_self_eq_zero_of_admissible m hz_bary T_bary hadm_bary,
    hsw_half,
    hz_tcf, hdom_tcf, fun m ↦ tcfFormulaError_self_eq_zero m T_tcf hden_tcf,
    hz_circ, hdom_circ, circleTestSet_nonempty z_circ,
    @mem_unitCircleDomain_of_mem_circleTestSet 2 z_circ hdom_circ⟩

end Witness

end Papers.arxiv_2601_10667
