module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael C. Dallaston, "Self-similar smoothing of a discontinuity by degenerate cross-diffusion",
arXiv:2606.15228 (2026), https://arxiv.org/abs/2606.15228. Original paper copyright (c) 2026
Michael C. Dallaston, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2606_15228.Defs
public import Papers.arxiv_2606_15228.MatchingAndSeries
public import Papers.arxiv_2606_15228.NegativeAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Statement Discrepancies and Repaired Results (`arXiv:2606.15228`)

Counterexamples on genuine mathematical carriers satisfying the standing assumptions of Michael C.
Dallaston, *Self-similar smoothing of a discontinuity by degenerate cross-diffusion*
(`arXiv:2606.15228`), paired with sharp repaired theorems for three verified compiled-source
discrepancies in `article.tex`.

## Main declarations

- **Second-order slope `a₁₂` and `δ(ε)` expansion**:
  - `CrossDiffusion.deltaPrintedCoeff2`, `CrossDiffusion.deltaPrintedCoeff2_def`
  - `CrossDiffusion.deltaRepairedCoeff2`, `CrossDiffusion.deltaRepairedCoeff2_def`
  - `CrossDiffusion.ell1Const_a11Const_a12Const_div_two`
  - `CrossDiffusion.deltaTwoTermCoeff2_repaired_eq`
  - `CrossDiffusion.erratum_a12_sign_counterexample`
  - `CrossDiffusion.erratum_a12_and_delta_repaired`
  - `CrossDiffusion.erratum_delta_numerical_estimate_ten_neg_six`
- **Inner boundary conditions near `η = 0`**:
  - `CrossDiffusion.erratum_innerBC_sign_counterexample`
  - `CrossDiffusion.erratum_innerBC_repaired`
- **Centerline value of `u(x₀*, t)`**:
  - `CrossDiffusion.erratum_centerline_u_counterexample`
  - `CrossDiffusion.erratum_centerline_u_repaired`
  - `CrossDiffusion.erratum_centerline_u_pde_witness`

## Source correspondence

- `article.tex`, Eq. (21) (`\label{eq:a1Terms}`, line 286),
  Eq. (33a) (`\label{eq:deltaFinalSeries}`, line 407), and numerical estimate at
  `\epsilon = 10^{-6}` (line 432): `deltaPrintedCoeff2`, `deltaRepairedCoeff2`,
  `erratum_a12_sign_counterexample`, `erratum_a12_and_delta_repaired`,
  `erratum_delta_numerical_estimate_ten_neg_six`.
- `article.tex`, Section 2.2 inner boundary display Eq. (13)
  (lines 169–178, following Eq. (12a–c), `\label{eq:odeSystem}`):
  `erratum_innerBC_sign_counterexample`, `erratum_innerBC_repaired`.
- `article.tex`, Section 2.3 unnumbered centerline display
  (lines 193–195): `erratum_centerline_u_counterexample`, `erratum_centerline_u_repaired`,
  `erratum_centerline_u_pde_witness`.

-/

@[expose] public section

open Filter Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2606_15228

/-! ### 1. Discrepancy in `a₁₂` and the Two-Term `δ(ε)` Expansion -/

section DeltaExpansionErratum

/-- Printed second-order coefficient $-\frac{4\pi - 1 - \log 2}{6}$ of $[\log(1/\epsilon)]^{-1}$
in the asymptotic expansion of $\delta(\epsilon)$. -/
noncomputable def deltaPrintedCoeff2 : ℝ :=
  -((4 * Real.pi - 1 - Real.log 2) / 6)

/-- Definitional unfolding lemma for `CrossDiffusion.deltaPrintedCoeff2`. -/
lemma deltaPrintedCoeff2_def :
    deltaPrintedCoeff2 = -((4 * Real.pi - 1 - Real.log 2) / 6) := rfl

/-- Repaired second-order coefficient $-\frac{4\pi - 1 + \log 2}{6}$ of
$[\log(1/\epsilon)]^{-1}$ in the asymptotic expansion of $\delta(\epsilon)$. -/
noncomputable def deltaRepairedCoeff2 : ℝ :=
  -((4 * Real.pi - 1 + Real.log 2) / 6)

/-- Definitional unfolding lemma for `CrossDiffusion.deltaRepairedCoeff2`. -/
lemma deltaRepairedCoeff2_def :
    deltaRepairedCoeff2 = -((4 * Real.pi - 1 + Real.log 2) / 6) := rfl

private lemma a11Const_pos : 0 < a11Const := by
  rw [a11Const_def]
  exact Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)

private lemma differentiableOn_negEtaG2_Iio : DifferentiableOn ℝ negEtaG2 (Iio 0) :=
  fun _ hη ↦ (hasDerivAt_negEtaG2 (ne_of_lt hη)).differentiableAt.differentiableWithinAt

private lemma differentiableOn_deriv_negEtaG2_Iio :
    DifferentiableOn ℝ (deriv negEtaG2) (Iio 0) := by
  intro η hη
  have hη_ne : η ≠ 0 := ne_of_lt hη
  have hev : deriv negEtaG2 =ᶠ[𝓝 η] negEtaG2Deriv := by
    filter_upwards [isOpen_Iio.mem_nhds hη] with ξ hξ
    exact (hasDerivAt_negEtaG2 (ne_of_lt hξ)).deriv
  have hsq_diff : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ 2) η :=
    (hasDerivAt_pow 2 η).differentiableAt
  have hd_t1 : DifferentiableAt ℝ (fun x : ℝ ↦ x * Real.exp (-(x ^ 2)) / (3 * Real.pi)) η := by
    have hexp : DifferentiableAt ℝ (fun x : ℝ ↦ Real.exp (-(x ^ 2))) η :=
      hsq_diff.fun_neg.exp
    exact (differentiableAt_id.mul hexp).div_const _
  have hd_t2 : DifferentiableAt ℝ
      (fun x : ℝ ↦ x * (3 - x ^ 2) * Real.exp (-(x ^ 2 / 2)) / (3 * Real.pi) *
        Real.cauchyExpIntegral (-(x ^ 2 / 2))) η := by
    have hpoly : DifferentiableAt ℝ (fun x : ℝ ↦ x * (3 - x ^ 2)) η :=
      differentiableAt_id.mul ((differentiableAt_const 3).fun_sub hsq_diff)
    have hexp : DifferentiableAt ℝ (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) η :=
      ((hsq_diff.div_const 2).fun_neg).exp
    have harg_ne : -(η ^ 2 / 2) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hη_ne) (by norm_num))
    have hei : DifferentiableAt ℝ (fun x : ℝ ↦ Real.cauchyExpIntegral (-(x ^ 2 / 2))) η := by
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_cauchyExpIntegral harg_ne).comp η
          (((hasDerivAt_pow 2 η).div_const 2).fun_neg)).differentiableAt
    exact ((hpoly.mul hexp).div_const _).mul hei
  have hd_t3 : DifferentiableAt ℝ
      (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) *
        (-a12Const + x ^ 2 / √(2 * Real.pi) +
          (3 * x ^ 2 - 7) / (3 * √(2 * Real.pi)) * TauCeti.Real.erf (x / √2))) η := by
    have hexp : DifferentiableAt ℝ (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) η :=
      ((hsq_diff.div_const 2).fun_neg).exp
    have herf : DifferentiableAt ℝ (fun x : ℝ ↦ TauCeti.Real.erf (x / √2)) η :=
      (TauCeti.Real.hasDerivAt_erf (η / √2)).differentiableAt.comp η
        (differentiableAt_id.div_const √2)
    have hlin : DifferentiableAt ℝ (fun x : ℝ ↦ -a12Const + x ^ 2 / √(2 * Real.pi)) η :=
      (differentiableAt_const _).fun_add (hsq_diff.div_const _)
    have hcoeff : DifferentiableAt ℝ
        (fun x : ℝ ↦ (3 * x ^ 2 - 7) / (3 * √(2 * Real.pi))) η :=
      ((hsq_diff.const_mul 3).sub_const 7).div_const _
    exact hexp.mul (hlin.fun_add (hcoeff.mul herf))
  have hd_deriv : DifferentiableAt ℝ negEtaG2Deriv η := by
    have hsum := (hd_t1.add hd_t2).add hd_t3
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (negEtaG2Deriv_apply x).symm)
  exact (hd_deriv.congr_of_eventuallyEq hev).differentiableWithinAt

private lemma sqrt_ell0Const_a11Const : √(ell0Const a11Const) = √(Real.pi / 2) := by
  have hpos : 0 ≤ 2 / Real.pi := div_nonneg zero_le_two Real.pi_pos.le
  rw [ell0Const_apply, a11Const_def, Real.sq_sqrt hpos, one_div, inv_div]

/-- Exact evaluation of `ell1Const a11Const a12Const / 2` as `deltaRepairedCoeff2`. -/
theorem ell1Const_a11Const_a12Const_div_two :
    ell1Const a11Const a12Const / 2 = deltaRepairedCoeff2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : (√(2 / Real.pi)) ^ 2 = 2 / Real.pi := Real.sq_sqrt (div_nonneg zero_le_two hpi.le)
  have h2sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * √Real.pi := by
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hpi, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hcub : (√(2 / Real.pi)) ^ 3 = 2 * √2 / Real.pi ^ (3 / 2 : ℝ) := by
    calc
      (√(2 / Real.pi)) ^ 3 = (√(2 / Real.pi)) ^ 2 * √(2 / Real.pi) := by ring
      _ = (2 / Real.pi) * (√2 / √Real.pi) := by rw [hsq, Real.sqrt_div zero_le_two]
      _ = 2 * √2 / (Real.pi * √Real.pi) := by ring
      _ = 2 * √2 / Real.pi ^ (3 / 2 : ℝ) := by rw [hpi32]
  have hpi32_ne : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  have hrt2_ne : √2 ≠ 0 := by positivity
  rw [ell1Const_apply, a11Const_def, a12Const_def, deltaRepairedCoeff2_def, hsq, hcub]
  field_simp [hpi.ne', hpi32_ne, hrt2_ne]
  rw [h2sq]
  ring

/-- Explicit evaluation of `deltaTwoTermCoeff2 (ell1Const a11Const a12Const)` as
`deltaRepairedCoeff2`. -/
theorem deltaTwoTermCoeff2_repaired_eq :
    deltaTwoTermCoeff2 (ell1Const a11Const a12Const) = deltaRepairedCoeff2 := by
  rw [deltaTwoTermCoeff2_apply, ell1Const_a11Const_a12Const_div_two]

private lemma deltaRepairedCoeff2_lt_deltaPrintedCoeff2 :
    deltaRepairedCoeff2 < deltaPrintedCoeff2 := by
  rw [deltaRepairedCoeff2_def, deltaPrintedCoeff2_def]
  linarith [Real.log_pos one_lt_two]

private lemma not_isLittleO_deltaPrintedCoeff2 {δ : ℝ → ℝ}
    (hrep : (fun ε ↦ δ ε - (√(Real.pi / 2) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
      deltaRepairedCoeff2 * (Real.log (1 / ε))⁻¹)) =o[𝓝[>] 0] fun ε ↦ (Real.log (1 / ε))⁻¹) :
    ¬ ((fun ε ↦ δ ε - (√(Real.pi / 2) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
      deltaPrintedCoeff2 * (Real.log (1 / ε))⁻¹)) =o[𝓝[>] 0]
      fun ε ↦ (Real.log (1 / ε))⁻¹) := by
  intro hprt
  have hdiff :
      (fun ε ↦ (deltaPrintedCoeff2 - deltaRepairedCoeff2) * (Real.log (1 / ε))⁻¹)
        =o[𝓝[>] 0] fun ε ↦ (Real.log (1 / ε))⁻¹ := by
    refine (hrep.sub hprt).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    ring
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hev_ne : ∀ᶠ ε : ℝ in 𝓝[>] 0, (Real.log (1 / ε))⁻¹ ≠ 0 := by
    filter_upwards [hlog.eventually_gt_atTop 0] with ε hL
    exact inv_ne_zero hL.ne'
  have hdiv :
      Tendsto (fun ε ↦ ((deltaPrintedCoeff2 - deltaRepairedCoeff2) * (Real.log (1 / ε))⁻¹) /
        (Real.log (1 / ε))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    hdiff.tendsto_div_nhds_zero
  have hconst : Tendsto (fun _ : ℝ ↦ deltaPrintedCoeff2 - deltaRepairedCoeff2) (𝓝[>] 0) (𝓝 0) :=
    hdiv.congr' (hev_ne.mono fun ε hε ↦ mul_div_cancel_right₀ _ hε)
  have h0 : deltaPrintedCoeff2 - deltaRepairedCoeff2 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  linarith [deltaRepairedCoeff2_lt_deltaPrintedCoeff2]

/-- Counterexample for the printed sign of `2 log 2` in `a₁₂` and its propagation into the
two-term asymptotic series for `δ(ε)`:
1. The canonical second-order profile `negEtaG2` is twice differentiable on `(-∞, 0)`, solves
   `g'' + η g' = -(f₁ g₁')'` on `(-∞, 0)`, and satisfies `g₂(η) → 0` as `η → -∞` and `η → 0⁻`.
2. Yet `-g₂'(η) → a12Const` as `η → 0⁻`, with `a12PrintedConst < a12Const` and
   `deltaRepairedCoeff2 < deltaPrintedCoeff2`.
3. Moreover, the concrete witness `(δ, ξStar, a₁)` from
   `exists_twoTerm_inversion_witness a11Const a12Const` satisfies all inversion hypotheses, has
   second-term coefficient `deltaRepairedCoeff2`, and does not satisfy the expansion with
   `deltaPrintedCoeff2`. -/
theorem erratum_a12_sign_counterexample :
    DifferentiableOn ℝ negEtaG2 (Iio 0) ∧
      DifferentiableOn ℝ (deriv negEtaG2) (Iio 0) ∧
      (∀ η < 0, deriv (deriv negEtaG2) η + η * deriv negEtaG2 η =
        -deriv (fun ξ ↦ negEtaF1 ξ * deriv negEtaG1 ξ) η) ∧
      Tendsto negEtaG2 atBot (𝓝 0) ∧
      Tendsto negEtaG2 (𝓝[<] 0) (𝓝 0) ∧
      Tendsto (fun η ↦ -deriv negEtaG2 η) (𝓝[<] 0) (𝓝 a12Const) ∧
      a12PrintedConst < a12Const ∧
      a12Const ≠ a12PrintedConst ∧
      deltaRepairedCoeff2 < deltaPrintedCoeff2 ∧
      deltaRepairedCoeff2 ≠ deltaPrintedCoeff2 ∧
      let ℓ₀ := ell0Const a11Const
      let ℓ₁ := ell1Const a11Const a12Const
      let δ : ℝ → ℝ := fun ε ↦ √ℓ₀ * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
        (ℓ₁ / 2) * (Real.log (1 / ε))⁻¹
      let ξStar : ℝ → ℝ := fun ε ↦ a11Const + a12Const * δ ε
      let a₁ : ℝ → ℝ := fun ε ↦ a11Const * δ ε + a12Const * δ ε ^ 2
      (0 < ℓ₀ ∧
        (∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) ∧
        Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
        (fun ε ↦ Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) =o[𝓝[>] 0]
          (fun ε ↦ (δ ε)⁻¹) ∧
        (fun ε ↦ ξStar ε - (a11Const + a12Const * δ ε)) =o[𝓝[>] 0] δ ∧
        (fun ε ↦ a₁ ε - (a11Const * δ ε + a12Const * δ ε ^ 2)) =o[𝓝[>] 0] fun ε ↦ δ ε ^ 2) ∧
      (fun ε ↦ δ ε - (√(Real.pi / 2) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
        deltaRepairedCoeff2 * (Real.log (1 / ε))⁻¹)) =o[𝓝[>] 0]
        (fun ε ↦ (Real.log (1 / ε))⁻¹) ∧
      ¬ ((fun ε ↦ δ ε - (√(Real.pi / 2) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
        deltaPrintedCoeff2 * (Real.log (1 / ε))⁻¹)) =o[𝓝[>] 0]
        (fun ε ↦ (Real.log (1 / ε))⁻¹)) := by
  have hw := exists_twoTerm_inversion_witness a11Const a12Const a11Const_pos
  have hℓ₀_pos := hw.1
  have hδ_pos := hw.2.1
  have hδ_zero := hw.2.2.1
  have hL_o := hw.2.2.2.1
  have hrep :
      (fun ε ↦ (√(ell0Const a11Const) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
          (ell1Const a11Const a12Const / 2) * (Real.log (1 / ε))⁻¹) -
        (√(Real.pi / 2) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
          deltaRepairedCoeff2 * (Real.log (1 / ε))⁻¹)) =o[𝓝[>] 0]
        fun ε ↦ (Real.log (1 / ε))⁻¹ := by
    have hinv := isLittleO_twoTerm_inversion_delta hℓ₀_pos hδ_pos hδ_zero hL_o
    refine hinv.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    rw [sqrt_ell0Const_a11Const, ell1Const_a11Const_a12Const_div_two]
  refine ⟨differentiableOn_negEtaG2_Iio, differentiableOn_deriv_negEtaG2_Iio,
    fun _ hη ↦ negEtaG2_ode hη, tendsto_negEtaG2_atBot, tendsto_negEtaG2_nhdsLT_zero,
    tendsto_neg_deriv_negEtaG2_nhdsLT_zero, a12PrintedConst_lt_a12Const,
    a12PrintedConst_lt_a12Const.ne', deltaRepairedCoeff2_lt_deltaPrintedCoeff2,
    deltaRepairedCoeff2_lt_deltaPrintedCoeff2.ne, hw, hrep,
    not_isLittleO_deltaPrintedCoeff2 hrep⟩

/-- Repaired two-term expansion for `δ(ε)` using the corrected constants `a11Const` and
`a12Const`: `ell1Const a11Const a12Const / 2 = deltaRepairedCoeff2` and any positive function `δ`
satisfying `log(1/ε) = ℓ₀ δ⁻² + ℓ₁ δ⁻¹ + o(δ⁻¹)` as `ε → 0⁺` has the two-term asymptotic
expansion `√(π/2) (log(1/ε))^(-1/2) + deltaRepairedCoeff2 (log(1/ε))⁻¹ + o((log(1/ε))⁻¹)`. -/
theorem erratum_a12_and_delta_repaired {δ : ℝ → ℝ}
    (hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) (hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hL : (fun ε ↦ Real.log (1 / ε) -
      (ell0Const a11Const * (δ ε)⁻¹ ^ 2 + ell1Const a11Const a12Const * (δ ε)⁻¹))
      =o[𝓝[>] 0] fun ε ↦ (δ ε)⁻¹) :
    ell1Const a11Const a12Const / 2 = deltaRepairedCoeff2 ∧
      deltaTwoTermCoeff1 (ell0Const a11Const) = √(Real.pi / 2) ∧
      deltaTwoTermCoeff2 (ell1Const a11Const a12Const) = deltaRepairedCoeff2 ∧
      (fun ε ↦ δ ε - (√(Real.pi / 2) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
        deltaRepairedCoeff2 * (Real.log (1 / ε))⁻¹)) =o[𝓝[>] 0]
        fun ε ↦ (Real.log (1 / ε))⁻¹ := by
  have hℓ₀_pos : 0 < ell0Const a11Const := by
    rw [ell0Const_apply]
    exact div_pos one_pos (sq_pos_of_pos a11Const_pos)
  have hinv := isLittleO_twoTerm_inversion_delta hℓ₀_pos hδ_pos hδ_zero hL
  rw [sqrt_ell0Const_a11Const, ell1Const_a11Const_a12Const_div_two] at hinv
  refine ⟨ell1Const_a11Const_a12Const_div_two, ?_, deltaTwoTermCoeff2_repaired_eq, hinv⟩
  rw [deltaTwoTermCoeff1_apply, sqrt_ell0Const_a11Const]

/-- Numerical comparison at `ε = 10⁻⁶`: the printed second-order coefficient produces
`δ ≈ 0.206 ∈ (0.205, 0.207)`, whereas the repaired coefficient `deltaRepairedCoeff2` produces
`δ ≈ 0.189 ∈ (0.189, 0.190)`. -/
theorem erratum_delta_numerical_estimate_ten_neg_six :
    let ε : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    let L : ℝ := Real.log (1 / ε)
    205 / 1000 < √(Real.pi / 2) * L ^ (-(1 / 2 : ℝ)) + deltaPrintedCoeff2 * L⁻¹ ∧
      √(Real.pi / 2) * L ^ (-(1 / 2 : ℝ)) + deltaPrintedCoeff2 * L⁻¹ < 207 / 1000 ∧
      189 / 1000 < √(Real.pi / 2) * L ^ (-(1 / 2 : ℝ)) + deltaRepairedCoeff2 * L⁻¹ ∧
      √(Real.pi / 2) * L ^ (-(1 / 2 : ℝ)) + deltaRepairedCoeff2 * L⁻¹ < 190 / 1000 := by
  intro ε L
  have hL_eq : L = 6 * Real.log 10 := by
    have h1 : 1 / ε = (10 : ℝ) ^ (6 : ℕ) := by
      dsimp [ε]
      norm_num
    dsimp [L]
    rw [h1, Real.log_pow]
    norm_num
  have hlog_ratio_lo : (3 / 128 : ℝ) ≤ 10 * Real.log 2 - 3 * Real.log 10 := by
    have hexp : (125 / 128 : ℝ) ≤ (Real.exp (3 / 128))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(3 / 128 : ℝ))]
    have hexp_le : Real.exp (3 / 128 : ℝ) ≤ (1024 / 1000 : ℝ) := by
      have h1 : (Real.exp (3 / 128))⁻¹⁻¹ ≤ (125 / 128 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hexp
      rw [inv_inv] at h1
      linarith
    have hlog_le : (3 / 128 : ℝ) ≤ Real.log (1024 / 1000 : ℝ) := by
      rw [← Real.log_exp (3 / 128 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hpow : (1024 / 1000 : ℝ) = (2 : ℝ) ^ (10 : ℕ) / (10 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hpow, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hlog_le
    simpa using hlog_le
  have hlog_ratio_hi : 10 * Real.log 2 - 3 * Real.log 10 ≤ (3 / 125 : ℝ) := by
    have hexp : (1024 / 1000 : ℝ) ≤ Real.exp (3 / 125 : ℝ) := by
      linarith [Real.add_one_le_exp (3 / 125 : ℝ)]
    have hlog_le : Real.log (1024 / 1000 : ℝ) ≤ 3 / 125 := by
      rw [← Real.log_exp (3 / 125 : ℝ)]
      exact Real.log_le_log (by norm_num) hexp
    have hpow : (1024 / 1000 : ℝ) = (2 : ℝ) ^ (10 : ℕ) / (10 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hpow, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hlog_le
    simpa using hlog_le
  have hL_lo : (138149 / 10000 : ℝ) < L := by
    rw [hL_eq]
    linarith [Real.log_two_gt_d9]
  have hL_hi : L < (138161 / 10000 : ℝ) := by
    rw [hL_eq]
    linarith [Real.log_two_lt_d9]
  have hL_pos : 0 < L := by linarith
  have hlead_eq : √(Real.pi / 2) * L ^ (-(1 / 2 : ℝ)) = √(Real.pi / (2 * L)) := by
    rw [Real.rpow_neg hL_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
      ← Real.sqrt_mul (div_nonneg Real.pi_pos.le (by norm_num)), div_mul_eq_div_div]
    ring_nf
  have hlead_lo : (3371 / 10000 : ℝ) < √(Real.pi / 2) * L ^ (-(1 / 2 : ℝ)) := by
    rw [hlead_eq, Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
    have hpi := Real.pi_gt_d4
    nlinarith
  have hlead_hi : √(Real.pi / 2) * L ^ (-(1 / 2 : ℝ)) < (3373 / 10000 : ℝ) := by
    rw [hlead_eq, Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
    have hpi := Real.pi_lt_d4
    nlinarith
  have hprt_lo : -(1313 / 10000 : ℝ) < deltaPrintedCoeff2 * L⁻¹ := by
    rw [deltaPrintedCoeff2_def, neg_mul, lt_neg, neg_neg, mul_inv_lt_iff₀ hL_pos]
    have hpi := Real.pi_lt_d4
    have hl2 := Real.log_two_gt_d9
    nlinarith
  have hprt_hi : deltaPrintedCoeff2 * L⁻¹ < -(1311 / 10000 : ℝ) := by
    rw [deltaPrintedCoeff2_def, neg_mul, neg_lt_neg_iff, lt_mul_inv_iff₀ hL_pos]
    have hpi := Real.pi_gt_d4
    have hl2 := Real.log_two_lt_d9
    nlinarith
  have hrep_lo : -(1480 / 10000 : ℝ) < deltaRepairedCoeff2 * L⁻¹ := by
    rw [deltaRepairedCoeff2_def, neg_mul, lt_neg, neg_neg, mul_inv_lt_iff₀ hL_pos]
    have hpi := Real.pi_lt_d4
    have hl2 := Real.log_two_lt_d9
    nlinarith
  have hrep_hi : deltaRepairedCoeff2 * L⁻¹ < -(1478 / 10000 : ℝ) := by
    rw [deltaRepairedCoeff2_def, neg_mul, neg_lt_neg_iff, lt_mul_inv_iff₀ hL_pos]
    have hpi := Real.pi_gt_d4
    have hl2 := Real.log_two_gt_d9
    nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end DeltaExpansionErratum

/-! ### 2. Discrepancy in the Inner Boundary Display at `η = ±Δη` -/

section InnerBoundaryErratum

private lemma hasDerivAt_innerBC_f_pos (a₀ a₁ a₂Minus a₂Plus : ℝ) {Δη : ℝ} (hΔη : 0 < Δη) :
    HasDerivAt
      (fun η : ℝ ↦ a₀ + a₁ * η * Real.log |η| + (if η < 0 then a₂Minus else a₂Plus) * η)
      (a₁ * (Real.log Δη + 1) + a₂Plus) Δη := by
  have hev :
      (fun η : ℝ ↦ a₀ + a₁ * η * Real.log |η| + (if η < 0 then a₂Minus else a₂Plus) * η)
        =ᶠ[𝓝 Δη] fun η : ℝ ↦ a₀ + a₁ * (η * Real.log η) + a₂Plus * η := by
    filter_upwards [Ioi_mem_nhds hΔη] with η (hη : 0 < η)
    rw [abs_of_pos hη, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hη.le)]
    ring
  have hlog : HasDerivAt (fun η : ℝ ↦ η * Real.log η) (Real.log Δη + 1) Δη := by
    have hd := (hasDerivAt_id' Δη).mul (Real.hasDerivAt_log hΔη.ne')
    refine hd.congr_deriv ?_
    simp [mul_inv_cancel₀ hΔη.ne']
  have htot := ((hasDerivAt_const Δη a₀).fun_add (hlog.const_mul a₁)).fun_add
    ((hasDerivAt_id' Δη).const_mul a₂Plus)
  refine (htot.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

private lemma hasDerivAt_innerBC_f_neg (a₀ a₁ a₂Minus a₂Plus : ℝ) {Δη : ℝ} (hΔη : 0 < Δη) :
    HasDerivAt
      (fun η : ℝ ↦ a₀ + a₁ * η * Real.log |η| + (if η < 0 then a₂Minus else a₂Plus) * η)
      (a₁ * (Real.log Δη + 1) + a₂Minus) (-Δη) := by
  have hev :
      (fun η : ℝ ↦ a₀ + a₁ * η * Real.log |η| + (if η < 0 then a₂Minus else a₂Plus) * η)
        =ᶠ[𝓝 (-Δη)] fun η : ℝ ↦ a₀ + a₁ * (η * Real.log (-η)) + a₂Minus * η := by
    filter_upwards [Iio_mem_nhds (neg_lt_zero.mpr hΔη)] with η (hη : η < 0)
    rw [abs_of_neg hη, ite_eq_left_iff.mpr fun h ↦ absurd hη h]
    ring
  have hlog_neg : HasDerivAt (fun η : ℝ ↦ Real.log (-η)) (Δη⁻¹ * (-1)) (-Δη) := by
    have hd := (Real.hasDerivAt_log hΔη.ne').comp_of_eq (-Δη) (hasDerivAt_id' (-Δη)).fun_neg
      (by simp)
    exact hd
  have hlog : HasDerivAt (fun η : ℝ ↦ η * Real.log (-η)) (Real.log Δη + 1) (-Δη) := by
    have hd := (hasDerivAt_id' (-Δη)).mul hlog_neg
    refine hd.congr_deriv ?_
    simp [mul_inv_cancel₀ hΔη.ne']
  have htot := ((hasDerivAt_const (-Δη) a₀).fun_add (hlog.const_mul a₁)).fun_add
    ((hasDerivAt_id' (-Δη)).const_mul a₂Minus)
  refine (htot.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

private lemma deriv_innerBC_g (a₀ a₁ η : ℝ) :
    deriv (fun x : ℝ ↦ a₀ - a₁ * x) η = -a₁ := by
  have hd : HasDerivAt (fun x : ℝ ↦ a₀ - a₁ * x) (-a₁) η := by
    simpa using (hasDerivAt_const η a₀).fun_sub ((hasDerivAt_id' η).const_mul a₁)
  exact hd.deriv

private lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun Δη : ℝ ↦ Δη * Real.log Δη) (𝓝[>] 0) (𝓝 0) := by
  simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_innerBC_flux_pos (a₀ a₁ a₂Minus a₂Plus : ℝ) :
    Tendsto
      (fun Δη : ℝ ↦
        (a₀ + a₁ * Δη * Real.log |Δη| + (if Δη < 0 then a₂Minus else a₂Plus) * Δη) *
          deriv (fun η : ℝ ↦ a₀ - a₁ * η) Δη)
      (𝓝[>] 0) (𝓝 (-(a₀ * a₁))) := by
  have h1 : Tendsto (fun Δη : ℝ ↦ a₀ + a₁ * (Δη * Real.log Δη) + a₂Plus * Δη)
      (𝓝[>] 0) (𝓝 (a₀ + a₁ * 0 + a₂Plus * 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_mul_log_nhdsGT_zero)).add
      (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))
  have hlim : Tendsto
      (fun Δη : ℝ ↦ (a₀ + a₁ * (Δη * Real.log Δη) + a₂Plus * Δη) * (-a₁))
      (𝓝[>] 0) (𝓝 (-(a₀ * a₁))) := by
    simpa using h1.mul_const (-a₁)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δη (hΔη : 0 < Δη)
  rw [abs_of_pos hΔη, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hΔη.le), deriv_innerBC_g]
  ring

private lemma tendsto_innerBC_flux_neg (a₀ a₁ a₂Minus a₂Plus : ℝ) :
    Tendsto
      (fun Δη : ℝ ↦
        (a₀ + a₁ * (-Δη) * Real.log |(-Δη)| +
            (if -Δη < 0 then a₂Minus else a₂Plus) * (-Δη)) *
          deriv (fun η : ℝ ↦ a₀ - a₁ * η) (-Δη))
      (𝓝[>] 0) (𝓝 (-(a₀ * a₁))) := by
  have h1 : Tendsto (fun Δη : ℝ ↦ a₀ - a₁ * (Δη * Real.log Δη) - a₂Minus * Δη)
      (𝓝[>] 0) (𝓝 (a₀ - a₁ * 0 - a₂Minus * 0)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_mul_log_nhdsGT_zero)).sub
      (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))
  have hlim : Tendsto
      (fun Δη : ℝ ↦ (a₀ - a₁ * (Δη * Real.log Δη) - a₂Minus * Δη) * (-a₁))
      (𝓝[>] 0) (𝓝 (-(a₀ * a₁))) := by
    simpa using h1.mul_const (-a₁)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δη (hΔη : 0 < Δη)
  rw [abs_neg, abs_of_pos hΔη, ite_eq_left_iff.mpr fun h ↦ absurd (neg_lt_zero.mpr hΔη) h,
    deriv_innerBC_g]
  ring

/-- Counterexample for the sign of `g^±` and `h^±` in the inner boundary display near `η = 0`:
for any `a₀ > 0`, `a₁ > 0`, `a₂Minus`, `a₂Plus`, the local expansion
`f(η) = a₀ + a₁ η log |η| + a₂^± η`, `g(η) = a₀ - a₁ η` satisfies the first similarity ODE
`f - η f' = g` identically at `η = ±Δη` for every `Δη > 0`, yet `g(Δη) ≠ a₀ + a₁ Δη`,
`g(-Δη) ≠ a₀ - a₁ Δη`, and `f(±Δη) g'(±Δη) → -(a₀ a₁) ≠ a₀ a₁` as `Δη → 0⁺`. -/
theorem erratum_innerBC_sign_counterexample {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (a₂Minus a₂Plus : ℝ) :
    let f : ℝ → ℝ := fun η ↦
      a₀ + a₁ * η * Real.log |η| + (if η < 0 then a₂Minus else a₂Plus) * η
    let g : ℝ → ℝ := fun η ↦ a₀ - a₁ * η
    (∀ Δη > 0,
      DifferentiableAt ℝ f Δη ∧
        DifferentiableAt ℝ f (-Δη) ∧
        f Δη - Δη * deriv f Δη = g Δη ∧
        f (-Δη) - (-Δη) * deriv f (-Δη) = g (-Δη) ∧
        g Δη ≠ a₀ + a₁ * Δη ∧
        g (-Δη) ≠ a₀ - a₁ * Δη) ∧
      Tendsto (fun Δη ↦ f Δη * deriv g Δη) (𝓝[>] 0) (𝓝 (-(a₀ * a₁))) ∧
      Tendsto (fun Δη ↦ f (-Δη) * deriv g (-Δη)) (𝓝[>] 0) (𝓝 (-(a₀ * a₁))) ∧
      -(a₀ * a₁) ≠ a₀ * a₁ := by
  intro f g
  refine ⟨fun Δη hΔη ↦ ?_, tendsto_innerBC_flux_pos a₀ a₁ a₂Minus a₂Plus,
    tendsto_innerBC_flux_neg a₀ a₁ a₂Minus a₂Plus, ?_⟩
  · have hfp := hasDerivAt_innerBC_f_pos a₀ a₁ a₂Minus a₂Plus hΔη
    have hfn := hasDerivAt_innerBC_f_neg a₀ a₁ a₂Minus a₂Plus hΔη
    have h1 : f Δη - Δη * deriv f Δη = g Δη := by
      dsimp [f, g]
      rw [hfp.deriv, abs_of_pos hΔη, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hΔη.le)]
      ring
    have h2 : f (-Δη) - (-Δη) * deriv f (-Δη) = g (-Δη) := by
      dsimp [f, g]
      rw [hfn.deriv, abs_neg, abs_of_pos hΔη,
        ite_eq_left_iff.mpr fun h ↦ absurd (neg_lt_zero.mpr hΔη) h]
      ring
    have hprod : 0 < a₁ * Δη := mul_pos ha₁ hΔη
    refine ⟨hfp.differentiableAt, hfn.differentiableAt, h1, h2, ?_, ?_⟩
    · dsimp [g]
      linarith
    · dsimp [g]
      linarith
  · linarith [mul_pos ha₀ ha₁]

/-- Repaired inner boundary formulas at `η = ±Δη` (`Δη > 0`):
`f(±Δη) = a₀ ± a₁ Δη log(Δη) ± a₂^± Δη`, `g(±Δη) = a₀ ∓ a₁ Δη`, and
`f(±Δη) g'(±Δη) → -(a₀ a₁)` as `Δη → 0⁺`. -/
theorem erratum_innerBC_repaired (a₀ a₁ a₂Minus a₂Plus : ℝ) :
    let f : ℝ → ℝ := fun η ↦
      a₀ + a₁ * η * Real.log |η| + (if η < 0 then a₂Minus else a₂Plus) * η
    let g : ℝ → ℝ := fun η ↦ a₀ - a₁ * η
    (∀ Δη > 0,
      f Δη = a₀ + a₁ * Δη * Real.log Δη + a₂Plus * Δη ∧
        f (-Δη) = a₀ - a₁ * Δη * Real.log Δη - a₂Minus * Δη ∧
        g Δη = a₀ - a₁ * Δη ∧
        g (-Δη) = a₀ + a₁ * Δη) ∧
      Tendsto (fun Δη ↦ f Δη * deriv g Δη) (𝓝[>] 0) (𝓝 (-(a₀ * a₁))) ∧
      Tendsto (fun Δη ↦ f (-Δη) * deriv g (-Δη)) (𝓝[>] 0) (𝓝 (-(a₀ * a₁))) := by
  intro f g
  refine ⟨fun Δη hΔη ↦ ?_, tendsto_innerBC_flux_pos a₀ a₁ a₂Minus a₂Plus,
    tendsto_innerBC_flux_neg a₀ a₁ a₂Minus a₂Plus⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [f]
    rw [abs_of_pos hΔη, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hΔη.le)]
  · dsimp [f]
    rw [abs_neg, abs_of_pos hΔη, ite_eq_left_iff.mpr fun h ↦ absurd (neg_lt_zero.mpr hΔη) h]
    ring
  · dsimp [g]
  · dsimp [g]
    ring

end InnerBoundaryErratum

/-! ### 3. Discrepancy in the Centerline Value `u(x₀*, t)` -/

section CenterlineErratum

/-- Counterexample for the printed centerline value `u(x₀*, t) = a₀`: for any similarity profile
`f` with `a₀ := f 0 ≠ 0`, any `x₀ : ℝ`, and any `t ≠ 1`, the similarity ansatz
`u(x, t) = t f((x - x₀) / t)` satisfies `u(x₀, t) ≠ a₀`. -/
theorem erratum_centerline_u_counterexample {f : ℝ → ℝ} (ha₀ : f 0 ≠ 0) (x₀ : ℝ)
    {t : ℝ} (ht : t ≠ 1) :
    let a₀ : ℝ := f 0
    let u : ℝ → ℝ → ℝ := fun x s ↦ s * f ((x - x₀) / s)
    u x₀ t ≠ a₀ := by
  intro a₀ u h
  have heq : t * a₀ = a₀ := by simpa [u, a₀] using h
  have hmul : (t - 1) * a₀ = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact ht (sub_eq_zero.mp h1)
  · exact ha₀ h2

/-- Repaired centerline value for the similarity ansatz `u(x, t) = t f((x - x₀) / t)`:
`u(x₀, t) = t a₀` for all `t`, and `u(x₀, t) / t = a₀` for `t ≠ 0`. -/
theorem erratum_centerline_u_repaired (f : ℝ → ℝ) (x₀ t : ℝ) :
    let a₀ : ℝ := f 0
    let u : ℝ → ℝ → ℝ := fun x s ↦ s * f ((x - x₀) / s)
    u x₀ t = t * a₀ ∧ (t ≠ 0 → u x₀ t / t = a₀) := by
  intro a₀ u
  refine ⟨by simp [u, a₀], fun ht ↦ ?_⟩
  simp [u, a₀, mul_div_cancel_left₀ _ ht]

/-- Genuine idealized cross-diffusion PDE witness for the centerline discrepancy: for any `a₀ > 0`,
`C₁`, `x₀`, and `t > 0` with `t ≠ 1`, the affine-constant solution `u(x, s) = a₀ s + C₁ (x - x₀)`,
`v(x, s) = a₀` solves `IsIdealizedCrossDiffusionSol` globally, matches the similarity ansatz
`(s * f ((x - x₀) / s), g ((x - x₀) / s))` on `{0 < s}`, and satisfies `u(x₀, t) = t a₀ ≠ a₀`. -/
theorem erratum_centerline_u_pde_witness {a₀ C₁ x₀ t : ℝ} (ha₀ : 0 < a₀) (ht : 0 < t)
    (ht₁ : t ≠ 1) :
    let f : ℝ → ℝ := fun η ↦ a₀ + C₁ * η
    let g : ℝ → ℝ := fun _ ↦ a₀
    let u : ℝ → ℝ → ℝ := fun x s ↦ a₀ * s + C₁ * (x - x₀)
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ a₀
    IsIdealizedCrossDiffusionSol u v Set.univ ∧
      (∀ x s, 0 < s → u x s = s * f ((x - x₀) / s) ∧ v x s = g ((x - x₀) / s)) ∧
      u x₀ t = t * a₀ ∧
      u x₀ t ≠ a₀ ∧
      v x₀ t = a₀ ∧
      HasDerivAt (fun x ↦ g ((x - x₀) / t)) (0 / t) x₀ := by
  intro f g u v
  have hsol : IsIdealizedCrossDiffusionSol u v Set.univ :=
    isIdealizedCrossDiffusionSol_linear_const a₀ C₁ x₀
  have hsim : ∀ x s, 0 < s → u x s = s * f ((x - x₀) / s) ∧ v x s = g ((x - x₀) / s) := by
    intro x s hs
    refine ⟨?_, rfl⟩
    dsimp [u, f]
    field_simp [hs.ne']
  have hcen := similarity_centerline_values f x₀ ht
    ((hasDerivAt_const (0 : ℝ) a₀).congr_deriv (by ring : (0 : ℝ) = -0))
  have hf0 : f 0 ≠ 0 := by
    dsimp [f]
    linarith
  have hneq := erratum_centerline_u_counterexample hf0 x₀ ht₁
  have hus : u x₀ t = t * f ((x₀ - x₀) / t) := (hsim x₀ t ht).1
  refine ⟨hsol, hsim, ?_, ?_, ?_, ?_⟩
  · rw [hus, hcen.1]
    simp [f]
  · rw [hus]
    dsimp [f]
    simpa [f] using hneq
  · rfl
  · simpa only [neg_zero] using hcen.2.2.2.1

end CenterlineErratum

end Papers.arxiv_2606_15228
