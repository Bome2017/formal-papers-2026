module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aamir Mahmood, "Average Finite-Blocklength
Packet Error Rate over Nakagami-$m$ Fading via a Logistic--Lerch Approximation", arXiv:2608.21564
(v1), https://arxiv.org/abs/2608.21564v1. Original paper copyright (c) 2026 Aamir Mahmood, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2608_21564/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LerchTranscendent
public import Papers.arxiv_2608_21564.ClosedForm
public import Papers.arxiv_2608_21564.NormingConstants
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# QoS-Aware Rate Selection via Effective Capacity and Lerch Stationarity

This module formalizes Section V (`sec:opt`, Eqs. (10)--(11)) of Aamir Mahmood, *"Average
Finite-Blocklength Packet Error Rate over Nakagami-$m$ Fading via a Logistic--Lerch
Approximation"*, `arXiv:2608.21564v1`, under standard Lean axioms:

## Main declarations

* `Papers.arxiv_2608_21564.effectiveCapacity`,
  `Papers.arxiv_2608_21564.effectiveCapacity_def`: cross-layer effective capacity
  $R_E(\theta, N, R, \epsilon) = -\frac{1}{N\theta}\ln\bigl(\epsilon + (1 - \epsilon)
  e^{-\theta N R}\bigr)$ under a fixed-rate on--off packet-delivery service model.
* `Papers.arxiv_2608_21564.effectiveCapacityLogistic`,
  `Papers.arxiv_2608_21564.effectiveCapacityLogistic_def`: effective capacity composed directly
  with the single-term closed-form logistic--Lerch average PER
  `avgPerLogisticClosed m γBar (logisticLoc R) (logisticScale R N)`.
* `Papers.arxiv_2608_21564.effectiveCapacity_zero_err`,
  `Papers.arxiv_2608_21564.effectiveCapacity_one_err`,
  `Papers.arxiv_2608_21564.effectiveCapacity_nonneg`,
  `Papers.arxiv_2608_21564.effectiveCapacity_pos`,
  `Papers.arxiv_2608_21564.effectiveCapacity_le_rate`,
  `Papers.arxiv_2608_21564.effectiveCapacity_lt_rate`,
  `Papers.arxiv_2608_21564.effectiveCapacityLogistic_pos`,
  `Papers.arxiv_2608_21564.effectiveCapacityLogistic_lt_rate`: boundary evaluations and strict
  $(0, R)$ bounds for non-degenerate error probabilities.
* `Papers.arxiv_2608_21564.tendsto_effectiveCapacityLogistic_atTop_snr`,
  `Papers.arxiv_2608_21564.tendsto_avgPerNA_atTop_snr`,
  `Papers.arxiv_2608_21564.tendsto_effectiveCapacityNA_atTop_snr`,
  `Papers.arxiv_2608_21564.tendsto_avgPerNA_nhdsGT_zero_snr`,
  `Papers.arxiv_2608_21564.tendsto_effectiveCapacityNA_nhdsGT_zero_snr`,
  `Papers.arxiv_2608_21564.tendsto_effectiveCapacityLogistic_nhdsGT_zero_snr`,
  `Papers.arxiv_2608_21564.zero_lt_effectiveCapacityLogistic_limit_nhdsGT_zero`,
  `Papers.arxiv_2608_21564.erratum_effectiveCapacityLogistic_nhdsGT_zero_pos`,
  `Papers.arxiv_2608_21564.tendsto_effectiveCapacityLogistic_zero_snr_limit_atTop_blocklength`:
  high-SNR and low-SNR limits for both the normal-approximation and logistic--Lerch effective
  capacities, together with the exact positive residual low-SNR limit of the logistic surrogate at
  finite blocklength and its vanishing as $N \to \infty$.
* `Papers.arxiv_2608_21564.dAvgPerLogisticClosed`,
  `Papers.arxiv_2608_21564.hasDerivAt_avgPerLogisticClosed_rate`: closed-form rate derivative
  $\partial\epsilon/\partial R$ expressed as a linear combination of Lerch transcendents of orders
  $m - 1$, $m$, and $m + 1$.
* `Papers.arxiv_2608_21564.hasDerivAt_effectiveCapacity`,
  `Papers.arxiv_2608_21564.deriv_effectiveCapacity_eq_zero_iff`,
  `Papers.arxiv_2608_21564.stationary_of_isLocalMax_effectiveCapacity`,
  `Papers.arxiv_2608_21564.stationary_of_isLocalMax_effectiveCapacityLogistic`: differentiation
  of $R_E$ and the closed-form stationarity condition
  $\frac{\partial\epsilon}{\partial R}(1 - e^{-\theta N R}) = \theta N (1 - \epsilon)
  e^{-\theta N R}$ satisfied at every interior local maximum $R^\star$.
* `Papers.arxiv_2608_21564.witness_effectiveCapacityLogistic_fig2a`,
  `Papers.arxiv_2608_21564.exists_stationary_localMax_effectiveCapacityLogistic_fig2a`:
  intended-domain operating-point and interior local-maximum non-vacuity witnesses at
  $m = 2$, $N = 128$, $\bar\gamma = 10$ ($10\,\mathrm{dB}$), $\theta = 1/10$.

## Source correspondence

* Section V (`sec:opt`, Eq. (10)): `effectiveCapacity`, `effectiveCapacityLogistic`, boundary and
  $(0, R)$ bounds, and high- and low-SNR limits.
* Section V (`sec:opt`, Eq. (11)): `dAvgPerLogisticClosed`,
  `hasDerivAt_avgPerLogisticClosed_rate`, `hasDerivAt_effectiveCapacity`,
  `deriv_effectiveCapacity_eq_zero_iff`, `stationary_of_isLocalMax_effectiveCapacity`,
  `stationary_of_isLocalMax_effectiveCapacityLogistic`.
* Section V (`sec:opt`, Fig. 2a operating point):
  `witness_effectiveCapacityLogistic_fig2a`,
  `exists_stationary_localMax_effectiveCapacityLogistic_fig2a`.

## Formalization Notes

* Section V, `main.tex` line 136 (`arXiv:2608.21564v1`): after Eq. (10), the text remarks that
  $R_E(\theta, N, R)$ with $\epsilon = \bar P_e(\bar\gamma; N, R, m)$ satisfies $R_E \to 0$ as
  $\bar\gamma \to 0$ and $R_E \to R$ as $\bar\gamma \to \infty$. For the normal-approximation
  average PER $\epsilon = \bar P_e^{\mathrm{NA}}(\bar\gamma)$, both limits hold literally
  (`tendsto_effectiveCapacityNA_nhdsGT_zero_snr` and `tendsto_effectiveCapacityNA_atTop_snr`).
  When $\epsilon$ is evaluated via the closed-form logistic surrogate~\eqref{eq:main} at fixed
  finite blocklength $N > 0$ and rate $R > 0$, the high-SNR limit $R_E \to R$ holds literally
  (`tendsto_effectiveCapacityLogistic_atTop_snr`), whereas as $\bar\gamma \to 0^+$ the logistic
  surrogate tends to $\acute P_e^{\mathrm{log}}(0) = (1 + e^{-a/b})^{-1} < 1$ because the logistic
  distribution assigns positive tail mass to $(-\infty, 0)$, so $R_E$ converges to the strictly
  positive residual value $R_E(\theta, N, R, (1 + e^{-a/b})^{-1}) > 0$
  (`tendsto_effectiveCapacityLogistic_nhdsGT_zero_snr`,
  `zero_lt_effectiveCapacityLogistic_limit_nhdsGT_zero`, and concrete counterexample
  `erratum_effectiveCapacityLogistic_nhdsGT_zero_pos` at $m = 1, \theta = 1, N = 128, R = 1$).
  This residual floor vanishes in the large-blocklength limit $N \to \infty$
  (`tendsto_effectiveCapacityLogistic_zero_snr_limit_atTop_blocklength`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2608_21564

/-! ### Internal helper lemmas -/

private lemma effectiveCapacityArg_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (θ N R : ℝ) :
    0 < ε + (1 - ε) * Real.exp (-(θ * N * R)) := by
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · simp [Real.exp_pos]
  · have hnonneg : 0 ≤ (1 - ε) * Real.exp (-(θ * N * R)) :=
      mul_nonneg (sub_nonneg.mpr hε1) (Real.exp_pos _).le
    linarith

private lemma measurable_condPerNA_aux (N R : ℝ) : Measurable (condPerNA N R) := by
  have hcap : Measurable awgnCapacity := by
    rw [show awgnCapacity = fun γ : ℝ ↦ Real.log (1 + γ) / Real.log 2 from
      funext awgnCapacity_def]
    exact (Real.measurable_log.comp (measurable_const.add measurable_id)).div_const _
  have hdisp : Measurable awgnDispersion := by
    rw [show awgnDispersion =
        fun γ : ℝ ↦ (1 - (1 + γ)⁻¹ ^ 2) * (Real.logb 2 (Real.exp 1)) ^ 2 from
      funext awgnDispersion_def]
    exact (measurable_const.sub ((measurable_const.add measurable_id).inv.pow_const 2)).mul_const _
  have hpos : Measurable fun γ : ℝ ↦
      ProbabilityTheory.gaussianQ ((awgnCapacity γ - R) / √(awgnDispersion γ / N)) :=
    ProbabilityTheory.continuous_gaussianQ.measurable.comp
      ((hcap.sub_const R).div (Real.continuous_sqrt.measurable.comp (hdisp.div_const N)))
  rw [show condPerNA N R = fun γ : ℝ ↦
      if γ ≤ 0 then (if 0 < R then 1 else if R < 0 then 0 else 1 / 2)
      else ProbabilityTheory.gaussianQ ((awgnCapacity γ - R) / √(awgnDispersion γ / N)) from
    funext (condPerNA_def N R)]
  exact Measurable.ite measurableSet_Iic measurable_const hpos

private lemma measurable_nakagamiSnrPDF_aux (m γBar : ℝ) :
    Measurable (nakagamiSnrPDF m γBar) := by
  rw [show nakagamiSnrPDF m γBar = ProbabilityTheory.gammaPDFReal m (m / γBar) from
    funext (nakagamiSnrPDF_def m γBar)]
  exact ProbabilityTheory.measurable_gammaPDFReal m (m / γBar)

/-! ### Effective capacity objective and fundamental bounds -/

/-- Cross-layer effective capacity under an on--off service model with statistical QoS exponent
`θ`, blocklength `N`, rate `R`, and packet error probability `ε`:
`-(N * θ)⁻¹ * ln(ε + (1 - ε) * exp(-(θ * N * R)))`. -/
def effectiveCapacity (θ N R ε : ℝ) : ℝ :=
  -(N * θ)⁻¹ * Real.log (ε + (1 - ε) * Real.exp (-(θ * N * R)))

/-- Unfolding lemma for `effectiveCapacity`. -/
theorem effectiveCapacity_def (θ N R ε : ℝ) :
    effectiveCapacity θ N R ε =
      -(N * θ)⁻¹ * Real.log (ε + (1 - ε) * Real.exp (-(θ * N * R))) := by
  rfl

private lemma continuousAt_effectiveCapacity_err {ε₀ : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1)
    (θ N R : ℝ) :
    ContinuousAt (fun ε : ℝ ↦ effectiveCapacity θ N R ε) ε₀ := by
  rw [show (fun ε : ℝ ↦ effectiveCapacity θ N R ε) =
      fun ε : ℝ ↦ -(N * θ)⁻¹ * Real.log (ε + (1 - ε) * Real.exp (-(θ * N * R))) from
    funext (effectiveCapacity_def θ N R)]
  have hpos : ε₀ + (1 - ε₀) * Real.exp (-(θ * N * R)) ≠ 0 :=
    (effectiveCapacityArg_pos hε0 hε1 θ N R).ne'
  have hinner : ContinuousAt (fun ε : ℝ ↦ ε + (1 - ε) * Real.exp (-(θ * N * R))) ε₀ := by
    fun_prop
  exact continuousAt_const.mul (hinner.log hpos)

/-- Effective capacity composed with the closed-form logistic--Lerch average PER over Nakagami-`m`
block fading. -/
def effectiveCapacityLogistic (m γBar θ N R : ℝ) : ℝ :=
  effectiveCapacity θ N R (avgPerLogisticClosed m γBar (logisticLoc R) (logisticScale R N))

/-- Unfolding lemma for `effectiveCapacityLogistic`. -/
theorem effectiveCapacityLogistic_def (m γBar θ N R : ℝ) :
    effectiveCapacityLogistic m γBar θ N R =
      effectiveCapacity θ N R
        (avgPerLogisticClosed m γBar (logisticLoc R) (logisticScale R N)) := by
  rfl

/-- At zero packet error probability `ε = 0`, the effective capacity equals the transmission rate
`R` whenever `0 < θ` and `0 < N`. -/
theorem effectiveCapacity_zero_err {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (R : ℝ) :
    effectiveCapacity θ N R 0 = R := by
  rw [effectiveCapacity_def]
  simp only [zero_add, sub_zero, one_mul, Real.log_exp]
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hN_ne : N ≠ 0 := hN.ne'
  field_simp

/-- At unit packet error probability `ε = 1`, the effective capacity vanishes identically. -/
@[simp]
theorem effectiveCapacity_one_err (θ N R : ℝ) :
    effectiveCapacity θ N R 1 = 0 := by
  simp [effectiveCapacity_def]

/-- `effectiveCapacity θ N R ε` is nonnegative whenever `0 < θ`, `0 < N`, `0 ≤ R`, and
`0 ≤ ε ≤ 1`. -/
theorem effectiveCapacity_nonneg {θ N R ε : ℝ}
    (hθ : 0 < θ) (hN : 0 < N) (hR : 0 ≤ R) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ effectiveCapacity θ N R ε := by
  rw [effectiveCapacity_def]
  have hu_pos : 0 < ε + (1 - ε) * Real.exp (-(θ * N * R)) :=
    effectiveCapacityArg_pos hε0 hε1 θ N R
  have hexp_le : Real.exp (-(θ * N * R)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hθ.le hN.le) hR))
  have hu_le : ε + (1 - ε) * Real.exp (-(θ * N * R)) ≤ 1 := by
    have h1 : 0 ≤ (1 - ε) * (1 - Real.exp (-(θ * N * R))) :=
      mul_nonneg (sub_nonneg.mpr hε1) (sub_nonneg.mpr hexp_le)
    linarith
  have hlog : Real.log (ε + (1 - ε) * Real.exp (-(θ * N * R))) ≤ 0 :=
    Real.log_nonpos hu_pos.le hu_le
  have hinv_pos : 0 < (N * θ)⁻¹ := inv_pos.mpr (mul_pos hN hθ)
  nlinarith

/-- `effectiveCapacity θ N R ε` is strictly positive whenever `0 < θ`, `0 < N`, `0 < R`,
`0 ≤ ε`, and `ε < 1`. -/
theorem effectiveCapacity_pos {θ N R ε : ℝ}
    (hθ : 0 < θ) (hN : 0 < N) (hR : 0 < R) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < effectiveCapacity θ N R ε := by
  rw [effectiveCapacity_def]
  have hu_pos : 0 < ε + (1 - ε) * Real.exp (-(θ * N * R)) :=
    effectiveCapacityArg_pos hε0 hε1.le θ N R
  have hexp_lt : Real.exp (-(θ * N * R)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (mul_pos hθ hN) hR))
  have hu_lt : ε + (1 - ε) * Real.exp (-(θ * N * R)) < 1 := by
    have h1 : 0 < (1 - ε) * (1 - Real.exp (-(θ * N * R))) :=
      mul_pos (sub_pos.mpr hε1) (sub_pos.mpr hexp_lt)
    linarith
  have hlog : Real.log (ε + (1 - ε) * Real.exp (-(θ * N * R))) < 0 :=
    Real.log_neg hu_pos hu_lt
  have hinv_pos : 0 < (N * θ)⁻¹ := inv_pos.mpr (mul_pos hN hθ)
  nlinarith

/-- `effectiveCapacity θ N R ε` never exceeds the nominal transmission rate `R` when `0 < θ`,
`0 < N`, `0 ≤ R`, and `0 ≤ ε`. -/
theorem effectiveCapacity_le_rate {θ N R ε : ℝ}
    (hθ : 0 < θ) (hN : 0 < N) (hR : 0 ≤ R) (hε0 : 0 ≤ ε) :
    effectiveCapacity θ N R ε ≤ R := by
  rw [effectiveCapacity_def]
  set e : ℝ := Real.exp (-(θ * N * R))
  have he_pos : 0 < e := Real.exp_pos _
  have he_le : e ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hθ.le hN.le) hR))
  have hu_ge : e ≤ ε + (1 - ε) * e := by
    have h1 : 0 ≤ ε * (1 - e) := mul_nonneg hε0 (sub_nonneg.mpr he_le)
    linarith
  have hlog_ge : -(θ * N * R) ≤ Real.log (ε + (1 - ε) * e) := by
    simpa [e, Real.log_exp] using Real.log_le_log he_pos hu_ge
  have hNθ : 0 < N * θ := mul_pos hN hθ
  rw [neg_mul, neg_le_iff_add_nonneg]
  calc
    0 ≤ (N * θ)⁻¹ * (Real.log (ε + (1 - ε) * e) + θ * N * R) :=
      mul_nonneg (inv_pos.mpr hNθ).le (by linarith)
    _ = R + (N * θ)⁻¹ * Real.log (ε + (1 - ε) * e) := by
      have hθ_ne : θ ≠ 0 := hθ.ne'
      have hN_ne : N ≠ 0 := hN.ne'
      field_simp
      ring

/-- `effectiveCapacity θ N R ε` is strictly less than the transmission rate `R` whenever `0 < θ`,
`0 < N`, `0 < R`, and `0 < ε`. -/
theorem effectiveCapacity_lt_rate {θ N R ε : ℝ}
    (hθ : 0 < θ) (hN : 0 < N) (hR : 0 < R) (hε0 : 0 < ε) :
    effectiveCapacity θ N R ε < R := by
  rw [effectiveCapacity_def]
  set e : ℝ := Real.exp (-(θ * N * R))
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt : e < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (mul_pos hθ hN) hR))
  have hu_gt : e < ε + (1 - ε) * e := by
    have h1 : 0 < ε * (1 - e) := mul_pos hε0 (sub_pos.mpr he_lt)
    linarith
  have hlog_gt : -(θ * N * R) < Real.log (ε + (1 - ε) * e) := by
    simpa [e, Real.log_exp] using Real.log_lt_log he_pos hu_gt
  have hNθ : 0 < N * θ := mul_pos hN hθ
  rw [neg_mul, neg_lt_iff_pos_add]
  calc
    0 < (N * θ)⁻¹ * (Real.log (ε + (1 - ε) * e) + θ * N * R) :=
      mul_pos (inv_pos.mpr hNθ) (by linarith)
    _ = R + (N * θ)⁻¹ * Real.log (ε + (1 - ε) * e) := by
      have hθ_ne : θ ≠ 0 := hθ.ne'
      have hN_ne : N ≠ 0 := hN.ne'
      field_simp
      ring

/-- The closed-form logistic--Lerch effective capacity `effectiveCapacityLogistic m γBar θ N R` is
strictly positive for all `0 < m`, `0 < γBar`, `0 < θ`, `0 < N`, and `0 < R`. -/
theorem effectiveCapacityLogistic_pos {m γBar θ N R : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hθ : 0 < θ) (hN : 0 < N) (hR : 0 < R) :
    0 < effectiveCapacityLogistic m γBar θ N R := by
  rw [effectiveCapacityLogistic_def]
  have hb : 0 < logisticScale R N := logisticScale_pos hR hN
  exact effectiveCapacity_pos hθ hN hR
    (avgPerLogisticClosed_pos hm hγBar hb (logisticLoc R)).le
    (avgPerLogisticClosed_lt_one hm hγBar hb (logisticLoc R))

/-- The closed-form logistic--Lerch effective capacity `effectiveCapacityLogistic m γBar θ N R` is
strictly bounded above by the transmission rate `R` for all `0 < m`, `0 < γBar`, `0 < θ`,
`0 < N`, and `0 < R`. -/
theorem effectiveCapacityLogistic_lt_rate {m γBar θ N R : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hθ : 0 < θ) (hN : 0 < N) (hR : 0 < R) :
    effectiveCapacityLogistic m γBar θ N R < R := by
  rw [effectiveCapacityLogistic_def]
  have hb : 0 < logisticScale R N := logisticScale_pos hR hN
  exact effectiveCapacity_lt_rate hθ hN hR
    (avgPerLogisticClosed_pos hm hγBar hb (logisticLoc R))

/-! ### High-SNR and low-SNR asymptotic limits -/

/-- High-SNR asymptotic limit for the logistic--Lerch effective capacity: for fixed `0 < m`,
`0 < θ`, `0 < N`, and `0 < R`, `effectiveCapacityLogistic m γBar θ N R → R` as `γBar → +∞`. -/
theorem tendsto_effectiveCapacityLogistic_atTop_snr {m θ N R : ℝ}
    (hm : 0 < m) (hθ : 0 < θ) (hN : 0 < N) (hR : 0 < R) :
    Tendsto (fun γBar : ℝ ↦ effectiveCapacityLogistic m γBar θ N R) atTop (𝓝 R) := by
  have hb : 0 < logisticScale R N := logisticScale_pos hR hN
  have hper := tendsto_avgPerLogisticClosed_atTop_snr hm hb (logisticLoc R)
  have hcont := continuousAt_effectiveCapacity_err le_rfl zero_le_one θ N R
  have hcomp := hcont.tendsto.comp hper
  rw [effectiveCapacity_zero_err hθ hN R] at hcomp
  exact hcomp.congr fun γBar ↦ (effectiveCapacityLogistic_def m γBar θ N R).symm

/-- High-SNR asymptotic limit for the normal-approximation Nakagami-`m` average PER: for `0 < m`
and `0 < N`, `avgPer (condPerNA N R) m γBar → 0` as `γBar → +∞`. -/
theorem tendsto_avgPerNA_atTop_snr {m N : ℝ} (hm : 0 < m) (hN : 0 < N) (R : ℝ) :
    Tendsto (fun γBar : ℝ ↦ avgPer (condPerNA N R) m γBar) atTop (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun γBar u ↦ condPerNA N R (γBar * u) * nakagamiSnrPDF m 1 u
  have hmeas_na : Measurable (condPerNA N R) := measurable_condPerNA_aux N R
  have hF_meas : ∀ᶠ γBar in atTop,
      AEStronglyMeasurable (F γBar) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Filter.Eventually.of_forall fun γBar ↦ ?_
    have hcomp : Measurable fun u : ℝ ↦ condPerNA N R (γBar * u) :=
      hmeas_na.comp (measurable_const.mul measurable_id)
    exact (hcomp.mul (measurable_nakagamiSnrPDF_aux m 1)).aestronglyMeasurable
  have h_bound : ∀ᶠ γBar in atTop,
      ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖F γBar u‖ ≤ nakagamiSnrPDF m 1 u := by
    refine Filter.Eventually.of_forall fun γBar ↦ ae_of_all _ fun u ↦ ?_
    have hpdf := nakagamiSnrPDF_nonneg hm one_pos u
    rw [Real.norm_of_nonneg (mul_nonneg (condPerNA_nonneg N R (γBar * u)) hpdf)]
    exact mul_le_of_le_one_left hpdf (condPerNA_le_one N R (γBar * u))
  have hbound_int : Integrable (nakagamiSnrPDF m 1) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_nakagamiSnrPDF hm one_pos).integrableOn
  have h_lim : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun γBar : ℝ ↦ F γBar u) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hna : Tendsto (fun γBar : ℝ ↦ condPerNA N R (γBar * u)) atTop (𝓝 0) :=
      (tendsto_condPerNA_atTop hN R).comp (tendsto_id.atTop_mul_const hu0)
    simpa [F] using hna.mul_const (nakagamiSnrPDF m 1 u)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (nakagamiSnrPDF m 1) hF_meas h_bound hbound_int h_lim
  have hcongr : (fun γBar : ℝ ↦ ∫ u in Ioi (0 : ℝ), F γBar u) =ᶠ[atTop]
      fun γBar : ℝ ↦ avgPer (condPerNA N R) m γBar := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγBar
    dsimp only [F]
    rw [← avgPer_def, ← avgPer_eq_avgPer_unit_snr hm hγBar hmeas_na]
  exact (hdom.congr' hcongr).trans (by simp)

/-- High-SNR asymptotic limit for the normal-approximation effective capacity: for `0 < m`,
`0 < θ`, `0 < N`, and any `R : ℝ`, `effectiveCapacity θ N R (avgPer (condPerNA N R) m γBar) → R`
as `γBar → +∞`. -/
theorem tendsto_effectiveCapacityNA_atTop_snr {m θ N : ℝ}
    (hm : 0 < m) (hθ : 0 < θ) (hN : 0 < N) (R : ℝ) :
    Tendsto (fun γBar : ℝ ↦ effectiveCapacity θ N R (avgPer (condPerNA N R) m γBar))
      atTop (𝓝 R) := by
  have hper := tendsto_avgPerNA_atTop_snr hm hN R
  have hcont := continuousAt_effectiveCapacity_err le_rfl zero_le_one θ N R
  have hcomp := hcont.tendsto.comp hper
  rwa [effectiveCapacity_zero_err hθ hN R] at hcomp

/-- Low-SNR asymptotic limit for the normal-approximation Nakagami-`m` average PER: for `0 < m`,
`0 < N`, and `0 < R`, `avgPer (condPerNA N R) m γBar → 1` as `γBar → 0⁺`. -/
theorem tendsto_avgPerNA_nhdsGT_zero_snr {m N R : ℝ} (hm : 0 < m) (hN : 0 < N) (hR : 0 < R) :
    Tendsto (fun γBar : ℝ ↦ avgPer (condPerNA N R) m γBar) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let F : ℝ → ℝ → ℝ := fun γBar u ↦ condPerNA N R (γBar * u) * nakagamiSnrPDF m 1 u
  have hmeas_na : Measurable (condPerNA N R) := measurable_condPerNA_aux N R
  have hF_meas : ∀ᶠ γBar in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F γBar) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Filter.Eventually.of_forall fun γBar ↦ ?_
    have hcomp : Measurable fun u : ℝ ↦ condPerNA N R (γBar * u) :=
      hmeas_na.comp (measurable_const.mul measurable_id)
    exact (hcomp.mul (measurable_nakagamiSnrPDF_aux m 1)).aestronglyMeasurable
  have h_bound : ∀ᶠ γBar in 𝓝[>] (0 : ℝ),
      ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖F γBar u‖ ≤ nakagamiSnrPDF m 1 u := by
    refine Filter.Eventually.of_forall fun γBar ↦ ae_of_all _ fun u ↦ ?_
    have hpdf := nakagamiSnrPDF_nonneg hm one_pos u
    rw [Real.norm_of_nonneg (mul_nonneg (condPerNA_nonneg N R (γBar * u)) hpdf)]
    exact mul_le_of_le_one_left hpdf (condPerNA_le_one N R (γBar * u))
  have hbound_int : Integrable (nakagamiSnrPDF m 1) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_nakagamiSnrPDF hm one_pos).integrableOn
  have h_lim : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun γBar : ℝ ↦ F γBar u) (𝓝[>] (0 : ℝ)) (𝓝 (nakagamiSnrPDF m 1 u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hprod0 : Tendsto (fun γBar : ℝ ↦ γBar * u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous fun γBar : ℝ ↦ γBar * u := continuous_id.mul continuous_const
      simpa using hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ)) |>.tendsto
    have hprod_gt : Tendsto (fun γBar : ℝ ↦ γBar * u) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hprod0 ?_
      filter_upwards [self_mem_nhdsWithin] with γBar hγBar
      exact mul_pos (mem_Ioi.mp hγBar) hu0
    have hna : Tendsto (fun γBar : ℝ ↦ condPerNA N R (γBar * u)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      (tendsto_condPerNA_nhdsGT_zero hN hR).comp hprod_gt
    simpa [F] using hna.mul_const (nakagamiSnrPDF m 1 u)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (nakagamiSnrPDF m 1) hF_meas h_bound hbound_int h_lim
  have hcongr : (fun γBar : ℝ ↦ ∫ u in Ioi (0 : ℝ), F γBar u) =ᶠ[𝓝[>] (0 : ℝ)]
      fun γBar : ℝ ↦ avgPer (condPerNA N R) m γBar := by
    filter_upwards [self_mem_nhdsWithin] with γBar hγBar
    have hγBar0 : 0 < γBar := mem_Ioi.mp hγBar
    dsimp only [F]
    rw [← avgPer_def, ← avgPer_eq_avgPer_unit_snr hm hγBar0 hmeas_na]
  exact (hdom.congr' hcongr).trans (by rw [integral_Ioi_nakagamiSnrPDF hm one_pos])

/-- Low-SNR asymptotic limit for the normal-approximation effective capacity: for `0 < m`,
`0 < N`, `0 < R`, and any `θ : ℝ`,
`effectiveCapacity θ N R (avgPer (condPerNA N R) m γBar) → 0` as `γBar → 0⁺`. -/
theorem tendsto_effectiveCapacityNA_nhdsGT_zero_snr {m N R : ℝ}
    (hm : 0 < m) (hN : 0 < N) (hR : 0 < R) (θ : ℝ) :
    Tendsto (fun γBar : ℝ ↦ effectiveCapacity θ N R (avgPer (condPerNA N R) m γBar))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hper := tendsto_avgPerNA_nhdsGT_zero_snr hm hN hR
  have hcont := continuousAt_effectiveCapacity_err zero_le_one le_rfl θ N R
  have hcomp := hcont.tendsto.comp hper
  rwa [effectiveCapacity_one_err θ N R] at hcomp

/-- Low-SNR asymptotic limit for the logistic--Lerch effective capacity at fixed finite
blocklength `N > 0` and rate `R > 0`: for any `θ : ℝ`, as `γBar → 0⁺`,
`effectiveCapacityLogistic m γBar θ N R` converges to
`effectiveCapacity θ N R (condPerLogistic (logisticLoc R) (logisticScale R N) 0)`. -/
theorem tendsto_effectiveCapacityLogistic_nhdsGT_zero_snr {m N R : ℝ}
    (hm : 0 < m) (hN : 0 < N) (hR : 0 < R) (θ : ℝ) :
    Tendsto (fun γBar : ℝ ↦ effectiveCapacityLogistic m γBar θ N R) (𝓝[>] (0 : ℝ))
      (𝓝 (effectiveCapacity θ N R
        (condPerLogistic (logisticLoc R) (logisticScale R N) 0))) := by
  have hb : 0 < logisticScale R N := logisticScale_pos hR hN
  have hper := tendsto_avgPerLogisticClosed_nhdsGT_zero_snr hm hb (logisticLoc R)
  have hcont := continuousAt_effectiveCapacity_err
    (condPerLogistic_pos (logisticLoc R) (logisticScale R N) 0).le
    (condPerLogistic_lt_one (logisticLoc R) (logisticScale R N) 0).le θ N R
  exact (hcont.tendsto.comp hper).congr fun γBar ↦
    (effectiveCapacityLogistic_def m γBar θ N R).symm

/-- For every `0 < θ`, `0 < N`, and `0 < R`, the low-SNR (`γBar → 0⁺`) limit of the
logistic--Lerch effective capacity at finite blocklength is strictly positive because
`condPerLogistic (logisticLoc R) (logisticScale R N) 0 < 1`. -/
theorem zero_lt_effectiveCapacityLogistic_limit_nhdsGT_zero {θ N R : ℝ}
    (hθ : 0 < θ) (hN : 0 < N) (hR : 0 < R) :
    0 < effectiveCapacity θ N R
      (condPerLogistic (logisticLoc R) (logisticScale R N) 0) :=
  effectiveCapacity_pos hθ hN hR
    (condPerLogistic_pos (logisticLoc R) (logisticScale R N) 0).le
    (condPerLogistic_lt_one (logisticLoc R) (logisticScale R N) 0)

/-- Concrete witness at `m = 1`, `θ = 1`, `N = 128`, `R = 1` showing that as `γBar → 0⁺`,
`effectiveCapacityLogistic 1 γBar 1 128 1` converges to a strictly positive residual value and
therefore does not converge to `0` at finite blocklength. -/
theorem erratum_effectiveCapacityLogistic_nhdsGT_zero_pos :
    0 < effectiveCapacity 1 128 1
        (condPerLogistic (logisticLoc 1) (logisticScale 1 128) 0) ∧
      Tendsto (fun γBar : ℝ ↦ effectiveCapacityLogistic 1 γBar 1 128 1)
        (𝓝[>] (0 : ℝ))
        (𝓝 (effectiveCapacity 1 128 1
          (condPerLogistic (logisticLoc 1) (logisticScale 1 128) 0))) ∧
      ¬ Tendsto (fun γBar : ℝ ↦ effectiveCapacityLogistic 1 γBar 1 128 1)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpos : 0 < effectiveCapacity 1 128 1
      (condPerLogistic (logisticLoc 1) (logisticScale 1 128) 0) :=
    zero_lt_effectiveCapacityLogistic_limit_nhdsGT_zero
      (by norm_num) (by norm_num) (by norm_num)
  have ht := tendsto_effectiveCapacityLogistic_nhdsGT_zero_snr
    (m := 1) (N := 128) (R := 1) (by norm_num) (by norm_num) (by norm_num) 1
  refine ⟨hpos, ht, fun ht0 ↦ ?_⟩
  exact hpos.ne' (tendsto_nhds_unique ht ht0)

/-- As the blocklength `N → +∞`, the finite-blocklength zero-SNR residual floor
`effectiveCapacity θ N R (condPerLogistic (logisticLoc R) (logisticScale R N) 0)` converges to
`0` for all `0 < θ` and `0 < R`. -/
theorem tendsto_effectiveCapacityLogistic_zero_snr_limit_atTop_blocklength {θ R : ℝ}
    (hθ : 0 < θ) (hR : 0 < R) :
    Tendsto
      (fun N : ℝ ↦
        effectiveCapacity θ N R (condPerLogistic (logisticLoc R) (logisticScale R N) 0))
      atTop (𝓝 0) := by
  have ha : 0 < logisticLoc R := logisticLoc_pos hR
  have hdom : Tendsto (fun N : ℝ ↦ (Real.log 2 / θ) * N⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (Real.log 2 / θ)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    exact (zero_lt_effectiveCapacityLogistic_limit_nhdsGT_zero hθ hN hR).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    set ε : ℝ := condPerLogistic (logisticLoc R) (logisticScale R N) 0
    have hb : 0 < logisticScale R N := logisticScale_pos hR hN
    have hε_gt_half : (1 / 2 : ℝ) < ε := by
      dsimp only [ε]
      rw [condPerLogistic_def, one_div]
      have hexp_lt : Real.exp ((0 - logisticLoc R) / logisticScale R N) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hb)
      exact inv_strictAnti₀ (by positivity) (by linarith)
    have hε_lt_one : ε < 1 := condPerLogistic_lt_one (logisticLoc R) (logisticScale R N) 0
    set u : ℝ := ε + (1 - ε) * Real.exp (-(θ * N * R))
    have hu_ge_half : (1 / 2 : ℝ) ≤ u := by
      have hnonneg : 0 ≤ (1 - ε) * Real.exp (-(θ * N * R)) :=
        mul_nonneg (sub_nonneg.mpr hε_lt_one.le) (Real.exp_pos _).le
      dsimp only [u]
      linarith
    have hlog_ge : -Real.log 2 ≤ Real.log u := by
      have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      rw [← hlog_half]
      exact Real.log_le_log (by norm_num) hu_ge_half
    have hinv_pos : 0 < (N * θ)⁻¹ := inv_pos.mpr (mul_pos hN hθ)
    rw [effectiveCapacity_def]
    calc
      -(N * θ)⁻¹ * Real.log u = (N * θ)⁻¹ * (-Real.log u) := by ring
      _ ≤ (N * θ)⁻¹ * Real.log 2 :=
          mul_le_mul_of_nonneg_left (by linarith) hinv_pos.le
      _ = (Real.log 2 / θ) * N⁻¹ := by
          have hθ_ne : θ ≠ 0 := hθ.ne'
          have hN_ne : N ≠ 0 := hN.ne'
          field_simp

/-! ### Closed-form rate derivative via Lerch transcendents -/

/-- Closed-form rate derivative of
`r ↦ avgPerLogisticClosed m γBar (logisticLoc r) (logisticScale r N)` expressed as a linear
combination of Lerch transcendents `Real.lerchPhi` of orders `m - 1`, `m`, and `m + 1`. -/
def dAvgPerLogisticClosed (m γBar N R : ℝ) : ℝ :=
  let s := m / γBar
  let a := logisticLoc R
  let b := logisticScale R N
  let a' := Real.log 2 * 2 ^ R
  let b' := Real.log 2 * 2 ^ (2 * R) / (2 ^ (2 * R) - 1) * b
  let c' := (a' * b - a * b') / b ^ 2
  let ζ := -Real.exp (a / b)
  let α := s * b + 1
  (s * b) ^ m * Real.exp (a / b) *
    (c' * Real.lerchPhi ζ (m - 1) α +
      (m * (b' / b) - s * b * c') * Real.lerchPhi ζ m α -
      m * s * b' * Real.lerchPhi ζ (m + 1) α)

/-- Unfolding lemma for `dAvgPerLogisticClosed`. -/
theorem dAvgPerLogisticClosed_def (m γBar N R : ℝ) :
    dAvgPerLogisticClosed m γBar N R =
      let s := m / γBar
      let a := logisticLoc R
      let b := logisticScale R N
      let a' := Real.log 2 * 2 ^ R
      let b' := Real.log 2 * 2 ^ (2 * R) / (2 ^ (2 * R) - 1) * b
      let c' := (a' * b - a * b') / b ^ 2
      let ζ := -Real.exp (a / b)
      let α := s * b + 1
      (s * b) ^ m * Real.exp (a / b) *
        (c' * Real.lerchPhi ζ (m - 1) α +
          (m * (b' / b) - s * b * c') * Real.lerchPhi ζ m α -
          m * s * b' * Real.lerchPhi ζ (m + 1) α) := by
  rfl

/-- For `0 < m`, `0 < γBar`, `0 < N`, and `0 < R`, the closed-form logistic--Lerch average PER
`r ↦ avgPerLogisticClosed m γBar (logisticLoc r) (logisticScale r N)` has derivative
`dAvgPerLogisticClosed m γBar N R` at `R`. -/
theorem hasDerivAt_avgPerLogisticClosed_rate {m γBar N R : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hN : 0 < N) (hR : 0 < R) :
    HasDerivAt
      (fun r : ℝ ↦ avgPerLogisticClosed m γBar (logisticLoc r) (logisticScale r N))
      (dAvgPerLogisticClosed m γBar N R) R := by
  set s : ℝ := m / γBar
  have hs : 0 < s := div_pos hm hγBar
  set a : ℝ := logisticLoc R
  set b : ℝ := logisticScale R N
  have hb : 0 < b := logisticScale_pos hR hN
  have hsb : 0 < s * b := mul_pos hs hb
  set a' : ℝ := Real.log 2 * 2 ^ R
  set b' : ℝ := Real.log 2 * 2 ^ (2 * R) / (2 ^ (2 * R) - 1) * b
  set c' : ℝ := (a' * b - a * b') / b ^ 2
  set ζ : ℝ := -Real.exp (a / b)
  set α : ℝ := s * b + 1
  have hα : 0 < α := by positivity
  have hζ : ζ < 1 := by
    dsimp only [ζ]
    linarith [Real.exp_pos (a / b)]
  have hζ0 : ζ ≠ 0 := neg_ne_zero.mpr (Real.exp_pos (a / b)).ne'
  have hda : HasDerivAt logisticLoc a' R := hasDerivAt_logisticLoc R
  have hdb : HasDerivAt (fun r : ℝ ↦ logisticScale r N) b' R := hasDerivAt_logisticScale hR hN
  have hdc : HasDerivAt (fun r : ℝ ↦ logisticLoc r / logisticScale r N) c' R :=
    hda.div hdb hb.ne'
  have hdexp : HasDerivAt (fun r : ℝ ↦ Real.exp (logisticLoc r / logisticScale r N))
      (Real.exp (a / b) * c') R :=
    hdc.exp
  have hdζ : HasDerivAt (fun r : ℝ ↦ -Real.exp (logisticLoc r / logisticScale r N))
      (-(Real.exp (a / b) * c')) R :=
    hdexp.neg
  have hdsb : HasDerivAt (fun r : ℝ ↦ s * logisticScale r N) (s * b') R :=
    hdb.const_mul s
  have hdα : HasDerivAt (fun r : ℝ ↦ s * logisticScale r N + 1) (s * b') R :=
    hdsb.add_const 1
  have hdpow : HasDerivAt (fun r : ℝ ↦ (s * logisticScale r N) ^ m)
      ((s * b') * m * (s * b) ^ (m - 1)) R :=
    hdsb.rpow_const (Or.inl hsb.ne')
  have hdpref : HasDerivAt
      (fun r : ℝ ↦ (s * logisticScale r N) ^ m * Real.exp (logisticLoc r / logisticScale r N))
      (((s * b') * m * (s * b) ^ (m - 1)) * Real.exp (a / b) +
        (s * b) ^ m * (Real.exp (a / b) * c')) R :=
    hdpow.mul hdexp
  have hdphi : HasDerivAt
      (fun r : ℝ ↦
        Real.lerchPhi (-Real.exp (logisticLoc r / logisticScale r N)) m
          (s * logisticScale r N + 1))
      (((Real.lerchPhi ζ (m - 1) α - α * Real.lerchPhi ζ m α) / ζ) *
          (-(Real.exp (a / b) * c')) -
        m * Real.lerchPhi ζ (m + 1) α * (s * b')) R :=
    Real.hasDerivAt_lerchPhi_comp hm hα hζ hζ0 hdζ hdα
  have hdprod := (hdpref.mul hdphi).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦
      avgPerLogisticClosed_def m γBar (logisticLoc r) (logisticScale r N))
  refine hdprod.congr_deriv ?_
  rw [dAvgPerLogisticClosed_def]
  change (((s * b') * m * (s * b) ^ (m - 1)) * Real.exp (a / b) +
        (s * b) ^ m * (Real.exp (a / b) * c')) * Real.lerchPhi ζ m α +
      (s * b) ^ m * Real.exp (a / b) *
        (((Real.lerchPhi ζ (m - 1) α - α * Real.lerchPhi ζ m α) / ζ) *
            (-(Real.exp (a / b) * c')) -
          m * Real.lerchPhi ζ (m + 1) α * (s * b')) =
    (s * b) ^ m * Real.exp (a / b) *
      (c' * Real.lerchPhi ζ (m - 1) α +
        (m * (b' / b) - s * b * c') * Real.lerchPhi ζ m α -
        m * s * b' * Real.lerchPhi ζ (m + 1) α)
  have hrpow : (s * b) ^ (m - 1) = (s * b) ^ m / (s * b) := Real.rpow_sub_one hsb.ne' m
  have hexp_ne : Real.exp (a / b) ≠ 0 := (Real.exp_pos (a / b)).ne'
  have hs_ne : s ≠ 0 := hs.ne'
  have hb_ne : b ≠ 0 := hb.ne'
  rw [hrpow]
  dsimp only [ζ, α]
  field_simp
  ring

/-! ### Rate-selection stationarity condition -/

/-- Rate derivative of `r ↦ effectiveCapacity θ N r (ε r)` for any differentiable error curve
`ε` with `0 < θ`, `0 < N`, and `0 ≤ ε R ≤ 1`. -/
theorem hasDerivAt_effectiveCapacity {θ N R ε' : ℝ} {ε : ℝ → ℝ}
    (hθ : 0 < θ) (hN : 0 < N) (hε0 : 0 ≤ ε R) (hε1 : ε R ≤ 1)
    (hdε : HasDerivAt ε ε' R) :
    HasDerivAt (fun r : ℝ ↦ effectiveCapacity θ N r (ε r))
      ((θ * N * (1 - ε R) * Real.exp (-(θ * N * R)) -
          ε' * (1 - Real.exp (-(θ * N * R)))) /
        (N * θ * (ε R + (1 - ε R) * Real.exp (-(θ * N * R)))))
      R := by
  have hu_pos : 0 < ε R + (1 - ε R) * Real.exp (-(θ * N * R)) :=
    effectiveCapacityArg_pos hε0 hε1 θ N R
  have hd_lin : HasDerivAt (fun r : ℝ ↦ -(θ * N * r)) (-(θ * N * 1)) R :=
    ((hasDerivAt_id R).const_mul (θ * N)).neg
  have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(θ * N * r)))
      (Real.exp (-(θ * N * R)) * (-(θ * N * 1))) R :=
    hd_lin.exp
  have hd_sub : HasDerivAt (fun r : ℝ ↦ 1 - ε r) (-ε') R := by
    simpa using hdε.const_sub 1
  have hd_u : HasDerivAt (fun r : ℝ ↦ ε r + (1 - ε r) * Real.exp (-(θ * N * r)))
      (ε' + ((-ε') * Real.exp (-(θ * N * R)) +
        (1 - ε R) * (Real.exp (-(θ * N * R)) * (-(θ * N * 1))))) R :=
    hdε.add (hd_sub.mul hd_exp)
  have hd_log := (hd_u.log hu_pos.ne').const_mul (-(N * θ)⁻¹)
  refine (hd_log.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ effectiveCapacity_def θ N r (ε r))).congr_deriv ?_
  have hu_ne : ε R + (1 - ε R) * Real.exp (-(θ * N * R)) ≠ 0 := hu_pos.ne'
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hN_ne : N ≠ 0 := hN.ne'
  field_simp
  ring

/-- Characterization of rate stationarity `deriv (fun r ↦ effectiveCapacity θ N r (ε r)) R = 0`:
marginal reliability loss balances marginal payload gain,
`ε' * (1 - exp(-(θ * N * R))) = θ * N * (1 - ε R) * exp(-(θ * N * R))`. -/
theorem deriv_effectiveCapacity_eq_zero_iff {θ N R ε' : ℝ} {ε : ℝ → ℝ}
    (hθ : 0 < θ) (hN : 0 < N) (hε0 : 0 ≤ ε R) (hε1 : ε R ≤ 1)
    (hdε : HasDerivAt ε ε' R) :
    deriv (fun r : ℝ ↦ effectiveCapacity θ N r (ε r)) R = 0 ↔
      ε' * (1 - Real.exp (-(θ * N * R))) =
        θ * N * (1 - ε R) * Real.exp (-(θ * N * R)) := by
  rw [(hasDerivAt_effectiveCapacity hθ hN hε0 hε1 hdε).deriv]
  have hden_pos : 0 < N * θ * (ε R + (1 - ε R) * Real.exp (-(θ * N * R))) :=
    mul_pos (mul_pos hN hθ) (effectiveCapacityArg_pos hε0 hε1 θ N R)
  rw [div_eq_zero_iff, or_iff_left hden_pos.ne', sub_eq_zero, eq_comm]

/-- First-order necessary optimality condition: if `r ↦ effectiveCapacity θ N r (ε r)` attains a
local maximum at `R` with `0 < θ`, `0 < N`, and `0 ≤ ε R ≤ 1`, then the stationarity identity
`ε' * (1 - exp(-(θ * N * R))) = θ * N * (1 - ε R) * exp(-(θ * N * R))` holds at `R`. -/
theorem stationary_of_isLocalMax_effectiveCapacity {θ N R ε' : ℝ} {ε : ℝ → ℝ}
    (hθ : 0 < θ) (hN : 0 < N) (hε0 : 0 ≤ ε R) (hε1 : ε R ≤ 1)
    (hdε : HasDerivAt ε ε' R)
    (hmax : IsLocalMax (fun r : ℝ ↦ effectiveCapacity θ N r (ε r)) R) :
    ε' * (1 - Real.exp (-(θ * N * R))) =
      θ * N * (1 - ε R) * Real.exp (-(θ * N * R)) := by
  have hd := hasDerivAt_effectiveCapacity hθ hN hε0 hε1 hdε
  have h0 : deriv (fun r : ℝ ↦ effectiveCapacity θ N r (ε r)) R = 0 := by
    rw [hd.deriv]
    exact hmax.hasDerivAt_eq_zero hd
  exact (deriv_effectiveCapacity_eq_zero_iff hθ hN hε0 hε1 hdε).mp h0

/-- Closed-form rate derivative of `effectiveCapacityLogistic m γBar θ N` at `R > 0`. -/
theorem hasDerivAt_effectiveCapacityLogistic {m γBar θ N R : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hθ : 0 < θ) (hN : 0 < N) (hR : 0 < R) :
    HasDerivAt (effectiveCapacityLogistic m γBar θ N)
      ((θ * N *
            (1 - avgPerLogisticClosed m γBar (logisticLoc R) (logisticScale R N)) *
            Real.exp (-(θ * N * R)) -
          dAvgPerLogisticClosed m γBar N R * (1 - Real.exp (-(θ * N * R)))) /
        (N * θ *
          (avgPerLogisticClosed m γBar (logisticLoc R) (logisticScale R N) +
            (1 - avgPerLogisticClosed m γBar (logisticLoc R) (logisticScale R N)) *
              Real.exp (-(θ * N * R)))))
      R := by
  have hb : 0 < logisticScale R N := logisticScale_pos hR hN
  have hε0 := (avgPerLogisticClosed_pos hm hγBar hb (logisticLoc R)).le
  have hε1 := avgPerLogisticClosed_le_one hm hγBar hb (logisticLoc R)
  have hdε := hasDerivAt_avgPerLogisticClosed_rate hm hγBar hN hR
  exact (hasDerivAt_effectiveCapacity
    (ε := fun r ↦ avgPerLogisticClosed m γBar (logisticLoc r) (logisticScale r N))
    hθ hN hε0 hε1 hdε).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ effectiveCapacityLogistic_def m γBar θ N r)

/-- Closed-form stationarity characterization for `effectiveCapacityLogistic m γBar θ N` at any
`R > 0`. -/
theorem deriv_effectiveCapacityLogistic_eq_zero_iff {m γBar θ N R : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hθ : 0 < θ) (hN : 0 < N) (hR : 0 < R) :
    deriv (effectiveCapacityLogistic m γBar θ N) R = 0 ↔
      dAvgPerLogisticClosed m γBar N R * (1 - Real.exp (-(θ * N * R))) =
        θ * N *
          (1 - avgPerLogisticClosed m γBar (logisticLoc R) (logisticScale R N)) *
          Real.exp (-(θ * N * R)) := by
  have hb : 0 < logisticScale R N := logisticScale_pos hR hN
  have hε0 := (avgPerLogisticClosed_pos hm hγBar hb (logisticLoc R)).le
  have hε1 := avgPerLogisticClosed_le_one hm hγBar hb (logisticLoc R)
  have hdε := hasDerivAt_avgPerLogisticClosed_rate hm hγBar hN hR
  rw [show effectiveCapacityLogistic m γBar θ N =
      fun r : ℝ ↦
        effectiveCapacity θ N r (avgPerLogisticClosed m γBar (logisticLoc r) (logisticScale r N))
    from funext (effectiveCapacityLogistic_def m γBar θ N)]
  exact deriv_effectiveCapacity_eq_zero_iff
    (ε := fun r ↦ avgPerLogisticClosed m γBar (logisticLoc r) (logisticScale r N))
    hθ hN hε0 hε1 hdε

/-- QoS-aware rate-selection optimality condition: if `effectiveCapacityLogistic m γBar θ N`
attains a local maximum at `R > 0`, then `R` satisfies the closed-form Lerch stationarity
equation `dAvgPerLogisticClosed m γBar N R * (1 - exp(-(θ * N * R))) =
θ * N * (1 - avgPerLogisticClosed m γBar (logisticLoc R) (logisticScale R N)) *
exp(-(θ * N * R))`. -/
theorem stationary_of_isLocalMax_effectiveCapacityLogistic {m γBar θ N R : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hθ : 0 < θ) (hN : 0 < N) (hR : 0 < R)
    (hmax : IsLocalMax (effectiveCapacityLogistic m γBar θ N) R) :
    dAvgPerLogisticClosed m γBar N R * (1 - Real.exp (-(θ * N * R))) =
      θ * N *
        (1 - avgPerLogisticClosed m γBar (logisticLoc R) (logisticScale R N)) *
        Real.exp (-(θ * N * R)) := by
  have hd := hasDerivAt_effectiveCapacityLogistic hm hγBar hθ hN hR
  have h0 : deriv (effectiveCapacityLogistic m γBar θ N) R = 0 := by
    rw [hd.deriv]
    exact hmax.hasDerivAt_eq_zero hd
  exact (deriv_effectiveCapacityLogistic_eq_zero_iff hm hγBar hθ hN hR).mp h0

/-! ### Intended-domain non-vacuity witnesses -/

/-- Concrete intended-domain operating-point witness at `m = 2`, `γBar = 10`, `θ = 1 / 10`,
`N = 128`, `R = 1` verifying `0 < effectiveCapacityLogistic 2 10 (1 / 10) 128 1 < 1`. -/
theorem witness_effectiveCapacityLogistic_fig2a :
    0 < effectiveCapacityLogistic 2 10 (1 / 10) 128 1 ∧
      effectiveCapacityLogistic 2 10 (1 / 10) 128 1 < 1 :=
  ⟨effectiveCapacityLogistic_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    effectiveCapacityLogistic_lt_rate (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

private lemma nakagamiSnrPDF_two_ten {γ : ℝ} (hγ : 0 < γ) :
    nakagamiSnrPDF 2 10 γ = (1 / 25) * γ * Real.exp (-(γ / 5)) := by
  rw [nakagamiSnrPDF_of_pos (by norm_num) (by norm_num) hγ,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
    show (10 : ℝ) ^ (2 : ℝ) = 100 by norm_num,
    show Real.Gamma 2 = 1 by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      ring]
  congr 1
  · ring
  · congr 1
    ring

private lemma one_lt_hundred_mul_effectiveCapacityLogistic_fig2a_one :
    (1 / 100 : ℝ) < effectiveCapacityLogistic 2 10 (1 / 10) 128 1 := by
  have hb : 0 < logisticScale 1 128 := logisticScale_pos zero_lt_one (by norm_num)
  have ha : logisticLoc 1 = 1 := by
    rw [logisticLoc_def]
    norm_num
  set ε : ℝ := avgPerLogisticClosed 2 10 (logisticLoc 1) (logisticScale 1 128)
  have hε_pos : 0 < ε := avgPerLogisticClosed_pos (by norm_num) (by norm_num) hb _
  have hε_lt_one : ε < 1 := avgPerLogisticClosed_lt_one (by norm_num) (by norm_num) hb _
  have hε_le : ε ≤ 13 / 24 := by
    dsimp only [ε]
    rw [← avgPerLogistic_eq_closed (by norm_num) (by norm_num) hb (logisticLoc 1), ha, avgPer_def]
    have hint_lhs : IntegrableOn
        (fun γ : ℝ ↦ condPerLogistic 1 (logisticScale 1 128) γ * nakagamiSnrPDF 2 10 γ)
        (Ioi (0 : ℝ)) := by
      refine integrableOn_mul_nakagamiSnrPDF_of_bdd (M := 1) (by norm_num) (by norm_num)
        (continuous_condPerLogistic _ _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ _
      rw [Real.norm_of_nonneg (condPerLogistic_pos _ _ γ).le]
      exact (condPerLogistic_lt_one _ _ γ).le
    have hint_pdf : IntegrableOn (fun γ : ℝ ↦ (1 / 2 : ℝ) * nakagamiSnrPDF 2 10 γ)
        (Ioi (0 : ℝ)) :=
      (integrable_nakagamiSnrPDF (by norm_num) (by norm_num)).integrableOn.const_mul _
    have hint_exp : IntegrableOn
        (fun γ : ℝ ↦
          (Real.exp 1 / 50) * (γ ^ ((2 : ℝ) - 1) * Real.exp (-((6 / 5 : ℝ) * γ))))
        (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by norm_num) (by norm_num) le_rfl).const_mul _
    have hmono : ∫ γ in Ioi (0 : ℝ),
          condPerLogistic 1 (logisticScale 1 128) γ * nakagamiSnrPDF 2 10 γ ≤
        ∫ γ in Ioi (0 : ℝ),
          ((1 / 2 : ℝ) * nakagamiSnrPDF 2 10 γ +
            (Real.exp 1 / 50) * (γ ^ ((2 : ℝ) - 1) * Real.exp (-((6 / 5 : ℝ) * γ)))) := by
      refine setIntegral_mono_on hint_lhs (hint_pdf.add hint_exp) measurableSet_Ioi fun γ hγ ↦ ?_
      have hγ0 : 0 < γ := mem_Ioi.mp hγ
      have hpdf_nn : 0 ≤ nakagamiSnrPDF 2 10 γ :=
        nakagamiSnrPDF_nonneg (by norm_num) (by norm_num) γ
      have hcond_le : condPerLogistic 1 (logisticScale 1 128) γ ≤
          1 / 2 + Real.exp (1 - γ) / 2 := by
        by_cases hle1 : γ ≤ 1
        · have hexp1 : 1 ≤ Real.exp (1 - γ) := Real.one_le_exp (by linarith)
          linarith [condPerLogistic_lt_one 1 (logisticScale 1 128) γ]
        · push Not at hle1
          have hlt_half : condPerLogistic 1 (logisticScale 1 128) γ < 1 / 2 := by
            rw [← condPerLogistic_self 1 (logisticScale 1 128)]
            exact strictAnti_condPerLogistic hb 1 hle1
          linarith [Real.exp_pos (1 - γ)]
      calc
        condPerLogistic 1 (logisticScale 1 128) γ * nakagamiSnrPDF 2 10 γ
          ≤ (1 / 2 + Real.exp (1 - γ) / 2) * nakagamiSnrPDF 2 10 γ :=
            mul_le_mul_of_nonneg_right hcond_le hpdf_nn
        _ = (1 / 2 : ℝ) * nakagamiSnrPDF 2 10 γ +
              (Real.exp (1 - γ) / 2) * nakagamiSnrPDF 2 10 γ := by ring
        _ = (1 / 2 : ℝ) * nakagamiSnrPDF 2 10 γ +
              (Real.exp 1 / 50) * (γ ^ ((2 : ℝ) - 1) * Real.exp (-((6 / 5 : ℝ) * γ))) := by
            congr 1
            rw [nakagamiSnrPDF_two_ten hγ0, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
              show 1 - γ = 1 + -γ by ring, Real.exp_add]
            have hexp_sum : Real.exp (-γ) * Real.exp (-(γ / 5)) =
                Real.exp (-((6 / 5 : ℝ) * γ)) := by
              rw [← Real.exp_add]
              congr 1
              ring
            calc
              Real.exp 1 * Real.exp (-γ) / 2 * (1 / 25 * γ * Real.exp (-(γ / 5)))
                = (Real.exp 1 / 50) * (γ * (Real.exp (-γ) * Real.exp (-(γ / 5)))) := by ring
              _ = (Real.exp 1 / 50) * (γ * Real.exp (-((6 / 5 : ℝ) * γ))) := by rw [hexp_sum]
    rw [integral_add hint_pdf hint_exp, integral_const_mul, integral_const_mul,
      integral_Ioi_nakagamiSnrPDF (by norm_num) (by norm_num),
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by norm_num)] at hmono
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      ring
    have hrpow65 : (1 / (6 / 5 : ℝ)) ^ (2 : ℝ) = 25 / 36 := by norm_num
    rw [hG2, hrpow65] at hmono
    have hexp_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    linarith
  set u : ℝ := ε + (1 - ε) * Real.exp (-((1 / 10 : ℝ) * 128 * 1))
  have hu_pos : 0 < u := effectiveCapacityArg_pos hε_pos.le hε_lt_one.le _ _ _
  have hexp_lt_half : Real.exp (-((1 / 10 : ℝ) * 128 * 1)) ≤ 1 / 2 := by
    have hle1 : Real.exp (-((1 / 10 : ℝ) * 128 * 1)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hgt2 : (2 : ℝ) < Real.exp 1 := (by norm_num : (2 : ℝ) < 2.7182818283).trans
      Real.exp_one_gt_d9
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact (inv_anti₀ zero_lt_two hgt2.le)
    exact hle1.trans hinv
  have hu_le : u ≤ 37 / 48 := by
    dsimp only [u]
    have h1 : (1 - ε) * Real.exp (-((1 / 10 : ℝ) * 128 * 1)) ≤ (1 - ε) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hexp_lt_half (by linarith)
    linarith
  have hlog_le : Real.log u ≤ -(11 / 48 : ℝ) := by
    have h1 : Real.log u ≤ Real.log (37 / 48) := Real.log_le_log hu_pos hu_le
    have h2 : Real.log (37 / 48 : ℝ) = -Real.log (48 / 37) := by
      rw [show (37 / 48 : ℝ) = (48 / 37)⁻¹ by norm_num, Real.log_inv]
    have h3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 48 / 37)
    linarith
  rw [effectiveCapacityLogistic_def, effectiveCapacity_def]
  change (1 / 100 : ℝ) < -(128 * (1 / 10 : ℝ))⁻¹ * Real.log u
  linarith

private lemma effectiveCapacityLogistic_fig2a_eleven_lt :
    effectiveCapacityLogistic 2 10 (1 / 10) 128 11 < 1 / 100 := by
  have hb : 0 < logisticScale 11 128 := logisticScale_pos (by norm_num) (by norm_num)
  have ha : logisticLoc 11 = 2047 := by
    rw [logisticLoc_def]
    norm_num
  have hratio_gt : (14 : ℝ) < logisticLoc 11 / logisticScale 11 128 := by
    rw [logisticLoc_div_logisticScale (by norm_num) (by norm_num)]
    have hpi_le : π ≤ 4 := Real.pi_le_four
    have hpi_pos : 0 < π := Real.pi_pos
    have hrad : (14 : ℝ) ^ 2 < 8 * 128 / π * ((2 ^ (11 : ℝ) - 1) / (2 ^ (11 : ℝ) + 1)) := by
      rw [show (2 : ℝ) ^ (11 : ℝ) = 2048 by norm_num]
      rw [show 8 * 128 / π * ((2048 - 1) / (2048 + 1 : ℝ)) = (1024 * 2047 / 2049) / π by ring]
      rw [lt_div_iff₀ hpi_pos]
      linarith
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) hrad)
  have hexp_lt : Real.exp (-(logisticLoc 11 / (2 * logisticScale 11 128))) < 1 / 100 := by
    have harg : -(logisticLoc 11 / (2 * logisticScale 11 128)) < -7 := by
      rw [show logisticLoc 11 / (2 * logisticScale 11 128) =
        (logisticLoc 11 / logisticScale 11 128) / 2 by ring]
      linarith
    have hgt2 : (2 : ℝ) < Real.exp 1 := (by norm_num : (2 : ℝ) < 2.7182818283).trans
      Real.exp_one_gt_d9
    have hexp7 : (128 : ℝ) < Real.exp 7 := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc
        (128 : ℝ) = 2 ^ 7 := by norm_num
        _ < Real.exp 1 ^ 7 := pow_lt_pow_left₀ hgt2 zero_le_two (by norm_num)
    calc
      Real.exp (-(logisticLoc 11 / (2 * logisticScale 11 128))) < Real.exp (-7) :=
        Real.exp_lt_exp.mpr harg
      _ = (Real.exp 7)⁻¹ := Real.exp_neg 7
      _ < (128 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp7
      _ < 1 / 100 := by norm_num
  set ε : ℝ := avgPerLogisticClosed 2 10 (logisticLoc 11) (logisticScale 11 128)
  have hε_lt_one : ε < 1 := avgPerLogisticClosed_lt_one (by norm_num) (by norm_num) hb _
  have hε_ge : (98 / 100 : ℝ) ≤ ε := by
    dsimp only [ε]
    rw [← avgPerLogistic_eq_closed (by norm_num) (by norm_num) hb (logisticLoc 11), avgPer_def]
    have hint_rhs : IntegrableOn
        (fun γ : ℝ ↦ condPerLogistic (logisticLoc 11) (logisticScale 11 128) γ *
          nakagamiSnrPDF 2 10 γ)
        (Ioi (0 : ℝ)) := by
      refine integrableOn_mul_nakagamiSnrPDF_of_bdd (M := 1) (by norm_num) (by norm_num)
        (continuous_condPerLogistic _ _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ _
      rw [Real.norm_of_nonneg (condPerLogistic_pos _ _ γ).le]
      exact (condPerLogistic_lt_one _ _ γ).le
    have hint_pdf : IntegrableOn (fun γ : ℝ ↦ (100 / 101 : ℝ) * nakagamiSnrPDF 2 10 γ)
        (Ioi (0 : ℝ)) :=
      (integrable_nakagamiSnrPDF (by norm_num) (by norm_num)).integrableOn.const_mul _
    have hint_mom : IntegrableOn
        (fun γ : ℝ ↦
          (2 / (2047 * 25) : ℝ) * (γ ^ ((3 : ℝ) - 1) * Real.exp (-((1 / 5 : ℝ) * γ))))
        (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by norm_num) (by norm_num) le_rfl).const_mul _
    have hmono : ∫ γ in Ioi (0 : ℝ),
          ((100 / 101 : ℝ) * nakagamiSnrPDF 2 10 γ -
            (2 / (2047 * 25) : ℝ) * (γ ^ ((3 : ℝ) - 1) * Real.exp (-((1 / 5 : ℝ) * γ)))) ≤
        ∫ γ in Ioi (0 : ℝ),
          condPerLogistic (logisticLoc 11) (logisticScale 11 128) γ * nakagamiSnrPDF 2 10 γ := by
      refine setIntegral_mono_on (hint_pdf.sub hint_mom) hint_rhs measurableSet_Ioi fun γ hγ ↦ ?_
      have hγ0 : 0 < γ := mem_Ioi.mp hγ
      have hpdf_nn : 0 ≤ nakagamiSnrPDF 2 10 γ :=
        nakagamiSnrPDF_nonneg (by norm_num) (by norm_num) γ
      have hcond_ge : (100 / 101 : ℝ) - 2 * γ / 2047 ≤
          condPerLogistic (logisticLoc 11) (logisticScale 11 128) γ := by
        by_cases hle_half : γ ≤ logisticLoc 11 / 2
        · have harg_le : (γ - logisticLoc 11) / logisticScale 11 128 ≤
              -(logisticLoc 11 / (2 * logisticScale 11 128)) := by
            have hnum : γ - logisticLoc 11 ≤ -(logisticLoc 11 / 2) := by linarith
            calc
              (γ - logisticLoc 11) / logisticScale 11 128
                ≤ -(logisticLoc 11 / 2) / logisticScale 11 128 :=
                  div_le_div_of_nonneg_right hnum hb.le
              _ = -(logisticLoc 11 / (2 * logisticScale 11 128)) := by ring
          have hexp_le : Real.exp ((γ - logisticLoc 11) / logisticScale 11 128) ≤ 1 / 100 :=
            (Real.exp_le_exp.mpr harg_le).trans hexp_lt.le
          have hinv_ge : (100 / 101 : ℝ) ≤
              condPerLogistic (logisticLoc 11) (logisticScale 11 128) γ := by
            rw [condPerLogistic_def, show (100 / 101 : ℝ) = (1 + 1 / 100)⁻¹ by norm_num]
            exact inv_anti₀ (by positivity) (by linarith)
          linarith
        · push Not at hle_half
          rw [ha] at hle_half
          have hneg : (100 / 101 : ℝ) - 2 * γ / 2047 < 0 := by linarith
          exact hneg.le.trans (condPerLogistic_pos _ _ γ).le
      calc
        (100 / 101 : ℝ) * nakagamiSnrPDF 2 10 γ -
            (2 / (2047 * 25) : ℝ) * (γ ^ ((3 : ℝ) - 1) * Real.exp (-((1 / 5 : ℝ) * γ)))
          = ((100 / 101 : ℝ) - 2 * γ / 2047) * nakagamiSnrPDF 2 10 γ := by
            rw [nakagamiSnrPDF_two_ten hγ0, show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, show -((1 / 5 : ℝ) * γ) = -(γ / 5) by ring]
            ring
        _ ≤ condPerLogistic (logisticLoc 11) (logisticScale 11 128) γ * nakagamiSnrPDF 2 10 γ :=
            mul_le_mul_of_nonneg_right hcond_ge hpdf_nn
    rw [integral_sub hint_pdf hint_mom, integral_const_mul, integral_const_mul,
      integral_Ioi_nakagamiSnrPDF (by norm_num) (by norm_num),
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by norm_num)] at hmono
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero,
        show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      ring
    have hrpow15 : (1 / (1 / 5 : ℝ)) ^ (3 : ℝ) = 125 := by norm_num
    rw [hG3, hrpow15] at hmono
    linarith
  set u : ℝ := ε + (1 - ε) * Real.exp (-((1 / 10 : ℝ) * 128 * 11))
  have hu_ge : (98 / 100 : ℝ) ≤ u := by
    dsimp only [u]
    have hnn : 0 ≤ (1 - ε) * Real.exp (-((1 / 10 : ℝ) * 128 * 11)) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  have hlog_ge : -(1 / 49 : ℝ) ≤ Real.log u := by
    have h1 : Real.log (98 / 100 : ℝ) ≤ Real.log u := Real.log_le_log (by norm_num) hu_ge
    have h2 : Real.log (98 / 100 : ℝ) = -Real.log (100 / 98) := by
      rw [show (98 / 100 : ℝ) = (100 / 98)⁻¹ by norm_num, Real.log_inv]
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 98)
    linarith
  rw [effectiveCapacityLogistic_def, effectiveCapacity_def]
  change -(128 * (1 / 10 : ℝ))⁻¹ * Real.log u < 1 / 100
  linarith

/-- Intended-domain interior optimum witness at `m = 2`, `γBar = 10`, `θ = 1 / 10`, `N = 128`:
`effectiveCapacityLogistic 2 10 (1 / 10) 128` attains an interior local maximum `RStar > 0`
satisfying the closed-form Lerch stationarity condition. -/
theorem exists_stationary_localMax_effectiveCapacityLogistic_fig2a :
    ∃ RStar : ℝ, 0 < RStar ∧
      IsLocalMax (effectiveCapacityLogistic 2 10 (1 / 10) 128) RStar ∧
      dAvgPerLogisticClosed 2 10 128 RStar *
          (1 - Real.exp (-((1 / 10 : ℝ) * 128 * RStar))) =
        (1 / 10 : ℝ) * 128 *
          (1 - avgPerLogisticClosed 2 10 (logisticLoc RStar) (logisticScale RStar 128)) *
          Real.exp (-((1 / 10 : ℝ) * 128 * RStar)) := by
  set f : ℝ → ℝ := effectiveCapacityLogistic 2 10 (1 / 10) 128
  have hcont : ContinuousOn f (Icc (1 / 100 : ℝ) 11) := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    exact (hasDerivAt_effectiveCapacityLogistic (m := 2) (γBar := 10) (θ := 1 / 10) (N := 128)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr0).continuousAt.continuousWithinAt
  obtain ⟨RStar, hRStar_mem, hmax_on⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1, by norm_num⟩ hcont
  have hf1_gt : (1 / 100 : ℝ) < f 1 := one_lt_hundred_mul_effectiveCapacityLogistic_fig2a_one
  have hf_lo : f (1 / 100) < 1 / 100 :=
    effectiveCapacityLogistic_lt_rate (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hf_hi : f 11 < 1 / 100 := effectiveCapacityLogistic_fig2a_eleven_lt
  have hf1_le : f 1 ≤ f RStar := hmax_on (by norm_num : (1 : ℝ) ∈ Icc (1 / 100) 11)
  have hne_lo : RStar ≠ 1 / 100 := by
    intro h
    rw [h] at hf1_le
    linarith
  have hne_hi : RStar ≠ 11 := by
    intro h
    rw [h] at hf1_le
    linarith
  have hRStar_ioo : RStar ∈ Ioo (1 / 100 : ℝ) 11 :=
    ⟨lt_of_le_of_ne hRStar_mem.1 hne_lo.symm, lt_of_le_of_ne hRStar_mem.2 hne_hi⟩
  have hRStar_pos : 0 < RStar := by linarith [hRStar_ioo.1]
  have hloc_max : IsLocalMax f RStar :=
    hmax_on.isLocalMax (Icc_mem_nhds hRStar_ioo.1 hRStar_ioo.2)
  exact ⟨RStar, hRStar_pos, hloc_max,
    stationary_of_isLocalMax_effectiveCapacityLogistic
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hRStar_pos hloc_max⟩

end Papers.arxiv_2608_21564
