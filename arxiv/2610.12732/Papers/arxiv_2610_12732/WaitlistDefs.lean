module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueyang Zhong, Jun Li, Senthil
   Veeraraghavan, "Childcare Waitlists", arXiv:2610.12732v1, https://arxiv.org/abs/2610.12732.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12732.Defs

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Waitlist Waiting Times, Fixed-Point Operator, and Policy Closed Forms

This module defines the expected waiting time, waiting-time exponential law, endogenous acceptance
fixed-point operator, inverse equilibrium capacity, verification closed forms, and mixed-age
classroom expressions for the childcare waitlist model (`arXiv:2610.12732v1`).

## Main declarations

* **Waiting time and fixed-point operator**: `expectedWait`, `waitlistTimeLaw`, `acceptanceOp`,
  and `eqCapacity`.
* **Verification closed forms**: `psiVerify`, `verifyAlphaOf`, `verifyActiveQueue`,
  `verifyPhantomQueue`, `verifyUtilization`, `verifyTotalCost`, `verifyThroughputMin`,
  `verifyThroughputMax`, `verifyFreqOfThroughput`, `verifyCostOfThroughput`,
  `verifyMarginalValue`, and `phiMin`.
* **Mixed-age closed forms**: `toddlerCriticalGrad`, `toddlerClearanceRate`,
  `toddlerExpectedWait`, `toddlerUtilization`, `moveUpOpeningShare`, `infantEnrollValue`,
  `toddlerEnrollValue`, and `poolingTotalCostFromAlphas`.

## Source correspondence

* `sec3-paradox.tex` and `A3-paradox.tex`: expected wait
  (`eq:queue_length`, `eq:alpha_wait`) and endogenous acceptance fixed-point operator
  (`eq:alpha_def`, `eq:alpha_fp`).
* `sec4-verification.tex` and `A4-verification.tex`: waitlist
  verification equilibrium system (`eq:alpha_nu`, `eq:capacity_const-alt`, `eq:AP_nu`, `eq:U`),
  cost and throughput closed forms (`eq:reverify_cost`, `eq:xQtotal-e`), and accuracy threshold
  (`eq:review_threshold`).
* `sec5-pooling.tex` and `A5-pooling.tex`: move-up flow
  (`eq:grad_flow`), toddler clearance and wait (`eq:mu-T`, `eq:wait_T`), toddler utilization
  (`eq:U_T`), equilibrium inverse capacity (`A5-pooling.tex`), and mixed-age total cost
  (`eq:pooling_objective`, `eq:TC-alt`, `eq:pooling_threshold`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_12732

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-! ### Waiting Times and Impatience Fixed-Point Operator -/

/-- Extended-real expected waiting time `W(α)` until receiving an offer. -/
def expectedWait (κ δ γ lam α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (α * γ + δ) / ENNReal.ofReal (κ * γ * δ - α * γ * lam - δ * lam)

theorem expectedWait_def (κ δ γ lam α : ℝ) :
    expectedWait κ δ γ lam α =
      ENNReal.ofReal (α * γ + δ) / ENNReal.ofReal (κ * γ * δ - α * γ * lam - δ * lam) := rfl

private lemma clearance_sub_lam_mul {κ γ δ lam α : ℝ} (hden : α * γ + δ ≠ 0) :
    κ * γ * δ - α * γ * lam - δ * lam =
      (effectiveClearanceRate κ γ δ α - lam) * (α * γ + δ) := by
  rw [effectiveClearanceRate_def, sub_mul, div_mul_cancel₀ _ hden]
  ring

/-- In the stable regime `λ < μ_eff(α)`, `expectedWait` equals `ENNReal.ofReal (μ_eff(α) - λ)⁻¹`. -/
theorem expectedWait_eq_ofReal {κ δ γ lam α : ℝ}
    (hδ : 0 < δ) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (h : lam < effectiveClearanceRate κ γ δ α) :
    expectedWait κ δ γ lam α = ENNReal.ofReal (effectiveClearanceRate κ γ δ α - lam)⁻¹ := by
  have hden : 0 < α * γ + δ := by positivity
  have hdiff : 0 < effectiveClearanceRate κ γ δ α - lam := sub_pos.mpr h
  rw [expectedWait_def, clearance_sub_lam_mul hden.ne',
    ← ENNReal.ofReal_div_of_pos (mul_pos hdiff hden)]
  congr 1
  field_simp [hden.ne', hdiff.ne']

/-- In the overloaded regime `μ_eff(α) ≤ λ`, `expectedWait` is `⊤`. -/
theorem expectedWait_eq_top {κ δ γ lam α : ℝ}
    (hδ : 0 < δ) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (h : effectiveClearanceRate κ γ δ α ≤ lam) : expectedWait κ δ γ lam α = ⊤ := by
  have hden : 0 < α * γ + δ := by positivity
  have hnonpos : κ * γ * δ - α * γ * lam - δ * lam ≤ 0 := by
    rw [clearance_sub_lam_mul hden.ne']
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hden.le
  rw [expectedWait_def, ENNReal.ofReal_of_nonpos hnonpos]
  exact ENNReal.div_zero (ENNReal.ofReal_pos.mpr hden).ne'

/-- Expected wait is finite if and only if `λ < μ_eff(α)`. -/
theorem expectedWait_lt_top_iff {κ δ γ lam α : ℝ}
    (hδ : 0 < δ) (hγ : 0 ≤ γ) (hα : 0 ≤ α) :
    expectedWait κ δ γ lam α < ⊤ ↔ lam < effectiveClearanceRate κ γ δ α := by
  constructor
  · intro hlt
    by_contra! hge
    rw [expectedWait_eq_top hδ hγ hα hge] at hlt
    exact (lt_irrefl ⊤) hlt
  · intro hlt
    rw [expectedWait_eq_ofReal hδ hγ hα hlt]
    exact ENNReal.ofReal_lt_top

/-- Expected wait is infinite if and only if `μ_eff(α) ≤ λ`. -/
theorem expectedWait_eq_top_iff {κ δ γ lam α : ℝ}
    (hδ : 0 < δ) (hγ : 0 ≤ γ) (hα : 0 ≤ α) :
    expectedWait κ δ γ lam α = ⊤ ↔ effectiveClearanceRate κ γ δ α ≤ lam := by
  constructor
  · intro htop
    by_contra! hlt
    have hlt_top := (expectedWait_lt_top_iff hδ hγ hα).2 hlt
    rw [htop] at hlt_top
    exact (lt_irrefl ⊤) hlt_top
  · exact expectedWait_eq_top hδ hγ hα

/-- Expected wait is at least `μ_eff(α)⁻¹` when `λ ≥ 0`. -/
theorem expectedWait_ge_inv_effectiveClearanceRate {κ δ γ lam α : ℝ}
    (hδ : 0 < δ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hα : 0 ≤ α) :
    ENNReal.ofReal (effectiveClearanceRate κ γ δ α)⁻¹ ≤ expectedWait κ δ γ lam α := by
  rcases lt_or_ge lam (effectiveClearanceRate κ γ δ α) with hlt | hge
  · rw [expectedWait_eq_ofReal hδ hγ hα hlt]
    apply ENNReal.ofReal_le_ofReal
    exact inv_anti₀ (sub_pos.mpr hlt) (sub_le_self _ hlam)
  · rw [expectedWait_eq_top hδ hγ hα hge]
    exact le_top

/-- Exponential law of a waiting family's elapsed time until receiving an offer. -/
def waitlistTimeLaw (κ δ γ lam α : ℝ) : Measure ℝ :=
  expMeasure (effectiveClearanceRate κ γ δ α - lam)

theorem waitlistTimeLaw_def (κ δ γ lam α : ℝ) :
    waitlistTimeLaw κ δ γ lam α = expMeasure (effectiveClearanceRate κ γ δ α - lam) := rfl

/-- In the stable regime `λ < μ_eff(α)`, `waitlistTimeLaw` is a probability measure. -/
theorem isProbabilityMeasure_waitlistTimeLaw {κ δ γ lam α : ℝ}
    (h : lam < effectiveClearanceRate κ γ δ α) :
    IsProbabilityMeasure (waitlistTimeLaw κ δ γ lam α) := by
  rw [waitlistTimeLaw_def]
  exact isProbabilityMeasure_expMeasure (sub_pos.mpr h)

/-- In the stable regime, the mean of `waitlistTimeLaw` matches `expectedWait`. -/
theorem mean_waitlistTimeLaw {κ δ γ lam α : ℝ}
    (hδ : 0 < δ) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (h : lam < effectiveClearanceRate κ γ δ α) :
    ENNReal.ofReal (∫ w, w ∂waitlistTimeLaw κ δ γ lam α) = expectedWait κ δ γ lam α := by
  rw [waitlistTimeLaw_def, TauCeti.Probability.integral_id_expMeasure (sub_pos.mpr h),
    expectedWait_eq_ofReal hδ hγ hα h]

/-- Fixed-point operator `Φ(α) = ∫ w, p₀ * exp (-θ * w) ∂waitlistTimeLaw` giving the induced
average acceptance probability. -/
def acceptanceOp (κ δ γ lam p₀ θ α : ℝ) : ℝ :=
  ∫ w, acceptanceDecay p₀ θ w ∂(waitlistTimeLaw κ δ γ lam α)

theorem acceptanceOp_def (κ δ γ lam p₀ θ α : ℝ) :
    acceptanceOp κ δ γ lam p₀ θ α =
      ∫ w, acceptanceDecay p₀ θ w ∂(waitlistTimeLaw κ δ γ lam α) := rfl

/-- Closed form of `acceptanceOp` in the stable regime `λ < μ_eff(α)` for `0 ≤ θ`. -/
theorem acceptanceOp_eq_div {κ δ γ lam p₀ θ α : ℝ}
    (hθ : 0 ≤ θ) (h : lam < effectiveClearanceRate κ γ δ α) :
    acceptanceOp κ δ γ lam p₀ θ α =
      p₀ * (effectiveClearanceRate κ γ δ α - lam) /
        (effectiveClearanceRate κ γ δ α - lam + θ) := by
  let r := effectiveClearanceRate κ γ δ α - lam
  have hr : 0 < r := sub_pos.mpr h
  have hneg : -θ < r := lt_of_le_of_lt (neg_nonpos.mpr hθ) hr
  have hmgf : mgf id (expMeasure r) (-θ) = r / (r - (-θ)) :=
    TauCeti.Probability.mgf_id_expMeasure hr hneg
  rw [mgf] at hmgf
  calc
    acceptanceOp κ δ γ lam p₀ θ α =
        ∫ w, p₀ * Real.exp (-θ * w) ∂(expMeasure r) := by
      simp only [acceptanceOp_def, acceptanceDecay_def, waitlistTimeLaw_def]
      rfl
    _ = p₀ * ∫ w, Real.exp (-θ * w) ∂(expMeasure r) := integral_const_mul p₀ _
    _ = p₀ * (r / (r - (-θ))) := by
      simpa only [id_eq] using congrArg (p₀ * ·) hmgf
    _ = p₀ * r / (r + θ) := by ring

/-- In the overloaded regime `μ_eff(α) ≤ λ`, `acceptanceOp` vanishes. -/
theorem acceptanceOp_eq_zero_of_ge {κ δ γ lam p₀ θ α : ℝ}
    (h : effectiveClearanceRate κ γ δ α ≤ lam) :
    acceptanceOp κ δ γ lam p₀ θ α = 0 := by
  rw [acceptanceOp_def, waitlistTimeLaw_def, expMeasure_of_nonpos (sub_nonpos.mpr h),
    integral_zero_measure]

/-- Extended-real closed form `p₀ / (1 + θ * W(α))` matching the fixed-point equation. -/
theorem acceptanceOp_eq_ennreal {κ δ γ lam p₀ θ α : ℝ}
    (hp₀ : 0 ≤ p₀) (hθ : 0 < θ) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hα : 0 ≤ α) :
    acceptanceOp κ δ γ lam p₀ θ α =
      (ENNReal.ofReal p₀ / (1 + ENNReal.ofReal θ * expectedWait κ δ γ lam α)).toReal := by
  rcases lt_or_ge lam (effectiveClearanceRate κ γ δ α) with hlt | hge
  · let r := effectiveClearanceRate κ γ δ α - lam
    have hr : 0 < r := sub_pos.mpr hlt
    have hden_pos : 0 < 1 + θ * r⁻¹ := by positivity
    rw [acceptanceOp_eq_div hθ.le hlt, expectedWait_eq_ofReal hδ hγ hα hlt]
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_div_of_pos hden_pos, ENNReal.toReal_ofReal (by positivity)]
    change p₀ * r / (r + θ) = p₀ / (1 + θ * r⁻¹)
    field_simp [hr.ne']
  · rw [acceptanceOp_eq_zero_of_ge hge, expectedWait_eq_top hδ hγ hα hge]
    have hθ_ne : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ).ne'
    rw [ENNReal.mul_top hθ_ne, add_top, ENNReal.div_top, ENNReal.toReal_zero]

/-- `acceptanceOp` is nonnegative whenever `0 ≤ p₀`. -/
theorem acceptanceOp_nonneg {κ δ γ lam p₀ θ α : ℝ} (hp₀ : 0 ≤ p₀) :
    0 ≤ acceptanceOp κ δ γ lam p₀ θ α := by
  rw [acceptanceOp_def]
  exact integral_nonneg fun w ↦ acceptanceDecay_nonneg hp₀ θ w

/-- `acceptanceOp` is strictly less than `p₀` whenever `0 < p₀` and `0 < θ`. -/
theorem acceptanceOp_lt {κ δ γ lam p₀ θ α : ℝ} (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    acceptanceOp κ δ γ lam p₀ θ α < p₀ := by
  rcases lt_or_ge lam (effectiveClearanceRate κ γ δ α) with hlt | hge
  · rw [acceptanceOp_eq_div hθ.le hlt]
    have hr : 0 < effectiveClearanceRate κ γ δ α - lam := sub_pos.mpr hlt
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [acceptanceOp_eq_zero_of_ge hge]
    exact hp₀

/-- Effective slot capacity implied by an equilibrium acceptance probability `α`. -/
def eqCapacity (δ γ lam p₀ θ α : ℝ) : ℝ :=
  (lam + θ * α / (p₀ - α)) * (γ⁻¹ + α / δ)

theorem eqCapacity_def (δ γ lam p₀ θ α : ℝ) :
    eqCapacity δ γ lam p₀ θ α = (lam + θ * α / (p₀ - α)) * (γ⁻¹ + α / δ) := rfl

@[simp, grind =]
theorem eqCapacity_zero (δ γ lam p₀ θ : ℝ) :
    eqCapacity δ γ lam p₀ θ 0 = lam * γ⁻¹ := by
  rw [eqCapacity_def, mul_zero, zero_div, add_zero, zero_div, add_zero]

/-! ### Verification Closed-Form Definitions -/

/-- Capacity-balance residual `Ψ(w, x)` under waitlist verification with effective removal rate
`x = φ * ν`. -/
def psiVerify (κ δ γ lam p₀ θ w x : ℝ) : ℝ :=
  lam * p₀ / (1 + θ * w) * (δ⁻¹ + γ⁻¹) +
    lam * (1 - p₀ + θ * w) / ((1 + θ * w) * (1 + x * w)) / γ - κ

theorem psiVerify_def (κ δ γ lam p₀ θ w x : ℝ) :
    psiVerify κ δ γ lam p₀ θ w x =
      lam * p₀ / (1 + θ * w) * (δ⁻¹ + γ⁻¹) +
        lam * (1 - p₀ + θ * w) / ((1 + θ * w) * (1 + x * w)) / γ - κ := rfl

/-- Average acceptance probability `α*(ν)` expressed in terms of `w = W(ν)` and `x = φ * ν`. -/
def verifyAlphaOf (p₀ θ w x : ℝ) : ℝ :=
  p₀ * (1 + x * w) / (1 + (θ + p₀ * x) * w)

theorem verifyAlphaOf_def (p₀ θ w x : ℝ) :
    verifyAlphaOf p₀ θ w x = p₀ * (1 + x * w) / (1 + (θ + p₀ * x) * w) := rfl

/-- Steady-state number `Q_a` of active families on the waitlist under verification. -/
def verifyActiveQueue (lam p₀ θ w : ℝ) : ℝ := lam * p₀ * w / (1 + θ * w)

theorem verifyActiveQueue_def (lam p₀ θ w : ℝ) :
    verifyActiveQueue lam p₀ θ w = lam * p₀ * w / (1 + θ * w) := rfl

/-- Steady-state number `Q_p` of phantom families on the waitlist under verification. -/
def verifyPhantomQueue (lam p₀ θ w x : ℝ) : ℝ :=
  lam * w * (1 - p₀ + θ * w) / ((1 + θ * w) * (1 + x * w))

theorem verifyPhantomQueue_def (lam p₀ θ w x : ℝ) :
    verifyPhantomQueue lam p₀ θ w x =
      lam * w * (1 - p₀ + θ * w) / ((1 + θ * w) * (1 + x * w)) := rfl

/-- Steady-state slot utilization `U(ν)` under verification with wait `w`. -/
def verifyUtilization (κ δ lam p₀ θ w : ℝ) : ℝ := lam * p₀ / (κ * δ * (1 + θ * w))

theorem verifyUtilization_def (κ δ lam p₀ θ w : ℝ) :
    verifyUtilization κ δ lam p₀ θ w = lam * p₀ / (κ * δ * (1 + θ * w)) := rfl

/-- Total expected cost rate `TC(ν)` under waitlist verification with wait `w`. -/
def verifyTotalCost (κ δ lam p₀ θ φ ν s r cNu w : ℝ) : ℝ :=
  s * verifyPhantomQueue lam p₀ θ w (φ * ν) / w +
    r * κ * (1 - verifyUtilization κ δ lam p₀ θ w) +
    cNu * ν * (verifyActiveQueue lam p₀ θ w + verifyPhantomQueue lam p₀ θ w (φ * ν))

theorem verifyTotalCost_def (κ δ lam p₀ θ φ ν s r cNu w : ℝ) :
    verifyTotalCost κ δ lam p₀ θ φ ν s r cNu w =
      s * verifyPhantomQueue lam p₀ θ w (φ * ν) / w +
        r * κ * (1 - verifyUtilization κ δ lam p₀ θ w) +
        cNu * ν * (verifyActiveQueue lam p₀ θ w + verifyPhantomQueue lam p₀ θ w (φ * ν)) := rfl

/-- Minimum enrollment throughput `δ * (κ - λ / γ)` achieved at zero verification (`ν = 0`). -/
def verifyThroughputMin (κ δ γ lam : ℝ) : ℝ := δ * (κ - lam / γ)

theorem verifyThroughputMin_def (κ δ γ lam : ℝ) :
    verifyThroughputMin κ δ γ lam = δ * (κ - lam / γ) := rfl

/-- Limiting enrollment throughput `κ * γ * δ / (γ + δ)` as verification frequency grows. -/
def verifyThroughputMax (κ δ γ : ℝ) : ℝ := κ * γ * δ / (γ + δ)

theorem verifyThroughputMax_def (κ δ γ : ℝ) :
    verifyThroughputMax κ δ γ = κ * γ * δ / (γ + δ) := rfl

/-- Verification frequency `ν` expressed as a function of enrollment throughput `e`. -/
def verifyFreqOfThroughput (κ δ γ lam p₀ θ φ e : ℝ) : ℝ :=
  (lam - κ * γ + γ / δ * e) / ((κ * γ - (1 + γ / δ) * e) * ((lam * p₀ / e - 1) / θ) * φ)

theorem verifyFreqOfThroughput_def (κ δ γ lam p₀ θ φ e : ℝ) :
    verifyFreqOfThroughput κ δ γ lam p₀ θ φ e =
      (lam - κ * γ + γ / δ * e) /
        ((κ * γ - (1 + γ / δ) * e) * ((lam * p₀ / e - 1) / θ) * φ) := rfl

/-- Total cost rate expressed as a function of enrollment throughput `e`. -/
def verifyCostOfThroughput (κ δ γ lam φ s r cNu e : ℝ) : ℝ :=
  s * (κ * γ - (1 + γ / δ) * e) + r * κ * (1 - e / (κ * δ)) +
    (cNu / φ) *
      ((κ * γ * δ / (γ + δ) * (lam - κ * γ * δ / (γ + δ))) / (κ * γ - (1 + γ / δ) * e) +
        (γ / (γ + δ)) * (lam - 2 * (κ * γ * δ / (γ + δ))) -
        (γ / (γ + δ)) ^ 2 * (κ * γ - (1 + γ / δ) * e))

theorem verifyCostOfThroughput_def (κ δ γ lam φ s r cNu e : ℝ) :
    verifyCostOfThroughput κ δ γ lam φ s r cNu e =
      s * (κ * γ - (1 + γ / δ) * e) + r * κ * (1 - e / (κ * δ)) +
        (cNu / φ) *
          ((κ * γ * δ / (γ + δ) * (lam - κ * γ * δ / (γ + δ))) / (κ * γ - (1 + γ / δ) * e) +
            (γ / (γ + δ)) * (lam - 2 * (κ * γ * δ / (γ + δ))) -
            (γ / (γ + δ)) ^ 2 * (κ * γ - (1 + γ / δ) * e)) := rfl

/-- Marginal social value `V = s + (r + s * δ) / γ` of removing one phantom family. -/
def verifyMarginalValue (δ γ s r : ℝ) : ℝ := s + (r + s * δ) / γ

theorem verifyMarginalValue_def (δ γ s r : ℝ) :
    verifyMarginalValue δ γ s r = s + (r + s * δ) / γ := rfl

/-- Minimum verification accuracy `φ_min` required for positive verification to be optimal. -/
def phiMin (κ δ γ lam s r cNu : ℝ) : ℝ :=
  cNu / (verifyMarginalValue δ γ s r * (1 - δ * (κ * γ - lam) / (lam * γ)))

theorem phiMin_def (κ δ γ lam s r cNu : ℝ) :
    phiMin κ δ γ lam s r cNu =
      cNu / (verifyMarginalValue δ γ s r * (1 - δ * (κ * γ - lam) / (lam * γ))) := rfl

/-! ### Mixed-Age Closed-Form Definitions -/

/-- Critical infant move-up rate `g_c = δ_T * (κ_T - λ_T / γ)` for finite external toddler wait. -/
def toddlerCriticalGrad (κT δT γ lamT : ℝ) : ℝ := δT * (κT - lamT / γ)

theorem toddlerCriticalGrad_def (κT δT γ lamT : ℝ) :
    toddlerCriticalGrad κT δT γ lamT = δT * (κT - lamT / γ) := rfl

/-- External toddler waitlist clearance rate `μ_T(α) = γ * (κ_T * δ_T - g) / (α * γ + δ_T)`. -/
def toddlerClearanceRate (κT δT γ g α : ℝ) : ℝ := γ * (κT * δT - g) / (α * γ + δT)

theorem toddlerClearanceRate_def (κT δT γ g α : ℝ) :
    toddlerClearanceRate κT δT γ g α = γ * (κT * δT - g) / (α * γ + δT) := rfl

/-- Toddler clearance rate agrees with `effectiveClearanceRate` at effective capacity
`κ_T - g / δ_T` when `δ_T ≠ 0`. -/
theorem toddlerClearanceRate_eq_effectiveClearanceRate
    {κT δT γ g α : ℝ} (hδT : δT ≠ 0) :
    toddlerClearanceRate κT δT γ g α = effectiveClearanceRate (κT - g / δT) γ δT α := by
  rw [toddlerClearanceRate_def, effectiveClearanceRate_def]
  field_simp [hδT]

/-- Extended-real expected wait `W_T(α)` for external toddler requests given move-up rate `g`. -/
def toddlerExpectedWait (κT δT γ lamT g α : ℝ) : ℝ≥0∞ :=
  expectedWait (κT - g / δT) δT γ lamT α

theorem toddlerExpectedWait_def (κT δT γ lamT g α : ℝ) :
    toddlerExpectedWait κT δT γ lamT g α = expectedWait (κT - g / δT) δT γ lamT α := rfl

/-- Expanded `ℝ≥0∞` form of `toddlerExpectedWait` when `δ_T ≠ 0`. -/
theorem toddlerExpectedWait_eq {κT δT γ lamT g α : ℝ} (hδT : δT ≠ 0) :
    toddlerExpectedWait κT δT γ lamT g α =
      ENNReal.ofReal (α * γ + δT) /
        ENNReal.ofReal (γ * (κT * δT - g) - α * γ * lamT - δT * lamT) := by
  rw [toddlerExpectedWait_def, expectedWait_def]
  have hden : (κT - g / δT) * γ * δT - α * γ * lamT - δT * lamT =
      γ * (κT * δT - g) - α * γ * lamT - δT * lamT := by
    field_simp [hδT]
  rw [hden]

/-- Steady-state toddler slot utilization `U_T = (g + λ_T * α_T) / (κ_T * δ_T)`. -/
def toddlerUtilization (κT δT lamT g αT : ℝ) : ℝ := (g + lamT * αT) / (κT * δT)

theorem toddlerUtilization_def (κT δT lamT g αT : ℝ) :
    toddlerUtilization κT δT lamT g αT = (g + lamT * αT) / (κT * δT) := rfl

/-- Fraction `g / (g + λ_T * α_T)` of toddler slot openings filled by infants moving up. -/
def moveUpOpeningShare (lamT g αT : ℝ) : ℝ := g / (g + lamT * αT)

theorem moveUpOpeningShare_def (lamT g αT : ℝ) :
    moveUpOpeningShare lamT g αT = g / (g + lamT * αT) := rfl

/-- Marginal value `V_I = s + r / δ_I + σ * r / δ_T` of enrolling one infant. -/
def infantEnrollValue (δI δT σ s r : ℝ) : ℝ := s + r / δI + σ * r / δT

theorem infantEnrollValue_def (δI δT σ s r : ℝ) :
    infantEnrollValue δI δT σ s r = s + r / δI + σ * r / δT := rfl

/-- Marginal value `V_T = s + r / δ_T` of enrolling one toddler. -/
def toddlerEnrollValue (δT s r : ℝ) : ℝ := s + r / δT

theorem toddlerEnrollValue_def (δT s r : ℝ) :
    toddlerEnrollValue δT s r = s + r / δT := rfl

/-- Mixed-age center total cost rate evaluated at acceptance probabilities `(a_I, a_T)` and
flexibility level `f` with staffing-and-layout cost `C`. -/
def poolingTotalCostFromAlphas (κI κT δI δT lamI lamT σ s r : ℝ)
    (C : ℝ → ℝ) (f aI aT : ℝ) : ℝ :=
  s * (lamI * (1 - aI) + lamT * (1 - aT)) +
    r * (κI + κT - lamI * aI / δI - (σ * lamI * aI + lamT * aT) / δT) + C f

theorem poolingTotalCostFromAlphas_def (κI κT δI δT lamI lamT σ s r : ℝ)
    (C : ℝ → ℝ) (f aI aT : ℝ) :
    poolingTotalCostFromAlphas κI κT δI δT lamI lamT σ s r C f aI aT =
      s * (lamI * (1 - aI) + lamT * (1 - aT)) +
        r * (κI + κT - lamI * aI / δI - (σ * lamI * aI + lamT * aT) / δT) + C f := rfl

/-- Value-based decomposition of `poolingTotalCostFromAlphas` in terms of `infantEnrollValue`
and `toddlerEnrollValue`. -/
theorem poolingTotalCostFromAlphas_eq_valueForm
    (κI κT δI δT lamI lamT σ s r : ℝ) (C : ℝ → ℝ) (f aI aT : ℝ) :
    poolingTotalCostFromAlphas κI κT δI δT lamI lamT σ s r C f aI aT =
      s * (lamI + lamT) + r * (κI + κT) -
        (infantEnrollValue δI δT σ s r - σ * toddlerEnrollValue δT s r) * (lamI * aI) -
        toddlerEnrollValue δT s r * (σ * lamI * aI + lamT * aT) + C f := by
  rw [poolingTotalCostFromAlphas_def, infantEnrollValue_def, toddlerEnrollValue_def]
  simp only [add_div]
  ring

end Papers.arxiv_2610_12732
