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

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Childcare Waitlist Domain Structures and Stochastic Primitives

This module defines the domain parameter structures, genuine stochastic probability laws, and
baseline single-classroom performance expressions for the childcare waitlist model of Zhong, Li,
and Veeraraghavan (`arXiv:2610.12732v1`).

## Main declarations

* **Domain structures**: `ChildcareClassroom`, `ChildcareClassroom.maxRate`, `VerificationPolicy`,
  `MixedAgeCenter`, `MixedAgeCenter.infantClassroom`, `MixedAgeCenter.toddlerClassroom`.
* **Stochastic laws**: `enrollmentLaw`, `offerResolutionLaw`, `wastedOfferCountLaw`,
  `acceptanceDecay`, and `hasLaw_min_enrollment_clocks`.
* **Baseline single-classroom quantities**: `openShare`, `effectiveClearanceRate`,
  `slotUtilization`, and `expectedEmptySlots`.

## Source correspondence

* `sec2-model.tex`: classroom primitives (`tab:notation`),
  exponential enrollment and offer-resolution laws, geometric wasted-offer count, exponential
  acceptance decay (`eq:p_general`), open-stage share (`eq:open_share`), and effective clearance
  rate (`eq:clearing_rate`).
* `sec3-paradox.tex` and `A3-paradox.tex`: slot utilization
  (`eq:umax`, `eq:alpha_u`) and expected empty slots (`prop:paradox`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_12732

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-! ### Domain Structures -/

/-- Parameters of a single age-specific childcare classroom and its waitlist. -/
@[ext]
structure ChildcareClassroom where
  /-- Number of licensed slots `K`. -/
  slots : ℕ
  /-- Rate `δ` at which an enrolled child departs or ages out of the classroom. -/
  departureRate : ℝ
  /-- Rate `γ` at which an outstanding slot offer is resolved. -/
  offerRate : ℝ
  /-- Arrival rate `λ` of new family requests onto the waitlist. -/
  arrivalRate : ℝ
  /-- Initial probability `p₀` that a newly arrived family accepts an immediate offer. -/
  initAcceptProb : ℝ
  /-- Exponential impatience decay rate `θ` of acceptance probability with wait time. -/
  impatienceRate : ℝ

namespace ChildcareClassroom

/-- Maximum rate `μ = K * δ` at which slots become available when all slots are occupied. -/
def maxRate (c : ChildcareClassroom) : ℝ := (c.slots : ℝ) * c.departureRate

theorem maxRate_def (c : ChildcareClassroom) :
    c.maxRate = (c.slots : ℝ) * c.departureRate := rfl

@[simp, grind =]
theorem maxRate_mk (K : ℕ) (δ γ lam p₀ θ : ℝ) :
    (⟨K, δ, γ, lam, p₀, θ⟩ : ChildcareClassroom).maxRate = (K : ℝ) * δ := rfl

/-- The maximum slot availability rate is nonnegative when the departure rate is nonnegative. -/
theorem maxRate_nonneg {c : ChildcareClassroom} (hδ : 0 ≤ c.departureRate) : 0 ≤ c.maxRate := by
  rw [maxRate_def]
  exact mul_nonneg (Nat.cast_nonneg _) hδ

/-- The maximum slot availability rate is positive for a positive slot count and departure rate. -/
theorem maxRate_pos {c : ChildcareClassroom} (hK : 0 < c.slots) (hδ : 0 < c.departureRate) :
    0 < c.maxRate := by
  rw [maxRate_def]
  exact mul_pos (Nat.cast_pos.mpr hK) hδ

end ChildcareClassroom

/-- Operational parameters of a periodic waitlist verification policy. -/
@[ext]
structure VerificationPolicy where
  /-- Verification accuracy `φ`: probability a contacted phantom family confirms departure. -/
  accuracy : ℝ
  /-- Verification frequency `ν = 1 / T` in rounds per unit time. -/
  verifyFreq : ℝ
  /-- Administrative cost `s` per wasted offer made to a phantom family. -/
  offerCost : ℝ
  /-- Opportunity cost `r` per empty licensed slot per unit time. -/
  idleCost : ℝ
  /-- Per-family contact cost `c_ν` for each verification round. -/
  contactCost : ℝ

/-- Parameters of a two-classroom childcare center with infant-to-toddler progression. -/
@[ext]
structure MixedAgeCenter where
  /-- Number of licensed infant slots `K_I`. -/
  infantSlots : ℕ
  /-- Number of licensed toddler slots `K_T`. -/
  toddlerSlots : ℕ
  /-- Infant slot departure rate `δ_I`. -/
  infantDepartureRate : ℝ
  /-- Toddler slot departure rate `δ_T`. -/
  toddlerDepartureRate : ℝ
  /-- Common offer-resolution rate `γ` for external offers. -/
  offerRate : ℝ
  /-- Arrival rate `λ_I` of external infant requests. -/
  infantArrivalRate : ℝ
  /-- Arrival rate `λ_T` of external toddler requests. -/
  toddlerArrivalRate : ℝ
  /-- Common initial acceptance probability `p₀` for external applicants. -/
  initAcceptProb : ℝ
  /-- Common impatience decay rate `θ` for external applicants. -/
  impatienceRate : ℝ
  /-- Fraction `σ` of departing infants who move up to the toddler classroom. -/
  retentionProb : ℝ
  /-- Administrative cost `s` per wasted external offer. -/
  offerCost : ℝ
  /-- Opportunity cost `r` per empty licensed slot per unit time. -/
  idleCost : ℝ

namespace MixedAgeCenter

/-- Single-classroom view of the infant classroom inside a `MixedAgeCenter`. -/
def infantClassroom (m : MixedAgeCenter) : ChildcareClassroom where
  slots := m.infantSlots
  departureRate := m.infantDepartureRate
  offerRate := m.offerRate
  arrivalRate := m.infantArrivalRate
  initAcceptProb := m.initAcceptProb
  impatienceRate := m.impatienceRate

/-- Single-classroom view of the toddler classroom inside a `MixedAgeCenter`. -/
def toddlerClassroom (m : MixedAgeCenter) : ChildcareClassroom where
  slots := m.toddlerSlots
  departureRate := m.toddlerDepartureRate
  offerRate := m.offerRate
  arrivalRate := m.toddlerArrivalRate
  initAcceptProb := m.initAcceptProb
  impatienceRate := m.impatienceRate

theorem infantClassroom_def (m : MixedAgeCenter) :
    m.infantClassroom = ⟨m.infantSlots, m.infantDepartureRate, m.offerRate,
      m.infantArrivalRate, m.initAcceptProb, m.impatienceRate⟩ := rfl

theorem toddlerClassroom_def (m : MixedAgeCenter) :
    m.toddlerClassroom = ⟨m.toddlerSlots, m.toddlerDepartureRate, m.offerRate,
      m.toddlerArrivalRate, m.initAcceptProb, m.impatienceRate⟩ := rfl

@[simp, grind =] theorem infantClassroom_slots (m : MixedAgeCenter) :
    m.infantClassroom.slots = m.infantSlots := rfl

@[simp, grind =] theorem infantClassroom_departureRate (m : MixedAgeCenter) :
    m.infantClassroom.departureRate = m.infantDepartureRate := rfl

@[simp, grind =] theorem infantClassroom_offerRate (m : MixedAgeCenter) :
    m.infantClassroom.offerRate = m.offerRate := rfl

@[simp, grind =] theorem infantClassroom_arrivalRate (m : MixedAgeCenter) :
    m.infantClassroom.arrivalRate = m.infantArrivalRate := rfl

@[simp, grind =] theorem infantClassroom_initAcceptProb (m : MixedAgeCenter) :
    m.infantClassroom.initAcceptProb = m.initAcceptProb := rfl

@[simp, grind =] theorem infantClassroom_impatienceRate (m : MixedAgeCenter) :
    m.infantClassroom.impatienceRate = m.impatienceRate := rfl

@[simp, grind =] theorem infantClassroom_maxRate (m : MixedAgeCenter) :
    m.infantClassroom.maxRate = (m.infantSlots : ℝ) * m.infantDepartureRate := by
  rw [infantClassroom_def, ChildcareClassroom.maxRate_mk]

@[simp, grind =] theorem toddlerClassroom_slots (m : MixedAgeCenter) :
    m.toddlerClassroom.slots = m.toddlerSlots := rfl

@[simp, grind =] theorem toddlerClassroom_departureRate (m : MixedAgeCenter) :
    m.toddlerClassroom.departureRate = m.toddlerDepartureRate := rfl

@[simp, grind =] theorem toddlerClassroom_offerRate (m : MixedAgeCenter) :
    m.toddlerClassroom.offerRate = m.offerRate := rfl

@[simp, grind =] theorem toddlerClassroom_arrivalRate (m : MixedAgeCenter) :
    m.toddlerClassroom.arrivalRate = m.toddlerArrivalRate := rfl

@[simp, grind =] theorem toddlerClassroom_initAcceptProb (m : MixedAgeCenter) :
    m.toddlerClassroom.initAcceptProb = m.initAcceptProb := rfl

@[simp, grind =] theorem toddlerClassroom_impatienceRate (m : MixedAgeCenter) :
    m.toddlerClassroom.impatienceRate = m.impatienceRate := rfl

@[simp, grind =] theorem toddlerClassroom_maxRate (m : MixedAgeCenter) :
    m.toddlerClassroom.maxRate = (m.toddlerSlots : ℝ) * m.toddlerDepartureRate := by
  rw [toddlerClassroom_def, ChildcareClassroom.maxRate_mk]

end MixedAgeCenter

/-! ### Genuine Stochastic Laws -/

/-- Exponential probability law of an enrolled child's slot occupancy duration with rate `δ`. -/
def enrollmentLaw (δ : ℝ) : Measure ℝ := expMeasure δ

theorem enrollmentLaw_def (δ : ℝ) : enrollmentLaw δ = expMeasure δ := rfl

/-- When the departure rate `δ` is positive, `enrollmentLaw δ` is a probability measure. -/
theorem isProbabilityMeasure_enrollmentLaw {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (enrollmentLaw δ) := by
  rw [enrollmentLaw_def]
  exact isProbabilityMeasure_expMeasure hδ

/-- The mean enrollment duration under `enrollmentLaw δ` is `δ⁻¹` for `0 < δ`. -/
theorem mean_enrollmentLaw {δ : ℝ} (hδ : 0 < δ) : ∫ t, t ∂enrollmentLaw δ = δ⁻¹ := by
  rw [enrollmentLaw_def, TauCeti.Probability.integral_id_expMeasure hδ]

/-- The minimum of `K` independent enrollment clocks with rate `δ` follows an exponential law
with aggregate rate `K * δ`. -/
theorem hasLaw_min_enrollment_clocks {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} {δ : ℝ} {X : Fin K → Ω → ℝ}
    (hK : 0 < K) (hδ : 0 < δ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (enrollmentLaw δ) P) :
    HasLaw
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) fun i ↦ X i ω)
      (expMeasure ((K : ℝ) * δ)) P := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hlaw' : ∀ i, HasLaw (X i) (expMeasure δ) P := by
    intro i
    rw [← enrollmentLaw_def]
    exact hlaw i
  simpa only [Fintype.card_fin] using
    TauCeti.Probability.hasLaw_min_iid_expMeasure hδ hindep hlaw'

/-- Exponential probability law of an offer-resolution time with rate `γ`. -/
def offerResolutionLaw (γ : ℝ) : Measure ℝ := expMeasure γ

theorem offerResolutionLaw_def (γ : ℝ) : offerResolutionLaw γ = expMeasure γ := rfl

/-- When `γ` is positive, `offerResolutionLaw γ` is a probability measure. -/
theorem isProbabilityMeasure_offerResolutionLaw {γ : ℝ} (hγ : 0 < γ) :
    IsProbabilityMeasure (offerResolutionLaw γ) := by
  rw [offerResolutionLaw_def]
  exact isProbabilityMeasure_expMeasure hγ

/-- The mean offer-resolution time under `offerResolutionLaw γ` is `γ⁻¹` for `0 < γ`. -/
theorem mean_offerResolutionLaw {γ : ℝ} (hγ : 0 < γ) : ∫ t, t ∂offerResolutionLaw γ = γ⁻¹ := by
  rw [offerResolutionLaw_def, TauCeti.Probability.integral_id_expMeasure hγ]

/-- Geometric law on `ℕ` of the number of wasted offers before a successful enrollment. -/
def wastedOfferCountLaw (p : unitInterval) : Measure ℕ := geometricMeasure p

theorem wastedOfferCountLaw_def (p : unitInterval) :
    wastedOfferCountLaw p = geometricMeasure p := rfl

/-- `wastedOfferCountLaw p` is a probability measure for every `p : unitInterval`. -/
theorem isProbabilityMeasure_wastedOfferCountLaw (p : unitInterval) :
    IsProbabilityMeasure (wastedOfferCountLaw p) := by
  rw [wastedOfferCountLaw_def]
  infer_instance

/-- For nonzero `p`, the expected number of wasted offers is `(1 - p) / p`. -/
theorem mean_wastedOfferCount {p : unitInterval} (hp : p ≠ 0) :
    ∫ n : ℕ, (n : ℝ) ∂(wastedOfferCountLaw p) = (1 - (p : ℝ)) / (p : ℝ) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hnorm : ‖(1 - (p : ℝ))‖ < 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr p.2.2)]
    linarith
  rw [wastedOfferCountLaw_def, integral_geometricMeasure hp (Nat.cast : ℕ → ℝ)]
  have hsum : HasSum (fun n : ℕ ↦ ((1 - (p : ℝ)) ^ n * (p : ℝ)) * (n : ℝ))
      (((1 - (p : ℝ)) / (1 - (1 - (p : ℝ))) ^ 2) * (p : ℝ)) := by
    convert (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right (p : ℝ) using 2
    ring
  simpa only [smul_eq_mul] using hsum.tsum_eq.trans (by
    have hsub : 1 - (1 - (p : ℝ)) = (p : ℝ) := by ring
    rw [hsub]
    field_simp [hp_pos.ne'])

/-- For nonzero `p`, the expected total number of offers per enrollment is `p⁻¹`. -/
theorem mean_totalOfferCount {p : unitInterval} (hp : p ≠ 0) :
    ∫ n : ℕ, (1 + (n : ℝ)) ∂(wastedOfferCountLaw p) = (p : ℝ)⁻¹ := by
  have hp_pos : (p : ℝ) ≠ 0 := unitInterval.coe_ne_zero.mpr hp
  have hprob : IsProbabilityMeasure (wastedOfferCountLaw p) :=
    isProbabilityMeasure_wastedOfferCountLaw p
  have hint1 : Integrable (fun _ : ℕ ↦ (1 : ℝ)) (wastedOfferCountLaw p) := integrable_const 1
  have hint2 : Integrable (Nat.cast : ℕ → ℝ) (wastedOfferCountLaw p) := by
    rw [wastedOfferCountLaw_def]
    exact TauCeti.Probability.integrable_cast_geometricMeasure
  rw [integral_add hint1 hint2, integral_const, smul_eq_mul, probReal_univ, one_mul,
    mean_wastedOfferCount hp]
  field_simp
  ring

/-- The expected duration of a slot's open stage is `((p : ℝ) * γ)⁻¹` for `p ≠ 0` and `0 < γ`. -/
theorem mean_openStageDuration {p : unitInterval} {γ : ℝ} (hp : p ≠ 0) (hγ : 0 < γ) :
    (∫ n : ℕ, (1 + (n : ℝ)) ∂(wastedOfferCountLaw p)) * (∫ t, t ∂(offerResolutionLaw γ)) =
      ((p : ℝ) * γ)⁻¹ := by
  rw [mean_totalOfferCount hp, mean_offerResolutionLaw hγ, mul_inv]

/-- Wait-dependent acceptance probability `p(w) = p₀ * exp (-θ * w)`. -/
def acceptanceDecay (p₀ θ w : ℝ) : ℝ := p₀ * Real.exp (-θ * w)

theorem acceptanceDecay_def (p₀ θ w : ℝ) :
    acceptanceDecay p₀ θ w = p₀ * Real.exp (-θ * w) := rfl

@[simp, grind =]
theorem acceptanceDecay_zero (p₀ θ : ℝ) : acceptanceDecay p₀ θ 0 = p₀ := by
  rw [acceptanceDecay_def, mul_zero, Real.exp_zero, mul_one]

/-- Wait-dependent acceptance probability is nonnegative when `0 ≤ p₀`. -/
theorem acceptanceDecay_nonneg {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (θ w : ℝ) :
    0 ≤ acceptanceDecay p₀ θ w := by
  rw [acceptanceDecay_def]
  exact mul_nonneg hp₀ (Real.exp_nonneg _)

/-- Wait-dependent acceptance probability is bounded above by `p₀` for `0 ≤ p₀, θ, w`. -/
theorem acceptanceDecay_le {p₀ θ w : ℝ} (hp₀ : 0 ≤ p₀) (hθ : 0 ≤ θ) (hw : 0 ≤ w) :
    acceptanceDecay p₀ θ w ≤ p₀ := by
  rw [acceptanceDecay_def]
  calc
    p₀ * Real.exp (-θ * w) ≤ p₀ * 1 := by
      apply mul_le_mul_of_nonneg_left _ hp₀
      rw [Real.exp_le_one_iff]
      nlinarith
    _ = p₀ := mul_one p₀

/-! ### Baseline Single-Classroom Quantities -/

/-- Steady-state fraction of time a single slot stands open: `δ / (p * γ + δ)`. -/
def openShare (δ γ p : ℝ) : ℝ := δ / (p * γ + δ)

theorem openShare_def (δ γ p : ℝ) : openShare δ γ p = δ / (p * γ + δ) := rfl

/-- Renewal cycle ratio `(p * γ)⁻¹ / (δ⁻¹ + (p * γ)⁻¹)` equals `openShare δ γ p`. -/
theorem openShare_eq_cycleRatio {δ γ p : ℝ} (hp : 0 < p) (hγ : 0 < γ) (hδ : 0 < δ) :
    (p * γ)⁻¹ / (δ⁻¹ + (p * γ)⁻¹) = openShare δ γ p := by
  rw [openShare_def]
  have hpγ : 0 < p * γ := mul_pos hp hγ
  have hden : 0 < p * γ + δ := add_pos hpγ hδ
  field_simp

/-- Effective waitlist clearance rate `μ_eff(α) = κ * γ * δ / (α * γ + δ)`. -/
def effectiveClearanceRate (κ γ δ α : ℝ) : ℝ := κ * γ * δ / (α * γ + δ)

theorem effectiveClearanceRate_def (κ γ δ α : ℝ) :
    effectiveClearanceRate κ γ δ α = κ * γ * δ / (α * γ + δ) := rfl

@[simp, grind =]
theorem effectiveClearanceRate_zero (κ γ : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    effectiveClearanceRate κ γ δ 0 = κ * γ := by
  rw [effectiveClearanceRate_def, zero_mul, zero_add, mul_div_cancel_right₀ _ hδ]

/-- The effective clearance rate is positive when `κ, γ, δ > 0` and `α ≥ 0`. -/
theorem effectiveClearanceRate_pos {κ γ δ α : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hδ : 0 < δ) (hα : 0 ≤ α) :
    0 < effectiveClearanceRate κ γ δ α := by
  rw [effectiveClearanceRate_def]
  positivity

/-- For positive `κ, γ, δ`, `effectiveClearanceRate κ γ δ` is strictly decreasing on `[0, ∞)`. -/
theorem effectiveClearanceRate_strictAntiOn {κ γ δ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hδ : 0 < δ) :
    StrictAntiOn (effectiveClearanceRate κ γ δ) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  rw [effectiveClearanceRate_def, effectiveClearanceRate_def]
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  nlinarith

/-- Steady-state licensed slot utilization `U(α) = min (λ * α / (κ * δ)) (α * γ / (α * γ + δ))`. -/
def slotUtilization (κ δ γ lam α : ℝ) : ℝ :=
  min (lam * α / (κ * δ)) (α * γ / (α * γ + δ))

theorem slotUtilization_def (κ δ γ lam α : ℝ) :
    slotUtilization κ δ γ lam α = min (lam * α / (κ * δ)) (α * γ / (α * γ + δ)) := rfl

@[simp, grind =]
theorem slotUtilization_zero_alpha (κ δ γ lam : ℝ) : slotUtilization κ δ γ lam 0 = 0 := by
  rw [slotUtilization_def, mul_zero, zero_div, zero_mul, zero_div, min_self]

/-- Slot utilization is nonnegative for positive capacity and departure rate and nonnegative
parameters. -/
theorem slotUtilization_nonneg {κ δ γ lam α : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hα : 0 ≤ α) :
    0 ≤ slotUtilization κ δ γ lam α := by
  rw [slotUtilization_def]
  exact le_min (div_nonneg (mul_nonneg hlam hα) (mul_pos hκ hδ).le) (by positivity)

/-- Slot utilization is strictly less than `1` whenever `κ > 0`, `δ > 0`, `γ ≥ 0`, and `α ≥ 0`. -/
theorem slotUtilization_lt_one {κ δ γ lam α : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hα : 0 ≤ α) : slotUtilization κ δ γ lam α < 1 := by
  have hpos : 0 < κ * (1 - slotUtilization κ δ γ lam α) := by
    have hden : 0 < α * γ + δ := by positivity
    calc
      0 < κ * δ / (α * γ + δ) := by positivity
      _ = κ * (1 - α * γ / (α * γ + δ)) := by field_simp [hden.ne']; ring
      _ ≤ κ * (1 - slotUtilization κ δ γ lam α) := by
        rw [slotUtilization_def]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_right _ _) 1) hκ.le
  linarith [(mul_pos_iff_of_pos_left hκ).mp hpos]

/-- In the stable regime `λ < μ_eff(α)`, slot utilization equals `λ * α / (κ * δ)`. -/
theorem slotUtilization_eq_left_of_lt {κ δ γ lam α : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (h : lam < effectiveClearanceRate κ γ δ α) :
    slotUtilization κ δ γ lam α = lam * α / (κ * δ) := by
  rw [slotUtilization_def, min_eq_left]
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp
  · rw [effectiveClearanceRate_def, lt_div_iff₀ (by positivity)] at h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- In the overloaded regime `μ_eff(α) ≤ λ`, slot utilization equals `α * γ / (α * γ + δ)`. -/
theorem slotUtilization_eq_right_of_ge {κ δ γ lam α : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (h : effectiveClearanceRate κ γ δ α ≤ lam) :
    slotUtilization κ δ γ lam α = α * γ / (α * γ + δ) := by
  rw [slotUtilization_def, min_eq_right]
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp
  · rw [effectiveClearanceRate_def, div_le_iff₀ (by positivity)] at h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- For positive `κ, δ, γ, λ`, `slotUtilization κ δ γ lam` is strictly increasing on `[0, ∞)`. -/
theorem slotUtilization_strictMonoOn_alpha {κ δ γ lam : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) :
    StrictMonoOn (slotUtilization κ δ γ lam) (Set.Ici 0) := by
  have h1 : StrictMonoOn (fun α ↦ lam * α / (κ * δ)) (Set.Ici 0) := by
    intro a _ b _ hab
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hlam) (by positivity)
  have h2 : StrictMonoOn (fun α ↦ α * γ / (α * γ + δ)) (Set.Ici 0) := by
    intro a ha b hb hab
    rw [Set.mem_Ici] at ha hb
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hγ hδ]
  intro a ha b hb hab
  exact min_lt_min (h1 ha hb hab) (h2 ha hb hab)

/-- Expected number of empty licensed slots `κ * (1 - U(α))`. -/
def expectedEmptySlots (κ δ γ lam α : ℝ) : ℝ := κ * (1 - slotUtilization κ δ γ lam α)

theorem expectedEmptySlots_def (κ δ γ lam α : ℝ) :
    expectedEmptySlots κ δ γ lam α = κ * (1 - slotUtilization κ δ γ lam α) := rfl

/-- Expected empty slots written as `max (κ - λ * α / δ) (κ * δ / (α * γ + δ))`. -/
theorem expectedEmptySlots_eq_max {κ δ γ lam α : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hα : 0 ≤ α) :
    expectedEmptySlots κ δ γ lam α = max (κ - lam * α / δ) (κ * δ / (α * γ + δ)) := by
  rw [expectedEmptySlots_def, slotUtilization_def]
  have h1 : 1 - min (lam * α / (κ * δ)) (α * γ / (α * γ + δ)) =
      max (1 - lam * α / (κ * δ)) (1 - α * γ / (α * γ + δ)) := by
    rcases le_total (lam * α / (κ * δ)) (α * γ / (α * γ + δ)) with hle | hle
    · rw [min_eq_left hle, max_eq_left (sub_le_sub_left hle 1)]
    · rw [min_eq_right hle, max_eq_right (sub_le_sub_left hle 1)]
  rw [h1, mul_max_of_nonneg _ _ hκ.le]
  have hden : α * γ + δ ≠ 0 := by positivity
  congr 1
  · field_simp [hκ.ne', hδ.ne']
  · field_simp [hden]
    ring

/-- The expected number of empty slots is at least `κ * δ / (α * γ + δ)` when `κ > 0` and
`δ > 0`. -/
theorem expectedEmptySlots_ge {κ δ γ lam α : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hα : 0 ≤ α) :
    κ * δ / (α * γ + δ) ≤ expectedEmptySlots κ δ γ lam α := by
  rw [expectedEmptySlots_eq_max hκ hδ hγ hα]
  exact le_max_right _ _

end Papers.arxiv_2610_12732
