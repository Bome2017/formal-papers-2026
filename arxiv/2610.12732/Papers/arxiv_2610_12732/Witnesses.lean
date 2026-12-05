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

public import Papers.arxiv_2610_12732.VerificationOptimal
public import Papers.arxiv_2610_12732.PoolingOptimal

/-!
# Empirical Michigan Calibration and Joint Intended-Domain Non-Vacuity

Instantiates the Michigan childcare center calibration from Sections 2–5 of Zhong, Li, and
Veeraraghavan (`arXiv:2610.12732v1`) and proves joint intended-domain satisfiability for all main
theorem hypothesis bundles simultaneously, including strict interior regimes for optimal
waitlist verification (`0 < optVerifyFreq`) and optimal mixed-age capacity pooling
(`0 < poolingRightMin`).

## Main declarations

* **Calibrated domain instances**: `michiganInfantClassroom`, `michiganVerificationPolicy`,
  `michiganMixedAgeCenter`, and `michiganFlexCost`.
* **Equilibrium bounds and cost admissibility**: `michiganInfant_alphaStar_bounds` and
  `michiganFlexCost_admissible`.
* **Joint intended-domain non-vacuity**: `michiganVerification_joint_hypotheses` and
  `michiganPooling_joint_hypotheses`.

## Source correspondence

* `sec2-model.tex`, `sec3-paradox.tex`, `sec4-verification.tex`,
  and `sec5-pooling.tex`: empirical Michigan childcare calibration parameters and numerical
  regimes.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_12732

open Filter Real Set Topology
open scoped ENNReal

/-! ### Empirical Michigan Childcare Calibration -/

/-- Calibrated Michigan infant classroom parameters (`K = 10`, `δ = 1/12`, `γ = 4`, `λ = 4.85`,
`p₀ = 0.38`, `θ = 0.075`). -/
def michiganInfantClassroom : ChildcareClassroom where
  slots := 10
  departureRate := 1 / 12
  offerRate := 4
  arrivalRate := 97 / 20
  initAcceptProb := 19 / 50
  impatienceRate := 3 / 40

/-- Calibrated Michigan waitlist verification policy (`φ = 1`, `ν = 1`, `s = 50`, `r = 1200`,
`c_ν = 3`). -/
def michiganVerificationPolicy : VerificationPolicy where
  accuracy := 1
  verifyFreq := 1
  offerCost := 50
  idleCost := 1200
  contactCost := 3

/-- Calibrated Michigan mixed-age childcare center (`K_I = 10`, `K_T = 20`, `δ_I = 1/12`,
`δ_T = 1/18`, `γ = 4`, `λ_I = 4.85`, `λ_T = 0.5`, `p₀ = 0.38`, `θ = 0.075`, `σ = 0.9`,
`s = 50`, `r = 1200`). -/
def michiganMixedAgeCenter : MixedAgeCenter where
  infantSlots := 10
  toddlerSlots := 20
  infantDepartureRate := 1 / 12
  toddlerDepartureRate := 1 / 18
  offerRate := 4
  infantArrivalRate := 97 / 20
  toddlerArrivalRate := 1 / 2
  initAcceptProb := 19 / 50
  impatienceRate := 3 / 40
  retentionProb := 9 / 10
  offerCost := 50
  idleCost := 1200

/-- Admissible piecewise-quadratic staffing and layout flexibility cost curve with marginal cost
`C'(0⁺) = 500`. -/
def michiganFlexCost (f : ℝ) : ℝ :=
  if 0 ≤ f then 500 * f + 500 * f ^ 2 else 500 * f

theorem michiganFlexCost_def (f : ℝ) :
    michiganFlexCost f = if 0 ≤ f then 500 * f + 500 * f ^ 2 else 500 * f := rfl

@[simp, grind =]
theorem michiganFlexCost_of_nonneg {f : ℝ} (hf : 0 ≤ f) :
    michiganFlexCost f = 500 * f + 500 * f ^ 2 := by
  rw [michiganFlexCost_def, ite_eq_left_iff.mpr fun h ↦ absurd hf h]

@[simp, grind =]
theorem michiganFlexCost_of_nonpos {f : ℝ} (hf : f ≤ 0) :
    michiganFlexCost f = 500 * f := by
  rw [michiganFlexCost_def]
  split_ifs with h
  · have h0 : f = 0 := le_antisymm hf h
    rw [h0]; ring
  · rfl

/-! ### Equilibrium Acceptance Bounds and Verification Non-Vacuity -/

/-- Tight rational enclosure `0.14 < α_I* < 0.16` for the Michigan infant classroom equilibrium
acceptance probability. -/
theorem michiganInfant_alphaStar_bounds :
    7 / 50 < alphaStar 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) ∧
      alphaStar 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) < 4 / 25 := by
  set α := alphaStar 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40)
  have hδ : (0 : ℝ) < 1 / 12 := by norm_num
  have hγ : (0 : ℝ) < 4 := by norm_num
  have hlam : (0 : ℝ) < 97 / 20 := by norm_num
  have hp₀ : (0 : ℝ) < 19 / 50 := by norm_num
  have hθ : (0 : ℝ) < 3 / 40 := by norm_num
  have hlt : (97 / 20 : ℝ) < 10 * 4 := by norm_num
  have hmem : α ∈ Set.Ico (0 : ℝ) (19 / 50) :=
    alphaStar_mem_Ico (by norm_num) hδ hγ hlam hp₀ hθ
  have heq : eqCapacity (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) α = 10 :=
    eqCapacity_alphaStar hδ hγ hlam hp₀ hθ hlt
  have hmono := eqCapacity_strictMonoOn hδ hγ hlam.le hp₀ hθ
  have hlo : eqCapacity (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (7 / 50) < 10 := by
    rw [eqCapacity_def]; norm_num
  have hhi : 10 < eqCapacity (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (4 / 25) := by
    rw [eqCapacity_def]; norm_num
  refine ⟨?_, ?_⟩
  · by_contra! hle
    linarith [hmono.monotoneOn hmem ⟨by norm_num, by norm_num⟩ hle]
  · by_contra! hge
    linarith [hmono.monotoneOn ⟨by norm_num, by norm_num⟩ hmem hge]

/-- Joint intended-domain non-vacuity for single-classroom waitlist verification:
`(michiganInfantClassroom, michiganVerificationPolicy)` satisfies all hypotheses of
`thm_alpha_nu_policy`, `lemma_reverify_composition_policy`, and `prop_optimal_review_policy`
simultaneously, with strictly positive optimal verification frequency (`phiMin < φ` and
`0 < optVerifyFreq`). -/
theorem michiganVerification_joint_hypotheses :
    let c := michiganInfantClassroom
    let p := michiganVerificationPolicy
    0 < c.slots ∧ 0 < c.departureRate ∧ 0 < c.offerRate ∧ 0 < c.arrivalRate ∧
      0 < c.initAcceptProb ∧ c.initAcceptProb ≤ 1 ∧ 0 < c.impatienceRate ∧
      c.arrivalRate < (c.slots : ℝ) * c.offerRate ∧
      (c.slots : ℝ) * c.offerRate * c.departureRate / (c.offerRate + c.departureRate) <
        c.arrivalRate * c.initAcceptProb ∧
      p.accuracy ∈ Set.Ioc 0 1 ∧ 0 ≤ p.verifyFreq ∧
      0 < p.offerCost ∧ 0 < p.idleCost ∧ 0 < p.contactCost ∧
      phiMin (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p.offerCost p.idleCost
        p.contactCost < p.accuracy ∧
      0 < optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
        c.impatienceRate p.accuracy p.offerCost p.idleCost p.contactCost := by
  dsimp only
  have hphi : phiMin (michiganInfantClassroom.slots : ℝ) michiganInfantClassroom.departureRate
      michiganInfantClassroom.offerRate michiganInfantClassroom.arrivalRate
      michiganVerificationPolicy.offerCost michiganVerificationPolicy.idleCost
      michiganVerificationPolicy.contactCost < michiganVerificationPolicy.accuracy := by
    rw [phiMin_def, verifyMarginalValue_def]
    norm_num [michiganInfantClassroom, michiganVerificationPolicy]
  have hpos : 0 < optVerifyFreq (michiganInfantClassroom.slots : ℝ)
      michiganInfantClassroom.departureRate michiganInfantClassroom.offerRate
      michiganInfantClassroom.arrivalRate michiganInfantClassroom.initAcceptProb
      michiganInfantClassroom.impatienceRate michiganVerificationPolicy.accuracy
      michiganVerificationPolicy.offerCost michiganVerificationPolicy.idleCost
      michiganVerificationPolicy.contactCost :=
    (optVerifyFreq_pos_iff (by norm_num [michiganInfantClassroom])
      (by norm_num [michiganInfantClassroom]) (by norm_num [michiganInfantClassroom])
      (by norm_num [michiganInfantClassroom]) (by norm_num [michiganInfantClassroom])
      (by norm_num [michiganInfantClassroom]) (by norm_num [michiganInfantClassroom])
      (by norm_num [michiganInfantClassroom]) (by norm_num [michiganInfantClassroom])
      (by norm_num [michiganVerificationPolicy]) (by norm_num [michiganVerificationPolicy])
      (by norm_num [michiganVerificationPolicy])
      (by norm_num [michiganVerificationPolicy])).mpr hphi
  refine ⟨by decide, by norm_num [michiganInfantClassroom], by norm_num [michiganInfantClassroom],
    by norm_num [michiganInfantClassroom], by norm_num [michiganInfantClassroom],
    by norm_num [michiganInfantClassroom], by norm_num [michiganInfantClassroom],
    by norm_num [michiganInfantClassroom], by norm_num [michiganInfantClassroom],
    ⟨by norm_num [michiganVerificationPolicy], by norm_num [michiganVerificationPolicy]⟩,
    by norm_num [michiganVerificationPolicy], by norm_num [michiganVerificationPolicy],
    by norm_num [michiganVerificationPolicy], by norm_num [michiganVerificationPolicy],
    hphi, hpos⟩

/-! ### Flexibility Cost Regularity and Mixed-Age Pooling Non-Vacuity -/

/-- `michiganFlexCost` satisfies all regularity, monotonicity, strict convexity, and right
differentiability assumptions of `prop_optimal_pooling` whenever `a ≤ 0 ≤ b`. -/
theorem michiganFlexCost_admissible (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) :
    ContinuousOn michiganFlexCost (Set.Icc a b) ∧
      MonotoneOn michiganFlexCost (Set.Icc a b) ∧
      StrictConvexOn ℝ (Set.Icc 0 b) michiganFlexCost ∧
      HasDerivWithinAt michiganFlexCost 500 (Set.Ici 0) 0 := by
  have hcontL : ContinuousOn michiganFlexCost (Set.Icc a 0) :=
    ((continuous_const.mul continuous_id).continuousOn).congr fun _ hf ↦
      michiganFlexCost_of_nonpos hf.2
  have hcontR : ContinuousOn michiganFlexCost (Set.Icc 0 b) :=
    ((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_id.pow 2))).continuousOn.congr fun _ hf ↦
      michiganFlexCost_of_nonneg hf.1
  have hcont : ContinuousOn michiganFlexCost (Set.Icc a b) := by
    rw [← Set.Icc_union_Icc_eq_Icc ha hb]
    exact hcontL.union_of_isClosed hcontR isClosed_Icc isClosed_Icc
  have hmono : MonotoneOn michiganFlexCost (Set.Icc a b) := by
    intro x _ y _ hxy; rcases le_total x 0 with hx0 | hx0
    · rcases le_total y 0 with hy0 | hy0
      · rw [michiganFlexCost_of_nonpos hx0, michiganFlexCost_of_nonpos hy0]; linarith
      · rw [michiganFlexCost_of_nonpos hx0, michiganFlexCost_of_nonneg hy0]
        nlinarith [sq_nonneg y]
    · rw [michiganFlexCost_of_nonneg hx0, michiganFlexCost_of_nonneg (hx0.trans hxy)]; nlinarith
  have hsc : StrictConvexOn ℝ (Set.Icc 0 b) michiganFlexCost := by
    have hlin : ConvexOn ℝ (Set.Icc 0 b) (fun f : ℝ ↦ 500 * f) :=
      (LinearMap.lsmul ℝ ℝ (500 : ℝ)).convexOn (convex_Icc 0 b)
    have hsq : StrictConvexOn ℝ (Set.Icc 0 b) (fun f : ℝ ↦ 500 * f ^ 2) := by
      have hd : ∀ z : ℝ, HasDerivAt (fun f : ℝ ↦ 500 * f ^ 2) (1000 * z) z := fun z ↦ by
        convert ((hasDerivAt_id' z).fun_pow 2).const_mul (500 : ℝ) using 1; norm_num; ring
      refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 b)
        ((continuous_const.mul (continuous_id.pow 2)).continuousOn) fun x _ y _ hlt ↦ ?_
      rw [(hd x).deriv, (hd y).deriv]; linarith
    exact (hlin.add_strictConvexOn hsq).congr fun _ hf ↦ (michiganFlexCost_of_nonneg hf.1).symm
  have hderiv : HasDerivWithinAt michiganFlexCost 500 (Set.Ici 0) 0 := by
    have hd : HasDerivAt (fun f : ℝ ↦ 500 * f + 500 * f ^ 2) 500 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).const_mul (500 : ℝ)).fun_add
        (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_mul (500 : ℝ)) using 1; norm_num
    exact hd.hasDerivWithinAt.congr (fun _ hf ↦ michiganFlexCost_of_nonneg hf)
      (michiganFlexCost_of_nonneg le_rfl)
  exact ⟨hcont, hmono, hsc, hderiv⟩

private lemma michiganPooling_one_eighth_lt_maxFlex :
    1 / 8 < poolingMaxFlex 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40)
      (9 / 10) := by
  have hmonoI := eqCapacity_strictMonoOn (δ := 1 / 12) (γ := 4) (lam := 97 / 20) (p₀ := 19 / 50)
    (θ := 3 / 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmonoT := eqCapacity_strictMonoOn (δ := 1 / 18) (γ := 4) (lam := 1 / 2) (p₀ := 19 / 50)
    (θ := 3 / 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmove_mono := poolingMoveUp_monotoneOn (κI := 10) (δI := 1 / 12) (γ := 4) (lamI := 97 / 20)
    (p₀ := 19 / 50) (θ := 3 / 40) (σ := 9 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hαI_18_lt : poolingAlphaI 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (1 / 8) < 4 / 25 := by
    rw [poolingAlphaI_def]
    set α18 := alphaStar (10 + 1 / 8) (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40)
    have hmem : α18 ∈ Set.Ico (0 : ℝ) (19 / 50) :=
      alphaStar_mem_Ico (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have heq : eqCapacity (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) α18 = 10 + 1 / 8 :=
      eqCapacity_alphaStar (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have hhi : 10 + 1 / 8 < eqCapacity (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (4 / 25) := by
      rw [eqCapacity_def]; norm_num
    by_contra! hge; linarith [hmonoI.monotoneOn ⟨by norm_num, by norm_num⟩ hmem hge]
  have hg0_lt :
      infantGrad 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (9 / 10) < 20 * (1 / 18) := by
    rw [infantGrad_def]; linarith [michiganInfant_alphaStar_bounds.2]
  have hg18_lo : 611 / 1000 < poolingMoveUp 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (9 / 10)
      (1 / 8) := by
    have hm := hmove_mono (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
    rw [poolingMoveUp_zero, infantGrad_def] at hm; linarith [michiganInfant_alphaStar_bounds.1]
  have hg18_hi : poolingMoveUp 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (9 / 10) (1 / 8) <
      7 / 10 := by rw [poolingMoveUp_def]; linarith
  have hαT_18_le : poolingAlphaT 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40)
      (9 / 10) (1 / 8) ≤ 7 / 20 := by
    rw [poolingAlphaT_def, toddlerAlpha_def]
    set kT := 20 - poolingMoveUp 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (9 / 10) (1 / 8) /
      (1 / 18)
    have hkT_hi : kT < 4501 / 500 := by dsimp [kT]; linarith
    have hkT_lo : (1 / 2 : ℝ) / 4 ≤ kT := by dsimp [kT]; linarith
    set αT := alphaStar kT (1 / 18) 4 (1 / 2) (19 / 50) (3 / 40)
    have hmem : αT ∈ Set.Ico (0 : ℝ) (19 / 50) :=
      alphaStar_mem_Ico (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have heq : eqCapacity (1 / 18) 4 (1 / 2) (19 / 50) (3 / 40) αT = kT :=
      (alphaStar_eq_iff_eqCapacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hkT_lo hmem).mp rfl
    have hcap_720 : 1441 / 160 = eqCapacity (1 / 18) 4 (1 / 2) (19 / 50) (3 / 40) (7 / 20) := by
      rw [eqCapacity_def]; norm_num
    by_contra! hgt; linarith [hmonoT.monotoneOn ⟨by norm_num, by norm_num⟩ hmem hgt.le]
  have hlend_18 : poolingLendable 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40)
      (9 / 10) (1 / 8) < 20 := by rw [poolingLendable_def]; linarith
  set fHat :=
    poolingMaxFlex 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40) (9 / 10)
  have hlend_hat : poolingLendable 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40)
      (9 / 10) fHat = 20 :=
    poolingMaxFlex_lendable_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg0_lt
  have hfHat_pos : 0 < fHat :=
    poolingMaxFlex_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg0_lt
  by_contra! hle
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq] at hlend_hat; linarith
  · have hm := hmove_mono hfHat_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 8) hlt.le
    have hsum : poolingMoveUp 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (9 / 10) fHat +
        (1 / 2) * poolingAlphaT 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40)
          (9 / 10) fHat ≤
        poolingMoveUp 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (9 / 10) (1 / 8) +
        (1 / 2) * poolingAlphaT 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40)
          (9 / 10) (1 / 8) := by
      rw [poolingAlphaT_def, poolingAlphaT_def]
      exact hm.eq_or_lt.elim (fun h ↦ by rw [h]) fun h ↦
        (toddlerTotalEnroll_strictMonoOn_Iic (κT := 20) (δT := 1 / 18) (γ := 4) (lamT := 1 / 2)
          (p₀ := 19 / 50) (θ := 3 / 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr (by linarith)) h).le
    rw [poolingLendable_def] at hlend_hat; linarith

private lemma michiganPooling_threshold_gt_500 :
    500 < poolingThresholdLHS 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40)
      (9 / 10) 50 1200 := by
  have hαI_bounds := michiganInfant_alphaStar_bounds
  set αI0 := poolingAlphaI 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) 0
  have hαI0_mem : αI0 ∈ Set.Ioo (7 / 50 : ℝ) (4 / 25) := by
    rw [show αI0 = _ from poolingAlphaI_zero 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40)]
    exact hαI_bounds
  have hdI_mono : StrictMonoOn (eqCapacityDeriv (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40))
      (Set.Icc 0 (4 / 25)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (4 / 25))
      (fun α hα ↦ (hasDerivAt_eqCapacityDeriv (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40)
        (by linarith [hα.2])).continuousAt.continuousWithinAt) fun α hα ↦ ?_
    rw [interior_Icc] at hα
    rw [(hasDerivAt_eqCapacityDeriv (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40)
      (by linarith [hα.2])).deriv]
    exact eqCapacitySecondDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith [hα.2])
  have hdI_pos : 0 < eqCapacityDeriv (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) αI0 :=
    eqCapacityDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨by linarith [hαI0_mem.1], by linarith [hαI0_mem.2]⟩
  have hdI_lt : eqCapacityDeriv (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) αI0 < 61 := by
    have hlt :=
      hdI_mono ⟨by linarith [hαI0_mem.1], hαI0_mem.2.le⟩ ⟨by norm_num, le_rfl⟩ hαI0_mem.2
    have hval : eqCapacityDeriv (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (4 / 25) < 61 := by
      rw [eqCapacityDeriv_def]; norm_num
    linarith
  set αT0 :=
    poolingAlphaT 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40) (9 / 10) 0
  have hg0_le :
      infantGrad 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (9 / 10) ≤ 20 * (1 / 18) := by
    rw [infantGrad_def]; linarith [hαI_bounds.2]
  have hαT0_mem : αT0 ∈ Set.Ico (0 : ℝ) (19 / 50) := by
    rw [show αT0 = _ from
      poolingAlphaT_zero 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40) (9 / 10)]
    exact ⟨toddlerAlpha_nonneg _ _ _ _ _ _ _,
      toddlerAlpha_lt_p₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hg0_le⟩
  have hdT_mono : StrictMonoOn (eqCapacityDeriv (1 / 18) 4 (1 / 2) (19 / 50) (3 / 40))
      (Set.Ico 0 (19 / 50)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (19 / 50))
      (fun α hα ↦ (hasDerivAt_eqCapacityDeriv (1 / 18) 4 (1 / 2) (19 / 50) (3 / 40)
        hα.2.ne).continuousAt.continuousWithinAt) fun α hα ↦ ?_
    rw [interior_Ico] at hα
    rw [(hasDerivAt_eqCapacityDeriv (1 / 18) 4 (1 / 2) (19 / 50) (3 / 40) hα.2.ne).deriv]
    exact eqCapacitySecondDeriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα.2
  have hdT_ge : 9 < eqCapacityDeriv (1 / 18) 4 (1 / 2) (19 / 50) (3 / 40) αT0 := by
    have hge := hdT_mono.monotoneOn ⟨le_rfl, by norm_num⟩ hαT0_mem hαT0_mem.1
    have hval : 9 < eqCapacityDeriv (1 / 18) 4 (1 / 2) (19 / 50) (3 / 40) 0 := by
      rw [eqCapacityDeriv_def]; norm_num
    linarith
  rw [poolingThresholdLHS_def, infantEnrollValue_def, toddlerEnrollValue_def]
  set dI := eqCapacityDeriv (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) αI0
  set dT := eqCapacityDeriv (1 / 18) 4 (1 / 2) (19 / 50) (3 / 40) αT0
  have hfac : (97 / 20) * dI⁻¹ * (50 + 1200 / (1 / 12) + 9 / 10 * 1200 / (1 / 18)) +
      (1 / 2) * (-((1 / 18) * dT)⁻¹ * ((9 / 10) * (97 / 20) * dI⁻¹)) * (50 + 1200 / (1 / 18)) =
      (97 / 20) * dI⁻¹ * (33890 - 175365 / dT) := by
    field_simp [hdI_pos.ne', (by linarith : dT ≠ 0)]; ring
  change 500 < (97 / 20) * dI⁻¹ * (50 + 1200 / (1 / 12) + 9 / 10 * 1200 / (1 / 18)) +
    (1 / 2) * (-((1 / 18) * dT)⁻¹ * ((9 / 10) * (97 / 20) * dI⁻¹)) * (50 + 1200 / (1 / 18))
  rw [hfac]
  have h1 : 175365 / dT < 175365 / 9 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hdT_ge
  have h2 : (61 : ℝ)⁻¹ < dI⁻¹ := inv_strictAnti₀ hdI_pos hdI_lt
  have h3 : (0 : ℝ) < 33890 - 175365 / 9 := by norm_num
  have h4 : (97 / 20 : ℝ) * (61 : ℝ)⁻¹ * (33890 - 175365 / 9) <
      (97 / 20) * dI⁻¹ * (33890 - 175365 / dT) := by nlinarith
  linarith [show (500 : ℝ) < (97 / 20) * (61 : ℝ)⁻¹ * (33890 - 175365 / 9) by norm_num]

/-- Joint intended-domain non-vacuity for mixed-age classroom capacity pooling:
`(michiganMixedAgeCenter, michiganFlexCost)` satisfies all hypotheses of
`lemma_transition_center`, `lemma_pooling_alpha_center`, and `prop_optimal_pooling_center`
simultaneously, with strictly interior forward-branch optimal pooling
(`500 < poolingThresholdLHS` and `0 < poolingRightMin`). -/
theorem michiganPooling_joint_hypotheses :
    let m := michiganMixedAgeCenter; let C := michiganFlexCost
    let K_I : ℝ := m.infantSlots; let K_T : ℝ := m.toddlerSlots
    let δI := m.infantDepartureRate; let δT := m.toddlerDepartureRate; let γ := m.offerRate
    let lamI := m.infantArrivalRate; let lamT := m.toddlerArrivalRate; let p₀ := m.initAcceptProb
    let θ := m.impatienceRate; let σ := m.retentionProb
    let s := m.offerCost; let r := m.idleCost
    let fCheck := poolingMaxReverse K_I δI γ lamI p₀ θ
    let fHat := poolingMaxFlex K_I K_T δI δT γ lamI lamT p₀ θ σ
    0 < m.infantSlots ∧ 0 < m.toddlerSlots ∧ 0 < δI ∧ 0 < δT ∧ 0 < γ ∧
      0 < lamI ∧ 0 < lamT ∧ 0 < p₀ ∧ 0 < θ ∧ 0 ≤ σ ∧ σ ≤ 1 ∧
      lamI < K_I * γ ∧ infantGrad K_I δI γ lamI p₀ θ σ < K_T * δT ∧
      toddlerExpectedWait K_T δT γ lamT (poolingMoveUp K_I δI γ lamI p₀ θ σ fHat)
        (poolingAlphaT K_I K_T δI δT γ lamI lamT p₀ θ σ fHat) < ⊤ ∧
      0 < s ∧ 0 < r ∧
      ContinuousOn C (Set.Icc (-fCheck) fHat) ∧
      MonotoneOn C (Set.Icc (-fCheck) fHat) ∧
      StrictConvexOn ℝ (Set.Icc 0 fHat) C ∧
      HasDerivWithinAt C 500 (Set.Ici 0) 0 ∧
      500 < poolingThresholdLHS K_I K_T δI δT γ lamI lamT p₀ θ σ s r ∧
      0 < poolingRightMin K_I K_T δI δT γ lamI lamT p₀ θ σ s r C := by
  dsimp only [michiganMixedAgeCenter]
  have hg0 : infantGrad (10 : ℕ) (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (9 / 10) <
      (20 : ℕ) * (1 / 18) := by
    norm_num; rw [infantGrad_def]; linarith [michiganInfant_alphaStar_bounds.2]
  have hg0' : infantGrad 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (9 / 10) <
      (20 : ℝ) * (1 / 18) := by simpa using hg0
  have hwait : toddlerExpectedWait 20 (1 / 18) 4 (1 / 2)
      (poolingMoveUp 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) (9 / 10)
        (poolingMaxFlex 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40) (9 / 10)))
      (poolingAlphaT 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40) (9 / 10)
        (poolingMaxFlex 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40)
          (9 / 10))) < ⊤ :=
    toddlerWait_finite_at_hat_of_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg0'
      (by linarith [michiganPooling_one_eighth_lt_maxFlex])
  have hrev_pos : 0 < poolingMaxReverse 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40) :=
    poolingMaxReverse_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hflex_pos : 0 < poolingMaxFlex 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50)
      (3 / 40) (9 / 10) :=
    poolingMaxFlex_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg0'
  obtain ⟨hC_cont, hC_mono, hC_sc, hC_deriv⟩ :=
    michiganFlexCost_admissible
      (-poolingMaxReverse 10 (1 / 12) 4 (97 / 20) (19 / 50) (3 / 40))
      (poolingMaxFlex 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50) (3 / 40) (9 / 10))
      (neg_nonpos.mpr hrev_pos.le) hflex_pos.le
  have hthresh := michiganPooling_threshold_gt_500
  have hfPlus_pos : 0 < poolingRightMin 10 20 (1 / 12) (1 / 18) 4 (97 / 20) (1 / 2) (19 / 50)
      (3 / 40) (9 / 10) 50 1200 michiganFlexCost :=
    (poolingRightMin_pos_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg0'
      hwait (by norm_num) (by norm_num)
      (hC_cont.mono (Set.Icc_subset_Icc (neg_nonpos.mpr hrev_pos.le) le_rfl))
      hC_sc hC_deriv).mpr hthresh
  exact ⟨by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hg0, by simpa using hwait,
    by norm_num, by norm_num, by simpa using hC_cont, by simpa using hC_mono,
    by simpa using hC_sc, hC_deriv, by simpa using hthresh, by simpa using hfPlus_pos⟩

end Papers.arxiv_2610_12732
