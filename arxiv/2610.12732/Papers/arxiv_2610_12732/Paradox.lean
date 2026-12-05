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

public import Papers.arxiv_2610_12732.WaitlistDefs

import Mathlib.Analysis.Convex.Deriv

/-!
# The Phantom Paradox and Impatience Equilibrium in Childcare Waitlists

Formalizes the constant-`p` phantom paradox, baseline comparative statics, and endogenous
acceptance fixed point from Section 3 (`sec3-paradox.tex` and `A3-paradox.tex`) of Zhong, Li,
and Veeraraghavan (`arXiv:2610.12732v1`), both over scalar parameters and specialized to
`ChildcareClassroom`.

## Main declarations

* **Constant-`p` paradox**: `lemma_paradox_utilization_lt_iff`, `lemma_paradox_utilization`,
  `lemma_paradox_utilization_pos`, `lemma_paradox_utilization_classroom`,
  `lemma_paradox_openShare_stochastic`, `lemma_paradox_wait`, `lemma_paradox_wait_classroom`,
  `lemma_paradox`, `lemma_paradox_stochastic`, `lemma_paradox_classroom`,
  `expectedWait_monotoneOn_lam`, `expectedWait_strictMonoOn_lam`, `tendsto_expectedWait_nhdsLT`,
  `prop_phantom_paradox`, `prop_phantom_paradox_classroom`, `lemma_comp_statics`,
  `lemma_comp_statics_classroom`.
* **Impatience fixed point & amplified paradox**: `asymptotic_offer_and_occupancy_limits`,
  `lemma_alpha_u_wait`, `lemma_alpha_u_wait_classroom`, `existsUnique_acceptanceOp_fixedPoint`,
  `existsUnique_wait_fixedPoint`, `alphaStar`, `alphaStar_def`, `thm_fixed_point`,
  `thm_fixed_point_classroom`, `lemma_alpha_star`, `expectedWait_alphaStar_of_lt`,
  `expectedWait_toReal_alphaStar_of_lt`, `prop_amplified_paradox`,
  `prop_amplified_paradox_classroom`.

## Source correspondence

* `sec3-paradox.tex` and `A3-paradox.tex`:
  `\label{lemma:paradox}`,
  and `\label{prop:amplified_paradox}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_12732

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### Baseline Constant-`p` Paradox -/

/-- Under constant `p > 0`, `λ < μ_eff` iff `λ * p / (κ * δ) < p * γ / (p * γ + δ)`. -/
theorem lemma_paradox_utilization_lt_iff {κ δ γ lam p : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hp : 0 < p) :
    lam < effectiveClearanceRate κ γ δ p ↔ lam * p / (κ * δ) < p * γ / (p * γ + δ) := by
  rw [effectiveClearanceRate_def, lt_div_iff₀ (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- Steady-state slot utilization under constant `p`:
`0 ≤ U = min (λ * p / (κ * δ)) (p * γ / (p * γ + δ)) < 1`. -/
theorem lemma_paradox_utilization {κ δ γ lam p : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hp : 0 ≤ p) :
    slotUtilization κ δ γ lam p = min (lam * p / (κ * δ)) (p * γ / (p * γ + δ)) ∧
      0 ≤ slotUtilization κ δ γ lam p ∧ slotUtilization κ δ γ lam p < 1 :=
  ⟨slotUtilization_def κ δ γ lam p, slotUtilization_nonneg hκ hδ hγ hlam hp,
    slotUtilization_lt_one hκ hδ hγ hp⟩

/-- When `κ, δ, γ, λ, p > 0`, steady-state slot utilization lies strictly in `(0, 1)`. -/
theorem lemma_paradox_utilization_pos {κ δ γ lam p : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp : 0 < p) :
    0 < slotUtilization κ δ γ lam p ∧ slotUtilization κ δ γ lam p < 1 := by
  refine ⟨?_, slotUtilization_lt_one hκ hδ hγ.le hp.le⟩
  rw [slotUtilization_def]; exact lt_min (by positivity) (by positivity)

/-- `ChildcareClassroom` specialization of the utilization formula for `1 ≤ c.slots`. -/
theorem lemma_paradox_utilization_classroom {c : ChildcareClassroom} {p : ℝ}
    (hK : 1 ≤ c.slots) (hδ : 0 < c.departureRate) (hγ : 0 < c.offerRate)
    (hlam : 0 < c.arrivalRate) (hp : 0 < p) :
    slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p =
        min (c.arrivalRate * p / c.maxRate)
          (p * c.offerRate / (p * c.offerRate + c.departureRate)) ∧
      0 < slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p ∧
      slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p < 1 := by
  have hκ : 0 < (c.slots : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)
  rw [ChildcareClassroom.maxRate_def]
  exact ⟨slotUtilization_def _ _ _ _ _, lemma_paradox_utilization_pos hκ hδ hγ hlam hp⟩

/-- Renewal-cycle decomposition of `openShare` via `wastedOfferCountLaw`, `offerResolutionLaw`,
and `enrollmentLaw`. -/
theorem lemma_paradox_openShare_stochastic {δ γ : ℝ} {p : unitInterval} (hδ : 0 < δ) (hγ : 0 < γ)
    (hp : p ≠ 0) :
    ((∫ n : ℕ, (1 + (n : ℝ)) ∂(wastedOfferCountLaw p)) * (∫ t, t ∂(offerResolutionLaw γ))) /
        ((∫ t, t ∂(enrollmentLaw δ)) +
          (∫ n : ℕ, (1 + (n : ℝ)) ∂(wastedOfferCountLaw p)) *
            (∫ t, t ∂(offerResolutionLaw γ))) = openShare δ γ (p : ℝ) ∧
      1 - openShare δ γ (p : ℝ) = (p : ℝ) * γ / ((p : ℝ) * γ + δ) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  refine ⟨by rw [mean_openStageDuration hp hγ, mean_enrollmentLaw hδ,
    openShare_eq_cycleRatio hp_pos hγ hδ], ?_⟩
  rw [openShare_def]; have hden : (p : ℝ) * γ + δ ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Steady-state expected wait under constant `p`, with infinite wait iff `μ_eff ≤ λ`. -/
theorem lemma_paradox_wait {κ δ γ lam p : ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ) (hp : 0 ≤ p) :
    expectedWait κ δ γ lam p =
        ENNReal.ofReal (p * γ + δ) / ENNReal.ofReal (κ * γ * δ - p * γ * lam - δ * lam) ∧
      (expectedWait κ δ γ lam p = ⊤ ↔ effectiveClearanceRate κ γ δ p ≤ lam) :=
  ⟨expectedWait_def κ δ γ lam p, expectedWait_eq_top_iff hδ hγ hp⟩

/-- `ChildcareClassroom` specialization of `lemma_paradox_wait` for `1 ≤ c.slots`. -/
theorem lemma_paradox_wait_classroom {c : ChildcareClassroom} {p : ℝ} (hK : 1 ≤ c.slots)
    (hδ : 0 < c.departureRate) (hγ : 0 < c.offerRate) (hp : 0 ≤ p) :
    expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p =
        ENNReal.ofReal (p * c.offerRate + c.departureRate) /
          ENNReal.ofReal ((c.slots : ℝ) * c.offerRate * c.departureRate -
            p * c.offerRate * c.arrivalRate - c.departureRate * c.arrivalRate) ∧
      (expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p = ⊤ ↔
        effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p ≤ c.arrivalRate) ∧
      0 < effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p := by
  obtain ⟨hw_eq, hw_top⟩ := lemma_paradox_wait hδ hγ.le hp
  exact ⟨hw_eq, hw_top, effectiveClearanceRate_pos
    (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)) hγ hδ hp⟩

/-- **Baseline Constant-`p` Paradox**: bundles slot utilization in `[0, 1)`, two-regime
utilization characterization, expected wait formula and `waitlistTimeLaw` mean, branch threshold
equivalence, and renewal cycle open-share ratio. -/
theorem lemma_paradox {κ δ γ lam p : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 ≤ lam) (hp : 0 < p) :
    (slotUtilization κ δ γ lam p = min (lam * p / (κ * δ)) (p * γ / (p * γ + δ)) ∧
        0 ≤ slotUtilization κ δ γ lam p ∧ slotUtilization κ δ γ lam p < 1) ∧
      ((lam < effectiveClearanceRate κ γ δ p → slotUtilization κ δ γ lam p = lam * p / (κ * δ)) ∧
        (effectiveClearanceRate κ γ δ p ≤ lam →
          slotUtilization κ δ γ lam p = p * γ / (p * γ + δ))) ∧
      (expectedWait κ δ γ lam p =
          ENNReal.ofReal (p * γ + δ) / ENNReal.ofReal (κ * γ * δ - p * γ * lam - δ * lam) ∧
        (lam < effectiveClearanceRate κ γ δ p →
          ENNReal.ofReal (∫ w, w ∂waitlistTimeLaw κ δ γ lam p) = expectedWait κ δ γ lam p) ∧
        (expectedWait κ δ γ lam p = ⊤ ↔ effectiveClearanceRate κ γ δ p ≤ lam)) ∧
      ((lam < effectiveClearanceRate κ γ δ p ↔ lam * p / (κ * δ) < p * γ / (p * γ + δ)) ∧
        (p * γ)⁻¹ / (δ⁻¹ + (p * γ)⁻¹) = openShare δ γ p ∧
        1 - openShare δ γ p = p * γ / (p * γ + δ)) := by
  obtain ⟨hw_eq, hw_top⟩ := lemma_paradox_wait (κ := κ) (lam := lam) hδ hγ.le hp.le
  refine ⟨lemma_paradox_utilization hκ hδ hγ.le hlam hp.le,
    ⟨slotUtilization_eq_left_of_lt hκ hδ hγ.le hp.le,
      slotUtilization_eq_right_of_ge hκ hδ hγ.le hp.le⟩,
    ⟨hw_eq, mean_waitlistTimeLaw hδ hγ.le hp.le, hw_top⟩,
    lemma_paradox_utilization_lt_iff hκ hδ hγ hp, openShare_eq_cycleRatio hp hγ hδ, ?_⟩
  rw [openShare_def]; have hden : p * γ + δ ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Stochastic `unitInterval` variant of `lemma_paradox` using `wastedOfferCountLaw`,
`offerResolutionLaw`, `enrollmentLaw`, and `waitlistTimeLaw` expectations. -/
theorem lemma_paradox_stochastic {κ δ γ lam : ℝ} {p : unitInterval}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 ≤ lam) (hp : p ≠ 0) :
    (slotUtilization κ δ γ lam (p : ℝ) =
          min (lam * (p : ℝ) / (κ * δ)) ((p : ℝ) * γ / ((p : ℝ) * γ + δ)) ∧
        0 ≤ slotUtilization κ δ γ lam (p : ℝ) ∧ slotUtilization κ δ γ lam (p : ℝ) < 1) ∧
      ((lam < effectiveClearanceRate κ γ δ (p : ℝ) →
          slotUtilization κ δ γ lam (p : ℝ) = lam * (p : ℝ) / (κ * δ)) ∧
        (effectiveClearanceRate κ γ δ (p : ℝ) ≤ lam →
          slotUtilization κ δ γ lam (p : ℝ) = (p : ℝ) * γ / ((p : ℝ) * γ + δ))) ∧
      (expectedWait κ δ γ lam (p : ℝ) =
          ENNReal.ofReal ((p : ℝ) * γ + δ) /
            ENNReal.ofReal (κ * γ * δ - (p : ℝ) * γ * lam - δ * lam) ∧
        (lam < effectiveClearanceRate κ γ δ (p : ℝ) →
          ENNReal.ofReal (∫ w, w ∂waitlistTimeLaw κ δ γ lam (p : ℝ)) =
            expectedWait κ δ γ lam (p : ℝ)) ∧
        (expectedWait κ δ γ lam (p : ℝ) = ⊤ ↔ effectiveClearanceRate κ γ δ (p : ℝ) ≤ lam)) ∧
      ((lam < effectiveClearanceRate κ γ δ (p : ℝ) ↔
          lam * (p : ℝ) / (κ * δ) < (p : ℝ) * γ / ((p : ℝ) * γ + δ)) ∧
        ((∫ n : ℕ, (1 + (n : ℝ)) ∂(wastedOfferCountLaw p)) *
            (∫ t, t ∂(offerResolutionLaw γ))) /
          ((∫ t, t ∂(enrollmentLaw δ)) +
            (∫ n : ℕ, (1 + (n : ℝ)) ∂(wastedOfferCountLaw p)) *
              (∫ t, t ∂(offerResolutionLaw γ))) = openShare δ γ (p : ℝ) ∧
        1 - openShare δ γ (p : ℝ) = (p : ℝ) * γ / ((p : ℝ) * γ + δ)) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  obtain ⟨hu, hreg, hw, hlt, _⟩ := lemma_paradox hκ hδ hγ hlam hp_pos
  exact ⟨hu, hreg, hw, hlt, lemma_paradox_openShare_stochastic hδ hγ hp⟩

/-- `ChildcareClassroom` specialization of `lemma_paradox` for `1 ≤ c.slots`. -/
theorem lemma_paradox_classroom {c : ChildcareClassroom} {p : ℝ} (hK : 1 ≤ c.slots)
    (hδ : 0 < c.departureRate) (hγ : 0 < c.offerRate) (hlam : 0 ≤ c.arrivalRate) (hp : 0 < p) :
    (slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p =
          min (c.arrivalRate * p / c.maxRate)
            (p * c.offerRate / (p * c.offerRate + c.departureRate)) ∧
        0 ≤ slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p ∧
        slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p < 1) ∧
      ((c.arrivalRate < effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p →
          slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p =
            c.arrivalRate * p / c.maxRate) ∧
        (effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p ≤ c.arrivalRate →
          slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p =
            p * c.offerRate / (p * c.offerRate + c.departureRate))) ∧
      (expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p =
          ENNReal.ofReal (p * c.offerRate + c.departureRate) /
            ENNReal.ofReal ((c.slots : ℝ) * c.offerRate * c.departureRate -
              p * c.offerRate * c.arrivalRate - c.departureRate * c.arrivalRate) ∧
        (c.arrivalRate < effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p →
          ENNReal.ofReal (∫ w, w ∂waitlistTimeLaw (c.slots : ℝ) c.departureRate c.offerRate
              c.arrivalRate p) =
            expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p) ∧
        (expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p = ⊤ ↔
          effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p ≤ c.arrivalRate)) ∧
      ((c.arrivalRate < effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p ↔
          c.arrivalRate * p / c.maxRate <
            p * c.offerRate / (p * c.offerRate + c.departureRate)) ∧
        (p * c.offerRate)⁻¹ / (c.departureRate⁻¹ + (p * c.offerRate)⁻¹) =
          openShare c.departureRate c.offerRate p ∧
        1 - openShare c.departureRate c.offerRate p =
          p * c.offerRate / (p * c.offerRate + c.departureRate)) := by
  have hκ : 0 < (c.slots : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)
  rw [ChildcareClassroom.maxRate_def]
  exact lemma_paradox hκ hδ hγ hlam hp

/-- Expected waiting time is monotone in arrival rate `λ` on `(0, ∞)`. -/
theorem expectedWait_monotoneOn_lam {κ δ γ p : ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ) (hp : 0 ≤ p) :
    MonotoneOn (fun l ↦ expectedWait κ δ γ l p) (Set.Ioi 0) := fun l₁ _ l₂ _ hle ↦ by
  dsimp only; rcases lt_or_ge l₂ (effectiveClearanceRate κ γ δ p) with hlt₂ | hge₂
  · rw [expectedWait_eq_ofReal hδ hγ hp (hle.trans_lt hlt₂), expectedWait_eq_ofReal hδ hγ hp hlt₂]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ (sub_pos.mpr hlt₂) (sub_le_sub_left hle _))
  · rw [expectedWait_eq_top hδ hγ hp hge₂]; exact le_top

/-- Expected waiting time is strictly increasing in arrival rate `λ` on `[0, μ_eff)`. -/
theorem expectedWait_strictMonoOn_lam {κ δ γ p : ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ) (hp : 0 ≤ p) :
    StrictMonoOn (fun l ↦ expectedWait κ δ γ l p)
      (Set.Ico 0 (effectiveClearanceRate κ γ δ p)) :=
  fun l₁ hl₁ l₂ hl₂ hlt ↦ by
  dsimp only; rw [expectedWait_eq_ofReal hδ hγ hp hl₁.2, expectedWait_eq_ofReal hδ hγ hp hl₂.2]
  have hpos₂ := sub_pos.mpr hl₂.2
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    (inv_strictAnti₀ hpos₂ (sub_lt_sub_left hlt _))

/-- As arrival rate `λ` approaches `μ_eff` from below, expected waiting time diverges to `⊤`. -/
theorem tendsto_expectedWait_nhdsLT {κ δ γ p : ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ) (hp : 0 ≤ p) :
    Tendsto (fun l ↦ expectedWait κ δ γ l p) (𝓝[<] (effectiveClearanceRate κ γ δ p)) (𝓝 ⊤) := by
  have hc : Continuous (fun l : ℝ ↦ effectiveClearanceRate κ γ δ p - l) := by fun_prop
  have hzero : Tendsto (fun l ↦ effectiveClearanceRate κ γ δ p - l)
      (𝓝 (effectiveClearanceRate κ γ δ p)) (𝓝 0) := by
    simpa only [sub_self] using (hc.continuousAt (x := effectiveClearanceRate κ γ δ p)).tendsto
  refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun _ hl ↦
      (expectedWait_eq_ofReal hδ hγ hp hl).symm)
    (ENNReal.tendsto_ofReal_atTop.comp (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hzero.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ hl ↦ sub_pos.mpr hl⟩)))

/-- **Phantom Paradox**: idle slots stay at least `κ * δ / (p * γ + δ) > 0`, while expected waits
exceed `μ_eff⁻¹ > 0`, grow strictly on `[0, μ_eff)`, and diverge to `⊤` at `μ_eff`. -/
theorem prop_phantom_paradox {κ δ γ lam p : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp : 0 ≤ p) :
    (expectedEmptySlots κ δ γ lam p = max (κ - lam * p / δ) (κ * δ / (p * γ + δ)) ∧
        κ * δ / (p * γ + δ) ≤ expectedEmptySlots κ δ γ lam p ∧ 0 < κ * δ / (p * γ + δ)) ∧
      (ENNReal.ofReal (effectiveClearanceRate κ γ δ p)⁻¹ < expectedWait κ δ γ lam p ∧
        ENNReal.ofReal (effectiveClearanceRate κ γ δ p)⁻¹ ≤ expectedWait κ δ γ lam p ∧
        0 < ENNReal.ofReal (effectiveClearanceRate κ γ δ p)⁻¹) ∧
      MonotoneOn (fun l ↦ expectedWait κ δ γ l p) (Set.Ioi 0) ∧
      StrictMonoOn (fun l ↦ expectedWait κ δ γ l p)
        (Set.Ico 0 (effectiveClearanceRate κ γ δ p)) ∧
      (Tendsto (fun l ↦ expectedWait κ δ γ l p)
          (𝓝[<] (effectiveClearanceRate κ γ δ p)) (𝓝 ⊤) ∧
        ∀ l ∈ Set.Ici (effectiveClearanceRate κ γ δ p), expectedWait κ δ γ l p = ⊤) := by
  have hwait_lt :
      ENNReal.ofReal (effectiveClearanceRate κ γ δ p)⁻¹ < expectedWait κ δ γ lam p := by
    rcases lt_or_ge lam (effectiveClearanceRate κ γ δ p) with hlt | hge
    · rw [expectedWait_eq_ofReal hδ hγ.le hp hlt]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (inv_strictAnti₀ (sub_pos.mpr hlt) (sub_lt_self _ hlam))
    · rw [expectedWait_eq_top hδ hγ.le hp hge]; exact ENNReal.ofReal_lt_top
  exact ⟨⟨expectedEmptySlots_eq_max hκ hδ hγ.le hp, expectedEmptySlots_ge hκ hδ hγ.le hp,
      by positivity⟩,
    ⟨hwait_lt, hwait_lt.le,
      ENNReal.ofReal_pos.mpr (inv_pos.mpr (effectiveClearanceRate_pos hκ hγ hδ hp))⟩,
    expectedWait_monotoneOn_lam hδ hγ.le hp, expectedWait_strictMonoOn_lam hδ hγ.le hp,
    ⟨tendsto_expectedWait_nhdsLT hδ hγ.le hp, fun _ hl ↦ expectedWait_eq_top hδ hγ.le hp hl⟩⟩

/-- `ChildcareClassroom` specialization of `prop_phantom_paradox` for `1 ≤ c.slots`. -/
theorem prop_phantom_paradox_classroom {c : ChildcareClassroom} {p : ℝ} (hK : 1 ≤ c.slots)
    (hδ : 0 < c.departureRate) (hγ : 0 < c.offerRate) (hlam : 0 < c.arrivalRate) (hp : 0 ≤ p) :
    (expectedEmptySlots (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p =
          max ((c.slots : ℝ) - c.arrivalRate * p / c.departureRate)
            ((c.slots : ℝ) * c.departureRate / (p * c.offerRate + c.departureRate)) ∧
        (c.slots : ℝ) * c.departureRate / (p * c.offerRate + c.departureRate) ≤
          expectedEmptySlots (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p ∧
        0 < (c.slots : ℝ) * c.departureRate / (p * c.offerRate + c.departureRate)) ∧
      (ENNReal.ofReal
            (effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p)⁻¹ <
          expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p ∧
        ENNReal.ofReal
            (effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p)⁻¹ ≤
          expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p ∧
        0 < ENNReal.ofReal
          (effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p)⁻¹) ∧
      MonotoneOn
        (fun l ↦ expectedWait (c.slots : ℝ) c.departureRate c.offerRate l p) (Set.Ioi 0) ∧
      StrictMonoOn
        (fun l ↦ expectedWait (c.slots : ℝ) c.departureRate c.offerRate l p)
        (Set.Ico 0 (effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p)) ∧
      (Tendsto (fun l ↦ expectedWait (c.slots : ℝ) c.departureRate c.offerRate l p)
          (𝓝[<] (effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p)) (𝓝 ⊤) ∧
        ∀ l ∈ Set.Ici (effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate p),
          expectedWait (c.slots : ℝ) c.departureRate c.offerRate l p = ⊤) :=
  prop_phantom_paradox (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)) hδ hγ hlam hp

/-- In the stable regime `expectedWait < ⊤`, `∂U/∂γ = 0`. -/
theorem lemma_comp_statics {κ δ γ lam p : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hp : 0 ≤ p) (hw : expectedWait κ δ γ lam p < ⊤) :
    HasDerivAt (fun g ↦ slotUtilization κ δ g lam p) 0 γ := by
  have hlt := (expectedWait_lt_top_iff hδ hγ.le hp).1 hw
  have hcont : ContinuousAt (fun g ↦ effectiveClearanceRate κ g δ p) γ := by
    simp only [effectiveClearanceRate_def]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  exact (hasDerivAt_const γ (lam * p / (κ * δ))).congr_of_eventuallyEq <| by
    filter_upwards [hcont.eventually (isOpen_Ioi.mem_nhds hlt), Ioi_mem_nhds hγ] with g hg_lt hg
    exact slotUtilization_eq_left_of_lt hκ hδ hg.le hp hg_lt

/-- `ChildcareClassroom` specialization of `lemma_comp_statics`. -/
theorem lemma_comp_statics_classroom {c : ChildcareClassroom} {p : ℝ} (hK : 0 < c.slots)
    (hδ : 0 < c.departureRate) (hγ : 0 < c.offerRate) (hp : 0 ≤ p)
    (hw : expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p < ⊤) :
    HasDerivAt (fun g ↦ slotUtilization (c.slots : ℝ) c.departureRate g c.arrivalRate p)
      0 c.offerRate :=
  lemma_comp_statics (Nat.cast_pos.mpr hK) hδ hγ hp hw

/-! ### Wait-Dependent Acceptance and Fixed Point -/

/-- Long-run offer-resolution rate `N(t) / t → μ_eff(α)` and occupied-slot fraction
`H(t) / (κ * t) → α * γ / (α * γ + δ)` from the cumulative intensity identities
`N(t) = γ * (κ * t - H(t)) + o(t)` and `α * N(t) = δ * H(t) + o(t)`. -/
theorem asymptotic_offer_and_occupancy_limits {κ δ γ α : ℝ} {N H : ℝ → ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hα : 0 ≤ α)
    (hN : Tendsto (fun t ↦ (N t - γ * (κ * t - H t)) / t) atTop (𝓝 0))
    (hH : Tendsto (fun t ↦ (α * N t - δ * H t) / t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ N t / t) atTop (𝓝 (effectiveClearanceRate κ γ δ α)) ∧
      Tendsto (fun t ↦ H t / (κ * t)) atTop (𝓝 (α * γ / (α * γ + δ))) := by
  let r₁ : ℝ → ℝ := fun t ↦ (N t - γ * (κ * t - H t)) / t
  let r₂ : ℝ → ℝ := fun t ↦ (α * N t - δ * H t) / t
  have hden : 0 < α * γ + δ := add_pos_of_nonneg_of_pos (mul_nonneg hα hγ.le) hδ
  have hlim₁ : Tendsto (fun t ↦ (κ * γ * δ + δ * r₁ t + γ * r₂ t) / (α * γ + δ)) atTop
      (𝓝 (effectiveClearanceRate κ γ δ α)) := by
    rw [effectiveClearanceRate_def]
    have hnum : Tendsto (fun t ↦ κ * γ * δ + δ * r₁ t + γ * r₂ t) atTop (𝓝 (κ * γ * δ)) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds.add (hN.const_mul δ)).add (hH.const_mul γ))
    exact hnum.div_const (α * γ + δ)
  have hlim₂ : Tendsto (fun t ↦ (α * γ + (α * r₁ t - r₂ t) / κ) / (α * γ + δ)) atTop
      (𝓝 (α * γ / (α * γ + δ))) := by
    have hnum : Tendsto (fun t ↦ α * γ + (α * r₁ t - r₂ t) / κ) atTop (𝓝 (α * γ)) := by
      simpa only [mul_zero, sub_zero, zero_div, add_zero] using
        tendsto_const_nhds.add (((hN.const_mul α).sub hH).div_const κ)
    exact hnum.div_const (α * γ + δ)
  refine ⟨hlim₁.congr' ?_, hlim₂.congr' ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [r₁, r₂]; have hden_ne := hden.ne'; have ht_ne := ht.ne'
    field_simp [hden_ne, ht_ne]; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [r₁, r₂]; have hden_ne := hden.ne'; have ht_ne := ht.ne'; have hκ_ne := hκ.ne'
    field_simp [hden_ne, ht_ne, hκ_ne]; ring

/-- For any `α ∈ [0, 1]`, slot utilization in `[0, 1)`, two-regime steady-state utilization,
asymptotic offer-resolution and occupancy limits, and expected wait take their forms at `α`. -/
theorem lemma_alpha_u_wait {κ δ γ lam α : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 ≤ lam) (hα : α ∈ Set.Icc 0 1) :
    (slotUtilization κ δ γ lam α = min (lam * α / (κ * δ)) (α * γ / (α * γ + δ)) ∧
        0 ≤ slotUtilization κ δ γ lam α ∧ slotUtilization κ δ γ lam α < 1) ∧
      ((lam < effectiveClearanceRate κ γ δ α → slotUtilization κ δ γ lam α = lam * α / (κ * δ)) ∧
        (effectiveClearanceRate κ γ δ α ≤ lam →
          slotUtilization κ δ γ lam α = α * γ / (α * γ + δ))) ∧
      (∀ N H : ℝ → ℝ,
        Tendsto (fun t ↦ (N t - γ * (κ * t - H t)) / t) atTop (𝓝 0) →
        Tendsto (fun t ↦ (α * N t - δ * H t) / t) atTop (𝓝 0) →
        Tendsto (fun t ↦ N t / t) atTop (𝓝 (effectiveClearanceRate κ γ δ α)) ∧
          Tendsto (fun t ↦ H t / (κ * t)) atTop (𝓝 (α * γ / (α * γ + δ)))) ∧
      (expectedWait κ δ γ lam α =
          ENNReal.ofReal (α * γ + δ) / ENNReal.ofReal (κ * γ * δ - α * γ * lam - δ * lam) ∧
        (lam < effectiveClearanceRate κ γ δ α →
          ENNReal.ofReal (∫ w, w ∂waitlistTimeLaw κ δ γ lam α) = expectedWait κ δ γ lam α) ∧
        (expectedWait κ δ γ lam α = ⊤ ↔ effectiveClearanceRate κ γ δ α ≤ lam)) :=
  ⟨lemma_paradox_utilization hκ hδ hγ.le hlam hα.1,
    ⟨slotUtilization_eq_left_of_lt hκ hδ hγ.le hα.1,
      slotUtilization_eq_right_of_ge hκ hδ hγ.le hα.1⟩,
    fun _ _ hN hH ↦ asymptotic_offer_and_occupancy_limits hκ hδ hγ hα.1 hN hH,
    ⟨expectedWait_def κ δ γ lam α, mean_waitlistTimeLaw hδ hγ.le hα.1,
      expectedWait_eq_top_iff hδ hγ.le hα.1⟩⟩

/-- `ChildcareClassroom` specialization of `lemma_alpha_u_wait` for `1 ≤ c.slots`. -/
theorem lemma_alpha_u_wait_classroom {c : ChildcareClassroom} {α : ℝ}
    (hK : 1 ≤ c.slots) (hδ : 0 < c.departureRate) (hγ : 0 < c.offerRate)
    (hlam : 0 ≤ c.arrivalRate) (hα : α ∈ Set.Icc 0 1) :
    (slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate α =
          min (c.arrivalRate * α / c.maxRate)
            (α * c.offerRate / (α * c.offerRate + c.departureRate)) ∧
        0 ≤ slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate α ∧
        slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate α < 1) ∧
      ((c.arrivalRate < effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate α →
          slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate α =
            c.arrivalRate * α / c.maxRate) ∧
        (effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate α ≤ c.arrivalRate →
          slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate α =
            α * c.offerRate / (α * c.offerRate + c.departureRate))) ∧
      (∀ N H : ℝ → ℝ,
        Tendsto (fun t ↦ (N t - c.offerRate * ((c.slots : ℝ) * t - H t)) / t) atTop (𝓝 0) →
        Tendsto (fun t ↦ (α * N t - c.departureRate * H t) / t) atTop (𝓝 0) →
        Tendsto (fun t ↦ N t / t) atTop
            (𝓝 (effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate α)) ∧
          Tendsto (fun t ↦ H t / ((c.slots : ℝ) * t)) atTop
            (𝓝 (α * c.offerRate / (α * c.offerRate + c.departureRate)))) ∧
      (expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate α =
          ENNReal.ofReal (α * c.offerRate + c.departureRate) /
            ENNReal.ofReal ((c.slots : ℝ) * c.offerRate * c.departureRate -
              α * c.offerRate * c.arrivalRate - c.departureRate * c.arrivalRate) ∧
        (c.arrivalRate < effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate α →
          ENNReal.ofReal (∫ w, w ∂waitlistTimeLaw (c.slots : ℝ) c.departureRate c.offerRate
              c.arrivalRate α) =
            expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate α) ∧
        (expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate α = ⊤ ↔
          effectiveClearanceRate (c.slots : ℝ) c.offerRate c.departureRate α ≤
            c.arrivalRate)) := by
  have hκ : 0 < (c.slots : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)
  rw [ChildcareClassroom.maxRate_def]
  exact lemma_alpha_u_wait hκ hδ hγ hlam hα

/-- Branch form of `acceptanceOp` in terms of `max (μ_eff(α) - λ) 0`. -/
theorem acceptanceOp_eq_branchForm {κ δ γ lam p₀ θ α : ℝ} (hθ : 0 ≤ θ) :
    acceptanceOp κ δ γ lam p₀ θ α =
      p₀ * max (effectiveClearanceRate κ γ δ α - lam) 0 /
        (max (effectiveClearanceRate κ γ δ α - lam) 0 + θ) := by
  rcases lt_or_ge lam (effectiveClearanceRate κ γ δ α) with hlt | hge
  · rw [acceptanceOp_eq_div hθ hlt, max_eq_left (sub_pos.mpr hlt).le]
  · rw [acceptanceOp_eq_zero_of_ge hge, max_eq_right (sub_nonpos.mpr hge), mul_zero, zero_div]

private lemma branchForm_mono {p₀ θ u v : ℝ} (hp₀ : 0 < p₀) (hθ : 0 < θ) (hu : 0 ≤ u)
    (huv : u ≤ v) : p₀ * u / (u + θ) ≤ p₀ * v / (v + θ) := by
  have hv : 0 ≤ v := hu.trans huv
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [mul_pos hp₀ hθ]

/-- For `0 ≤ κ, γ` and `0 < δ`, `effectiveClearanceRate κ γ δ` is antitone on `[0, ∞)`. -/
theorem effectiveClearanceRate_antitoneOn {κ γ δ : ℝ}
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (hδ : 0 < δ) :
    AntitoneOn (effectiveClearanceRate κ γ δ) (Set.Ici 0) := by
  intro a ha b hb hab; rw [Set.mem_Ici] at ha hb
  rw [effectiveClearanceRate_def, effectiveClearanceRate_def]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- On `[0, ∞)`, `acceptanceOp` is both continuous and antitone in `α`. -/
theorem acceptanceOp_continuousOn_and_antitoneOn {κ δ γ lam p₀ θ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    ContinuousOn (acceptanceOp κ δ γ lam p₀ θ) (Set.Ici 0) ∧
      AntitoneOn (acceptanceOp κ δ γ lam p₀ θ) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun α ↦ p₀ * max (effectiveClearanceRate κ γ δ α - lam) 0 /
    (max (effectiveClearanceRate κ γ δ α - lam) 0 + θ)
  have heq : EqOn (acceptanceOp κ δ γ lam p₀ θ) g (Set.Ici 0) :=
    fun α _ ↦ acceptanceOp_eq_branchForm hθ.le
  have hcont_eff : ContinuousOn (effectiveClearanceRate κ γ δ) (Set.Ici 0) := by
    rw [show effectiveClearanceRate κ γ δ = fun α ↦ κ * γ * δ / (α * γ + δ) from
      funext (effectiveClearanceRate_def κ γ δ)]
    exact ContinuousOn.div continuousOn_const
      ((continuousOn_id.mul continuousOn_const).add continuousOn_const)
      fun α hα ↦ by rw [Set.mem_Ici] at hα; positivity
  have hcont_r :
      ContinuousOn (fun α ↦ max (effectiveClearanceRate κ γ δ α - lam) 0) (Set.Ici 0) :=
    ContinuousOn.sup (hcont_eff.sub continuousOn_const) continuousOn_const
  have hcont_g : ContinuousOn g (Set.Ici 0) :=
    ContinuousOn.div (continuousOn_const.mul hcont_r) (hcont_r.add continuousOn_const)
      fun α _ ↦ by linarith [le_max_right (effectiveClearanceRate κ γ δ α - lam) 0]
  have hanti_g : AntitoneOn g (Set.Ici 0) := fun a ha b hb hab ↦
    branchForm_mono hp₀ hθ (le_max_right _ _)
      (max_le_max (sub_le_sub_right (effectiveClearanceRate_antitoneOn hκ hγ hδ ha hb hab) lam)
        le_rfl)
  exact ⟨hcont_g.congr heq, hanti_g.congr heq.symm⟩

/-- Existence and uniqueness of the fixed point `α = acceptanceOp ... α` on `[0, ∞)`. -/
theorem existsUnique_acceptanceOp_fixedPoint {κ δ γ lam p₀ θ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    ∃! α, 0 ≤ α ∧ α = acceptanceOp κ δ γ lam p₀ θ α := by
  obtain ⟨hcont, hanti⟩ := acceptanceOp_continuousOn_and_antitoneOn hκ hδ hγ hp₀ hθ
  let f : ℝ → ℝ := fun α ↦ α - acceptanceOp κ δ γ lam p₀ θ α
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hp₀.le
    (continuousOn_id.sub (hcont.mono Icc_subset_Ici_self))
    ⟨by simp [acceptanceOp_nonneg hp₀.le], (by simp [f, acceptanceOp_lt hp₀ hθ] : 0 < f p₀).le⟩
  have hα_fp : α = acceptanceOp κ δ γ lam p₀ θ α := sub_eq_zero.mp hα_eq
  refine ⟨α, ⟨hα_mem.1, hα_fp⟩, fun β ⟨hβ0, hβ_fp⟩ ↦ ?_⟩; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [hanti hβ0 hα_mem.1 hlt.le]
  · linarith [hanti hα_mem.1 hβ0 hlt.le]

/-- Equivalence with the `ENNReal` wait fixed-point equation `α = p₀ / (1 + θ * W(α))`. -/
theorem existsUnique_wait_fixedPoint {κ δ γ lam p₀ θ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    ∃! α, 0 ≤ α ∧
      α = (ENNReal.ofReal p₀ / (1 + ENNReal.ofReal θ * expectedWait κ δ γ lam α)).toReal := by
  have heq : ∀ α, 0 ≤ α → (α = acceptanceOp κ δ γ lam p₀ θ α ↔
      α = (ENNReal.ofReal p₀ / (1 + ENNReal.ofReal θ * expectedWait κ δ γ lam α)).toReal) :=
    fun α hα ↦ by rw [acceptanceOp_eq_ennreal hp₀.le hθ hδ hγ hα]
  obtain ⟨α, ⟨hα0, hα⟩, huniq⟩ := existsUnique_acceptanceOp_fixedPoint hκ hδ hγ hp₀ hθ
  exact ⟨α, ⟨hα0, (heq α hα0).mp hα⟩, fun β ⟨hβ0, hβ⟩ ↦ huniq β ⟨hβ0, (heq β hβ0).mpr hβ⟩⟩

/-- Unique equilibrium acceptance probability `α*` on `0 ≤ κ`, `0 < δ, γ, lam, p₀, θ`. -/
def alphaStar (κ δ γ lam p₀ θ : ℝ) : ℝ :=
  if h : 0 ≤ κ ∧ 0 < δ ∧ 0 < γ ∧ 0 < lam ∧ 0 < p₀ ∧ 0 < θ then
    (existsUnique_acceptanceOp_fixedPoint
      (lam := lam) h.1 h.2.1 h.2.2.1.le h.2.2.2.2.1 h.2.2.2.2.2).choose
  else 0

theorem alphaStar_def (κ δ γ lam p₀ θ : ℝ) : alphaStar κ δ γ lam p₀ θ =
    if h : 0 ≤ κ ∧ 0 < δ ∧ 0 < γ ∧ 0 < lam ∧ 0 < p₀ ∧ 0 < θ then
      (existsUnique_acceptanceOp_fixedPoint
        (lam := lam) h.1 h.2.1 h.2.2.1.le h.2.2.2.2.1 h.2.2.2.2.2).choose
    else 0 := rfl

/-- `alphaStar` is nonnegative on all parameter tuples. -/
theorem alphaStar_nonneg (κ δ γ lam p₀ θ : ℝ) : 0 ≤ alphaStar κ δ γ lam p₀ θ := by
  rw [alphaStar_def]; split_ifs with h
  · exact (existsUnique_acceptanceOp_fixedPoint
      (lam := lam) h.1 h.2.1 h.2.2.1.le h.2.2.2.2.1 h.2.2.2.2.2).choose_spec.1.1
  · exact le_rfl

/-- `alphaStar` satisfies `α* = acceptanceOp ... α*` on its domain. -/
theorem alphaStar_eq_acceptanceOp {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    alphaStar κ δ γ lam p₀ θ = acceptanceOp κ δ γ lam p₀ θ (alphaStar κ δ γ lam p₀ θ) := by
  rw [alphaStar_def]; split_ifs with h
  · exact (existsUnique_acceptanceOp_fixedPoint
      (lam := lam) h.1 h.2.1 h.2.2.1.le h.2.2.2.2.1 h.2.2.2.2.2).choose_spec.1.2
  · exfalso; exact h ⟨hκ, hδ, hγ, hlam, hp₀, hθ⟩

/-- `alphaStar` is strictly less than `p₀`. -/
theorem alphaStar_lt_p₀ {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) : alphaStar κ δ γ lam p₀ θ < p₀ := by
  rw [alphaStar_eq_acceptanceOp hκ hδ hγ hlam hp₀ hθ]; exact acceptanceOp_lt hp₀ hθ

/-- Equilibrium acceptance probability `alphaStar` lies in `[0, p₀)`. -/
theorem alphaStar_mem_Ico {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) : alphaStar κ δ γ lam p₀ θ ∈ Set.Ico 0 p₀ :=
  ⟨alphaStar_nonneg _ _ _ _ _ _, alphaStar_lt_p₀ hκ hδ hγ hlam hp₀ hθ⟩

/-- When `p₀ ≤ 1`, `alphaStar` lies in `[0, 1]`. -/
theorem alphaStar_mem_Icc {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) (hθ : 0 < θ) :
    alphaStar κ δ γ lam p₀ θ ∈ Set.Icc 0 1 :=
  ⟨alphaStar_nonneg _ _ _ _ _ _, (alphaStar_lt_p₀ hκ hδ hγ hlam hp₀ hθ).le.trans hp₁⟩

/-- `alphaStar` satisfies `α* = p₀ / (1 + θ * W(α*))`. -/
theorem alphaStar_eq_ennreal {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) : alphaStar κ δ γ lam p₀ θ =
      (ENNReal.ofReal p₀ /
        (1 + ENNReal.ofReal θ * expectedWait κ δ γ lam (alphaStar κ δ γ lam p₀ θ))).toReal := by
  rw [← acceptanceOp_eq_ennreal hp₀.le hθ hδ hγ.le (alphaStar_nonneg κ δ γ lam p₀ θ)]
  exact alphaStar_eq_acceptanceOp hκ hδ hγ hlam hp₀ hθ

/-- Uniqueness of `alphaStar` among nonnegative fixed points of `acceptanceOp`. -/
theorem alphaStar_unique {κ δ γ lam p₀ θ α : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hα₀ : 0 ≤ α)
    (hα : α = acceptanceOp κ δ γ lam p₀ θ α) : α = alphaStar κ δ γ lam p₀ θ :=
  (existsUnique_acceptanceOp_fixedPoint hκ hδ hγ.le hp₀ hθ).unique ⟨hα₀, hα⟩
    ⟨alphaStar_nonneg _ _ _ _ _ _, alphaStar_eq_acceptanceOp hκ hδ hγ hlam hp₀ hθ⟩

/-- Uniqueness of `alphaStar` among nonnegative solutions of `α = p₀ / (1 + θ * W(α))`. -/
theorem alphaStar_unique_of_ennreal {κ δ γ lam p₀ θ α : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hα₀ : 0 ≤ α)
    (hα : α = (ENNReal.ofReal p₀ / (1 + ENNReal.ofReal θ * expectedWait κ δ γ lam α)).toReal) :
    α = alphaStar κ δ γ lam p₀ θ := by
  rw [← acceptanceOp_eq_ennreal hp₀.le hθ hδ hγ.le hα₀] at hα
  exact alphaStar_unique hκ hδ hγ hlam hp₀ hθ hα₀ hα

/-- **Endogenous Acceptance Fixed Point**: `alphaStar` is the unique nonnegative fixed point of
`acceptanceOp`, equivalently the unique nonnegative solution to
`α = p₀ / (1 + θ * expectedWait κ δ γ lam α)`, and satisfies `alphaStar < p₀`. -/
theorem thm_fixed_point {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    (0 ≤ alphaStar κ δ γ lam p₀ θ ∧
      alphaStar κ δ γ lam p₀ θ =
        acceptanceOp κ δ γ lam p₀ θ (alphaStar κ δ γ lam p₀ θ) ∧
      (∀ α, 0 ≤ α → α = acceptanceOp κ δ γ lam p₀ θ α → α = alphaStar κ δ γ lam p₀ θ)) ∧
    (alphaStar κ δ γ lam p₀ θ =
      (ENNReal.ofReal p₀ /
        (1 + ENNReal.ofReal θ * expectedWait κ δ γ lam (alphaStar κ δ γ lam p₀ θ))).toReal ∧
      (∀ α, 0 ≤ α →
        α = (ENNReal.ofReal p₀ / (1 + ENNReal.ofReal θ * expectedWait κ δ γ lam α)).toReal →
          α = alphaStar κ δ γ lam p₀ θ)) ∧
    alphaStar κ δ γ lam p₀ θ < p₀ :=
  ⟨⟨alphaStar_nonneg _ _ _ _ _ _, alphaStar_eq_acceptanceOp hκ hδ hγ hlam hp₀ hθ,
    fun _ hα₀ hα ↦ alphaStar_unique hκ hδ hγ hlam hp₀ hθ hα₀ hα⟩,
   ⟨alphaStar_eq_ennreal hκ hδ hγ hlam hp₀ hθ,
    fun _ hα₀ hα ↦ alphaStar_unique_of_ennreal hκ hδ hγ hlam hp₀ hθ hα₀ hα⟩,
   alphaStar_lt_p₀ hκ hδ hγ hlam hp₀ hθ⟩

/-- `ChildcareClassroom` specialization of `thm_fixed_point` for `1 ≤ c.slots`. -/
theorem thm_fixed_point_classroom {c : ChildcareClassroom} (hK : 1 ≤ c.slots)
    (hδ : 0 < c.departureRate) (hγ : 0 < c.offerRate) (hlam : 0 < c.arrivalRate)
    (hp₀ : 0 < c.initAcceptProb) (hθ : 0 < c.impatienceRate) :
    (0 ≤ alphaStar (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
        c.initAcceptProb c.impatienceRate ∧
      alphaStar (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
          c.initAcceptProb c.impatienceRate =
        acceptanceOp (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
          c.initAcceptProb c.impatienceRate
          (alphaStar (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
            c.initAcceptProb c.impatienceRate) ∧
      (∀ α, 0 ≤ α →
        α = acceptanceOp (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
          c.initAcceptProb c.impatienceRate α →
        α = alphaStar (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
          c.initAcceptProb c.impatienceRate)) ∧
    (alphaStar (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
        c.initAcceptProb c.impatienceRate =
      (ENNReal.ofReal c.initAcceptProb /
        (1 + ENNReal.ofReal c.impatienceRate *
          expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
            (alphaStar (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
              c.initAcceptProb c.impatienceRate))).toReal ∧
      (∀ α, 0 ≤ α →
        α = (ENNReal.ofReal c.initAcceptProb /
          (1 + ENNReal.ofReal c.impatienceRate *
            expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate α)).toReal →
        α = alphaStar (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
          c.initAcceptProb c.impatienceRate)) ∧
    alphaStar (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
      c.initAcceptProb c.impatienceRate < c.initAcceptProb :=
  thm_fixed_point (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)).le hδ hγ hlam hp₀ hθ

/-- Regime dichotomy for `alphaStar`: positive and finite wait when `λ < κ * γ`, and `0` with
infinite wait when `κ * γ ≤ λ`. -/
theorem lemma_alpha_star {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    (lam < κ * γ → 0 < alphaStar κ δ γ lam p₀ θ ∧
      alphaStar κ δ γ lam p₀ θ < δ * (κ * γ - lam) / (lam * γ) ∧
      lam < effectiveClearanceRate κ γ δ (alphaStar κ δ γ lam p₀ θ) ∧
      expectedWait κ δ γ lam (alphaStar κ δ γ lam p₀ θ) < ⊤) ∧
    (κ * γ ≤ lam → alphaStar κ δ γ lam p₀ θ = 0 ∧
      effectiveClearanceRate κ γ δ (alphaStar κ δ γ lam p₀ θ) ≤ lam ∧
      expectedWait κ δ γ lam (alphaStar κ δ γ lam p₀ θ) = ⊤) := by
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · have h0 : lam < effectiveClearanceRate κ γ δ 0 := by
      simpa only [effectiveClearanceRate_zero _ _ hδ.ne'] using hlt
    have hpos0 : 0 < acceptanceOp κ δ γ lam p₀ θ 0 := by
      rw [acceptanceOp_eq_div hθ.le h0]
      exact div_pos (mul_pos hp₀ (sub_pos.mpr h0)) (add_pos (sub_pos.mpr h0) hθ)
    have hα_pos : 0 < alphaStar κ δ γ lam p₀ θ :=
      lt_of_le_of_ne (alphaStar_nonneg _ _ _ _ _ _) fun h0' ↦ by
        have hfp := alphaStar_eq_acceptanceOp hκ hδ hγ hlam hp₀ hθ; rw [← h0'] at hfp; linarith
    have hlam_lt : lam < effectiveClearanceRate κ γ δ (alphaStar κ δ γ lam p₀ θ) := by
      by_contra! hle; have h0' := acceptanceOp_eq_zero_of_ge (p₀ := p₀) (θ := θ) hle
      rw [← alphaStar_eq_acceptanceOp hκ hδ hγ hlam hp₀ hθ] at h0'; linarith
    have hcrit : alphaStar κ δ γ lam p₀ θ < δ * (κ * γ - lam) / (lam * γ) := by
      rw [effectiveClearanceRate_def, lt_div_iff₀ (by positivity)] at hlam_lt
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    exact ⟨hα_pos, hcrit, hlam_lt, (expectedWait_lt_top_iff hδ hγ.le hα_pos.le).2 hlam_lt⟩
  · have h0_ge : effectiveClearanceRate κ γ δ 0 ≤ lam := by
      simpa only [effectiveClearanceRate_zero _ _ hδ.ne'] using hge
    have hα0 := (alphaStar_unique hκ hδ hγ hlam hp₀ hθ le_rfl
      (acceptanceOp_eq_zero_of_ge h0_ge).symm).symm
    have hμ0 : effectiveClearanceRate κ γ δ (alphaStar κ δ γ lam p₀ θ) ≤ lam := by
      rwa [hα0, effectiveClearanceRate_zero _ _ hδ.ne']
    exact ⟨hα0, hμ0, expectedWait_eq_top hδ hγ.le (alphaStar_nonneg _ _ _ _ _ _) hμ0⟩

/-- Fixed-point rate identity `λ + θ * α* / (p₀ - α*) = μ_eff(α*)` when `λ < κ * γ`. -/
theorem rate_eq_effectiveClearanceRate_alphaStar {κ δ γ lam p₀ θ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ)
    (hlt : lam < κ * γ) : lam + θ * alphaStar κ δ γ lam p₀ θ / (p₀ - alphaStar κ δ γ lam p₀ θ) =
      effectiveClearanceRate κ γ δ (alphaStar κ δ γ lam p₀ θ) := by
  obtain ⟨_, _, hlam_lt, _⟩ := (lemma_alpha_star hκ hδ hγ hlam hp₀ hθ).1 hlt
  have hfp := alphaStar_eq_acceptanceOp hκ hδ hγ hlam hp₀ hθ
  rw [acceptanceOp_eq_div hθ.le hlam_lt] at hfp
  have hsub := (sub_pos.mpr (alphaStar_lt_p₀ hκ hδ hγ hlam hp₀ hθ)).ne'
  have hr := sub_pos.mpr hlam_lt; have h1 := (eq_div_iff (by positivity)).mp hfp
  field_simp [hsub]; linarith

/-- In the regime `λ < κ * γ`, `W(α*) = ENNReal.ofReal ((p₀ / α* - 1) / θ)`. -/
theorem expectedWait_alphaStar_of_lt {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlt : lam < κ * γ) :
    expectedWait κ δ γ lam (alphaStar κ δ γ lam p₀ θ) =
      ENNReal.ofReal ((p₀ / alphaStar κ δ γ lam p₀ θ - 1) / θ) := by
  obtain ⟨hα_pos, _, hlam_lt, _⟩ := (lemma_alpha_star hκ hδ hγ hlam hp₀ hθ).1 hlt
  have hrate := rate_eq_effectiveClearanceRate_alphaStar hκ hδ hγ hlam hp₀ hθ hlt
  have hsub := (sub_pos.mpr (alphaStar_lt_p₀ hκ hδ hγ hlam hp₀ hθ)).ne'
  rw [expectedWait_eq_ofReal hδ hγ.le hα_pos.le hlam_lt]; congr 1
  rw [← hrate]; field_simp [hsub, hα_pos.ne', hθ.ne']; ring

/-- Real-valued closed form `(W(α*)).toReal = (p₀ / α* - 1) / θ` when `λ < κ * γ`. -/
theorem expectedWait_toReal_alphaStar_of_lt {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlt : lam < κ * γ) :
    (expectedWait κ δ γ lam (alphaStar κ δ γ lam p₀ θ)).toReal =
      (p₀ / alphaStar κ δ γ lam p₀ θ - 1) / θ := by
  obtain ⟨hα_pos, _, _, _⟩ := (lemma_alpha_star hκ hδ hγ hlam hp₀ hθ).1 hlt
  have h1 := (one_lt_div hα_pos).2 (alphaStar_lt_p₀ hκ hδ hγ hlam hp₀ hθ)
  rw [expectedWait_alphaStar_of_lt hκ hδ hγ hlam hp₀ hθ hlt,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr h1.le) hθ.le)]

/-- **Amplified Phantom Paradox**: `W(α*) ≤ W(p₀)` while `U(α*) < U(p₀)`. -/
theorem prop_amplified_paradox {κ δ γ lam p₀ θ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    expectedWait κ δ γ lam (alphaStar κ δ γ lam p₀ θ) ≤ expectedWait κ δ γ lam p₀ ∧
      slotUtilization κ δ γ lam (alphaStar κ δ γ lam p₀ θ) < slotUtilization κ δ γ lam p₀ := by
  have hα0 := alphaStar_nonneg κ δ γ lam p₀ θ
  have hlt_p₀ := alphaStar_lt_p₀ hκ.le hδ hγ hlam hp₀ hθ
  refine ⟨?_, slotUtilization_strictMonoOn_alpha hκ hδ hγ hlam hα0 hp₀.le hlt_p₀⟩
  rcases lt_or_ge lam (effectiveClearanceRate κ γ δ p₀) with hlt | hge
  · have hμ_lt := effectiveClearanceRate_strictAntiOn hκ hγ hδ hα0 hp₀.le hlt_p₀
    rw [expectedWait_eq_ofReal hδ hγ.le hα0 (hlt.trans hμ_lt),
      expectedWait_eq_ofReal hδ hγ.le hp₀.le hlt]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ (sub_pos.mpr hlt) (sub_le_sub_right hμ_lt.le lam))
  · rw [expectedWait_eq_top hδ hγ.le hp₀.le hge]; exact le_top

/-- `ChildcareClassroom` specialization of `prop_amplified_paradox` for `1 ≤ c.slots`. -/
theorem prop_amplified_paradox_classroom {c : ChildcareClassroom} (hK : 1 ≤ c.slots)
    (hδ : 0 < c.departureRate) (hγ : 0 < c.offerRate) (hlam : 0 < c.arrivalRate)
    (hp₀ : 0 < c.initAcceptProb) (hθ : 0 < c.impatienceRate) :
    expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
        (alphaStar (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
          c.initAcceptProb c.impatienceRate) ≤
        expectedWait (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb ∧
      slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
          (alphaStar (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
            c.initAcceptProb c.impatienceRate) <
        slotUtilization (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
          c.initAcceptProb :=
  prop_amplified_paradox (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK))
    hδ hγ hlam hp₀ hθ

end Papers.arxiv_2610_12732
