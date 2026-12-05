module

/- Source paper attribution (adapted work):
   Adapted from: Guy Blachar, Jonathan Hermon and Justin Salez, "Cutoff on abelian groups",
   arXiv:2611.23180 (v1), https://arxiv.org/abs/2611.23180.
   Copyright (c) 2026 Guy Blachar, Jonathan Hermon and Justin Salez,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2611_23180.VarentropyWindow

import Mathlib.Algebra.Group.Shrink
import Mathlib.Analysis.Calculus.MeanValue

/-!
# IDI Mixing-Window Estimate and Cutoff Criteria for Abelian Walks

Riccati/MVT integration of the universal IDI (`\label{IDI:wmix}`), the mixing-window upper bound
(`Theorem 1` / `\label{th:wmix}`), the general cutoff criterion (`Corollary 1` /
`\label{co:cutoff}`), necessity of the gap-times-mixing product condition, and the sharp
sparse-walk cutoff equivalence (`Corollary 2` / `\label{co:sparse}`).

## Main declarations

- `ProbabilityTheory.abelianWalkMixTime_pos_of_lt_half`: positivity of `t_mix(ε)` for `ε < 1 / 2`
  on nontrivial finite abelian groups.
- `ProbabilityTheory.abelianWalkMixWindow_mul_cube_le_idi`: IDI mixing-window estimate
  (`\label{IDI:wmix}`), in both `sSup` and endpoint forms.
- `ProbabilityTheory.abelianWalkMixWindow_le_wmixBound`: **Theorem 1** (`\label{th:wmix}`).
- `ProbabilityTheory.abelianWalkHasCutoff_of_spectralGap_mul_stdMixTime_div_log`:
  **Corollary 1** (`\label{co:cutoff}`).
- `ProbabilityTheory.tendsto_spectralGap_mul_stdMixTime_of_abelianWalkHasCutoff`:
  necessity of `gap * t_mix → ∞` for cutoff.
- `ProbabilityTheory.abelianWalkHasCutoff_iff_product_of_sparse`:
  **Corollary 2** (`\label{co:sparse}`).

## Source correspondence

Corresponds to Section 1.1–1.2 (`Theorem 1` / `\label{th:wmix}`, `Corollary 1` /
`\label{co:cutoff}`, `Corollary 2` / `\label{co:sparse}`) and Section 2.1 (`\label{IDI:wmix}` and
the deduction of `Theorem 1` from `Theorem 3`) of Guy Blachar, Jonathan Hermon, and Justin Salez,
*Cutoff on abelian groups* (`arXiv:2611.23180v1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped BigOperators ENNReal NNReal Matrix Topology

open ProbabilityTheory

namespace Papers.arxiv_2611_23180

/-! ### 1. Riccati / MVT integration of the universal IDI (`\label{IDI:wmix}`) -/

section IDIIntegration

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Positivity of the mixing time `t_mix(ε)` for `0 < ε < 1 / 2` on a nontrivial finite abelian
group. -/
theorem abelianWalkMixTime_pos_of_lt_half [DecidableEq G] [Nontrivial G]
    {μ : G → ℝ} (hμ : IsProbDist μ) (hirr : IsIrreducibleAbelianWalk μ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) :
    0 < abelianWalkMixTime μ ε := by
  refine lt_of_le_of_ne (abelianWalkMixTime_nonneg μ ε) ?_
  intro h0
  have hle := abelianWalkDist_abelianWalkMixTime_le hμ hirr hε₀
  rw [← h0, abelianWalkDist_zero] at hle
  have hcard : (2 : ℝ) ≤ Fintype.card G := by
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hinv : (Fintype.card G : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hcard
  linarith

omit [AddCommGroup G] in
/-- Supremum of the IDI rate function on `[t₁, t₂]` (`0 ≤ t₁ ≤ t₂`, `0 < t₂`)
equals its value at the right endpoint `t₂`. -/
theorem sSup_psi_Icc_eq {μ : G → ℝ} (hμ : IsProbDist μ)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : 0 < t₂) :
    sSup ((fun t ↦ 550 * t *
        max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t)))) '' Set.Icc t₁ t₂) =
      550 * t₂ * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t₂))) := by
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  let _instProb : IsProbabilityMeasure (abelianProbMeasure hμ) :=
    PMF.toMeasure.isProbabilityMeasure _
  have hmono : MonotoneOn (psiIDI (abelianProbMeasure hμ)) (Set.Ioi 0) :=
    monotoneOn_psiIDI (abelianProbMeasure hμ)
  have htop_pos :
      0 < 550 * t₂ * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t₂))) :=
    mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hpt : ∀ t ∈ Set.Icc t₁ t₂,
      550 * t * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t))) ≤
        550 * t₂ * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t₂))) := by
    rintro t ⟨ht_ge, ht_le⟩
    have ht_nn : 0 ≤ t := ht₁.trans ht_ge
    rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
    · simpa using htop_pos.le
    · rw [← psiIDI_abelianProbMeasure hμ t, ← psiIDI_abelianProbMeasure hμ t₂]
      exact hmono ht_pos ht₂ ht_le
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, t₂, ⟨ht₁₂, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hpt t ht
  · refine le_csSup ?_ ⟨t₂, ⟨ht₁₂, le_rfl⟩, rfl⟩
    refine ⟨550 * t₂ * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t₂))), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hpt t ht

omit [AddCommGroup G] in
/-- Supremum of the IDI rate function on `[t₁, t₂] ∩ (0, ∞)` (`t₁ ≤ t₂`, `0 < t₂`)
equals its value at `t₂`. -/
theorem sSup_psi_Icc_inter_Ioi_eq {μ : G → ℝ} (hμ : IsProbDist μ)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₂ : 0 < t₂) :
    sSup ((fun t ↦ 550 * t *
        max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t)))) ''
        (Set.Icc t₁ t₂ ∩ Set.Ioi 0)) =
      550 * t₂ * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t₂))) := by
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  let _instProb : IsProbabilityMeasure (abelianProbMeasure hμ) :=
    PMF.toMeasure.isProbabilityMeasure _
  have hmono : MonotoneOn (psiIDI (abelianProbMeasure hμ)) (Set.Ioi 0) :=
    monotoneOn_psiIDI (abelianProbMeasure hμ)
  have hpt : ∀ t ∈ Set.Icc t₁ t₂ ∩ Set.Ioi 0,
      550 * t * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t))) ≤
        550 * t₂ * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t₂))) := by
    rintro t ⟨⟨_, ht_le⟩, ht_pos⟩
    rw [← psiIDI_abelianProbMeasure hμ t, ← psiIDI_abelianProbMeasure hμ t₂]
    exact hmono ht_pos ht₂ ht_le
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, t₂, ⟨⟨ht₁₂, le_rfl⟩, ht₂⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hpt t ht
  · refine le_csSup ?_ ⟨t₂, ⟨⟨ht₁₂, le_rfl⟩, ht₂⟩, rfl⟩
    refine ⟨550 * t₂ * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t₂))), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hpt t ht

private lemma abelianWalkEntropy_monotoneOn [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ) :
    MonotoneOn (abelianWalkEntropy μ) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hmono_pos : ∀ δ : ℝ, 0 < δ → δ < b - a →
        abelianWalkEntropy μ (a + δ) ≤ abelianWalkEntropy μ b := by
      intro δ hδ0 hδb
      have ha_pos : 0 < a + δ := by linarith
      have hsub_le : a + δ ≤ b := by linarith
      have hderiv_nn : ∀ x ∈ interior (Set.Icc (a + δ) b),
          HasDerivWithinAt (abelianWalkEntropy μ) (deriv (abelianWalkEntropy μ) x)
            (interior (Set.Icc (a + δ) b)) x ∧
            0 ≤ deriv (abelianWalkEntropy μ) x := fun x hx ↦ by
        have hx_oo : x ∈ Set.Ioo (a + δ) b := by simpa only [interior_Icc] using hx
        have hx_pos : 0 < x := lt_trans ha_pos hx_oo.1
        have hd := abelianWalkEntropy_hasDerivAt hμ hx_pos
        have hd' : HasDerivAt (abelianWalkEntropy μ) (deriv (abelianWalkEntropy μ) x) x := by
          rwa [← hd.deriv] at hd
        exact ⟨hd'.hasDerivWithinAt, deriv_abelianWalkEntropy_nonneg hμ hx_pos⟩
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (a + δ) b)
        (continuous_abelianWalkEntropy μ).continuousOn
        (fun x hx ↦ (hderiv_nn x hx).1) (fun x hx ↦ (hderiv_nn x hx).2)
      exact hmono (Set.left_mem_Icc.mpr hsub_le) (Set.right_mem_Icc.mpr hsub_le) hsub_le
    by_contra! hgt
    let η := abelianWalkEntropy μ a - abelianWalkEntropy μ b
    have hη : 0 < η := sub_pos.mpr hgt
    have hcont : ContinuousAt (abelianWalkEntropy μ) a :=
      (continuous_abelianWalkEntropy μ).continuousAt
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (half_pos hη)
    let δ := min ((b - a) / 2) (ρ / 2)
    have hδ0 : 0 < δ := lt_min (half_pos (sub_pos.mpr hlt)) (half_pos hρ_pos)
    have hδb : δ < b - a := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hlt))
    have hδρ : dist (a + δ) a < ρ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]
      exact (min_le_right _ _).trans_lt (half_lt_self hρ_pos)
    have hdist := hρ hδρ
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hmono_pos δ hδ0 hδb]

private lemma kl_to_uniform_le_of_ge_mixTime [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    (hirr : IsIrreducibleAbelianWalk μ) {ε t : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2)
    (ht : 0 ≤ t) (ht_ge : abelianWalkMixTime μ (1 - ε) ≤ t) :
    Real.log (Fintype.card G : ℝ) - abelianWalkEntropy μ t ≤
      Real.log (2 / ε) + Real.sqrt (2 * abelianWalkVarentropy hμ ht / ε) := by
  have htv : abelianWalkDist μ t ≤ 1 - ε :=
    (abelianWalkMixTime_le_iff hμ hirr (by linarith) ht).mp ht_ge
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  let μt := abelianWalkMeasure hμ ht
  let π := @PMF.toMeasure G ⊤ (PMF.uniformFintype G)
  let _instProb_t : IsProbabilityMeasure μt := PMF.toMeasure.isProbabilityMeasure _
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hμt_real : ∀ x : G, μt.real {x} = abelianWalkLaw μ t x := fun x ↦
    abelianWalkMeasure_real_singleton hμ ht x
  have hπ_real : ∀ x : G, π.real {x} = (Fintype.card G : ℝ)⁻¹ := fun x ↦ by
    rw [Measure.real,
      (PMF.uniformFintype G).toMeasure_apply_singleton x (measurableSet_singleton x),
      PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hπ_pos : ∀ x : G, 0 < π.real {x} := fun x ↦ by
    rw [hπ_real]; exact inv_pos.mpr hcard
  have htv' : (1 / 2 : ℝ) * ∑ x : G, |μt.real {x} - π.real {x}| ≤ 1 - ε := by
    rw [abelianWalkDist_def, tvDistVec_apply] at htv
    convert htv using 3 with x
    rw [hμt_real x, hπ_real x, TauCeti.uniformProb_apply]
  have hkl := InformationTheory.kl_le_log_add_sqrt_relVarentropy μt π hπ_pos hε₀
    (by linarith) htv'
  have hrel : @InformationTheory.relVarentropy G ⊤ μt π = abelianWalkVarentropy hμ ht :=
    (abelianWalkVarentropy_eq_relVarentropy hμ ht).symm
  rw [hrel] at hkl
  have hsum_kl : (∑ x : G, μt.real {x} * Real.log (μt.real {x} / π.real {x})) =
      Real.log (Fintype.card G : ℝ) - abelianWalkEntropy μ t := by
    simp_rw [hμt_real, hπ_real]
    exact kl_uniform_eq_log_card_sub_entropy hμ ht
  linarith

private lemma idi_phase1_bound [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ)
    (hirr : IsIrreducibleAbelianWalk μ) {ε M h s₁ s₂ : ℝ}
    (hε₀ : 0 < ε) (hε : ε < 1 / 2) (hM_pos : 0 < M) (hh_pos : 0 < h)
    (ht₁_nn : abelianWalkMixTime μ (1 - ε) ≤ s₁)
    (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ abelianWalkMixTime μ ε)
    (hv_bound : ∀ t : ℝ, (ht : 0 < t) → t ≤ abelianWalkMixTime μ ε →
      abelianWalkVarentropy hμ ht.le ≤ M * deriv (abelianWalkEntropy μ) t)
    (hu_s₂ :
      Real.log (2 / ε) + h ≤ Real.log (Fintype.card G : ℝ) - abelianWalkEntropy μ s₂) :
    s₂ - s₁ ≤ 2 * M / (ε * h) := by
  rcases eq_or_lt_of_le hs₁₂ with rfl | hs₁₂_lt
  · rw [sub_self]; positivity
  · set a₁ : ℝ := Real.log (2 / ε)
    let u : ℝ → ℝ := fun t ↦ Real.log (Fintype.card G : ℝ) - abelianWalkEntropy μ t
    have hu_cont : Continuous u := continuous_const.sub (continuous_abelianWalkEntropy μ)
    have hu_anti : AntitoneOn u (Set.Ici 0) := fun a ha b hb hab ↦
      sub_le_sub_left (abelianWalkEntropy_monotoneOn hμ ha hb hab) _
    have hs₁_nn : 0 ≤ s₁ := (abelianWalkMixTime_nonneg μ (1 - ε)).trans ht₁_nn
    have hstep : ∀ δ : ℝ, 0 < δ → δ < s₂ - s₁ →
        (ε / (2 * M)) * (s₂ - (s₁ + δ)) ≤ 1 / h := by
      intro δ hδ0 hδ_lt
      have ha_pos : 0 < s₁ + δ := by linarith
      have hsub_le : s₁ + δ ≤ s₂ := by linarith
      have hu_gt_a₁ : ∀ t ∈ Set.Icc (s₁ + δ) s₂, 0 < u t - a₁ := fun t ht ↦ by
        have ht_ge : 0 ≤ t := ha_pos.le.trans ht.1
        have hu_ge : u s₂ ≤ u t := hu_anti ht_ge (ht_ge.trans ht.2) ht.2
        linarith
      let G_fn : ℝ → ℝ := fun t ↦ (u t - a₁)⁻¹ - (ε / (2 * M)) * t
      have hG_cont : ContinuousOn G_fn (Set.Icc (s₁ + δ) s₂) :=
        (ContinuousOn.inv₀ (hu_cont.continuousOn.sub continuousOn_const)
          fun t ht ↦ (hu_gt_a₁ t ht).ne').sub (continuousOn_const.mul continuousOn_id)
      have hG_deriv : ∀ t ∈ interior (Set.Icc (s₁ + δ) s₂),
          HasDerivWithinAt G_fn
            ((deriv (abelianWalkEntropy μ) t) / (u t - a₁) ^ 2 - ε / (2 * M))
            (interior (Set.Icc (s₁ + δ) s₂)) t := fun t ht ↦ by
        have ht_oo : t ∈ Set.Ioo (s₁ + δ) s₂ := by simpa only [interior_Icc] using ht
        have ht_pos : 0 < t := lt_trans ha_pos ht_oo.1
        have hu_ne : u t - a₁ ≠ 0 := (hu_gt_a₁ t (Set.Ioo_subset_Icc_self ht_oo)).ne'
        have hd := abelianWalkEntropy_hasDerivAt hμ ht_pos
        have hd' : HasDerivAt (abelianWalkEntropy μ) (deriv (abelianWalkEntropy μ) t) t := by
          rwa [← hd.deriv] at hd
        have hu_d : HasDerivAt (fun τ ↦ u τ - a₁) (- deriv (abelianWalkEntropy μ) t) t := by
          simpa [u] using ((hasDerivAt_const t (Real.log (Fintype.card G : ℝ))).sub hd').sub_const
            a₁
        have hinv : HasDerivAt (fun τ ↦ (u τ - a₁)⁻¹)
            (- (- deriv (abelianWalkEntropy μ) t) / (u t - a₁) ^ 2) t := hu_d.inv hu_ne
        have hlin : HasDerivAt (fun τ ↦ (ε / (2 * M)) * τ) (ε / (2 * M)) t := by
          simpa using (hasDerivAt_id t).const_mul (ε / (2 * M))
        have htot := hinv.sub hlin
        rw [neg_neg] at htot
        exact htot.hasDerivWithinAt
      have hG_nonneg : ∀ t ∈ interior (Set.Icc (s₁ + δ) s₂),
          0 ≤ (deriv (abelianWalkEntropy μ) t) / (u t - a₁) ^ 2 -
            ε / (2 * M) := fun t ht ↦ by
        have ht_oo : t ∈ Set.Ioo (s₁ + δ) s₂ := by simpa only [interior_Icc] using ht
        have ht_pos : 0 < t := lt_trans ha_pos ht_oo.1
        have ht_ge_t₁ : abelianWalkMixTime μ (1 - ε) ≤ t := by linarith [ht_oo.1]
        have ht_le_t₂ : t ≤ abelianWalkMixTime μ ε := by linarith [ht_oo.2]
        have hu_pos : 0 < u t - a₁ := hu_gt_a₁ t (Set.Ioo_subset_Icc_self ht_oo)
        have hkl := kl_to_uniform_le_of_ge_mixTime hμ hirr hε₀ hε ht_pos.le ht_ge_t₁
        have hsq1 : (u t - a₁) ^ 2 ≤ 2 * abelianWalkVarentropy hμ ht_pos.le / ε := by
          have h1 : u t - a₁ ≤ Real.sqrt (2 * abelianWalkVarentropy hμ ht_pos.le / ε) := by
            dsimp only [u, a₁] at *; linarith
          calc (u t - a₁) ^ 2
              ≤ (Real.sqrt (2 * abelianWalkVarentropy hμ ht_pos.le / ε)) ^ 2 :=
                pow_le_pow_left₀ hu_pos.le h1 2
            _ = 2 * abelianWalkVarentropy hμ ht_pos.le / ε :=
                Real.sq_sqrt (by
                  let _instMS' : MeasurableSpace G := ⊤
                  exact div_nonneg (mul_nonneg zero_le_two
                    (InformationTheory.varentropy_nonneg _)) hε₀.le)
        have hsq2 : (u t - a₁) ^ 2 ≤ 2 * M * deriv (abelianWalkEntropy μ) t / ε :=
          hsq1.trans (div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (hv_bound t ht_pos ht_le_t₂) zero_le_two).trans_eq
              (by ring))
            hε₀.le)
        have hdiv : ε / (2 * M) ≤ deriv (abelianWalkEntropy μ) t / (u t - a₁) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (pow_pos hu_pos 2)]
          have h2 := (le_div_iff₀ hε₀).mp hsq2
          linarith
        linarith
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s₁ + δ) s₂)
        hG_cont hG_deriv hG_nonneg
      have hle_G :=
        hmono (Set.left_mem_Icc.mpr hsub_le) (Set.right_mem_Icc.mpr hsub_le) hsub_le
      dsimp only [G_fn] at hle_G
      have hinv_s₁_pos : 0 < (u (s₁ + δ) - a₁)⁻¹ :=
        inv_pos.mpr (hu_gt_a₁ (s₁ + δ) (Set.left_mem_Icc.mpr hsub_le))
      have hinv_s₂_le : (u s₂ - a₁)⁻¹ ≤ 1 / h := by
        rw [one_div]
        exact inv_anti₀ hh_pos (by dsimp only [u, a₁]; linarith)
      linarith
    have hmul_le : (ε / (2 * M)) * (s₂ - s₁) ≤ 1 / h := by
      by_contra! hgt
      let c := ε / (2 * M)
      have hc_pos : 0 < c := by positivity
      let δ := min ((s₂ - s₁) / 2) ((c * (s₂ - s₁) - 1 / h) / (2 * c))
      have hδ0 : 0 < δ := lt_min (half_pos (sub_pos.mpr hs₁₂_lt))
        (div_pos (sub_pos.mpr hgt) (by positivity))
      have hδ_lt : δ < s₂ - s₁ :=
        (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hs₁₂_lt))
      have hδ_c : c * δ ≤ (c * (s₂ - s₁) - 1 / h) / 2 := by
        have h1 : δ ≤ (c * (s₂ - s₁) - 1 / h) / (2 * c) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
        refine h2.trans_eq ?_
        field_simp [hc_pos.ne']
      have hs := hstep δ hδ0 hδ_lt
      have heq : (ε / (2 * M)) * (s₂ - (s₁ + δ)) = c * (s₂ - s₁) - c * δ := by
        dsimp [c]; ring
      linarith
    have hfin := (le_div_iff₀' (by positivity : 0 < ε / (2 * M))).mpr hmul_le
    refine hfin.trans_eq ?_
    field_simp [hε₀.ne', hM_pos.ne', hh_pos.ne']

private lemma idi_phase2_bound [DecidableEq G] [Nontrivial G] {μ : G → ℝ} (hμ : IsProbDist μ)
    (hirr : IsIrreducibleAbelianWalk μ) {ε M s₁ : ℝ}
    (hε₀ : 0 < ε) (hε : ε < 1 / 2) (hM_pos : 0 < M)
    (ht₁_le : abelianWalkMixTime μ (1 - ε) ≤ s₁)
    (hs₁_end : s₁ ≤ abelianWalkMixTime μ ε -
      ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε)) / abelianWalkSpectralGap μ)
    (hv_bound : ∀ t : ℝ, (ht : 0 < t) → t ≤ abelianWalkMixTime μ ε →
      abelianWalkVarentropy hμ ht.le ≤ M * deriv (abelianWalkEntropy μ) t) :
    let gap := abelianWalkSpectralGap μ
    let t_end := abelianWalkMixTime μ ε -
      ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε)) / gap
    (ε * gap ^ 2 / 6) * (t_end - s₁) ^ 3 ≤
      M * (Real.log (Fintype.card G : ℝ) - abelianWalkEntropy μ s₁) := by
  intro gap t_end
  have hγ : 0 < gap := abelianWalkSpectralGap_pos_of_isIrreducible hμ hirr
  have hs₁_nn : 0 ≤ s₁ := (abelianWalkMixTime_nonneg μ (1 - ε)).trans ht₁_le
  have ht₂_pos : 0 < abelianWalkMixTime μ ε :=
    abelianWalkMixTime_pos_of_lt_half hμ hirr hε₀ hε
  set a₂ : ℝ := (1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε)
  have ha₂_pos : 0 < a₂ := by
    have h1 : 0 < Real.log (2 / ε) := Real.log_pos ((one_lt_div hε₀).2 (by linarith))
    have h2 : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε₀).2 (by linarith))
    positivity
  have ht_end_lt_t₂ : t_end < abelianWalkMixTime μ ε := by
    dsimp only [t_end, a₂]; linarith [div_pos ha₂_pos hγ]
  rcases eq_or_lt_of_le hs₁_end with rfl | hs₁_lt
  · have h0 : t_end - (abelianWalkMixTime μ ε - a₂ / abelianWalkSpectralGap μ) = 0 :=
      sub_self _
    rw [h0, zero_pow (by norm_num), mul_zero]
    exact mul_nonneg hM_pos.le (sub_nonneg.mpr (abelianWalkEntropy_le_log_card hμ hs₁_nn))
  · let Ent := abelianWalkEntropy μ
    let F_fn : ℝ → ℝ := fun t ↦ M * Ent t + (ε * gap ^ 2 / 6) * (t_end - t) ^ 3
    have hF_mono : ∀ δ : ℝ, 0 < δ → δ < t_end - s₁ →
        F_fn (s₁ + δ) ≤ F_fn t_end := by
      intro δ hδ0 hδ_lt
      have ha_pos : 0 < s₁ + δ := by linarith
      have hsub_le : s₁ + δ ≤ t_end := by linarith
      have hF_cont : ContinuousOn F_fn (Set.Icc (s₁ + δ) t_end) :=
        (continuous_const.mul (continuous_abelianWalkEntropy μ)).continuousOn.add
          (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 3))
      have hF_deriv : ∀ t ∈ interior (Set.Icc (s₁ + δ) t_end),
          HasDerivWithinAt F_fn
            (M * deriv Ent t - (ε * gap ^ 2 / 2) * (t_end - t) ^ 2)
            (interior (Set.Icc (s₁ + δ) t_end)) t := fun t ht ↦ by
        have ht_oo : t ∈ Set.Ioo (s₁ + δ) t_end := by simpa only [interior_Icc] using ht
        have ht_pos : 0 < t := lt_trans ha_pos ht_oo.1
        have hd := abelianWalkEntropy_hasDerivAt hμ ht_pos
        have hd_ent : HasDerivAt Ent (deriv Ent t) t := by
          change HasDerivAt (abelianWalkEntropy μ) _ t at hd
          rwa [← hd.deriv] at hd
        have h1 : HasDerivAt (fun τ ↦ M * Ent τ) (M * deriv Ent t) t := hd_ent.const_mul M
        have hsub_d : HasDerivAt (fun τ ↦ t_end - τ) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub t_end
        have hpow_d : HasDerivAt (fun τ ↦ (t_end - τ) ^ 3)
            ((3 : ℕ) * (t_end - t) ^ 2 * (-1)) t :=
          hsub_d.pow 3
        have h2 : HasDerivAt (fun τ ↦ (ε * gap ^ 2 / 6) * (t_end - τ) ^ 3)
            ((ε * gap ^ 2 / 6) * ((3 : ℕ) * (t_end - t) ^ 2 * (-1))) t :=
          hpow_d.const_mul (ε * gap ^ 2 / 6)
        refine (h1.add h2).hasDerivWithinAt.congr_deriv ?_
        norm_num; ring
      have hF_nonneg : ∀ t ∈ interior (Set.Icc (s₁ + δ) t_end),
          0 ≤ M * deriv Ent t - (ε * gap ^ 2 / 2) * (t_end - t) ^ 2 := fun t ht ↦ by
        have ht_oo : t ∈ Set.Ioo (s₁ + δ) t_end := by simpa only [interior_Icc] using ht
        have ht_pos : 0 < t := lt_trans ha_pos ht_oo.1
        have ht_ge_t₁ : abelianWalkMixTime μ (1 - ε) ≤ t := by linarith [ht_oo.1]
        have ht_le_t₂ : t ≤ abelianWalkMixTime μ ε := by linarith [ht_oo.2]
        have htv : abelianWalkDist μ t ≤ 1 - ε :=
          (abelianWalkMixTime_le_iff hμ hirr (by linarith) ht_pos.le).mp ht_ge_t₁
        have hwin := abelianWalkMixTime_sub_le_of_varentropy hμ hirr ht_pos.le hε₀
          (by linarith) htv
        have hdiff_pos : 0 < gap * (t_end - t) := mul_pos hγ (sub_pos.mpr ht_oo.2)
        have hsqrt_ge : gap * (t_end - t) ≤
            Real.sqrt (2 * abelianWalkVarentropy hμ ht_pos.le / ε) := by
          have hmul := mul_le_mul_of_nonneg_left hwin hγ.le
          have hcancel : gap * (1 / gap) = 1 := mul_one_div_cancel hγ.ne'
          rw [← mul_assoc, hcancel, one_mul] at hmul
          have h_eq : gap * (t_end - t) = gap * (abelianWalkMixTime μ ε - t) - a₂ := by
            dsimp only [t_end, a₂]
            field_simp [hγ.ne']
            ring
          dsimp only [a₂] at h_eq ⊢
          linarith
        have hsq1 : gap ^ 2 * (t_end - t) ^ 2 ≤
            2 * abelianWalkVarentropy hμ ht_pos.le / ε := by
          calc gap ^ 2 * (t_end - t) ^ 2
              = (gap * (t_end - t)) ^ 2 := by ring
            _ ≤ (Real.sqrt (2 * abelianWalkVarentropy hμ ht_pos.le / ε)) ^ 2 :=
                pow_le_pow_left₀ hdiff_pos.le hsqrt_ge 2
            _ = 2 * abelianWalkVarentropy hμ ht_pos.le / ε :=
                Real.sq_sqrt (by
                  let _instMS' : MeasurableSpace G := ⊤
                  exact div_nonneg (mul_nonneg zero_le_two
                    (InformationTheory.varentropy_nonneg _)) hε₀.le)
        have hsq2 : gap ^ 2 * (t_end - t) ^ 2 ≤ 2 * M * deriv Ent t / ε :=
          hsq1.trans (div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (hv_bound t ht_pos ht_le_t₂) zero_le_two).trans_eq
              (by ring))
            hε₀.le)
        have h3 := (le_div_iff₀ hε₀).mp hsq2
        linarith
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s₁ + δ) t_end)
        hF_cont hF_deriv hF_nonneg
      exact hmono (Set.left_mem_Icc.mpr hsub_le) (Set.right_mem_Icc.mpr hsub_le) hsub_le
    have hF_s₁ : F_fn s₁ ≤ F_fn t_end := by
      by_contra! hgt
      have hη : 0 < F_fn s₁ - F_fn t_end := sub_pos.mpr hgt
      have hF_cont : Continuous F_fn :=
        (continuous_const.mul (continuous_abelianWalkEntropy μ)).add
          (continuous_const.mul ((continuous_const.sub continuous_id).pow 3))
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt
        ((F_fn s₁ - F_fn t_end) / 2) (half_pos hη)
      let δ := min ((t_end - s₁) / 2) (ρ / 2)
      have hδ0 : 0 < δ := lt_min (half_pos (sub_pos.mpr hs₁_lt)) (half_pos hρ_pos)
      have hδ_lt : δ < t_end - s₁ :=
        (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hs₁_lt))
      have hδρ : dist (s₁ + δ) s₁ < ρ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]
        exact (min_le_right _ _).trans_lt (half_lt_self hρ_pos)
      have hdist := hρ hδρ
      rw [Real.dist_eq, abs_lt] at hdist
      have hmono1 := hF_mono δ hδ0 hδ_lt
      linarith
    have hF_end_eq : F_fn t_end = M * Ent t_end := by simp [F_fn]
    have hEnt_le : Ent t_end ≤ Ent (abelianWalkMixTime μ ε) :=
      abelianWalkEntropy_monotoneOn hμ (hs₁_nn.trans hs₁_end) ht₂_pos.le ht_end_lt_t₂.le
    have hEnt_diff : M * (Ent (abelianWalkMixTime μ ε) - Ent s₁) ≤
        M * (Real.log (Fintype.card G : ℝ) - Ent s₁) := by
      refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
      linarith [abelianWalkEntropy_le_log_card hμ ht₂_pos.le]
    have hF_end_le : F_fn t_end ≤ M * Ent (abelianWalkMixTime μ ε) := by
      rw [hF_end_eq]
      exact mul_le_mul_of_nonneg_left hEnt_le hM_pos.le
    have hsub1 : (ε * gap ^ 2 / 6) * (t_end - s₁) ^ 3 ≤
        M * (Ent (abelianWalkMixTime μ ε) - Ent s₁) := by
      dsimp only [F_fn] at hF_s₁
      linarith
    exact hsub1.trans hEnt_diff

private lemma rpow_cube_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x ^ 3 + y ^ 3) ^ (1 / 3 : ℝ) ≤ x + y := by
  have h1 : x ^ 3 + y ^ 3 ≤ (x + y) ^ 3 := by
    have h : 0 ≤ 3 * x ^ 2 * y + 3 * x * y ^ 2 := by positivity
    linarith [show (x + y) ^ 3 = x ^ 3 + y ^ 3 + (3 * x ^ 2 * y + 3 * x * y ^ 2) by ring]
  have hpow : ((x ^ 3 + y ^ 3) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ (x + y) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    exact h1
  exact le_of_pow_le_pow_left₀ (by norm_num) (add_nonneg hx hy) hpow

/-- **IDI mixing-window estimate (`M_ε = Ψ(t_mix(ε))` form)**:
for an irreducible abelian random walk on a nontrivial finite abelian group `G` and
`ε ∈ (0, 1/2)`, `ε ^ 3 * w_mix(ε) ≤ 1 / gap + sqrt (M_ε / gap)`,
where `M_ε = Ψ(t_mix(ε))`. -/
theorem abelianWalkMixWindow_mul_cube_le_idi_top [DecidableEq G] [Nontrivial G]
    {μ : G → ℝ} (hμ : IsProbDist μ) (hirr : IsIrreducibleAbelianWalk μ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) :
    let t₂ := abelianWalkMixTime μ ε
    let M := 550 * t₂ * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t₂)))
    ε ^ 3 * abelianWalkMixWindow μ ε ≤
      1 / abelianWalkSpectralGap μ + Real.sqrt (M / abelianWalkSpectralGap μ) := by
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  let _instProb : IsProbabilityMeasure (abelianProbMeasure hμ) :=
    PMF.toMeasure.isProbabilityMeasure _
  intro t₂ M
  set t₁ := abelianWalkMixTime μ (1 - ε)
  set gap := abelianWalkSpectralGap μ
  have hγ : 0 < gap := abelianWalkSpectralGap_pos_of_isIrreducible hμ hirr
  have ht₁_nn : 0 ≤ t₁ := abelianWalkMixTime_nonneg μ (1 - ε)
  have ht₂_pos : 0 < t₂ := abelianWalkMixTime_pos_of_lt_half hμ hirr hε₀ hε
  have hM_pos : 0 < M :=
    mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hv_bound : ∀ t : ℝ, (ht : 0 < t) → t ≤ t₂ →
      abelianWalkVarentropy hμ ht.le ≤ M * deriv (abelianWalkEntropy μ) t :=
    fun t ht htt₂ ↦ by
      have hpsi : 550 * t * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t))) ≤ M := by
        have hmono := monotoneOn_psiIDI (abelianProbMeasure hμ) ht ht₂_pos htt₂
        simpa only [psiIDI_abelianProbMeasure] using hmono
      exact (abelianWalkVarentropy_le_psiIDI_mul_deriv hμ ht).trans
        (mul_le_mul_of_nonneg_right hpsi (deriv_abelianWalkEntropy_nonneg hμ ht))
  set a₁ : ℝ := Real.log (2 / ε)
  set a₂ : ℝ := (1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε)
  have ha₁_pos : 0 < a₁ := Real.log_pos ((one_lt_div hε₀).2 (by linarith))
  have ha₂_pos : 0 < a₂ := by
    have h1 : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε₀).2 (by linarith))
    positivity
  have hlog2_le : a₁ ≤ 2 / ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog1_le : Real.log (1 / ε) ≤ 1 / ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have ha₂_poly : ε ^ 3 * a₂ ≤ 2 * ε ^ 2 - (3 / 2 : ℝ) * ε ^ 3 := by
    have hbound : a₂ ≤ (1 / 2 : ℝ) * (2 / ε - 1) + (1 / ε - 1) := by dsimp [a₂]; linarith
    have h1 : ε ^ 3 * a₂ ≤ ε ^ 3 * ((1 / 2 : ℝ) * (2 / ε - 1) + (1 / ε - 1)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    refine h1.trans_eq ?_
    field_simp [hε₀.ne']
    ring
  have ha₂_lt_one : ε ^ 3 * a₂ < 1 := by
    have hpoly : 2 * ε ^ 2 - (3 / 2 : ℝ) * ε ^ 3 < 1 := by
      nlinarith [sq_nonneg ε, sq_nonneg (1 / 2 - ε)]
    exact ha₂_poly.trans_lt hpoly
  rw [abelianWalkMixWindow_def]
  change ε ^ 3 * (t₂ - t₁) ≤ 1 / gap + Real.sqrt (M / gap)
  by_cases hwin_le : t₂ ≤ t₁ + a₂ / gap
  · have h1 : t₂ - t₁ ≤ a₂ / gap := by linarith
    calc ε ^ 3 * (t₂ - t₁)
        ≤ ε ^ 3 * (a₂ / gap) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (ε ^ 3 * a₂) * (1 / gap) := by ring
      _ ≤ 1 * (1 / gap) := mul_le_mul_of_nonneg_right ha₂_lt_one.le (by positivity)
      _ = 1 / gap := one_mul _
      _ ≤ 1 / gap + Real.sqrt (M / gap) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  · push Not at hwin_le
    set t_end : ℝ := t₂ - a₂ / gap
    have ht₁_lt_end : t₁ < t_end := by dsimp [t_end]; linarith
    have ht_end_le_t₂ : t_end ≤ t₂ := by dsimp [t_end]; linarith [div_pos ha₂_pos hγ]
    let u : ℝ → ℝ := fun t ↦ Real.log (Fintype.card G : ℝ) - abelianWalkEntropy μ t
    have hu_cont : Continuous u := continuous_const.sub (continuous_abelianWalkEntropy μ)
    set h : ℝ := 4 * ε * Real.sqrt (M * gap)
    have hh_pos : 0 < h := by positivity
    have hsplit : ∃ t_star : ℝ, t₁ ≤ t_star ∧ t_star ≤ t_end ∧
        t_star - t₁ ≤ 2 * M / (ε * h) ∧
        (ε * gap ^ 2 / 6) * (t_end - t_star) ^ 3 ≤ M * (a₁ + h) := by
      by_cases htop : a₁ + h ≤ u t_end
      · exact ⟨t_end, ht₁_lt_end.le, le_rfl,
          idi_phase1_bound hμ hirr hε₀ hε hM_pos hh_pos le_rfl ht₁_lt_end.le ht_end_le_t₂
            hv_bound htop,
          by simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero]; positivity⟩
      · push Not at htop
        by_cases hbot : u t₁ ≤ a₁ + h
        · refine ⟨t₁, le_rfl, ht₁_lt_end.le, by rw [sub_self]; positivity, ?_⟩
          exact (idi_phase2_bound hμ hirr hε₀ hε hM_pos le_rfl ht₁_lt_end.le hv_bound).trans
            (mul_le_mul_of_nonneg_left hbot hM_pos.le)
        · push Not at hbot
          have hivt : a₁ + h ∈ Set.Icc (u t_end) (u t₁) := ⟨htop.le, le_of_lt hbot⟩
          obtain ⟨t_star, ht_mem, ht_eq⟩ :=
            intermediate_value_Icc' ht₁_lt_end.le hu_cont.continuousOn hivt
          refine ⟨t_star, ht_mem.1, ht_mem.2,
            idi_phase1_bound hμ hirr hε₀ hε hM_pos hh_pos le_rfl ht_mem.1
              (ht_mem.2.trans ht_end_le_t₂) hv_bound ht_eq.ge, ?_⟩
          exact (idi_phase2_bound hμ hirr hε₀ hε hM_pos ht_mem.1 ht_mem.2 hv_bound).trans
            (mul_le_mul_of_nonneg_left ht_eq.le hM_pos.le)
    obtain ⟨t_star, ht₁_star, hstar_end, hp1, hp2⟩ := hsplit
    have h_p1_bound : ε ^ 3 * (t_star - t₁) ≤ (ε / 2) * Real.sqrt (M / gap) := by
      have hp1_eq : 2 * M / (ε * h) = (1 / (2 * ε ^ 2)) * Real.sqrt (M / gap) := by
        dsimp only [h]
        have hsqrt_mul : Real.sqrt (M * gap) * Real.sqrt (M / gap) = M := by
          rw [← Real.sqrt_mul (by positivity),
            show M * gap * (M / gap) = M ^ 2 by field_simp [hγ.ne'],
            Real.sqrt_sq hM_pos.le]
        rw [div_eq_iff (by positivity)]
        calc 2 * M = 2 * (Real.sqrt (M * gap) * Real.sqrt (M / gap)) := by rw [hsqrt_mul]
          _ = (1 / (2 * ε ^ 2)) * Real.sqrt (M / gap) *
                (ε * (4 * ε * Real.sqrt (M * gap))) := by
              field_simp [hε₀.ne']
              ring
      rw [hp1_eq] at hp1
      calc ε ^ 3 * (t_star - t₁)
          ≤ ε ^ 3 * ((1 / (2 * ε ^ 2)) * Real.sqrt (M / gap)) :=
            mul_le_mul_of_nonneg_left hp1 (by positivity)
        _ = (ε / 2) * Real.sqrt (M / gap) := by
            field_simp [hε₀.ne']
    have h_p2_bound : ε ^ 3 * (t_end - t_star) ≤
        (1 / 2 : ℝ) * (1 / gap) + (3 / 4 : ℝ) * Real.sqrt (M / gap) := by
      set Δ := t_end - t_star
      have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr hstar_end
      have hΔ_cube :
          Δ ^ 3 ≤ 6 * M * a₁ / (ε * gap ^ 2) + 24 * (M / gap) ^ (3 / 2 : ℝ) := by
        have h1 : Δ ^ 3 ≤ 6 * M * (a₁ + h) / (ε * gap ^ 2) := by
          have hmul := (le_div_iff₀' (by positivity : 0 < ε * gap ^ 2 / 6)).mpr hp2
          refine hmul.trans_eq ?_
          ring
        have h2 : 6 * M * h / (ε * gap ^ 2) = 24 * (M / gap) ^ (3 / 2 : ℝ) := by
          dsimp only [h]
          have hpow32 : (M / gap) ^ (3 / 2 : ℝ) = (M / gap) * Real.sqrt (M / gap) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
              Real.rpow_add (div_pos hM_pos hγ), Real.rpow_one, Real.sqrt_eq_rpow]
          rw [hpow32]
          have hsqrt_eq : Real.sqrt (M * gap) = gap * Real.sqrt (M / gap) := by
            calc Real.sqrt (M * gap)
                = Real.sqrt (gap ^ 2 * (M / gap)) := by
                    congr 1; field_simp [hγ.ne']
              _ = Real.sqrt (gap ^ 2) * Real.sqrt (M / gap) :=
                    Real.sqrt_mul (sq_nonneg gap) _
              _ = gap * Real.sqrt (M / gap) := by rw [Real.sqrt_sq hγ.le]
          rw [hsqrt_eq]
          field_simp [hε₀.ne', hγ.ne']
          norm_num
        calc Δ ^ 3 ≤ 6 * M * (a₁ + h) / (ε * gap ^ 2) := h1
          _ = 6 * M * a₁ / (ε * gap ^ 2) + 6 * M * h / (ε * gap ^ 2) := by ring
          _ = 6 * M * a₁ / (ε * gap ^ 2) + 24 * (M / gap) ^ (3 / 2 : ℝ) := by rw [h2]
      have h_eps_a1 : 6 * ε ^ 8 * a₁ < 1 / 8 := by
        have h1 : 6 * ε ^ 8 * a₁ ≤ 6 * ε ^ 8 * (2 / ε - 1) :=
          mul_le_mul_of_nonneg_left hlog2_le (by positivity)
        have h2 : 6 * ε ^ 8 * (2 / ε - 1) = 12 * ε ^ 7 - 6 * ε ^ 8 := by
          field_simp [hε₀.ne']; ring
        have h3 : 12 * ε ^ 7 < 12 * (1 / 2 : ℝ) ^ 7 := by gcongr
        have h4 : (12 : ℝ) * (1 / 2 : ℝ) ^ 7 = 3 / 32 := by norm_num
        linarith [show 0 ≤ 6 * ε ^ 8 by positivity]
      have h_eps_24 : 24 * ε ^ 9 < 3 / 64 := by
        have h1 : 24 * ε ^ 9 < 24 * (1 / 2 : ℝ) ^ 9 := by gcongr
        norm_num at h1 ⊢
        linarith
      by_cases hMg : M * gap ≤ 1
      · have hΔ3_le : (ε ^ 3 * Δ) ^ 3 ≤
            ((1 / 2 : ℝ) * (1 / gap)) ^ 3 + ((3 / 4 : ℝ) * Real.sqrt (M / gap)) ^ 3 := by
          have hfirst :
              ε ^ 9 * (6 * M * a₁ / (ε * gap ^ 2)) ≤ ((1 / 2 : ℝ) * (1 / gap)) ^ 3 := by
            have hM1 : 6 * ε ^ 8 * a₁ * (M / gap ^ 2) ≤ (1 / 8 : ℝ) * (1 / gap ^ 3) := by
              have hMg2 : M / gap ^ 2 ≤ 1 / gap ^ 3 := by
                rw [div_le_div_iff₀ (pow_pos hγ 2) (pow_pos hγ 3)]
                nlinarith [pow_pos hγ 2]
              exact mul_le_mul h_eps_a1.le hMg2 (by positivity) (by norm_num)
            calc ε ^ 9 * (6 * M * a₁ / (ε * gap ^ 2))
                = (6 * ε ^ 8 * a₁) * (M / gap ^ 2) := by field_simp [hε₀.ne']
              _ ≤ (1 / 8 : ℝ) * (1 / gap ^ 3) := hM1
              _ = ((1 / 2 : ℝ) * (1 / gap)) ^ 3 := by ring
          have hsecond : ε ^ 9 * (24 * (M / gap) ^ (3 / 2 : ℝ)) ≤
              ((3 / 4 : ℝ) * Real.sqrt (M / gap)) ^ 3 := by
            have hrpow : (M / gap) ^ (3 / 2 : ℝ) = (Real.sqrt (M / gap)) ^ 3 := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
            rw [hrpow, mul_pow]
            calc ε ^ 9 * (24 * Real.sqrt (M / gap) ^ 3)
                = (24 * ε ^ 9) * Real.sqrt (M / gap) ^ 3 := by ring
              _ ≤ (3 / 64 : ℝ) * Real.sqrt (M / gap) ^ 3 :=
                  mul_le_mul_of_nonneg_right h_eps_24.le (by positivity)
              _ ≤ (3 / 4 : ℝ) ^ 3 * Real.sqrt (M / gap) ^ 3 := by gcongr; norm_num
          calc (ε ^ 3 * Δ) ^ 3 = ε ^ 9 * Δ ^ 3 := by ring
            _ ≤ ε ^ 9 * (6 * M * a₁ / (ε * gap ^ 2) + 24 * (M / gap) ^ (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hΔ_cube (by positivity)
            _ = ε ^ 9 * (6 * M * a₁ / (ε * gap ^ 2)) +
                  ε ^ 9 * (24 * (M / gap) ^ (3 / 2 : ℝ)) := by
                ring
            _ ≤ ((1 / 2 : ℝ) * (1 / gap)) ^ 3 + ((3 / 4 : ℝ) * Real.sqrt (M / gap)) ^ 3 :=
                add_le_add hfirst hsecond
        have hrpow_le :=
          Real.rpow_le_rpow (by positivity) hΔ3_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast (ε ^ 3 * Δ), ← Real.rpow_mul (by positivity)] at hrpow_le
        norm_num at hrpow_le
        simpa only [one_div] using hrpow_le.trans (rpow_cube_add_le
          (x := (1 / 2 : ℝ) * gap⁻¹) (y := (3 / 4 : ℝ) * Real.sqrt (M / gap))
          (by positivity) (by positivity))
      · push Not at hMg
        have hgap_inv_le : 1 / gap ≤ Real.sqrt (M / gap) := by
          have h1 : (1 / gap) ^ 2 ≤ M / gap := by
            rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos hγ 2) hγ]
            nlinarith
          have h2 := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by positivity)] at h2
        have hΔ3_le : (ε ^ 3 * Δ) ^ 3 ≤ ((3 / 4 : ℝ) * Real.sqrt (M / gap)) ^ 3 := by
          have hfirst : ε ^ 9 * (6 * M * a₁ / (ε * gap ^ 2)) ≤
              (1 / 8 : ℝ) * Real.sqrt (M / gap) ^ 3 := by
            have hMg2 : M / gap ^ 2 ≤ Real.sqrt (M / gap) ^ 3 := by
              calc M / gap ^ 2 = (M / gap) * (1 / gap) := by ring
                _ ≤ (M / gap) * Real.sqrt (M / gap) :=
                    mul_le_mul_of_nonneg_left hgap_inv_le (by positivity)
                _ = Real.sqrt (M / gap) ^ 2 * Real.sqrt (M / gap) := by
                    rw [Real.sq_sqrt (by positivity)]
                _ = Real.sqrt (M / gap) ^ 3 := by ring
            calc ε ^ 9 * (6 * M * a₁ / (ε * gap ^ 2))
                = (6 * ε ^ 8 * a₁) * (M / gap ^ 2) := by field_simp [hε₀.ne']
              _ ≤ (1 / 8 : ℝ) * Real.sqrt (M / gap) ^ 3 :=
                  mul_le_mul h_eps_a1.le hMg2 (by positivity) (by norm_num)
          have hsecond : ε ^ 9 * (24 * (M / gap) ^ (3 / 2 : ℝ)) ≤
              (3 / 64 : ℝ) * Real.sqrt (M / gap) ^ 3 := by
            have hrpow : (M / gap) ^ (3 / 2 : ℝ) = Real.sqrt (M / gap) ^ 3 := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
            rw [hrpow]
            calc ε ^ 9 * (24 * Real.sqrt (M / gap) ^ 3)
                = (24 * ε ^ 9) * Real.sqrt (M / gap) ^ 3 := by ring
              _ ≤ (3 / 64 : ℝ) * Real.sqrt (M / gap) ^ 3 :=
                  mul_le_mul_of_nonneg_right h_eps_24.le (by positivity)
          calc (ε ^ 3 * Δ) ^ 3 = ε ^ 9 * Δ ^ 3 := by ring
            _ ≤ ε ^ 9 * (6 * M * a₁ / (ε * gap ^ 2) + 24 * (M / gap) ^ (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hΔ_cube (by positivity)
            _ = ε ^ 9 * (6 * M * a₁ / (ε * gap ^ 2)) +
                  ε ^ 9 * (24 * (M / gap) ^ (3 / 2 : ℝ)) := by
                ring
            _ ≤ (1 / 8 : ℝ) * Real.sqrt (M / gap) ^ 3 +
                  (3 / 64 : ℝ) * Real.sqrt (M / gap) ^ 3 :=
                add_le_add hfirst hsecond
            _ = (11 / 64 : ℝ) * Real.sqrt (M / gap) ^ 3 := by ring
            _ ≤ (3 / 4 : ℝ) ^ 3 * Real.sqrt (M / gap) ^ 3 :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = ((3 / 4 : ℝ) * Real.sqrt (M / gap)) ^ 3 := by ring
        exact (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hΔ3_le).trans
          (le_add_of_nonneg_left (by positivity))
    have h_p3_bound : ε ^ 3 * (a₂ / gap) ≤ (1 / 2 : ℝ) * (1 / gap) := by
      have h1 : ε ^ 3 * a₂ ≤ 1 / 2 := by
        have h2 : 2 * ε ^ 2 - (3 / 2 : ℝ) * ε ^ 3 ≤ 1 / 2 := by
          nlinarith [sq_nonneg ε, sq_nonneg (1 / 2 - ε)]
        exact ha₂_poly.trans h2
      calc ε ^ 3 * (a₂ / gap) = (ε ^ 3 * a₂) * (1 / gap) := by ring
        _ ≤ (1 / 2 : ℝ) * (1 / gap) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h_sum_t : t₂ - t₁ = (t_star - t₁) + (t_end - t_star) + a₂ / gap := by
      dsimp only [t_end]; ring
    rw [h_sum_t]
    have heps_sqrt : ε / 2 + 3 / 4 ≤ 1 := by linarith
    calc ε ^ 3 * ((t_star - t₁) + (t_end - t_star) + a₂ / gap)
        = ε ^ 3 * (t_star - t₁) + ε ^ 3 * (t_end - t_star) + ε ^ 3 * (a₂ / gap) := by ring
      _ ≤ (ε / 2) * Real.sqrt (M / gap) +
            ((1 / 2 : ℝ) * (1 / gap) + (3 / 4 : ℝ) * Real.sqrt (M / gap)) +
            (1 / 2 : ℝ) * (1 / gap) := add_le_add (add_le_add h_p1_bound h_p2_bound) h_p3_bound
      _ = 1 / gap + (ε / 2 + 3 / 4) * Real.sqrt (M / gap) := by ring
      _ ≤ 1 / gap + 1 * Real.sqrt (M / gap) := by gcongr
      _ = 1 / gap + Real.sqrt (M / gap) := by ring

/-- **IDI mixing-window estimate**:
for an irreducible abelian random walk on a nontrivial finite abelian group `G` and
`ε ∈ (0, 1/2)`, `ε ^ 3 * w_mix(ε) ≤ 1 / gap + sqrt (M_ε / gap)`,
where `M_ε` is the supremum of the IDI rate function `Ψ(t)` over `[t_mix(1 - ε), t_mix(ε)]`. -/
theorem abelianWalkMixWindow_mul_cube_le_idi [DecidableEq G] [Nontrivial G]
    {μ : G → ℝ} (hμ : IsProbDist μ) (hirr : IsIrreducibleAbelianWalk μ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) :
    let t₁ := abelianWalkMixTime μ (1 - ε)
    let t₂ := abelianWalkMixTime μ ε
    let M := sSup ((fun t ↦ 550 * t *
      max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t)))) '' Set.Icc t₁ t₂)
    ε ^ 3 * abelianWalkMixWindow μ ε ≤
      1 / abelianWalkSpectralGap μ + Real.sqrt (M / abelianWalkSpectralGap μ) := by
  intro t₁ t₂ M
  have ht₁_nn : 0 ≤ t₁ := abelianWalkMixTime_nonneg μ (1 - ε)
  have ht₂_pos : 0 < t₂ := abelianWalkMixTime_pos_of_lt_half hμ hirr hε₀ hε
  have ht₁₂ : t₁ ≤ t₂ := abelianWalkMixTime_antitone_eps hμ hirr hε₀ (by linarith)
  have hM : M = 550 * t₂ * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t₂))) :=
    sSup_psi_Icc_eq hμ ht₁_nn ht₁₂ ht₂_pos
  rw [hM]
  exact abelianWalkMixWindow_mul_cube_le_idi_top hμ hirr hε₀ hε

end IDIIntegration

/-! ### 2. Main paper theorems (`Theorem 1`, `Corollary 1`, `Corollary 2`) -/

section MainTheorems

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Mixing-window upper bound**: for every irreducible continuous-time random walk on a
finite abelian group `G` and every `ε ∈ (0, 1/2)`,
`w_mix(ε) ≤ ((1 + sqrt (550 * ⌈log(1/ε)⌉₊)) / ε^3) *`
`sqrt ((t_mix / gap) * max 1 (log(1 / (μ_⋆ * t_mix))))`. -/
theorem abelianWalkMixWindow_le_wmixBound [DecidableEq G]
    {μ : G → ℝ} (hμ : IsProbDist μ) (hirr : IsIrreducibleAbelianWalk μ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) :
    abelianWalkMixWindow μ ε ≤
      abelianWalkWmixBound μ hμ
        ((1 + Real.sqrt (550 * (Nat.ceil (Real.log (1 / ε)) : ℝ))) / ε ^ 3) := by
  by_cases hnt : Nontrivial G
  · have hidi := abelianWalkMixWindow_mul_cube_le_idi_top hμ hirr hε₀ hε
    set t₂ := abelianWalkMixTime μ ε
    set t_mix := abelianWalkStdMixTime μ
    set gap := abelianWalkSpectralGap μ
    set μ_star := abelianWalkMinProb μ hμ
    set k : ℕ := Nat.ceil (Real.log (1 / ε))
    have hγ : 0 < gap := abelianWalkSpectralGap_pos_of_isIrreducible hμ hirr
    have hμs : 0 < μ_star := abelianWalkMinProb_pos hμ
    have ht_mix_pos : 0 < t_mix := by
      dsimp only [t_mix]
      rw [abelianWalkStdMixTime_def]
      have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
      exact abelianWalkMixTime_pos_of_lt_half hμ hirr (by positivity)
        (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε₀).2 (by linarith))
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hlog_pos
    have ht₂_le : t₂ ≤ (k : ℝ) * t_mix :=
      abelianWalkMixTime_le_ceil_log_mul_stdMixTime hμ hirr hε₀ (by linarith)
    have ht₂_pos : 0 < t₂ := abelianWalkMixTime_pos_of_lt_half hμ hirr hε₀ hε
    have hM_le : 550 * t₂ * max 1 (Real.log (1 / (μ_star * t₂))) ≤
        (550 * (k : ℝ)) * t_mix * max 1 (Real.log (1 / (μ_star * t_mix))) := by
      let _instMS : MeasurableSpace G := ⊤
      let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
      let _instProb : IsProbabilityMeasure (abelianProbMeasure hμ) :=
        PMF.toMeasure.isProbabilityMeasure _
      have hmono := monotoneOn_psiIDI (abelianProbMeasure hμ) ht₂_pos
        (mul_pos (by linarith) ht_mix_pos) ht₂_le
      simp only [psiIDI_abelianProbMeasure] at hmono
      have hlog_le : Real.log (1 / (μ_star * ((k : ℝ) * t_mix))) ≤
          Real.log (1 / (μ_star * t_mix)) := by
        refine Real.log_le_log (by positivity) ?_
        rw [one_div_le_one_div (by positivity) (by positivity)]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht_mix_pos.le hk_ge1) hμs.le
      refine hmono.trans ?_
      have hmax_le : max 1 (Real.log (1 / (μ_star * ((k : ℝ) * t_mix)))) ≤
          max 1 (Real.log (1 / (μ_star * t_mix))) := max_le_max le_rfl hlog_le
      calc 550 * ((k : ℝ) * t_mix) * max 1 (Real.log (1 / (μ_star * ((k : ℝ) * t_mix))))
          = (550 * (k : ℝ)) * t_mix *
              max 1 (Real.log (1 / (μ_star * ((k : ℝ) * t_mix)))) := by ring
        _ ≤ (550 * (k : ℝ)) * t_mix * max 1 (Real.log (1 / (μ_star * t_mix))) :=
            mul_le_mul_of_nonneg_left hmax_le (by positivity)
    set B : ℝ := Real.sqrt ((t_mix / gap) * max 1 (Real.log (1 / (μ_star * t_mix))))
    have hsqrt_M : Real.sqrt ((550 * t₂ * max 1 (Real.log (1 / (μ_star * t₂)))) / gap) ≤
        Real.sqrt (550 * (k : ℝ)) * B := by
      have h1 : (550 * t₂ * max 1 (Real.log (1 / (μ_star * t₂)))) / gap ≤
          (550 * (k : ℝ)) * ((t_mix / gap) * max 1 (Real.log (1 / (μ_star * t_mix)))) := by
        refine (div_le_div_of_nonneg_right hM_le hγ.le).trans_eq ?_
        ring
      calc Real.sqrt ((550 * t₂ * max 1 (Real.log (1 / (μ_star * t₂)))) / gap)
          ≤ Real.sqrt ((550 * (k : ℝ)) *
              ((t_mix / gap) * max 1 (Real.log (1 / (μ_star * t_mix))))) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (550 * (k : ℝ)) * B :=
            Real.sqrt_mul (by positivity) _
    have hinv_gap : 1 / gap ≤ B := by
      have hinv_le :
          (1 / gap) ^ 2 ≤ (t_mix / gap) * max 1 (Real.log (1 / (μ_star * t_mix))) := by
        have h_inv := inv_abelianWalkSpectralGap_le_stdMixTime hμ hirr
        have h1 : (1 / gap) ^ 2 ≤ t_mix / gap := by
          rw [sq, one_div]
          exact (mul_le_mul_of_nonneg_right h_inv (inv_nonneg.mpr hγ.le)).trans_eq
            (div_eq_mul_inv _ _).symm
        exact h1.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
      have h2 := Real.sqrt_le_sqrt hinv_le
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hcomb : ε ^ 3 * abelianWalkMixWindow μ ε ≤
        (1 + Real.sqrt (550 * (k : ℝ))) * B := by
      calc ε ^ 3 * abelianWalkMixWindow μ ε
          ≤ 1 / gap + Real.sqrt ((550 * t₂ * max 1 (Real.log (1 / (μ_star * t₂)))) / gap) :=
            hidi
        _ ≤ B + Real.sqrt (550 * (k : ℝ)) * B := add_le_add hinv_gap hsqrt_M
        _ = (1 + Real.sqrt (550 * (k : ℝ))) * B := by ring
    rw [abelianWalkWmixBound_def]
    calc abelianWalkMixWindow μ ε
        = (ε ^ 3 * abelianWalkMixWindow μ ε) / ε ^ 3 := by
            field_simp [hε₀.ne']
      _ ≤ ((1 + Real.sqrt (550 * (k : ℝ))) * B) / ε ^ 3 :=
            div_le_div_of_nonneg_right hcomb (by positivity)
      _ = ((1 + Real.sqrt (550 * (k : ℝ))) / ε ^ 3) *
            Real.sqrt ((t_mix / gap) * max 1 (Real.log (1 / (μ_star * t_mix)))) := by
            dsimp only [B]; ring
  · have hsub : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnt
    let _instUniq : Unique G := ⟨⟨0⟩, fun x ↦ hsub.elim x 0⟩
    have hcard1 : Fintype.card G = 1 := Fintype.card_unique
    have ht1 : abelianWalkMixTime μ ε = 0 := by
      refine le_antisymm ?_ (abelianWalkMixTime_nonneg _ _)
      refine abelianWalkMixTime_le_of_le le_rfl ?_
      rw [abelianWalkDist_zero, hcard1]
      simp [hε₀.le]
    have ht2 : abelianWalkMixTime μ (1 - ε) = 0 := by
      refine le_antisymm ?_ (abelianWalkMixTime_nonneg _ _)
      refine abelianWalkMixTime_le_of_le le_rfl ?_
      rw [abelianWalkDist_zero, hcard1]
      simp; linarith
    rw [abelianWalkMixWindow_def, ht1, ht2, sub_zero]
    exact abelianWalkWmixBound_nonneg μ hμ (by positivity)

/-- **Cutoff criterion**: a sequence of irreducible finite abelian random walks
exhibits cutoff whenever `(gap_n * t_mix_n) / max 1 (log (1 / (μ_⋆,n * t_mix_n))) → ∞`. -/
theorem abelianWalkHasCutoff_of_spectralGap_mul_stdMixTime_div_log
    (G : ℕ → Type*) [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)]
    [∀ n, DecidableEq (G n)] (μ : ∀ n, G n → ℝ) (hμ : ∀ n, IsProbDist (μ n))
    (hirr : ∀ n, IsIrreducibleAbelianWalk (μ n))
    (hlim : Tendsto (fun n ↦
      (abelianWalkSpectralGap (μ n) * abelianWalkStdMixTime (μ n)) /
        max 1 (Real.log (1 / (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n)))))
      atTop atTop) :
    AbelianWalkHasCutoff G μ := by
  intro ε hε₀ hε
  let Cε : ℝ := (1 + Real.sqrt (550 * (Nat.ceil (Real.log (1 / ε)) : ℝ))) / ε ^ 3
  have hCε_nn : 0 ≤ Cε := by positivity
  let R : ℕ → ℝ := fun n ↦
    (abelianWalkSpectralGap (μ n) * abelianWalkStdMixTime (μ n)) /
      max 1 (Real.log (1 / (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n))))
  have h_inv_tend : Tendsto (fun n ↦ Cε * Real.sqrt ((R n)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hlim
    have h2 : Tendsto (fun n ↦ Real.sqrt ((R n)⁻¹)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    simpa only [mul_zero] using h2.const_mul Cε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_inv_tend ?_ ?_
  · filter_upwards with n
    exact div_nonneg (abelianWalkMixWindow_nonneg (hμ n) (hirr n) hε₀ hε.le)
      (abelianWalkMixTime_nonneg _ _)
  · filter_upwards [hlim.eventually (eventually_gt_atTop 0)] with n hn
    have ht_pos : 0 < abelianWalkStdMixTime (μ n) := by
      by_contra hle
      have h0 : abelianWalkStdMixTime (μ n) = 0 :=
        le_antisymm (not_lt.mp hle) (abelianWalkMixTime_nonneg _ _)
      have hR0 : R n = 0 := by simp [R, h0]
      linarith
    have hγ_pos : 0 < abelianWalkSpectralGap (μ n) := by
      by_contra hle
      have h0 : abelianWalkSpectralGap (μ n) = 0 :=
        le_antisymm (not_lt.mp hle) (abelianWalkSpectralGap_nonneg (hμ n))
      have hR0 : R n = 0 := by simp [R, h0]
      linarith
    have hw := abelianWalkMixWindow_le_wmixBound (hμ n) (hirr n) hε₀ hε
    have hdiv := div_le_div_of_nonneg_right hw ht_pos.le
    refine hdiv.trans_eq ?_
    rw [abelianWalkWmixBound_def]
    have hL_pos : 0 < max 1 (Real.log (1 /
        (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n)))) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsq_eq : Real.sqrt ((abelianWalkStdMixTime (μ n) / abelianWalkSpectralGap (μ n)) *
        max 1 (Real.log (1 / (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n))))) /
        abelianWalkStdMixTime (μ n) = Real.sqrt ((R n)⁻¹) := by
      calc Real.sqrt ((abelianWalkStdMixTime (μ n) / abelianWalkSpectralGap (μ n)) *
              max 1 (Real.log (1 /
                (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n))))) /
            abelianWalkStdMixTime (μ n)
          = Real.sqrt ((abelianWalkStdMixTime (μ n) / abelianWalkSpectralGap (μ n)) *
              max 1 (Real.log (1 /
                (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n))))) /
              Real.sqrt (abelianWalkStdMixTime (μ n) ^ 2) := by
              rw [Real.sqrt_sq ht_pos.le]
        _ = Real.sqrt (((abelianWalkStdMixTime (μ n) / abelianWalkSpectralGap (μ n)) *
              max 1 (Real.log (1 /
                (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n))))) /
              abelianWalkStdMixTime (μ n) ^ 2) :=
              (Real.sqrt_div (by positivity) _).symm
        _ = Real.sqrt ((R n)⁻¹) := by
              congr 1
              dsimp only [R]
              rw [inv_div]
              field_simp [ht_pos.ne', hγ_pos.ne']
    calc Cε * Real.sqrt ((abelianWalkStdMixTime (μ n) / abelianWalkSpectralGap (μ n)) *
            max 1 (Real.log (1 /
              (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n))))) /
          abelianWalkStdMixTime (μ n)
        = Cε * (Real.sqrt ((abelianWalkStdMixTime (μ n) / abelianWalkSpectralGap (μ n)) *
            max 1 (Real.log (1 /
              (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n))))) /
            abelianWalkStdMixTime (μ n)) := by ring
      _ = Cε * Real.sqrt ((R n)⁻¹) := by rw [hsq_eq]

/-- **Necessity of the gap-times-mixing product condition for cutoff**:
if `(G_n)` is eventually nontrivial and `(G_n, μ_n)` exhibits cutoff, then
`gap(μ_n) * t_mix(μ_n) → ∞`. -/
theorem tendsto_spectralGap_mul_stdMixTime_of_abelianWalkHasCutoff
    (G : ℕ → Type*) [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)]
    [∀ n, DecidableEq (G n)] (μ : ∀ n, G n → ℝ) (hμ : ∀ n, IsProbDist (μ n))
    (hirr : ∀ n, IsIrreducibleAbelianWalk (μ n))
    (hnt : ∀ᶠ n in atTop, Nontrivial (G n))
    (hcut : AbelianWalkHasCutoff G μ) :
    Tendsto (fun n ↦ abelianWalkSpectralGap (μ n) * abelianWalkStdMixTime (μ n))
      atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  let M' : ℝ := max M 1
  have hM'_ge1 : 1 ≤ M' := le_max_right _ _
  let ε : ℝ := (1 / 4 : ℝ) * Real.exp (-2 * M')
  have hε₀ : 0 < ε := by positivity
  have hε_lt : ε < 1 / 2 := by
    have hexp : Real.exp (-2 * M') < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp only [ε]
    linarith
  have hwin_tend := hcut ε hε₀ hε_lt
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hnt.and (hwin_tend.eventually (Iic_mem_nhds zero_lt_one)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hnt_n, hwin_le⟩ := hN n hn
  have hprod_ge1 : 1 ≤ abelianWalkSpectralGap (μ n) * abelianWalkStdMixTime (μ n) :=
    @one_le_abelianWalkSpectralGap_mul_stdMixTime (G n) _ _ _ hnt_n (μ n) (hμ n) (hirr n)
  have hγ_pos : 0 < abelianWalkSpectralGap (μ n) :=
    abelianWalkSpectralGap_pos_of_isIrreducible (hμ n) (hirr n)
  have htmix_pos : 0 < abelianWalkStdMixTime (μ n) := by
    by_contra hle
    have h0 : abelianWalkStdMixTime (μ n) = 0 :=
      le_antisymm (not_lt.mp hle) (abelianWalkMixTime_nonneg _ _)
    rw [h0, mul_zero] at hprod_ge1
    linarith
  have h1mε_le : 1 / (2 * Real.exp 1) ≤ 1 - ε := by
    have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have h1 : 1 / (2 * Real.exp 1) < 1 / 2 := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    linarith
  have ht₁_le_mix : abelianWalkMixTime (μ n) (1 - ε) ≤ abelianWalkStdMixTime (μ n) :=
    abelianWalkMixTime_antitone_eps (hμ n) (hirr n) (by positivity) h1mε_le
  have ht₂_le_2mix : abelianWalkMixTime (μ n) ε ≤ 2 * abelianWalkStdMixTime (μ n) := by
    rw [abelianWalkMixWindow_def] at hwin_le
    have h1 := (div_le_one htmix_pos).mp hwin_le
    linarith
  have hdist_le : abelianWalkDist (μ n) (abelianWalkMixTime (μ n) ε) ≤ ε :=
    abelianWalkDist_abelianWalkMixTime_le (hμ n) (hirr n) hε₀
  have hlb := abelianWalkDist_ge_half_exp_neg_gap (hμ n) (abelianWalkMixTime_nonneg (μ n) ε)
  have hexp_le : Real.exp (-(abelianWalkSpectralGap (μ n) * abelianWalkMixTime (μ n) ε)) ≤
      Real.exp (-2 * M') := by
    have h1 :
        Real.exp (-(abelianWalkSpectralGap (μ n) * abelianWalkMixTime (μ n) ε)) ≤ 2 * ε := by
      linarith
    have h2 : 2 * ε ≤ Real.exp (-2 * M') := by
      dsimp only [ε]
      linarith [Real.exp_pos (-2 * M')]
    exact h1.trans h2
  have hgap_t₂ : 2 * M' ≤ abelianWalkSpectralGap (μ n) * abelianWalkMixTime (μ n) ε := by
    linarith [Real.exp_le_exp.mp hexp_le]
  have hgap_mix2 : abelianWalkSpectralGap (μ n) * abelianWalkMixTime (μ n) ε ≤
      2 * (abelianWalkSpectralGap (μ n) * abelianWalkStdMixTime (μ n)) := by
    nlinarith [mul_le_mul_of_nonneg_left ht₂_le_2mix hγ_pos.le]
  have hle_M' : M' ≤ abelianWalkSpectralGap (μ n) * abelianWalkStdMixTime (μ n) := by linarith
  exact (le_max_left M 1).trans hle_M'

end MainTheorems

section AddEquivTransfer

private lemma abelianWalkStdMixTime_congr_addEquiv
    {G G' : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    (e : G' ≃+ G) (μ : G → ℝ) :
    abelianWalkStdMixTime (fun x ↦ μ (e x)) = abelianWalkStdMixTime μ := by
  have hconv : ∀ (f g : G → ℝ) (x : G'),
      abelianConv (fun y ↦ f (e y)) (fun y ↦ g (e y)) x =
        abelianConv f g (e x) := fun f g x ↦ by
    simp only [abelianConv_apply]
    refine Fintype.sum_equiv e.toEquiv _ _ fun y ↦ ?_
    simp [map_sub]
  have hpow : ∀ (k : ℕ) (x : G'),
      abelianConvPow (fun y ↦ μ (e y)) k x = abelianConvPow μ k (e x) := by
    intro k
    induction k with
    | zero =>
      intro x
      simp [abelianConvPow_zero, Pi.single_apply]
    | succ k ih =>
      intro x
      rw [abelianConvPow_succ, abelianConvPow_succ]
      have h1 : abelianConvPow (fun y ↦ μ (e y)) k = fun y ↦ abelianConvPow μ k (e y) :=
        funext ih
      rw [h1]
      exact hconv μ (abelianConvPow μ k) x
  have hlaw : ∀ (t : ℝ) (x : G'),
      abelianWalkLaw (fun y ↦ μ (e y)) t x = abelianWalkLaw μ t (e x) := by
    intro t x
    rw [abelianWalkLaw_apply_eq_tsum, abelianWalkLaw_apply_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [hpow k x]
  have hdist : ∀ t : ℝ,
      abelianWalkDist (fun y ↦ μ (e y)) t = abelianWalkDist μ t := fun t ↦ by
    rw [abelianWalkDist_def, abelianWalkDist_def, tvDistVec_apply, tvDistVec_apply]
    congr 1
    refine Fintype.sum_equiv e.toEquiv
      (fun x ↦ |abelianWalkLaw (fun y ↦ μ (e y)) t x - TauCeti.uniformProb G' x|)
      (fun y ↦ |abelianWalkLaw μ t y - TauCeti.uniformProb G y|) fun x ↦ ?_
    rw [hlaw t x, TauCeti.uniformProb_apply, TauCeti.uniformProb_apply,
      Fintype.card_congr e.toEquiv]
    rfl
  simp only [abelianWalkStdMixTime_def, abelianWalkMixTime_def]
  simp_rw [hdist]

private lemma isProbDist_comp_addEquiv
    {G G' : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G']
    (e : G' ≃+ G) {μ : G → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (fun x ↦ μ (e x)) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ hμ.nonneg (e x), ?_⟩
  rw [Fintype.sum_equiv e.toEquiv (fun x ↦ μ (e x)) μ (fun _ ↦ rfl)]
  exact hμ.sum_eq_one

private lemma isIrreducibleAbelianWalk_comp_addEquiv
    {G G' : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G']
    (e : G' ≃+ G) {μ : G → ℝ} (hirr : IsIrreducibleAbelianWalk μ) :
    IsIrreducibleAbelianWalk (fun x ↦ μ (e x)) := by
  rw [isIrreducibleAbelianWalk_iff, eq_top_iff]
  rw [isIrreducibleAbelianWalk_iff] at hirr
  intro x _
  have hx : e x ∈ AddSubgroup.closure {s : G | 0 < μ s} := by
    rw [hirr]; trivial
  have him : AddSubgroup.map e.symm.toAddMonoidHom (AddSubgroup.closure {s : G | 0 < μ s}) =
      AddSubgroup.closure (e.symm '' {s : G | 0 < μ s}) :=
    AddMonoidHom.map_closure e.symm.toAddMonoidHom _
  have hmem : x ∈ AddSubgroup.closure (e.symm '' {s : G | 0 < μ s}) := by
    rw [← him]
    exact ⟨e x, hx, by simp⟩
  refine AddSubgroup.closure_mono ?_ hmem
  rintro y ⟨s, hs, rfl⟩
  simpa using hs

private lemma card_support_comp_addEquiv
    {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G']
    (e : G' ≃+ G) (μ : G → ℝ) :
    (abelianWalkSupport (fun x ↦ μ (e x))).card = (abelianWalkSupport μ).card := by
  refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
  · intro x hx
    rw [mem_abelianWalkSupport_iff] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [mem_abelianWalkSupport_iff] at hy ⊢
    simpa using hy

end AddEquivTransfer

section SparseCutoff

/-- **Logarithmic sparsity cutoff characterization**: for a sequence of sparse irreducible abelian
random walks satisfying `μ_⋆⁻¹ ≤ C * log |G_n|` eventually for some `C > 0`, cutoff is
equivalent to `gap(μ_n) * t_mix(μ_n) → ∞`. -/
theorem abelianWalkHasCutoff_iff_product_of_sparse
    (G : ℕ → Type*) [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)]
    [∀ n, DecidableEq (G n)] (μ : ∀ n, G n → ℝ) (hμ : ∀ n, IsProbDist (μ n))
    (hirr : ∀ n, IsIrreducibleAbelianWalk (μ n))
    (hsparse : ∃ C > 0, ∀ᶠ n in atTop,
      (abelianWalkMinProb (μ n) (hμ n))⁻¹ ≤ C * Real.log (Fintype.card (G n) : ℝ)) :
    AbelianWalkHasCutoff G μ ↔
      Tendsto (fun n ↦ abelianWalkSpectralGap (μ n) * abelianWalkStdMixTime (μ n))
        atTop atTop := by
  obtain ⟨C, hC, hsp⟩ := hsparse
  have hnt : ∀ᶠ n in atTop, Nontrivial (G n) := by
    filter_upwards [hsp] with n hn
    have hμs_pos : 0 < abelianWalkMinProb (μ n) (hμ n) := abelianWalkMinProb_pos (hμ n)
    have hμs_le : abelianWalkMinProb (μ n) (hμ n) ≤ 1 := abelianWalkMinProb_le_one (hμ n)
    have hinv_ge1 : 1 ≤ (abelianWalkMinProb (μ n) (hμ n))⁻¹ :=
      one_le_inv₀ hμs_pos |>.mpr hμs_le
    have hlog_pos : 0 < Real.log (Fintype.card (G n) : ℝ) := by
      have h1 : 1 ≤ C * Real.log (Fintype.card (G n) : ℝ) := hinv_ge1.trans hn
      exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h1) hC.le
    have hcard_gt1 : 1 < Fintype.card (G n) := by
      by_contra hle
      have hcard1 : Fintype.card (G n) = 1 := le_antisymm (not_lt.mp hle) Fintype.card_pos
      rw [hcard1, Nat.cast_one, Real.log_one] at hlog_pos
      exact lt_irrefl 0 hlog_pos
    exact Fintype.one_lt_card_iff_nontrivial.mp hcard_gt1
  constructor
  · exact tendsto_spectralGap_mul_stdMixTime_of_abelianWalkHasCutoff G μ hμ hirr hnt
  · intro hprod
    obtain ⟨η, hη_pos, hη⟩ := exists_eta_log_card_le_abelianWalkStdMixTime C hC
    have hlb : ∀ᶠ n in atTop,
        η * Real.log (Fintype.card (G n) : ℝ) ≤ abelianWalkStdMixTime (μ n) := by
      filter_upwards [hsp] with n hn
      have hsupp : ((abelianWalkSupport (μ n)).card : ℝ) ≤
          C * Real.log (Fintype.card (G n) : ℝ) :=
        (card_abelianWalkSupport_le_inv_minProb (hμ n)).trans hn
      let _instSmall : Small.{0} (G n) := Small.mk' (Fintype.equivFin (G n))
      let G' := Shrink.{0} (G n)
      let _instFin' : Fintype G' := Fintype.ofEquiv (G n) (equivShrink (G n))
      let _instDec' : DecidableEq G' := Classical.decEq G'
      let e : G' ≃+ G n := Shrink.addEquiv
      let μ' : G' → ℝ := fun x ↦ μ n (e x)
      have hcard_eq : Fintype.card G' = Fintype.card (G n) := Fintype.card_congr e.toEquiv
      have hsupp' : ((abelianWalkSupport μ').card : ℝ) ≤
          C * Real.log (Fintype.card G' : ℝ) := by
        rw [card_support_comp_addEquiv e (μ n), hcard_eq]
        exact hsupp
      have hbound' := hη μ' (isProbDist_comp_addEquiv e (hμ n))
        (isIrreducibleAbelianWalk_comp_addEquiv e (hirr n)) hsupp'
      rwa [hcard_eq, abelianWalkStdMixTime_congr_addEquiv e (μ n)] at hbound'
    let K : ℝ := max 1 (Real.log (C / η))
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hdiv_tend : Tendsto (fun n ↦
        (abelianWalkSpectralGap (μ n) * abelianWalkStdMixTime (μ n)) /
          max 1 (Real.log (1 / (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n)))))
        atTop atTop := by
      have hK_tend : Tendsto (fun n ↦
          (abelianWalkSpectralGap (μ n) * abelianWalkStdMixTime (μ n)) / K) atTop atTop :=
        hprod.atTop_div_const hK_pos
      refine tendsto_atTop_mono' atTop ?_ hK_tend
      filter_upwards [hsp, hlb, hnt, hprod.eventually (eventually_ge_atTop 0)] with
        n hn hmix hnt_n hp_nn
      have hcard_gt1 : 1 < Fintype.card (G n) :=
        @Fintype.one_lt_card_iff_nontrivial (G n) _ |>.mpr hnt_n
      have hlog_pos : 0 < Real.log (Fintype.card (G n) : ℝ) :=
        Real.log_pos (by exact_mod_cast hcard_gt1)
      have hμs_pos : 0 < abelianWalkMinProb (μ n) (hμ n) := abelianWalkMinProb_pos (hμ n)
      have htmix_pos : 0 < abelianWalkStdMixTime (μ n) :=
        lt_of_lt_of_le (mul_pos hη_pos hlog_pos) hmix
      have hrat_le : 1 / (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n)) ≤
          C / η := by
        calc 1 / (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n))
            = (abelianWalkMinProb (μ n) (hμ n))⁻¹ * (abelianWalkStdMixTime (μ n))⁻¹ := by
                rw [one_div, mul_inv_rev, mul_comm]
          _ ≤ (C * Real.log (Fintype.card (G n) : ℝ)) *
                (η * Real.log (Fintype.card (G n) : ℝ))⁻¹ :=
              mul_le_mul hn (inv_anti₀ (mul_pos hη_pos hlog_pos) hmix)
                (by positivity) (by positivity)
          _ = C / η := by field_simp [hlog_pos.ne']
      have hmax_le : max 1 (Real.log (1 /
          (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n)))) ≤ K := by
        refine max_le_max le_rfl (Real.log_le_log (by positivity) hrat_le)
      have hmax_pos : 0 < max 1 (Real.log (1 /
          (abelianWalkMinProb (μ n) (hμ n) * abelianWalkStdMixTime (μ n)))) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      exact div_le_div_of_nonneg_left hp_nn hmax_pos hmax_le
    exact abelianWalkHasCutoff_of_spectralGap_mul_stdMixTime_div_log G μ hμ hirr hdiv_tend

end SparseCutoff

end Papers.arxiv_2611_23180
