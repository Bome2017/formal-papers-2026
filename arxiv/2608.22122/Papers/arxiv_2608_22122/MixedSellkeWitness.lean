/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Izyumtseva, Wasiur R. KhudaBukhsh, M.
   Gabriela M. Gomes, Grzegorz A. Rempala, "From Individual-Based Stochastic Epidemics to
   Heterogeneous SIR Equations", arXiv:2608.22122v1, https://arxiv.org/abs/2608.22122v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22122.FluidLimit
public import Papers.arxiv_2608_22122.MixedSellkePressure

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gamma
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Concrete Mixed-Sellke Epidemic Witness and Non-Vacuity for Theorem 1

This module proves that the pressure-time pathwise processes on
`(MixedSellkeSampleSpace, mixedSellkeMeasure μ)` satisfy the integral equation, Sellke survival
rule, random time-change recovery representation, independence, marginal laws, and initial
convergence hypotheses of `MixedSellkeEpidemic`, yielding `mixedSellkeEpidemicOfMeasure` and the
joint `Gamma(2, 2)` non-vacuity witness `nonvacuous_mixedSellke_gamma` for Theorem 1 (`thm:1`).

## Main declarations

- `Papers.«arxiv-2608.22122».mixedSellkeEpidemicOfMeasure`: concrete inhabitant of
  `MixedSellkeEpidemic` on `(MixedSellkeSampleSpace, mixedSellkeMeasure μ)`.
- `Papers.«arxiv-2608.22122».nonvacuous_mixedSellke_gamma`: joint non-vacuity witness showing
  all hypotheses of `tendsto_mixedSellke_fluidLimit_euclidean` (Theorem 1, `thm:1`) hold jointly
  for a non-degenerate `Gamma(2, 2)` susceptibility distribution.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_22122

section WitnessPaths

private noncomputable def witnessS (τ γ s₀ r₀ : ℝ) (N : ℕ) (t : ℝ)
    (ω : MixedSellkeSampleSpace) : ℕ :=
  if 1 ≤ N then suscAtPressure s₀ N ω (witnessA τ γ s₀ r₀ N ω t) else 0

private noncomputable def witnessR (τ γ s₀ r₀ : ℝ) (N : ℕ) (t : ℝ)
    (ω : MixedSellkeSampleSpace) : ℕ :=
  if 1 ≤ N then remAtPressure τ γ r₀ N ω (witnessA τ γ s₀ r₀ N ω t) else 0

private noncomputable def witnessI (τ γ s₀ r₀ : ℝ) (N : ℕ) (t : ℝ)
    (ω : MixedSellkeSampleSpace) : ℕ :=
  if 1 ≤ N then (infIntAtPressure τ γ s₀ r₀ N ω (witnessA τ γ s₀ r₀ N ω t)).toNat else 0

private lemma witness_sum_eq {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (ω : MixedSellkeSampleSpace) :
    witnessS τ γ s₀ r₀ N t ω + witnessI τ γ s₀ r₀ N t ω + witnessR τ γ s₀ r₀ N t ω = N := by
  have hspec := extinctionPressure_spec hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hwa := witnessA_nonneg_and_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω t
  have hI_nn : 0 ≤ infIntAtPressure τ γ s₀ r₀ N ω (witnessA τ γ s₀ r₀ N ω t) := by
    rcases eq_or_lt_of_le hwa.2 with heq | hlt
    · rw [heq, hspec.2.1]
    · exact le_trans (by norm_num) (hspec.2.2 _ ⟨hwa.1, hlt⟩).1
  simp only [witnessS, witnessI, witnessR, ite_eq_left hN]
  zify [hI_nn]
  rw [Int.toNat_of_nonneg hI_nn, infIntAtPressure_def]
  ring

private lemma witnessA_right_affine {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) {t : ℝ} (ht : 0 ≤ t) :
    ∃ δ > 0, ∀ s ∈ Ico t (t + δ),
      witnessA τ γ s₀ r₀ N ω s =
        witnessA τ γ s₀ r₀ N ω t + (s - t) * (τ * ((witnessI τ γ s₀ r₀ N t ω : ℝ) / N)) := by
  have hspec := extinctionPressure_spec hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a_star := extinctionPressure τ γ s₀ r₀ N ω
  let T_star := timeAtPressure τ γ s₀ r₀ N ω a_star
  rcases le_or_gt T_star t with htT | htT
  · refine ⟨1, one_pos, fun s hs ↦ ?_⟩
    have hwt : witnessA τ γ s₀ r₀ N ω t = a_star :=
      witnessA_eq_extinction_of_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω htT
    have hws : witnessA τ γ s₀ r₀ N ω s = a_star :=
      witnessA_eq_extinction_of_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω (htT.trans hs.1)
    have hwI : witnessI τ γ s₀ r₀ N t ω = 0 := by
      simp [witnessI, hN, hwt, a_star, hspec.2.1]
    rw [hws, hwt, hwI]
    simp
  · let a := witnessA τ γ s₀ r₀ N ω t
    have hwa := witnessA_nonneg_and_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω t
    have hta : timeAtPressure τ γ s₀ r₀ N ω a = t :=
      timeAtPressure_witnessA hτ hγ hs₀ hι₀ hr₀ hsum hN ω ht htT.le
    have ha_lt : a < a_star := by
      rcases eq_or_lt_of_le hwa.2 with heq | hlt
      · rw [show a = a_star from heq] at hta
        exact absurd hta.symm (by dsimp only [T_star] at htT; exact htT.ne)
      · exact hlt
    obtain ⟨δ_a, hδ_a, hδa_le, haff⟩ :=
      timeAtPressure_right_affine hτ hγ hs₀ hι₀ hr₀ hsum hN ω ⟨hwa.1, ha_lt⟩
    have hI_bounds := hspec.2.2 a ⟨hwa.1, ha_lt⟩
    have hI_pos : (0 : ℝ) < infIntAtPressure τ γ s₀ r₀ N ω a := by
      have : (1 : ℝ) ≤ infIntAtPressure τ γ s₀ r₀ N ω a := by exact_mod_cast hI_bounds.1
      linarith
    let c : ℝ := τ * (infIntAtPressure τ γ s₀ r₀ N ω a : ℝ) / N
    have hc_pos : 0 < c := by positivity
    let δ_t : ℝ := δ_a * ((N : ℝ) / (τ * (infIntAtPressure τ γ s₀ r₀ N ω a : ℝ)))
    have hδt_pos : 0 < δ_t := by positivity
    have hI_nat : (witnessI τ γ s₀ r₀ N t ω : ℝ) = (infIntAtPressure τ γ s₀ r₀ N ω a : ℝ) := by
      have hnn : 0 ≤ infIntAtPressure τ γ s₀ r₀ N ω a := by linarith
      simp only [witnessI, ite_eq_left hN]
      exact_mod_cast Int.toNat_of_nonneg hnn
    refine ⟨δ_t, hδt_pos, fun s hs ↦ ?_⟩
    let b : ℝ := a + c * (s - t)
    have hc_inv : c * ((N : ℝ) / (τ * (infIntAtPressure τ γ s₀ r₀ N ω a : ℝ))) = 1 := by
      dsimp only [c]
      field_simp [hN_pos.ne', hτ.ne', hI_pos.ne']
    have hb_ge : a ≤ b := by
      dsimp only [b]
      nlinarith [hs.1]
    have hb_lt : b < a + δ_a := by
      have hst : s - t < δ_t := by linarith [hs.2]
      calc
        b = a + c * (s - t) := rfl
        _ < a + c * δ_t := by nlinarith [hc_pos]
        _ = a + δ_a := by
          dsimp only [δ_t]
          rw [← mul_assoc, mul_comm c δ_a, mul_assoc, hc_inv, mul_one]
    have hb_mem : b ∈ Icc 0 a_star := ⟨hwa.1.trans hb_ge, hb_lt.le.trans hδa_le⟩
    have htb : timeAtPressure τ γ s₀ r₀ N ω b = s := by
      have h1 := (haff b ⟨hb_ge, hb_lt⟩).2
      rw [hta] at h1
      have hmul : (b - a) * ((N : ℝ) / (τ * (infIntAtPressure τ γ s₀ r₀ N ω a : ℝ))) = s - t := by
        calc
          (b - a) * ((N : ℝ) / (τ * (infIntAtPressure τ γ s₀ r₀ N ω a : ℝ))) =
              (s - t) * (c * ((N : ℝ) / (τ * (infIntAtPressure τ γ s₀ r₀ N ω a : ℝ)))) := by
            dsimp only [b]
            ring
          _ = s - t := by rw [hc_inv, mul_one]
      linarith
    have hws : witnessA τ γ s₀ r₀ N ω s = b := by
      rw [← htb]
      exact witnessA_eq_of_timeAtPressure hτ hγ hs₀ hι₀ hr₀ hsum hN ω hb_mem
    rw [hws, hI_nat]
    dsimp only [b, a, c]
    ring

private lemma continuousOn_witnessA {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) :
    ContinuousOn (witnessA τ γ s₀ r₀ N ω) (Ici 0) := by
  have hspec := extinctionPressure_spec hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hmono_t := strictMonoOn_timeAtPressure hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hmono_A := witnessA_monotoneOn hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  let a_star := extinctionPressure τ γ s₀ r₀ N ω
  let T_star := timeAtPressure τ γ s₀ r₀ N ω a_star
  intro t ht
  have hright : ContinuousWithinAt (witnessA τ γ s₀ r₀ N ω) (Ici t) t := by
    obtain ⟨δ, hδ, haff⟩ := witnessA_right_affine hτ hγ hs₀ hι₀ hr₀ hsum hN ω ht
    let c := τ * ((witnessI τ γ s₀ r₀ N t ω : ℝ) / N)
    have hcont_aff : ContinuousWithinAt
        (fun s ↦ witnessA τ γ s₀ r₀ N ω t + (s - t) * c) (Ici t) t :=
      (continuous_const.add
        ((continuous_id.sub continuous_const).mul continuous_const)).continuousWithinAt
    refine hcont_aff.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right t hδ)] with s hs
    exact haff s hs
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hright
  · have hleft : ContinuousWithinAt (witnessA τ γ s₀ r₀ N ω) (Iic t) t := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      rcases lt_or_ge T_star t with htT | htT
      · refine ⟨t - T_star, sub_pos.mpr htT, fun s _ hdist ↦ ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        have hsT : T_star ≤ s := by linarith
        have hwt : witnessA τ γ s₀ r₀ N ω t = a_star :=
          witnessA_eq_extinction_of_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω htT.le
        have hws : witnessA τ γ s₀ r₀ N ω s = a_star :=
          witnessA_eq_extinction_of_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω hsT
        rw [hws, hwt, dist_self]
        exact hε
      · have hwa := witnessA_nonneg_and_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω t
        have hta : timeAtPressure τ γ s₀ r₀ N ω (witnessA τ γ s₀ r₀ N ω t) = t :=
          timeAtPressure_witnessA hτ hγ hs₀ hι₀ hr₀ hsum hN ω ht_pos.le htT
        have ha_pos : 0 < witnessA τ γ s₀ r₀ N ω t := by
          refine lt_of_le_of_ne hwa.1 fun heq ↦ ?_
          rw [← heq, timeAtPressure_zero] at hta
          linarith
        let a' : ℝ := max 0 (witnessA τ γ s₀ r₀ N ω t - ε / 2)
        have ha'_nn : 0 ≤ a' := le_max_left _ _
        have ha'_lt : a' < witnessA τ γ s₀ r₀ N ω t := max_lt ha_pos (by linarith)
        have ha'_le : a' ≤ a_star := ha'_lt.le.trans hwa.2
        let t' : ℝ := timeAtPressure τ γ s₀ r₀ N ω a'
        have ht'_lt : t' < t := by
          rw [← hta]
          exact hmono_t ⟨ha'_nn, ha'_le⟩ hwa ha'_lt
        have ht'_nn : 0 ≤ t' := by
          rcases eq_or_lt_of_le ha'_nn with h0 | hpos
          · dsimp only [t']
            rw [← h0, timeAtPressure_zero]
          · dsimp only [t']
            rw [← timeAtPressure_zero τ γ s₀ r₀ N ω]
            exact (hmono_t ⟨le_rfl, hspec.1.le⟩ ⟨ha'_nn, ha'_le⟩ hpos).le
        refine ⟨t - t', sub_pos.mpr ht'_lt, fun s hs_le hdist ↦ ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        have hs_ge : t' ≤ s := by linarith
        have hwa'_eq : witnessA τ γ s₀ r₀ N ω t' = a' :=
          witnessA_eq_of_timeAtPressure hτ hγ hs₀ hι₀ hr₀ hsum hN ω ⟨ha'_nn, ha'_le⟩
        have hs_lo : a' ≤ witnessA τ γ s₀ r₀ N ω s := by
          rw [← hwa'_eq]
          exact hmono_A ht'_nn (ht'_nn.trans hs_ge) hs_ge
        have hs_hi : witnessA τ γ s₀ r₀ N ω s ≤ witnessA τ γ s₀ r₀ N ω t :=
          hmono_A (ht'_nn.trans hs_ge) ht_pos.le hs_le
        rw [Real.dist_eq, abs_lt]
        have ha_diff : witnessA τ γ s₀ r₀ N ω t - a' ≤ ε / 2 := by
          dsimp only [a']
          linarith [le_max_right (0 : ℝ) (witnessA τ γ s₀ r₀ N ω t - ε / 2)]
        constructor <;> linarith
    have hunion : Ici t ∪ Iic t = univ := Set.Ici_union_Iic
    have hcont_at : ContinuousAt (witnessA τ γ s₀ r₀ N ω) t := by
      rw [← continuousWithinAt_univ, ← hunion]
      exact hright.union hleft
    exact hcont_at.continuousWithinAt

private lemma measurable_witnessA {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) :
    Measurable (witnessA τ γ s₀ r₀ N ω) := by
  have hcont_on := continuousOn_witnessA hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hzero : ∀ t ≤ 0, witnessA τ γ s₀ r₀ N ω t = 0 := fun t ht ↦
    witnessA_eq_zero_of_nonpos N ω ht
  have hcont : Continuous (witnessA τ γ s₀ r₀ N ω) :=
    continuous_iff_continuousAt.mpr fun t ↦ by
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact (continuousAt_const (y := (0 : ℝ))).congr
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ (hzero s (le_of_lt hs)).symm)
      · have hright := hcont_on 0 le_rfl
        have hleft : ContinuousWithinAt (witnessA τ γ s₀ r₀ N ω) (Iic 0) 0 :=
          continuousWithinAt_const.congr (fun s hs ↦ hzero s hs) (hzero 0 le_rfl)
        rw [← continuousWithinAt_univ, ← Set.Ici_union_Iic (a := (0 : ℝ))]
        exact hright.union hleft
      · exact hcont_on.continuousAt (Ici_mem_nhds hgt)
  exact hcont.measurable

private lemma witnessI_intervalIntegrable {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ω : MixedSellkeSampleSpace) :
    IntervalIntegrable (fun u ↦ (witnessI τ γ s₀ r₀ N u ω : ℝ) / N) volume 0 t := by
  have hm_A := measurable_witnessA hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hm_inf := measurable_infIntAtPressure hτ.le hγ.le s₀ r₀ N ω
  have hm_I : Measurable (fun u ↦ (witnessI τ γ s₀ r₀ N u ω : ℝ) / N) := by
    have heq : (fun u ↦ (witnessI τ γ s₀ r₀ N u ω : ℝ) / N) =
        fun u ↦ ((infIntAtPressure τ γ s₀ r₀ N ω (witnessA τ γ s₀ r₀ N ω u)).toNat : ℝ) / N := by
      ext u
      simp [witnessI, hN]
    rw [heq]
    have hm_toNat : Measurable (fun z : ℤ ↦ (z.toNat : ℝ)) :=
      (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
        (measurable_from_top (f := Int.toNat))
    exact (hm_toNat.comp (hm_inf.comp hm_A)).div_const N
  have hint : IntegrableOn (fun u ↦ (witnessI τ γ s₀ r₀ N u ω : ℝ) / N) (Icc 0 t) volume := by
    refine IntegrableOn.of_bound measure_Icc_lt_top hm_I.aestronglyMeasurable 1 ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun u _ ↦ ?_
    have hsum_u := witness_sum_eq hτ hγ hs₀ hι₀ hr₀ hsum hN u ω
    have hle : (witnessI τ γ s₀ r₀ N u ω : ℝ) / N ≤ 1 := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [div_le_one hN_pos]
      exact_mod_cast show witnessI τ γ s₀ r₀ N u ω ≤ N by omega
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hint

private lemma witnessA_eq_integral {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ω : MixedSellkeSampleSpace) :
    witnessA τ γ s₀ r₀ N ω t = τ * ∫ u in (0 : ℝ)..t, (witnessI τ γ s₀ r₀ N u ω : ℝ) / N := by
  have hcont : ContinuousOn (witnessA τ γ s₀ r₀ N ω) (Icc 0 t) :=
    (continuousOn_witnessA hτ hγ hs₀ hι₀ hr₀ hsum hN ω).mono fun _ hx ↦ hx.1
  have hderiv : ∀ u ∈ Ioo 0 t,
      HasDerivWithinAt (witnessA τ γ s₀ r₀ N ω)
        (τ * ((witnessI τ γ s₀ r₀ N u ω : ℝ) / N)) (Ioi u) u := by
    intro u hu
    obtain ⟨δ, hδ, haff⟩ := witnessA_right_affine hτ hγ hs₀ hι₀ hr₀ hsum hN ω hu.1.le
    let c := τ * ((witnessI τ γ s₀ r₀ N u ω : ℝ) / N)
    have hd : HasDerivWithinAt (fun s ↦ witnessA τ γ s₀ r₀ N ω u + (s - u) * c) c (Ioi u) u := by
      have h1 := ((hasDerivWithinAt_id u (Ioi u)).sub_const u).mul_const c |>.const_add
        (witnessA τ γ s₀ r₀ N ω u)
      simpa using h1
    refine hd.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right u hδ)] with s hs
    exact haff s ⟨hs.1.le, hs.2⟩
  have hint := (witnessI_intervalIntegrable hτ hγ hs₀ hι₀ hr₀ hsum hN ht ω).const_mul τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hderiv hint
  rw [witnessA_zero, sub_zero, intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

end WitnessPaths

section WitnessAndNonVacuity

private lemma tendstoInMeasure_const_div_nat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {c : ℝ} (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInMeasure P (fun N _ ↦ a N) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ha (Metric.ball_mem_nhds c hε))
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
  have hlt : |a N - c| < ε := by
    simpa [Real.dist_eq] using hN₀ N hN
  have hemp : {ω : Ω | ε ≤ |a N - c|} = ∅ := by
    ext ω
    simp [hlt]
  dsimp only
  rw [show {x : Ω | ε ≤ ‖a N - c‖} = {ω : Ω | ε ≤ |a N - c|} from rfl, hemp, measure_empty]

private lemma tendsto_floor_mul_div_nat (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ ↦ (⌊(N : ℝ) * x⌋₊ : ℝ) / N) atTop (𝓝 x) := by
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsub : Tendsto (fun N : ℕ ↦ x - (1 : ℝ) / N) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlt := Nat.lt_floor_add_one ((N : ℝ) * x)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_le_iff₀ hN_pos, mul_comm x (N : ℝ)]
    exact Nat.floor_le (a := (N : ℝ) * x) (mul_nonneg hN_pos.le hx)

/-- Explicit finite-population mixed-Sellke epidemic sequence on `MixedSellkeSampleSpace` under
`mixedSellkeMeasure μ`, proving joint inhabitance of `MixedSellkeEpidemic` under the standing
assumptions of Section 2. -/
noncomputable def mixedSellkeEpidemicOfMeasure
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1) :
    MixedSellkeEpidemic (mixedSellkeMeasure μ) μ τ γ s₀ ι₀ r₀ where
  S := witnessS τ γ s₀ r₀
  I := witnessI τ γ s₀ r₀
  R := witnessR τ γ s₀ r₀
  A := fun N t ω ↦ witnessA τ γ s₀ r₀ N ω t
  Q := witnessThreshold
  YR := witnessClock
  sum_eq N hN t _ ω := witness_sum_eq hτ hγ hs₀ hι₀ hr₀ hsum hN t ω
  A_nonneg N hN t _ ω := (witnessA_nonneg_and_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω t).1
  integrable_I N hN t ht ω := witnessI_intervalIntegrable hτ hγ hs₀ hι₀ hr₀ hsum hN ht ω
  A_eq_integral N hN t ht ω := witnessA_eq_integral hτ hγ hs₀ hι₀ hr₀ hsum hN ht ω
  sellke_survival N hN t _ ω := by
    simp only [witnessS, ite_eq_left hN, witnessA_zero, suscAtPressure_zero]
    rw [suscAtPressure_def]
  recovery_time_change N hN t ht ω := by
    have hA_int := witnessA_eq_integral hτ hγ hs₀ hι₀ hr₀ hsum hN ht ω
    have hmul : (N : ℝ) * γ * ∫ u in (0 : ℝ)..t, (witnessI τ γ s₀ r₀ N u ω : ℝ) / N =
        (N : ℝ) * (γ / τ) * witnessA τ γ s₀ r₀ N ω t := by
      rw [hA_int]
      field_simp [hτ.ne']
    have hR0 : (witnessR τ γ s₀ r₀ N 0 ω : ℝ) = (initR r₀ N : ℝ) := by
      simp only [witnessR, ite_eq_left hN, witnessA_zero, remAtPressure_zero]
    have hRt : (witnessR τ γ s₀ r₀ N t ω : ℝ) =
        (initR r₀ N : ℝ) + witnessClock ((N : ℝ) * (γ / τ) * witnessA τ γ s₀ r₀ N ω t) ω := by
      simp only [witnessR, ite_eq_left hN, remAtPressure_eq_add_witnessClock]
    rw [hRt, hR0, hmul]
  indep_Q_S0 N hN := by
    have hconst : (fun ω ↦ witnessS τ γ s₀ r₀ N 0 ω) = fun _ ↦ initS s₀ N := by
      ext ω
      simp only [witnessS, ite_eq_left hN, witnessA_zero, suscAtPressure_zero]
    rw [hconst]
    exact indepFun_const_right _ _
  iIndep_Q := iIndepFun_witnessThreshold μ
  measurable_Q := measurable_witnessThreshold
  measurable_S0 N := by
    have hconst : witnessS τ γ s₀ r₀ N 0 =
        fun _ ↦ if 1 ≤ N then initS s₀ N else 0 := by
      ext ω
      by_cases hN : 1 ≤ N <;> simp [witnessS, hN, witnessA_zero, suscAtPressure_zero]
    rw [hconst]
    exact measurable_const
  law_Q := hasLaw_witnessThreshold μ
  law_YR _ _ := hasLaw_witnessClock μ _
  mono_YR ω _ _ _ _ h := monotone_witnessClock ω h
  tendsto_s0 := by
    have hs_lim : Tendsto (fun N : ℕ ↦ (initS s₀ N : ℝ) / N) atTop (𝓝 s₀) := by
      simpa only [initS_def] using tendsto_floor_mul_div_nat s₀ hs₀
    refine (tendstoInMeasure_const_div_nat (mixedSellkeMeasure μ) (fun N ↦ (initS s₀ N : ℝ) / N)
      hs_lim).congr_left fun N ↦ ?_
    filter_upwards with ω
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN1 : 1 ≤ N := hN
      simp [witnessS, hN1, witnessA_zero, suscAtPressure_zero]
  tendsto_i0 := by
    have hs_lim : Tendsto (fun N : ℕ ↦ (initS s₀ N : ℝ) / N) atTop (𝓝 s₀) := by
      simpa only [initS_def] using tendsto_floor_mul_div_nat s₀ hs₀
    have hr_lim : Tendsto (fun N : ℕ ↦ (initR r₀ N : ℝ) / N) atTop (𝓝 r₀) := by
      simpa only [initR_def] using tendsto_floor_mul_div_nat r₀ hr₀
    have hi_lim : Tendsto (fun N : ℕ ↦ (initI s₀ r₀ N : ℝ) / N) atTop (𝓝 ι₀) := by
      have h1 : Tendsto (fun N : ℕ ↦ 1 - (initS s₀ N : ℝ) / N - (initR r₀ N : ℝ) / N) atTop
          (𝓝 (1 - s₀ - r₀)) := (tendsto_const_nhds.sub hs_lim).sub hr_lim
      rw [show (1 : ℝ) - s₀ - r₀ = ι₀ by linarith] at h1
      refine h1.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hcnt := (init_counts_spec hs₀ hι₀ hr₀ hsum hN).2.2
      have hreal : (initS s₀ N : ℝ) + (initI s₀ r₀ N : ℝ) + (initR r₀ N : ℝ) = N := by
        exact_mod_cast hcnt
      field_simp [hN_pos.ne']
      linarith
    refine (tendstoInMeasure_const_div_nat (mixedSellkeMeasure μ)
      (fun N ↦ (initI s₀ r₀ N : ℝ) / N) hi_lim).congr_left fun N ↦ ?_
    filter_upwards with ω
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [initI_def]
      simp
    · have hN1 : 1 ≤ N := hN
      have hS0 : witnessS τ γ s₀ r₀ N 0 ω = initS s₀ N := by
        simp [witnessS, hN1, witnessA_zero, suscAtPressure_zero]
      have hR0 : witnessR τ γ s₀ r₀ N 0 ω = initR r₀ N := by
        simp [witnessR, hN1, witnessA_zero, remAtPressure_zero]
      have hsum0 := witness_sum_eq hτ hγ hs₀ hι₀ hr₀ hsum hN1 0 ω
      have hI0 : witnessI τ γ s₀ r₀ N 0 ω = initI s₀ r₀ N := by
        have hcnt := (init_counts_spec hs₀ hι₀ hr₀ hsum hN1).2.2
        omega
      rw [hI0]
  tendsto_r0 := by
    have hr_lim : Tendsto (fun N : ℕ ↦ (initR r₀ N : ℝ) / N) atTop (𝓝 r₀) := by
      simpa only [initR_def] using tendsto_floor_mul_div_nat r₀ hr₀
    refine (tendstoInMeasure_const_div_nat (mixedSellkeMeasure μ) (fun N ↦ (initR r₀ N : ℝ) / N)
      hr_lim).congr_left fun N ↦ ?_
    filter_upwards with ω
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN1 : 1 ≤ N := hN
      simp [witnessR, hN1, witnessA_zero, remAtPressure_zero]

/-- Joint non-vacuity witness for Theorem 1 (`thm:1`, `tendsto_mixedSellke_fluidLimit_euclidean`):
for the non-degenerate `Gamma(2, 2)` susceptibility distribution (`∀ c, μ ≠ δ_c`) with `τ = 2`,
`γ = 1`, `s₀ = 4 / 5`, `ι₀ = 1 / 10`, `r₀ = 1 / 10`, `mixedSellkeEpidemicOfMeasure` jointly
satisfies every hypothesis of Theorem 1 and therefore converges uniformly on `[0, T]` in
probability in `EuclideanSpace ℝ (Fin 4)`. -/
theorem nonvacuous_mixedSellke_gamma :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (τ γ s₀ ι₀ r₀ : ℝ)
      (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀),
      μ (Iio 0) = 0 ∧ Integrable id μ ∧ (∀ c : ℝ, μ ≠ Measure.dirac c) ∧
        0 < τ ∧ 0 < γ ∧ 0 < s₀ ∧ 0 < ι₀ ∧ s₀ + r₀ ≤ 1 ∧
        (∀ {T : ℝ}, 0 < T → ∀ {ε : ℝ}, 0 < ε →
          Tendsto (fun N ↦ P {ω | ε ≤
            sSup ((fun t ↦
              ‖!₂[E.sProp N t ω, E.iProp N t ω, E.rProp N t ω, E.A N t ω] -
                !₂[detSusceptible μ τ γ s₀ r₀ t, detInfectious μ τ γ s₀ r₀ t,
                  detRemoved μ τ γ s₀ r₀ t, detPressure μ τ γ s₀ r₀ t]‖) '' Icc 0 T)})
            atTop (𝓝 0)) := by
  let μ : Measure ℝ := gammaMeasure 2 2
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure two_pos two_pos
  have hμ : μ (Iio 0) = 0 :=
    measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx)) (ae_iff.mp (ae_pos_gammaMeasure 2 2))
  have hm1 : Integrable id μ := by
    convert integrable_pow_gammaMeasure two_pos two_pos 1 using 1
    ext x
    simp
  have hnondeg : ∀ c : ℝ, μ ≠ Measure.dirac c := by
    intro c hc
    have hG1 : susceptibilityLaplace μ 1 = 4 / 9 := by
      rw [susceptibilityLaplace_eq_mgf_neg, mgf_id_gammaMeasure two_pos two_pos (by norm_num)]
      norm_num
    have hG2 : susceptibilityLaplace μ 2 = 1 / 4 := by
      rw [susceptibilityLaplace_eq_mgf_neg, mgf_id_gammaMeasure two_pos two_pos (by norm_num)]
      norm_num
    have hdir1 : susceptibilityLaplace (Measure.dirac c) 1 = Real.exp (-c) := by
      simp [susceptibilityLaplace_def]
    have hdir2 : susceptibilityLaplace (Measure.dirac c) 2 = Real.exp (-c) ^ 2 := by
      simp [susceptibilityLaplace_def, ← Real.exp_nat_mul]
    rw [hc, hdir1] at hG1
    rw [hc, hdir2, hG1] at hG2
    norm_num at hG2
  let τ : ℝ := 2
  let γ : ℝ := 1
  let s₀ : ℝ := 4 / 5
  let ι₀ : ℝ := 1 / 10
  let r₀ : ℝ := 1 / 10
  have hτ : 0 < τ := by norm_num [τ]
  have hγ : 0 < γ := by norm_num [γ]
  have hs₀ : 0 < s₀ := by norm_num [s₀]
  have hι₀ : 0 < ι₀ := by norm_num [ι₀]
  have hr₀ : 0 ≤ r₀ := by norm_num [r₀]
  have hsum : s₀ + ι₀ + r₀ = 1 := by norm_num [s₀, ι₀, r₀]
  have hinit : s₀ + r₀ ≤ 1 := by norm_num [s₀, r₀]
  let E := mixedSellkeEpidemicOfMeasure (μ := μ) hτ hγ hs₀.le hι₀ hr₀ hsum
  exact ⟨MixedSellkeSampleSpace, inferInstance, mixedSellkeMeasure μ, inferInstance,
    μ, hprob, τ, γ, s₀, ι₀, r₀, E, hμ, hm1, hnondeg, hτ, hγ, hs₀, hι₀, hinit,
    fun {T} hT {ε} hε ↦ tendsto_mixedSellke_fluidLimit_euclidean hμ hm1 hτ hγ hs₀ hinit E hT hε⟩

end WitnessAndNonVacuity

end Papers.arxiv_2608_22122
