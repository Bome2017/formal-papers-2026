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

public import Papers.arxiv_2608_22122.MixedSellkeSampleSpace

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Pathwise Pressure-Time Inversion for the Mixed-Sellke Construction

This module constructs the deterministic-pressure-parametrized susceptible and removed counts
`suscAtPressure` and `remAtPressure`, the extinction pressure `extinctionPressure`, the calendar
time map `timeAtPressure`, and the inverted cumulative infection pressure `witnessA` on
`MixedSellkeSampleSpace`, establishing their monotonicity, hit-time, and right-constancy
properties.

## Main declarations

- `Papers.«arxiv-2608.22122».initS`, `Papers.«arxiv-2608.22122».initR`, and
  `Papers.«arxiv-2608.22122».initI`: deterministic initial compartment counts summing to `N`.
- `Papers.«arxiv-2608.22122».suscAtPressure`, `Papers.«arxiv-2608.22122».remAtPressure`, and
  `Papers.«arxiv-2608.22122».infIntAtPressure`: compartment counts indexed by cumulative infection
  pressure `a ≥ 0`.
- `Papers.«arxiv-2608.22122».extinctionPressure` and
  `Papers.«arxiv-2608.22122».timeAtPressure`: finite extinction pressure and strict monotone
  clock-to-calendar-time primitive.
- `Papers.«arxiv-2608.22122».witnessA`: pathwise cumulative infection pressure `A_N(t, ω)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_22122

section PathwiseConstruction

/-- Initial susceptible integer count `⌊N s₀⌋₊` for the concrete witness. -/
noncomputable def initS (s₀ : ℝ) (N : ℕ) : ℕ :=
  ⌊(N : ℝ) * s₀⌋₊

/-- Initial removed integer count `⌊N r₀⌋₊` for the concrete witness. -/
noncomputable def initR (r₀ : ℝ) (N : ℕ) : ℕ :=
  ⌊(N : ℝ) * r₀⌋₊

/-- Initial infected integer count `N - initS s₀ N - initR r₀ N` for the concrete witness. -/
noncomputable def initI (s₀ r₀ : ℝ) (N : ℕ) : ℕ :=
  N - initS s₀ N - initR r₀ N

/-- Definitional unfolding of `initS`. -/
theorem initS_def (s₀ : ℝ) (N : ℕ) : initS s₀ N = ⌊(N : ℝ) * s₀⌋₊ := by
  unfold initS
  rfl

/-- Definitional unfolding of `initR`. -/
theorem initR_def (r₀ : ℝ) (N : ℕ) : initR r₀ N = ⌊(N : ℝ) * r₀⌋₊ := by
  unfold initR
  rfl

/-- Definitional unfolding of `initI`. -/
theorem initI_def (s₀ r₀ : ℝ) (N : ℕ) : initI s₀ r₀ N = N - initS s₀ N - initR r₀ N := by
  unfold initI
  rfl

/-- Positivity of initial infected count and exact population conservation
`initS + initI + initR = N` for `N ≥ 1`. -/
theorem init_counts_spec {s₀ ι₀ r₀ : ℝ} (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀)
    (hsum : s₀ + ι₀ + r₀ = 1) {N : ℕ} (hN : 1 ≤ N) :
    initS s₀ N + initR r₀ N < N ∧ 1 ≤ initI s₀ r₀ N ∧
      initS s₀ N + initI s₀ r₀ N + initR r₀ N = N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs_le : (initS s₀ N : ℝ) ≤ (N : ℝ) * s₀ := Nat.floor_le (mul_nonneg hN_pos.le hs₀)
  have hr_le : (initR r₀ N : ℝ) ≤ (N : ℝ) * r₀ := Nat.floor_le (mul_nonneg hN_pos.le hr₀)
  have hlt_real : ((initS s₀ N + initR r₀ N : ℕ) : ℝ) < (N : ℝ) := by
    push_cast
    nlinarith
  have hlt : initS s₀ N + initR r₀ N < N := by exact_mod_cast hlt_real
  refine ⟨hlt, by unfold initI; omega, by unfold initI; omega⟩

private lemma finset_threshold_eventually_eq (s : Finset ℕ) (ω : MixedSellkeSampleSpace)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ δ > 0, ∀ b ∈ Ico a (a + δ), ∀ j ∈ s,
      (ENNReal.ofReal b < witnessThreshold j ω ↔ ENNReal.ofReal a < witnessThreshold j ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ _ _ hj ↦ by simp at hj⟩
  | @insert j s hj ih =>
    obtain ⟨δ₁, hδ₁, hih⟩ := ih
    have hj_step : ∃ δ₂ > 0, ∀ b ∈ Ico a (a + δ₂),
        ENNReal.ofReal b < witnessThreshold j ω ↔
          ENNReal.ofReal a < witnessThreshold j ω := by
      by_cases hlt : ENNReal.ofReal a < witnessThreshold j ω
      · rcases eq_top_or_lt_top (witnessThreshold j ω) with htop | hfin
        · exact ⟨1, one_pos, fun b _ ↦ by simp [htop, ENNReal.ofReal_lt_top]⟩
        · let q : ℝ := (witnessThreshold j ω).toReal
          have hq_eq : ENNReal.ofReal q = witnessThreshold j ω := ENNReal.ofReal_toReal hfin.ne
          have ha_lt_q : a < q := by
            rw [← hq_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha] at hlt
            exact hlt
          refine ⟨q - a, sub_pos.mpr ha_lt_q, fun b hb ↦ ?_⟩
          have hb_lt_q : b < q := by linarith [hb.2]
          have hb0 : 0 ≤ b := ha.trans hb.1
          have hqb : ENNReal.ofReal b < witnessThreshold j ω := by
            rw [← hq_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb0]
            exact hb_lt_q
          exact iff_of_true hqb hlt
      · refine ⟨1, one_pos, fun b hb ↦ iff_of_false (fun hba ↦ hlt ?_) hlt⟩
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hb.1) hba
    obtain ⟨δ₂, hδ₂, hj₂⟩ := hj_step
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb k hk ↦ ?_⟩
    have hb₁ : b ∈ Ico a (a + δ₁) := ⟨hb.1, lt_of_lt_of_le hb.2 (by linarith [min_le_left δ₁ δ₂])⟩
    have hb₂ : b ∈ Ico a (a + δ₂) := ⟨hb.1, lt_of_lt_of_le hb.2 (by linarith [min_le_right δ₁ δ₂])⟩
    rcases Finset.mem_insert.mp hk with rfl | hks
    · exact hj₂ b hb₂
    · exact hih b hb₁ k hks

/-- Number of susceptible individuals remaining at cumulative infection pressure `a`. -/
noncomputable def suscAtPressure (s₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace)
    (a : ℝ) : ℕ :=
  (Finset.filter (fun j : ℕ ↦ ENNReal.ofReal a < witnessThreshold j ω)
    (Finset.range (initS s₀ N))).card

/-- Definitional unfolding of `suscAtPressure`. -/
theorem suscAtPressure_def (s₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace) (a : ℝ) :
    suscAtPressure s₀ N ω a =
      (Finset.filter (fun j : ℕ ↦ ENNReal.ofReal a < witnessThreshold j ω)
        (Finset.range (initS s₀ N))).card := by
  unfold suscAtPressure
  rfl

/-- Initial susceptible count `suscAtPressure s₀ N ω 0 = initS s₀ N`. -/
theorem suscAtPressure_zero (s₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace) :
    suscAtPressure s₀ N ω 0 = initS s₀ N := by
  unfold suscAtPressure
  rw [Finset.filter_eq_self.mpr fun j _ ↦ by simpa using witnessThreshold_pos j ω,
    Finset.card_range]

private lemma suscAtPressure_antitone (s₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace) :
    Antitone (suscAtPressure s₀ N ω) := by
  intro a b hab
  unfold suscAtPressure
  gcongr with j _ hj

private lemma suscAtPressure_eventually_eq_nhdsGE (s₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ δ > 0, ∀ b ∈ Ico a (a + δ), suscAtPressure s₀ N ω b = suscAtPressure s₀ N ω a := by
  obtain ⟨δ, hδ, hiff⟩ := finset_threshold_eventually_eq (Finset.range (initS s₀ N)) ω ha
  refine ⟨δ, hδ, fun b hb ↦ ?_⟩
  unfold suscAtPressure
  congr 1
  exact Finset.filter_congr fun j hj ↦ hiff b hb j hj

/-- Number of removed individuals accumulated at cumulative infection pressure `a`. -/
noncomputable def remAtPressure (τ γ r₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace)
    (a : ℝ) : ℕ :=
  initR r₀ N + witnessClockNat ((N : ℝ) * (γ / τ) * a) ω

/-- Initial removed count `remAtPressure τ γ r₀ N ω 0 = initR r₀ N`. -/
theorem remAtPressure_zero (τ γ r₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace) :
    remAtPressure τ γ r₀ N ω 0 = initR r₀ N := by
  unfold remAtPressure
  rw [mul_zero, witnessClockNat_zero, add_zero]

/-- Real-valued relation between `remAtPressure` and `witnessClock`. -/
theorem remAtPressure_eq_add_witnessClock (τ γ r₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace)
    (a : ℝ) :
    (remAtPressure τ γ r₀ N ω a : ℝ) =
      (initR r₀ N : ℝ) + witnessClock ((N : ℝ) * (γ / τ) * a) ω := by
  unfold remAtPressure
  rw [Nat.cast_add, witnessClock_eq_cast]

private lemma remAtPressure_mono {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (r₀ : ℝ) (N : ℕ)
    (ω : MixedSellkeSampleSpace) :
    Monotone (remAtPressure τ γ r₀ N ω) := by
  intro a b hab
  unfold remAtPressure
  refine Nat.add_le_add_left ?_ _
  have hmul : (N : ℝ) * (γ / τ) * a ≤ (N : ℝ) * (γ / τ) * b :=
    mul_le_mul_of_nonneg_left hab (by positivity)
  exact monotone_witnessClockNat ω hmul

private lemma remAtPressure_eventually_eq_nhdsGE {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (r₀ : ℝ)
    (N : ℕ) (ω : MixedSellkeSampleSpace) (a : ℝ) :
    ∃ δ > 0, ∀ b ∈ Ico a (a + δ), remAtPressure τ γ r₀ N ω b = remAtPressure τ γ r₀ N ω a := by
  let c : ℝ := (N : ℝ) * (γ / τ)
  have hc : 0 ≤ c := by positivity
  have hev : ∀ᶠ y in 𝓝[≥] (c * a), witnessClock y ω = witnessClock (c * a) ω :=
    witnessClock_eventually_eq_nhdsGE (c * a) ω
  obtain ⟨u, hu, hIco⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  let δ₀ : ℝ := u - c * a
  have hδ₀ : 0 < δ₀ := sub_pos.mpr hu
  rcases eq_or_lt_of_le hc with hc0 | hc_pos
  · refine ⟨1, one_pos, fun b _ ↦ ?_⟩
    unfold remAtPressure
    simp only [show (N : ℝ) * (γ / τ) = c from rfl, ← hc0, zero_mul]
  · refine ⟨δ₀ / c, div_pos hδ₀ hc_pos, fun b hb ↦ ?_⟩
    have hmem : c * b ∈ Ico (c * a) u :=
      ⟨mul_le_mul_of_nonneg_left hb.1 hc_pos.le, by
        have := mul_lt_mul_of_pos_left hb.2 hc_pos
        rw [mul_add, mul_div_cancel₀ _ hc_pos.ne'] at this
        dsimp only [δ₀] at this
        linarith⟩
    have hwc := hIco hmem
    dsimp only [Set.mem_ofPred_eq] at hwc
    rw [witnessClock_eq_cast, witnessClock_eq_cast] at hwc
    have hnat : witnessClockNat (c * b) ω = witnessClockNat (c * a) ω :=
      Nat.cast_injective hwc
    unfold remAtPressure
    simp only [show (N : ℝ) * (γ / τ) = c from rfl, hnat]

private lemma remAtPressure_jump_le_one {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (r₀ : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∀ b ∈ Ico (a - δ) a,
      (remAtPressure τ γ r₀ N ω a : ℤ) - (remAtPressure τ γ r₀ N ω b : ℤ) ≤ 1 := by
  let c : ℝ := (N : ℝ) * (γ / τ)
  have hc : 0 < c := by positivity
  obtain ⟨δ₀, hδ₀, hj⟩ := witnessClock_jump_le_one (mul_pos hc ha) ω
  refine ⟨δ₀ / c, div_pos hδ₀ hc, fun b hb ↦ ?_⟩
  have hmem : c * b ∈ Ico (c * a - δ₀) (c * a) := by
    refine ⟨?_, mul_lt_mul_of_pos_left hb.2 hc⟩
    have := mul_le_mul_of_nonneg_left hb.1 hc.le
    rw [mul_sub, mul_div_cancel₀ _ hc.ne'] at this
    exact this
  have hle := hj (c * b) hmem
  have hca : (remAtPressure τ γ r₀ N ω a : ℝ) = initR r₀ N + witnessClock (c * a) ω := by
    rw [remAtPressure_eq_add_witnessClock]
  have hcb : (remAtPressure τ γ r₀ N ω b : ℝ) = initR r₀ N + witnessClock (c * b) ω := by
    rw [remAtPressure_eq_add_witnessClock]
  have hreal : (remAtPressure τ γ r₀ N ω a : ℝ) - (remAtPressure τ γ r₀ N ω b : ℝ) ≤ 1 := by
    linarith
  exact_mod_cast hreal

private lemma tendsto_remAtPressure_atTop {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (r₀ : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) :
    Tendsto (remAtPressure τ γ r₀ N ω) atTop atTop := by
  let c : ℝ := (N : ℝ) * (γ / τ)
  have hc : 0 < c := by positivity
  have hcnt := tendsto_witnessClockNat_atTop ω
  have harg : Tendsto (fun a : ℝ ↦ (c * a).toNNReal) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    refine eventually_atTop.mpr ⟨(b : ℝ) / c, fun a ha ↦ ?_⟩
    have hca : 0 ≤ c * a := by
      have h1 := (div_le_iff₀' hc).mp ha
      linarith [NNReal.coe_nonneg b]
    rw [Real.le_toNNReal_iff_coe_le hca]
    exact (div_le_iff₀' hc).mp ha
  have hcomp := hcnt.comp harg
  refine tendsto_atTop_mono (fun a ↦ ?_) hcomp
  dsimp only [Function.comp_def, remAtPressure]
  by_cases ha : 0 ≤ c * a
  · rw [Real.coe_toNNReal (c * a) ha]
    exact Nat.le_add_left _ _
  · push Not at ha
    rw [Real.toNNReal_of_nonpos ha.le, NNReal.coe_zero, witnessClockNat_zero]
    exact Nat.zero_le _

/-- Signed infected count `N - suscAtPressure - remAtPressure` at cumulative pressure `a`. -/
noncomputable def infIntAtPressure (τ γ s₀ r₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace)
    (a : ℝ) : ℤ :=
  (N : ℤ) - (suscAtPressure s₀ N ω a : ℤ) - (remAtPressure τ γ r₀ N ω a : ℤ)

/-- Definitional unfolding of `infIntAtPressure`. -/
theorem infIntAtPressure_def (τ γ s₀ r₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace) (a : ℝ) :
    infIntAtPressure τ γ s₀ r₀ N ω a =
      (N : ℤ) - (suscAtPressure s₀ N ω a : ℤ) - (remAtPressure τ γ r₀ N ω a : ℤ) := by
  unfold infIntAtPressure
  rfl

/-- Local right-constancy of `infIntAtPressure` at every `a ≥ 0`. -/
theorem infIntAtPressure_eventually_eq_nhdsGE {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ)
    (s₀ r₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace) {a : ℝ} (ha : 0 ≤ a) :
    ∃ δ > 0, ∀ b ∈ Ico a (a + δ),
      infIntAtPressure τ γ s₀ r₀ N ω b = infIntAtPressure τ γ s₀ r₀ N ω a := by
  obtain ⟨δ₁, hδ₁, hs⟩ := suscAtPressure_eventually_eq_nhdsGE s₀ N ω ha
  obtain ⟨δ₂, hδ₂, hr⟩ := remAtPressure_eventually_eq_nhdsGE hτ hγ r₀ N ω a
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb ↦ ?_⟩
  have hb₁ : b ∈ Ico a (a + δ₁) := ⟨hb.1, lt_of_lt_of_le hb.2 (by linarith [min_le_left δ₁ δ₂])⟩
  have hb₂ : b ∈ Ico a (a + δ₂) := ⟨hb.1, lt_of_lt_of_le hb.2 (by linarith [min_le_right δ₁ δ₂])⟩
  simp only [infIntAtPressure, hs b hb₁, hr b hb₂]

/-- Measurability of `infIntAtPressure τ γ s₀ r₀ N ω` in cumulative pressure. -/
theorem measurable_infIntAtPressure {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ)
    (s₀ r₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace) :
    Measurable (infIntAtPressure τ γ s₀ r₀ N ω) := by
  have hs : Measurable (fun a ↦ (suscAtPressure s₀ N ω a : ℤ)) :=
    measurable_from_top.comp (suscAtPressure_antitone s₀ N ω).measurable
  have hr : Measurable (fun a ↦ (remAtPressure τ γ r₀ N ω a : ℤ)) :=
    measurable_from_top.comp (remAtPressure_mono hτ hγ r₀ N ω).measurable
  exact (measurable_const.sub hs).sub hr

/-- Pathwise extinction cumulative infection pressure `a*(ω) = inf {a ≥ 0 | I(a) ≤ 0}`. -/
noncomputable def extinctionPressure (τ γ s₀ r₀ : ℝ) (N : ℕ)
    (ω : MixedSellkeSampleSpace) : ℝ :=
  sInf {a : ℝ | 0 ≤ a ∧ infIntAtPressure τ γ s₀ r₀ N ω a ≤ 0}

/-- Extinction pressure positivity, zero-hitting `I(a*) = 0`, and positivity on `[0, a*)`. -/
theorem extinctionPressure_spec {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) :
    0 < extinctionPressure τ γ s₀ r₀ N ω ∧
      infIntAtPressure τ γ s₀ r₀ N ω (extinctionPressure τ γ s₀ r₀ N ω) = 0 ∧
      (∀ a ∈ Ico 0 (extinctionPressure τ γ s₀ r₀ N ω),
        1 ≤ infIntAtPressure τ γ s₀ r₀ N ω a ∧ infIntAtPressure τ γ s₀ r₀ N ω a ≤ N) := by
  let S : Set ℝ := {a : ℝ | 0 ≤ a ∧ infIntAtPressure τ γ s₀ r₀ N ω a ≤ 0}
  have hS_ne : S.Nonempty := by
    obtain ⟨a, ha⟩ := eventually_atTop.mp
      ((tendsto_remAtPressure_atTop hτ hγ r₀ hN ω).eventually (eventually_ge_atTop N))
    refine ⟨max a 0, le_max_right a 0, ?_⟩
    have hR : N ≤ remAtPressure τ γ r₀ N ω (max a 0) := ha (max a 0) (le_max_left a 0)
    have hR_int : (N : ℤ) ≤ (remAtPressure τ γ r₀ N ω (max a 0) : ℤ) := Int.ofNat_le.mpr hR
    have hS_nn : (0 : ℤ) ≤ (suscAtPressure s₀ N ω (max a 0) : ℤ) := Int.natCast_nonneg _
    unfold infIntAtPressure
    omega
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1⟩
  let a_star : ℝ := extinctionPressure τ γ s₀ r₀ N ω
  have ha_star_nn : 0 ≤ a_star := le_csInf hS_ne fun _ hx ↦ hx.1
  obtain ⟨δ, hδ, hconst⟩ :=
    infIntAtPressure_eventually_eq_nhdsGE hτ.le hγ.le s₀ r₀ N ω ha_star_nn
  have ha_le0 : infIntAtPressure τ γ s₀ r₀ N ω a_star ≤ 0 := by
    obtain ⟨b, hbS, hb_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right a_star hδ)
    have hba : a_star ≤ b := csInf_le hS_bdd hbS
    rw [← hconst b ⟨hba, hb_lt⟩]
    exact hbS.2
  have h0_pos : 1 ≤ infIntAtPressure τ γ s₀ r₀ N ω 0 := by
    have hinit := (init_counts_spec hs₀ hι₀ hr₀ hsum hN).2.1
    unfold infIntAtPressure
    rw [suscAtPressure_zero, remAtPressure_zero]
    unfold initI at hinit
    omega
  have ha_star_pos : 0 < a_star := by
    refine lt_of_le_of_ne ha_star_nn fun heq ↦ ?_
    rw [← heq] at ha_le0
    omega
  obtain ⟨δ₁, hδ₁, hjump⟩ := remAtPressure_jump_le_one hτ hγ r₀ hN ω ha_star_pos
  let b : ℝ := a_star - min δ₁ a_star / 2
  have hb_nn : 0 ≤ b := by
    have : min δ₁ a_star ≤ a_star := min_le_right _ _
    dsimp only [b]
    linarith
  have hb_lt : b < a_star := by
    have : 0 < min δ₁ a_star := lt_min hδ₁ ha_star_pos
    dsimp only [b]
    linarith
  have hb_not_S : b ∉ S := fun hmem ↦ (not_lt_of_ge (csInf_le hS_bdd hmem)) hb_lt
  have hb_ge1 : 1 ≤ infIntAtPressure τ γ s₀ r₀ N ω b := by
    have hnot : ¬ infIntAtPressure τ γ s₀ r₀ N ω b ≤ 0 := fun hle ↦ hb_not_S ⟨hb_nn, hle⟩
    omega
  have hs_anti : suscAtPressure s₀ N ω a_star ≤ suscAtPressure s₀ N ω b :=
    suscAtPressure_antitone s₀ N ω hb_lt.le
  have hr_jump : (remAtPressure τ γ r₀ N ω a_star : ℤ) - (remAtPressure τ γ r₀ N ω b : ℤ) ≤ 1 :=
    hjump b ⟨by dsimp only [b]; linarith [min_le_left δ₁ a_star, lt_min hδ₁ ha_star_pos], hb_lt⟩
  have ha_ge0 : 0 ≤ infIntAtPressure τ γ s₀ r₀ N ω a_star := by
    have hs_int : (suscAtPressure s₀ N ω a_star : ℤ) ≤ (suscAtPressure s₀ N ω b : ℤ) :=
      Int.ofNat_le.mpr hs_anti
    unfold infIntAtPressure at hb_ge1 ⊢
    omega
  have ha_eq0 : infIntAtPressure τ γ s₀ r₀ N ω a_star = 0 := le_antisymm ha_le0 ha_ge0
  refine ⟨ha_star_pos, ha_eq0, fun a ha ↦ ⟨?_, ?_⟩⟩
  · have ha_not_S : a ∉ S := fun hmem ↦ (not_lt_of_ge (csInf_le hS_bdd hmem)) ha.2
    have hnot : ¬ infIntAtPressure τ γ s₀ r₀ N ω a ≤ 0 := fun hle ↦ ha_not_S ⟨ha.1, hle⟩
    omega
  · unfold infIntAtPressure
    omega

private noncomputable def pressureStepDuration (τ γ s₀ r₀ : ℝ) (N : ℕ)
    (ω : MixedSellkeSampleSpace) (u : ℝ) : ℝ :=
  (N : ℝ) / (τ * (infIntAtPressure τ γ s₀ r₀ N ω u : ℝ))

private lemma intervalIntegrable_pressureStepDuration {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) :
    IntervalIntegrable (pressureStepDuration τ γ s₀ r₀ N ω) volume 0
      (extinctionPressure τ γ s₀ r₀ N ω) := by
  have hspec := extinctionPressure_spec hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  let a_star := extinctionPressure τ γ s₀ r₀ N ω
  have hmeas : Measurable (pressureStepDuration τ γ s₀ r₀ N ω) :=
    measurable_const.div (measurable_const.mul
      (measurable_from_top.comp (measurable_infIntAtPressure hτ.le hγ.le s₀ r₀ N ω)))
  have hint_on : IntegrableOn (pressureStepDuration τ γ s₀ r₀ N ω) (Icc 0 a_star) volume := by
    refine IntegrableOn.of_bound measure_Icc_lt_top hmeas.aestronglyMeasurable ((N : ℝ) / τ) ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ ?_
    rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le hu.2 with rfl | hult
    · simp only [pressureStepDuration, show a_star = extinctionPressure τ γ s₀ r₀ N ω from rfl,
        hspec.2.1, Int.cast_zero, mul_zero, div_zero, abs_zero]
      positivity
    · have hbounds := hspec.2.2 u ⟨hu.1, hult⟩
      have h1 : (1 : ℝ) ≤ (infIntAtPressure τ γ s₀ r₀ N ω u : ℝ) := by exact_mod_cast hbounds.1
      have hnn : 0 ≤ pressureStepDuration τ γ s₀ r₀ N ω u := by
        unfold pressureStepDuration
        positivity
      rw [abs_of_nonneg hnn]
      unfold pressureStepDuration
      rw [div_le_div_iff₀ (mul_pos hτ (by linarith)) hτ]
      have hI_mul : τ ≤ τ * (infIntAtPressure τ γ s₀ r₀ N ω u : ℝ) :=
        le_mul_of_one_le_right hτ.le h1
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hspec.1.le).mpr hint_on

/-- Calendar time elapsed to reach cumulative infection pressure `a` on sample path `ω`. -/
noncomputable def timeAtPressure (τ γ s₀ r₀ : ℝ) (N : ℕ)
    (ω : MixedSellkeSampleSpace) (a : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..a, pressureStepDuration τ γ s₀ r₀ N ω u

/-- Zero elapsed time at zero cumulative pressure. -/
theorem timeAtPressure_zero (τ γ s₀ r₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace) :
    timeAtPressure τ γ s₀ r₀ N ω 0 = 0 := by
  unfold timeAtPressure
  exact intervalIntegral.integral_same

/-- Strict monotonicity of `timeAtPressure` on `[0, a*]`. -/
theorem strictMonoOn_timeAtPressure {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) :
    StrictMonoOn (timeAtPressure τ γ s₀ r₀ N ω) (Icc 0 (extinctionPressure τ γ s₀ r₀ N ω)) := by
  have hspec := extinctionPressure_spec hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hint := intervalIntegrable_pressureStepDuration hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  intro a₁ ha₁ a₂ ha₂ hlt
  let m : ℝ := (a₁ + a₂) / 2
  have hm1 : a₁ < m := by dsimp only [m]; linarith
  have hm2 : m < a₂ := by dsimp only [m]; linarith
  have hm_lt : m < extinctionPressure τ γ s₀ r₀ N ω := hm2.trans_le ha₂.2
  have hm_mem : m ∈ Icc 0 (extinctionPressure τ γ s₀ r₀ N ω) :=
    ⟨ha₁.1.trans hm1.le, hm_lt.le⟩
  have h1 : IntervalIntegrable (pressureStepDuration τ γ s₀ r₀ N ω) volume a₁ m :=
    hint.mono_set ((uIcc_subset_Icc ha₁ hm_mem).trans_eq (uIcc_of_le hspec.1.le).symm)
  have h2 : IntervalIntegrable (pressureStepDuration τ γ s₀ r₀ N ω) volume m a₂ :=
    hint.mono_set ((uIcc_subset_Icc hm_mem ha₂).trans_eq (uIcc_of_le hspec.1.le).symm)
  have ha12 : timeAtPressure τ γ s₀ r₀ N ω a₂ - timeAtPressure τ γ s₀ r₀ N ω a₁ =
      ∫ u in a₁..a₂, pressureStepDuration τ γ s₀ r₀ N ω u := by
    unfold timeAtPressure
    exact intervalIntegral.integral_interval_sub_left
      (hint.mono_set ((uIcc_subset_Icc ⟨le_rfl, hspec.1.le⟩ ha₂).trans_eq
        (uIcc_of_le hspec.1.le).symm))
      (hint.mono_set ((uIcc_subset_Icc ⟨le_rfl, hspec.1.le⟩ ha₁).trans_eq
        (uIcc_of_le hspec.1.le).symm))
  have hsplit : ∫ u in a₁..a₂, pressureStepDuration τ γ s₀ r₀ N ω u =
      (∫ u in a₁..m, pressureStepDuration τ γ s₀ r₀ N ω u) +
        (∫ u in m..a₂, pressureStepDuration τ γ s₀ r₀ N ω u) :=
    (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hlow : (m - a₁) * (1 / τ) ≤ ∫ u in a₁..m, pressureStepDuration τ γ s₀ r₀ N ω u := by
    have hconst : ∫ _ in a₁..m, (1 / τ) = (m - a₁) * (1 / τ) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hm1.le intervalIntegrable_const h1 fun u hu ↦ ?_
    have hbounds := hspec.2.2 u ⟨ha₁.1.trans hu.1, hu.2.trans_lt hm_lt⟩
    have hI_le : (infIntAtPressure τ γ s₀ r₀ N ω u : ℝ) ≤ N := by exact_mod_cast hbounds.2
    have hI_pos : (0 : ℝ) < infIntAtPressure τ γ s₀ r₀ N ω u := by
      have : (1 : ℝ) ≤ infIntAtPressure τ γ s₀ r₀ N ω u := by exact_mod_cast hbounds.1
      linarith
    unfold pressureStepDuration
    rw [div_le_div_iff₀ hτ (mul_pos hτ hI_pos)]
    nlinarith
  have hnn2 : 0 ≤ ∫ u in m..a₂, pressureStepDuration τ γ s₀ r₀ N ω u := by
    refine intervalIntegral.integral_nonneg hm2.le fun u hu ↦ ?_
    rcases eq_or_lt_of_le (hu.2.trans ha₂.2) with heq | hult
    · simp [pressureStepDuration, heq, hspec.2.1]
    · have hbounds := hspec.2.2 u ⟨(ha₁.1.trans hm1.le).trans hu.1, hult⟩
      have h1_le : (1 : ℝ) ≤ infIntAtPressure τ γ s₀ r₀ N ω u := by exact_mod_cast hbounds.1
      unfold pressureStepDuration
      positivity
  have hpos_low : 0 < (m - a₁) * (1 / τ) := mul_pos (sub_pos.mpr hm1) (one_div_pos.mpr hτ)
  linarith

/-- Strict positivity of the extinction calendar time
`timeAtPressure ... (extinctionPressure ...)`. -/
theorem timeAtPressure_extinction_pos {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) :
    0 < timeAtPressure τ γ s₀ r₀ N ω (extinctionPressure τ γ s₀ r₀ N ω) := by
  have hspec := extinctionPressure_spec hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hmono := strictMonoOn_timeAtPressure hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  rw [← timeAtPressure_zero τ γ s₀ r₀ N ω]
  exact hmono ⟨le_rfl, hspec.1.le⟩ ⟨hspec.1.le, le_rfl⟩ hspec.1

/-- Local right-affine increment of `timeAtPressure` on `[a, a + δ)`. -/
theorem timeAtPressure_right_affine {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace)
    {a : ℝ} (ha : a ∈ Ico 0 (extinctionPressure τ γ s₀ r₀ N ω)) :
    ∃ δ > 0, a + δ ≤ extinctionPressure τ γ s₀ r₀ N ω ∧
      ∀ b ∈ Ico a (a + δ),
        infIntAtPressure τ γ s₀ r₀ N ω b = infIntAtPressure τ γ s₀ r₀ N ω a ∧
        timeAtPressure τ γ s₀ r₀ N ω b - timeAtPressure τ γ s₀ r₀ N ω a =
          (b - a) * ((N : ℝ) / (τ * (infIntAtPressure τ γ s₀ r₀ N ω a : ℝ))) := by
  have hspec := extinctionPressure_spec hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hint := intervalIntegrable_pressureStepDuration hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  obtain ⟨δ₀, hδ₀, hconst⟩ :=
    infIntAtPressure_eventually_eq_nhdsGE hτ.le hγ.le s₀ r₀ N ω ha.1
  let δ : ℝ := min δ₀ (extinctionPressure τ γ s₀ r₀ N ω - a)
  have hδ : 0 < δ := lt_min hδ₀ (sub_pos.mpr ha.2)
  refine ⟨δ, hδ,
    by dsimp only [δ]; linarith [min_le_right δ₀ (extinctionPressure τ γ s₀ r₀ N ω - a)],
    fun b hb ↦ ?_⟩
  have hmin_left : δ ≤ δ₀ := min_le_left _ _
  have hmin_right : δ ≤ extinctionPressure τ γ s₀ r₀ N ω - a := min_le_right _ _
  have hb_const : infIntAtPressure τ γ s₀ r₀ N ω b = infIntAtPressure τ γ s₀ r₀ N ω a :=
    hconst b ⟨hb.1, by linarith [hb.2, hmin_left]⟩
  refine ⟨hb_const, ?_⟩
  have hba : b ≤ extinctionPressure τ γ s₀ r₀ N ω := by linarith [hb.2, hmin_right]
  have hint_a : IntervalIntegrable (pressureStepDuration τ γ s₀ r₀ N ω) volume 0 a :=
    hint.mono_set ((uIcc_subset_Icc ⟨le_rfl, hspec.1.le⟩ ⟨ha.1, ha.2.le⟩).trans_eq
      (uIcc_of_le hspec.1.le).symm)
  have hint_b : IntervalIntegrable (pressureStepDuration τ γ s₀ r₀ N ω) volume 0 b :=
    hint.mono_set ((uIcc_subset_Icc ⟨le_rfl, hspec.1.le⟩ ⟨ha.1.trans hb.1, hba⟩).trans_eq
      (uIcc_of_le hspec.1.le).symm)
  have hsub : timeAtPressure τ γ s₀ r₀ N ω b - timeAtPressure τ γ s₀ r₀ N ω a =
      ∫ u in a..b, pressureStepDuration τ γ s₀ r₀ N ω u :=
    intervalIntegral.integral_interval_sub_left hint_b hint_a
  have hint_ab : IntervalIntegrable (pressureStepDuration τ γ s₀ r₀ N ω) volume a b :=
    hint.mono_set ((uIcc_subset_Icc ⟨ha.1, ha.2.le⟩ ⟨ha.1.trans hb.1, hba⟩).trans_eq
      (uIcc_of_le hspec.1.le).symm)
  have hcongr : ∫ u in a..b, pressureStepDuration τ γ s₀ r₀ N ω u =
      ∫ _ in a..b, ((N : ℝ) / (τ * (infIntAtPressure τ γ s₀ r₀ N ω a : ℝ))) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hb.1] at hu
    have hu_mem : u ∈ Ico a (a + δ₀) := ⟨hu.1, by linarith [hu.2, hb.2, hmin_left]⟩
    simp [pressureStepDuration, hconst u hu_mem]
  rw [hsub, hcongr, intervalIntegral.integral_const, smul_eq_mul]

/-- Pathwise cumulative infection pressure `A_N(t, ω)` constructed by inverting
`timeAtPressure`. -/
noncomputable def witnessA (τ γ s₀ r₀ : ℝ) (N : ℕ) (ω : MixedSellkeSampleSpace)
    (t : ℝ) : ℝ :=
  if N = 0 then 0
  else if t ≤ 0 then 0
  else if timeAtPressure τ γ s₀ r₀ N ω (extinctionPressure τ γ s₀ r₀ N ω) ≤ t then
    extinctionPressure τ γ s₀ r₀ N ω
  else sSup {a ∈ Icc 0 (extinctionPressure τ γ s₀ r₀ N ω) |
    timeAtPressure τ γ s₀ r₀ N ω a ≤ t}

/-- Nonnegativity and upper bound `0 ≤ witnessA ≤ extinctionPressure`. -/
theorem witnessA_nonneg_and_le {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) (t : ℝ) :
    0 ≤ witnessA τ γ s₀ r₀ N ω t ∧
      witnessA τ γ s₀ r₀ N ω t ≤ extinctionPressure τ γ s₀ r₀ N ω := by
  have hspec := extinctionPressure_spec hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hN0 : N ≠ 0 := by omega
  unfold witnessA
  split_ifs with h1 h2 h3
  · exact absurd h1 hN0
  · exact ⟨le_rfl, hspec.1.le⟩
  · exact ⟨hspec.1.le, le_rfl⟩
  · let S := {a ∈ Icc 0 (extinctionPressure τ γ s₀ r₀ N ω) |
      timeAtPressure τ γ s₀ r₀ N ω a ≤ t}
    have h0 : 0 ∈ S := ⟨⟨le_rfl, hspec.1.le⟩, by rw [timeAtPressure_zero]; linarith⟩
    have hbdd : BddAbove S := ⟨extinctionPressure τ γ s₀ r₀ N ω, fun _ hx ↦ hx.1.2⟩
    exact ⟨le_csSup hbdd h0, csSup_le ⟨0, h0⟩ fun _ hx ↦ hx.1.2⟩

/-- `witnessA` vanishes for all `t ≤ 0`. -/
theorem witnessA_eq_zero_of_nonpos {τ γ s₀ r₀ : ℝ} (N : ℕ) (ω : MixedSellkeSampleSpace)
    {t : ℝ} (ht : t ≤ 0) :
    witnessA τ γ s₀ r₀ N ω t = 0 := by
  unfold witnessA
  by_cases hN : N = 0
  · simp [hN]
  · simp [hN, ht]

/-- Initial condition `witnessA τ γ s₀ r₀ N ω 0 = 0`. -/
theorem witnessA_zero {τ γ s₀ r₀ : ℝ} (N : ℕ) (ω : MixedSellkeSampleSpace) :
    witnessA τ γ s₀ r₀ N ω 0 = 0 :=
  witnessA_eq_zero_of_nonpos N ω le_rfl

/-- Saturation at extinction: `witnessA ... t = extinctionPressure ...` for `t ≥ T*`. -/
theorem witnessA_eq_extinction_of_le {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) {t : ℝ}
    (ht : timeAtPressure τ γ s₀ r₀ N ω (extinctionPressure τ γ s₀ r₀ N ω) ≤ t) :
    witnessA τ γ s₀ r₀ N ω t = extinctionPressure τ γ s₀ r₀ N ω := by
  have hT_pos := timeAtPressure_extinction_pos hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hN0 : N ≠ 0 := by omega
  unfold witnessA
  simp [hN0, not_le.mpr (lt_of_lt_of_le hT_pos ht), ht]

/-- Right-inverse property `timeAtPressure (witnessA t) = t` up to extinction time. -/
theorem timeAtPressure_witnessA {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ timeAtPressure τ γ s₀ r₀ N ω (extinctionPressure τ γ s₀ r₀ N ω)) :
    timeAtPressure τ γ s₀ r₀ N ω (witnessA τ γ s₀ r₀ N ω t) = t := by
  have hspec := extinctionPressure_spec hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hint := intervalIntegrable_pressureStepDuration hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hcont : ContinuousOn (timeAtPressure τ γ s₀ r₀ N ω)
      (Icc 0 (extinctionPressure τ γ s₀ r₀ N ω)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rw [uIcc_of_le hspec.1.le] at hc
    exact hc
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [witnessA_zero, timeAtPressure_zero]
  · rcases eq_or_lt_of_le htT with rfl | ht_lt
    · rw [witnessA_eq_extinction_of_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω le_rfl]
    · have hN0 : N ≠ 0 := by omega
      have hweq : witnessA τ γ s₀ r₀ N ω t =
          sSup {a ∈ Icc 0 (extinctionPressure τ γ s₀ r₀ N ω) |
            timeAtPressure τ γ s₀ r₀ N ω a ≤ t} := by
        unfold witnessA
        simp [hN0, not_le.mpr ht_pos, not_le.mpr ht_lt]
      let S := {a ∈ Icc 0 (extinctionPressure τ γ s₀ r₀ N ω) |
        timeAtPressure τ γ s₀ r₀ N ω a ≤ t}
      have h0 : 0 ∈ S :=
        ⟨⟨le_rfl, hspec.1.le⟩, by rw [timeAtPressure_zero]; exact ht_pos.le⟩
      have hbdd : BddAbove S := ⟨extinctionPressure τ γ s₀ r₀ N ω, fun _ hx ↦ hx.1.2⟩
      have hclosed : IsClosed S :=
        hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hmem : sSup S ∈ S := hclosed.csSup_mem ⟨0, h0⟩ hbdd
      rw [hweq]
      refine le_antisymm hmem.2 ?_
      by_contra! hlt_t
      have hlt_a : sSup S < extinctionPressure τ γ s₀ r₀ N ω := by
        rcases eq_or_lt_of_le hmem.1.2 with heq | hlt
        · rw [heq] at hlt_t
          linarith
        · exact hlt
      obtain ⟨δ, hδ, hmem_nhds⟩ := Metric.continuousWithinAt_iff.mp (hcont (sSup S) hmem.1)
        (t - timeAtPressure τ γ s₀ r₀ N ω (sSup S)) (sub_pos.mpr hlt_t)
      let a' : ℝ := sSup S + min (δ / 2) (extinctionPressure τ γ s₀ r₀ N ω - sSup S)
      have ha'_mem : a' ∈ Icc 0 (extinctionPressure τ γ s₀ r₀ N ω) := by
        refine ⟨by linarith [hmem.1.1, lt_min (half_pos hδ) (sub_pos.mpr hlt_a)], ?_⟩
        linarith [min_le_right (δ / 2) (extinctionPressure τ γ s₀ r₀ N ω - sSup S)]
      have ha'_dist : dist a' (sSup S) < δ := by
        rw [Real.dist_eq, abs_of_pos (by
          have : 0 < min (δ / 2) (extinctionPressure τ γ s₀ r₀ N ω - sSup S) :=
            lt_min (half_pos hδ) (sub_pos.mpr hlt_a)
          dsimp only [a']
          linarith)]
        dsimp only [a']
        linarith [min_le_left (δ / 2) (extinctionPressure τ γ s₀ r₀ N ω - sSup S)]
      have hta' : timeAtPressure τ γ s₀ r₀ N ω a' ≤ t := by
        have hd := hmem_nhds ha'_mem ha'_dist
        rw [Real.dist_eq, abs_lt] at hd
        linarith
      have ha'_le : a' ≤ sSup S := le_csSup hbdd ⟨ha'_mem, hta'⟩
      have : 0 < min (δ / 2) (extinctionPressure τ γ s₀ r₀ N ω - sSup S) :=
        lt_min (half_pos hδ) (sub_pos.mpr hlt_a)
      dsimp only [a'] at ha'_le
      linarith

/-- Left-inverse property `witnessA (timeAtPressure a) = a` for `a ∈ [0, a*]`. -/
theorem witnessA_eq_of_timeAtPressure {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace)
    {a : ℝ} (ha : a ∈ Icc 0 (extinctionPressure τ γ s₀ r₀ N ω)) :
    witnessA τ γ s₀ r₀ N ω (timeAtPressure τ γ s₀ r₀ N ω a) = a := by
  have hspec := extinctionPressure_spec hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have hmono := strictMonoOn_timeAtPressure hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  have ht0 : 0 ≤ timeAtPressure τ γ s₀ r₀ N ω a := by
    rcases eq_or_lt_of_le ha.1 with rfl | hpos
    · rw [timeAtPressure_zero]
    · rw [← timeAtPressure_zero τ γ s₀ r₀ N ω]
      exact (hmono ⟨le_rfl, hspec.1.le⟩ ha hpos).le
  have htT : timeAtPressure τ γ s₀ r₀ N ω a ≤
      timeAtPressure τ γ s₀ r₀ N ω (extinctionPressure τ γ s₀ r₀ N ω) :=
    hmono.monotoneOn ha ⟨hspec.1.le, le_rfl⟩ ha.2
  have hwa := witnessA_nonneg_and_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω (timeAtPressure τ γ s₀ r₀ N ω a)
  have heq := timeAtPressure_witnessA hτ hγ hs₀ hι₀ hr₀ hsum hN ω ht0 htT
  exact hmono.injOn hwa ha heq

/-- Monotonicity of `witnessA` on `[0, ∞)`. -/
theorem witnessA_monotoneOn {τ γ s₀ ι₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hι₀ : 0 < ι₀) (hr₀ : 0 ≤ r₀) (hsum : s₀ + ι₀ + r₀ = 1)
    {N : ℕ} (hN : 1 ≤ N) (ω : MixedSellkeSampleSpace) :
    MonotoneOn (witnessA τ γ s₀ r₀ N ω) (Ici 0) := by
  have hmono := strictMonoOn_timeAtPressure hτ hγ hs₀ hι₀ hr₀ hsum hN ω
  let T_star := timeAtPressure τ γ s₀ r₀ N ω (extinctionPressure τ γ s₀ r₀ N ω)
  intro t₁ ht₁ t₂ ht₂ h12
  rcases le_or_gt T_star t₂ with ht₂T | ht₂T
  · rw [witnessA_eq_extinction_of_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω ht₂T]
    exact (witnessA_nonneg_and_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω t₁).2
  · have ht₁T : t₁ ≤ T_star := h12.trans ht₂T.le
    have hwa₁ := witnessA_nonneg_and_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω t₁
    have hwa₂ := witnessA_nonneg_and_le hτ hγ hs₀ hι₀ hr₀ hsum hN ω t₂
    have heq₁ := timeAtPressure_witnessA hτ hγ hs₀ hι₀ hr₀ hsum hN ω ht₁ ht₁T
    have heq₂ := timeAtPressure_witnessA hτ hγ hs₀ hι₀ hr₀ hsum hN ω ht₂ ht₂T.le
    by_contra! hgt
    have hlt := hmono hwa₂ hwa₁ hgt
    linarith

end PathwiseConstruction

end Papers.arxiv_2608_22122
