module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indraveni Chebolu, Arnab Mallick, Ch A S
   Murty, Seema Pangal, B S Rajpurohit, Harmesh Rana, "Adaptive Black-Box Exactness Barriers for
   Nearest-Source Girth Estimation in CONGEST", arXiv:2608.17358,
   https://arxiv.org/abs/2608.17358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17358.HardWitnesses
public import Papers.arxiv_2608_17358.BlackBoxModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Per-Call Exactness, Adaptive Workload Barrier, and Packetized Round Barrier

This module formalizes the main lower-bound results from Sections 4.3–4.4 of arXiv:2608.17358:

## Main definitions

- `PacketizedCongestRealization`: sequential unmodified packetized table-exchange realization of a
  `AdaptiveExactification` in CONGEST, where each executed call explicitly serializes every
  vertex's retained nearest-source table `U(S_j, k_j, v)` across incident edges at rate at most
  `recordsPerRound` source records per round without cross-call message reuse.

## Main results

- **Lemma 5 (`lem:layer`)**:
  - `per_call_exactness_uniform`: fixed-parameter uniform-subset bound
    `Pr[Estimate(H_t, S, k) = g_t] ≤ min 1 (3 g_t min(Q, k) / n_t)`.
  - `per_call_exactness_cond` & `per_call_exactness_condExp`: conditional per-call exactness
    bound (Equation (9)).
  - `per_call_exactness_expect_lintegral` & `per_call_exactness_expect`: unconditional expectation
    bound `Pr[output = g_t] ≤ (3 g_t / n_t) 𝔼[B]` (Equation (10)).
- **Theorem 1 (`thm:budget`)**:
  - `adaptive_workload_barrier_lintegral` & `adaptive_workload_barrier`:
    `Pr[𝒜(H_t) = g_t] ≤ (3 g_t / n_t) 𝔼[W]` (Equation (11)).
  - `adaptive_workload_lower_bound`, `adaptive_workload_omega_div_girth`, and
    `adaptive_workload_omega_div_log`: success probability `≥ 2/3` implies
    `𝔼[W] ≥ 2 n_t / (9 g_t) = Ω(n_t / g_t) = Ω(n_t / log n_t)` (Equation (12)).
- **Corollary 2 (`cor:rounds`)**:
  - `packetized_round_barrier` & `packetized_round_barrier_isBigO` (Equation (13)).
  - `packetized_round_lower_bound`, `packetized_round_omega_div_girth`,
    `packetized_round_omega_div_log` (Equation (14)), and `no_sublinear_packetized_exact_girth`.
-/

public section

namespace Papers.arxiv_2608_17358

open SimpleGraph MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped BigOperators ENNReal

section PerCallExactness

private lemma measurableSet_finset_hard {t : ℕ} (E : Set (Finset (HardVertex t))) :
    MeasurableSet E := by
  classical
  have hsing : ∀ S : Finset (HardVertex t), MeasurableSet ({S} : Set (Finset (HardVertex t))) := by
    intro S
    have hEq : ({S} : Set (Finset (HardVertex t))) =
        (⋂ a ∈ S, {T : Finset (HardVertex t) | a ∈ T}) ∩
          (⋂ a ∈ Sᶜ, {T : Finset (HardVertex t) | a ∉ T}) := by
      ext T
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Finset.mem_compl]
      constructor
      · rintro rfl; exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
      · rintro ⟨h1, h2⟩
        ext a
        by_cases ha : a ∈ S
        · exact ⟨fun _ ↦ ha, fun _ ↦ h1 a ha⟩
        · exact ⟨fun hT ↦ absurd hT (h2 a ha), fun hS ↦ absurd hS ha⟩
    rw [hEq]
    exact (Finset.measurableSet_biInter S fun a _ ↦ measurableSet_mem_finset a).inter
      (Finset.measurableSet_biInter Sᶜ fun a _ ↦ measurableSet_notMem_finset a)
  have hE : E = ⋃ S ∈ (Finset.univ.filter fun S : Finset (HardVertex t) ↦ S ∈ E),
      ({S} : Set (Finset (HardVertex t))) := by
    ext S; simp
  rw [hE]
  exact Finset.measurableSet_biUnion _ fun S _ ↦ hsing S

private lemma min_div_crowding_le {t q k : ℕ} (ht : 1 ≤ t) :
    min ((q : ℝ) / (hardOrder t : ℝ)) ((k : ℝ) / ((crowdingCount t : ℝ) + 1)) ≤
      3 * (min q k : ℝ) / (hardOrder t : ℝ) := by
  have hn_pos : (0 : ℝ) < (hardOrder t : ℝ) := by
    rw [hardOrder_eq]; positivity
  have hN_ge : (hardOrder t : ℝ) / 3 ≤ (crowdingCount t : ℝ) := crowdingCount_ge_third ht
  have hN1_ge : (hardOrder t : ℝ) / 3 ≤ (crowdingCount t : ℝ) + 1 := by linarith
  by_cases hqk : q ≤ k
  · have hmin : (min q k : ℝ) = (q : ℝ) := by exact_mod_cast Nat.min_eq_left hqk
    rw [hmin]
    calc min ((q : ℝ) / (hardOrder t : ℝ)) ((k : ℝ) / ((crowdingCount t : ℝ) + 1))
        ≤ (q : ℝ) / (hardOrder t : ℝ) := min_le_left _ _
      _ ≤ 3 * (q : ℝ) / (hardOrder t : ℝ) := by
          have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
          have : (q : ℝ) ≤ 3 * (q : ℝ) := by linarith
          exact div_le_div_of_nonneg_right this hn_pos.le
  · have hkq : k ≤ q := Nat.le_of_not_le hqk
    have hmin : (min q k : ℝ) = (k : ℝ) := by exact_mod_cast Nat.min_eq_right hkq
    rw [hmin]
    calc min ((q : ℝ) / (hardOrder t : ℝ)) ((k : ℝ) / ((crowdingCount t : ℝ) + 1))
        ≤ (k : ℝ) / ((crowdingCount t : ℝ) + 1) := min_le_right _ _
      _ ≤ (k : ℝ) / ((hardOrder t : ℝ) / 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hN1_ge
      _ = 3 * (k : ℝ) / (hardOrder t : ℝ) := by ring

/-- Fixed-parameter core of **Lemma 5 (`lem:layer`)**: for a uniformly random `q`-subset `S` of
`V(H_t)` and capacity `k`, the probability that `Estimate(H_t, S, k) = g_t` is at most
`min 1 (3 g_t min(q, k) / n_t)`. -/
theorem per_call_exactness_uniform {t : ℕ} (ht : 1 ≤ t) (p : BFSParents (hardGraph t))
    {q : ℕ} (hq : q ≤ Fintype.card (HardVertex t)) (k : ℕ) :
    ((uniformSubsetPMF (HardVertex t) q hq).toOuterMeasure
        {S : Finset (HardVertex t) | estimate (hardGraph t) p S k = (hardGirth t : ℕ∞)}).toReal ≤
      min 1 (3 * (hardGirth t : ℝ) * (min q k : ℝ) / (hardOrder t : ℝ)) := by
  classical
  set d := uniformSubsetPMF (HardVertex t) q hq
  set E : Set (Finset (HardVertex t)) :=
    {S | estimate (hardGraph t) p S k = (hardGirth t : ℕ∞)}
  refine le_min ?_ ?_
  · have hle1 : d.toOuterMeasure E ≤ 1 := by
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_finset_hard E)]
      exact prob_le_one
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
  · -- By Corollary 1, exactness requires some cycle vertex `c_i` to be selected and retained
    -- at its left antipodal endpoint `antipodalLeft t i`.
    let Ei : Fin (8 * t + 1) → Set (Finset (HardVertex t)) := fun i ↦
      {S | cycleVertex t i ∈ S ∧
        cycleVertex t i ∈ nearestSources (hardGraph t) S k (antipodalLeft t i)}
    have hsub : E ⊆ ⋃ i : Fin (8 * t + 1), Ei i := by
      intro S hS
      obtain ⟨i, hil, _⟩ := (estimate_hardGraph_eq_girth_iff ht p S k).mp hS
      exact Set.mem_iUnion.mpr ⟨i, (mem_nearestSources_iff.mp hil).1, hil⟩
    have hmeas_union : d.toOuterMeasure E ≤ ∑ i : Fin (8 * t + 1), d.toOuterMeasure (Ei i) := by
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_finset_hard E)]
      have h1 : d.toMeasure E ≤ d.toMeasure (⋃ i : Fin (8 * t + 1), Ei i) := measure_mono hsub
      have h2 : d.toMeasure (⋃ i : Fin (8 * t + 1), Ei i) ≤
          ∑ i : Fin (8 * t + 1), d.toMeasure (Ei i) := by
        simpa using (measure_biUnion_finset_le (μ := d.toMeasure)
          (Finset.univ : Finset (Fin (8 * t + 1))) Ei)
      calc d.toMeasure E
          ≤ ∑ i : Fin (8 * t + 1), d.toMeasure (Ei i) := le_trans h1 h2
        _ = ∑ i : Fin (8 * t + 1), d.toOuterMeasure (Ei i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_finset_hard (Ei i))
    have hsum_real : (d.toOuterMeasure E).toReal ≤
        ∑ i : Fin (8 * t + 1), (d.toOuterMeasure (Ei i)).toReal := by
      have hne : ∀ i ∈ (Finset.univ : Finset (Fin (8 * t + 1))),
          d.toOuterMeasure (Ei i) ≠ ⊤ := fun i _ ↦ by
        rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_finset_hard (Ei i))]
        exact measure_ne_top _ _
      have hle := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) hmeas_union
      rwa [ENNReal.toReal_sum hne] at hle
    have hterm : ∀ i : Fin (8 * t + 1),
        (d.toOuterMeasure (Ei i)).toReal ≤ 3 * (min q k : ℝ) / (hardOrder t : ℝ) := by
      intro i
      let A : Finset (HardVertex t) := crowdingCluster t (antipodalLeft t i).anchor
      have hA_closer : ∀ a ∈ A, (hardGraph t).edist a (antipodalLeft t i) <
          (hardGraph t).edist (cycleVertex t i) (antipodalLeft t i) :=
        crowdingCluster_strictly_closer ht i (Or.inl rfl)
      have hrank := uniform_subset_rank_bound_pmf (hardGraph t) (antipodalLeft t i)
        (cycleVertex t i) A hA_closer hq k
      have hcardV : Fintype.card (HardVertex t) = hardOrder t := HardVertex.card_hardVertex t
      have hcardA : A.card = crowdingCount t := card_crowdingCluster ht (antipodalLeft t i).anchor
      rw [hcardV, hcardA] at hrank
      exact le_trans hrank (min_div_crowding_le ht)
    calc (d.toOuterMeasure E).toReal
        ≤ ∑ i : Fin (8 * t + 1), (d.toOuterMeasure (Ei i)).toReal := hsum_real
      _ ≤ ∑ _i : Fin (8 * t + 1), (3 * (min q k : ℝ) / (hardOrder t : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((8 * t + 1 : ℕ) : ℝ) * (3 * (min q k : ℝ) / (hardOrder t : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 3 * (hardGirth t : ℝ) * (min q k : ℝ) / (hardOrder t : ℝ) := by
          rw [hardGirth_eq]; ring

/-- **Lemma 5 (`lem:layer`)**, Equation (9) (event form): conditional on any `𝒢`-measurable
event `A` and fixed parameter values `Q = q` and `k = k₀`,
`Pr[output = g_t | A, Q = q, k = k₀] ≤ min 1 (3 g_t min(q, k₀) / n_t)`. -/
theorem per_call_exactness_cond {t : ℕ} (ht : 1 ≤ t) {Ω : Type*}
    {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {p : BFSParents (hardGraph t)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (c : FreshExchangeableCall 𝒢 (hardGraph t) p μ)
    {A : Set Ω} (hA : MeasurableSet[𝒢] A) {q k₀ : ℕ}
    (hq : q ≤ Fintype.card (HardVertex t)) :
    μ.real (A ∩ {ω | c.card ω = q ∧ c.cap ω = k₀} ∩ {ω | c.output ω = (hardGirth t : ℕ∞)}) ≤
      min 1 (3 * (hardGirth t : ℝ) * (min q k₀ : ℝ) / (hardOrder t : ℝ)) *
        μ.real (A ∩ {ω | c.card ω = q ∧ c.cap ω = k₀}) := by
  let A' : Set Ω := A ∩ {ω | c.cap ω = k₀}
  have hA' : MeasurableSet[𝒢] A' :=
    hA.inter (c.measurable_cap (measurableSet_singleton k₀))
  let E : Set (Finset (HardVertex t)) :=
    {S | estimate (hardGraph t) p S k₀ = (hardGirth t : ℕ∞)}
  have hL_eq : A ∩ {ω | c.card ω = q ∧ c.cap ω = k₀} ∩ {ω | c.output ω = (hardGirth t : ℕ∞)} =
      A' ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω ∈ E} := by
    ext ω
    simp only [A', E, c.output_eq, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, hq', hk'⟩, hout⟩
      exact ⟨⟨⟨h1, hk'⟩, hq'⟩, by simpa [hk'] using hout⟩
    · rintro ⟨⟨⟨h1, hk'⟩, hq'⟩, hout⟩
      exact ⟨⟨h1, hq', hk'⟩, by simpa [hk'] using hout⟩
  have hR_eq : A ∩ {ω | c.card ω = q ∧ c.cap ω = k₀} = A' ∩ {ω | c.card ω = q} := by
    ext ω
    simp only [A', Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [hL_eq, hR_eq]
  have hmeas := c.measure_inter_event hA' hq E
  have hreal := congrArg ENNReal.toReal hmeas
  simp only [measureReal_def, ENNReal.toReal_mul] at hreal ⊢
  rw [hreal]
  exact mul_le_mul_of_nonneg_right (per_call_exactness_uniform ht p hq k₀) ENNReal.toReal_nonneg

private lemma per_call_exactness_set_ennreal {t : ℕ} (ht : 1 ≤ t) {Ω : Type*}
    {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {p : BFSParents (hardGraph t)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (c : FreshExchangeableCall 𝒢 (hardGraph t) p μ)
    {A : Set Ω} (hA : MeasurableSet[𝒢] A) :
    μ (A ∩ {ω | c.output ω = (hardGirth t : ℕ∞)}) ≤
      ∫⁻ ω in A, ENNReal.ofReal
        (min 1 (3 * (hardGirth t : ℝ) * (c.workload ω : ℝ) / (hardOrder t : ℝ))) ∂μ := by
  let S_pair : ℕ × ℕ → Set Ω := fun qk ↦ A ∩ {ω | c.card ω = qk.1 ∧ c.cap ω = qk.2}
  have hpart_A : A = ⋃ qk : ℕ × ℕ, S_pair qk := by
    ext ω
    simp only [Set.mem_iUnion, S_pair, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω; exact ⟨(c.card ω, c.cap ω), hω, rfl, rfl⟩
    · rintro ⟨_, hω, _, _⟩; exact hω
  have hpart_out : A ∩ {ω | c.output ω = (hardGirth t : ℕ∞)} =
      ⋃ qk : ℕ × ℕ, (S_pair qk ∩ {ω | c.output ω = (hardGirth t : ℕ∞)}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion, S_pair, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hω, hout⟩; exact ⟨(c.card ω, c.cap ω), ⟨hω, rfl, rfl⟩, hout⟩
    · rintro ⟨_, ⟨hω, _, _⟩, hout⟩; exact ⟨hω, hout⟩
  have hdisj : Pairwise (Function.onFun Disjoint S_pair) := by
    intro qk₁ qk₂ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
  have hmeas_pair : ∀ qk : ℕ × ℕ, MeasurableSet (S_pair qk) := fun qk ↦
    c.sub_le _ (hA.inter ((c.measurable_card (measurableSet_singleton qk.1)).inter
      (c.measurable_cap (measurableSet_singleton qk.2))))
  rw [hpart_out, hpart_A, lintegral_iUnion hmeas_pair hdisj]
  refine le_trans (measure_iUnion_le _) (tsum_le_tsum fun ⟨q, k₀⟩ ↦ ?_)
  by_cases hvalid : q ≤ Fintype.card (HardVertex t)
  · have hbound := per_call_exactness_cond ht c hA hvalid (k₀ := k₀)
    have hnn : 0 ≤ min 1 (3 * (hardGirth t : ℝ) * (min q k₀ : ℝ) / (hardOrder t : ℝ)) := by
      refine le_min zero_le_one ?_
      positivity
    have henn : μ (S_pair (q, k₀) ∩ {ω | c.output ω = (hardGirth t : ℕ∞)}) ≤
        ENNReal.ofReal (min 1 (3 * (hardGirth t : ℝ) * (min q k₀ : ℝ) / (hardOrder t : ℝ))) *
          μ (S_pair (q, k₀)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (S_pair (q, k₀) ∩ _)),
        ← ENNReal.ofReal_toReal (measure_ne_top μ (S_pair (q, k₀))),
        ← ENNReal.ofReal_mul hnn]
      exact ENNReal.ofReal_le_ofReal hbound
    have hint_eq : ∫⁻ ω in S_pair (q, k₀), ENNReal.ofReal
        (min 1 (3 * (hardGirth t : ℝ) * (c.workload ω : ℝ) / (hardOrder t : ℝ))) ∂μ =
        ENNReal.ofReal (min 1 (3 * (hardGirth t : ℝ) * (min q k₀ : ℝ) / (hardOrder t : ℝ))) *
          μ (S_pair (q, k₀)) := by
      have hcongr : Set.EqOn
          (fun ω ↦ ENNReal.ofReal
            (min 1 (3 * (hardGirth t : ℝ) * (c.workload ω : ℝ) / (hardOrder t : ℝ))))
          (fun _ ↦ ENNReal.ofReal
            (min 1 (3 * (hardGirth t : ℝ) * (min q k₀ : ℝ) / (hardOrder t : ℝ))))
          (S_pair (q, k₀)) := by
        intro ω hω
        simp only [S_pair, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω
        dsimp only
        rw [c.workload_eq, hω.2.1, hω.2.2]
        simp
      rw [setLIntegral_congr_fun (hmeas_pair (q, k₀)) hcongr, setLIntegral_const]
    rw [hint_eq]
    exact henn
  · have hemp : S_pair (q, k₀) = ∅ := by
      ext ω
      simp only [S_pair, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hq', _⟩
      exact hvalid (hq' ▸ c.card_le ω)
    simp [hemp]

/-- **Lemma 5 (`lem:layer`)**, Equation (9) (`MeasureTheory.condExp` form):
`Pr[output = g_t | 𝒢] ≤ min 1 (3 g_t B / n_t)` almost everywhere. -/
theorem per_call_exactness_condExp {t : ℕ} (ht : 1 ≤ t) {Ω : Type*}
    {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {p : BFSParents (hardGraph t)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (c : FreshExchangeableCall 𝒢 (hardGraph t) p μ) :
    μ[{ω | c.output ω = (hardGirth t : ℕ∞)}.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ≤ᵐ[μ]
      fun ω ↦ min 1 (3 * (hardGirth t : ℝ) * (c.workload ω : ℝ) / (hardOrder t : ℝ)) := by
  let f : Ω → ℝ := {ω | c.output ω = (hardGirth t : ℕ∞)}.indicator (fun _ ↦ (1 : ℝ))
  let g : Ω → ℝ := fun ω ↦
    min 1 (3 * (hardGirth t : ℝ) * (c.workload ω : ℝ) / (hardOrder t : ℝ))
  have hE_meas : MeasurableSet {ω | c.output ω = (hardGirth t : ℕ∞)} := by
    have hpair : Measurable (fun ω ↦ (c.sample ω, c.cap ω)) :=
      c.measurable_sample.prodMk (c.measurable_cap.mono c.sub_le le_rfl)
    have hdisc : MeasurableSet
        {z : Finset (HardVertex t) × ℕ |
          estimate (hardGraph t) p z.1 z.2 = (hardGirth t : ℕ∞)} := by
      have hsing : ∀ z : Finset (HardVertex t) × ℕ, MeasurableSet ({z} : Set _) := by
        rintro ⟨S, k⟩
        have hEq : ({(S, k)} : Set (Finset (HardVertex t) × ℕ)) =
            ({S} : Set _) ×ˢ ({k} : Set _) := by
          ext ⟨a, b⟩; simp
        rw [hEq]
        exact (measurableSet_finset_hard {S}).prod (measurableSet_singleton k)
      exact (Set.to_countable _).measurableSet
    have hEq : {ω | c.output ω = (hardGirth t : ℕ∞)} =
        (fun ω ↦ (c.sample ω, c.cap ω)) ⁻¹'
          {z : Finset (HardVertex t) × ℕ |
            estimate (hardGraph t) p z.1 z.2 = (hardGirth t : ℕ∞)} := by
      ext ω; simp [c.output_eq]
    rw [hEq]
    exact hpair hdisc
  have hf_meas : Measurable f := measurable_const.indicator hE_meas
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      by_cases h : c.output ω = (hardGirth t : ℕ∞) <;> simp [f, h])
  have hg_meas : StronglyMeasurable[𝒢] g := by
    let φ : ℕ → ℝ := fun b ↦ min 1 (3 * (hardGirth t : ℝ) * (b : ℝ) / (hardOrder t : ℝ))
    have hEq : g = φ ∘ c.workload := rfl
    rw [hEq]
    exact ((measurable_of_countable φ).comp c.measurable_workload_pre).stronglyMeasurable
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ le_min zero_le_one (by positivity)
  have hg_le1 : ∀ ω, g ω ≤ 1 := fun ω ↦ min_le_left _ _
  have hg_int : Integrable g μ :=
    Integrable.of_bound (hg_meas.mono c.sub_le).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hg_nn ω)]; exact hg_le1 ω)
  have hdiff_meas : StronglyMeasurable[𝒢] (g - μ[f | 𝒢]) :=
    hg_meas.sub stronglyMeasurable_condExp
  have hdiff_int : Integrable (g - μ[f | 𝒢]) μ := hg_int.sub integrable_condExp
  have _ : SigmaFinite (μ.trim c.sub_le) := (isFiniteMeasure_trim c.sub_le).toSigmaFinite
  have hnn_ae : 0 ≤ᵐ[μ.trim c.sub_le] (g - μ[f | 𝒢]) := by
    refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite (μ := μ.trim c.sub_le)
      (fun s _ _ ↦ (hdiff_int.trim c.sub_le hdiff_meas).integrableOn) fun A hA _ ↦ ?_
    rw [← setIntegral_trim c.sub_le hdiff_meas hA]
    change 0 ≤ ∫ x in A, (g x - μ[f | 𝒢] x) ∂μ
    rw [integral_sub hg_int.integrableOn integrable_condExp.integrableOn,
      setIntegral_condExp c.sub_le hf_int hA, sub_nonneg]
    have hL : ∫ ω in A, f ω ∂μ = μ.real (A ∩ {ω | c.output ω = (hardGirth t : ℕ∞)}) := by
      rw [setIntegral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    have hR : ∫ ω in A, g ω ∂μ =
        (∫⁻ ω in A, ENNReal.ofReal (g ω) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn)
        (hg_meas.mono c.sub_le).aestronglyMeasurable
    rw [hL, hR, measureReal_def]
    have hfin : (∫⁻ ω in A, ENNReal.ofReal (g ω) ∂μ) ≠ ⊤ := by
      have hle : ∫⁻ ω in A, ENNReal.ofReal (g ω) ∂μ ≤ ∫⁻ _ω in A, (1 : ℝ≥0∞) ∂μ :=
        setLIntegral_mono' (c.sub_le _ hA) fun ω _ ↦
          ENNReal.ofReal_le_ofReal (hg_le1 ω) |>.trans (by simp)
      rw [setLIntegral_const, one_mul] at hle
      exact ne_top_of_le_ne_top (measure_ne_top μ A) hle
    exact ENNReal.toReal_mono hfin (per_call_exactness_set_ennreal ht c hA)
  filter_upwards [ae_of_ae_trim c.sub_le hnn_ae] with ω hω
  exact sub_nonneg.mp hω

/-- **Lemma 5 (`lem:layer`)**, Equation (10) (`ℝ≥0∞` form):
`μ {output = g_t} ≤ (3 g_t / n_t) * ∫⁻ B dμ`. -/
theorem per_call_exactness_expect_lintegral {t : ℕ} (ht : 1 ≤ t) {Ω : Type*}
    {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {p : BFSParents (hardGraph t)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (c : FreshExchangeableCall 𝒢 (hardGraph t) p μ) :
    μ {ω | c.output ω = (hardGirth t : ℕ∞)} ≤
      ENNReal.ofReal (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
        ∫⁻ ω, (c.workload ω : ℝ≥0∞) ∂μ := by
  have h1 := per_call_exactness_set_ennreal ht c MeasurableSet.univ
  rw [Set.univ_inter, Measure.restrict_univ] at h1
  have hle : ∫⁻ ω, ENNReal.ofReal
      (min 1 (3 * (hardGirth t : ℝ) * (c.workload ω : ℝ) / (hardOrder t : ℝ))) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
        (c.workload ω : ℝ≥0∞) ∂μ := by
    refine lintegral_mono fun ω ↦ ?_
    calc ENNReal.ofReal (min 1 (3 * (hardGirth t : ℝ) * (c.workload ω : ℝ) / (hardOrder t : ℝ)))
        ≤ ENNReal.ofReal (3 * (hardGirth t : ℝ) * (c.workload ω : ℝ) / (hardOrder t : ℝ)) :=
          ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal ((3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) * (c.workload ω : ℝ)) := by
          congr 1; ring
      _ = ENNReal.ofReal (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
            ENNReal.ofReal (c.workload ω : ℝ) :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) * (c.workload ω : ℝ≥0∞) := by
          rw [ENNReal.ofReal_natCast]
  have hmeas_w : Measurable (fun ω ↦ (c.workload ω : ℝ≥0∞)) :=
    measurable_from_top.comp c.measurable_workload
  rw [lintegral_const_mul _ hmeas_w] at hle
  exact le_trans h1 hle

/-- **Lemma 5 (`lem:layer`)**, Equation (10): for any fresh exchangeable nearest-source call on
`H_t`, `Pr[output = g_t] ≤ (3 g_t / n_t) 𝔼[B]`. -/
theorem per_call_exactness_expect {t : ℕ} (ht : 1 ≤ t) {Ω : Type*}
    {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {p : BFSParents (hardGraph t)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (c : FreshExchangeableCall 𝒢 (hardGraph t) p μ) :
    μ.real {ω | c.output ω = (hardGirth t : ℕ∞)} ≤
      (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) * ∫ ω, (c.workload ω : ℝ) ∂μ := by
  have h1 := per_call_exactness_expect_lintegral ht c
  have hw_meas : Measurable (fun ω ↦ (c.workload ω : ℝ)) :=
    measurable_from_top.comp c.measurable_workload
  have hw_fin : (∫⁻ ω, (c.workload ω : ℝ≥0∞) ∂μ) ≠ ⊤ := by
    have hle : ∫⁻ ω, (c.workload ω : ℝ≥0∞) ∂μ ≤ ∫⁻ _ω, (hardOrder t : ℝ≥0∞) ∂μ := by
      refine lintegral_mono fun ω ↦ ?_
      have hcard : c.workload ω ≤ hardOrder t := by
        rw [← HardVertex.card_hardVertex t, c.workload_eq]
        exact le_trans (min_le_left _ _) (c.card_le ω)
      exact_mod_cast hcard
    rw [lintegral_const] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ _))
      hle
  have hRHS_ne_top :
      ENNReal.ofReal (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
        (∫⁻ ω, (c.workload ω : ℝ≥0∞) ∂μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw_fin
  have hreal := ENNReal.toReal_mono hRHS_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hint_eq : ∫ ω, (c.workload ω : ℝ) ∂μ = (∫⁻ ω, (c.workload ω : ℝ≥0∞) ∂μ).toReal := by
    have h := integral_eq_lintegral_of_nonneg_ae (μ := μ)
      (ae_of_all _ fun ω ↦ (Nat.cast_nonneg (c.workload ω) : (0 : ℝ) ≤ _))
      hw_meas.aestronglyMeasurable
    simpa [ENNReal.ofReal_natCast] using h
  rw [measureReal_def, hint_eq]
  exact hreal

end PerCallExactness

/-! ### Theorem 1 (`thm:budget`): Adaptive retained-source workload barrier -/

section AdaptiveWorkloadBarrier

/-- **Theorem 1 (`thm:budget`)**, extended (`ℝ≥0∞`) unconditional form: for every black-box
exactification `𝒜` on `H_t`, `μ {𝒜(H_t) = g_t} ≤ (3 g_t / n_t) * ∫⁻ W dμ` (holds unconditionally,
even when `∫⁻ W dμ = ∞`). -/
theorem adaptive_workload_barrier_lintegral {t : ℕ} (ht : 1 ≤ t) {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {p : BFSParents (hardGraph t)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (𝒜 : AdaptiveExactification (hardGraph t) p μ) :
    μ {ω | 𝒜.output ω = (hardGirth t : ℕ∞)} ≤
      ENNReal.ofReal (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
        ∫⁻ ω, 𝒜.totalWorkloadENNReal ω ∂μ := by
  have hg_eq : (hardGraph t).egirth = (hardGirth t : ℕ∞) := hardGraph_egirth ht
  have hg_ne_top : (hardGraph t).egirth ≠ ⊤ := by
    rw [hg_eq]; exact ENat.natCast_ne_top _
  -- Almost everywhere on `{𝒜.output = g_t}`, at least one executed call outputs `g_t`.
  have hsub_ae : μ {ω | 𝒜.output ω = (hardGirth t : ℕ∞)} ≤
      μ (⋃ j : ℕ, 𝒜.continueEvent j ∩ {ω | 𝒜.callOutput j ω = (hardGirth t : ℕ∞)}) := by
    have hnull : μ {ω | 𝒜.stopTime ω = ⊤} = 0 := by
      simpa [ae_iff] using 𝒜.stopTime_lt_top_ae
    calc μ {ω | 𝒜.output ω = (hardGirth t : ℕ∞)}
        ≤ μ ((⋃ j : ℕ, 𝒜.continueEvent j ∩ {ω | 𝒜.callOutput j ω = (hardGirth t : ℕ∞)}) ∪
            {ω | 𝒜.stopTime ω = ⊤}) := by
          refine measure_mono fun ω hω ↦ ?_
          by_cases hT : 𝒜.stopTime ω = ⊤
          · exact Or.inr hT
          · left
            rw [← hg_eq] at hω
            obtain ⟨j, hjL, hjout⟩ := 𝒜.exists_callOutput_eq_egirth_of_output_eq hg_ne_top hT hω
            rw [hg_eq] at hjout
            exact Set.mem_iUnion.mpr ⟨j, hjL, hjout⟩
      _ ≤ μ (⋃ j : ℕ, 𝒜.continueEvent j ∩ {ω | 𝒜.callOutput j ω = (hardGirth t : ℕ∞)}) +
            μ {ω | 𝒜.stopTime ω = ⊤} := measure_union_le _ _
      _ = μ (⋃ j : ℕ, 𝒜.continueEvent j ∩ {ω | 𝒜.callOutput j ω = (hardGirth t : ℕ∞)}) := by
          rw [hnull, add_zero]
  -- Countable union bound + Lemma 5 on each restricted call + Tonelli (`lintegral_tsum`).
  have hterm : ∀ j : ℕ,
      μ (𝒜.continueEvent j ∩ {ω | 𝒜.callOutput j ω = (hardGirth t : ℕ∞)}) ≤
        ENNReal.ofReal (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
          ∫⁻ ω, (𝒜.continueEvent j).indicator (fun ω' ↦ (𝒜.callWorkload j ω' : ℝ≥0∞)) ω ∂μ := by
    intro j
    have hL_meas : MeasurableSet (𝒜.continueEvent j) :=
      𝒜.preSampling_le j _ (𝒜.measurableSet_continueEvent j)
    have hcall := per_call_exactness_expect_lintegral ht (𝒜.callOnContinue j)
    have hLHS : (μ.restrict (𝒜.continueEvent j))
        {ω | (𝒜.callOnContinue j).output ω = (hardGirth t : ℕ∞)} =
        μ (𝒜.continueEvent j ∩ {ω | 𝒜.callOutput j ω = (hardGirth t : ℕ∞)}) := by
      rw [Measure.restrict_apply' hL_meas, Set.inter_comm]
      congr 1; ext ω; simp [𝒜.callOnContinue_output]
    have hRHS : ∫⁻ ω, ((𝒜.callOnContinue j).workload ω : ℝ≥0∞)
        ∂(μ.restrict (𝒜.continueEvent j)) =
        ∫⁻ ω, (𝒜.continueEvent j).indicator (fun ω' ↦ (𝒜.callWorkload j ω' : ℝ≥0∞)) ω ∂μ := by
      rw [lintegral_indicator hL_meas]
      congr 1; ext ω; simp [𝒜.callOnContinue_workload]
    rwa [hLHS, hRHS] at hcall
  have hmeas_ind : ∀ j : ℕ, AEMeasurable
      (fun ω ↦ (𝒜.continueEvent j).indicator (fun ω' ↦ (𝒜.callWorkload j ω' : ℝ≥0∞)) ω) μ := by
    intro j
    have hB : Measurable (fun ω ↦ (𝒜.callWorkload j ω : ℝ≥0∞)) :=
      measurable_from_top.comp (𝒜.measurable_callWorkload j)
    have hL : MeasurableSet (𝒜.continueEvent j) :=
      𝒜.preSampling_le j _ (𝒜.measurableSet_continueEvent j)
    exact (hB.indicator hL).aemeasurable
  calc μ {ω | 𝒜.output ω = (hardGirth t : ℕ∞)}
      ≤ μ (⋃ j : ℕ, 𝒜.continueEvent j ∩ {ω | 𝒜.callOutput j ω = (hardGirth t : ℕ∞)}) := hsub_ae
    _ ≤ ∑' j : ℕ, μ (𝒜.continueEvent j ∩ {ω | 𝒜.callOutput j ω = (hardGirth t : ℕ∞)}) :=
        measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
          ∫⁻ ω, (𝒜.continueEvent j).indicator (fun ω' ↦ (𝒜.callWorkload j ω' : ℝ≥0∞)) ω ∂μ :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
          ∑' j : ℕ, ∫⁻ ω,
            (𝒜.continueEvent j).indicator (fun ω' ↦ (𝒜.callWorkload j ω' : ℝ≥0∞)) ω ∂μ := by
        rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
          ∫⁻ ω, 𝒜.totalWorkloadENNReal ω ∂μ := by
        rw [← lintegral_tsum hmeas_ind]
        congr 2
        ext ω
        exact (𝒜.totalWorkloadENNReal_eq_tsum ω).symm

/-- **Theorem 1 (`thm:budget`)**, Equation (11): for every black-box exactification `𝒜` on `H_t`
with integrable total workload `W`, `Pr[𝒜(H_t) = g_t] ≤ (3 g_t / n_t) 𝔼[W]`. -/
theorem adaptive_workload_barrier {t : ℕ} (ht : 1 ≤ t) {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {p : BFSParents (hardGraph t)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (𝒜 : AdaptiveExactification (hardGraph t) p μ)
    (hW : Integrable 𝒜.totalWorkload μ) :
    μ.real {ω | 𝒜.output ω = (hardGirth t : ℕ∞)} ≤
      (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) * ∫ ω, 𝒜.totalWorkload ω ∂μ := by
  have h1 := adaptive_workload_barrier_lintegral ht 𝒜
  have hW_nn : ∀ ω, 0 ≤ 𝒜.totalWorkload ω := 𝒜.totalWorkload_nonneg
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (𝒜.totalWorkload ω) ∂μ =
      ∫⁻ ω, 𝒜.totalWorkloadENNReal ω ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [𝒜.totalWorkloadENNReal_ne_top_ae] with ω hω
    rw [𝒜.totalWorkload_eq_toReal]
    exact ENNReal.ofReal_toReal hω
  have hlint_fin : (∫⁻ ω, 𝒜.totalWorkloadENNReal ω ∂μ) ≠ ⊤ := by
    rw [← hlint_eq]
    exact ne_of_lt (hasFiniteIntegral_iff_ofReal (ae_of_all _ hW_nn) |>.mp hW.hasFiniteIntegral)
  have hRHS_fin :
      ENNReal.ofReal (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
        ∫⁻ ω, 𝒜.totalWorkloadENNReal ω ∂μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlint_fin
  have hreal := ENNReal.toReal_mono hRHS_fin h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hint : ∫ ω, 𝒜.totalWorkload ω ∂μ = (∫⁻ ω, 𝒜.totalWorkloadENNReal ω ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hW_nn)
      𝒜.measurable_totalWorkload.aestronglyMeasurable, hlint_eq]
  rw [measureReal_def, hint]
  exact hreal

/-- **Theorem 1 (`thm:budget`)**, Equation (12) (explicit non-asymptotic bounds): achieving
exact-girth probability at least `2 / 3` on `H_t` (`t ≥ 1`) requires
`𝔼[W] ≥ 2 n_t / (9 g_t)` and `𝔼[W] ≥ (2 log 2 / 81) · n_t / log n_t`. -/
theorem adaptive_workload_lower_bound {t : ℕ} (ht : 1 ≤ t) {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {p : BFSParents (hardGraph t)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (𝒜 : AdaptiveExactification (hardGraph t) p μ)
    (hW : Integrable 𝒜.totalWorkload μ)
    (hsucc : (2 : ℝ) / 3 ≤ μ.real {ω | 𝒜.output ω = (hardGirth t : ℕ∞)}) :
    2 * (hardOrder t : ℝ) / (9 * (hardGirth t : ℝ)) ≤ ∫ ω, 𝒜.totalWorkload ω ∂μ ∧
    (2 * Real.log 2 / 81) * ((hardOrder t : ℝ) / Real.log (hardOrder t : ℝ)) ≤
      ∫ ω, 𝒜.totalWorkload ω ∂μ := by
  have hbar := adaptive_workload_barrier ht 𝒜 hW
  have hn_pos : (0 : ℝ) < (hardOrder t : ℝ) := by rw [hardOrder_eq]; positivity
  have hg_pos : (0 : ℝ) < (hardGirth t : ℝ) := by rw [hardGirth_eq]; positivity
  have h1 : 2 * (hardOrder t : ℝ) / (9 * (hardGirth t : ℝ)) ≤ ∫ ω, 𝒜.totalWorkload ω ∂μ := by
    have hle : (2 : ℝ) / 3 ≤
        (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) * ∫ ω, 𝒜.totalWorkload ω ∂μ :=
      le_trans hsucc hbar
    have hpos : (0 : ℝ) < 3 * (hardGirth t : ℝ) / (hardOrder t : ℝ) := by positivity
    have hdiv := (div_le_iff₀' hpos).mpr hle
    have heq : (2 : ℝ) / 3 / (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) =
        2 * (hardOrder t : ℝ) / (9 * (hardGirth t : ℝ)) := by
      field_simp
      ring
    rwa [heq] at hdiv
  refine ⟨h1, ?_⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hlo, _⟩ := log_hardOrder_bounds ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlog_pos : (0 : ℝ) < Real.log (hardOrder t : ℝ) := by nlinarith
  have hg_le : (hardGirth t : ℝ) ≤ 9 / Real.log 2 * Real.log (hardOrder t : ℝ) := by
    have hg9 : (hardGirth t : ℝ) ≤ 9 * (t : ℝ) := by
      rw [hardGirth_eq]; push_cast; linarith
    have h9 : 9 * (t : ℝ) ≤ 9 / Real.log 2 * Real.log (hardOrder t : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
    linarith
  have hstep : (2 * Real.log 2 / 81) * ((hardOrder t : ℝ) / Real.log (hardOrder t : ℝ)) ≤
      2 * (hardOrder t : ℝ) / (9 * (hardGirth t : ℝ)) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h9g : 9 * (hardGirth t : ℝ) ≤ 81 / Real.log 2 * Real.log (hardOrder t : ℝ) := by
      have h9 := mul_le_mul_of_nonneg_left hg_le (by norm_num : (0 : ℝ) ≤ 9)
      have heq : 9 * (9 / Real.log 2 * Real.log (hardOrder t : ℝ)) =
          81 / Real.log 2 * Real.log (hardOrder t : ℝ) := by ring
      rwa [heq] at h9
    have hmul : 2 * Real.log 2 * (hardOrder t : ℝ) * (9 * (hardGirth t : ℝ)) ≤
        2 * Real.log 2 * (hardOrder t : ℝ) * (81 / Real.log 2 * Real.log (hardOrder t : ℝ)) :=
      mul_le_mul_of_nonneg_left h9g (by positivity)
    have hsimp : 2 * Real.log 2 * (hardOrder t : ℝ) *
        (81 / Real.log 2 * Real.log (hardOrder t : ℝ)) =
        2 * (hardOrder t : ℝ) * (81 * Real.log (hardOrder t : ℝ)) := by
      field_simp [hlog2.ne']
    linarith
  exact le_trans hstep h1

/-- **Theorem 1 (`thm:budget`)**, Equation (12) (`Ω(n_t / g_t)` asymptotic form). -/
theorem adaptive_workload_omega_div_girth {Ω : ℕ → Type*}
    [mΩ : ∀ t, MeasurableSpace (Ω t)]
    {p : ∀ t, BFSParents (hardGraph t)} {μ : ∀ t, Measure (Ω t)} [∀ t, IsFiniteMeasure (μ t)]
    (𝒜 : ∀ t, AdaptiveExactification (hardGraph t) (p t) (μ t))
    (hW : ∀ t, 1 ≤ t → Integrable (𝒜 t).totalWorkload (μ t))
    (hsucc : ∀ t, 1 ≤ t → (2 : ℝ) / 3 ≤ (μ t).real {ω | (𝒜 t).output ω = (hardGirth t : ℕ∞)}) :
    (fun t : ℕ ↦ (hardOrder t : ℝ) / (hardGirth t : ℝ)) =O[atTop]
      (fun t : ℕ ↦ ∫ ω, (𝒜 t).totalWorkload ω ∂(μ t)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(9 : ℝ) / 2, eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
  have hlb := (adaptive_workload_lower_bound ht (𝒜 t) (hW t ht) (hsucc t ht)).1
  have hnn_int : 0 ≤ ∫ ω, (𝒜 t).totalWorkload ω ∂(μ t) :=
    integral_nonneg fun ω ↦ (𝒜 t).totalWorkload_nonneg ω
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn_int]
  have : 2 * ((hardOrder t : ℝ) / (hardGirth t : ℝ)) / 9 =
      2 * (hardOrder t : ℝ) / (9 * (hardGirth t : ℝ)) := by ring
  linarith

/-- **Theorem 1 (`thm:budget`)**, Equation (12) (`Ω(n_t / log n_t)` asymptotic form). -/
theorem adaptive_workload_omega_div_log {Ω : ℕ → Type*}
    [mΩ : ∀ t, MeasurableSpace (Ω t)]
    {p : ∀ t, BFSParents (hardGraph t)} {μ : ∀ t, Measure (Ω t)} [∀ t, IsFiniteMeasure (μ t)]
    (𝒜 : ∀ t, AdaptiveExactification (hardGraph t) (p t) (μ t))
    (hW : ∀ t, 1 ≤ t → Integrable (𝒜 t).totalWorkload (μ t))
    (hsucc : ∀ t, 1 ≤ t → (2 : ℝ) / 3 ≤ (μ t).real {ω | (𝒜 t).output ω = (hardGirth t : ℕ∞)}) :
    (fun t : ℕ ↦ (hardOrder t : ℝ) / Real.log (hardOrder t : ℝ)) =O[atTop]
      (fun t : ℕ ↦ ∫ ω, (𝒜 t).totalWorkload ω ∂(μ t)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Asymptotics.isBigO_iff]
  refine ⟨81 / (2 * Real.log 2), eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
  have hlb := (adaptive_workload_lower_bound ht (𝒜 t) (hW t ht) (hsucc t ht)).2
  have ⟨hlo, _⟩ := log_hardOrder_bounds ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlog_pos : (0 : ℝ) < Real.log (hardOrder t : ℝ) := by nlinarith
  have hnn_int : 0 ≤ ∫ ω, (𝒜 t).totalWorkload ω ∂(μ t) :=
    integral_nonneg fun ω ↦ (𝒜 t).totalWorkload_nonneg ω
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn_int]
  have hmul := mul_le_mul_of_nonneg_left hlb (by positivity : (0 : ℝ) ≤ 81 / (2 * Real.log 2))
  have hcancel : 81 / (2 * Real.log 2) *
      (2 * Real.log 2 / 81 * ((hardOrder t : ℝ) / Real.log (hardOrder t : ℝ))) =
      (hardOrder t : ℝ) / Real.log (hardOrder t : ℝ) := by
    field_simp [hlog2.ne']
  rwa [hcancel] at hmul

end AdaptiveWorkloadBarrier

/-! ### Corollary 2 (`cor:rounds`): Round barrier for the standard packetized realization -/

section PacketizedRoundBarrier

/-- Standard sequential unmodified packetized CONGEST realization of a `AdaptiveExactification`:
each executed call `j + 1` explicitly exchanges every vertex's complete retained table
`U(S_{j+1}, k_{j+1}, v)` across incident edges at rate at most `recordsPerRound ≥ 1` source
records per CONGEST round, and sequential invocations do not reuse messages across calls. -/
structure PacketizedCongestRealization {V Ω : Type*} [Fintype V] [LinearOrder V]
    [mΩ : MeasurableSpace Ω] {G : SimpleGraph V} {p : BFSParents G} {μ : Measure Ω}
    (𝒜 : AdaptiveExactification G p μ) where
  /-- Maximum number of retained source records transmitted across an edge per CONGEST round. -/
  recordsPerRound : ℕ
  /-- At least one record slot per round (`recordsPerRound ≥ 1`). -/
  recordsPerRound_pos : 1 ≤ recordsPerRound
  /-- Number of CONGEST rounds spent executing call `j + 1`. -/
  callRounds : ℕ → Ω → ℕ
  /-- Total number of CONGEST rounds `R`. -/
  totalRounds : Ω → ℕ
  /-- `callRounds j` is measurable. -/
  measurable_callRounds : ∀ j, Measurable (callRounds j)
  /-- `totalRounds` is measurable. -/
  measurable_totalRounds : Measurable totalRounds
  /-- Unmodified packetized table exchange: in every executed call `j + 1`, exchanging the
  retained nearest-source table `U(S_{j+1}, k_{j+1}, v)` at any vertex `v` takes at least
  `|U(S_{j+1}, k_{j+1}, v)| / recordsPerRound` rounds. -/
  table_exchange_bound : ∀ (j : ℕ) (ω : Ω) (v : V),
    ω ∈ 𝒜.continueEvent j →
    (nearestSources G (𝒜.sample j ω) (𝒜.cap j ω) v).card ≤ recordsPerRound * callRounds j ω
  /-- Sequential invocation with no cross-call message reuse: whenever `T ω = m`,
  `R ω ≥ ∑_{j < m} callRounds j ω`. -/
  sequential_rounds : ∀ (ω : Ω) (m : ℕ),
    𝒜.stopTime ω = (m : WithTop ℕ) →
    ∑ j ∈ Finset.range m, callRounds j ω ≤ totalRounds ω

namespace PacketizedCongestRealization

variable {V Ω : Type*} [Fintype V] [LinearOrder V] [mΩ : MeasurableSpace Ω]
  {G : SimpleGraph V} {p : BFSParents G} {μ : Measure Ω}
  {𝒜 : AdaptiveExactification G p μ}

/-- Pathwise (almost everywhere) linear coupling `W ≤ recordsPerRound · R` derived from
`card_nearestSources` (`|U(S_j, k_j, v)| = min k_j |S_j|`), `|S_j| = Q_j` a.e., and sequential
non-overlapping calls. -/
theorem totalWorkload_le_recordsPerRound_mul_totalRounds_ae [Nonempty V] [IsFiniteMeasure μ]
    (realization : PacketizedCongestRealization 𝒜) :
    ∀ᵐ ω ∂μ, 𝒜.totalWorkload ω ≤
      (realization.recordsPerRound : ℝ) * (realization.totalRounds ω : ℝ) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcard_ae : ∀ j : ℕ, ∀ᵐ ω ∂μ,
      ω ∈ 𝒜.continueEvent j → (𝒜.sample j ω).card = 𝒜.card j ω := by
    intro j
    have hL_meas : MeasurableSet (𝒜.continueEvent j) :=
      𝒜.preSampling_le j _ (𝒜.measurableSet_continueEvent j)
    have h := (𝒜.callOnContinue j).ae_sample_card_eq
    have h' : ∀ᵐ ω ∂(μ.restrict (𝒜.continueEvent j)), (𝒜.sample j ω).card = 𝒜.card j ω := by
      filter_upwards [h] with ω hω
      simpa [𝒜.callOnContinue_sample, 𝒜.callOnContinue_card] using hω
    exact (ae_restrict_iff' hL_meas).mp h'
  have hall_card : ∀ᵐ ω ∂μ, ∀ j : ℕ,
      ω ∈ 𝒜.continueEvent j → (𝒜.sample j ω).card = 𝒜.card j ω :=
    ae_all_iff.mpr hcard_ae
  filter_upwards [𝒜.stopTime_lt_top_ae, hall_card] with ω hT hcards
  cases hm : 𝒜.stopTime ω with
  | top => exact absurd hm hT
  | coe m =>
    rw [𝒜.totalWorkload_of_stopTime_eq hm]
    have hnat : ∑ j ∈ Finset.range m, 𝒜.callWorkload j ω ≤
        realization.recordsPerRound * realization.totalRounds ω := by
      calc ∑ j ∈ Finset.range m, 𝒜.callWorkload j ω
          ≤ ∑ j ∈ Finset.range m, realization.recordsPerRound * realization.callRounds j ω := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < m := Finset.mem_range.mp hj
            have hmem : ω ∈ 𝒜.continueEvent j := by
              rw [𝒜.mem_continueEvent_iff, hm]
              exact WithTop.coe_le_coe.mpr hj_lt
            have hsc : (𝒜.sample j ω).card = 𝒜.card j ω := hcards j hmem
            have htab := realization.table_exchange_bound j ω v₀ hmem
            rw [card_nearestSources, hsc, min_comm, ← 𝒜.callWorkload_eq] at htab
            exact htab
        _ = realization.recordsPerRound * ∑ j ∈ Finset.range m, realization.callRounds j ω := by
            rw [Finset.mul_sum]
        _ ≤ realization.recordsPerRound * realization.totalRounds ω :=
            Nat.mul_le_mul_left _ (realization.sequential_rounds ω m hm)
    exact_mod_cast hnat

/-- Integrability of total CONGEST rounds `R` implies integrability of total workload `W`. -/
lemma integrable_totalWorkload_of_integrable_totalRounds [Nonempty V] [IsFiniteMeasure μ]
    (realization : PacketizedCongestRealization 𝒜)
    (hR : Integrable (fun ω ↦ (realization.totalRounds ω : ℝ)) μ) :
    Integrable 𝒜.totalWorkload μ := by
  refine Integrable.mono' (hR.const_mul (realization.recordsPerRound : ℝ))
    𝒜.measurable_totalWorkload.aestronglyMeasurable ?_
  filter_upwards [realization.totalWorkload_le_recordsPerRound_mul_totalRounds_ae] with ω hω
  rw [Real.norm_of_nonneg (𝒜.totalWorkload_nonneg ω)]
  exact hω

end PacketizedCongestRealization

/-- **Corollary 2 (`cor:rounds`)**, Equation (13) (explicit bound):
`Pr[𝒜(H_t) = g_t] ≤ (3 C g_t / n_t) 𝔼[R]`, where `C = recordsPerRound`. -/
theorem packetized_round_barrier {t : ℕ} (ht : 1 ≤ t) {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {p : BFSParents (hardGraph t)} {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒜 : AdaptiveExactification (hardGraph t) p μ}
    (realization : PacketizedCongestRealization 𝒜)
    (hR : Integrable (fun ω ↦ (realization.totalRounds ω : ℝ)) μ) :
    μ.real {ω | 𝒜.output ω = (hardGirth t : ℕ∞)} ≤
      (3 * (realization.recordsPerRound : ℝ) * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
        ∫ ω, (realization.totalRounds ω : ℝ) ∂μ := by
  have hW : Integrable 𝒜.totalWorkload μ :=
    realization.integrable_totalWorkload_of_integrable_totalRounds hR
  have hbar := adaptive_workload_barrier ht 𝒜 hW
  have hint_le : ∫ ω, 𝒜.totalWorkload ω ∂μ ≤
      (realization.recordsPerRound : ℝ) * ∫ ω, (realization.totalRounds ω : ℝ) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hW (hR.const_mul _)
      realization.totalWorkload_le_recordsPerRound_mul_totalRounds_ae
  calc μ.real {ω | 𝒜.output ω = (hardGirth t : ℕ∞)}
      ≤ (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) * ∫ ω, 𝒜.totalWorkload ω ∂μ := hbar
    _ ≤ (3 * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
          ((realization.recordsPerRound : ℝ) * ∫ ω, (realization.totalRounds ω : ℝ) ∂μ) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (3 * (realization.recordsPerRound : ℝ) * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
          ∫ ω, (realization.totalRounds ω : ℝ) ∂μ := by ring

/-- **Corollary 2 (`cor:rounds`)**, Equation (13) (asymptotic `O(g_t 𝔼[R] / n_t)` form). -/
theorem packetized_round_barrier_isBigO {Ω : ℕ → Type*}
    [mΩ : ∀ t, MeasurableSpace (Ω t)]
    {p : ∀ t, BFSParents (hardGraph t)} {μ : ∀ t, Measure (Ω t)} [∀ t, IsFiniteMeasure (μ t)]
    {𝒜 : ∀ t, AdaptiveExactification (hardGraph t) (p t) (μ t)}
    (realization : ∀ t, PacketizedCongestRealization (𝒜 t))
    {C : ℕ} (hC : ∀ t, 1 ≤ t → (realization t).recordsPerRound ≤ C)
    (hR : ∀ t, 1 ≤ t → Integrable (fun ω ↦ ((realization t).totalRounds ω : ℝ)) (μ t)) :
    (fun t : ℕ ↦ (μ t).real {ω | (𝒜 t).output ω = (hardGirth t : ℕ∞)}) =O[atTop]
      (fun t : ℕ ↦ (hardGirth t : ℝ) *
        (∫ ω, ((realization t).totalRounds ω : ℝ) ∂(μ t)) / (hardOrder t : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 * (C : ℝ), eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
  have hbar := packetized_round_barrier ht (realization t) (hR t ht)
  have hC' : ((realization t).recordsPerRound : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC t ht
  have hnn_int : 0 ≤ ∫ ω, ((realization t).totalRounds ω : ℝ) ∂(μ t) :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (by positivity)]
  calc (μ t).real {ω | (𝒜 t).output ω = (hardGirth t : ℕ∞)}
      ≤ (3 * ((realization t).recordsPerRound : ℝ) * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
          ∫ ω, ((realization t).totalRounds ω : ℝ) ∂(μ t) := hbar
    _ ≤ (3 * (C : ℝ) * (hardGirth t : ℝ) / (hardOrder t : ℝ)) *
          ∫ ω, ((realization t).totalRounds ω : ℝ) ∂(μ t) := by gcongr
    _ = 3 * (C : ℝ) * ((hardGirth t : ℝ) *
          (∫ ω, ((realization t).totalRounds ω : ℝ) ∂(μ t)) / (hardOrder t : ℝ)) := by ring

/-- **Corollary 2 (`cor:rounds`)**, Equation (14) (explicit lower bounds on `𝔼[R]`). -/
theorem packetized_round_lower_bound {t : ℕ} (ht : 1 ≤ t) {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {p : BFSParents (hardGraph t)} {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒜 : AdaptiveExactification (hardGraph t) p μ}
    (realization : PacketizedCongestRealization 𝒜)
    (hR : Integrable (fun ω ↦ (realization.totalRounds ω : ℝ)) μ)
    (hsucc : (2 : ℝ) / 3 ≤ μ.real {ω | 𝒜.output ω = (hardGirth t : ℕ∞)}) :
    2 * (hardOrder t : ℝ) / (9 * (realization.recordsPerRound : ℝ) * (hardGirth t : ℝ)) ≤
      ∫ ω, (realization.totalRounds ω : ℝ) ∂μ ∧
    (2 * Real.log 2 / (81 * (realization.recordsPerRound : ℝ))) *
        ((hardOrder t : ℝ) / Real.log (hardOrder t : ℝ)) ≤
      ∫ ω, (realization.totalRounds ω : ℝ) ∂μ := by
  have hW := realization.integrable_totalWorkload_of_integrable_totalRounds hR
  have ⟨hlb1, hlb2⟩ := adaptive_workload_lower_bound ht 𝒜 hW hsucc
  have hC_pos : (0 : ℝ) < (realization.recordsPerRound : ℝ) := by
    exact_mod_cast realization.recordsPerRound_pos
  have hg_pos : (0 : ℝ) < (hardGirth t : ℝ) := by rw [hardGirth_eq]; positivity
  have hint_le : ∫ ω, 𝒜.totalWorkload ω ∂μ ≤
      (realization.recordsPerRound : ℝ) * ∫ ω, (realization.totalRounds ω : ℝ) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hW (hR.const_mul _)
      realization.totalWorkload_le_recordsPerRound_mul_totalRounds_ae
  constructor
  · have h1 := le_trans hlb1 hint_le
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ (by positivity)).mp h1
    linarith
  · have h2 := le_trans hlb2 hint_le
    have hdiv := (div_le_iff₀' hC_pos).mpr h2
    have heq : (2 * Real.log 2 / 81) * ((hardOrder t : ℝ) / Real.log (hardOrder t : ℝ)) /
        (realization.recordsPerRound : ℝ) =
        (2 * Real.log 2 / (81 * (realization.recordsPerRound : ℝ))) *
          ((hardOrder t : ℝ) / Real.log (hardOrder t : ℝ)) := by ring
    rwa [heq] at hdiv

/-- **Corollary 2 (`cor:rounds`)**, Equation (14) (`Ω(n_t / g_t)` asymptotic form). -/
theorem packetized_round_omega_div_girth {Ω : ℕ → Type*}
    [mΩ : ∀ t, MeasurableSpace (Ω t)]
    {p : ∀ t, BFSParents (hardGraph t)} {μ : ∀ t, Measure (Ω t)} [∀ t, IsFiniteMeasure (μ t)]
    {𝒜 : ∀ t, AdaptiveExactification (hardGraph t) (p t) (μ t)}
    (realization : ∀ t, PacketizedCongestRealization (𝒜 t))
    {C : ℕ} (hC : ∀ t, 1 ≤ t → (realization t).recordsPerRound ≤ C)
    (hR : ∀ t, 1 ≤ t → Integrable (fun ω ↦ ((realization t).totalRounds ω : ℝ)) (μ t))
    (hsucc : ∀ t, 1 ≤ t → (2 : ℝ) / 3 ≤ (μ t).real {ω | (𝒜 t).output ω = (hardGirth t : ℕ∞)}) :
    (fun t : ℕ ↦ (hardOrder t : ℝ) / (hardGirth t : ℝ)) =O[atTop]
      (fun t : ℕ ↦ ∫ ω, ((realization t).totalRounds ω : ℝ) ∂(μ t)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨9 * (C : ℝ) / 2, eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
  have hlb := (packetized_round_lower_bound ht (realization t) (hR t ht) (hsucc t ht)).1
  have hC_pos : (0 : ℝ) < ((realization t).recordsPerRound : ℝ) := by
    exact_mod_cast (realization t).recordsPerRound_pos
  have hC_le : ((realization t).recordsPerRound : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC t ht
  have hg_pos : (0 : ℝ) < (hardGirth t : ℝ) := by rw [hardGirth_eq]; positivity
  have hnn_int : 0 ≤ ∫ ω, ((realization t).totalRounds ω : ℝ) ∂(μ t) :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn_int]
  have h1 : 2 * (hardOrder t : ℝ) / (9 * (C : ℝ) * (hardGirth t : ℝ)) ≤
      2 * (hardOrder t : ℝ) / (9 * ((realization t).recordsPerRound : ℝ) * (hardGirth t : ℝ)) := by
    gcongr
  have h2 := le_trans h1 hlb
  have hC_pos' : (0 : ℝ) < (C : ℝ) := lt_of_lt_of_le hC_pos hC_le
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 9 * (C : ℝ) / 2)
  have hsimp : 9 * (C : ℝ) / 2 * (2 * (hardOrder t : ℝ) / (9 * (C : ℝ) * (hardGirth t : ℝ))) =
      (hardOrder t : ℝ) / (hardGirth t : ℝ) := by
    field_simp [hC_pos'.ne', hg_pos.ne']
  rwa [hsimp] at hmul

/-- **Corollary 2 (`cor:rounds`)**, Equation (14) (`Ω(n_t / log n_t)` asymptotic form). -/
theorem packetized_round_omega_div_log {Ω : ℕ → Type*}
    [mΩ : ∀ t, MeasurableSpace (Ω t)]
    {p : ∀ t, BFSParents (hardGraph t)} {μ : ∀ t, Measure (Ω t)} [∀ t, IsFiniteMeasure (μ t)]
    {𝒜 : ∀ t, AdaptiveExactification (hardGraph t) (p t) (μ t)}
    (realization : ∀ t, PacketizedCongestRealization (𝒜 t))
    {C : ℕ} (hC : ∀ t, 1 ≤ t → (realization t).recordsPerRound ≤ C)
    (hR : ∀ t, 1 ≤ t → Integrable (fun ω ↦ ((realization t).totalRounds ω : ℝ)) (μ t))
    (hsucc : ∀ t, 1 ≤ t → (2 : ℝ) / 3 ≤ (μ t).real {ω | (𝒜 t).output ω = (hardGirth t : ℕ∞)}) :
    (fun t : ℕ ↦ (hardOrder t : ℝ) / Real.log (hardOrder t : ℝ)) =O[atTop]
      (fun t : ℕ ↦ ∫ ω, ((realization t).totalRounds ω : ℝ) ∂(μ t)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Asymptotics.isBigO_iff]
  refine ⟨81 * (C : ℝ) / (2 * Real.log 2), eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
  have hlb := (packetized_round_lower_bound ht (realization t) (hR t ht) (hsucc t ht)).2
  have hC_pos : (0 : ℝ) < ((realization t).recordsPerRound : ℝ) := by
    exact_mod_cast (realization t).recordsPerRound_pos
  have hC_le : ((realization t).recordsPerRound : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC t ht
  have hC_pos' : (0 : ℝ) < (C : ℝ) := lt_of_lt_of_le hC_pos hC_le
  have ⟨hlo, _⟩ := log_hardOrder_bounds ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlog_pos : (0 : ℝ) < Real.log (hardOrder t : ℝ) := by nlinarith
  have hnn_int : 0 ≤ ∫ ω, ((realization t).totalRounds ω : ℝ) ∂(μ t) :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn_int]
  have h1 : (2 * Real.log 2 / (81 * (C : ℝ))) *
        ((hardOrder t : ℝ) / Real.log (hardOrder t : ℝ)) ≤
      (2 * Real.log 2 / (81 * ((realization t).recordsPerRound : ℝ))) *
        ((hardOrder t : ℝ) / Real.log (hardOrder t : ℝ)) := by
    gcongr
  have h2 := le_trans h1 hlb
  have hmul := mul_le_mul_of_nonneg_left h2
    (by positivity : (0 : ℝ) ≤ 81 * (C : ℝ) / (2 * Real.log 2))
  have hsimp : 81 * (C : ℝ) / (2 * Real.log 2) *
      (2 * Real.log 2 / (81 * (C : ℝ)) * ((hardOrder t : ℝ) / Real.log (hardOrder t : ℝ))) =
      (hardOrder t : ℝ) / Real.log (hardOrder t : ℝ) := by
    field_simp [hlog2.ne', hC_pos'.ne']
  rwa [hsimp] at hmul

/-- **Corollary 2 (`cor:rounds`)**, sublinear impossibility: for any fixed `ε > 0`, no
uniform-packet-capacity sequential packetized realization of a black-box exactification achieves
exact-girth probability at least `2 / 3` on `(H_t)_{t ≥ 1}` in `O(n_t^{1 - ε})` expected rounds. -/
theorem no_sublinear_packetized_exact_girth {ε : ℝ} (hε : 0 < ε) {Ω : ℕ → Type*}
    [mΩ : ∀ t, MeasurableSpace (Ω t)]
    {p : ∀ t, BFSParents (hardGraph t)} {μ : ∀ t, Measure (Ω t)} [∀ t, IsFiniteMeasure (μ t)]
    {𝒜 : ∀ t, AdaptiveExactification (hardGraph t) (p t) (μ t)}
    (realization : ∀ t, PacketizedCongestRealization (𝒜 t))
    {C : ℕ} (hC : ∀ t, 1 ≤ t → (realization t).recordsPerRound ≤ C)
    (hR : ∀ t, 1 ≤ t → Integrable (fun ω ↦ ((realization t).totalRounds ω : ℝ)) (μ t))
    (hsucc : ∀ t, 1 ≤ t → (2 : ℝ) / 3 ≤ (μ t).real {ω | (𝒜 t).output ω = (hardGirth t : ℕ∞)}) :
    ¬ ((fun t : ℕ ↦ ∫ ω, ((realization t).totalRounds ω : ℝ) ∂(μ t)) =O[atTop]
        (fun t : ℕ ↦ (hardOrder t : ℝ) ^ (1 - ε))) := by
  intro hsub
  have hlb := packetized_round_omega_div_log realization hC hR hsucc
  have hcomb : (fun t : ℕ ↦ (hardOrder t : ℝ) / Real.log (hardOrder t : ℝ)) =O[atTop]
      (fun t : ℕ ↦ (hardOrder t : ℝ) ^ (1 - ε)) := hlb.trans hsub
  rw [Asymptotics.isBigO_iff] at hcomb
  rcases hcomb with ⟨K, hK⟩
  rw [eventually_atTop] at hK
  rcases hK with ⟨T₀, hT₀⟩
  -- `hardOrder t → ∞`, while `log x = o(x^ε)` as `x → ∞`.
  have htend : Tendsto (fun t : ℕ ↦ (hardOrder t : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun t : ℕ ↦ (t : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro t
    have hnat : t ≤ hardOrder t := by
      rw [hardOrder_eq]
      have h2 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      nlinarith
    exact_mod_cast hnat
  have hlittle := (isLittleO_log_rpow_atTop hε).comp_tendsto htend
  have hKpos : (0 : ℝ) < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hev := (Asymptotics.isLittleO_iff.mp hlittle) (c := (max K 1)⁻¹ / 2) (by positivity)
  rw [eventually_atTop] at hev
  rcases hev with ⟨T₁, hT₁⟩
  let t := max (max T₀ T₁) 1
  have ht1 : 1 ≤ t := le_max_right _ _
  have htT₀ : T₀ ≤ t := le_trans (le_max_left T₀ T₁) (le_max_left _ _)
  have htT₁ : T₁ ≤ t := le_trans (le_max_right T₀ T₁) (le_max_left _ _)
  have h1 := hT₀ t htT₀
  have h2 := hT₁ t htT₁
  have hn_pos : (0 : ℝ) < (hardOrder t : ℝ) := by rw [hardOrder_eq]; positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hlo, _⟩ := log_hardOrder_bounds ht1
  have ht1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have hlog_pos : (0 : ℝ) < Real.log (hardOrder t : ℝ) := by nlinarith
  have hrpow_pos : (0 : ℝ) < (hardOrder t : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hn_pos _
  have hrpowε_pos : (0 : ℝ) < (hardOrder t : ℝ) ^ ε := Real.rpow_pos_of_pos hn_pos _
  have hdiv_nn : (0 : ℝ) ≤ (hardOrder t : ℝ) / Real.log (hardOrder t : ℝ) := by positivity
  simp only [Function.comp_apply, Real.norm_of_nonneg hdiv_nn,
    Real.norm_of_nonneg hrpow_pos.le, Real.norm_of_nonneg hlog_pos.le,
    Real.norm_of_nonneg hrpowε_pos.le] at h1 h2
  -- From `h1`: `n_t ≤ K · n_t^{1-ε} · log n_t`, so `n_t^ε ≤ K · log n_t`.
  have h1' : (hardOrder t : ℝ) ≤ K * (hardOrder t : ℝ) ^ (1 - ε) * Real.log (hardOrder t : ℝ) := by
    have := (div_le_iff₀ hlog_pos).mp h1
    linarith
  have hpow_mul : (hardOrder t : ℝ) ^ (1 - ε) * (hardOrder t : ℝ) ^ ε = (hardOrder t : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    simp
  have h1'' : (hardOrder t : ℝ) ^ ε ≤ max K 1 * Real.log (hardOrder t : ℝ) := by
    have hK_le : K ≤ max K 1 := le_max_left K 1
    have hle1 : (hardOrder t : ℝ) ^ (1 - ε) * (hardOrder t : ℝ) ^ ε ≤
        (hardOrder t : ℝ) ^ (1 - ε) * (max K 1 * Real.log (hardOrder t : ℝ)) := by
      rw [hpow_mul]
      have : K * (hardOrder t : ℝ) ^ (1 - ε) * Real.log (hardOrder t : ℝ) ≤
          max K 1 * (hardOrder t : ℝ) ^ (1 - ε) * Real.log (hardOrder t : ℝ) := by gcongr
      linarith
    exact le_of_mul_le_mul_left hle1 hrpow_pos
  -- Combine with `h2`: `log n_t ≤ (max K 1)⁻¹ / 2 · n_t^ε`, contradiction!
  have hcontra : (hardOrder t : ℝ) ^ ε ≤ (1 / 2) * (hardOrder t : ℝ) ^ ε := by
    calc (hardOrder t : ℝ) ^ ε
        ≤ max K 1 * Real.log (hardOrder t : ℝ) := h1''
      _ ≤ max K 1 * ((max K 1)⁻¹ / 2 * (hardOrder t : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left h2 hKpos.le
      _ = (1 / 2) * (hardOrder t : ℝ) ^ ε := by
          field_simp [hKpos.ne']
  linarith

end PacketizedRoundBarrier

end Papers.arxiv_2608_17358

end
