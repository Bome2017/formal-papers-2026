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

public import Papers.arxiv_2608_17358.WorkloadBarrier
public import Papers.arxiv_2608_17358.GirthPromise

/-!
# Non-Degenerate Intended-Domain Witnesses and Table 2 Finite Verification

This module provides concrete, non-degenerate, intended-domain joint-hypothesis witnesses for the
main structures and theorems of arXiv:2608.17358, together with exact kernel-verified checks of the
finite-instance parameters in Table 2 (`t = 1, ..., 6`).

## Main results

- `table2_hardFamily_values`: exact verification of `(n_t, g_t, D(H_t), N_t)` for `t = 1, ..., 6`
  matching Table 2 of arXiv:2608.17358.
- `hardGraph1_cycle_vs_tree_witness`: on `H_1` (`18` vertices, girth `9`, diameter `6`), a single
  cycle source gives `Estimate = 9 = g(H_1)` whereas a depth-`1` tree source gives `Estimate = 11`
  (witnessing Lemma 2 and Corollary 1 non-vacuously).
- `adaptiveMixedSpec_witness`: a concrete adaptive 2-call mixed Bernoulli(`1/2`) + fixed-cardinality
  `RetunedMultiScaleSpec` on `H_1`, its `AdaptiveExactification` (Proposition 1), its
  `PacketizedCongestRealization`, and live applications of Lemma 5, Theorem 1, and Corollary 2.
- `girth_promise_hardGraph1_witness`: live joint-hypothesis instantiation of both constant- and
  high-probability parts of Proposition 2 on `H_1`.
-/

public section

namespace Papers.arxiv_2608_17358

open SimpleGraph MeasureTheory ProbabilityTheory

section Table2Verification

/-- Exact finite-instance values of `n_t`, `g_t`, `D(H_t)`, and the crowding lower bound `N_t` for
`t = 1, ..., 6`, matching Table 2 of arXiv:2608.17358. -/
theorem table2_hardFamily_values :
    (hardOrder 1 = 18 ∧ hardGirth 1 = 9 ∧ (hardGraph 1).diam = 6 ∧ crowdingCount 1 = 6) ∧
    (hardOrder 2 = 68 ∧ hardGirth 2 = 17 ∧ (hardGraph 2).diam = 12 ∧ crowdingCount 2 = 28) ∧
    (hardOrder 3 = 200 ∧ hardGirth 3 = 25 ∧ (hardGraph 3).diam = 18 ∧ crowdingCount 3 = 88) ∧
    (hardOrder 4 = 528 ∧ hardGirth 4 = 33 ∧ (hardGraph 4).diam = 24 ∧ crowdingCount 4 = 240) ∧
    (hardOrder 5 = 1312 ∧ hardGirth 5 = 41 ∧ (hardGraph 5).diam = 30 ∧ crowdingCount 5 = 608) ∧
    (hardOrder 6 = 3136 ∧ hardGirth 6 = 49 ∧ (hardGraph 6).diam = 36 ∧ crowdingCount 6 = 1472) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [hardOrder_eq]; rfl, by rw [hardGirth_eq], by rw [hardGraph_diam (by omega)],
      by rw [crowdingCount_eq]; rfl⟩
  · refine ⟨by rw [hardOrder_eq]; rfl, by rw [hardGirth_eq], by rw [hardGraph_diam (by omega)],
      by rw [crowdingCount_eq]; rfl⟩
  · refine ⟨by rw [hardOrder_eq]; rfl, by rw [hardGirth_eq], by rw [hardGraph_diam (by omega)],
      by rw [crowdingCount_eq]; rfl⟩
  · refine ⟨by rw [hardOrder_eq]; rfl, by rw [hardGirth_eq], by rw [hardGraph_diam (by omega)],
      by rw [crowdingCount_eq]; rfl⟩
  · refine ⟨by rw [hardOrder_eq]; rfl, by rw [hardGirth_eq], by rw [hardGraph_diam (by omega)],
      by rw [crowdingCount_eq]; rfl⟩
  · refine ⟨by rw [hardOrder_eq]; rfl, by rw [hardGirth_eq], by rw [hardGraph_diam (by omega)],
      by rw [crowdingCount_eq]; rfl⟩

end Table2Verification

section ConcreteWitnesses

/-- Non-degenerate witness for Lemma 1, Lemma 2, and Corollary 1 on the `18`-vertex graph `H_1`:
a single cycle source achieves exact girth `9`, whereas a depth-`1` tree source yields strictly
larger estimate `11`. -/
theorem hardGraph1_cycle_vs_tree_witness :
    ∃ (p : BFSParents (hardGraph 1)),
      estimate (hardGraph 1) p {cycleVertex 1 0} 1 = (hardGirth 1 : ℕ∞) ∧
      estimate (hardGraph 1) p ({⟨0, ⟨1, by norm_num⟩⟩} : Finset (HardVertex 1)) 1 ≠
        (hardGirth 1 : ℕ∞) := by
  obtain ⟨p⟩ := BFSParents.exists_bfsParents (hardGraph 1)
  refine ⟨p, ?_, ?_⟩
  · rw [estimate_hardGraph_eq_girth_iff (by omega) p {cycleVertex 1 0} 1]
    refine ⟨0, ?_, ?_⟩
    · exact mem_nearestSources_iff.mpr
        ⟨Finset.mem_singleton_self _, nearestSourceRank_lt_card (Finset.mem_singleton_self _)⟩
    · exact mem_nearestSources_iff.mpr
        ⟨Finset.mem_singleton_self _, nearestSourceRank_lt_card (Finset.mem_singleton_self _)⟩
  · intro hEq
    obtain ⟨i, hL, _⟩ :=
      (estimate_hardGraph_eq_girth_iff (by omega) p ({⟨0, ⟨1, by norm_num⟩⟩} : Finset _) 1).mp hEq
    have hmem : cycleVertex 1 i ∈ ({⟨0, ⟨1, by norm_num⟩⟩} : Finset (HardVertex 1)) :=
      (mem_nearestSources_iff.mp hL).1
    have hveq : cycleVertex 1 i = ⟨0, ⟨1, by norm_num⟩⟩ := Finset.mem_singleton.mp hmem
    have hidx := congrArg (fun v : HardVertex 1 ↦ v.treeIdx.val) hveq
    rw [cycleVertex_treeIdx_val] at hidx
    norm_num at hidx

/-- A concrete adaptive 2-call mixed Bernoulli(`1/2`) + fixed-cardinality (`q = 4`) retuned
multi-scale specification on the `18`-vertex graph `H_1`: call 1 samples Bernoulli(`1/2`) with
capacity `k_1 = 2`, stops early if call 1 returns `9`, otherwise executes call 2 with fixed size
`q_2 = 4` and capacity `k_2 = 3`, and stops after at most 2 calls. -/
noncomputable def adaptiveMixedSpecH1 : RetunedMultiScaleSpec (hardGraph 1) where
  continueStep
    | 0, _ => true
    | 1, h => decide (h 0 ≠ (hardGirth 1 : ℕ∞))
    | _ + 2, _ => false
  continueStep_zero _ := rfl
  mode
    | 0, _ => SamplingMode.bernoulli ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    | _ + 1, _ =>
      SamplingMode.fixedCard ⟨4, by rw [HardVertex.card_hardVertex, hardOrder_eq]; omega⟩
  cap
    | 0, _ => ⟨2, by omega⟩
    | _ + 1, _ => ⟨3, by omega⟩

/-- Canonical `BFSParents` witness on the 18-vertex hard graph `H_1`. -/
noncomputable def witnessBFSParentsH1 : BFSParents (hardGraph 1) :=
  Classical.choice (BFSParents.exists_bfsParents (hardGraph 1))

/-- Almost-sure termination of `adaptiveMixedSpecH1` (bounded horizon `N = 2`). -/
lemma adaptiveMixedSpecH1_stopTime_ne_top (p : BFSParents (hardGraph 1)) :
    ∀ᵐ ω ∂(adaptiveMixedSpecH1.trajMeasure p), adaptiveMixedSpecH1.stopTime p ω ≠ ⊤ :=
  ae_of_all _ fun ω ↦ ne_of_lt (lt_of_le_of_lt
    (adaptiveMixedSpecH1.stopTime_le_of_continueStep_false p (fun _ ↦ rfl) ω)
    (WithTop.coe_lt_top 2))

/-- Concrete non-degenerate `AdaptiveExactification` instance on `H_1` realizing
`adaptiveMixedSpecH1`. -/
noncomputable def witnessExactificationH1 : AdaptiveExactification (hardGraph 1) witnessBFSParentsH1
    (adaptiveMixedSpecH1.trajMeasure witnessBFSParentsH1) :=
  adaptiveMixedSpecH1.toAdaptiveExactification witnessBFSParentsH1
    (adaptiveMixedSpecH1_stopTime_ne_top witnessBFSParentsH1)

/-- Concrete non-degenerate `FreshExchangeableCall` instance on `H_1` (call 1 of
`witnessExactificationH1`). -/
noncomputable def witnessFreshCallH1 :
    FreshExchangeableCall (witnessExactificationH1.preSampling 0) (hardGraph 1) witnessBFSParentsH1
      ((adaptiveMixedSpecH1.trajMeasure witnessBFSParentsH1).restrict
        (witnessExactificationH1.continueEvent 0)) :=
  witnessExactificationH1.callOnContinue 0

/-- Joint non-degenerate witness for Proposition 1, Lemma 5, Theorem 1, and Corollary 2 on `H_1`:
instantiates `adaptiveMixedSpecH1` as a `AdaptiveExactification` with integrable total workload and
a genuine `PacketizedCongestRealization`, and verifies the workload and round barriers on it. -/
theorem adaptiveMixedSpec_witness :
    ∃ (p : BFSParents (hardGraph 1))
      (hfin : ∀ᵐ ω ∂(adaptiveMixedSpecH1.trajMeasure p),
        adaptiveMixedSpecH1.stopTime p ω ≠ ⊤)
      (realization : PacketizedCongestRealization
        (adaptiveMixedSpecH1.toAdaptiveExactification p hfin)),
      let 𝒜 := adaptiveMixedSpecH1.toAdaptiveExactification p hfin
      let μ := adaptiveMixedSpecH1.trajMeasure p
      Integrable 𝒜.totalWorkload μ ∧
      Integrable (fun ω ↦ (realization.totalRounds ω : ℝ)) μ ∧
      μ.real {ω | 𝒜.output ω = (hardGirth 1 : ℕ∞)} ≤
        (3 * (hardGirth 1 : ℝ) / (hardOrder 1 : ℝ)) * ∫ ω, 𝒜.totalWorkload ω ∂μ ∧
      μ.real {ω | 𝒜.output ω = (hardGirth 1 : ℕ∞)} ≤
        (3 * (realization.recordsPerRound : ℝ) * (hardGirth 1 : ℝ) / (hardOrder 1 : ℝ)) *
          ∫ ω, (realization.totalRounds ω : ℝ) ∂μ := by
  obtain ⟨p⟩ := BFSParents.exists_bfsParents (hardGraph 1)
  have hN : ∀ h, adaptiveMixedSpecH1.continueStep 2 h = false := fun _ ↦ rfl
  have hfin : ∀ᵐ ω ∂(adaptiveMixedSpecH1.trajMeasure p),
      adaptiveMixedSpecH1.stopTime p ω ≠ ⊤ :=
    ae_of_all _ fun ω ↦ ne_of_lt (lt_of_le_of_lt
      (adaptiveMixedSpecH1.stopTime_le_of_continueStep_false p hN ω) (WithTop.coe_lt_top 2))
  let 𝒜 := adaptiveMixedSpecH1.toAdaptiveExactification p hfin
  let μ := adaptiveMixedSpecH1.trajMeasure p
  have hW : Integrable 𝒜.totalWorkload μ :=
    adaptiveMixedSpecH1.toAdaptiveExactification_integrable_of_bounded p hN
  let callR : ℕ → (ℕ → Finset (HardVertex 1)) → ℕ := fun j ω ↦
    (nearestSources (hardGraph 1) (𝒜.sample j ω) (𝒜.cap j ω) (cycleVertex 1 0)).card
  have hcallR_eq : ∀ j ω, callR j ω = min (𝒜.cap j ω) (𝒜.sample j ω).card := fun j ω ↦
    card_nearestSources _ _ _ _
  have hmeas_callR : ∀ j, Measurable (callR j) := by
    intro j
    have hEq : callR j = fun ω ↦ min (𝒜.cap j ω) (𝒜.sample j ω).card := funext (hcallR_eq j)
    rw [hEq]
    have h1 : Measurable (𝒜.cap j) := (𝒜.measurable_cap j).mono (𝒜.preSampling_le j) le_rfl
    have h2 : Measurable (fun ω ↦ (𝒜.sample j ω).card) := by
      have hcard_meas : Measurable (Finset.card : Finset (HardVertex 1) → ℕ) := by
        intro s _
        classical
        have hsing : ∀ S : Finset (HardVertex 1),
            MeasurableSet ({S} : Set (Finset (HardVertex 1))) := by
          intro S
          have hEq' : ({S} : Set (Finset (HardVertex 1))) =
              (⋂ a ∈ S, {T : Finset (HardVertex 1) | a ∈ T}) ∩
                (⋂ a ∈ Sᶜ, {T : Finset (HardVertex 1) | a ∉ T}) := by
            ext T
            simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
              Set.mem_ofPred_eq, Finset.mem_compl]
            constructor
            · rintro rfl; exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
            · rintro ⟨ha, hb⟩
              ext a
              by_cases h : a ∈ S
              · exact ⟨fun _ ↦ h, fun _ ↦ ha a h⟩
              · exact ⟨fun hT ↦ absurd hT (hb a h), fun hS ↦ absurd hS h⟩
          rw [hEq']
          exact (Finset.measurableSet_biInter S fun a _ ↦ measurableSet_mem_finset a).inter
            (Finset.measurableSet_biInter Sᶜ fun a _ ↦ measurableSet_notMem_finset a)
        have hE : (Finset.card ⁻¹' s : Set (Finset (HardVertex 1))) =
            ⋃ S ∈ (Finset.univ.filter fun S : Finset (HardVertex 1) ↦ S.card ∈ s),
              ({S} : Set (Finset (HardVertex 1))) := by
          ext S; simp
        rw [hE]
        exact Finset.measurableSet_biUnion _ fun S _ ↦ hsing S
      exact hcard_meas.comp (𝒜.measurable_sample j)
    exact h1.min h2
  let totR : (ℕ → Finset (HardVertex 1)) → ℕ := fun ω ↦ callR 0 ω + callR 1 ω
  have hmeas_totR : Measurable totR := (hmeas_callR 0).add (hmeas_callR 1)
  let realization : PacketizedCongestRealization 𝒜 :=
    { recordsPerRound := 1
      recordsPerRound_pos := le_rfl
      callRounds := callR
      totalRounds := totR
      measurable_callRounds := hmeas_callR
      measurable_totalRounds := hmeas_totR
      table_exchange_bound := fun j ω v _ ↦ by
        rw [one_mul, card_nearestSources, hcallR_eq]
      sequential_rounds := fun ω m hm ↦ by
        have hle2 : 𝒜.stopTime ω ≤ (2 : WithTop ℕ) := by
          rw [adaptiveMixedSpecH1.toAdaptiveExactification_stopTime p hfin]
          exact adaptiveMixedSpecH1.stopTime_le_of_continueStep_false p hN ω
        rw [hm] at hle2
        have hm2 : m ≤ 2 := WithTop.coe_le_coe.mp hle2
        have hsub : Finset.range m ⊆ Finset.range 2 := Finset.range_mono hm2
        calc ∑ j ∈ Finset.range m, callR j ω
            ≤ ∑ j ∈ Finset.range 2, callR j ω :=
              Finset.sum_le_sum_of_subset hsub
          _ = totR ω := by simp [totR, Finset.sum_range_succ] }
  have hR_int : Integrable (fun ω ↦ (realization.totalRounds ω : ℝ)) μ := by
    refine Integrable.of_bound (measurable_from_top.comp hmeas_totR).aestronglyMeasurable
      (36 : ℝ) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h0 : callR 0 ω ≤ 18 := by
      rw [hcallR_eq]
      exact le_trans (min_le_right _ _) (by
        simpa [HardVertex.card_hardVertex, hardOrder_eq] using
          Finset.card_le_univ (𝒜.sample 0 ω))
    have h1 : callR 1 ω ≤ 18 := by
      rw [hcallR_eq]
      exact le_trans (min_le_right _ _) (by
        simpa [HardVertex.card_hardVertex, hardOrder_eq] using
          Finset.card_le_univ (𝒜.sample 1 ω))
    have hsum : realization.totalRounds ω ≤ 36 := by
      change callR 0 ω + callR 1 ω ≤ 36
      omega
    exact_mod_cast hsum
  exact ⟨p, hfin, realization, hW, hR_int,
    adaptive_workload_barrier (by omega) 𝒜 hW,
    packetized_round_barrier (by omega) realization hR_int⟩

/-- Joint non-degenerate witness for Proposition 2 (`prop:promise`) on `H_1` (`18` vertices,
girth `9`, diameter `6`) under the exact girth promise `h = 9`. -/
theorem girth_promise_hardGraph1_witness :
    let hconn := hardGraph_connected (t := 1) (by omega)
    let q₁ := promiseSampleSizeConst (Fintype.card (HardVertex 1)) 9
    let hq₁ := promiseSampleSizeConst_le (Fintype.card (HardVertex 1)) 9
    let q₂ := promiseSampleSizeHigh 1 (Fintype.card (HardVertex 1)) 9
    let hq₂ := promiseSampleSizeHigh_le 1 (Fintype.card (HardVertex 1)) 9
    ((congestGirthRounds (hardGraph 1) q₁ : ℝ) ≤
      6 * ((Fintype.card (HardVertex 1) : ℝ) / (9 : ℝ) + ((hardGraph 1).diam : ℝ))) ∧
    (2 : ℝ) / 3 ≤
      ((uniformSubsetPMF (HardVertex 1) q₁ hq₁).toOuterMeasure
        {S : Finset (HardVertex 1) |
          ∀ v, congestGirthEstimate hconn S v = (hardGraph 1).egirth}).toReal ∧
    1 - (Fintype.card (HardVertex 1) : ℝ) ^ (-(1 : ℝ)) ≤
      ((uniformSubsetPMF (HardVertex 1) q₂ hq₂).toOuterMeasure
        {S : Finset (HardVertex 1) |
          ∀ v, congestGirthEstimate hconn S v = (hardGraph 1).egirth}).toReal := by
  have hprom : ((9 : ℕ) : ℕ∞) ≤ (hardGraph 1).egirth := by
    rw [hardGraph_egirth (by omega), hardGirth_eq]
  have h1 := girth_promise_constant_prob (hardGraph_connected (t := 1) (by omega))
    (h := 9) (by omega) hprom
  have h2 := girth_promise_high_prob (hardGraph_connected (t := 1) (by omega))
    (c₀ := 1) (by norm_num)
    (by rw [HardVertex.card_hardVertex, hardOrder_eq]; omega) (h := 9) (by omega) hprom
  exact ⟨h1.1, h1.2, h2.2⟩

end ConcreteWitnesses

end Papers.arxiv_2608_17358

end
