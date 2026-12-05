module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra Mitra, "A
   Short and Unified Convergence Analysis of the SAG, SAGA, and IAG Algorithms",
   arXiv:2602.05304 (v2), https://arxiv.org/abs/2602.05304. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.NonreversibleBernstein
public import Papers.arxiv_2602_05304.Convergence

/-!
# Markov Sampling, Deterministic IAG, and Non-Vacuity Witnesses for SAG, SAGA, and IAG

Extensions from Sections 3.5 and 4 of Feng Zhu, Robert W. Heath Jr., and Aritra Mitra, *A Short
and Unified Convergence Analysis of the SAG, SAGA, and IAG Algorithms* (`arXiv:2602.05304v2`):

1. **Markov sampling (Lemma 3.11, Theorem 3.12, Appendix C)**:
   `markov_goodStalenessEvent_ge_one_sub`,
   `markov_goodStalenessEvent_ge_one_sub_of_pairwiseMixingDist`,
   `markov_staleness_le_ge_one_sub`,
   `markov_staleness_le_ge_one_sub_of_pairwiseMixingDist`,
   `sag_sc_markov_high_prob_convergence`, `saga_sc_markov_high_prob_convergence`,
   `sag_sc_markov_high_prob_convergence_of_pairwiseMixingDist`,
   `saga_sc_markov_high_prob_convergence_of_pairwiseMixingDist`,
   `sag_sc_markov_high_prob_convergence_of_mixingTime`,
   `saga_sc_markov_high_prob_convergence_of_mixingTime` (all with exact constant `88`).
2. **Deterministic IAG (Section 4, Theorem 4.1)**:
   `iag_sc_convergence`, `cyclicSchedule`, `iag_cyclic_sc_convergence`,
   `iag_nonconvex_convergence`, `iag_cyclic_nonconvex_convergence`.
3. **Intended-domain non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` (`N = 3`)**:
   `quadCenter`, `quadComp`, `biasedThreeCycleMarkovLaw`, `quadratic3Comp_iag_cyclic_witness`,
   `quadratic3Comp_sag_iid_witness`, `quadratic3Comp_saga_markov_witness`,
   `quadratic3Comp_saga_markov_unconditional_witness`,
   `quadratic3Comp_saga_markov_mixingTime_unconditional_witness`.
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_05304

/-! ### 1. Lemma 3.11 and Theorem 3.12 under Stationary Ergodic Markov Sampling -/

section MarkovSampling

private lemma log_NK_div_delta_pos {N K : ℕ} [NeZero N] {δ : ℝ}
    (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < Real.log ((N : ℝ) * (K : ℝ) / δ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 (NeZero.pos N)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.2 hK
  exact Real.log_pos (by rw [one_lt_div hδ0]; nlinarith)

private lemma union_bound_goodStalenessEvent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N K τ : ℕ} [NeZero N] (hK : 0 < K) {δ : ℝ} (hδ0 : 0 < δ)
    (seq : Ω → ℕ → Fin N) (hmeas : ∀ k, Measurable (fun ω ↦ seq ω k))
    (hwin : ∀ (i : Fin N) (k : ℕ), τ ≤ k → k ≤ K - 1 →
      P.real {ω | ¬ ∃ s ∈ Finset.Ico (k - τ) k, seq ω s = i} ≤ δ / ((N : ℝ) * (K : ℝ))) :
    1 - δ ≤ P.real {ω | GoodStalenessEvent K τ (seq ω)} := by
  classical
  let pairs : Finset (Fin N × ℕ) := Finset.univ ×ˢ Finset.Icc τ (K - 1)
  have hcompl_sub : {ω | ¬ GoodStalenessEvent K τ (seq ω)} ⊆
      ⋃ p ∈ pairs, {ω | ¬ ∃ s ∈ Finset.Ico (p.2 - τ) p.2, seq ω s = p.1} := by
    intro ω hω
    simp only [GoodStalenessEvent_def, not_forall, not_exists, not_and] at hω
    rcases hω with ⟨i, k, hτk, hkK, hno⟩
    rw [Set.mem_iUnion₂]
    exact ⟨(i, k), Finset.mem_product.2 ⟨Finset.mem_univ i, Finset.mem_Icc.2 ⟨hτk, hkK⟩⟩,
      by simpa [not_exists, not_and] using hno⟩
  have hunion_le : P.real {ω | ¬ GoodStalenessEvent K τ (seq ω)} ≤ δ := by
    calc P.real {ω | ¬ GoodStalenessEvent K τ (seq ω)}
        ≤ P.real (⋃ p ∈ pairs, {ω | ¬ ∃ s ∈ Finset.Ico (p.2 - τ) p.2, seq ω s = p.1}) :=
          measureReal_mono hcompl_sub (measure_ne_top P _)
      _ ≤ ∑ p ∈ pairs, P.real {ω | ¬ ∃ s ∈ Finset.Ico (p.2 - τ) p.2, seq ω s = p.1} := by
          simp_rw [Measure.real]
          rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]
          exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top P _)
            (measure_biUnion_finset_le pairs _)
      _ ≤ ∑ _p ∈ pairs, (δ / ((N : ℝ) * (K : ℝ))) := Finset.sum_le_sum fun p hp ↦ by
          rw [Finset.mem_product, Finset.mem_Icc] at hp; exact hwin p.1 p.2 hp.2.1 hp.2.2
      _ = (pairs.card : ℝ) * (δ / ((N : ℝ) * (K : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) * (K : ℝ)) * (δ / ((N : ℝ) * (K : ℝ))) := by
          have hnat : pairs.card ≤ N * K := by
            simp only [pairs, Finset.card_product, Finset.card_univ, Fintype.card_fin]
            exact Nat.mul_le_mul_left N ((Finset.card_le_card fun x hx ↦
              Finset.mem_range.2 (by rw [Finset.mem_Icc] at hx; omega)).trans_eq
              (Finset.card_range K))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
      _ ≤ δ := by
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
          have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
          rw [mul_div_cancel₀ _ (by positivity)]
  have hmeas_good : MeasurableSet {ω | GoodStalenessEvent K τ (seq ω)} := by
    have heq_all : {ω | GoodStalenessEvent K τ (seq ω)} =
        ⋂ i : Fin N, ⋂ k ∈ Finset.Icc τ (K - 1),
          ⋃ s ∈ Finset.Ico (k - τ) k, (fun ω ↦ seq ω s) ⁻¹' {i} := by
      ext ω
      simp only [GoodStalenessEvent_def, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc,
        Finset.mem_Ico, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop,
        and_imp]
    rw [heq_all]
    exact MeasurableSet.iInter fun i ↦ Finset.measurableSet_biInter _ fun k _ ↦
      Finset.measurableSet_biUnion _ fun s _ ↦ (hmeas s) (MeasurableSet.singleton i)
  have hcompl_val : P.real {ω | ¬ GoodStalenessEvent K τ (seq ω)} =
      1 - P.real {ω | GoodStalenessEvent K τ (seq ω)} := by
    change P.real {ω | GoodStalenessEvent K τ (seq ω)}ᶜ = _
    rw [Measure.real, measure_compl hmeas_good (measure_ne_top P _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]; rfl
  linarith

private lemma probReal_avoid_shift_eq_integral {N τ : ℕ}
    (P : Measure (ℕ → Fin N)) (i : Fin N) (offset : ℕ) :
    P.real {ω | ∀ j : Fin τ, ω (offset + j.1) ≠ i} =
      ∫ ω, (if ∀ j : Fin τ, ω (offset + j.1) ≠ i then (1 : ℝ) else 0) ∂P := by
  let G : (Fin τ → Fin N) → ℝ := fun p ↦ if ∀ j : Fin τ, p j ≠ i then 1 else 0
  have hG_ind : (fun ω ↦ G (fun j : Fin τ ↦ ω (offset + j.1))) =
      {ω : ℕ → Fin N | ∀ j : Fin τ, ω (offset + j.1) ≠ i}.indicator (fun _ ↦ 1) := by
    ext ω; simp [G, Set.indicator]
  have hms : MeasurableSet {ω : ℕ → Fin N | ∀ j : Fin τ, ω (offset + j.1) ≠ i} := by
    have heq : {ω : ℕ → Fin N | ∀ j : Fin τ, ω (offset + j.1) ≠ i} =
        ⋂ j : Fin τ, ((fun ω : ℕ → Fin N ↦ ω (offset + j.1)) ⁻¹' ({i} : Set (Fin N)))ᶜ := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      ((measurable_pi_apply (offset + j.1)) (MeasurableSet.singleton i)).compl
  change P.real {ω | ∀ j : Fin τ, ω (offset + j.1) ≠ i} =
    ∫ ω, G (fun j : Fin τ ↦ ω (offset + j.1)) ∂P
  rw [hG_ind, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one]

private lemma markov_window_failure_le {N K τ : ℕ} [NeZero N]
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    {π_min δ : ℝ} (hπ_min_pos : 0 < π_min) (hπ_min : ∀ i, π_min ≤ π i)
    (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {γ c : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ pseudoSpectralGap A π)
    (hc_pos : 0 < c) (hc_bern : ∀ (i : Fin N),
      (τ : ℝ) * π i / c ≤
        ((τ : ℝ) * π i) ^ 2 * γ /
          (8 * ((τ : ℝ) + 1 / γ) * (∑ v : Fin N, π v *
            ((if v = i then (1 : ℝ) else 0) - π i) ^ 2) + 20 * ((τ : ℝ) * π i) * 1))
    (hτ : (c / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (i : Fin N) {k : ℕ} (hτk : τ ≤ k) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    P.real {ω | ¬ ∃ s ∈ Finset.Ico (k - τ) k, ω s = i} ≤ δ / ((N : ℝ) * (K : ℝ)) := by
  intro P
  have hlog : 0 < Real.log ((N : ℝ) * (K : ℝ) / δ) := log_NK_div_delta_pos hK hδ0 hδ1
  have hτ_real_pos : (0 : ℝ) < (τ : ℝ) := lt_of_lt_of_le (by positivity) hτ
  let f : Fin N → ℝ := fun v ↦ if v = i then 1 else 0
  have hmean : ∑ v : Fin N, π v * f v = π i := by simp [f]
  have hbound : ∀ v : Fin N, |f v - ∑ u : Fin N, π u * f u| ≤ 1 := fun v ↦ by
    rw [hmean]
    have hπi1 : π i ≤ 1 :=
      (Finset.single_le_sum (fun u _ ↦ hπ_nonneg u) (Finset.mem_univ i)).trans_eq hπ_sum
    have hπi0 : 0 ≤ π i := hπ_nonneg i
    dsimp only [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hbern := nonreversible_markov_bernstein_lower hπ_nonneg hπ_sum hA_nonneg hA_row hstat
    hγ_pos hγ_le f zero_le_one hbound τ (mul_nonneg hτ_real_pos.le (hπ_nonneg i))
  dsimp only at hbern; rw [hmean] at hbern
  have hshift : P.real {ω | ¬ ∃ s ∈ Finset.Ico (k - τ) k, ω s = i} =
      P.real {ω | ∑ j : Fin τ, f (ω j) - (τ : ℝ) * π i ≤ -((τ : ℝ) * π i)} := by
    have hset1 : {ω : ℕ → Fin N | ¬ ∃ s ∈ Finset.Ico (k - τ) k, ω s = i} =
        {ω | ∀ j : Fin τ, ω ((k - τ) + j.1) ≠ i} := by
      ext ω; simp only [Set.mem_ofPred_eq, not_exists, not_and]
      refine ⟨fun h j ↦ h ((k - τ) + j.1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩), fun h s hs ↦ ?_⟩
      rw [Finset.mem_Ico] at hs
      simpa [show (k - τ) + (s - (k - τ)) = s by omega] using h ⟨s - (k - τ), by omega⟩
    have hset2 : {ω : ℕ → Fin N | ∑ j : Fin τ, f (ω j) - (τ : ℝ) * π i ≤ -((τ : ℝ) * π i)} =
        {ω | ∀ j : Fin τ, ω (0 + j.1) ≠ i} := by
      ext ω; simp only [Set.mem_ofPred_eq, zero_add]
      refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
      · by_contra hji
        have hpos_sum : 0 < ∑ m : Fin τ, f (ω m) := by
          have hle := Finset.single_le_sum (f := fun m : Fin τ ↦ f (ω m))
            (fun m _ ↦ by dsimp only [f]; split_ifs <;> norm_num) (Finset.mem_univ j)
          simp only [f, hji, ↓reduceIte] at hle; linarith
        linarith
      · have hzero : ∑ m : Fin τ, f (ω m) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by simp [f, h m]
        linarith
    rw [hset1, hset2, probReal_avoid_shift_eq_integral P i (k - τ),
      probReal_avoid_shift_eq_integral P i 0]
    rcases Nat.eq_zero_or_pos τ with rfl | hτ_pos
    · simp
    · obtain ⟨τ', rfl⟩ : ∃ τ', τ = τ' + 1 := ⟨τ - 1, by omega⟩
      let G : (Fin (τ' + 1) → Fin N) → ℝ := fun p ↦ if ∀ j : Fin (τ' + 1), p j ≠ i then 1 else 0
      simpa only [P, G, pow_one, mul_one, zero_add] using
        integral_markovChainLaw_subchain hπ_nonneg hπ_sum hA_nonneg hA_row hstat
          Nat.one_pos (k - (τ' + 1)) τ' G
  have hexp_bound : Real.exp (-((τ : ℝ) * π i) ^ 2 * γ /
      (8 * ((τ : ℝ) + 1 / γ) * (∑ v : Fin N, π v * (f v - π i) ^ 2) +
        20 * ((τ : ℝ) * π i) * 1)) ≤ δ / ((N : ℝ) * (K : ℝ)) := by
    have hπi_ge : π_min ≤ π i := hπ_min i
    have hlog_step : Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ) * π i / c := by
      rw [le_div_iff₀ hc_pos]
      have h1 : c * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ) * π_min := by
        have := mul_le_mul_of_nonneg_right hτ hπ_min_pos.le
        have heq : (c / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) * π_min =
            c * Real.log ((N : ℝ) * (K : ℝ) / δ) := by field_simp [hπ_min_pos.ne']
        linarith
      nlinarith
    have hpos_frac : 0 < δ / ((N : ℝ) * (K : ℝ)) :=
      div_pos hδ0 (mul_pos (Nat.cast_pos.2 (NeZero.pos N)) (Nat.cast_pos.2 hK))
    rw [← Real.exp_log hpos_frac, Real.exp_le_exp,
      show Real.log (δ / ((N : ℝ) * (K : ℝ))) = -Real.log ((N : ℝ) * (K : ℝ) / δ) by
        rw [← Real.log_inv, inv_div], neg_mul, neg_div, neg_le_neg_iff]
    exact hlog_step.trans (hc_bern i)
  rw [hshift]; exact hbern.trans hexp_bound

private lemma markov_goodStalenessEvent_of_psg
    {N K τ t_mix : ℕ} [NeZero N]
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    {π_min δ a b : ℝ} (hπ_min_pos : 0 < π_min) (hπ_min : ∀ i, π_min ≤ π i)
    (ht_mix : 0 < t_mix) (ha_ge1 : 1 ≤ a) (hb : 0 < b)
    (hγ_le : 1 / (a * (t_mix : ℝ)) ≤ pseudoSpectralGap A π)
    (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : b * ((t_mix : ℝ) / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (hconst : a * (8 * (1 + a) + 20) ≤ b) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    1 - δ ≤ P.real {ω | GoodStalenessEvent K τ ω} := by
  intro P
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge1
  have ht_mix_pos : (0 : ℝ) < (t_mix : ℝ) := Nat.cast_pos.2 ht_mix
  have hγ_pos : 0 < 1 / (a * (t_mix : ℝ)) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 (NeZero.pos N)
  have hlog : 0 < Real.log ((N : ℝ) * (K : ℝ) / δ) := log_NK_div_delta_pos hK hδ0 hδ1
  have hπ_min_le1 : π_min ≤ 1 :=
    (hπ_min 0).trans ((Finset.single_le_sum (fun u _ ↦ hπ_nonneg u) (Finset.mem_univ 0)).trans_eq
      hπ_sum)
  have hτ_pos : 0 < τ := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hτ)
  rcases le_or_gt K τ with hKτ | hτK
  · have huniv : {ω : ℕ → Fin N | GoodStalenessEvent K τ ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, GoodStalenessEvent_def]
      intro i k hτk hkK; omega
    rw [huniv, probReal_univ]; linarith
  · have harg2 : 2 ≤ (N : ℝ) * (K : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
      nlinarith
    have hhalf_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1; linarith
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((N : ℝ) * (K : ℝ) / δ) :=
      hhalf_log2.trans (Real.log_le_log (by norm_num) harg2)
    have ht_le_τ : (t_mix : ℝ) ≤ (τ : ℝ) := by
      have h1 : b * (t_mix : ℝ) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ) * π_min := by
        have := mul_le_mul_of_nonneg_right hτ hπ_min_pos.le
        have heq : b * ((t_mix : ℝ) / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) * π_min =
            b * (t_mix : ℝ) * Real.log ((N : ℝ) * (K : ℝ) / δ) := by field_simp [hπ_min_pos.ne']
        linarith
      have h2 : 1 ≤ b * Real.log ((N : ℝ) * (K : ℝ) / δ) := by
        have hpos_c : 0 ≤ a * (8 * (1 + a) + 20) := by positivity
        have hmul := mul_le_mul hconst hlog_ge (by positivity) hb.le
        have ha1 : 1 ≤ a * (8 * (1 + a) + 20) * (1 / 2) := by nlinarith
        linarith
      nlinarith
    have hτ' : ((b * (t_mix : ℝ)) / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ) := by
      convert hτ using 2; ring
    refine union_bound_goodStalenessEvent P hK hδ0 id measurable_pi_apply fun i k hτk _hkK ↦ ?_
    refine markov_window_failure_le hπ_nonneg hπ_sum hA_nonneg hA_row hstat hπ_min_pos hπ_min
      hK hδ0 hδ1 hγ_pos hγ_le (by positivity : (0 : ℝ) < b * (t_mix : ℝ)) (fun j ↦ ?_)
      hτ' i hτk
    have hπj_pos : 0 < π j := lt_of_lt_of_le hπ_min_pos (hπ_min j)
    have hVf_le : ∑ v : Fin N, π v * ((if v = j then (1 : ℝ) else 0) - π j) ^ 2 ≤ π j := by
      have hrew : (∑ v : Fin N, π v * ((if v = j then (1 : ℝ) else 0) - π j) ^ 2) =
          π j * (1 - π j) := by
        have hterm : ∀ v : Fin N, π v * ((if v = j then (1 : ℝ) else 0) - π j) ^ 2 =
            (if v = j then π j * (1 - 2 * π j) else 0) + π v * π j ^ 2 := fun v ↦ by
          split_ifs with hv <;> [subst hv; skip] <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          ← Finset.sum_mul, hπ_sum]; ring
      rw [hrew]; nlinarith [sq_nonneg (π j)]
    rw [one_div_one_div]
    have hden_pos : 0 < 8 * ((τ : ℝ) + a * (t_mix : ℝ)) *
        (∑ v : Fin N, π v * ((if v = j then (1 : ℝ) else 0) - π j) ^ 2) +
        20 * ((τ : ℝ) * π j) * 1 := by
      have hnn : 0 ≤ ∑ v : Fin N, π v * ((if v = j then (1 : ℝ) else 0) - π j) ^ 2 :=
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (hπ_nonneg v) (sq_nonneg _)
      positivity
    have hden_le : 8 * ((τ : ℝ) + a * (t_mix : ℝ)) *
        (∑ v : Fin N, π v * ((if v = j then (1 : ℝ) else 0) - π j) ^ 2) +
        20 * ((τ : ℝ) * π j) * 1 ≤ (b / a) * ((τ : ℝ) * π j) := by
      have ha_pos : 0 ≤ 8 * ((τ : ℝ) + a * (t_mix : ℝ)) := by positivity
      have hat : a * (t_mix : ℝ) ≤ a * (τ : ℝ) := mul_le_mul_of_nonneg_left ht_le_τ ha.le
      have h1 : 8 * ((τ : ℝ) + a * (t_mix : ℝ)) *
          (∑ v : Fin N, π v * ((if v = j then (1 : ℝ) else 0) - π j) ^ 2) ≤
          8 * ((1 + a) * (τ : ℝ)) * π j := by nlinarith
      have hba : 8 * (1 + a) + 20 ≤ b / a := (le_div_iff₀ ha).2 (by linarith)
      have htp : 0 ≤ (τ : ℝ) * π j := by positivity
      nlinarith
    have hleft_eq : (τ : ℝ) * π j / (b * (t_mix : ℝ)) =
        ((τ : ℝ) * π j) ^ 2 * (1 / (a * (t_mix : ℝ))) / ((b / a) * ((τ : ℝ) * π j)) := by
      have hτr : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ_pos
      field_simp [hτr.ne', hπj_pos.ne', ht_mix_pos.ne', ha.ne', hb.ne']
    rw [hleft_eq]; exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

private lemma pseudoSpectralGap_ge_inv_two_mul_of_mixingDist_le_quarter {N : ℕ}
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    {t : ℕ} (ht : 0 < t) (hmix : mixingDist A π t ≤ 1 / 4) :
    1 / (2 * (t : ℝ)) ≤ pseudoSpectralGap A π := by
  let B : Matrix (Fin N) (Fin N) ℝ := A ^ t
  have hA : ProbabilityTheory.IsStochasticMatrix A := ⟨hA_nonneg, hA_row⟩
  have hB : ProbabilityTheory.IsStochasticMatrix B := hA.pow t
  have hstat_A : ProbabilityTheory.IsStationaryMeasure A π :=
    (isStationaryMeasure_iff A π).2 (funext hstat)
  have hstat_B : ProbabilityTheory.IsStationaryMeasure B π := hstat_A.pow t
  have hstat_B_sum : ∀ y : Fin N, ∑ x : Fin N, π x * B x y = π y := fun y ↦ by
    have hy := congrFun ((isStationaryMeasure_iff B π).1 hstat_B) y
    simpa [Matrix.vecMul, dotProduct] using hy
  have hop_le : meanZeroL2OpNorm B π ≤ 1 / Real.sqrt 2 := by
    refine meanZeroL2OpNorm_le_of_mulVec_le (by positivity) fun f hf ↦ ?_
    have hmean_f : ∑ y : Fin N, π y * f y = 0 := by
      simpa [l2Inner_def] using hf
    let C : Fin N → Fin N → ℝ := fun y z ↦ ∑ x : Fin N, π x * B x y * (B x z - π z)
    have hC_symm : ∀ y z : Fin N, C y z = C z y := fun y z ↦ by
      have hC_eq : ∀ u v : Fin N, C u v = (∑ x : Fin N, π x * B x u * B x v) - π u * π v :=
        fun u v ↦ by
          simp_rw [C, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hstat_B_sum u]
      rw [hC_eq y z, hC_eq z y]
      have hsum_eq : ∑ x : Fin N, π x * B x y * B x z = ∑ x : Fin N, π x * B x z * B x y := by
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum_eq]; ring
    have hnorm_sq_eq : weightedL2Norm π (Matrix.mulVec B f) ^ 2 =
        ∑ y : Fin N, ∑ z : Fin N, f y * f z * C y z := by
      rw [weightedL2Norm_sq hπ_nonneg]
      have hsum_z (x : Fin N) : (Matrix.mulVec B f) x ^ 2 =
          ∑ y : Fin N, ∑ z : Fin N, f y * f z * (B x y * (B x z - π z)) := by
        have hrow_f : (Matrix.mulVec B f) x = ∑ z : Fin N, (B x z - π z) * f z := by
          simp_rw [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
          have hsub : ∑ z : Fin N, π z * f z = 0 := hmean_f
          linarith
        have hmul_row : (Matrix.mulVec B f) x = ∑ y : Fin N, B x y * f y := rfl
        calc (Matrix.mulVec B f) x ^ 2
            = (∑ y : Fin N, B x y * f y) * (∑ z : Fin N, (B x z - π z) * f z) := by
              rw [sq, ← hmul_row, ← hrow_f]
          _ = ∑ y : Fin N, (B x y * f y) * (∑ z : Fin N, (B x z - π z) * f z) :=
              Finset.sum_mul _ _ _
          _ = ∑ y : Fin N, ∑ z : Fin N, f y * f z * (B x y * (B x z - π z)) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ ↦ by ring
      simp_rw [hsum_z, Finset.mul_sum]
      calc ∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N, π x * (f y * f z * (B x y * (B x z - π z)))
          = ∑ y : Fin N, ∑ x : Fin N, ∑ z : Fin N,
              π x * (f y * f z * (B x y * (B x z - π z))) := Finset.sum_comm
        _ = ∑ y : Fin N, ∑ z : Fin N, ∑ x : Fin N,
              f y * f z * (π x * B x y * (B x z - π z)) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ∑ y : Fin N, ∑ z : Fin N, f y * f z * C y z := by
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
            rw [← Finset.mul_sum]
    have hnorm_sq_le_abs : weightedL2Norm π (Matrix.mulVec B f) ^ 2 ≤
        ∑ y : Fin N, f y ^ 2 * ∑ z : Fin N, |C y z| := by
      rw [hnorm_sq_eq]
      have hstep1 : ∑ y : Fin N, ∑ z : Fin N, f y * f z * C y z ≤
          ∑ y : Fin N, ∑ z : Fin N, (f y ^ 2 + f z ^ 2) / 2 * |C y z| := by
        refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
        have hmul : f y * f z * C y z ≤ |f y * f z| * |C y z| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
        have hamgm : |f y * f z| ≤ (f y ^ 2 + f z ^ 2) / 2 := by
          rw [abs_mul, ← sq_abs (f y), ← sq_abs (f z)]
          nlinarith [sq_nonneg (|f y| - |f z|)]
        exact hmul.trans (mul_le_mul_of_nonneg_right hamgm (abs_nonneg _))
      have hstep2 : ∑ y : Fin N, ∑ z : Fin N, (f y ^ 2 + f z ^ 2) / 2 * |C y z| =
          ∑ y : Fin N, f y ^ 2 * ∑ z : Fin N, |C y z| := by
        have hterm (y z : Fin N) : (f y ^ 2 + f z ^ 2) / 2 * |C y z| =
            (f y ^ 2 / 2) * |C y z| + (f z ^ 2 / 2) * |C y z| := by ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have hfirst : ∑ y : Fin N, ∑ z : Fin N, (f y ^ 2 / 2) * |C y z| =
            ∑ y : Fin N, (f y ^ 2 / 2) * ∑ z : Fin N, |C y z| :=
          Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
        have hsecond : ∑ y : Fin N, ∑ z : Fin N, (f z ^ 2 / 2) * |C y z| =
            ∑ y : Fin N, (f y ^ 2 / 2) * ∑ z : Fin N, |C y z| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun z _ ↦ ?_)
          rw [hC_symm z y]
        rw [hfirst, hsecond, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      exact hstep1.trans_eq hstep2
    have hrow_abs (y : Fin N) : ∑ z : Fin N, |C y z| ≤ (1 / 2 : ℝ) * π y := by
      calc ∑ z : Fin N, |C y z|
          ≤ ∑ z : Fin N, ∑ x : Fin N, |π x * B x y * (B x z - π z)| :=
            Finset.sum_le_sum fun z _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Fin N, π x * B x y * ∑ z : Fin N, |B x z - π z| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            have hnn : 0 ≤ π x * B x y := mul_nonneg (hπ_nonneg x) (hB.nonneg x y)
            rw [abs_mul, abs_of_nonneg hnn]
        _ = ∑ x : Fin N, π x * B x y * (2 * tvDistVec (fun z ↦ B x z) π) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [tvDistVec_apply]
            ring
        _ ≤ ∑ x : Fin N, π x * B x y * (2 * (1 / 4 : ℝ)) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hπ_nonneg x) (hB.nonneg x y))
            have htv : tvDistVec (fun z ↦ B x z) π ≤ 1 / 4 :=
              (tvDistVec_pow_le_mixingDist A π t x).trans hmix
            linarith
        _ = (1 / 2 : ℝ) * π y := by
            rw [← Finset.sum_mul, hstat_B_sum y]; ring
    have hnorm_sq : weightedL2Norm π (Matrix.mulVec B f) ^ 2 ≤
        (1 / 2 : ℝ) * weightedL2Norm π f ^ 2 := by
      calc weightedL2Norm π (Matrix.mulVec B f) ^ 2
          ≤ ∑ y : Fin N, f y ^ 2 * ∑ z : Fin N, |C y z| := hnorm_sq_le_abs
        _ ≤ ∑ y : Fin N, f y ^ 2 * ((1 / 2 : ℝ) * π y) :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hrow_abs y) (sq_nonneg _)
        _ = (1 / 2 : ℝ) * ∑ y : Fin N, π y * f y ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ by ring
        _ = (1 / 2 : ℝ) * weightedL2Norm π f ^ 2 := by
            rw [weightedL2Norm_sq hπ_nonneg]
    have hsq_rhs : ((1 / Real.sqrt 2) * weightedL2Norm π f) ^ 2 =
        (1 / 2 : ℝ) * weightedL2Norm π f ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    exact (sq_le_sq₀ (weightedL2Norm_nonneg π _)
      (mul_nonneg (by positivity) (weightedL2Norm_nonneg π f))).mp (hnorm_sq.trans_eq hsq_rhs.symm)
  have hsq : meanZeroL2OpNorm (A ^ t) π ^ 2 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ (meanZeroL2OpNorm_nonneg (A ^ t) π) hop_le 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at this
  have hle := le_pseudoSpectralGap A π ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  calc 1 / (2 * (t : ℝ)) = (1 / 2 : ℝ) / (t : ℝ) := by ring
    _ ≤ (1 - meanZeroL2OpNorm (A ^ t) π ^ 2) / (t : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) ht_pos.le
    _ ≤ pseudoSpectralGap A π := hle

/-- Lemma 3.11 (Bounded Staleness under Markov Sampling, stationary mixing time `d(t_mix) ≤ 1/4`):
for a stationary finite-state Markov chain with stationary TV mixing distance
`mixingDist A π t_mix ≤ 1 / 4`, minimum stationary probability `π_min > 0`, `δ ∈ (0, 1)`, and
`τ ≥ (88 * t_mix / π_min) * log (N * K / δ)`, `GoodStalenessEvent K τ ω` holds with probability
at least `1 - δ`. -/
theorem markov_goodStalenessEvent_ge_one_sub
    {N K τ t_mix : ℕ} [NeZero N]
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    {π_min δ : ℝ} (hπ_min_pos : 0 < π_min) (hπ_min : ∀ i, π_min ≤ π i)
    (ht_mix : 0 < t_mix) (hmix : mixingDist A π t_mix ≤ 1 / 4)
    (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : 88 * ((t_mix : ℝ) / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ)) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    1 - δ ≤ P.real {ω | GoodStalenessEvent K τ ω} :=
  markov_goodStalenessEvent_of_psg hπ_nonneg hπ_sum hA_nonneg hA_row hstat hπ_min_pos hπ_min
    ht_mix (by norm_num) (by norm_num)
    (pseudoSpectralGap_ge_inv_two_mul_of_mixingDist_le_quarter
      hπ_nonneg hA_nonneg hA_row hstat ht_mix hmix)
    hK hδ0 hδ1 hτ (by norm_num)

/-- Lemma 3.11 (Bounded Staleness under Markov Sampling, pairwise mixing time `d̄(t_mix) ≤ 1/4`):
for a stationary finite-state Markov chain with pairwise mixing distance `pairwiseMixingDist A t_mix
≤ 1 / 4`, minimum stationary probability `π_min > 0`, `δ ∈ (0, 1)`, and
`τ ≥ (88 * t_mix / π_min) * log (N * K / δ)`, `GoodStalenessEvent K τ ω` holds with probability
at least `1 - δ`. -/
theorem markov_goodStalenessEvent_ge_one_sub_of_pairwiseMixingDist
    {N K τ t_mix : ℕ} [NeZero N]
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    {π_min δ : ℝ} (hπ_min_pos : 0 < π_min) (hπ_min : ∀ i, π_min ≤ π i)
    (ht_mix : 0 < t_mix) (hmix : pairwiseMixingDist A t_mix ≤ 1 / 4)
    (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : 88 * ((t_mix : ℝ) / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ)) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    1 - δ ≤ P.real {ω | GoodStalenessEvent K τ ω} :=
  markov_goodStalenessEvent_ge_one_sub hπ_nonneg hπ_sum hA_nonneg hA_row hstat hπ_min_pos hπ_min
    ht_mix ((mixingDist_le_pairwiseMixingDist hπ_nonneg hπ_sum hstat t_mix).trans hmix)
    hK hδ0 hδ1 hτ

/-- Lemma 3.11 (Bounded Staleness under Markov Sampling, stationary mixing time `d(t_mix) ≤ 1/4`,
stated directly in terms of `k - lastVisit ω i k ≤ τ`): for a stationary finite-state Markov chain
with `mixingDist A π t_mix ≤ 1 / 4`, minimum stationary probability `π_min > 0`, `δ ∈ (0, 1)`, and
`τ ≥ (88 * t_mix / π_min) * log (N * K / δ)`, `k - lastVisit ω i k ≤ τ` holds simultaneously for
all `i : Fin N` and `k ≤ K - 1` with probability at least `1 - δ`. -/
theorem markov_staleness_le_ge_one_sub
    {N K τ t_mix : ℕ} [NeZero N]
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    {π_min δ : ℝ} (hπ_min_pos : 0 < π_min) (hπ_min : ∀ i, π_min ≤ π i)
    (ht_mix : 0 < t_mix) (hmix : mixingDist A π t_mix ≤ 1 / 4)
    (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : 88 * ((t_mix : ℝ) / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ)) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    1 - δ ≤ P.real {ω | ∀ i : Fin N, ∀ k ≤ K - 1, k - lastVisit ω i k ≤ τ} :=
  (markov_goodStalenessEvent_ge_one_sub hπ_nonneg hπ_sum hA_nonneg hA_row
    hstat hπ_min_pos hπ_min ht_mix hmix hK hδ0 hδ1 hτ).trans
    (measureReal_mono fun _ hG i _ hkK ↦ staleness_le_of_goodStalenessEvent hG i hkK)

/-- Lemma 3.11 (Bounded Staleness under Markov Sampling, pairwise mixing time `d̄(t_mix) ≤ 1/4`,
stated directly in terms of `k - lastVisit ω i k ≤ τ`): for a stationary finite-state Markov chain
with `pairwiseMixingDist A t_mix ≤ 1 / 4`, minimum stationary probability `π_min > 0`, `δ ∈ (0, 1)`,
and `τ ≥ (88 * t_mix / π_min) * log (N * K / δ)`, `k - lastVisit ω i k ≤ τ` holds simultaneously
for all `i : Fin N` and `k ≤ K - 1` with probability at least `1 - δ`. -/
theorem markov_staleness_le_ge_one_sub_of_pairwiseMixingDist
    {N K τ t_mix : ℕ} [NeZero N]
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    {π_min δ : ℝ} (hπ_min_pos : 0 < π_min) (hπ_min : ∀ i, π_min ≤ π i)
    (ht_mix : 0 < t_mix) (hmix : pairwiseMixingDist A t_mix ≤ 1 / 4)
    (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : 88 * ((t_mix : ℝ) / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ)) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    1 - δ ≤ P.real {ω | ∀ i : Fin N, ∀ k ≤ K - 1, k - lastVisit ω i k ≤ τ} :=
  (markov_goodStalenessEvent_ge_one_sub_of_pairwiseMixingDist hπ_nonneg hπ_sum hA_nonneg hA_row
    hstat hπ_min_pos hπ_min ht_mix hmix hK hδ0 hδ1 hτ).trans
    (measureReal_mono fun _ hG i _ hkK ↦ staleness_le_of_goodStalenessEvent hG i hkK)

private lemma markov_tau_pos {N K τ t_mix : ℕ} [NeZero N] {π_min δ c : ℝ}
    (hπ_min_pos : 0 < π_min) (ht_mix : 0 < t_mix) (hc : 0 < c)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hτK : τ < K)
    (hτ : c * ((t_mix : ℝ) / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ)) :
    0 < K ∧ 0 < τ := by
  have hK : 0 < K := Nat.zero_lt_of_lt hτK
  have hlog : 0 < Real.log ((N : ℝ) * (K : ℝ) / δ) := log_NK_div_delta_pos hK hδ0 hδ1
  have ht_mix_pos : (0 : ℝ) < (t_mix : ℝ) := Nat.cast_pos.2 ht_mix
  exact ⟨hK, Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hτ)⟩

/-- Theorem 3.12 (SAG, Markov Sampling): under stationary Markov sampling with stationary TV mixing
distance `mixingDist A π t_mix ≤ 1 / 4`, minimum stationary probability `π_min > 0`, `δ ∈ (0, 1)`,
`τ ≥ (88 * t_mix / π_min) * log (N * K / δ)` with `τ < K`, and `α = 1 / (16 * L * τ)`,
`f(x_K^{SAG}) - f(x^*) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K`
with probability at least `1 - δ`. -/
theorem sag_sc_markov_high_prob_convergence
    {N d K τ t_mix : ℕ} [NeZero N] {L μ δ π_min : ℝ}
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    (hπ_min_pos : 0 < π_min) (hπ_min : ∀ i, π_min ≤ π i)
    (ht_mix : 0 < t_mix) (hmix : mixingDist A π t_mix ≤ 1 / 4)
    (hL : 0 < L) (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : 88 * ((t_mix : ℝ) / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (hτK : τ < K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i)) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let α := 1 / (16 * L * (τ : ℝ)); let κ := L / μ; let B := minNormRadius xStar xStar_i
    1 - δ ≤ P.real {ω | suboptGap f_i xStar (sagIterate f_i ω α K) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K} := by
  obtain ⟨hK, hτ_pos⟩ := markov_tau_pos hπ_min_pos ht_mix (by norm_num) hδ0 hδ1 hτK hτ
  exact (markov_goodStalenessEvent_ge_one_sub hπ_nonneg hπ_sum hA_nonneg hA_row hstat hπ_min_pos
    hπ_min ht_mix hmix hK hδ0 hδ1 hτ).trans (measureReal_mono fun _ hG ↦
      sag_sc_convergence_of_goodStalenessEvent hL hμ hτ_pos hτK hf hconv hmin hmin_i hG)

/-- Theorem 3.12 (SAGA, Markov Sampling): under stationary Markov sampling with stationary TV mixing
distance `mixingDist A π t_mix ≤ 1 / 4`, minimum stationary probability `π_min > 0`, `δ ∈ (0, 1)`,
`τ ≥ (88 * t_mix / π_min) * log (N * K / δ)` with `τ < K`, and `α = 1 / (16 * L * τ)`,
`f(x_K^{SAGA}) - f(x^*) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K`
with probability at least `1 - δ`. -/
theorem saga_sc_markov_high_prob_convergence
    {N d K τ t_mix : ℕ} [NeZero N] {L μ δ π_min : ℝ}
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    (hπ_min_pos : 0 < π_min) (hπ_min : ∀ i, π_min ≤ π i)
    (ht_mix : 0 < t_mix) (hmix : mixingDist A π t_mix ≤ 1 / 4)
    (hL : 0 < L) (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : 88 * ((t_mix : ℝ) / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (hτK : τ < K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i)) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let α := 1 / (16 * L * (τ : ℝ)); let κ := L / μ; let B := minNormRadius xStar xStar_i
    1 - δ ≤ P.real {ω | suboptGap f_i xStar (sagaIterate f_i ω α K) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K} := by
  obtain ⟨hK, hτ_pos⟩ := markov_tau_pos hπ_min_pos ht_mix (by norm_num) hδ0 hδ1 hτK hτ
  exact (markov_goodStalenessEvent_ge_one_sub hπ_nonneg hπ_sum hA_nonneg hA_row hstat hπ_min_pos
    hπ_min ht_mix hmix hK hδ0 hδ1 hτ).trans (measureReal_mono fun _ hG ↦
      saga_sc_convergence_of_goodStalenessEvent hL hμ hτ_pos hτK hf hconv hmin hmin_i hG)

/-- Theorem 3.12 (SAG, Markov Sampling via pairwise TV mixing `pairwiseMixingDist A t_mix ≤ 1/4`):
for `τ ≥ (88 * t_mix / π_min) * log (N * K / δ)` with `τ < K` and `α = 1 / (16 * L * τ)`,
`f(x_K^{SAG}) - f(x^*) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K` with probability `≥ 1 - δ`. -/
theorem sag_sc_markov_high_prob_convergence_of_pairwiseMixingDist
    {N d K τ t_mix : ℕ} [NeZero N] {L μ δ π_min : ℝ}
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    (hπ_min_pos : 0 < π_min) (hπ_min : ∀ i, π_min ≤ π i)
    (ht_mix : 0 < t_mix) (hmix : pairwiseMixingDist A t_mix ≤ 1 / 4)
    (hL : 0 < L) (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : 88 * ((t_mix : ℝ) / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (hτK : τ < K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i)) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let α := 1 / (16 * L * (τ : ℝ)); let κ := L / μ; let B := minNormRadius xStar xStar_i
    1 - δ ≤ P.real {ω | suboptGap f_i xStar (sagIterate f_i ω α K) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K} :=
  sag_sc_markov_high_prob_convergence hπ_nonneg hπ_sum hA_nonneg hA_row hstat hπ_min_pos hπ_min
    ht_mix ((mixingDist_le_pairwiseMixingDist hπ_nonneg hπ_sum hstat t_mix).trans hmix)
    hL hμ hδ0 hδ1 hτ hτK hf hconv hmin hmin_i

/-- Theorem 3.12 (SAGA, Markov Sampling via pairwise TV mixing `pairwiseMixingDist A t_mix ≤ 1/4`):
for `τ ≥ (88 * t_mix / π_min) * log (N * K / δ)` with `τ < K` and `α = 1 / (16 * L * τ)`,
`f(x_K^{SAGA}) - f(x^*) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K` with probability `≥ 1 - δ`. -/
theorem saga_sc_markov_high_prob_convergence_of_pairwiseMixingDist
    {N d K τ t_mix : ℕ} [NeZero N] {L μ δ π_min : ℝ}
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    (hπ_min_pos : 0 < π_min) (hπ_min : ∀ i, π_min ≤ π i)
    (ht_mix : 0 < t_mix) (hmix : pairwiseMixingDist A t_mix ≤ 1 / 4)
    (hL : 0 < L) (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : 88 * ((t_mix : ℝ) / π_min) * Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (hτK : τ < K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i)) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let α := 1 / (16 * L * (τ : ℝ)); let κ := L / μ; let B := minNormRadius xStar xStar_i
    1 - δ ≤ P.real {ω | suboptGap f_i xStar (sagaIterate f_i ω α K) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K} :=
  saga_sc_markov_high_prob_convergence hπ_nonneg hπ_sum hA_nonneg hA_row hstat hπ_min_pos hπ_min
    ht_mix ((mixingDist_le_pairwiseMixingDist hπ_nonneg hπ_sum hstat t_mix).trans hmix)
    hL hμ hδ0 hδ1 hτ hτK hf hconv hmin hmin_i

private lemma exists_mixingDist_le_quarter_of_isPrimitive {N : ℕ}
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    (hPrim : A.IsPrimitive) :
    ∃ t : ℕ, mixingDist A π t ≤ 1 / 4 := by
  obtain ⟨t, ht⟩ := Matrix.IsPrimitive.exists_forall_tvDistVec_vecMul_pow_le
    ⟨hA_nonneg, hA_row⟩ hPrim ((isStationaryMeasure_iff A π).2 (funext hstat))
    ⟨hπ_nonneg, hπ_sum⟩ (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨t, (mixingDist_le_iff (by norm_num)).2 fun x ↦ ?_⟩
  let ν : Fin N → ℝ := fun u ↦ if u = x then 1 else 0
  have hν : IsProbDist ν := isProbDist_ite_eq x
  have hrow : Matrix.vecMul ν (A ^ t) = fun y ↦ (A ^ t) x y := by
    ext y
    simp [ν, Matrix.vecMul, dotProduct]
  rw [← hrow]
  exact ht ν hν

private lemma mixingTime_pos_of_isPrimitive {N : ℕ} (hN : 2 ≤ N)
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1) (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v)
    (hPrim : A.IsPrimitive) :
    0 < ProbabilityTheory.mixingTime A π (1 / 4) := by
  by_contra hzero
  have ht0 : ProbabilityTheory.mixingTime A π (1 / 4) = 0 := by omega
  have hmix0 : mixingDist A π 0 ≤ 1 / 4 := by
    rw [← ht0]
    exact ProbabilityTheory.mixingDist_mixingTime_le
      (exists_mixingDist_le_quarter_of_isPrimitive hπ_nonneg hπ_sum hA_nonneg hA_row hstat hPrim)
  obtain ⟨i, hi_le⟩ : ∃ i : Fin N, π i ≤ 1 / 2 := by
    by_contra! hgt
    have hsum_gt : 1 < ∑ i : Fin N, π i := by
      have hlt : ∑ _i : Fin N, (1 / 2 : ℝ) < ∑ i : Fin N, π i :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ hgt i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    linarith
  let p : Fin N → ℝ := fun y ↦ if i = y then 1 else 0
  have hrow0 : (fun y ↦ (A ^ 0) i y) = p := by
    ext y
    simp [p, Matrix.one_apply]
  have htv_le : tvDistVec p π ≤ 1 / 4 := by
    rw [← hrow0]
    exact (tvDistVec_pow_le_mixingDist A π 0 i).trans hmix0
  have hp_sum : ∑ y : Fin N, p y = 1 := by
    simp [p]
  have hπi_le1 : π i ≤ 1 :=
    (Finset.single_le_sum (fun u _ ↦ hπ_nonneg u) (Finset.mem_univ i)).trans_eq hπ_sum
  have hmin_term : ∀ y : Fin N, min (p y) (π y) = if y = i then π i else 0 := fun y ↦ by
    rcases eq_or_ne y i with rfl | hyi
    · simp [p, min_eq_right hπi_le1]
    · simp [p, hyi, hyi.symm, min_eq_left (hπ_nonneg y)]
  have htv_eq : tvDistVec p π = 1 - π i := by
    rw [tvDistVec_eq_one_sub_sum_min hp_sum hπ_sum]
    simp_rw [hmin_term]
    simp
  linarith

/-- Theorem 3.12 (SAG, Markov Sampling via canonical `1 / 4`-mixing time
`t_mix = mixingTime A π (1 / 4)` for a primitive stochastic matrix `A` on `N ≥ 2` states):
for `τ ≥ (88 * t_mix / π_min) * log (N * K / δ)` with `τ < K` and `α = 1 / (16 * L * τ)`,
`f(x_K^{SAG}) - f(x^*) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K` with probability `≥ 1 - δ`. -/
theorem sag_sc_markov_high_prob_convergence_of_mixingTime
    {N d K τ : ℕ} [NeZero N] (hN : 2 ≤ N) {L μ δ π_min : ℝ}
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1)
    (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v) (hPrim : A.IsPrimitive)
    (hπ_min_pos : 0 < π_min) (hπ_min : ∀ i, π_min ≤ π i)
    (hL : 0 < L) (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : 88 * (((ProbabilityTheory.mixingTime A π (1 / 4) : ℕ) : ℝ) / π_min) *
      Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (hτK : τ < K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i)) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let α := 1 / (16 * L * (τ : ℝ)); let κ := L / μ; let B := minNormRadius xStar xStar_i
    1 - δ ≤ P.real {ω | suboptGap f_i xStar (sagIterate f_i ω α K) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K} :=
  sag_sc_markov_high_prob_convergence hπ_nonneg hπ_sum hA_nonneg hA_row hstat
    hπ_min_pos hπ_min
    (mixingTime_pos_of_isPrimitive hN hπ_nonneg hπ_sum hA_nonneg hA_row hstat hPrim)
    (ProbabilityTheory.mixingDist_mixingTime_le
      (exists_mixingDist_le_quarter_of_isPrimitive hπ_nonneg hπ_sum hA_nonneg hA_row hstat hPrim))
    hL hμ hδ0 hδ1 hτ hτK hf hconv hmin hmin_i

/-- Theorem 3.12 (SAGA, Markov Sampling via canonical `1 / 4`-mixing time
`t_mix = mixingTime A π (1 / 4)` for a primitive stochastic matrix `A` on `N ≥ 2` states):
for `τ ≥ (88 * t_mix / π_min) * log (N * K / δ)` with `τ < K` and `α = 1 / (16 * L * τ)`,
`f(x_K^{SAGA}) - f(x^*) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K` with probability `≥ 1 - δ`. -/
theorem saga_sc_markov_high_prob_convergence_of_mixingTime
    {N d K τ : ℕ} [NeZero N] (hN : 2 ≤ N) {L μ δ π_min : ℝ}
    {π : Fin N → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (hA_row : ∀ u, ∑ v : Fin N, A u v = 1)
    (hstat : ∀ v, ∑ u : Fin N, π u * A u v = π v) (hPrim : A.IsPrimitive)
    (hπ_min_pos : 0 < π_min) (hπ_min : ∀ i, π_min ≤ π i)
    (hL : 0 < L) (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hτ : 88 * (((ProbabilityTheory.mixingTime A π (1 / 4) : ℕ) : ℝ) / π_min) *
      Real.log ((N : ℝ) * (K : ℝ) / δ) ≤ (τ : ℝ))
    (hτK : τ < K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i)) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_nonneg hπ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let α := 1 / (16 * L * (τ : ℝ)); let κ := L / μ; let B := minNormRadius xStar xStar_i
    1 - δ ≤ P.real {ω | suboptGap f_i xStar (sagaIterate f_i ω α K) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K} :=
  saga_sc_markov_high_prob_convergence hπ_nonneg hπ_sum hA_nonneg hA_row hstat
    hπ_min_pos hπ_min
    (mixingTime_pos_of_isPrimitive hN hπ_nonneg hπ_sum hA_nonneg hA_row hstat hPrim)
    (ProbabilityTheory.mixingDist_mixingTime_le
      (exists_mixingDist_le_quarter_of_isPrimitive hπ_nonneg hπ_sum hA_nonneg hA_row hstat hPrim))
    hL hμ hδ0 hδ1 hτ hτK hf hconv hmin hmin_i

end MarkovSampling

/-! ### 2. Section 4 & Theorem 4.1: Deterministic Convergence of IAG -/

section IAGConvergence

private lemma goodStalenessEvent_of_delay {N K τ : ℕ} (hτ : 0 < τ) {seq : ℕ → Fin N}
    (hdelay : ∀ (i : Fin N) (k : ℕ), τ ≤ k → k ≤ K - 1 →
      hasVisitedBefore seq i k ∧ k - τ ≤ lastVisit seq i k) :
    GoodStalenessEvent K τ seq := by
  intro i k hτk hkK
  obtain ⟨hvis, hlow⟩ := hdelay i k hτk hkK
  refine ⟨lastVisit seq i k, Finset.mem_Ico.2 ⟨hlow, lastVisit_lt seq i (by omega)⟩,
    seq_lastVisit_eq hvis⟩

/-- Theorem 4.1 (IAG, Strongly Convex Case): for any deterministic component schedule `seq` with
bounded delay `k - τ ≤ τ_{i,k} < k` for all `i : Fin N` and `τ ≤ k ≤ K - 1`, and stepsize
`α = 1 / (16 * L * τ)`, `f(x_K^{IAG}) - f(x^*) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K`. -/
theorem iag_sc_convergence {N d K τ : ℕ} [NeZero N] {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hτ : 0 < τ) (hτK : τ < K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    {seq : ℕ → Fin N}
    (hdelay : ∀ (i : Fin N) (k : ℕ), τ ≤ k → k ≤ K - 1 →
      hasVisitedBefore seq i k ∧ k - τ ≤ lastVisit seq i k) :
    let α := 1 / (16 * L * (τ : ℝ)); let κ := L / μ; let B := minNormRadius xStar xStar_i
    suboptGap f_i xStar (iagIterate f_i seq α K) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K := by
  intro α κ B
  rw [iagIterate_eq_sagIterate]
  exact sag_sc_convergence_of_goodStalenessEvent hL hμ hτ hτK hf hconv hmin hmin_i
    (goodStalenessEvent_of_delay hτ hdelay)

/-- Deterministic non-convex stationarity rate for IAG (Section 4): for any deterministic
component schedule `seq` with bounded delay `k - τ ≤ τ_{i,k} < k` for all `i : Fin N` and
`τ ≤ k ≤ K - 1`, `2 * τ ≤ K`, and `α = 1 / (16 * L * τ)`,
`(1 / (K - τ)) ∑_{k=τ}^{K-1} ‖∇ f(x_k^{IAG})‖^2 ≤ 768 * L^2 * B^2 * τ / K`. -/
theorem iag_nonconvex_convergence {N d K τ : ℕ} [NeZero N] {L : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hK : 2 * τ ≤ K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    {seq : ℕ → Fin N}
    (hdelay : ∀ (i : Fin N) (k : ℕ), τ ≤ k → k ≤ K - 1 →
      hasVisitedBefore seq i k ∧ k - τ ≤ lastVisit seq i k) :
    let α := 1 / (16 * L * (τ : ℝ)); let B := minNormRadius xStar xStar_i
    (1 / ((K - τ : ℕ) : ℝ)) *
      ∑ k ∈ Finset.Ico τ K, ‖gradient (compositeObj f_i) (iagIterate f_i seq α k)‖ ^ 2 ≤
      768 * L ^ 2 * B ^ 2 * (τ : ℝ) / (K : ℝ) := by
  intro α B
  simp_rw [iagIterate_eq_sagIterate]
  exact sag_nonconvex_convergence_of_goodStalenessEvent hL hτ hK hf hmin hmin_i
    (goodStalenessEvent_of_delay hτ hdelay)

/-- Deterministic cyclic component schedule `k ↦ ⟨k % N, _⟩`. -/
def cyclicSchedule (N : ℕ) [NeZero N] (k : ℕ) : Fin N :=
  ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩

private lemma cyclicSchedule_delay {N : ℕ} [NeZero N] (i : Fin N) {k : ℕ} (hNk : N ≤ k) :
    hasVisitedBefore (cyclicSchedule N) i k ∧ k - N ≤ lastVisit (cyclicSchedule N) i k := by
  have hN_pos : 0 < N := NeZero.pos N
  let r : ℕ := (i.1 + N - (k - N) % N) % N
  have hr_lt : r < N := Nat.mod_lt _ hN_pos
  let s : ℕ := (k - N) + r
  have hsk : s < k := by omega
  have hmod_eq : s % N = i.1 := by
    have hrem_lt : (k - N) % N < N := Nat.mod_lt _ hN_pos
    have hsum_mod : ((k - N) % N + (i.1 + N - (k - N) % N)) % N = i.1 := by
      rw [show (k - N) % N + (i.1 + N - (k - N) % N) = i.1 + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    calc s % N = ((k - N) % N + r % N) % N := Nat.add_mod (k - N) r N
      _ = ((k - N) % N + r) % N := by rw [Nat.mod_eq_of_lt hr_lt]
      _ = (((k - N) % N) % N + (i.1 + N - (k - N) % N) % N) % N := by
          dsimp only [r]; rw [Nat.mod_mod]
      _ = ((k - N) % N + (i.1 + N - (k - N) % N)) % N :=
          (Nat.add_mod ((k - N) % N) (i.1 + N - (k - N) % N) N).symm
      _ = i.1 := hsum_mod
  have hseq_s : cyclicSchedule N s = i := Fin.ext hmod_eq
  exact ⟨⟨s, hsk, hseq_s⟩, (show k - N ≤ s by omega).trans (le_lastVisit_of_lt hsk hseq_s)⟩

/-- Corollary of Theorem 4.1 for cyclic IAG (`τ = N`): with `α = 1 / (16 * L * N)` and `N < K`,
`f(x_K^{IAG}) - f(x^*) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * N * κ)) ^ K`. -/
theorem iag_cyclic_sc_convergence {N d K : ℕ} [NeZero N] {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hNK : N < K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i)) :
    let α := 1 / (16 * L * (N : ℝ)); let κ := L / μ; let B := minNormRadius xStar xStar_i
    suboptGap f_i xStar (iagIterate f_i (cyclicSchedule N) α K) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (N : ℝ) * κ)) ^ K :=
  iag_sc_convergence hL hμ (NeZero.pos N) hNK hf hconv hmin hmin_i
    fun i _ hNk _ ↦ cyclicSchedule_delay i hNk

/-- Corollary of Section 4 for cyclic IAG (`τ = N`) on smooth non-convex objectives: with
`α = 1 / (16 * L * N)` and `2 * N ≤ K`,
`(1 / (K - N)) ∑_{k=N}^{K-1} ‖∇ f(x_k^{IAG})‖^2 ≤ 768 * L^2 * B^2 * N / K`. -/
theorem iag_cyclic_nonconvex_convergence {N d K : ℕ} [NeZero N] {L : ℝ}
    (hL : 0 < L) (hNK : 2 * N ≤ K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i)) :
    let α := 1 / (16 * L * (N : ℝ)); let B := minNormRadius xStar xStar_i
    (1 / ((K - N : ℕ) : ℝ)) *
      ∑ k ∈ Finset.Ico N K,
        ‖gradient (compositeObj f_i) (iagIterate f_i (cyclicSchedule N) α k)‖ ^ 2 ≤
      768 * L ^ 2 * B ^ 2 * (N : ℝ) / (K : ℝ) :=
  iag_nonconvex_convergence hL (NeZero.pos N) hNK hf hmin hmin_i
    fun i _ hNk _ ↦ cyclicSchedule_delay i hNk

end IAGConvergence

/-! ### 3. Intended-Domain Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitnesses

/-- Centers of the three quadratic objective components in `EuclideanSpace ℝ (Fin 2)`. -/
def quadCenter (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, _ => 0
    | 1, 0 => 0
    | 1, _ => 1
    | _, 0 => -1
    | _, _ => -1

/-- `1`-smooth quadratic component `f_i(x) = ‖x - c_i‖^2 / 2` on `EuclideanSpace ℝ (Fin 2)`. -/
def quadComp (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - quadCenter i‖ ^ 2 / 2

private lemma hasLipschitzGrad_quadComp (i : Fin 3) :
    TauCeti.HasLipschitzGrad 1 (quadComp i) (gradient (quadComp i)) := by
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (quadComp i) (innerSL ℝ (x - quadCenter i)) x := fun x ↦ by
    rw [hasFDerivAt_iff_tendsto]
    have hlim : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - x‖)
        (nhds x) (nhds 0) := by
      simpa using (((Filter.tendsto_id (x := nhds x)).sub_const x).norm.const_mul (1 / 2 : ℝ))
    refine hlim.congr fun y ↦ ?_
    have hsq : ‖y - quadCenter i‖ ^ 2 =
        ‖x - quadCenter i‖ ^ 2 + 2 * ⟪x - quadCenter i, y - x⟫ + ‖y - x‖ ^ 2 := by
      rw [show y - quadCenter i = (x - quadCenter i) + (y - x) by abel, norm_add_sq_real]
    have hdiff_val : quadComp i y - quadComp i x - (innerSL ℝ (x - quadCenter i)) (y - x) =
        ‖y - x‖ ^ 2 / 2 := by simp only [quadComp, innerSL_apply_apply]; linarith
    rw [hdiff_val, Real.norm_of_nonneg (by positivity : 0 ≤ ‖y - x‖ ^ 2 / 2)]
    rcases (norm_nonneg (y - x)).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hne : ‖y - x‖ ≠ 0 := hpos.ne'; field_simp [hne]
  have hgrad_at : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (quadComp i) (x - quadCenter i) x :=
    fun x ↦ hasGradientAt_iff_hasFDerivAt.2 (hderiv x)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), gradient (quadComp i) x = x - quadCenter i :=
    fun x ↦ (hgrad_at x).gradient
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hg : HasGradientAt (quadComp i) (gradient (quadComp i) x) x := by
      rw [hgrad x]; exact hgrad_at x
    exact hasGradientAt_iff_hasFDerivAt.1 hg
  · rw [hgrad x, hgrad y, one_mul, show (x - quadCenter i) - (y - quadCenter i) = x - y by abel]

private lemma isMinOn_quadComp (i : Fin 3) :
    IsMinOn (quadComp i) Set.univ (quadCenter i) := fun x _ ↦ by
  change ‖quadCenter i - quadCenter i‖ ^ 2 / 2 ≤ ‖x - quadCenter i‖ ^ 2 / 2
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div]; positivity

private lemma strongConvexOn_compositeObj_quadComp :
    StrongConvexOn Set.univ 1 (compositeObj quadComp) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [compositeObj_apply, quadComp, smul_eq_mul]
  have hid : ∀ i : Fin 3,
      ‖(a • x + b • y) - quadCenter i‖ ^ 2 / 2 =
        a * (‖x - quadCenter i‖ ^ 2 / 2) + b * (‖y - quadCenter i‖ ^ 2 / 2) -
          (1 / 2 : ℝ) * a * b * ‖x - y‖ ^ 2 := fun i ↦ by
    have hvec : (a • x + b • y) - quadCenter i =
        a • (x - quadCenter i) + b • (y - quadCenter i) := by
      calc (a • x + b • y) - quadCenter i
          = (a • x + b • y) - (a + b) • quadCenter i := by rw [hab, one_smul]
        _ = a • (x - quadCenter i) + b • (y - quadCenter i) := by
            rw [add_smul, smul_sub, smul_sub]; abel
    rw [hvec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hinner : 2 * ⟪x - quadCenter i, y - quadCenter i⟫ =
        ‖x - quadCenter i‖ ^ 2 + ‖y - quadCenter i‖ ^ 2 - ‖x - y‖ ^ 2 := by
      have hn := norm_sub_sq_real (x - quadCenter i) (y - quadCenter i)
      rw [show (x - quadCenter i) - (y - quadCenter i) = x - y by abel] at hn; linarith
    have ha_sq : a ^ 2 = a - a * b := by nlinarith
    have hb_sq : b ^ 2 = b - a * b := by nlinarith
    calc ((a * ‖x - quadCenter i‖) ^ 2 + 2 * (a * (b * ⟪x - quadCenter i, y - quadCenter i⟫)) +
          (b * ‖y - quadCenter i‖) ^ 2) / 2
        = ((a - a * b) * ‖x - quadCenter i‖ ^ 2 +
          a * b * (‖x - quadCenter i‖ ^ 2 + ‖y - quadCenter i‖ ^ 2 - ‖x - y‖ ^ 2) +
          (b - a * b) * ‖y - quadCenter i‖ ^ 2) / 2 := by
            rw [← ha_sq, ← hb_sq, ← hinner]; ring
      _ = a * (‖x - quadCenter i‖ ^ 2 / 2) + b * (‖y - quadCenter i‖ ^ 2 / 2) -
          (1 / 2 : ℝ) * a * b * ‖x - y‖ ^ 2 := by ring
  simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num; ring_nf; exact le_rfl

private lemma isMinOn_compositeObj_quadComp_zero :
    IsMinOn (compositeObj quadComp) Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := fun x _ ↦ by
  simp only [Set.mem_ofPred_eq, compositeObj_apply, quadComp, zero_sub, norm_neg,
    Fin.sum_univ_three, Nat.cast_ofNat]
  have hsum_c : quadCenter 0 + quadCenter 1 + quadCenter 2 = 0 := by
    ext j; fin_cases j <;> simp [quadCenter]
  have h0 := norm_sub_sq_real x (quadCenter 0)
  have h1 := norm_sub_sq_real x (quadCenter 1)
  have h2 := norm_sub_sq_real x (quadCenter 2)
  have hinner : ⟪x, quadCenter 0⟫ + ⟪x, quadCenter 1⟫ + ⟪x, quadCenter 2⟫ = 0 := by
    rw [← inner_add_right, ← inner_add_right, hsum_c, inner_zero_right]
  have h3 : 0 ≤ 3 * ‖x‖ ^ 2 := by positivity
  linarith

/-- Concrete non-vacuity witness for `iag_cyclic_sc_convergence` on `EuclideanSpace ℝ (Fin 2)`
with `N = 3` distinct `1`-smooth quadratic components (`L = 1`, `μ = 1`, `K = 4`). -/
theorem quadratic3Comp_iag_cyclic_witness :
    suboptGap quadComp 0 (iagIterate quadComp (cyclicSchedule 3) (1 / (16 * 1 * 3)) 4) ≤
      6 * 1 * minNormRadius (0 : EuclideanSpace ℝ (Fin 2)) quadCenter ^ 2 *
        (1 - 1 / (64 * 3 * (1 / 1))) ^ 4 := by
  simpa using iag_cyclic_sc_convergence (N := 3) (d := 2) (K := 4)
    (L := 1) (μ := 1) zero_lt_one zero_lt_one (by omega)
    hasLipschitzGrad_quadComp strongConvexOn_compositeObj_quadComp
    isMinOn_compositeObj_quadComp_zero isMinOn_quadComp

/-- Unconditional concrete non-vacuity witness for `sag_sc_high_prob_convergence` on
`Measure.infinitePi` with `quadComp` (`N = 3`, `d = 2`, `L = 1`, `μ = 1`, `δ = 1 / 2`,
`K = 100`, `τ = 99`). -/
theorem quadratic3Comp_sag_iid_witness :
    let u : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let hu_nn : ∀ i, 0 ≤ u i := fun _ ↦ by norm_num
    let hu_sum : ∑ i : Fin 3, u i = 1 := by norm_num [Fin.sum_univ_three, u]
    let P := Measure.infinitePi (fun _ : ℕ ↦ probVecMeasure u hu_nn hu_sum)
    1 - (1 / 2 : ℝ) ≤ P.real {ω : ℕ → Fin 3 | suboptGap quadComp 0
      (sagIterate quadComp ω (1 / (16 * 1 * 99)) 100) ≤
      6 * 1 * minNormRadius (0 : EuclideanSpace ℝ (Fin 2)) quadCenter ^ 2 *
        (1 - 1 / (64 * 99 * (1 / 1))) ^ 100} := by
  intro u hu_nn hu_sum P
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hlog600 : Real.log ((3 : ℝ) * 100 / (1 / 2)) ≤ 10 := by
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < (3 : ℝ) * 100 / (1 / 2))
      (by norm_num : (3 : ℝ) * 100 / (1 / 2) ≤ (2 : ℝ) ^ 10)
    rw [Real.log_pow] at hle; norm_num at hle; linarith
  have hτ : 8 * (3 : ℝ) / 3 * Real.log ((3 : ℝ) * 100 / (1 / 2)) ≤ 99 := by linarith
  have hmeas : ∀ k : ℕ, Measurable (fun ω : ℕ → Fin 3 ↦ ω k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun (fun k (ω : ℕ → Fin 3) ↦ ω k) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hunif : ∀ (k : ℕ) (i : Fin 3), P.real {ω : ℕ → Fin 3 | ω k = i} = 1 / (3 : ℝ) := by
    intro k i
    have hset : {ω : ℕ → Fin 3 | ω k = i} =
        Set.pi ({k} : Finset ℕ) (fun _ ↦ ({i} : Set (Fin 3))) := by ext ω; simp
    have hmeas_eval : P {ω : ℕ → Fin 3 | ω k = i} = ENNReal.ofReal (u i) := by
      rw [hset, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.singleton i,
        Finset.prod_singleton, probVecMeasure_apply_singleton]
    rw [Measure.real, hmeas_eval, ENNReal.toReal_ofReal (hu_nn i)]
  have hmain := sag_sc_high_prob_convergence (N := 3) (d := 2) (K := 100) (τ := 99)
    (L := 1) (μ := 1) (δ := 1 / 2) P zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) hτ (by omega)
    hasLipschitzGrad_quadComp strongConvexOn_compositeObj_quadComp
    isMinOn_compositeObj_quadComp_zero isMinOn_quadComp id hmeas hindep hunif
  norm_num only [Nat.cast_ofNat] at hmain ⊢; exact hmain

private lemma biasedThreeCycleMatrix_sq_eq :
    biasedThreeCycleMatrix ^ 2 =
      Matrix.of fun i j : Fin 3 ↦
        if j = i then (1 / 4 : ℝ) else if j = i + 1 then 1 / 2 else 1 / 4 := by
  rw [sq]; ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, biasedThreeCycleMatrix_apply]

private lemma biasedThreeCycleMatrix_mixingDist_two_le :
    mixingDist biasedThreeCycleMatrix (fun _ : Fin 3 ↦ 1 / 3) 2 ≤ 1 / 4 := by
  refine (mixingDist_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).2 fun u ↦ ?_
  rw [tvDistVec_apply]
  fin_cases u <;> norm_num [Fin.sum_univ_three, biasedThreeCycleMatrix_sq_eq]

private lemma biasedThreeCycleMatrix_stationary_sum (v : Fin 3) :
    ∑ u : Fin 3, (1 / 3 : ℝ) * biasedThreeCycleMatrix u v = 1 / 3 := by
  have hv := congrFun
    ((isStationaryMeasure_iff biasedThreeCycleMatrix (fun _ : Fin 3 ↦ (1 / 3 : ℝ))).mp
      isStationaryMeasure_biasedThreeCycleMatrix) v
  simpa [Matrix.vecMul, dotProduct] using hv

private lemma biasedThreeCycleMatrix_isPrimitive : biasedThreeCycleMatrix.IsPrimitive := by
  refine Matrix.IsPrimitive.mk isStochasticMatrix_biasedThreeCycleMatrix.nonneg ⟨2, by omega, ?_⟩
  intro i j
  rw [biasedThreeCycleMatrix_sq_eq, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma tau_8999_ge_markov_bound :
    88 * ((2 : ℝ) / (1 / 3)) * Real.log ((3 : ℝ) * (9000 : ℕ) / (1 / 2)) ≤ (8999 : ℕ) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hlog54000 : Real.log ((3 : ℝ) * 9000 / (1 / 2)) ≤ 16 := by
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < (3 : ℝ) * 9000 / (1 / 2))
      (by norm_num : (3 : ℝ) * 9000 / (1 / 2) ≤ (2 : ℝ) ^ 16)
    rw [Real.log_pow] at hle; norm_num at hle; linarith
  norm_num only [Nat.cast_ofNat] at hlog54000 ⊢; linarith

/-- Markov chain trajectory law on `ℕ → Fin 3` for the lazy 3-cycle `biasedThreeCycleMatrix`
started from its uniform stationary distribution `π = (1/3, 1/3, 1/3)`. -/
def biasedThreeCycleMarkovLaw : Measure (ℕ → Fin 3) :=
  TauCeti.Probability.markovChainLaw
    (probVecMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (fun _ ↦ by norm_num)
      (by norm_num [Fin.sum_univ_three]))
    (stochasticMatrixKernel biasedThreeCycleMatrix
      isStochasticMatrix_biasedThreeCycleMatrix.nonneg
      isStochasticMatrix_biasedThreeCycleMatrix.row_sum)

/-- Definitional unfolding of `biasedThreeCycleMarkovLaw`. -/
lemma biasedThreeCycleMarkovLaw_def :
    biasedThreeCycleMarkovLaw =
      TauCeti.Probability.markovChainLaw
        (probVecMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (fun _ ↦ by norm_num)
          (by norm_num [Fin.sum_univ_three]))
        (stochasticMatrixKernel biasedThreeCycleMatrix
          isStochasticMatrix_biasedThreeCycleMatrix.nonneg
          isStochasticMatrix_biasedThreeCycleMatrix.row_sum) := rfl

/-- Concrete non-vacuity witness for `saga_sc_markov_high_prob_convergence` on
`EuclideanSpace ℝ (Fin 2)` with `N = 3` distinct `1`-smooth quadratic components driven by the
non-reversible lazy 3-cycle `biasedThreeCycleMatrix` (`t_mix = 2`, `π_min = 1 / 3`, `δ = 1 / 2`). -/
theorem quadratic3Comp_saga_markov_witness (K τ : ℕ)
    (hτ : 88 * ((2 : ℝ) / (1 / 3)) * Real.log ((3 : ℝ) * (K : ℝ) / (1 / 2)) ≤ (τ : ℝ))
    (hτK : τ < K) :
    1 - (1 / 2 : ℝ) ≤ biasedThreeCycleMarkovLaw.real {ω | suboptGap quadComp 0
      (sagaIterate quadComp ω (1 / (16 * 1 * (τ : ℝ))) K) ≤
      6 * 1 * minNormRadius (0 : EuclideanSpace ℝ (Fin 2)) quadCenter ^ 2 *
        (1 - 1 / (64 * (τ : ℝ) * (1 / 1))) ^ K} := by
  have hmain := saga_sc_markov_high_prob_convergence
    (fun _ : Fin 3 ↦ by norm_num : ∀ _i : Fin 3, (0 : ℝ) ≤ 1 / 3)
    (by norm_num [Fin.sum_univ_three] : ∑ _i : Fin 3, (1 / 3 : ℝ) = 1)
    isStochasticMatrix_biasedThreeCycleMatrix.nonneg
    isStochasticMatrix_biasedThreeCycleMatrix.row_sum
    biasedThreeCycleMatrix_stationary_sum
    (by norm_num : (0 : ℝ) < 1 / 3) (fun _ ↦ le_rfl)
    (by omega : 0 < 2) biasedThreeCycleMatrix_mixingDist_two_le zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hτ hτK hasLipschitzGrad_quadComp strongConvexOn_compositeObj_quadComp
    isMinOn_compositeObj_quadComp_zero isMinOn_quadComp
  norm_num only [Nat.cast_ofNat] at hmain ⊢; exact hmain

/-- Unconditional concrete non-vacuity witness for `saga_sc_markov_high_prob_convergence` on
`EuclideanSpace ℝ (Fin 2)` with `quadComp` (`N = 3`, `d = 2`, `L = 1`, `μ = 1`, `δ = 1 / 2`,
`t_mix = 2`, `π_min = 1 / 3`, `K = 9000`, `τ = 8999`). -/
theorem quadratic3Comp_saga_markov_unconditional_witness :
    1 - (1 / 2 : ℝ) ≤ biasedThreeCycleMarkovLaw.real {ω | suboptGap quadComp 0
      (sagaIterate quadComp ω (1 / (16 * 1 * 8999)) 9000) ≤
      6 * 1 * minNormRadius (0 : EuclideanSpace ℝ (Fin 2)) quadCenter ^ 2 *
        (1 - 1 / (64 * 8999 * (1 / 1))) ^ 9000} := by
  have hmain := quadratic3Comp_saga_markov_witness 9000 8999 tau_8999_ge_markov_bound (by omega)
  norm_num only [Nat.cast_ofNat] at hmain ⊢; exact hmain

/-- Unconditional concrete non-vacuity witness for
`saga_sc_markov_high_prob_convergence_of_mixingTime` on `EuclideanSpace ℝ (Fin 2)` with `quadComp`
(`N = 3`, `d = 2`, `L = 1`, `μ = 1`, `δ = 1 / 2`, `biasedThreeCycleMatrix`, `K = 9000`,
`τ = 8999`), proving `biasedThreeCycleMatrix.IsPrimitive` and
`mixingTime biasedThreeCycleMatrix (fun _ ↦ 1 / 3) (1 / 4) ≤ 2`. -/
theorem quadratic3Comp_saga_markov_mixingTime_unconditional_witness :
    1 - (1 / 2 : ℝ) ≤ biasedThreeCycleMarkovLaw.real {ω | suboptGap quadComp 0
      (sagaIterate quadComp ω (1 / (16 * 1 * 8999)) 9000) ≤
      6 * 1 * minNormRadius (0 : EuclideanSpace ℝ (Fin 2)) quadCenter ^ 2 *
        (1 - 1 / (64 * 8999 * (1 / 1))) ^ 9000} := by
  have htmix_le :
      ProbabilityTheory.mixingTime biasedThreeCycleMatrix (fun _ : Fin 3 ↦ 1 / 3) (1 / 4) ≤ 2 :=
    ProbabilityTheory.mixingTime_le biasedThreeCycleMatrix_mixingDist_two_le
  have hlog_nn : 0 ≤ Real.log ((3 : ℝ) * (9000 : ℕ) / (1 / 2)) :=
    (log_NK_div_delta_pos (N := 3) (K := 9000) (by omega) (by norm_num) (by norm_num)).le
  have htmix_real :
      (ProbabilityTheory.mixingTime biasedThreeCycleMatrix (fun _ : Fin 3 ↦ 1 / 3) (1 / 4) : ℝ) ≤
        2 := by
    exact_mod_cast htmix_le
  have hτ : 88 * (((ProbabilityTheory.mixingTime biasedThreeCycleMatrix
      (fun _ : Fin 3 ↦ 1 / 3) (1 / 4) : ℕ) : ℝ) / (1 / 3)) *
      Real.log ((3 : ℝ) * (9000 : ℕ) / (1 / 2)) ≤ (8999 : ℕ) := by
    have hmul : 88 * (((ProbabilityTheory.mixingTime biasedThreeCycleMatrix
        (fun _ : Fin 3 ↦ 1 / 3) (1 / 4) : ℕ) : ℝ) / (1 / 3)) *
        Real.log ((3 : ℝ) * (9000 : ℕ) / (1 / 2)) ≤
        88 * ((2 : ℝ) / (1 / 3)) * Real.log ((3 : ℝ) * (9000 : ℕ) / (1 / 2)) := by
      gcongr
    exact hmul.trans tau_8999_ge_markov_bound
  have hmain := saga_sc_markov_high_prob_convergence_of_mixingTime (N := 3) (d := 2) (K := 9000)
    (τ := 8999) (by omega)
    (fun _ : Fin 3 ↦ by norm_num : ∀ _i : Fin 3, (0 : ℝ) ≤ 1 / 3)
    (by norm_num [Fin.sum_univ_three] : ∑ _i : Fin 3, (1 / 3 : ℝ) = 1)
    isStochasticMatrix_biasedThreeCycleMatrix.nonneg
    isStochasticMatrix_biasedThreeCycleMatrix.row_sum
    biasedThreeCycleMatrix_stationary_sum biasedThreeCycleMatrix_isPrimitive
    (by norm_num : (0 : ℝ) < 1 / 3) (fun _ ↦ le_rfl)
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hτ (by omega) hasLipschitzGrad_quadComp strongConvexOn_compositeObj_quadComp
    isMinOn_compositeObj_quadComp_zero isMinOn_quadComp
  norm_num only [Nat.cast_ofNat] at hmain ⊢; exact hmain

end NonVacuityWitnesses

end Papers.arxiv_2602_05304

end
