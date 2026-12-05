module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Karakas, Osama Hanna, Lin F. Yang,
   Christina Fragouli, "Best-Arm Identification with Noisy Actuation", arXiv:2604.02255 (v1),
   https://arxiv.org/abs/2604.02255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02255.PacketizedSEBounds

/-!
# Packetized Successive Elimination: Main Theorem and Typewriter Bounds

This module proves the main theoretical guarantees of Section 5 of
Merve Karakas, Osama Hanna, Lin F. Yang, and Christina Fragouli,
*"Best-Arm Identification with Noisy Actuation"* (`arXiv:2604.02255v1`):

- `pseScheduleGoodEvent_termination`: on `pseScheduleGoodEvent hK δ B`, the optimal arm `aStar`
  is never eliminated, all suboptimal arms are eliminated by phase `rStar` where
  `4 * β(t_{rStar}) < Δ_min`, and the counted sample complexity is at most `K * t_{rStar}`.
- `pse_delta_correct` (`Theorem \ref{thm:PSE}`, part 1): `pseProtocol` is `δ`-correct over any
  discrete memoryless actuation channel `W` whenever every phase packet code is zero-error.
- `pse_stopTime_bound` (`Theorem \ref{thm:PSE}`, part 2): with probability at least `1 - δ`,
  `pseProtocol` outputs `some aStar` and stops at physical round `N_clean(R) + ∑_{r < R} n r`
  with `R ≤ rStar + 1`.
- `pse_typewriter_five_overhead` and `pse_typewriter_six_overhead` (`Corollary \ref{cor:PSE-C5C6}`):
  explicit per-phase packet overheads `n_r = 6` on $C_5$ and `n_r = 4` on $C_6$.
-/

@[expose] public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2604_02255

/-! ### 1. Main Performance Theorem (`Theorem \ref{thm:PSE}`) -/

section MainTheorem

/-- Deterministic termination consequences on `pseScheduleGoodEvent hK δ B`
(`Theorem \ref{thm:PSE}`): for any bandit `B` with unique best arm `aStar` (`0 < K`, `0 < δ < 1`),
threshold `rStar : ℕ` (with `4 * pseConfRadius K δ (pseCumSamples rStar) < armGap B aStar a` for
every `a ≠ aStar`) such that on `pseScheduleGoodEvent hK δ B`:
1. `aStar` stays in `S_r` for every `r : ℕ`,
2. at `rStar + 1`, `S_{rStar + 1} ⊆ {aStar}`, so the first termination phase `R` satisfies
   `R ≤ rStar + 1`, `(pseCleanScheduleState hK δ ωCln R).2.1.min' _ = aStar`, and
   `(pseCleanScheduleState hK δ ωCln R).1 ≤ K * pseCumSamples rStar`. -/
lemma pseScheduleGoodEvent_termination {K : ℕ} (hK : 0 < K) {B : BanditInstance K}
    {aStar : Fin K} (hbest : IsUniqueBestArm B aStar)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ rStar : ℕ,
      (∀ a : Fin K, a ≠ aStar →
        4 * pseConfRadius K δ (pseCumSamples rStar) < armGap B aStar a) ∧
      ∀ ωCln ∈ pseScheduleGoodEvent hK δ B,
        ∃ R : ℕ,
          R ≤ rStar + 1 ∧
          (pseCleanScheduleState hK δ ωCln R).2.1.card ≤ 1 ∧
          (∀ r < R, 1 < (pseCleanScheduleState hK δ ωCln r).2.1.card) ∧
          (pseCleanScheduleState hK δ ωCln R).2.1.min'
            (pseCleanScheduleState_nonempty hK δ ωCln R) = aStar ∧
          (pseCleanScheduleState hK δ ωCln R).1 ≤ K * pseCumSamples rStar := by
  classical
  have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hex_rStar : ∃ rStar : ℕ,
      ∀ a : Fin K, a ≠ aStar →
        4 * pseConfRadius K δ (pseCumSamples rStar) < armGap B aStar a := by
    by_cases hother : (Finset.univ.erase aStar).Nonempty
    · let Δmin : ℝ := (Finset.univ.erase aStar).inf' hother (fun a ↦ armGap B aStar a)
      have hΔ_pos : 0 < Δmin := by
        rw [Finset.lt_inf'_iff]
        intro a ha
        have hne_a : a ≠ aStar := (Finset.mem_erase.mp ha).1
        exact sub_pos.mpr (hbest a hne_a)
      let A : ℝ := 8 * (K : ℝ) / δ
      have hA_pos : 0 < A := by positivity
      obtain ⟨rStar, hrStar⟩ := exists_nat_gt ((128 * A / Δmin ^ 2) ^ 2)
      refine ⟨rStar, fun a ha ↦ ?_⟩
      have hΔ_le : Δmin ≤ armGap B aStar a :=
        Finset.inf'_le (fun b ↦ armGap B aStar b) (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
      set T := pseCumSamples rStar
      have hT1 : 1 ≤ T := one_le_pseCumSamples rStar
      have hTr : (rStar : ℝ) ≤ (T : ℝ) := by
        have h1 : rStar ≤ T := (Nat.le_succ rStar).trans (succ_le_pseCumSamples rStar)
        exact_mod_cast h1
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
      have hsqrtT_gt : 128 * A / Δmin ^ 2 < Real.sqrt (T : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 128 * A / Δmin ^ 2)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le hrStar hTr)
      have hlog_bound : Real.log (A * (T : ℝ) ^ 2) ≤ 4 * A * Real.sqrt (T : ℝ) := by
        have hu_pos : 0 < A * Real.sqrt (T : ℝ) := mul_pos hA_pos hsqrtT_pos
        have h1 := Real.log_le_sub_one_of_pos hu_pos
        have hpow : (A * Real.sqrt (T : ℝ)) ^ 4 = A ^ 4 * (T : ℝ) ^ 2 := by
          calc (A * Real.sqrt (T : ℝ)) ^ 4
              = A ^ 4 * ((Real.sqrt (T : ℝ)) ^ 2) ^ 2 := by ring
            _ = A ^ 4 * (T : ℝ) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        have hA_ge : 1 ≤ A := by
          dsimp only [A]
          rw [le_div_iff₀ hδ₀]
          nlinarith
        have hle4 : A * (T : ℝ) ^ 2 ≤ (A * Real.sqrt (T : ℝ)) ^ 4 := by
          rw [hpow]
          have hA2 : A ≤ A ^ 2 := by nlinarith
          have hA4_eq : A ^ 4 = A ^ 2 * A ^ 2 := by ring
          have : A ≤ A ^ 4 := by
            rw [hA4_eq]
            nlinarith [sq_nonneg A]
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        have hlog_le := Real.log_le_log (by positivity) hle4
        rw [Real.log_pow] at hlog_le
        push_cast at hlog_le
        linarith
      have harg_eq : 8 * (K : ℝ) * (T : ℝ) ^ 2 / δ = A * (T : ℝ) ^ 2 := by
        dsimp only [A]; ring
      have hbeta_sq : (pseConfRadius K δ T) ^ 2 ≤ 8 * A / Real.sqrt (T : ℝ) := by
        have hmul := mul_sq_pseConfRadius_eq hK hδ₀ hδ₁ hT1
        rw [harg_eq] at hmul
        have hT_eq : (T : ℝ) = Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
          (Real.mul_self_sqrt hT_pos.le).symm
        have h1 : (T : ℝ) * (pseConfRadius K δ T) ^ 2 ≤ (T : ℝ) * (8 * A / Real.sqrt (T : ℝ)) := by
          calc (T : ℝ) * (pseConfRadius K δ T) ^ 2
              = 2 * Real.log (A * (T : ℝ) ^ 2) := hmul
            _ ≤ 2 * (4 * A * Real.sqrt (T : ℝ)) := by linarith
            _ = (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) * (8 * A / Real.sqrt (T : ℝ)) := by
                field_simp [hsqrtT_pos.ne']; ring
            _ = (T : ℝ) * (8 * A / Real.sqrt (T : ℝ)) := by rw [← hT_eq]
        exact le_of_mul_le_mul_left h1 hT_pos
      have h16_lt : 16 * (pseConfRadius K δ T) ^ 2 < Δmin ^ 2 := by
        have h2 : 8 * A / Real.sqrt (T : ℝ) < Δmin ^ 2 / 16 := by
          rw [div_lt_div_iff₀ hsqrtT_pos (by norm_num : (0 : ℝ) < 16)]
          rw [div_lt_iff₀ (sq_pos_of_pos hΔ_pos)] at hsqrtT_gt
          nlinarith
        linarith
      have hlhs_nonneg : 0 ≤ 4 * pseConfRadius K δ T :=
        mul_nonneg (by norm_num) (pseConfRadius_nonneg K δ T)
      have hlt_min : 4 * pseConfRadius K δ T < Δmin := by nlinarith
      exact hlt_min.trans_le hΔ_le
    · refine ⟨0, fun a ha ↦ ?_⟩
      exact absurd ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩ hother
  obtain ⟨rStar, hrStar⟩ := hex_rStar
  refine ⟨rStar, hrStar, fun ωCln hgood ↦ ?_⟩
  have haStar_in : ∀ r : ℕ, aStar ∈ (pseCleanScheduleState hK δ ωCln r).2.1 := by
    intro r
    induction r with
    | zero => exact Finset.mem_univ aStar
    | succ r ihr =>
      have hne_r := pseCleanScheduleState_nonempty hK δ ωCln r
      have hconc : ∀ a ∈ (pseCleanScheduleState hK δ ωCln r).2.1,
          |(if pseCumSamples r = 0 then 0 else
              (pseCleanScheduleState hK δ ωCln (r + 1)).2.2 a / (pseCumSamples r : ℝ)) -
            armMean B a| ≤ pseConfRadius K δ (pseCumSamples r) :=
        fun a ha ↦ hgood r a ha
      have hsound := (pseEliminate_sound hne_r hconc ihr
        (fun b _ ↦ by
          rcases eq_or_ne b aStar with rfl | hb
          · exact le_rfl
          · exact (hbest b hb).le)).1
      rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def]
      simp only [hne_r, ↓reduceDIte]
      convert hsound
      rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def]
      simp only [hne_r, ↓reduceDIte]
  have hsub_rStar1 : (pseCleanScheduleState hK δ ωCln (rStar + 1)).2.1 ⊆ {aStar} := by
    intro a ha_succ
    rw [Finset.mem_singleton]
    by_contra ha_ne
    have hne_rStar := pseCleanScheduleState_nonempty hK δ ωCln rStar
    have ha_in_rStar : a ∈ (pseCleanScheduleState hK δ ωCln rStar).2.1 :=
      pseCleanScheduleState_subset_succ hK δ ωCln rStar ha_succ
    have hconc : ∀ b ∈ (pseCleanScheduleState hK δ ωCln rStar).2.1,
        |(if pseCumSamples rStar = 0 then 0 else
            (pseCleanScheduleState hK δ ωCln (rStar + 1)).2.2 b /
              (pseCumSamples rStar : ℝ)) -
          armMean B b| ≤ pseConfRadius K δ (pseCumSamples rStar) :=
      fun b hb ↦ hgood rStar b hb
    have helim := (pseEliminate_sound hne_rStar hconc (haStar_in rStar)
      (fun b _ ↦ by
        rcases eq_or_ne b aStar with rfl | hb
        · exact le_rfl
        · exact (hbest b hb).le)).2 a ha_in_rStar (hrStar a ha_ne)
    rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def] at ha_succ
    simp only [hne_rStar, ↓reduceDIte] at ha_succ
    apply helim
    convert ha_succ
    rw [pseCleanScheduleState_succ, pseCleanPhaseStep_def]
    simp only [hne_rStar, ↓reduceDIte]
  have hwit : (pseCleanScheduleState hK δ ωCln (rStar + 1)).2.1.card ≤ 1 := by
    calc (pseCleanScheduleState hK δ ωCln (rStar + 1)).2.1.card
        ≤ ({aStar} : Finset (Fin K)).card := Finset.card_le_card hsub_rStar1
      _ = 1 := Finset.card_singleton aStar
  have hex_term : ∃ r : ℕ, (pseCleanScheduleState hK δ ωCln r).2.1.card ≤ 1 :=
    ⟨rStar + 1, hwit⟩
  let R := Nat.find hex_term
  have hR_le : R ≤ rStar + 1 := Nat.find_le hwit
  have hR_card : (pseCleanScheduleState hK δ ωCln R).2.1.card ≤ 1 := Nat.find_spec hex_term
  have hR_min : ∀ r < R, 1 < (pseCleanScheduleState hK δ ωCln r).2.1.card := by
    intro r hr
    exact not_le.mp (Nat.find_min hex_term hr)
  have hS_R_eq : (pseCleanScheduleState hK δ ωCln R).2.1 = {aStar} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨haStar_in R, fun b hb ↦ by
      have hcard1 : (pseCleanScheduleState hK δ ωCln R).2.1.card = 1 :=
        le_antisymm hR_card (Finset.card_pos.mpr (pseCleanScheduleState_nonempty hK δ ωCln R))
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      have ha_x : aStar = x := Finset.mem_singleton.mp (hx ▸ haStar_in R)
      have hb_x : b = x := Finset.mem_singleton.mp (hx ▸ hb)
      exact hb_x.trans ha_x.symm⟩
  have hmin_eq :
      (pseCleanScheduleState hK δ ωCln R).2.1.min'
        (pseCleanScheduleState_nonempty hK δ ωCln R) = aStar := by
    have hmem : (pseCleanScheduleState hK δ ωCln R).2.1.min'
        (pseCleanScheduleState_nonempty hK δ ωCln R) ∈ ({aStar} : Finset (Fin K)) :=
      hS_R_eq ▸ Finset.min'_mem _ _
    exact Finset.mem_singleton.mp hmem
  have hcnt_le : (pseCleanScheduleState hK δ ωCln R).1 ≤ K * pseCumSamples rStar := by
    rcases R with _ | R'
    · simp [pseCleanScheduleState_zero]
    · have hR'_le : R' ≤ rStar := by omega
      have h1 := pseCleanScheduleState_counted_succ_le hK δ ωCln R'
      have hcum_mono : pseCumSamples R' ≤ pseCumSamples rStar := by
        rw [pseCumSamples_def, pseCumSamples_def]
        exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
      exact h1.trans (Nat.mul_le_mul_left K hcum_mono)
  exact ⟨R, hR_le, hR_card, hR_min, hmin_eq, hcnt_le⟩

/-- Combined actuation good event: all channel outputs lie in `outputSupport` and the coupled
counted reward sequence satisfies `pseScheduleGoodEvent`. -/
private lemma prob_pseActuationGood_ge {K : ℕ} (hK : 0 < K)
    (W : DiscreteChannel (Fin K) (Fin K)) {B : BanditInstance K}
    (hB : IsProbBandit B) (hSub : IsSubgaussianBandit B 1)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (n : ℕ → ℕ) (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K)) :
    1 - δ ≤ (actuationMeasure W B).real
      ({ω : ActuationOmega K | InOutputSupportOmega W ω} ∩
        (pseRawCleanOmega hK δ n code) ⁻¹' (pseScheduleGoodEvent hK δ B)) := by
  have : ∀ b : Fin K, IsProbabilityMeasure (B.rewardMeasure b) := hB
  have : IsProbabilityMeasure (stepMeasure W B) := isProbabilityMeasure_stepMeasure W hB
  have : IsProbabilityMeasure (actuationMeasure W B) :=
    isProbabilityMeasure_actuationMeasure W hB
  have : IsProbabilityMeasure (cleanMeasure B) := isProbabilityMeasure_cleanMeasure hB
  let goodAct : Set (ActuationOmega K) :=
    {ω : ActuationOmega K | InOutputSupportOmega W ω} ∩
      (pseRawCleanOmega hK δ n code) ⁻¹' (pseScheduleGoodEvent hK δ B)
  have hmeas_raw : Measurable (pseRawCleanOmega hK δ n code) := by
    have hmp := measurePreserving_subseq_infinitePi (stepMeasure W B)
      (fun k ω ↦ pseCountedSlot hK δ n code ω k)
      (fun ω ↦ pseCountedSlot_strictMono hK δ n code ω)
      (fun k m ↦ pseCountedSlot_dependsOnlyOnPrefix hK δ n code k m)
    have hmeas_snd : Measurable (fun ω' : ActuationOmega K ↦ fun s ↦ (ω' s).2) :=
      Measurable.of_eval fun s ↦ measurable_snd.comp (measurable_pi_apply s)
    exact hmeas_snd.comp hmp.measurable
  have hpre_prob :
      (actuationMeasure W B).real
        ((pseRawCleanOmega hK δ n code) ⁻¹' (pseScheduleGoodEvent hK δ B)) =
      (cleanMeasure B).real (pseScheduleGoodEvent hK δ B) := by
    rw [← map_pseRawCleanOmega hK δ n code W hB]
    simp only [measureReal_def]
    rw [Measure.map_apply hmeas_raw (measurableSet_pseScheduleGoodEvent hK δ B)]
  have hdiff_sub :
      ((pseRawCleanOmega hK δ n code) ⁻¹' (pseScheduleGoodEvent hK δ B)) \ goodAct ⊆
      {ω : ActuationOmega K | InOutputSupportOmega W ω}ᶜ := by
    intro ω ⟨hpre, hnot⟩ hsupp
    exact hnot ⟨hsupp, hpre⟩
  have hdiff_null :
      (actuationMeasure W B)
        (((pseRawCleanOmega hK δ n code) ⁻¹' (pseScheduleGoodEvent hK δ B)) \ goodAct) = 0 :=
    measure_mono_null hdiff_sub (ae_iff.mp (ae_inOutputSupportOmega W hB))
  have heq_prob :
      (actuationMeasure W B).real goodAct =
      (actuationMeasure W B).real
        ((pseRawCleanOmega hK δ n code) ⁻¹' (pseScheduleGoodEvent hK δ B)) := by
    simp only [measureReal_def]
    congr 1
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    set S0 := (pseRawCleanOmega hK δ n code) ⁻¹' (pseScheduleGoodEvent hK δ B)
    calc (actuationMeasure W B) S0
        ≤ (actuationMeasure W B) (goodAct ∪ (S0 \ goodAct)) :=
          measure_mono (fun x hx ↦ by
            by_cases h : x ∈ goodAct
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩)
      _ ≤ (actuationMeasure W B) goodAct + (actuationMeasure W B) (S0 \ goodAct) :=
          measure_union_le _ _
      _ = (actuationMeasure W B) goodAct := by rw [hdiff_null, add_zero]
  rw [heq_prob, hpre_prob]
  exact prob_pseScheduleGoodEvent_ge hK hB hSub hδ₀ hδ₁

/-- `pseProtocol K hK δ n code` satisfies `IsMeasurableProtocol`. -/
lemma isMeasurableProtocol_pseProtocol {K : ℕ} (hK : 0 < K) (δ : ℝ) (n : ℕ → ℕ)
    (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K)) :
    IsMeasurableProtocol (pseProtocol K hK δ n code) := by
  classical
  have : MeasurableSingletonClass (Fin K ⊕ Fin K) :=
    ⟨fun x ↦ by
      cases x with
      | inl a =>
        refine ⟨?_, ?_⟩
        · have h1 : Sum.inl ⁻¹' ({Sum.inl a} : Set (Fin K ⊕ Fin K)) = {a} := by ext y; simp
          change MeasurableSet (Sum.inl ⁻¹' ({Sum.inl a} : Set (Fin K ⊕ Fin K)))
          rw [h1]; exact measurableSet_singleton a
        · have h2 : Sum.inr ⁻¹' ({Sum.inl a} : Set (Fin K ⊕ Fin K)) = ∅ := by ext y; simp
          change MeasurableSet (Sum.inr ⁻¹' ({Sum.inl a} : Set (Fin K ⊕ Fin K)))
          rw [h2]; exact MeasurableSet.empty
      | inr b =>
        refine ⟨?_, ?_⟩
        · have h1 : Sum.inl ⁻¹' ({Sum.inr b} : Set (Fin K ⊕ Fin K)) = ∅ := by ext y; simp
          change MeasurableSet (Sum.inl ⁻¹' ({Sum.inr b} : Set (Fin K ⊕ Fin K)))
          rw [h1]; exact MeasurableSet.empty
        · have h2 : Sum.inr ⁻¹' ({Sum.inr b} : Set (Fin K ⊕ Fin K)) = {b} := by ext y; simp
          change MeasurableSet (Sum.inr ⁻¹' ({Sum.inr b} : Set (Fin K ⊕ Fin K)))
          rw [h2]; exact measurableSet_singleton b⟩
  let mFinset : MeasurableSpace (Finset (Fin K)) :=
    MeasurableSpace.generateFrom (Set.range Set.singleton)
  have hsingS0 : ∀ S0 : Finset (Fin K), @MeasurableSet (Finset (Fin K)) mFinset {S0} :=
    fun S0 ↦ MeasurableSpace.measurableSet_generateFrom ⟨S0, rfl⟩
  intro t
  have hrec : ∀ (fuel r phaseStart : ℕ) (S : Finset (Fin K))
      (cumSum : (Fin t → Fin K × ℝ) → Fin K → ℝ),
      (∀ a : Fin K, Measurable (fun h ↦ cumSum h a)) →
      Measurable (fun h : Fin t → Fin K × ℝ ↦
        pseLearnerStateReplay hK δ n code fuel r phaseStart S (cumSum h) t h) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _; exact measurable_const
    | succ fuel' ih =>
      intro r phaseStart S cumSum hcum
      simp only [pseLearnerStateReplay_succ]
      by_cases hS : S.Nonempty
      · simp only [hS, ↓reduceDIte]
        by_cases hcard : 1 < S.card
        · simp only [hcard, ↓reduceDIte]
          by_cases hge : phaseStart ≤ t
          · simp only [hge, ↓reduceDIte]
            by_cases hoff : t < phaseStart + n r
            · simp only [hoff, ↓reduceDIte]
              exact measurable_const
            · simp only [hoff, ↓reduceDIte]
              by_cases hlt : t < phaseStart + n r + pseExecLen S r
              · simp only [hlt, ↓reduceDIte]
                exact measurable_const
              · simp only [hlt, ↓reduceDIte]
                refine measurable_of_countable_fibers fun out ↦ ?_
                let execStart := phaseStart + n r
                let L := pseExecLen S r
                let newCumSum : (Fin t → Fin K × ℝ) → Fin K → ℝ := fun h a ↦
                  cumSum h a + ∑ j ∈ Finset.range L,
                    if hs : execStart + j < t then
                      if psePlanArm hK S j = a then (h ⟨execStart + j, hs⟩).2 else 0
                    else 0
                have hnewCum : ∀ a : Fin K, Measurable (fun h ↦ newCumSum h a) := by
                  intro a
                  refine (hcum a).add (Finset.measurable_sum _ fun j _ ↦ ?_)
                  split_ifs with hs hplan
                  · exact measurable_snd.comp
                      (measurable_pi_apply (⟨execStart + j, hs⟩ : Fin t))
                  · exact measurable_const
                  · exact measurable_const
                let tEnd := pseCumSamples r
                let newMean : (Fin t → Fin K × ℝ) → Fin K → ℝ := fun h a ↦
                  if tEnd = 0 then 0 else newCumSum h a / (tEnd : ℝ)
                have hnewMean : Measurable newMean := by
                  refine Measurable.of_eval fun a ↦ ?_
                  dsimp only [newMean]
                  split_ifs
                  · exact measurable_const
                  · exact (hnewCum a).div_const _
                let SNext : (Fin t → Fin K × ℝ) → Finset (Fin K) :=
                  fun h ↦ pseEliminate K δ r S hS (newMean h)
                have hSNext : @Measurable (Fin t → Fin K × ℝ) (Finset (Fin K)) _ mFinset SNext :=
                  (measurable_pseEliminate K δ r S hS).comp hnewMean
                have hpre : (fun h : Fin t → Fin K × ℝ ↦
                      pseLearnerStateReplay hK δ n code fuel' (r + 1) (execStart + L)
                        (SNext h) (newCumSum h) t h) ⁻¹' {out} =
                    ⋃ S0 : Finset (Fin K), (SNext ⁻¹' {S0}) ∩
                      ((fun h ↦ pseLearnerStateReplay hK δ n code fuel' (r + 1) (execStart + L)
                        S0 (newCumSum h) t h) ⁻¹' {out}) := by
                  ext h
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
                    Set.mem_inter_iff]
                  constructor
                  · intro h1; exact ⟨SNext h, rfl, h1⟩
                  · rintro ⟨S0, rfl, h1⟩; exact h1
                rw [hpre]
                exact MeasurableSet.iUnion fun S0 ↦
                  (hSNext (hsingS0 S0)).inter
                    (ih (r + 1) (execStart + L) S0 newCumSum hnewCum
                      (measurableSet_singleton out))
          · simp only [hge, ↓reduceDIte]
            exact measurable_const
        · simp only [hcard, ↓reduceDIte]
          exact measurable_const
      · simp only [hS, ↓reduceDIte]
        exact measurable_const
  exact (hrec (t + 1) 0 0 Finset.univ (fun _ _ ↦ 0) (fun _ ↦ measurable_const)).comp
    measurable_snd

/-- `δ`-correctness of Packetized Successive Elimination (`Theorem \ref{thm:PSE}`, part 1):
for any `1`-sub-Gaussian bandit `B` with unique best arm `aStar` (`0 < K`, `0 < δ < 1`) and any
sequence `(code r)` of zero-error plan packet codes over `W`, `pseProtocol K hK δ n code` is
`δ`-correct (`IsDeltaCorrectActuation`). -/
theorem pse_delta_correct {K : ℕ} (hK : 0 < K)
    (W : DiscreteChannel (Fin K) (Fin K)) {B : BanditInstance K}
    (hB : IsProbBandit B) (hSub : IsSubgaussianBandit B 1)
    {aStar : Fin K} (hbest : IsUniqueBestArm B aStar)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (n : ℕ → ℕ) (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (hcode : ∀ r : ℕ, IsZeroErrorCode W (code r)) :
    IsDeltaCorrectActuation W B (Measure.dirac ()) δ
      (pseProtocol K hK δ n code) aStar := by
  have : ∀ b : Fin K, IsProbabilityMeasure (B.rewardMeasure b) := hB
  have : IsProbabilityMeasure (stepMeasure W B) := isProbabilityMeasure_stepMeasure W hB
  have : IsProbabilityMeasure (actuationMeasure W B) :=
    isProbabilityMeasure_actuationMeasure W hB
  obtain ⟨_, _, hterm⟩ := pseScheduleGoodEvent_termination hK hbest hδ₀ hδ₁
  have hsub_est :
      ({ω : ActuationOmega K | InOutputSupportOmega W ω} ∩
        (pseRawCleanOmega hK δ n code) ⁻¹' (pseScheduleGoodEvent hK δ B)) ⊆
      {ω : ActuationOmega K |
        actuationEstimate (pseProtocol K hK δ n code) () ω = some aStar} := by
    intro ω ⟨hsupp, hgood⟩
    obtain ⟨R, _, hR_card, hR_min, hmin_eq, _⟩ := hterm _ hgood
    have hcoup := pse_pathwise_coupling hK δ n code W hcode hsupp hR_card hR_min
    simp only [Set.mem_ofPred_eq, hcoup.2, hmin_eq]
  have hreal_ge : 1 - δ ≤ (actuationMeasure W B).real
      {ω : ActuationOmega K |
        actuationEstimate (pseProtocol K hK δ n code) () ω = some aStar} :=
    (prob_pseActuationGood_ge hK W hB hSub hδ₀ hδ₁ n code).trans
      (measureReal_mono hsub_est)
  rw [isDeltaCorrectActuation_def, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left
      (measurableSet_actuationEstimate_eq_some
        (isMeasurableProtocol_pseProtocol hK δ n code) aStar)]
  have hpre_eq : Prod.mk () ⁻¹'
      {p : Unit × ActuationOmega K |
        actuationEstimate (pseProtocol K hK δ n code) p.1 p.2 = some aStar} =
      {ω : ActuationOmega K |
        actuationEstimate (pseProtocol K hK δ n code) () ω = some aStar} := rfl
  rw [hpre_eq]
  calc ENNReal.ofReal (1 - δ)
      ≤ ENNReal.ofReal ((actuationMeasure W B).real
          {ω : ActuationOmega K |
            actuationEstimate (pseProtocol K hK δ n code) () ω = some aStar}) :=
        ENNReal.ofReal_le_ofReal hreal_ge
    _ = (actuationMeasure W B)
          {ω : ActuationOmega K |
            actuationEstimate (pseProtocol K hK δ n code) () ω = some aStar} :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Physical sample complexity bound of Packetized Successive Elimination (`Theorem \ref{thm:PSE}`,
part 2): for any `1`-sub-Gaussian bandit `B` with unique best arm `aStar` (`0 < K`, `0 < δ < 1`)
and any sequence `(code r)` of zero-error plan packet codes over `W`, there exists a phase
threshold `rStar` (`4 * β(t_{rStar}) < Δ_a` for every `a ≠ aStar`) such that with probability at
least `1 - δ`, `pseProtocol` outputs `some aStar` and stops at physical round
`N_clean(R) + ∑_{r < R} n r` with `R ≤ rStar + 1`, bounded above by
`K * pseCumSamples rStar + ∑_{r < rStar + 1} n r`. -/
theorem pse_stopTime_bound {K : ℕ} (hK : 0 < K)
    (W : DiscreteChannel (Fin K) (Fin K)) {B : BanditInstance K}
    (hB : IsProbBandit B) (hSub : IsSubgaussianBandit B 1)
    {aStar : Fin K} (hbest : IsUniqueBestArm B aStar)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (n : ℕ → ℕ) (code : ∀ r : ℕ, BlockCode (Fin K) (Fin K) (n r) (PSEPlanSet K))
    (hcode : ∀ r : ℕ, IsZeroErrorCode W (code r)) :
    ∃ rStar : ℕ,
      (∀ a : Fin K, a ≠ aStar →
        4 * pseConfRadius K δ (pseCumSamples rStar) < armGap B aStar a) ∧
      1 - δ ≤ (actuationMeasure W B).real
        {ω : ActuationOmega K |
          let ωCln := pseRawCleanOmega hK δ n code ω
          ∃ R : ℕ,
            R ≤ rStar + 1 ∧
            actuationEstimate (pseProtocol K hK δ n code) () ω = some aStar ∧
            actuationStopTime (pseProtocol K hK δ n code) () ω =
              (((pseCleanScheduleState hK δ ωCln R).1 +
                ∑ r ∈ Finset.range R, n r : ℕ) : ℕ∞) ∧
            actuationStopTime (pseProtocol K hK δ n code) () ω ≤
              ((K * pseCumSamples rStar + ∑ r ∈ Finset.range (rStar + 1), n r : ℕ) : ℕ∞)} := by
  have : ∀ b : Fin K, IsProbabilityMeasure (B.rewardMeasure b) := hB
  have : IsProbabilityMeasure (stepMeasure W B) := isProbabilityMeasure_stepMeasure W hB
  have : IsProbabilityMeasure (actuationMeasure W B) :=
    isProbabilityMeasure_actuationMeasure W hB
  obtain ⟨rStar, hrStar, hterm⟩ := pseScheduleGoodEvent_termination hK hbest hδ₀ hδ₁
  refine ⟨rStar, hrStar, ?_⟩
  have hsub_bound :
      ({ω : ActuationOmega K | InOutputSupportOmega W ω} ∩
        (pseRawCleanOmega hK δ n code) ⁻¹' (pseScheduleGoodEvent hK δ B)) ⊆
      {ω : ActuationOmega K |
        let ωCln := pseRawCleanOmega hK δ n code ω
        ∃ R : ℕ,
          R ≤ rStar + 1 ∧
          actuationEstimate (pseProtocol K hK δ n code) () ω = some aStar ∧
          actuationStopTime (pseProtocol K hK δ n code) () ω =
            (((pseCleanScheduleState hK δ ωCln R).1 +
              ∑ r ∈ Finset.range R, n r : ℕ) : ℕ∞) ∧
          actuationStopTime (pseProtocol K hK δ n code) () ω ≤
            ((K * pseCumSamples rStar + ∑ r ∈ Finset.range (rStar + 1), n r : ℕ) : ℕ∞)} := by
    intro ω ⟨hsupp, hgood⟩
    obtain ⟨R, hR_le, hR_card, hR_min, hmin_eq, hcnt_le⟩ := hterm _ hgood
    have hcoup := pse_pathwise_coupling hK δ n code W hcode hsupp hR_card hR_min
    have hsum_le : ∑ r ∈ Finset.range R, n r ≤ ∑ r ∈ Finset.range (rStar + 1), n r :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hR_le)
    refine ⟨R, hR_le, ?_, hcoup.1, ?_⟩
    · rw [hcoup.2, hmin_eq]
    · rw [hcoup.1]
      exact Nat.cast_le.mpr (Nat.add_le_add hcnt_le hsum_le)
  exact (prob_pseActuationGood_ge hK W hB hSub hδ₀ hδ₁ n code).trans
    (measureReal_mono hsub_bound)

end MainTheorem

/-! ### 2. Typewriter Cycle Corollaries (`Corollary \ref{cor:PSE-C5C6}`) -/

section TypewriterCorollaries

/-- Length-`6` zero-error plan packet code for `PSEPlanSet 5` over the $C_5$ typewriter channel
(`Corollary \ref{cor:PSE-C5C6}(i)`). -/
noncomputable def pseCycleFiveCode : BlockCode (Fin 5) (Fin 5) 6 (PSEPlanSet 5) :=
  let e5 : PSEPlanSet 5 ≃ Fin (2 ^ 5 - 1) :=
    (Fintype.equivFin (PSEPlanSet 5)).trans (finCongr (card_psePlanSet 5))
  let base := cycleFivePlanPacketCode (by omega : 1 ≤ 2 ^ 5 - 1) le_rfl
  { enc := fun P ↦ base.enc (e5 P)
    dec := fun y ↦ e5.symm (base.dec y) }

/-- `pseCycleFiveCode` is zero-error over `typewriterChannel 5 ε` for every `ε ∈ (0, 1)`. -/
theorem isZeroErrorCode_pseCycleFiveCode {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    IsZeroErrorCode (typewriterChannel 5 ε hε₀.le hε₁.le) pseCycleFiveCode := by
  intro P y hy
  let e5 : PSEPlanSet 5 ≃ Fin (2 ^ 5 - 1) :=
    (Fintype.equivFin (PSEPlanSet 5)).trans (finCongr (card_psePlanSet 5))
  change e5.symm ((cycleFivePlanPacketCode (by omega : 1 ≤ 2 ^ 5 - 1) le_rfl).dec y) = P
  rw [isZeroErrorCode_cycleFivePlanPacketCode hε₀ hε₁ (by omega : 1 ≤ 2 ^ 5 - 1) le_rfl
    (e5 P) y hy, e5.symm_apply_apply]

/-- Typewriter $C_5$ PSE corollary (`Corollary \ref{cor:PSE-C5C6}(i)`):
with `pseCycleFiveCode` (`n_r = 6`), PSE is `δ`-correct over `typewriterChannel 5 ε` and,
with probability at least `1 - δ`, terminates within `N_clean(R) + 6 * R` physical rounds
(`R ≤ rStar + 1`). -/
theorem pse_typewriter_five_overhead {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {B : BanditInstance 5} (hB : IsProbBandit B) (hSub : IsSubgaussianBandit B 1)
    {aStar : Fin 5} (hbest : IsUniqueBestArm B aStar)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let W := typewriterChannel 5 ε hε₀.le hε₁.le
    let n : ℕ → ℕ := fun _ ↦ 6
    let code : ∀ _ : ℕ, BlockCode (Fin 5) (Fin 5) 6 (PSEPlanSet 5) := fun _ ↦ pseCycleFiveCode
    let proto := pseProtocol 5 (by omega) δ n code
    IsDeltaCorrectActuation W B (Measure.dirac ()) δ proto aStar ∧
    ∃ rStar : ℕ,
      (∀ a : Fin 5, a ≠ aStar →
        4 * pseConfRadius 5 δ (pseCumSamples rStar) < armGap B aStar a) ∧
      1 - δ ≤ (actuationMeasure W B).real
        {ω : ActuationOmega 5 |
          let ωCln := pseRawCleanOmega (by omega) δ n code ω
          ∃ R : ℕ,
            R ≤ rStar + 1 ∧
            actuationEstimate proto () ω = some aStar ∧
            actuationStopTime proto () ω =
              (((pseCleanScheduleState (by omega) δ ωCln R).1 + 6 * R : ℕ) : ℕ∞) ∧
            actuationStopTime proto () ω ≤
              ((5 * pseCumSamples rStar + 6 * (rStar + 1) : ℕ) : ℕ∞)} := by
  intro W n code proto
  have hcode : ∀ r : ℕ, IsZeroErrorCode W (code r) :=
    fun _ ↦ isZeroErrorCode_pseCycleFiveCode hε₀ hε₁
  refine ⟨pse_delta_correct (by omega) W hB hSub hbest hδ₀ hδ₁ n code hcode, ?_⟩
  obtain ⟨rStar, hrStar, hprob⟩ :=
    pse_stopTime_bound (by omega) W hB hSub hbest hδ₀ hδ₁ n code hcode
  refine ⟨rStar, hrStar, ?_⟩
  have hset_eq :
      {ω : ActuationOmega 5 |
        let ωCln := pseRawCleanOmega (by omega) δ n code ω
        ∃ R : ℕ,
          R ≤ rStar + 1 ∧
          actuationEstimate proto () ω = some aStar ∧
          actuationStopTime proto () ω =
            (((pseCleanScheduleState (by omega) δ ωCln R).1 +
              ∑ r ∈ Finset.range R, n r : ℕ) : ℕ∞) ∧
          actuationStopTime proto () ω ≤
            ((5 * pseCumSamples rStar + ∑ r ∈ Finset.range (rStar + 1), n r : ℕ) : ℕ∞)} =
      {ω : ActuationOmega 5 |
        let ωCln := pseRawCleanOmega (by omega) δ n code ω
        ∃ R : ℕ,
          R ≤ rStar + 1 ∧
          actuationEstimate proto () ω = some aStar ∧
          actuationStopTime proto () ω =
            (((pseCleanScheduleState (by omega) δ ωCln R).1 + 6 * R : ℕ) : ℕ∞) ∧
          actuationStopTime proto () ω ≤
            ((5 * pseCumSamples rStar + 6 * (rStar + 1) : ℕ) : ℕ∞)} := by
    ext ω
    simp only [n, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm _ 6]
  rwa [← hset_eq]

/-- Length-`4` zero-error plan packet code for `PSEPlanSet 6` over the $C_6$ typewriter channel
(`Corollary \ref{cor:PSE-C5C6}(ii)`). -/
noncomputable def pseCycleSixCode {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    BlockCode (Fin 6) (Fin 6) 4 (PSEPlanSet 6) :=
  let e6 : PSEPlanSet 6 ≃ Fin (2 ^ 6 - 1) :=
    (Fintype.equivFin (PSEPlanSet 6)).trans (finCongr (card_psePlanSet 6))
  let base := cycleSixPlanPacketCode hε₀ hε₁ 0 (by omega : 1 ≤ 2 ^ 6 - 1) le_rfl
  { enc := fun P ↦ base.enc (e6 P)
    dec := fun y ↦ e6.symm (base.dec y) }

/-- `pseCycleSixCode` is zero-error over `typewriterChannel 6 ε` for every `ε ∈ (0, 1)`. -/
theorem isZeroErrorCode_pseCycleSixCode {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    IsZeroErrorCode (typewriterChannel 6 ε hε₀.le hε₁.le) (pseCycleSixCode hε₀ hε₁) := by
  intro P y hy
  let e6 : PSEPlanSet 6 ≃ Fin (2 ^ 6 - 1) :=
    (Fintype.equivFin (PSEPlanSet 6)).trans (finCongr (card_psePlanSet 6))
  change e6.symm ((cycleSixPlanPacketCode hε₀ hε₁ 0 (by omega : 1 ≤ 2 ^ 6 - 1) le_rfl).dec y) = P
  rw [isZeroErrorCode_cycleSixPlanPacketCode hε₀ hε₁ 0 (by omega : 1 ≤ 2 ^ 6 - 1) le_rfl
    (e6 P) y hy, e6.symm_apply_apply]

/-- Typewriter $C_6$ PSE corollary (`Corollary \ref{cor:PSE-C5C6}(ii)`):
with `pseCycleSixCode` (`n_r = 4`), PSE is `δ`-correct over `typewriterChannel 6 ε` and,
with probability at least `1 - δ`, terminates within `N_clean(R) + 4 * R` physical rounds
(`R ≤ rStar + 1`). -/
theorem pse_typewriter_six_overhead {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {B : BanditInstance 6} (hB : IsProbBandit B) (hSub : IsSubgaussianBandit B 1)
    {aStar : Fin 6} (hbest : IsUniqueBestArm B aStar)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let W := typewriterChannel 6 ε hε₀.le hε₁.le
    let n : ℕ → ℕ := fun _ ↦ 4
    let code : ∀ _ : ℕ, BlockCode (Fin 6) (Fin 6) 4 (PSEPlanSet 6) :=
      fun _ ↦ pseCycleSixCode hε₀ hε₁
    let proto := pseProtocol 6 (by omega) δ n code
    IsDeltaCorrectActuation W B (Measure.dirac ()) δ proto aStar ∧
    ∃ rStar : ℕ,
      (∀ a : Fin 6, a ≠ aStar →
        4 * pseConfRadius 6 δ (pseCumSamples rStar) < armGap B aStar a) ∧
      1 - δ ≤ (actuationMeasure W B).real
        {ω : ActuationOmega 6 |
          let ωCln := pseRawCleanOmega (by omega) δ n code ω
          ∃ R : ℕ,
            R ≤ rStar + 1 ∧
            actuationEstimate proto () ω = some aStar ∧
            actuationStopTime proto () ω =
              (((pseCleanScheduleState (by omega) δ ωCln R).1 + 4 * R : ℕ) : ℕ∞) ∧
            actuationStopTime proto () ω ≤
              ((6 * pseCumSamples rStar + 4 * (rStar + 1) : ℕ) : ℕ∞)} := by
  intro W n code proto
  have hcode : ∀ r : ℕ, IsZeroErrorCode W (code r) :=
    fun _ ↦ isZeroErrorCode_pseCycleSixCode hε₀ hε₁
  refine ⟨pse_delta_correct (by omega) W hB hSub hbest hδ₀ hδ₁ n code hcode, ?_⟩
  obtain ⟨rStar, hrStar, hprob⟩ :=
    pse_stopTime_bound (by omega) W hB hSub hbest hδ₀ hδ₁ n code hcode
  refine ⟨rStar, hrStar, ?_⟩
  have hset_eq :
      {ω : ActuationOmega 6 |
        let ωCln := pseRawCleanOmega (by omega) δ n code ω
        ∃ R : ℕ,
          R ≤ rStar + 1 ∧
          actuationEstimate proto () ω = some aStar ∧
          actuationStopTime proto () ω =
            (((pseCleanScheduleState (by omega) δ ωCln R).1 +
              ∑ r ∈ Finset.range R, n r : ℕ) : ℕ∞) ∧
          actuationStopTime proto () ω ≤
            ((6 * pseCumSamples rStar + ∑ r ∈ Finset.range (rStar + 1), n r : ℕ) : ℕ∞)} =
      {ω : ActuationOmega 6 |
        let ωCln := pseRawCleanOmega (by omega) δ n code ω
        ∃ R : ℕ,
          R ≤ rStar + 1 ∧
          actuationEstimate proto () ω = some aStar ∧
          actuationStopTime proto () ω =
            (((pseCleanScheduleState (by omega) δ ωCln R).1 + 4 * R : ℕ) : ℕ∞) ∧
          actuationStopTime proto () ω ≤
            ((6 * pseCumSamples rStar + 4 * (rStar + 1) : ℕ) : ℕ∞)} := by
    ext ω
    simp only [n, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm _ 4]
  rwa [← hset_eq]

end TypewriterCorollaries

end Papers.arxiv_2604_02255
