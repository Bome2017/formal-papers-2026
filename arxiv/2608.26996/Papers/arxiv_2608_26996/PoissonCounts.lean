module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Yehudayoff, "A note on shifting
   distributions via Poisson races", arXiv:2608.26996, https://arxiv.org/abs/2608.26996.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26996.PoissonRace
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

/-!
# Per-Symbol Arrival Counts Before the Poisson Race Winner

This module establishes the expected number of arrivals of each mark subprocess $y \in \mathcal{X}$
strictly before the winning arrival time $T_{I-1}$ on the event $\{X_{I-1} = x\}$
($x \in \mathrm{supp}(Q)$), formalizing the conditional Poisson-process count calculation in
Section 3.2 of Amir Yehudayoff's note *"A note on shifting distributions via Poisson races"*
(`arXiv:2608.26996`), under standard Lean axioms.

## Main declarations

- `measurable_eval_Iio` and `measurable_comp_nat_sub_one`: measurability of random-interval
  point-process counts $N(\omega)([0, B(\omega)))$ and stopped values $X_{I(\omega) - 1}(\omega)$.
- `lintegral_markedSubprocess_Iio_on_fiber`: for every $x \in \mathrm{supp}(Q)$ and
  $y \in \mathcal{X}$,
  $\int_{\{X_{I-1} = x\}} N_y([0, T_{I-1})) \, d\mu = Q(x) P(y) (R(x) - R(y))_+$.

## Source correspondence

- `Correlation_Expo.tex`, Section 3.2 (`L365-L381`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_26996

section MeasurabilityHelpers

variable {Ω α : Type*} [MeasurableSpace Ω]

/-- Measurability of evaluating a measurable random measure `N : Ω → Measure ℝ≥0` on open
intervals `Set.Iio (B ω)` for a measurable boundary `B : Ω → ℝ≥0`. -/
theorem measurable_eval_Iio {N : Ω → Measure ℝ≥0} {B : Ω → ℝ≥0}
    (hN : Measurable N) (hB : Measurable B) :
    Measurable (fun ω => N ω (Iio (B ω))) := by
  let qn : ℚ → ℝ≥0 := fun q => Real.toNNReal (q : ℝ)
  let f : ℚ → Ω → ℝ≥0∞ := fun q ω => if qn q < B ω then N ω (Iic (qn q)) else 0
  have hf_meas : ∀ q : ℚ, Measurable (f q) := fun q =>
    Measurable.ite (measurableSet_lt measurable_const hB)
      ((Measure.measurable_coe measurableSet_Iic).comp hN) measurable_const
  have hsup_eq : (fun ω => N ω (Iio (B ω))) = fun ω => ⨆ q : ℚ, f q ω := by
    ext ω
    refine le_antisymm ?_ (iSup_le fun q => ?_)
    · let g : ℕ → ℚ := fun k => (Encodable.decode₂ ℚ k).getD 0
      let U : ℕ → Set ℝ≥0 := fun K =>
        ⋃ k ∈ Finset.range K, if qn (g k) < B ω then Iic (qn (g k)) else ∅
      have hU_mono : Monotone U := fun K L hKL => by
        intro t ht
        simp only [U, mem_iUnion, Finset.mem_range] at ht ⊢
        rcases ht with ⟨k, hk, hmem⟩
        exact ⟨k, lt_of_lt_of_le hk hKL, hmem⟩
      have hU_union : (⋃ K : ℕ, U K) = Iio (B ω) := by
        ext t
        simp only [U, mem_iUnion, Finset.mem_range, mem_Iio]
        constructor
        · rintro ⟨K, k, _, hmem⟩
          by_cases hlt : qn (g k) < B ω
          · rw [ite_eq_left hlt, mem_Iic] at hmem
            exact lt_of_le_of_lt hmem hlt
          · rw [ite_eq_right hlt] at hmem
            exact hmem.elim
        · intro htb
          obtain ⟨q, htq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr htb)
          have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := le_trans t.coe_nonneg htq.le
          have hqn_lt : qn q < B ω :=
            (Real.toNNReal_lt_iff_lt_coe hq_nonneg).mpr hqb
          have ht_le : t ≤ qn q :=
            (Real.le_toNNReal_iff_coe_le hq_nonneg).mpr htq.le
          let k := Encodable.encode q
          have hgk : g k = q := by
            simp [g, k, Encodable.decode₂_encode]
          refine ⟨k + 1, k, Nat.lt_succ_self _, ?_⟩
          rw [hgk, ite_eq_left hqn_lt]
          exact ht_le
      rw [← hU_union, hU_mono.measure_iUnion]
      refine iSup_le fun K => ?_
      have hfin : ∀ s : Finset ℕ,
          N ω (⋃ k ∈ s, if qn (g k) < B ω then Iic (qn (g k)) else ∅) ≤ ⨆ q : ℚ, f q ω := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert]
          by_cases hlt : qn (g a) < B ω
          · rw [ite_eq_left hlt]
            have hset_le :
                (Iic (qn (g a)) ∪ ⋃ k ∈ s, if qn (g k) < B ω then Iic (qn (g k)) else ∅) =
                  Iic (qn (g a)) ∨
                (Iic (qn (g a)) ∪ ⋃ k ∈ s, if qn (g k) < B ω then Iic (qn (g k)) else ∅) =
                  ⋃ k ∈ s, if qn (g k) < B ω then Iic (qn (g k)) else ∅ := by
              by_cases hall : ∀ k ∈ s, qn (g k) < B ω → qn (g k) ≤ qn (g a)
              · left
                ext t
                simp only [mem_union, mem_Iic, mem_iUnion]
                refine ⟨?_, Or.inl⟩
                rintro (ht | ⟨k, hk, hmem⟩)
                · exact ht
                · by_cases hlk : qn (g k) < B ω
                  · rw [ite_eq_left hlk, mem_Iic] at hmem
                    exact hmem.trans (hall k hk hlk)
                  · rw [ite_eq_right hlk] at hmem
                    exact hmem.elim
              · push Not at hall
                obtain ⟨k₀, hk₀, hlk₀, hgt₀⟩ := hall
                right
                ext t
                simp only [mem_union, mem_Iic, mem_iUnion]
                refine ⟨?_, Or.inr⟩
                rintro (ht | hmem)
                · refine ⟨k₀, hk₀, ?_⟩
                  rw [ite_eq_left hlk₀, mem_Iic]
                  exact ht.trans hgt₀.le
                · exact hmem
            rcases hset_le with hL | hR
            · rw [hL]
              have hfa : f (g a) ω = N ω (Iic (qn (g a))) := ite_eq_left hlt
              rw [← hfa]
              exact le_iSup (fun q => f q ω) (g a)
            · rw [hR]
              exact ih
          · rw [ite_eq_right hlt, empty_union]
            exact ih
      exact hfin (Finset.range K)
    · dsimp only [f]
      by_cases hlt : qn q < B ω
      · rw [ite_eq_left hlt]
        exact measure_mono (Set.Iic_subset_Iio.mpr hlt)
      · rw [ite_eq_right hlt]
        exact bot_le
  rw [hsup_eq]
  exact Measurable.iSup hf_meas

/-- Measurability of the 1-indexed stopped value `fun ω => X (I ω - 1) ω`. -/
theorem measurable_comp_nat_sub_one [MeasurableSpace α]
    {X : ℕ → Ω → α} {I : Ω → ℕ}
    (hX_meas : ∀ n, Measurable (X n)) (hI_meas : Measurable I) :
    Measurable (fun ω => X (I ω - 1) ω) := by
  intro s hs
  have hpre : (fun ω => X (I ω - 1) ω) ⁻¹' s =
      ⋃ n : ℕ, {ω | I ω - 1 = n} ∩ X n ⁻¹' s := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨I ω - 1, rfl, h⟩, fun ⟨n, hn, hx⟩ => hn ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n =>
    ((hI_meas.sub measurable_const) (MeasurableSet.singleton n)).inter (hX_meas n hs)

end MeasurabilityHelpers

section PoissonCountHelpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_prm_singleton_eq_zero {μ : Measure Ω} {N : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hN : IsPoissonRandomMeasure μ N ((r : ℝ≥0∞) • nnvolume)) (c : ℝ≥0) :
    ∀ᵐ ω ∂μ, N ω {c} = 0 := by
  have hlaw := hN.hasLaw (measurableSet_singleton c) (by simp)
  have hzero : ((r : ℝ≥0∞) • nnvolume) {c} = 0 := by simp
  rw [hzero, ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
    Measure.map_dirac, Nat.cast_zero] at hlaw
  exact (hlaw.ae_iff (measurableSet_singleton (0 : ℝ≥0∞)).mem).mpr (by simp)

private lemma lintegral_prm_Ioc {μ : Measure Ω} {N : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hN : IsPoissonRandomMeasure μ N ((r : ℝ≥0∞) • nnvolume)) (a b : ℝ≥0) :
    ∫⁻ ω, N ω (Ioc a b) ∂μ = (r : ℝ≥0∞) * ((b : ℝ≥0∞) - a) := by
  have : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  rw [← lintegral_congr_ae (hN.ae_natCast_natFloor_eq measurableSet_Ioc measure_Ioc_lt_top),
    (hN.hasLaw_nat_count_Ioc_smul_nnvolume a b).lintegral_comp
      (f := fun k : ℕ => (k : ℝ≥0∞)) Measurable.of_discrete.aemeasurable,
    TauCeti.Probability.lintegral_natCast_poissonMeasure, ENNReal.coe_mul, ENNReal.coe_sub]

private lemma lintegral_prm_Iio {μ : Measure Ω} {N : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hN : IsPoissonRandomMeasure μ N ((r : ℝ≥0∞) • nnvolume)) (b : ℝ≥0) :
    ∫⁻ ω, N ω (Iio b) ∂μ = (r : ℝ≥0∞) * b := by
  have hae : (fun ω => N ω (Iio b)) =ᵐ[μ] fun ω => N ω (Ioc 0 b) := by
    filter_upwards [ae_prm_singleton_eq_zero hN 0, ae_prm_singleton_eq_zero hN b] with ω h0 hb
    have h1 : Iio b ⊆ Ioc 0 b ∪ {0} := by
      intro t ht
      rw [mem_Iio] at ht
      by_cases ht0 : t = 0
      · exact Or.inr ht0
      · exact Or.inl ⟨pos_iff_ne_zero.mpr ht0, ht.le⟩
    have h2 : Ioc 0 b ⊆ Iio b ∪ {b} := by
      intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq
    refine le_antisymm ?_ ?_
    · calc N ω (Iio b) ≤ N ω (Ioc 0 b ∪ {0}) := measure_mono h1
        _ ≤ N ω (Ioc 0 b) + N ω {0} := measure_union_le _ _
        _ = N ω (Ioc 0 b) := by rw [h0, add_zero]
    · calc N ω (Ioc 0 b) ≤ N ω (Iio b ∪ {b}) := measure_mono h2
        _ ≤ N ω (Iio b) + N ω {b} := measure_union_le _ _
        _ = N ω (Iio b) := by rw [hb, add_zero]
  rw [lintegral_congr_ae hae, lintegral_prm_Ioc hN 0 b]
  simp

private lemma lintegral_indicator_gt_occurrenceTime_zero_prm_Iio
    {μ : Measure Ω} {N : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hN : IsPoissonRandomMeasure μ N ((r : ℝ≥0∞) • nnvolume))
    (a b : ℝ≥0) :
    ∫⁻ ω, {ω | (a : ℝ≥0∞) < (N ω).occurrenceTime 0}.indicator
        (fun ω => N ω (Iio b)) ω ∂μ =
      ENNReal.ofReal (Real.exp (-((r : ℝ) * a))) * ((r : ℝ≥0∞) * ((b : ℝ≥0∞) - a)) := by
  have : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hfin_Iic : ((r : ℝ≥0∞) • nnvolume) (Iic a) < ∞ := by
    simp only [smul_apply, smul_eq_mul, nnvolume_Iic]; finiteness
  have hae_ind :
      {ω | (a : ℝ≥0∞) < (N ω).occurrenceTime 0}.indicator (fun ω => N ω (Iio b)) =ᵐ[μ]
        {ω | N ω (Iic a) = 0}.indicator (fun ω => N ω (Ioc a b)) := by
    filter_upwards [hN.ae_exists_eq_natCast measurableSet_Iic hfin_Iic,
      hN.ae_isLocallyFiniteMeasure, ae_prm_singleton_eq_zero hN b] with ω ⟨k, hk⟩ hlf hb
    have : IsLocallyFiniteMeasure (N ω) := hlf
    have hgt_iff : (a : ℝ≥0∞) < (N ω).occurrenceTime 0 ↔ N ω (Iic a) = 0 := by
      rw [← not_le, (N ω).occurrenceTime_le_iff, hk]
      simp
    by_cases h0 : N ω (Iic a) = 0
    · have hgt : (a : ℝ≥0∞) < (N ω).occurrenceTime 0 := hgt_iff.mpr h0
      rw [Set.indicator_of_mem hgt, Set.indicator_of_mem h0]
      have h1 : Iio b ⊆ Iic a ∪ Ioc a b := by
        intro t ht
        rcases le_or_gt t a with hle | hgt'
        · exact Or.inl hle
        · exact Or.inr ⟨hgt', (mem_Iio.mp ht).le⟩
      have h2 : Ioc a b ⊆ Iio b ∪ {b} := by
        intro t ht
        rcases lt_or_eq_of_le ht.2 with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr heq
      refine le_antisymm ?_ ?_
      · calc N ω (Iio b) ≤ N ω (Iic a ∪ Ioc a b) := measure_mono h1
          _ ≤ N ω (Iic a) + N ω (Ioc a b) := measure_union_le _ _
          _ = N ω (Ioc a b) := by rw [h0, zero_add]
      · calc N ω (Ioc a b) ≤ N ω (Iio b ∪ {b}) := measure_mono h2
          _ ≤ N ω (Iio b) + N ω {b} := measure_union_le _ _
          _ = N ω (Iio b) := by rw [hb, add_zero]
    · have hnot : ¬ ((a : ℝ≥0∞) < (N ω).occurrenceTime 0) := fun h => h0 (hgt_iff.mp h)
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h0]
  have hind_sets : IndepFun (fun ω => N ω (Iic a)) (fun ω => N ω (Ioc a b)) μ := by
    let A : Fin 2 → Set ℝ≥0 := ![Iic a, Ioc a b]
    have hA_meas : ∀ i, MeasurableSet (A i) := fun i => by
      fin_cases i <;> [exact measurableSet_Iic; exact measurableSet_Ioc]
    have hA_fin : ∀ i, ((r : ℝ≥0∞) • nnvolume) (A i) < ∞ := fun i => by
      fin_cases i
      · exact hfin_Iic
      · exact measure_Ioc_lt_top
    have hA_disj : Pairwise (Function.onFun Disjoint A) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [A, Function.onFun, Set.Iic_disjoint_Ioc le_rfl,
        (Set.Iic_disjoint_Ioc le_rfl).symm]
    exact (hN.iIndepFun hA_meas hA_fin hA_disj).indepFun (i := 0) (j := 1) (by decide)
  have hmeas_Iic : Measurable (fun ω => N ω (Iic a)) :=
    (Measure.measurable_coe measurableSet_Iic).comp hN.measurable
  have hmeas_Ioc : Measurable (fun ω => N ω (Ioc a b)) :=
    (Measure.measurable_coe measurableSet_Ioc).comp hN.measurable
  have hset_meas : MeasurableSet {ω | N ω (Iic a) = 0} :=
    hmeas_Iic (MeasurableSet.singleton 0)
  have hind_ind :
      IndepFun ({ω | N ω (Iic a) = 0}.indicator (1 : Ω → ℝ≥0∞))
        (fun ω => N ω (Ioc a b)) μ := by
    let φ0 : ℝ≥0∞ → ℝ≥0∞ := Set.indicator {(0 : ℝ≥0∞)} (fun _ => (1 : ℝ≥0∞))
    have hφ0 : Measurable φ0 :=
      (measurable_const : Measurable (fun _ : ℝ≥0∞ => (1 : ℝ≥0∞))).indicator
        (MeasurableSet.singleton (0 : ℝ≥0∞))
    have hcomp := hind_sets.comp (φ := φ0) (ψ := id) hφ0 measurable_id
    have h1 : φ0 ∘ (fun ω => N ω (Iic a)) =
        {ω | N ω (Iic a) = 0}.indicator (1 : Ω → ℝ≥0∞) := by
      ext ω
      by_cases h0 : N ω (Iic a) = 0 <;> simp [φ0, h0]
    rwa [h1] at hcomp
  have hmul_int :
      ∫⁻ ω, {ω | N ω (Iic a) = 0}.indicator (fun ω => N ω (Ioc a b)) ω ∂μ =
        (∫⁻ ω, {ω | N ω (Iic a) = 0}.indicator (1 : Ω → ℝ≥0∞) ω ∂μ) *
          ∫⁻ ω, N ω (Ioc a b) ∂μ := by
    have hfun : {ω | N ω (Iic a) = 0}.indicator (fun ω => N ω (Ioc a b)) =
        ({ω | N ω (Iic a) = 0}.indicator (1 : Ω → ℝ≥0∞)) * (fun ω => N ω (Ioc a b)) := by
      ext ω
      by_cases h0 : N ω (Iic a) = 0 <;> simp [h0]
    rw [hfun]
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (measurable_one.indicator hset_meas) hmeas_Ioc hind_ind
  have hlaw_Iic := hN.hasLaw measurableSet_Iic hfin_Iic
  have hprob_zero : μ {ω | N ω (Iic a) = 0} = ENNReal.ofReal (Real.exp (-((r : ℝ) * a))) := by
    have hpre : {ω | N ω (Iic a) = 0} = (fun ω => N ω (Iic a)) ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply hmeas_Iic (MeasurableSet.singleton 0), hlaw_Iic.map_eq,
      Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton 0)]
    have hpre0 : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = ({0} : Set ℕ) := by
      ext k; simp
    rw [hpre0, smul_apply, smul_eq_mul, nnvolume_Iic, ← ENNReal.coe_mul, ENNReal.toNNReal_coe,
      poissonMeasure_singleton]
    simp
  rw [lintegral_congr_ae hae_ind, hmul_int, lintegral_indicator_one hset_meas,
    hprob_zero, lintegral_prm_Ioc hN a b]

private lemma lintegral_id_expMeasure_eq {r : ℝ} (hr : 0 < r) :
    ∫⁻ s : ℝ, ENNReal.ofReal s ∂expMeasure r = ENNReal.ofReal r⁻¹ := by
  have h := integral_eq_lintegral_of_nonneg_ae
    (TauCeti.Probability.ae_pos_expMeasure r |>.mono fun _ hx => hx.le)
    measurable_id.aestronglyMeasurable
  rw [TauCeti.Probability.integral_id_expMeasure hr] at h
  have hfin : ∫⁻ s : ℝ, ENNReal.ofReal s ∂expMeasure r ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at h
    exact (inv_pos.mpr hr).ne' h
  rw [← ENNReal.ofReal_toReal hfin, ← h]

private lemma lintegral_expMeasure_prod_tail_mul_id {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (i₀ : ι) (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ w : ι → ℝ,
        {w : ι → ℝ | ∀ i : ι, i ≠ i₀ → w i₀ < w i}.indicator
          (fun w => ENNReal.ofReal (c * w i₀)) w
      ∂(Measure.pi (fun i : ι => expMeasure (r i))) =
      ENNReal.ofReal (r i₀ * c / (∑ i : ι, r i) ^ 2) := by
  classical
  have : ∀ i : ι, SigmaFinite (expMeasure (r i)) := fun i => by
    have : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
    infer_instance
  let Tsub := {i : ι // i ≠ i₀}
  have hsplit := TauCeti.measurePreserving_piSplitAt (fun i : ι => expMeasure (r i)) i₀
  let E : Set (ℝ × (Tsub → ℝ)) := {p | ∀ j : Tsub, p.1 < p.2 j}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋂ j : Tsub, {p : ℝ × (Tsub → ℝ) | p.1 < p.2 j} := by ext p; simp [E]
    rw [hE_eq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
  let F : ℝ × (Tsub → ℝ) → ℝ≥0∞ :=
    E.indicator (fun p => ENNReal.ofReal (c * p.1))
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_fst)).indicator hE_meas
  have hcomp_eq :
      {w : ι → ℝ | ∀ i : ι, i ≠ i₀ → w i₀ < w i}.indicator
          (fun w => ENNReal.ofReal (c * w i₀)) =
        F ∘ Equiv.piSplitAt i₀ (fun _ : ι => ℝ) := by
    ext w
    by_cases hw : ∀ i : ι, i ≠ i₀ → w i₀ < w i
    · have hp : Equiv.piSplitAt i₀ (fun _ : ι => ℝ) w ∈ E := fun j => hw j.1 j.2
      dsimp only [Function.comp_apply, F]
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hp]
      simp [Equiv.piSplitAt_apply]
    · have hp : Equiv.piSplitAt i₀ (fun _ : ι => ℝ) w ∉ E := fun h =>
        hw fun i hi => h ⟨i, hi⟩
      dsimp only [Function.comp_apply, F]
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hp]
  have hmap_pi :
      ∫⁻ p, F p ∂((expMeasure (r i₀)).prod (Measure.pi fun j : Tsub => expMeasure (r j.1))) =
        ∫⁻ w, (F ∘ Equiv.piSplitAt i₀ (fun _ : ι => ℝ)) w
          ∂(Measure.pi (fun i : ι => expMeasure (r i))) := by
    rw [← hsplit.map_eq, lintegral_map hF_meas hsplit.measurable]
    rfl
  rw [hcomp_eq, ← hmap_pi, lintegral_prod _ hF_meas.aemeasurable]
  have hinner : ∀ s : ℝ,
      ∫⁻ y : Tsub → ℝ, F (s, y) ∂(Measure.pi (fun j : Tsub => expMeasure (r j.1))) =
        ENNReal.ofReal (c * s) * ∏ j : Tsub, (expMeasure (r j.1)) (Ioi s) := by
    intro s
    have hsec : Prod.mk s ⁻¹' E = Set.univ.pi (fun _ : Tsub => Ioi s) := by ext y; simp [E]
    have hfun_y : (fun y : Tsub → ℝ => F (s, y)) =
        (Set.univ.pi (fun _ : Tsub => Ioi s)).indicator (fun _ => ENNReal.ofReal (c * s)) := by
      ext y
      by_cases hy : y ∈ Set.univ.pi (fun _ : Tsub => Ioi s)
      · have hp : (s, y) ∈ E := by rwa [← hsec] at hy
        simp [F, hy, hp]
      · have hp : (s, y) ∉ E := by rwa [← hsec] at hy
        simp [F, hy, hp]
    have hpi_meas : MeasurableSet (Set.univ.pi (fun _ : Tsub => Ioi s)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioi
    rw [hfun_y, lintegral_indicator_const hpi_meas, Measure.pi_pi]
  simp_rw [hinner]
  have hpdf_meas : ∀ rate : ℝ, Measurable (exponentialPDF rate) :=
    fun rate => (measurable_exponentialPDFReal rate).ennreal_ofReal
  rw [TauCeti.Probability.expMeasure_eq_withDensity (r i₀),
    lintegral_withDensity_eq_lintegral_mul _ (hpdf_meas (r i₀))]
  swap
  · refine (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)).mul ?_
    refine Finset.measurable_prod _ fun j _ => ?_
    have hfun_Ioi : (fun s : ℝ => (expMeasure (r j.1)) (Ioi s)) =
        fun s : ℝ => ENNReal.ofReal (if 0 ≤ s then Real.exp (-(r j.1 * s)) else 1) := by
      ext s; rw [TauCeti.Probability.measure_Ioi_expMeasure (hr j.1) s]
    rw [hfun_Ioi]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
  let Rrem : ℝ := ∑ j : Tsub, r j.1
  let Rtot : ℝ := ∑ i : ι, r i
  have hRtot_eq : r i₀ + Rrem = Rtot := by
    have herase := Finset.add_sum_erase Finset.univ r (Finset.mem_univ i₀)
    have hsort : Rrem = ∑ i ∈ Finset.univ.erase i₀, r i :=
      (Finset.sum_subtype (Finset.univ.erase i₀) (p := fun i => i ≠ i₀) (by simp) r).symm
    linarith
  have hRtot_pos : 0 < Rtot :=
    Finset.sum_pos (fun i _ => hr i) ⟨i₀, Finset.mem_univ i₀⟩
  have hint_eq : (fun s : ℝ => exponentialPDF (r i₀) s *
      (ENNReal.ofReal (c * s) * ∏ j : Tsub, (expMeasure (r j.1)) (Ioi s))) =
      fun s : ℝ => ENNReal.ofReal (r i₀ * c / Rtot) *
        (exponentialPDF Rtot * ENNReal.ofReal) s := by
    ext s
    simp only [Pi.mul_apply]
    by_cases hs : 0 ≤ s
    · rw [exponentialPDF_of_nonneg hs, exponentialPDF_of_nonneg hs]
      have hprod_j : (∏ j : Tsub, (expMeasure (r j.1)) (Ioi s)) =
          ENNReal.ofReal (Real.exp (-(Rrem * s))) := by
        have hterm : ∀ j : Tsub, (expMeasure (r j.1)) (Ioi s) =
            ENNReal.ofReal (Real.exp (-(r j.1 * s))) := by
          intro j
          rw [TauCeti.Probability.measure_Ioi_expMeasure (hr j.1) s,
            ite_eq_left_iff.mpr fun hnot => (hnot hs).elim]
        simp_rw [hterm]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => Real.exp_nonneg _), ← Real.exp_sum]
        congr 2
        simp_rw [← neg_mul]
        rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      rw [hprod_j, ← ENNReal.ofReal_mul (mul_nonneg hc hs),
        ← ENNReal.ofReal_mul (mul_nonneg (hr i₀).le (Real.exp_nonneg _)),
        ← ENNReal.ofReal_mul (mul_nonneg hRtot_pos.le (Real.exp_nonneg _)),
        ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (hr i₀).le hc) hRtot_pos.le)]
      congr 1
      calc r i₀ * Real.exp (-(r i₀ * s)) * (c * s * Real.exp (-(Rrem * s)))
        _ = r i₀ * c * s * (Real.exp (-(r i₀ * s)) * Real.exp (-(Rrem * s))) := by ring
        _ = r i₀ * c * s * Real.exp (-(r i₀ * s) + -(Rrem * s)) := by rw [← Real.exp_add]
        _ = r i₀ * c * s * Real.exp (-(Rtot * s)) := by
              congr 2; rw [← hRtot_eq]; ring
        _ = r i₀ * c / Rtot * (Rtot * Real.exp (-(Rtot * s)) * s) := by
              have hdiv : r i₀ * c / Rtot * Rtot = r i₀ * c :=
                div_mul_cancel₀ _ hRtot_pos.ne'
              calc r i₀ * c * s * Real.exp (-(Rtot * s))
                _ = (r i₀ * c / Rtot * Rtot) * s * Real.exp (-(Rtot * s)) := by rw [hdiv]
                _ = r i₀ * c / Rtot * (Rtot * Real.exp (-(Rtot * s)) * s) := by ring
    · push Not at hs
      rw [exponentialPDF_of_neg hs, exponentialPDF_of_neg hs, zero_mul, zero_mul, mul_zero]
  simp only [Pi.mul_apply]
  rw [hint_eq, lintegral_const_mul _ ((hpdf_meas Rtot).mul ENNReal.measurable_ofReal),
    ← lintegral_withDensity_eq_lintegral_mul _ (hpdf_meas Rtot) ENNReal.measurable_ofReal,
    ← TauCeti.Probability.expMeasure_eq_withDensity Rtot,
    lintegral_id_expMeasure_eq hRtot_pos,
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (hr i₀).le hc) hRtot_pos.le)]
  congr 1
  rw [sq]
  ring

end PoissonCountHelpers

section FiberCounts

variable {Ω α : Type*} [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
  [MeasurableSpace Ω]

private lemma measurable_poissonRaceIndex_of_hsub
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    Measurable (poissonRaceIndex Q P X T) :=
  ((isSimulator_iff P Q μ X (poissonRaceIndex Q P X T)).mp
    (poissonRace_isSimulator hsub hX_meas hX_indep hX_law hT hXT_indep)).2.2.1

private lemma measurable_arrivals
    {μ : Measure Ω} {T : ℕ → Ω → ℝ≥0} (hT : IsUnitPoissonArrivals μ T) :
    ∀ n, Measurable (T n) := by
  rcases (isUnitPoissonArrivals_iff μ T).mp hT with ⟨τ, hτ_meas, _, _, hT_eq⟩
  intro n
  rw [hT_eq n]
  exact TauCeti.Probability.measurable_arrival hτ_meas (n + 1)

omit [MeasurableSpace α] [DiscreteMeasurableSpace α] in
private lemma sum_pmf_support_toReal (Q : PMF α) [Fintype Q.support] :
    (∑ z : Q.support, (Q z.1).toReal) = 1 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hsum_all : (∑ y : α, (Q y).toReal) = 1 := by
    have h := congrArg ENNReal.toReal Q.tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun y _ => Q.apply_ne_top y)] at h
    simpa using h
  have hsub_sum : (∑ z : Q.support, (Q z.1).toReal) = ∑ y : α, (Q y).toReal := by
    rw [← Finset.sum_subtype Q.support.toFinset (fun _ => Set.mem_toFinset)
      (fun a => (Q a).toReal)]
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    rw [Set.mem_toFinset, PMF.mem_support_iff, not_not] at hy
    simp [hy]
  exact hsub_sum.trans hsum_all

private lemma lintegral_fiber_count_notMem_P
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ)
    (x : α) {y : α} (hy : y ∉ P.support) :
    ∫⁻ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
      markedSubprocess X T y ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω)) ∂μ =
      ENNReal.ofReal
        ((Q x).toReal *
          ((P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0)) := by
  have hPy0 : P y = 0 := by
    by_contra hne
    exact hy ((PMF.mem_support_iff P y).mpr hne)
  have hPRM := markedSubprocess_isPoissonRandomMeasure hX_meas hX_indep hX_law hT hXT_indep y
  have hae0 : ∀ᵐ ω ∂μ, markedSubprocess X T y ω univ = 0 := by
    have hlaw := hPRM.hasLaw MeasurableSet.univ (by simp [hPy0])
    rw [hPy0, zero_smul, FunLike.coe_zero, Pi.zero_apply, ENNReal.toNNReal_zero,
      TauCeti.Probability.poissonMeasure_zero, Measure.map_dirac, Nat.cast_zero] at hlaw
    exact (hlaw.ae_iff (measurableSet_singleton (0 : ℝ≥0∞)).mem).mpr (by simp)
  have hae_zero :
      (fun ω => markedSubprocess X T y ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω))) =ᵐ[μ]
        fun _ => 0 := by
    filter_upwards [hae0] with ω hω
    exact le_antisymm (hω ▸ measure_mono (subset_univ _)) bot_le
  have hI_meas := measurable_poissonRaceIndex_of_hsub hsub hX_meas hX_indep hX_law hT hXT_indep
  have hwin_meas := measurable_comp_nat_sub_one hX_meas hI_meas
  change ∫⁻ ω in (fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x}, _ ∂μ = _
  rw [setLIntegral_congr_fun_ae (hwin_meas (MeasurableSet.singleton x))
    (hae_zero.mono fun _ h _ => h)]
  simp [hPy0]

private lemma lintegral_fiber_count_of_mem_Q_le_ratio
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ)
    {x y : α} (hx : x ∈ Q.support) (hy : y ∈ Q.support)
    (hR : likelihoodRatio Q P x ≤ likelihoodRatio Q P y) :
    ∫⁻ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
      markedSubprocess X T y ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω)) ∂μ =
      ENNReal.ofReal
        ((Q x).toReal *
          ((P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0)) := by
  have hI_meas := measurable_poissonRaceIndex_of_hsub hsub hX_meas hX_indep hX_law hT hXT_indep
  have hwin_meas := measurable_comp_nat_sub_one hX_meas hI_meas
  have hae_win := ae_winner_eq_iff_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep
  have hWy_pos : ∀ᵐ ω ∂μ, 0 < firstDilatedArrival Q P X T y ω :=
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
      (hasLaw_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep hy)
  have hDil_y :=
    isPoissonRandomMeasure_dilatedSubprocess hsub hX_meas hX_indep hX_law hT hXT_indep hy
  have hDil_y' : IsPoissonRandomMeasure μ (dilatedSubprocess Q P X T y)
      (((Q y).toNNReal : ℝ≥0∞) • nnvolume) := by
    simpa [ENNReal.coe_toNNReal (Q.apply_ne_top y)] using hDil_y
  have : IsFiniteMeasureOnCompacts (((Q y).toNNReal : ℝ≥0∞) • nnvolume) := by
    have : IsLocallyFiniteMeasure (((Q y).toNNReal : ℝ≥0∞) • nnvolume) :=
      nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
    infer_instance
  have hRx_pos : 0 < likelihoodRatio Q P x := likelihoodRatio_pos hsub hx
  have hRy_pos : 0 < likelihoodRatio Q P y := likelihoodRatio_pos hsub hy
  have hae_zero :
      ∀ᵐ ω ∂μ, ω ∈ ((fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x}) →
        markedSubprocess X T y ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω)) = 0 := by
    filter_upwards [hae_win, hWy_pos, hDil_y'.ae_isLocallyFiniteMeasure]
      with ω hwin hWy hlf hxwin
    have : IsLocallyFiniteMeasure (dilatedSubprocess Q P X T y ω) := hlf
    change X (poissonRaceIndex Q P X T ω - 1) ω = x at hxwin
    set k : ℕ := poissonRaceIndex Q P X T ω - 1
    have hT_eq : (T k ω : ℝ) =
        firstDilatedArrival Q P X T x ω * likelihoodRatio Q P x := (hwin x hx).2 hxwin
    have hW_le : firstDilatedArrival Q P X T x ω ≤ firstDilatedArrival Q P X T y ω := by
      by_cases hyx : y = x
      · subst hyx; exact le_rfl
      · exact ((hwin x hx).1.mp hxwin y hy hyx).le
    have hT_le : (T k ω : ℝ) ≤ firstDilatedArrival Q P X T y ω * likelihoodRatio Q P y := by
      rw [hT_eq]
      exact mul_le_mul hW_le hR hRx_pos.le hWy.le
    rw [markedSubprocess_apply X T y ω measurableSet_Iio]
    refine tsum_eq_zero_iff.mpr fun m => ?_
    rw [Set.indicator_apply_eq_zero]
    rintro ⟨hm, hmt⟩
    rw [mem_Iio] at hmt
    have hTm_lt : (T m ω : ℝ) < firstDilatedArrival Q P X T y ω * likelihoodRatio Q P y :=
      lt_of_lt_of_le (NNReal.coe_lt_coe.mpr hmt) hT_le
    have hdiv_lt : (T m ω : ℝ) / likelihoodRatio Q P y < firstDilatedArrival Q P X T y ω :=
      (div_lt_iff₀ hRy_pos).mpr hTm_lt
    let u : ℝ≥0 := Real.toNNReal ((T m ω : ℝ) / likelihoodRatio Q P y)
    have hu_coe : (u : ℝ) = (T m ω : ℝ) / likelihoodRatio Q P y :=
      Real.coe_toNNReal _ (div_nonneg (T m ω).coe_nonneg hRy_pos.le)
    let φ : ℝ≥0 → ℝ≥0 := fun t => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P y)
    have hφ_meas : Measurable φ := by fun_prop
    have hmem_pre : T m ω ∈ φ ⁻¹' Iic u := by simp [φ, u]
    have h1_le_mark : (1 : ℝ≥0∞) ≤ markedSubprocess X T y ω (φ ⁻¹' Iic u) := by
      rw [markedSubprocess_apply X T y ω (hφ_meas measurableSet_Iic)]
      have hm_set : m ∈ {n : ℕ | X n ω = y ∧ T n ω ∈ φ ⁻¹' Iic u} := ⟨hm, hmem_pre⟩
      calc (1 : ℝ≥0∞) =
          {n : ℕ | X n ω = y ∧ T n ω ∈ φ ⁻¹' Iic u}.indicator (fun _ => (1 : ℝ≥0∞)) m :=
            (Set.indicator_of_mem hm_set (fun _ => (1 : ℝ≥0∞))).symm
        _ ≤ ∑' n : ℕ,
          {n : ℕ | X n ω = y ∧ T n ω ∈ φ ⁻¹' Iic u}.indicator (fun _ => (1 : ℝ≥0∞)) n :=
            le_tsum (f := fun n : ℕ =>
              {n : ℕ | X n ω = y ∧ T n ω ∈ φ ⁻¹' Iic u}.indicator (fun _ => (1 : ℝ≥0∞)) n) m
    have h1_le_dil : (1 : ℝ≥0∞) ≤ dilatedSubprocess Q P X T y ω (Iic u) := by
      rw [dilatedSubprocess_def, Measure.map_apply hφ_meas measurableSet_Iic]
      exact h1_le_mark
    have hocc_le : (dilatedSubprocess Q P X T y ω).occurrenceTime 0 ≤ (u : ℝ≥0∞) :=
      (Measure.occurrenceTime_le_iff _ 0 u).mpr (by simpa using h1_le_dil)
    have hW_le_u : firstDilatedArrival Q P X T y ω ≤ (u : ℝ) := by
      rw [firstDilatedArrival_def]
      have htr := ENNReal.toReal_mono ENNReal.coe_ne_top hocc_le
      simpa using htr
    linarith [hu_coe]
  change ∫⁻ ω in (fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x}, _ ∂μ = _
  rw [setLIntegral_congr_fun_ae (hwin_meas (MeasurableSet.singleton x)) hae_zero]
  have hmax0 : max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr hR)
  simp [hmax0]

private lemma lintegral_fiber_count_mem_P_diff_Q
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ)
    {x y : α} (hx : x ∈ Q.support) (_hyP : y ∈ P.support) (hyQ : y ∉ Q.support) :
    ∫⁻ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
      markedSubprocess X T y ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω)) ∂μ =
      ENNReal.ofReal
        ((Q x).toReal *
          ((P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  have hT_meas := measurable_arrivals hT
  have hI_meas := measurable_poissonRaceIndex_of_hsub hsub hX_meas hX_indep hX_law hT hXT_indep
  have hwin_meas := measurable_comp_nat_sub_one hX_meas hI_meas
  have hae_win := ae_winner_eq_iff_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep
  have hQy0 : Q y = 0 := by
    by_contra hne
    exact hyQ ((PMF.mem_support_iff Q y).mpr hne)
  have hRy0 : likelihoodRatio Q P y = 0 := by
    rw [likelihoodRatio_def, hQy0]; simp
  have hRx_pos : 0 < likelihoodRatio Q P x := likelihoodRatio_pos hsub hx
  let Wsub : Ω → (Q.support → ℝ) := fun ω z => firstDilatedArrival Q P X T z.1 ω
  let hx' : Q.support := ⟨x, hx⟩
  let Eall : Set (Q.support → ℝ) := {w | ∀ z : Q.support, z ≠ hx' → w hx' < w z}
  have hW_meas : ∀ z : Q.support, Measurable (Wsub · z) :=
    fun z => measurable_firstDilatedArrival Q P hX_meas hT_meas z.1
  have hW_all_meas : Measurable Wsub := Measurable.of_eval hW_meas
  have hNy_meas : Measurable (markedSubprocess X T y) :=
    measurable_markedSubprocess hX_meas hT_meas y
  have hEall_meas : MeasurableSet Eall := by
    have hEq : Eall = ⋂ (z : Q.support) (_ : z ≠ hx'), {w : Q.support → ℝ | w hx' < w z} := by
      ext w; simp [Eall]
    rw [hEq]
    exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply hx') (measurable_pi_apply z)
  have hInd_all := markedSubprocess_iIndepFun hX_meas hX_indep hX_law hT hXT_indep
  have hInd_W_Ny : IndepFun Wsub (markedSubprocess X T y) μ := by
    have hdisj : Disjoint Q.support.toFinset ({y} : Finset α) :=
      Finset.disjoint_singleton_right.mpr (by simp [hyQ])
    have hfin := hInd_all.indepFun_finset Q.support.toFinset {y} hdisj
      (fun z => measurable_markedSubprocess hX_meas hT_meas z)
    let g₁ : (Q.support.toFinset → Measure ℝ≥0) → (Q.support → ℝ) := fun f z =>
      (((f ⟨z.1, Set.mem_toFinset.mpr z.2⟩).map
        (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P z.1))).occurrenceTime
        0).toReal
    have hg₁ : Measurable g₁ := by
      refine Measurable.of_eval fun z => ?_
      have hφ_meas :
          Measurable (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P z.1)) :=
        by fun_prop
      exact ENNReal.measurable_toReal.comp
        ((Measure.measurable_occurrenceTime 0).comp
          ((Measure.measurable_map _ hφ_meas).comp (measurable_pi_apply _)))
    let g₂ : (({y} : Finset α) → Measure ℝ≥0) → Measure ℝ≥0 :=
      fun f => f ⟨y, Finset.mem_singleton_self y⟩
    have hg₂ : Measurable g₂ := measurable_pi_apply _
    have hcomp := hfin.comp hg₁ hg₂
    have h1 : g₁ ∘ (fun ω (i : Q.support.toFinset) => markedSubprocess X T i.1 ω) = Wsub := by
      ext ω z; simp [g₁, Wsub, firstDilatedArrival_def, dilatedSubprocess_def]
    have h2 : g₂ ∘ (fun ω (i : ({y} : Finset α)) => markedSubprocess X T i.1 ω) =
        markedSubprocess X T y := rfl
    rwa [h1, h2] at hcomp
  have hae_integrand :
      ((fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x}).indicator
          (fun ω => markedSubprocess X T y ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω))) =ᵐ[μ]
        fun ω => Eall.indicator
          (fun w => markedSubprocess X T y ω (Iio (Real.toNNReal (w hx' * likelihoodRatio Q P x))))
          (Wsub ω) := by
    filter_upwards [hae_win] with ω hwin
    by_cases hxwin : X (poissonRaceIndex Q P X T ω - 1) ω = x
    · have hwE : Wsub ω ∈ Eall := by
        intro z hz
        exact (hwin x hx).1.mp hxwin z.1 z.2 (fun heq => hz (Subtype.ext heq))
      have hT_eq : (T (poissonRaceIndex Q P X T ω - 1) ω : ℝ) =
          Wsub ω hx' * likelihoodRatio Q P x := (hwin x hx).2 hxwin
      have hT_nn : T (poissonRaceIndex Q P X T ω - 1) ω =
          Real.toNNReal (Wsub ω hx' * likelihoodRatio Q P x) := by
        rw [← hT_eq, Real.toNNReal_coe]
      have hmem1 : ω ∈ ((fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x}) := hxwin
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hwE, hT_nn]
    · have hwE : Wsub ω ∉ Eall := by
        intro hw
        refine hxwin ((hwin x hx).1.mpr fun z hz hzx => ?_)
        exact hw ⟨z, hz⟩ (fun heq => hzx (congrArg Subtype.val heq))
      have hmem1 : ω ∉ ((fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x}) := hxwin
      rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hwE]
  change ∫⁻ ω in (fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x}, _ ∂μ = _
  rw [← lintegral_indicator (hwin_meas (MeasurableSet.singleton x)),
    lintegral_congr_ae hae_integrand]
  let Φ : (Q.support → ℝ) × Measure ℝ≥0 → ℝ≥0∞ := fun p =>
    Eall.indicator
      (fun w => p.2 (Iio (Real.toNNReal (w hx' * likelihoodRatio Q P x)))) p.1
  have hΦ_meas : Measurable Φ := by
    have hB_meas : Measurable (fun p : (Q.support → ℝ) × Measure ℝ≥0 =>
        Real.toNNReal (p.1 hx' * likelihoodRatio Q P x)) := by
      have h1 : Measurable (fun p : (Q.support → ℝ) × Measure ℝ≥0 =>
          p.1 hx' * likelihoodRatio Q P x) :=
        ((measurable_pi_apply hx').comp measurable_fst).mul measurable_const
      exact h1.real_toNNReal
    have heval_meas := measurable_eval_Iio measurable_snd hB_meas
    exact heval_meas.indicator (measurable_fst hEall_meas)
  have hmap_prod : μ.map (fun ω => (Wsub ω, markedSubprocess X T y ω)) =
      (μ.map Wsub).prod (μ.map (markedSubprocess X T y)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hW_all_meas.aemeasurable
      hNy_meas.aemeasurable).mp hInd_W_Ny
  have : Fintype Q.support := Fintype.ofFinite Q.support
  have hW_law : μ.map Wsub =
      Measure.pi (fun z : Q.support => expMeasure (Q z.1).toReal) := by
    have hpi :=
      (iIndepFun_firstDilatedArrival (Q := Q)
        hX_meas hX_indep hX_law hT hXT_indep).map_fun_eq_pi_map
      (fun z => (hW_meas z).aemeasurable)
    refine hpi.trans ?_
    congr 1; funext z
    exact (hasLaw_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep z.2).map_eq
  have : SigmaFinite (μ.map (markedSubprocess X T y)) := by
    have : IsProbabilityMeasure (μ.map (markedSubprocess X T y)) :=
      (Measure.isProbabilityMeasure_map_iff hNy_meas.aemeasurable).mpr inferInstance
    infer_instance
  have hPRM_y := markedSubprocess_isPoissonRandomMeasure hX_meas hX_indep hX_law hT hXT_indep y
  have hPRM_y' : IsPoissonRandomMeasure μ (markedSubprocess X T y)
      (((P y).toNNReal : ℝ≥0∞) • nnvolume) := by
    simpa [ENNReal.coe_toNNReal (P.apply_ne_top y)] using hPRM_y
  have hr_pos : ∀ z : Q.support, 0 < (Q z.1).toReal := fun z =>
    ENNReal.toReal_pos ((PMF.mem_support_iff Q z.1).mp z.2) (Q.apply_ne_top z.1)
  have hsum_supp_one : (∑ z : Q.support, (Q z.1).toReal) = 1 := by
    convert sum_pmf_support_toReal Q
  calc ∫⁻ ω, Φ (Wsub ω, markedSubprocess X T y ω) ∂μ
    _ = ∫⁻ p, Φ p ∂(μ.map (fun ω => (Wsub ω, markedSubprocess X T y ω))) :=
        (lintegral_map hΦ_meas (hW_all_meas.prodMk hNy_meas)).symm
    _ = ∫⁻ w, ∫⁻ ν, Φ (w, ν) ∂(μ.map (markedSubprocess X T y)) ∂(μ.map Wsub) := by
        rw [hmap_prod, lintegral_prod _ hΦ_meas.aemeasurable]
    _ = ∫⁻ w, Eall.indicator
          (fun w => ENNReal.ofReal ((P y).toReal * likelihoodRatio Q P x * w hx')) w
          ∂(Measure.pi (fun z : Q.support => expMeasure (Q z.1).toReal)) := by
        rw [hW_law]
        congr 1 with w
        by_cases hw : w ∈ Eall
        · simp only [Φ, Set.indicator_of_mem hw]
          let b : ℝ≥0 := Real.toNNReal (w hx' * likelihoodRatio Q P x)
          rw [lintegral_map (Measure.measurable_coe measurableSet_Iio) hNy_meas,
            lintegral_prm_Iio hPRM_y' b]
          rcases le_or_gt 0 (w hx') with hnonneg | hneg
          · have hb_coe : (b : ℝ≥0∞) = ENNReal.ofReal (w hx' * likelihoodRatio Q P x) := by
              rw [← ENNReal.ofReal_coe_nnreal,
                Real.coe_toNNReal _ (mul_nonneg hnonneg hRx_pos.le)]
            have hPy_coe : (((P y).toNNReal : ℝ≥0∞)) = ENNReal.ofReal (P y).toReal := by
              rw [ENNReal.coe_toNNReal (P.apply_ne_top y), ENNReal.ofReal_toReal (P.apply_ne_top y)]
            rw [hb_coe, hPy_coe, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
            congr 1
            ring
          · have hb0 : b = 0 :=
              Real.toNNReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hneg.le hRx_pos.le)
            have hrhs0 : (P y).toReal * likelihoodRatio Q P x * w hx' ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ENNReal.toReal_nonneg hRx_pos.le) hneg.le
            simp [hb0, ENNReal.ofReal_of_nonpos hrhs0]
        · simp [Φ, hw]
    _ = ENNReal.ofReal
          ((Q x).toReal * ((P y).toReal * likelihoodRatio Q P x) /
            (∑ z : Q.support, (Q z.1).toReal) ^ 2) :=
        lintegral_expMeasure_prod_tail_mul_id (fun z : Q.support => (Q z.1).toReal) hr_pos hx'
          ((P y).toReal * likelihoodRatio Q P x)
          (mul_nonneg ENNReal.toReal_nonneg hRx_pos.le)
    _ = ENNReal.ofReal
          ((Q x).toReal *
          ((P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0)) := by
        rw [hsum_supp_one, hRy0, sub_zero, max_eq_left hRx_pos.le]
        simp

private lemma lintegral_fiber_count_mem_Q_gt_ratio
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ)
    {x y : α} (hx : x ∈ Q.support) (hy : y ∈ Q.support)
    (hR : likelihoodRatio Q P y < likelihoodRatio Q P x) :
    ∫⁻ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
      markedSubprocess X T y ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω)) ∂μ =
      ENNReal.ofReal
        ((Q x).toReal *
          ((P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype Q.support := Fintype.ofFinite Q.support
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  have hT_meas := measurable_arrivals hT
  have hI_meas := measurable_poissonRaceIndex_of_hsub hsub hX_meas hX_indep hX_law hT hXT_indep
  have hwin_meas := measurable_comp_nat_sub_one hX_meas hI_meas
  have hae_win := ae_winner_eq_iff_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep
  have hyx : y ≠ x := fun h => by subst h; exact lt_irrefl _ hR
  have hRx_pos : 0 < likelihoodRatio Q P x := likelihoodRatio_pos hsub hx
  have hRy_pos : 0 < likelihoodRatio Q P y := likelihoodRatio_pos hsub hy
  have hQx_pos : 0 < (Q x).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff Q x).mp hx) (Q.apply_ne_top x)
  have hQy_pos : 0 < (Q y).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff Q y).mp hy) (Q.apply_ne_top y)
  have hPy_pos : 0 < (P y).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff P y).mp (hsub hy)) (P.apply_ne_top y)
  let Srem := {z : Q.support // z.1 ≠ x ∧ z.1 ≠ y}
  let Wx : Ω → ℝ := firstDilatedArrival Q P X T x
  let Ny : Ω → Measure ℝ≥0 := markedSubprocess X T y
  let Wrem : Ω → (Srem → ℝ) := fun ω z => firstDilatedArrival Q P X T z.1.1 ω
  have hWx_meas : Measurable Wx := measurable_firstDilatedArrival Q P hX_meas hT_meas x
  have hNy_meas : Measurable Ny := measurable_markedSubprocess hX_meas hT_meas y
  have hWrem_meas : ∀ z : Srem, Measurable (Wrem · z) :=
    fun z => measurable_firstDilatedArrival Q P hX_meas hT_meas z.1.1
  have hWrem_all_meas : Measurable Wrem := Measurable.of_eval hWrem_meas
  have hInd_all := markedSubprocess_iIndepFun hX_meas hX_indep hX_law hT hXT_indep
  have hInd_Wx_Ny : IndepFun Wx Ny μ := by
    have hpair := hInd_all.indepFun hyx.symm
    let φx : Measure ℝ≥0 → ℝ := fun ν =>
      ((ν.map (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x))).occurrenceTime
        0).toReal
    have hφx : Measurable φx := by
      have h1 : Measurable (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x)) :=
        by fun_prop
      exact ENNReal.measurable_toReal.comp
        ((Measure.measurable_occurrenceTime 0).comp (Measure.measurable_map _ h1))
    have hcomp := hpair.comp hφx measurable_id
    have h1 : φx ∘ (fun ω => markedSubprocess X T x ω) = Wx := by
      ext ω; simp [φx, Wx, firstDilatedArrival_def, dilatedSubprocess_def]
    rwa [h1] at hcomp
  have hInd_pair_rem : IndepFun (fun ω => (Wx ω, Ny ω)) Wrem μ := by
    let S₁ : Finset α := {x, y}
    let S₂ : Finset α := Q.support.toFinset \ {x, y}
    have hdisj : Disjoint S₁ S₂ := disjoint_sdiff_self_right
    have hfin := hInd_all.indepFun_finset S₁ S₂ hdisj
      (fun z => measurable_markedSubprocess hX_meas hT_meas z)
    let g₁ : (S₁ → Measure ℝ≥0) → ℝ × Measure ℝ≥0 := fun f =>
      ((((f ⟨x, by simp [S₁]⟩).map
          (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x))).occurrenceTime
          0).toReal,
        f ⟨y, by simp [S₁]⟩)
    have hg₁ : Measurable g₁ := by
      have h1 : Measurable (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x)) :=
        by fun_prop
      have hm1 : Measurable (fun f : S₁ → Measure ℝ≥0 =>
          (((f ⟨x, by simp [S₁]⟩).map
            (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x))).occurrenceTime
            0).toReal) :=
        ENNReal.measurable_toReal.comp
          ((Measure.measurable_occurrenceTime 0).comp
            ((Measure.measurable_map _ h1).comp (measurable_pi_apply _)))
      exact hm1.prodMk (measurable_pi_apply _)
    let g₂ : (S₂ → Measure ℝ≥0) → (Srem → ℝ) := fun f z =>
      (((f ⟨z.1.1, Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr z.1.2, by
        simp [z.2.1, z.2.2]⟩⟩).map
        (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P z.1.1))).occurrenceTime
        0).toReal
    have hg₂ : Measurable g₂ := by
      refine Measurable.of_eval fun z => ?_
      have h1 : Measurable (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P z.1.1)) :=
        by fun_prop
      exact ENNReal.measurable_toReal.comp
        ((Measure.measurable_occurrenceTime 0).comp
          ((Measure.measurable_map _ h1).comp (measurable_pi_apply _)))
    have hcomp := hfin.comp hg₁ hg₂
    have h1 : g₁ ∘ (fun ω (i : S₁) => markedSubprocess X T i.1 ω) = fun ω => (Wx ω, Ny ω) := by
      ext ω <;> simp [g₁, Wx, Ny, firstDilatedArrival_def, dilatedSubprocess_def]
    have h2 : g₂ ∘ (fun ω (i : S₂) => markedSubprocess X T i.1 ω) = Wrem := by
      ext ω z; simp [g₂, Wrem, firstDilatedArrival_def, dilatedSubprocess_def]
    rwa [h1, h2] at hcomp
  have hPRM_y := markedSubprocess_isPoissonRandomMeasure hX_meas hX_indep hX_law hT hXT_indep y
  have hPRM_y' : IsPoissonRandomMeasure μ Ny (((P y).toNNReal : ℝ≥0∞) • nnvolume) := by
    simpa [Ny, ENNReal.coe_toNNReal (P.apply_ne_top y)] using hPRM_y
  have : IsFiniteMeasureOnCompacts (((P y).toNNReal : ℝ≥0∞) • nnvolume) := by
    have : IsLocallyFiniteMeasure (((P y).toNNReal : ℝ≥0∞) • nnvolume) :=
      nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
    infer_instance
  have hDil_y :=
    isPoissonRandomMeasure_dilatedSubprocess hsub hX_meas hX_indep hX_law hT hXT_indep hy
  have hDil_y' : IsPoissonRandomMeasure μ (dilatedSubprocess Q P X T y)
      (((Q y).toNNReal : ℝ≥0∞) • nnvolume) := by
    simpa [ENNReal.coe_toNNReal (Q.apply_ne_top y)] using hDil_y
  have : IsFiniteMeasureOnCompacts (((Q y).toNNReal : ℝ≥0∞) • nnvolume) := by
    have : IsLocallyFiniteMeasure (((Q y).toNNReal : ℝ≥0∞) • nnvolume) :=
      nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
    infer_instance
  have hQy_nn_pos : (0 : ℝ≥0) < (Q y).toNNReal :=
    ENNReal.toNNReal_pos ((PMF.mem_support_iff Q y).mp hy) (Q.apply_ne_top y)
  have hae_Dil_fin : ∀ᵐ ω ∂μ, (dilatedSubprocess Q P X T y ω).occurrenceTime 0 < ∞ := by
    filter_upwards [hDil_y'.ae_forall_occurrenceTime_pos_lt_top hQy_nn_pos] with ω hω
    exact (hω 0).2
  have hae_Wx_pos : ∀ᵐ ω ∂μ, 0 < Wx ω :=
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
      (hasLaw_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep hx)
  let F : (ℝ × Measure ℝ≥0) × (Srem → ℝ) → ℝ≥0∞ := fun q =>
    if 0 < q.1.1 ∧
        ((Real.toNNReal (q.1.1 * likelihoodRatio Q P y) : ℝ≥0∞) < q.1.2.occurrenceTime 0) ∧
        (∀ z : Srem, q.1.1 < q.2 z) then
      q.1.2 (Iio (Real.toNNReal (q.1.1 * likelihoodRatio Q P x)))
    else
      0
  have hF_meas : Measurable F := by
    let p₁ : (ℝ × Measure ℝ≥0) × (Srem → ℝ) → ℝ := fun q => q.1.1
    let p₂ : (ℝ × Measure ℝ≥0) × (Srem → ℝ) → Measure ℝ≥0 := fun q => q.1.2
    let p₃ : (ℝ × Measure ℝ≥0) × (Srem → ℝ) → (Srem → ℝ) := fun q => q.2
    have hp₁ : Measurable p₁ := measurable_fst.comp measurable_fst
    have hp₂ : Measurable p₂ := measurable_snd.comp measurable_fst
    have hp₃ : Measurable p₃ := measurable_snd
    have hc1 : MeasurableSet {q | 0 < p₁ q} := measurableSet_lt measurable_const hp₁
    have hc2 : MeasurableSet
        {q | (Real.toNNReal (p₁ q * likelihoodRatio Q P y) : ℝ≥0∞) < (p₂ q).occurrenceTime 0} :=
      measurableSet_lt
        (measurable_coe_nnreal_ennreal.comp (hp₁.mul measurable_const).real_toNNReal)
        ((Measure.measurable_occurrenceTime 0).comp hp₂)
    have hc3 : MeasurableSet {q | ∀ z : Srem, p₁ q < p₃ q z} := by
      have heq : {q | ∀ z : Srem, p₁ q < p₃ q z} = ⋂ z : Srem, {q | p₁ q < p₃ q z} := by
        ext q; simp
      rw [heq]
      exact MeasurableSet.iInter fun z => measurableSet_lt hp₁ ((measurable_pi_apply z).comp hp₃)
    have hB : Measurable (fun q => Real.toNNReal (p₁ q * likelihoodRatio Q P x)) :=
      (hp₁.mul measurable_const).real_toNNReal
    exact Measurable.ite (hc1.inter (hc2.inter hc3)) (measurable_eval_Iio hp₂ hB) measurable_const
  have hae_F :
      ((fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x}).indicator
          (fun ω => Ny ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω))) =ᵐ[μ]
        fun ω => F ((Wx ω, Ny ω), Wrem ω) := by
    filter_upwards [hae_win, hae_Dil_fin, hae_Wx_pos,
      hPRM_y'.ae_isLocallyFiniteMeasure, hDil_y'.ae_isLocallyFiniteMeasure]
      with ω hwin hDil_fin hWx_pos hlf_Ny hlf_Dil
    have : IsLocallyFiniteMeasure (Ny ω) := hlf_Ny
    have : IsLocallyFiniteMeasure (dilatedSubprocess Q P X T y ω) := hlf_Dil
    have hWy_iff : Wx ω < firstDilatedArrival Q P X T y ω ↔
        (Real.toNNReal (Wx ω * likelihoodRatio Q P y) : ℝ≥0∞) < (Ny ω).occurrenceTime 0 := by
      let s₀ : ℝ≥0 := Real.toNNReal (Wx ω)
      let a₀ : ℝ≥0 := Real.toNNReal (Wx ω * likelihoodRatio Q P y)
      let φy : ℝ≥0 → ℝ≥0 := fun t => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P y)
      have hφy_meas : Measurable φy := by fun_prop
      have hpre_s₀ : φy ⁻¹' Iic s₀ = Iic a₀ := by
        ext u
        simp only [φy, s₀, a₀, mem_preimage, mem_Iic, Real.toNNReal_le_iff_le_coe]
        rw [Real.coe_toNNReal _ hWx_pos.le,
          Real.le_toNNReal_iff_coe_le (mul_nonneg hWx_pos.le hRy_pos.le)]
        exact div_le_iff₀ hRy_pos
      have hW_iff1 : Wx ω < firstDilatedArrival Q P X T y ω ↔
          (s₀ : ℝ≥0∞) < (dilatedSubprocess Q P X T y ω).occurrenceTime 0 := by
        rw [firstDilatedArrival_def, ← ENNReal.coe_toNNReal hDil_fin.ne]
        change Wx ω < ((dilatedSubprocess Q P X T y ω).occurrenceTime 0).toNNReal ↔ _
        rw [ENNReal.coe_lt_coe]
        dsimp [s₀]
        constructor
        · intro hlt
          exact (Real.toNNReal_lt_iff_lt_coe hWx_pos.le).mpr hlt
        · intro hlt
          exact (Real.toNNReal_lt_iff_lt_coe hWx_pos.le).mp hlt
      rw [hW_iff1, ← not_le, (dilatedSubprocess Q P X T y ω).occurrenceTime_le_iff 0 s₀,
        dilatedSubprocess_def, Measure.map_apply hφy_meas measurableSet_Iic, hpre_s₀,
        ← (Ny ω).occurrenceTime_le_iff 0 a₀, not_le]
    by_cases hxwin : X (poissonRaceIndex Q P X T ω - 1) ω = x
    · have hall := (hwin x hx).1.mp hxwin
      have hcond : 0 < Wx ω ∧
          ((Real.toNNReal (Wx ω * likelihoodRatio Q P y) : ℝ≥0∞) < (Ny ω).occurrenceTime 0) ∧
          (∀ z : Srem, Wx ω < Wrem ω z) :=
        ⟨hWx_pos, hWy_iff.mp (hall y hy hyx), fun z => hall z.1.1 z.1.2 z.2.1⟩
      have hT_eq : (T (poissonRaceIndex Q P X T ω - 1) ω : ℝ) =
          Wx ω * likelihoodRatio Q P x := (hwin x hx).2 hxwin
      have hT_nn : T (poissonRaceIndex Q P X T ω - 1) ω =
          Real.toNNReal (Wx ω * likelihoodRatio Q P x) := by
        rw [← hT_eq, Real.toNNReal_coe]
      have hmem1 : ω ∈ ((fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x}) := hxwin
      rw [Set.indicator_of_mem hmem1, hT_nn]
      exact (ite_eq_left hcond).symm
    · have hnot_all : ¬ (∀ z ∈ Q.support, z ≠ x → Wx ω < firstDilatedArrival Q P X T z ω) :=
        fun h => hxwin ((hwin x hx).1.mpr h)
      have hnot_cond : ¬ (0 < Wx ω ∧
          ((Real.toNNReal (Wx ω * likelihoodRatio Q P y) : ℝ≥0∞) < (Ny ω).occurrenceTime 0) ∧
          (∀ z : Srem, Wx ω < Wrem ω z)) := by
        rintro ⟨_, hWy_lt, hrem⟩
        refine hnot_all fun z hz hzx => ?_
        by_cases hzy : z = y
        · subst hzy; exact hWy_iff.mpr hWy_lt
        · exact hrem ⟨⟨z, hz⟩, hzx, hzy⟩
      have hmem1 : ω ∉ ((fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x}) := hxwin
      rw [Set.indicator_of_notMem hmem1]
      exact (ite_eq_right hnot_cond).symm
  change ∫⁻ ω in (fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x}, _ ∂μ = _
  rw [← lintegral_indicator (hwin_meas (MeasurableSet.singleton x)), lintegral_congr_ae hae_F]
  have hmap_all : μ.map (fun ω => ((Wx ω, Ny ω), Wrem ω)) =
      ((expMeasure (Q x).toReal).prod (μ.map Ny)).prod
        (Measure.pi (fun z : Srem => expMeasure (Q z.1.1).toReal)) := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hWx_meas.prodMk hNy_meas).aemeasurable
      hWrem_all_meas.aemeasurable).mp hInd_pair_rem
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hWx_meas.aemeasurable
      hNy_meas.aemeasurable).mp hInd_Wx_Ny
    have hWx_law := (hasLaw_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep hx).map_eq
    have hWrem_law : μ.map Wrem = Measure.pi (fun z : Srem => expMeasure (Q z.1.1).toReal) := by
      have hW_all_ind := iIndepFun_firstDilatedArrival (Q := Q) hX_meas hX_indep hX_law hT hXT_indep
      have hrem_ind := hW_all_ind.precomp (g := fun z : Srem => z.1) Subtype.val_injective
      have hpi := hrem_ind.map_fun_eq_pi_map (fun z => (hWrem_meas z).aemeasurable)
      refine hpi.trans ?_
      congr 1; funext z
      exact (hasLaw_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep z.1.2).map_eq
    rw [h1, h2, hWx_law, hWrem_law]
  have : SigmaFinite (μ.map Ny) := by
    have : IsProbabilityMeasure (μ.map Ny) :=
      (Measure.isProbabilityMeasure_map_iff hNy_meas.aemeasurable).mpr inferInstance
    infer_instance
  have : IsProbabilityMeasure (expMeasure (Q x).toReal) := isProbabilityMeasure_expMeasure hQx_pos
  have : ∀ z : Srem, SigmaFinite (expMeasure (Q z.1.1).toReal) := fun z => by
    have : IsProbabilityMeasure (expMeasure (Q z.1.1).toReal) :=
      isProbabilityMeasure_expMeasure
        (ENNReal.toReal_pos ((PMF.mem_support_iff Q z.1.1).mp z.1.2) (Q.apply_ne_top z.1.1))
    infer_instance
  have : SigmaFinite (Measure.pi (fun z : Srem => expMeasure (Q z.1.1).toReal)) := inferInstance
  let Rrem : ℝ := ∑ z : Srem, (Q z.1.1).toReal
  have hRsum_one : (Q x).toReal + (Q y).toReal + Rrem = 1 := by
    have htot : (∑ z : Q.support, (Q z.1).toReal) = 1 := by
      convert sum_pmf_support_toReal Q
    let hx' : Q.support := ⟨x, hx⟩
    let hy' : Q.support := ⟨y, hy⟩
    have hne' : hy' ≠ hx' := fun h => hyx (congrArg Subtype.val h)
    have h1 := Finset.add_sum_erase Finset.univ (fun z : Q.support => (Q z.1).toReal)
      (Finset.mem_univ hx')
    have h2 := Finset.add_sum_erase (Finset.univ.erase hx')
      (fun z : Q.support => (Q z.1).toReal) (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ hy'⟩)
    have h3 : Rrem = ∑ z ∈ (Finset.univ.erase hx').erase hy', (Q z.1).toReal :=
      (Finset.sum_subtype ((Finset.univ.erase hx').erase hy')
        (p := fun z : Q.support => z.1 ≠ x ∧ z.1 ≠ y)
        (fun z => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, hx', hy']
          exact ⟨fun ⟨hzy, hzx⟩ => ⟨fun h => hzx (Subtype.ext h), fun h => hzy (Subtype.ext h)⟩,
            fun ⟨hzx, hzy⟩ => ⟨fun h => hzy (congrArg Subtype.val h),
              fun h => hzx (congrArg Subtype.val h)⟩⟩)
        (fun z : Q.support => (Q z.1).toReal)).symm
    linarith
  have hpdf_meas : ∀ rate : ℝ, Measurable (exponentialPDF rate) :=
    fun rate => (measurable_exponentialPDFReal rate).ennreal_ofReal
  calc ∫⁻ ω, F ((Wx ω, Ny ω), Wrem ω) ∂μ
    _ = ∫⁻ q, F q ∂(μ.map (fun ω => ((Wx ω, Ny ω), Wrem ω))) :=
        (lintegral_map hF_meas ((hWx_meas.prodMk hNy_meas).prodMk hWrem_all_meas)).symm
    _ = ∫⁻ p : ℝ × Measure ℝ≥0, ∫⁻ w : Srem → ℝ, F (p, w)
          ∂(Measure.pi (fun z : Srem => expMeasure (Q z.1.1).toReal))
          ∂((expMeasure (Q x).toReal).prod (μ.map Ny)) := by
        rw [hmap_all, lintegral_prod _ hF_meas.aemeasurable]
    _ = ∫⁻ s : ℝ, ∫⁻ ν : Measure ℝ≥0, ∫⁻ w : Srem → ℝ, F ((s, ν), w)
          ∂(Measure.pi (fun z : Srem => expMeasure (Q z.1.1).toReal))
          ∂(μ.map Ny) ∂(expMeasure (Q x).toReal) := by
        rw [lintegral_prod]
        exact (hF_meas.aemeasurable.lintegral_prod_right')
    _ = ∫⁻ s : ℝ,
          {s : ℝ | 0 < s}.indicator (fun s =>
            ENNReal.ofReal (Real.exp (-(((Q y).toReal + Rrem) * s))) *
            ENNReal.ofReal (s * (P y).toReal * (likelihoodRatio Q P x - likelihoodRatio Q P y))) s
          ∂(expMeasure (Q x).toReal) := by
        congr 1 with s
        by_cases hs : 0 < s
        · have hmem_s : s ∈ ({s : ℝ | 0 < s} : Set ℝ) := hs
          rw [Set.indicator_of_mem hmem_s]
          let a : ℝ≥0 := Real.toNNReal (s * likelihoodRatio Q P y)
          let b : ℝ≥0 := Real.toNNReal (s * likelihoodRatio Q P x)
          have hab : a ≤ b := Real.toNNReal_le_toNNReal
            (mul_le_mul_of_nonneg_left hR.le hs.le)
          have hWrem_int : ∀ ν : Measure ℝ≥0,
              ∫⁻ w : Srem → ℝ, F ((s, ν), w)
                ∂(Measure.pi (fun z : Srem => expMeasure (Q z.1.1).toReal)) =
              {ν : Measure ℝ≥0 | (a : ℝ≥0∞) < ν.occurrenceTime 0}.indicator
                (fun ν => ν (Iio b)) ν *
                ENNReal.ofReal (Real.exp (-(Rrem * s))) := by
            intro ν
            by_cases hν : (a : ℝ≥0∞) < ν.occurrenceTime 0
            · have hE_eq : {w : Srem → ℝ | ∀ z : Srem, s < w z} =
                  Set.univ.pi (fun _ : Srem => Ioi s) := by ext w; simp
              have hfun_w : (fun w : Srem → ℝ => F ((s, ν), w)) =
                  (Set.univ.pi (fun _ : Srem => Ioi s)).indicator
                    (fun _ => ν (Iio b)) := by
                ext w
                by_cases hw : w ∈ Set.univ.pi (fun _ : Srem => Ioi s)
                · have hw' : ∀ z : Srem, s < w z := by simpa using hw
                  rw [Set.indicator_of_mem hw]
                  exact ite_eq_left ⟨hs, hν, hw'⟩
                · have hw' : ¬ (∀ z : Srem, s < w z) := by simpa using hw
                  rw [Set.indicator_of_notMem hw]
                  exact ite_eq_right fun h => hw' h.2.2
              have hpi_meas : MeasurableSet (Set.univ.pi (fun _ : Srem => Ioi s)) :=
                MeasurableSet.univ_pi fun _ => measurableSet_Ioi
              rw [hfun_w, lintegral_indicator_const hpi_meas, Measure.pi_pi,
                Set.indicator_of_mem hν]
              congr 1
              have hterm : ∀ z : Srem, (expMeasure (Q z.1.1).toReal) (Ioi s) =
                  ENNReal.ofReal (Real.exp (-((Q z.1.1).toReal * s))) := by
                intro z
                have hQz : 0 < (Q z.1.1).toReal :=
                  ENNReal.toReal_pos ((PMF.mem_support_iff Q z.1.1).mp z.1.2) (Q.apply_ne_top z.1.1)
                rw [TauCeti.Probability.measure_Ioi_expMeasure hQz s,
                  ite_eq_left hs.le]
              simp_rw [hterm]
              rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum]
              congr 2
              simp_rw [← neg_mul]
              rw [← Finset.sum_mul, Finset.sum_neg_distrib]
            · have hfun_w : (fun w : Srem → ℝ => F ((s, ν), w)) = fun _ => 0 := by
                ext w; exact ite_eq_right fun h => hν h.2.1
              rw [hfun_w, lintegral_zero, Set.indicator_of_notMem hν, zero_mul]
          simp_rw [hWrem_int]
          have hmeas_ind_ν : Measurable
              ({ν : Measure ℝ≥0 | (a : ℝ≥0∞) < ν.occurrenceTime 0}.indicator
                (fun ν => ν (Iio b))) :=
            (Measure.measurable_coe measurableSet_Iio).indicator
              (measurableSet_lt measurable_const (Measure.measurable_occurrenceTime 0))
          rw [lintegral_mul_const _ hmeas_ind_ν,
            lintegral_map hmeas_ind_ν hNy_meas]
          change (∫⁻ ω, {ω | (a : ℝ≥0∞) < (Ny ω).occurrenceTime 0}.indicator
              (fun ω => Ny ω (Iio b)) ω ∂μ) * ENNReal.ofReal (Real.exp (-(Rrem * s))) = _
          rw [lintegral_indicator_gt_occurrenceTime_zero_prm_Iio hPRM_y' a b]
          have ha_coe : (a : ℝ) = s * likelihoodRatio Q P y :=
            Real.coe_toNNReal _ (mul_nonneg hs.le hRy_pos.le)
          have hb_coe : (b : ℝ) = s * likelihoodRatio Q P x :=
            Real.coe_toNNReal _ (mul_nonneg hs.le hRx_pos.le)
          have hPy_coe : (((P y).toNNReal : ℝ≥0∞)) = ENNReal.ofReal (P y).toReal := by
            rw [ENNReal.coe_toNNReal (P.apply_ne_top y), ENNReal.ofReal_toReal (P.apply_ne_top y)]
          have hba_coe : ((b : ℝ≥0∞) - a) =
              ENNReal.ofReal (s * (likelihoodRatio Q P x - likelihoodRatio Q P y)) := by
            rw [← ENNReal.coe_sub, ← ENNReal.ofReal_coe_nnreal,
              NNReal.coe_sub hab, hb_coe, ha_coe]
            congr 1
            ring
          have hexp_y : ((P y).toNNReal : ℝ) * (a : ℝ) = (Q y).toReal * s := by
            have hP_toNN : ((P y).toNNReal : ℝ) = (P y).toReal := rfl
            rw [hP_toNN, ha_coe, likelihoodRatio_def]
            have hmul : (P y).toReal * ((Q y).toReal / (P y).toReal) = (Q y).toReal :=
              mul_div_cancel₀ _ hPy_pos.ne'
            calc (P y).toReal * (s * ((Q y).toReal / (P y).toReal))
              _ = ((P y).toReal * ((Q y).toReal / (P y).toReal)) * s := by ring
              _ = (Q y).toReal * s := by rw [hmul]
          have hPy_coe' : (((P y).toNNReal : ℝ≥0∞)) = ENNReal.ofReal (P y).toReal := hPy_coe
          have hba_coe' : ((b : ℝ≥0∞) - a) =
              ENNReal.ofReal (s * (likelihoodRatio Q P x - likelihoodRatio Q P y)) := hba_coe
          rw [hPy_coe', hba_coe', hexp_y,
            ← ENNReal.ofReal_mul hPy_pos.le,
            ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _)
              (mul_nonneg hPy_pos.le (mul_nonneg hs.le (sub_nonneg.mpr hR.le)))),
            ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          congr 1
          calc Real.exp (-((Q y).toReal * s)) *
                ((P y).toReal * (s * (likelihoodRatio Q P x - likelihoodRatio Q P y))) *
                Real.exp (-(Rrem * s))
            _ = (Real.exp (-((Q y).toReal * s)) * Real.exp (-(Rrem * s))) *
                (s * (P y).toReal * (likelihoodRatio Q P x - likelihoodRatio Q P y)) := by ring
            _ = Real.exp (-((Q y).toReal * s) + -(Rrem * s)) *
                (s * (P y).toReal * (likelihoodRatio Q P x - likelihoodRatio Q P y)) := by
              rw [← Real.exp_add]
            _ = Real.exp (-(((Q y).toReal + Rrem) * s)) *
                (s * (P y).toReal * (likelihoodRatio Q P x - likelihoodRatio Q P y)) := by
              congr 2; ring
        · have hnot_s : s ∉ ({s : ℝ | 0 < s} : Set ℝ) := hs
          rw [Set.indicator_of_notMem hnot_s]
          have hzero_fn : (fun ν : Measure ℝ≥0 => ∫⁻ w : Srem → ℝ, F ((s, ν), w)
              ∂(Measure.pi (fun z : Srem => expMeasure (Q z.1.1).toReal))) = fun _ => 0 := by
            funext ν
            have hF0 : (fun w : Srem → ℝ => F ((s, ν), w)) = fun _ => 0 := by
              funext w; exact ite_eq_right fun h => hs h.1
            rw [hF0, lintegral_zero]
          rw [hzero_fn, lintegral_zero]
    _ = ENNReal.ofReal
          ((Q x).toReal *
          ((P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0)) := by
        let g : ℝ → ℝ≥0∞ := {s : ℝ | 0 < s}.indicator (fun s =>
          ENNReal.ofReal (Real.exp (-(((Q y).toReal + Rrem) * s))) *
          ENNReal.ofReal (s * (P y).toReal * (likelihoodRatio Q P x - likelihoodRatio Q P y)))
        have hg_meas : Measurable g :=
          ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
            (ENNReal.measurable_ofReal.comp (by fun_prop))).indicator measurableSet_Ioi
        rw [TauCeti.Probability.expMeasure_eq_withDensity (Q x).toReal,
          lintegral_withDensity_eq_lintegral_mul _ (hpdf_meas (Q x).toReal) hg_meas]
        let c : ℝ := (Q x).toReal * ((P y).toReal * (likelihoodRatio Q P x - likelihoodRatio Q P y))
        have hc_nonneg : 0 ≤ c :=
          mul_nonneg hQx_pos.le (mul_nonneg hPy_pos.le (sub_nonneg.mpr hR.le))
        have hint_eq : (fun s : ℝ => (exponentialPDF (Q x).toReal * g) s) =
            fun s : ℝ => ENNReal.ofReal c * (exponentialPDF 1 * ENNReal.ofReal) s := by
          ext s
          simp only [Pi.mul_apply]
          by_cases hs : 0 < s
          · have hmem_s : s ∈ ({s : ℝ | 0 < s} : Set ℝ) := hs
            simp only [g, Set.indicator_of_mem hmem_s]
            rw [exponentialPDF_of_nonneg hs.le, exponentialPDF_of_nonneg hs.le,
              ← ENNReal.ofReal_mul (Real.exp_nonneg _),
              ← ENNReal.ofReal_mul (mul_nonneg hQx_pos.le (Real.exp_nonneg _)),
              ← ENNReal.ofReal_mul (mul_nonneg one_pos.le (Real.exp_nonneg _)),
              ← ENNReal.ofReal_mul hc_nonneg]
            congr 1
            have hexp_eq : -((Q x).toReal * s) + -(((Q y).toReal + Rrem) * s) = -(1 * s) := by
              calc -((Q x).toReal * s) + -(((Q y).toReal + Rrem) * s)
                _ = -(((Q x).toReal + (Q y).toReal + Rrem) * s) := by ring
                _ = -(1 * s) := by rw [hRsum_one]
            calc (Q x).toReal * Real.exp (-((Q x).toReal * s)) *
                  (Real.exp (-(((Q y).toReal + Rrem) * s)) *
                    (s * (P y).toReal * (likelihoodRatio Q P x - likelihoodRatio Q P y)))
              _ = c * s * (Real.exp (-((Q x).toReal * s)) *
                  Real.exp (-(((Q y).toReal + Rrem) * s))) := by dsimp [c]; ring
              _ = c * s * Real.exp (-((Q x).toReal * s) + -(((Q y).toReal + Rrem) * s)) := by
                rw [← Real.exp_add]
              _ = c * (1 * Real.exp (-(1 * s)) * s) := by
                rw [hexp_eq]; ring
          · have hnot_s : s ∉ ({s : ℝ | 0 < s} : Set ℝ) := hs
            simp only [g, Set.indicator_of_notMem hnot_s, mul_zero]
            rcases lt_or_eq_of_le (not_lt.mp hs) with hneg | rfl
            · rw [exponentialPDF_of_neg hneg, ENNReal.ofReal_of_nonpos hneg.le, mul_zero, mul_zero]
            · simp
        rw [hint_eq, lintegral_const_mul _ ((hpdf_meas 1).mul ENNReal.measurable_ofReal),
          ← lintegral_withDensity_eq_lintegral_mul _ (hpdf_meas 1) ENNReal.measurable_ofReal,
          ← TauCeti.Probability.expMeasure_eq_withDensity 1,
          lintegral_id_expMeasure_eq one_pos, inv_one, ENNReal.ofReal_one, mul_one,
          max_eq_left (sub_nonneg.mpr hR.le)]

/-- Expected number of arrivals of the mark-`y` subprocess strictly before the winning arrival
time $T_{I-1}$ on the event $\{X_{I-1} = x\}$ ($x \in \mathrm{supp}(Q)$):
$\int_{\{X_{I-1} = x\}} N_y([0, T_{I-1})) \, d\mu = Q(x) P(y) (R(x) - R(y))_+$. -/
theorem lintegral_markedSubprocess_Iio_on_fiber
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ)
    {x : α} (hx : x ∈ Q.support) (y : α) :
    ∫⁻ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
      markedSubprocess X T y ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω)) ∂μ =
      ENNReal.ofReal
        ((Q x).toReal *
          ((P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0)) := by
  by_cases hyP : y ∈ P.support
  · by_cases hyQ : y ∈ Q.support
    · rcases le_or_gt (likelihoodRatio Q P x) (likelihoodRatio Q P y) with hle | hgt
      · exact lintegral_fiber_count_of_mem_Q_le_ratio hsub hX_meas hX_indep hX_law hT hXT_indep
          hx hyQ hle
      · exact lintegral_fiber_count_mem_Q_gt_ratio hsub hX_meas hX_indep hX_law hT hXT_indep
          hx hyQ hgt
    · exact lintegral_fiber_count_mem_P_diff_Q hsub hX_meas hX_indep hX_law hT hXT_indep
        hx hyP hyQ
  · exact lintegral_fiber_count_notMem_P hsub hX_meas hX_indep hX_law hT hXT_indep x hyP

end FiberCounts

end Papers.arxiv_2608_26996
