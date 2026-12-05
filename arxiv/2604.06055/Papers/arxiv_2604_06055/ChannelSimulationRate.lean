module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Spencer Hill, "Singular
   Relative Entropy Coding with Bits-Back Rejection Sampling", arXiv:2604.06055 (v1),
   https://arxiv.org/abs/2604.06055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06055.SingularChannel

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2604_06055.BitsBackCoding
import Papers.arxiv_2604_06055.RejectionSampling

/-!
# Unconditional Channel Simulation Rate Upper Bound and Logarithmic Redundancy

Constructive greedy rejection sampling (GRS) stochastic code with dyadic-offset Golomb–Rice
index coding for finite $n$-fold product channels, establishing the unconditional upper bound
$n R_n \le n I(X; Y) + \log_2(n I(X; Y) + 1) + c$, convergence $R_n \to I(X; Y)$, and the
asymptotic logarithmic redundancy bounds $0 \le R^{\log} \le 1$ (Section I, eqs. (4)–(5),
lines 96–107 of Flamich and Hill, `arXiv:2604.06055v1`), under standard Lean axioms.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2604_06055

/-- Universal additive constant in the GRS + dyadic-offset Golomb–Rice channel simulation upper
bound, independent of blocklength $n$ and channel distributions. -/
def grsUniversalConst : ℝ :=
  (Real.exp (-1) + 1) / Real.log 2 + 1 + binaryLog ((Real.exp (-1) + 1) / Real.log 2 + 2) + 4

/-- Definitional unfolding of `grsUniversalConst`. -/
lemma grsUniversalConst_def :
    grsUniversalConst = (Real.exp (-1) + 1) / Real.log 2 + 1 +
      binaryLog ((Real.exp (-1) + 1) / Real.log 2 + 2) + 4 := rfl

private lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Private GRS Sampler on Infinite Proposal Streams `(ℕ → Ω × ℝ)` -/

section GRSSampler
variable {Ω : Type*} [MeasurableSpace Ω]

private abbrev unitUnif : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
private abbrev grsSeqMeasure (P : Measure Ω) : Measure (ℕ → Ω × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ P.prod unitUnif
private def grsAcceptSet (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) : Set (Ω × ℝ) :=
  {p : Ω × ℝ | p.2 < grsAcceptProb P r k p.1}
private def grsStopAt (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) : Set (ℕ → Ω × ℝ) :=
  Set.pi (Finset.range (k + 1) : Set ℕ) fun j ↦
    if j = k then grsAcceptSet P r k else (grsAcceptSet P r j)ᶜ
private def grsStop (P : Measure Ω) (r : Ω → ℝ) (seq : ℕ → Ω × ℝ) : ℕ :=
  @dite ℕ (∃ k : ℕ, seq k ∈ grsAcceptSet P r k) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0)
private def grsOut (P : Measure Ω) (r : Ω → ℝ) (seq : ℕ → Ω × ℝ) : Ω := (seq (grsStop P r seq)).1

private lemma mem_grsStopAt_iff (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) (seq : ℕ → Ω × ℝ) :
    seq ∈ grsStopAt P r k ↔ seq k ∈ grsAcceptSet P r k ∧ ∀ j < k, seq j ∉ grsAcceptSet P r j := by
  simp only [grsStopAt, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  refine ⟨fun h ↦ ⟨by simpa using h k (Nat.lt_succ_self k),
      fun j hj ↦ by simpa [hj.ne] using h j (Nat.lt_succ_of_lt hj)⟩, fun ⟨hk, hlt⟩ j hj ↦ ?_⟩
  by_cases hjk : j = k <;> [simpa [hjk] using hk; simpa [hjk] using hlt j (by omega)]
private lemma pairwise_disjoint_grsStopAt (P : Measure Ω) (r : Ω → ℝ) :
    Pairwise (Function.onFun Disjoint (grsStopAt P r)) := fun i j hij ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro seq hi hj; rw [mem_grsStopAt_iff] at hi hj
  rcases lt_or_gt_of_ne hij with h | h; exacts [hj.2 i h hi.1, hi.2 j h hj.1]
private lemma grsStop_eq_of_mem_grsStopAt {P : Measure Ω} {r : Ω → ℝ} {k : ℕ}
    {seq : ℕ → Ω × ℝ} (h : seq ∈ grsStopAt P r k) : grsStop P r seq = k := by
  classical
  rw [mem_grsStopAt_iff] at h; dsimp only [grsStop]; split_ifs with h'
  · exact (Nat.find_eq_iff h').mpr ⟨h.1, fun m hm ↦ h.2 m hm⟩
  · exact absurd ⟨k, h.1⟩ h'
private lemma iUnion_grsStopAt_eq (P : Measure Ω) (r : Ω → ℝ) :
    (⋃ k : ℕ, grsStopAt P r k) = {seq | ∃ k : ℕ, seq k ∈ grsAcceptSet P r k} := by
  classical
  ext seq; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, ((mem_grsStopAt_iff P r k seq).mp hk).1⟩, fun h ↦
    ⟨Nat.find h, (mem_grsStopAt_iff P r _ seq).mpr ⟨Nat.find_spec h, fun _ ↦ Nat.find_min h⟩⟩⟩
private lemma preimage_grsStop_singleton (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) :
    grsStop P r ⁻¹' {k} =
      if k = 0 then grsStopAt P r 0 ∪ (⋃ m : ℕ, grsStopAt P r m)ᶜ else grsStopAt P r k := by
  classical
  ext seq; simp only [Set.mem_preimage, Set.mem_singleton_iff]; split_ifs with hk
  · subst hk; simp only [Set.mem_union, Set.mem_compl_iff, iUnion_grsStopAt_eq, Set.mem_ofPred_eq]
    dsimp only [grsStop]; split_ifs with hex
    · rw [or_iff_left (not_not.mpr hex)]
      exact ⟨fun h0 ↦ (mem_grsStopAt_iff P r 0 seq).mpr ⟨h0 ▸ Nat.find_spec hex, by omega⟩,
        fun h0 ↦ (Nat.find_eq_iff hex).mpr ⟨((mem_grsStopAt_iff P r 0 seq).mp h0).1, by omega⟩⟩
    · simp [hex]
  · refine ⟨fun h ↦ ?_, grsStop_eq_of_mem_grsStopAt⟩
    dsimp only [grsStop] at h; split_ifs at h with hex
    · exact (mem_grsStopAt_iff P r k seq).mpr
        ⟨h ▸ Nat.find_spec hex, fun j hj ↦ Nat.find_min hex (h.symm ▸ hj)⟩
    · exact absurd h.symm hk
private lemma preimage_grsOut_eq (P : Measure Ω) (r : Ω → ℝ) (A : Set Ω) :
    grsOut P r ⁻¹' A = (⋃ k : ℕ, grsStopAt P r k ∩ {seq | (seq k).1 ∈ A}) ∪
      ((⋃ m : ℕ, grsStopAt P r m)ᶜ ∩ {seq | (seq 0).1 ∈ A}) := by
  classical
  ext seq; simp only [Set.mem_preimage, grsOut, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_compl_iff, Set.mem_ofPred_eq, iUnion_grsStopAt_eq]
  by_cases hex : ∃ m : ℕ, seq m ∈ grsAcceptSet P r m
  · have hmem : seq ∈ grsStopAt P r (Nat.find hex) :=
      (mem_grsStopAt_iff P r _ seq).mpr ⟨Nat.find_spec hex, fun _ ↦ Nat.find_min hex⟩
    have hstop : grsStop P r seq = Nat.find hex := grsStop_eq_of_mem_grsStopAt hmem
    rw [hstop]; simp only [hex, not_true_eq_false, false_and, or_false]
    exact ⟨fun hA ↦ ⟨Nat.find hex, hmem, hA⟩,
      fun ⟨_, hk, hA⟩ ↦ ((grsStop_eq_of_mem_grsStopAt hk).symm.trans hstop) ▸ hA⟩
  · have hstop0 : grsStop P r seq = 0 := by dsimp only [grsStop]; split_ifs; rfl
    have hnone : ¬ ∃ i : ℕ, seq ∈ grsStopAt P r i ∧ (seq i).1 ∈ A :=
      fun ⟨i, hi, _⟩ ↦ hex ⟨i, ((mem_grsStopAt_iff P r i seq).mp hi).1⟩
    rw [hstop0]; simp [hex, hnone]

variable [Finite Ω] [MeasurableSingletonClass Ω]

private lemma measurableSet_grsAcceptSet (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) :
    MeasurableSet (grsAcceptSet P r k) :=
  measurableSet_lt measurable_snd ((measurable_of_finite (grsAcceptProb P r k)).comp measurable_fst)
private lemma measurableSet_grsStopAt (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) :
    MeasurableSet (grsStopAt P r k) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun j _ ↦ by
    by_cases hjk : j = k <;> [simpa [hjk] using measurableSet_grsAcceptSet P r k;
      simpa [hjk] using (measurableSet_grsAcceptSet P r j).compl]
private lemma measurable_grsStop (P : Measure Ω) (r : Ω → ℝ) : Measurable (grsStop P r) :=
  measurable_to_countable' fun k ↦ by
    rw [preimage_grsStop_singleton]; split_ifs
    · exact (measurableSet_grsStopAt P r 0).union
        (MeasurableSet.iUnion (measurableSet_grsStopAt P r)).compl
    · exact measurableSet_grsStopAt P r k
private lemma measurable_grsOut (P : Measure Ω) (r : Ω → ℝ) : Measurable (grsOut P r) :=
    fun A _ ↦ by
  rw [preimage_grsOut_eq]; have hA : MeasurableSet A := MeasurableSet.of_discrete
  exact (MeasurableSet.iUnion fun k ↦ (measurableSet_grsStopAt P r k).inter
      (measurable_fst.comp (measurable_pi_apply k) hA)).union
    ((MeasurableSet.iUnion (measurableSet_grsStopAt P r)).compl.inter
      (measurable_fst.comp (measurable_pi_apply 0) hA))
private lemma prod_unitUnif_of_fiber (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Set (Ω × ℝ)} (hS : MeasurableSet S) {g : Ω → ℝ}
    (hg_nn : ∀ y, 0 ≤ g y) (hfib : ∀ y, unitUnif (Prod.mk y ⁻¹' S) = ENNReal.ofReal (g y)) :
    (P.prod unitUnif) S = ENNReal.ofReal (∫ y, g y ∂P) := by
  classical
  cases nonempty_fintype Ω
  rw [Measure.prod_apply hS, lintegral_fintype, integral_fintype Integrable.of_finite]
  simp_rw [hfib, smul_eq_mul, Measure.real]
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg_nn y)]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top P {y}),
      mul_comm]
private lemma prod_unitUnif_grsAcceptSet_inter (P : Measure Ω) [IsProbabilityMeasure P]
    (r : Ω → ℝ) (k : ℕ) (A : Set Ω) :
    (P.prod unitUnif) (grsAcceptSet P r k ∩ (A ×ˢ Set.univ)) =
      ENNReal.ofReal (∫ y in A, grsAcceptProb P r k y ∂P) := by
  rw [← integral_indicator (MeasurableSet.of_discrete (s := A))]
  refine prod_unitUnif_of_fiber P
    ((measurableSet_grsAcceptSet P r k).inter (MeasurableSet.of_discrete.prod .univ))
    (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ grsAcceptProb_nonneg P r k _) y) fun y ↦ ?_
  by_cases hy : y ∈ A
  · rw [Set.indicator_of_mem hy,
      show Prod.mk y ⁻¹' (grsAcceptSet P r k ∩ (A ×ˢ Set.univ)) = Set.Iio (grsAcceptProb P r k y) by
        ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, grsAcceptSet, Set.mem_ofPred_eq,
          Set.mem_prod, Set.mem_univ, and_true, hy, Set.mem_Iio],
      TauCeti.Probability.uniformMeasure_Iio (by norm_num) (grsAcceptProb_le_one P r k y)]; simp
  · rw [Set.indicator_of_notMem hy,
      show Prod.mk y ⁻¹' (grsAcceptSet P r k ∩ (A ×ˢ Set.univ)) = ∅ by ext u; simp [hy],
      measure_empty, ENNReal.ofReal_zero]
private lemma prod_unitUnif_grsAcceptSet_compl (P : Measure Ω) [IsProbabilityMeasure P]
    (r : Ω → ℝ) (k : ℕ) :
    (P.prod unitUnif) (grsAcceptSet P r k)ᶜ =
      ENNReal.ofReal (1 - ∫ y, grsAcceptProb P r k y ∂P) := by
  rw [show 1 - ∫ y, grsAcceptProb P r k y ∂P = ∫ y, (1 - grsAcceptProb P r k y) ∂P by
    rw [integral_sub (integrable_const 1) Integrable.of_finite, integral_const, probReal_univ,
      one_smul]]
  refine prod_unitUnif_of_fiber P (measurableSet_grsAcceptSet P r k).compl
    (fun y ↦ sub_nonneg.mpr (grsAcceptProb_le_one P r k y)) fun y ↦ ?_
  rw [show Prod.mk y ⁻¹' (grsAcceptSet P r k)ᶜ = Set.Ici (grsAcceptProb P r k y) by
      ext u; simp only [Set.mem_preimage, Set.mem_compl_iff, grsAcceptSet, Set.mem_ofPred_eq,
        Set.mem_Ici, not_lt],
    TauCeti.Probability.uniformMeasure_Ici (by norm_num) (grsAcceptProb_nonneg P r k y)]; simp

private lemma grsSeqMeasure_grsStopAt_inter (P : Measure Ω) [IsProbabilityMeasure P]
    {r : Ω → ℝ} (hr_nn : ∀ y, 0 ≤ r y) (hr_int : Integrable r P) (hr_one : ∫ y, r y ∂P = 1)
    (k : ℕ) (A : Set Ω) :
    grsSeqMeasure P (grsStopAt P r k ∩ {seq | (seq k).1 ∈ A}) =
      ENNReal.ofReal (∫ y in A, grsSurvival P r k * grsAcceptProb P r k y ∂P) := by
  have hset : grsStopAt P r k ∩ {seq | (seq k).1 ∈ A} =
      Set.pi (Finset.range (k + 1) : Set ℕ) fun j ↦
        if j = k then grsAcceptSet P r k ∩ (A ×ˢ Set.univ) else (grsAcceptSet P r j)ᶜ := by
    ext seq; simp only [Set.mem_inter_iff, grsStopAt, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_, fun h ↦ ⟨fun j hj ↦ ?_, ?_⟩⟩
    · by_cases hjk : j = k
      · subst hjk
        have h1' := h1 j hj
        simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true] at h1' ⊢
        exact ⟨h1', h2⟩
      · simpa [hjk] using h1 j hj
    · by_cases hjk : j = k
      · subst hjk
        have h' := h j hj
        simp only [↓reduceIte, Set.mem_inter_iff] at h' ⊢
        exact h'.1
      · simpa [hjk] using h j hj
    · have hk := h k (Nat.lt_succ_self k)
      simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true] at hk
      exact hk.2
  rw [hset, Measure.infinitePi_pi]
  · rw [Finset.prod_range_succ, Finset.prod_congr rfl fun j hj ↦ by
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq (Finset.mem_range.mp hj).ne),
          prod_unitUnif_grsAcceptSet_compl],
      ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ sub_nonneg.mpr <|
        (integral_mono Integrable.of_finite (integrable_const 1) (grsAcceptProb_le_one P r j)).trans
          (by rw [integral_const, probReal_univ, one_smul]),
      prod_one_sub_integral_grsAcceptProb_eq_grsSurvival P hr_nn hr_int hr_one k,
      ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), prod_unitUnif_grsAcceptSet_inter,
      ← ENNReal.ofReal_mul (grsSurvival_nonneg P r k), ← integral_const_mul]
  · intro j _; by_cases hjk : j = k <;> [subst hjk; skip]
    · simpa using (measurableSet_grsAcceptSet P r j).inter (MeasurableSet.of_discrete.prod .univ)
    · simpa [hjk] using (measurableSet_grsAcceptSet P r j).compl
private lemma grsSeqMeasure_grsStopAt (P : Measure Ω) [IsProbabilityMeasure P]
    {r : Ω → ℝ} (hr_nn : ∀ y, 0 ≤ r y) (hr_int : Integrable r P) (hr_one : ∫ y, r y ∂P =
      1) (k : ℕ) :
    grsSeqMeasure P (grsStopAt P r k) =
      ENNReal.ofReal (grsSurvival P r k - grsSurvival P r (k + 1)) := by
  have h := grsSeqMeasure_grsStopAt_inter P hr_nn hr_int hr_one k Set.univ
  simp only [Set.mem_univ, Set.ofPred_true, Set.inter_univ, Measure.restrict_univ] at h
  rw [h, integral_grsSurvival_mul_grsAcceptProb_eq_sub P hr_nn hr_int hr_one k]
private lemma grsSeqMeasure_nonHalting_eq_zero (P : Measure Ω) [IsProbabilityMeasure P]
    {r : Ω → ℝ} (hr_nn : ∀ y, 0 ≤ r y) (hr_int : Integrable r P) (hr_one : ∫ y, r y ∂P = 1) :
    grsSeqMeasure P (⋃ k : ℕ, grsStopAt P r k)ᶜ = 0 := by
  have hsum := grs_stopping_prob_hasSum_one P hr_nn hr_int hr_one
  rw [measure_compl (MeasurableSet.iUnion (measurableSet_grsStopAt P r)) (measure_ne_top _ _),
    measure_univ, measure_iUnion (pairwise_disjoint_grsStopAt P r) (measurableSet_grsStopAt P r)]
  simp_rw [grsSeqMeasure_grsStopAt P hr_nn hr_int hr_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sub_nonneg.mpr
      (grsSurvival_antitone P hr_nn hr_int hr_one (Nat.le_succ k))) hsum.summable,
    hsum.tsum_eq, ENNReal.ofReal_one, tsub_self]
private lemma grsSeqMeasure_map_grsOut (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    (grsSeqMeasure P).map (grsOut P (fun y ↦ (Q.rnDeriv P y).toReal)) = Q := by
  let r : Ω → ℝ := fun y ↦ (Q.rnDeriv P y).toReal
  have hr_nn : ∀ y, 0 ≤ r y := fun _ ↦ ENNReal.toReal_nonneg
  have hr_int : Integrable r P := Measure.integrable_toReal_rnDeriv
  have hr_one : ∫ y, r y ∂P = 1 := by rw [Measure.integral_toReal_rnDeriv hQP, probReal_univ]
  ext A hA; rw [Measure.map_apply (measurable_grsOut P r) hA, preimage_grsOut_eq]
  have hdisj : Disjoint (⋃ k : ℕ, grsStopAt P r k ∩ {seq | (seq k).1 ∈ A})
      ((⋃ m : ℕ, grsStopAt P r m)ᶜ ∩ {seq | (seq 0).1 ∈ A}) := Set.disjoint_left.mpr fun _ h1 h2 ↦
    h2.1 <| by rcases Set.mem_iUnion.mp h1 with ⟨k, hk, _⟩; exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hmp : ∀ k : ℕ, MeasurableSet (grsStopAt P r k ∩ {seq | (seq k).1 ∈ A}) := fun k ↦
    (measurableSet_grsStopAt P r k).inter (measurable_fst.comp (measurable_pi_apply k) hA)
  rw [measure_union hdisj ((MeasurableSet.iUnion (measurableSet_grsStopAt P r)).compl.inter
      (measurable_fst.comp (measurable_pi_apply 0) hA)), measure_mono_null Set.inter_subset_left
      (grsSeqMeasure_nonHalting_eq_zero P hr_nn hr_int hr_one), add_zero, measure_iUnion
      (fun _ _ hij ↦ (pairwise_disjoint_grsStopAt P r hij).mono Set.inter_subset_left
        Set.inter_subset_left) hmp]
  simp_rw [grsSeqMeasure_grsStopAt_inter P hr_nn hr_int hr_one _ A]
  have hnn : ∀ k : ℕ, 0 ≤ ∫ y in A, grsSurvival P r k * grsAcceptProb P r k y ∂P := fun k ↦
    integral_nonneg fun y ↦ mul_nonneg (grsSurvival_nonneg P r k) (grsAcceptProb_nonneg P r k y)
  have hsumm : Summable (fun k : ℕ ↦ ∫ y in A, grsSurvival P r k * grsAcceptProb P r k y ∂P) :=
    Summable.of_nonneg_of_le hnn (fun k ↦ by
      rw [← integral_grsSurvival_mul_grsAcceptProb_eq_sub P hr_nn hr_int hr_one k]
      exact setIntegral_le_integral Integrable.of_finite (Filter.Eventually.of_forall fun y ↦
        mul_nonneg (grsSurvival_nonneg P r k) (grsAcceptProb_nonneg P r k y)))
      (grs_stopping_prob_hasSum_one P hr_nn hr_int hr_one).summable
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, tsum_setIntegral_grsAcceptProb_eq P Q hQP A,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top Q A)]
private lemma integrable_comp_grsStop_and_integral (P : Measure Ω) [IsProbabilityMeasure P]
    {r : Ω → ℝ} (hr_nn : ∀ y, 0 ≤ r y) (hr_int : Integrable r P) (hr_one : ∫ y, r y ∂P = 1)
    {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hsumm : Summable (fun k : ℕ ↦ (grsSurvival P r k - grsSurvival P r (k + 1)) * f k)) :
    Integrable (fun seq ↦ f (grsStop P r seq)) (grsSeqMeasure P) ∧
      (∫ seq, f (grsStop P r seq) ∂grsSeqMeasure P) =
        ∑' k : ℕ, (grsSurvival P r k - grsSurvival P r (k + 1)) * f k := by
  let ν : Measure ℕ := (grsSeqMeasure P).map (grsStop P r)
  have hν_sing : ∀ k : ℕ, ν {k} = ENNReal.ofReal (grsSurvival P r k - grsSurvival P r (k + 1)) :=
    fun k ↦ by
      rw [Measure.map_apply (measurable_grsStop P r) (.singleton k), preimage_grsStop_singleton]
      split_ifs with hk
      · subst hk; rw [measure_union (show Disjoint (grsStopAt P r 0) (⋃ m, grsStopAt P r m)ᶜ from
          Set.disjoint_left.mpr fun _ h0 hc ↦ hc (Set.mem_iUnion.mpr ⟨0, h0⟩))
          (MeasurableSet.iUnion (measurableSet_grsStopAt P r)).compl,
          grsSeqMeasure_nonHalting_eq_zero P hr_nn hr_int hr_one, add_zero,
          grsSeqMeasure_grsStopAt P hr_nn hr_int hr_one 0]
      · exact grsSeqMeasure_grsStopAt P hr_nn hr_int hr_one k
  have hq_nn : ∀ k, 0 ≤ grsSurvival P r k - grsSurvival P r (k + 1) := fun k ↦
    sub_nonneg.mpr (grsSurvival_antitone P hr_nn hr_int hr_one (Nat.le_succ k))
  have hlint : ∫⁻ k, ENNReal.ofReal (f k) ∂ν =
      ENNReal.ofReal (∑' k : ℕ, (grsSurvival P r k - grsSurvival P r (k + 1)) * f k) := by
    rw [lintegral_countable']; simp_rw [hν_sing, ← ENNReal.ofReal_mul (hf_nn _), mul_comm (f _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hq_nn k) (hf_nn k)) hsumm]
  have hf_m : AEStronglyMeasurable f ν := (Measurable.of_discrete (f := f)).aestronglyMeasurable
  refine ⟨(integrable_map_measure hf_m (measurable_grsStop P r).aemeasurable).mp
      ⟨hf_m, by rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nn), hlint]
                exact ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [← integral_map (measurable_grsStop P r).aemeasurable hf_m,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn) hf_m, hlint,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ mul_nonneg (hq_nn k) (hf_nn k))]
private lemma grs_stopping_shift_bound (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    let r := fun y ↦ (Q.rnDeriv P y).toReal
    let q : ℕ → ℝ := fun k ↦ grsSurvival P r k - grsSurvival P r (k + 1)
    (∀ k, 0 ≤ q k) ∧ HasSum q 1 ∧ Summable (fun k : ℕ ↦ (Nat.log 2 (k + 1) : ℝ) * q k) ∧
      (∑' k : ℕ, (Nat.log 2 (k + 1) : ℝ) * q k) ≤ (InformationTheory.klDiv Q P).toReal /
        Real.log 2 + ((Real.exp (-1) + 1) / Real.log 2 + 1) := by
  intro r q; obtain ⟨_, hp_nn, hp_sum, hp_lsumm, hp_lbd⟩ :=
    grs_stopping_dyadicShell_le_toReal_klDiv P Q hQP Integrable.of_finite
  set p_stop : ℕ → ℝ := fun k ↦ if k = 0 then 0 else grsSurvival P r (k - 1) - grsSurvival P r k
  have hshift : ∀ k : ℕ, p_stop (k + 1) = q k := fun k ↦ by simp [p_stop, q]
  refine ⟨fun k ↦ hshift k ▸ hp_nn (k + 1),
    (funext hshift) ▸ (hasSum_nat_add_iff (f := p_stop) 1).mpr (by simpa [p_stop] using hp_sum),
    by simpa [hshift] using
      (summable_nat_add_iff (f := fun k ↦ (Nat.log 2 k : ℝ) * p_stop k) 1).mpr hp_lsumm, ?_⟩
  rw [show (∑' k : ℕ, (Nat.log 2 (k + 1) : ℝ) * q k) =
      ∑' k : ℕ, (Nat.log 2 k : ℝ) * p_stop k by rw [hp_lsumm.tsum_eq_zero_add]; simp [p_stop, q]]
  linarith
end GRSSampler

/-! ### Finite Product Channel KL Identity and Constructive GRS Code -/

private lemma pmf_pi_toMeasure' {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : ∀ i, PMF (α i)) : (PMF.pi p).toMeasure = Measure.pi fun i ↦ (p i).toMeasure :=
  Measure.ext_of_singleton fun f ↦ by
    rw [(PMF.pi p).toMeasure_apply_singleton f (.singleton f), PMF.pi_apply, Measure.pi_singleton]
    exact Finset.prod_congr rfl fun i _ ↦
      ((p i).toMeasure_apply_singleton (f i) (.singleton (f i))).symm
private lemma compProd_singleton_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) (κ : Kernel α β) [SFinite μ] [IsSFiniteKernel κ] (a : α) (b : β) :
    (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
  classical
  cases nonempty_fintype α
  rw [Measure.compProd_apply (.singleton _), lintegral_fintype,
    Finset.sum_eq_single a (fun x _ hxa ↦ by
      have : Prod.mk x ⁻¹' ({(a, b)} : Set (α × β)) = ∅ := by ext y; simp [hxa]
      simp [this]) (by simp),
    show Prod.mk a ⁻¹' ({(a, b)} : Set (α × β)) = {b} by ext y; simp, mul_comm]
private def offSupportCode {α : Type*} [Fintype α] (x : α) : List Bool :=
  List.ofFn fun j : Fin (Fintype.card α) ↦ decide (j = Fintype.equivFin α x)
private lemma offSupportCode_length {α : Type*} [Fintype α] (x : α) :
    (offSupportCode x).length = Fintype.card α := by simp [offSupportCode]
private lemma offSupportCode_injective {α : Type*} [Fintype α] :
    Function.Injective (offSupportCode (α := α)) := fun x₁ _ h ↦
  (Fintype.equivFin α).injective
    (by simpa using congrFun (List.ofFn_injective h) (Fintype.equivFin α x₁))
private lemma measurable_prod_of_finite_left {α β γ : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : ∀ a, Measurable (f a)) : Measurable (fun p : α × β ↦ f p.1 p.2) :=
      fun s hs ↦ by
  rw [show (fun p : α × β ↦ f p.1 p.2) ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ (f a ⁻¹' s) by
    ext ⟨a, b⟩; simp]
  exact MeasurableSet.iUnion fun a ↦ (MeasurableSet.singleton a).prod (hf a hs)

section GRSCodeConstruction
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

private abbrev prodInPMF (pX : PMF X) (n : ℕ) : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ pX
private abbrev prodMargM (pX : PMF X) (pYGivenX : X → PMF Y) (n : ℕ) : Measure (Fin n → Y) :=
  (PMF.pi fun _ : Fin n ↦ pX.bind pYGivenX).toMeasure
private abbrev prodCondM (pYGivenX : X → PMF Y) (n : ℕ) (x : Fin n → X) : Measure (Fin n → Y) :=
  (PMF.pi fun i : Fin n ↦ pYGivenX (x i)).toMeasure
private abbrev prodRN (pX : PMF X) (pYGivenX : X → PMF Y) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    ℝ := ((prodCondM pYGivenX n x).rnDeriv (prodMargM pX pYGivenX n) y).toReal
private def prodStopPMF (pX : PMF X) (pYGivenX : X → PMF Y) (n : ℕ) (x : Fin n → X) (k : ℕ) : ℝ :=
  if prodInPMF pX n x = 0 then 0
  else grsSurvival (prodMargM pX pYGivenX n) (prodRN pX pYGivenX n x) k -
    grsSurvival (prodMargM pX pYGivenX n) (prodRN pX pYGivenX n x) (k + 1)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma prod_channel_ac_of_support [Finite Y]
    (pX : PMF X) (pYGivenX : X → PMF Y) (n : ℕ) {x : Fin n → X}
    (hx : prodInPMF pX n x ≠ 0) : prodCondM pYGivenX n x ≪ prodMargM pX pYGivenX n := by
  classical
  cases nonempty_fintype Y
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  rw [show s = (s.toFinset : Set (Fin n → Y)) from (Set.coe_toFinset s).symm,
    ← sum_measure_singleton] at hs0 ⊢
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hPy := (Finset.sum_eq_zero_iff.mp hs0) y hy
  rw [PMF.toMeasure_apply_singleton _ y (.singleton y), PMF.pi_apply, Finset.prod_eq_zero_iff]
    at hPy ⊢
  rcases hPy with ⟨i, hi, hyi⟩
  refine ⟨i, hi, (mul_eq_zero.mp (le_antisymm ((by
    rw [PMF.bind_apply]; exact le_tsum (f := fun a ↦ pX a * pYGivenX a (y i)) (x i) :
      pX (x i) * pYGivenX (x i) (y i) ≤ (pX.bind pYGivenX) (y i)).trans_eq hyi)
    zero_le)).resolve_left fun h0 ↦ hx (by rw [PMF.pi_apply]; exact Finset.prod_eq_zero hi h0)⟩

private lemma sum_pXn_mul_klDiv_eq_n_mul_channelMutualInfoBits [Fintype X] [Finite Y]
    (pX : PMF X) (pYGivenX : X → PMF Y) (n : ℕ) :
    (∑ x : Fin n → X, (prodInPMF pX n x).toReal * ((InformationTheory.klDiv (prodCondM pYGivenX n x)
      (prodMargM pX pYGivenX n)).toReal / Real.log 2)) = (n : ℝ) * channelMutualInfoBits
        pX.toMeasure (Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure) := by
  classical
  cases nonempty_fintype Y
  let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
  let pXn := prodInPMF pX n; let P := prodMargM pX pYGivenX n; let Q := prodCondM pYGivenX n
  let κn : Kernel (Fin n → X) (Fin n → Y) := Kernel.ofFunOfCountable Q
  have _ : IsMarkovKernel κ :=
    ⟨fun x ↦ by change IsProbabilityMeasure (pYGivenX x).toMeasure; infer_instance⟩
  have _ : IsMarkovKernel κn := ⟨fun x ↦ by change IsProbabilityMeasure (Q x); infer_instance⟩
  have hsnd1 : (pX.toMeasure ⊗ₘ κ).snd = (pX.bind pYGivenX).toMeasure := by
    ext s hs; rw [Measure.snd_apply hs, Measure.compProd_apply (measurable_snd hs),
      pX.toMeasure_bind_apply pYGivenX s hs, lintegral_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pX.toMeasure_apply_singleton x (.singleton x), mul_comm]
    rfl
  have hcomp_eq : pXn.toMeasure ⊗ₘ κn = iidProductJoint n (pX.toMeasure ⊗ₘ κ) :=
    Measure.ext_of_singleton fun ⟨x, y⟩ ↦ by
      rw [compProd_singleton_of_finite, pXn.toMeasure_apply_singleton x (.singleton x),
        show κn x {y} = ∏ i : Fin n, pYGivenX (x i) (y i) from by
          change (Q x) {y} = _; rw [PMF.toMeasure_apply_singleton _ y (.singleton y), PMF.pi_apply],
        PMF.pi_apply, ← Finset.prod_mul_distrib, iidProductJoint_def,
        Measure.map_apply (piSplitEquiv n X Y).measurable (.singleton _),
        show piSplitEquiv n X Y ⁻¹' {(x, y)} = {fun i ↦ (x i, y i)} by
          ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Prod.ext_iff]
          exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩,
        Measure.pi_singleton]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [compProd_singleton_of_finite, pX.toMeasure_apply_singleton (x i) (.singleton (x i))]
      congr 1; exact ((pYGivenX (x i)).toMeasure_apply_singleton (y i) (.singleton (y i))).symm
  have hprod_eq : (iidProductJoint n (pX.toMeasure ⊗ₘ κ)).fst.prod
      (iidProductJoint n (pX.toMeasure ⊗ₘ κ)).snd = pXn.toMeasure ⊗ₘ Kernel.const (Fin n →
        X) P := by
    rw [fst_iidProductJoint, snd_iidProductJoint, Measure.fst_compProd, hsnd1,
      ← pmf_pi_toMeasure', ← pmf_pi_toMeasure', Measure.compProd_const]
  have hmi_eq : InformationTheory.mutualInfo (iidProductJoint n (pX.toMeasure ⊗ₘ κ)) =
      ∑ x : Fin n → X, InformationTheory.klDiv (Q x) P * pXn x := by
    rw [InformationTheory.mutualInfo_def, hprod_eq, ← hcomp_eq, TauCeti.klDiv_compProd_right,
      lintegral_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [pXn.toMeasure_apply_singleton x (.singleton x)]; rfl
  have hne_top : ∀ x : Fin n → X, InformationTheory.klDiv (Q x) P * pXn x ≠ ⊤ := fun x ↦ by
    by_cases hx : pXn x = 0; · simp [hx]
    · exact ENNReal.mul_ne_top (InformationTheory.klDiv_ne_top
        (prod_channel_ac_of_support pX pYGivenX n hx) Integrable.of_finite) (pXn.apply_ne_top x)
  rw [channelMutualInfoBits_def, ← mutualInfoBits_pi_const n (pX.toMeasure ⊗ₘ κ),
    mutualInfoBits_def, hmi_eq, ENNReal.toReal_sum fun x _ ↦ hne_top x, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [ENNReal.toReal_mul]; ring

private lemma exists_grs_mixture_golomb_param [Fintype X] [Finite Y]
    (pX : PMF X) (pYGivenX : X → PMF Y) (n : ℕ) :
    ∃ b : ℕ, (∀ x : Fin n → X, prodInPMF pX n x ≠ 0 → Summable (fun k : ℕ ↦
        prodStopPMF pX pYGivenX n x k * ((dyadicGolombCode b k).length : ℝ))) ∧
      (∑ x : Fin n → X, (prodInPMF pX n x).toReal * ((∑' k : ℕ, prodStopPMF pX pYGivenX n x k *
          ((dyadicGolombCode b k).length : ℝ)) + 1)) ≤
        (n : ℝ) * channelMutualInfoBits pX.toMeasure
            (Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure) +
          binaryLog ((n : ℝ) * channelMutualInfoBits pX.toMeasure
            (Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure) + 1) + grsUniversalConst := by
  classical
  cases nonempty_fintype Y
  let pXn := prodInPMF pX n; let P := prodMargM pX pYGivenX n; let Q := prodCondM pYGivenX n
  let q := prodStopPMF pX pYGivenX n; let pMix : ℕ → ℝ := fun k ↦ ∑ x, (pXn x).toReal * q x k
  let c₀ : ℝ := (Real.exp (-1) + 1) / Real.log 2 + 1
  let I : ℝ := channelMutualInfoBits pX.toMeasure
    (Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure)
  let μ : ℝ := (n : ℝ) * I + c₀
  have hI_nn : 0 ≤ I := channelMutualInfoBits_nonneg _ _
  have hc₀_nn : 0 ≤ c₀ := by have := Real.exp_pos (-1); have := log_two_pos'; dsimp [c₀]; positivity
  have hqx : ∀ x : Fin n → X, pXn x ≠ 0 → (∀ k, 0 ≤ q x k) ∧ HasSum (q x) 1 ∧
      Summable (fun k : ℕ ↦ (Nat.log 2 (k + 1) : ℝ) * q x k) ∧ (∑' k : ℕ, (Nat.log 2 (k + 1) : ℝ) *
        q x k) ≤ (InformationTheory.klDiv (Q x) P).toReal / Real.log 2 + c₀ := fun x hx ↦ by
    rw [show q x = fun k ↦ grsSurvival P (prodRN pX pYGivenX n x) k -
        grsSurvival P (prodRN pX pYGivenX n x) (k + 1) from
      funext fun _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    exact grs_stopping_shift_bound P (Q x) (prod_channel_ac_of_support pX pYGivenX n hx)
  have hq0 : ∀ x : Fin n → X, pXn x = 0 → ∀ k, q x k = 0 := fun _ hx _ ↦
    ite_eq_left_iff.mpr (fun h ↦ absurd hx h)
  have hpMix_nn : ∀ k, 0 ≤ pMix k := fun k ↦ Finset.sum_nonneg fun x _ ↦ by
    by_cases hx : pXn x = 0; · simp only [hq0 x hx, mul_zero, le_rfl]
    · exact mul_nonneg ENNReal.toReal_nonneg ((hqx x hx).1 k)
  have hpMix_sum : HasSum pMix 1 := by
    have h1 : HasSum pMix (∑ x, (pXn x).toReal) := hasSum_sum fun x _ ↦ by
      by_cases hx : pXn x =
        0; · simp only [hq0 x hx, mul_zero, hx, ENNReal.toReal_zero, hasSum_zero]
      · simpa using (hqx x hx).2.1.mul_left (pXn x).toReal
    rwa [pXn.sum_toReal_eq_one] at h1
  have hlog_sx : ∀ x : Fin n → X, Summable (fun k : ℕ ↦ (pXn x).toReal * ((Nat.log 2 (k + 1) : ℝ) *
      q x k)) := fun x ↦ by
    by_cases hx : pXn x = 0; · simp only [hq0 x hx, mul_zero, summable_zero]
    · exact (hqx x hx).2.2.1.mul_left _
  have hlog_eq : (fun k : ℕ ↦ (Nat.log 2 (k + 1) : ℝ) * pMix k) =
      fun k ↦ ∑ x, (pXn x).toReal * ((Nat.log 2 (k + 1) : ℝ) * q x k) := funext fun k ↦ by
    dsimp [pMix]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpMix_lbd : (∑' k : ℕ, (Nat.log 2 (k + 1) : ℝ) * pMix k) ≤ μ := by
    rw [hlog_eq, Summable.tsum_finsetSum fun x _ ↦ hlog_sx x]
    have hstep : (∑ x, (pXn x).toReal * ∑' k : ℕ, (Nat.log 2 (k + 1) : ℝ) * q x k) ≤
        ∑ x, (pXn x).toReal * ((InformationTheory.klDiv (Q x) P).toReal / Real.log 2 + c₀) :=
      Finset.sum_le_sum fun x _ ↦ by
        by_cases hx : pXn x = 0; · simp only [hx, ENNReal.toReal_zero, zero_mul, le_rfl]
        · exact mul_le_mul_of_nonneg_left (hqx x hx).2.2.2 ENNReal.toReal_nonneg
    simp_rw [tsum_mul_left]; refine hstep.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [sum_pXn_mul_klDiv_eq_n_mul_channelMutualInfoBits pX pYGivenX n, pXn.sum_toReal_eq_one,
      one_mul]
  obtain ⟨b, hb_summ, hb_le⟩ := exists_dyadicGolombCode_expectedLength_le pMix hpMix_nn hpMix_sum
    (hlog_eq ▸ summable_sum fun x _ ↦ hlog_sx x) (by dsimp [μ]; positivity) hpMix_lbd
  have hsumm_x : ∀ x : Fin n → X, pXn x ≠ 0 →
      Summable (fun k : ℕ ↦ q x k * ((dyadicGolombCode b k).length : ℝ)) := fun x hx ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg ((hqx x hx).1 k) (Nat.cast_nonneg _))
      (fun k ↦ (le_inv_mul_iff₀ (ENNReal.toReal_pos hx (pXn.apply_ne_top x))).mpr <| by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
          (f := fun a : Fin n → X ↦ (pXn a).toReal * q a k) (fun a _ ↦ by
            by_cases ha : pXn a = 0; · simp only [hq0 a ha, mul_zero, le_rfl]
            · exact mul_nonneg ENNReal.toReal_nonneg ((hqx a ha).1 k)) (Finset.mem_univ x))
          (Nat.cast_nonneg _)) (hb_summ.mul_left _)
  refine ⟨b, hsumm_x, ?_⟩
  change (∑ x, (pXn x).toReal * ((∑' k : ℕ, q x k * ((dyadicGolombCode b k).length : ℝ)) + 1)) ≤ _
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, pXn.sum_toReal_eq_one]
  rw [show (∑ x, (pXn x).toReal * ∑' k : ℕ, q x k * ((dyadicGolombCode b k).length : ℝ)) =
      ∑' k : ℕ, pMix k * ((dyadicGolombCode b k).length : ℝ) by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun x _ ↦ by
      by_cases hx : pXn x = 0; · simp only [hq0 x hx, zero_mul, mul_zero, summable_zero]
      · exact (hsumm_x x hx).mul_left _]
    exact tsum_congr fun k ↦ by
      dsimp [pMix]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hnI_nn : 0 ≤ (n : ℝ) * I := mul_nonneg (Nat.cast_nonneg n) hI_nn
  have hlog_sub : binaryLog ((n : ℝ) * I + c₀ + 1) ≤
      binaryLog ((n : ℝ) * I + 1) + binaryLog (c₀ + 1) :=
    (binaryLog_le_binaryLog (by linarith) (by nlinarith)).trans_eq
      (binaryLog_mul (by linarith) (by linarith))
  have hbl_eq : Real.logb 2 (μ + 1) = binaryLog ((n : ℝ) * I + c₀ + 1) := rfl
  have hc_eq : grsUniversalConst = c₀ + binaryLog (c₀ + 1) + 4 := by
    rw [grsUniversalConst_def]; dsimp [c₀]; ring_nf
  linarith

private def grsStochasticCode [Fintype X] (pX : PMF X) (pYGivenX : X → PMF Y) (n b : ℕ) :
    StochasticCode (Fin n → X) (Fin n → Y) ((ℕ → (Fin n → Y) × ℝ) × ((Fin n → X) → (Fin n → Y))) :=
  have _ : Nonempty (Fin n → X) := ⟨fun _ ↦ pX.support_nonempty.choose⟩
  { commonRandomness :=
    (grsSeqMeasure (prodMargM pX pYGivenX n)).prod (Measure.pi (prodCondM pYGivenX n))
    enc := fun x z ↦
      if prodInPMF pX n x = 0 then true :: offSupportCode x
      else false :: dyadicGolombCode b
        (grsStop (prodMargM pX pYGivenX n) (prodRN pX pYGivenX n x) z.1)
    dec := fun s z ↦ match s with
      | false :: rest => (z.1 (Function.invFun (dyadicGolombCode b) rest)).1
      | true :: rest => z.2 (Function.invFun offSupportCode rest)
      | [] => z.2 (fun _ ↦ pX.support_nonempty.choose) }

private lemma grsStochasticCode_exact_and_pf [Fintype X] [Finite Y]
    (pX : PMF X) (pYGivenX : X → PMF Y) (n b : ℕ) :
    let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
    let C := grsStochasticCode pX pYGivenX n b
    IsProbabilityMeasure C.commonRandomness ∧ (∀ x : Fin n → X, Measurable (C.simMap x)) ∧
    (∀ x : Fin n → X, C.simLaw x = Measure.pi fun i ↦ κ (x i)) ∧
    (∀ z, InformationTheory.IsPrefixFree (Set.range fun x ↦ C.enc x z)) := by
  cases nonempty_fintype Y; dsimp only
  have _ : Nonempty (Fin n → X) := ⟨fun _ ↦ pX.support_nonempty.choose⟩
  let C := grsStochasticCode pX pYGivenX n b
  let P := prodMargM pX pYGivenX n; let Q := prodCondM pYGivenX n
  let μZ := (grsSeqMeasure P).prod (Measure.pi Q)
  have hsim : ∀ x : Fin n → X, C.simMap x = if prodInPMF pX n x = 0 then (fun z ↦ z.2 x)
      else (fun z ↦ grsOut P (prodRN pX pYGivenX n x) z.1) := fun x ↦ by
    funext z; dsimp only [C, grsStochasticCode, StochasticCode.simMap_def]; split_ifs
    · exact congrArg z.2 (Function.leftInverse_invFun offSupportCode_injective x)
    · exact congrArg (fun k ↦ (z.1 k).1) (Function.leftInverse_invFun
        (fun _ _ h ↦ (dyadicGolombCode_prefix_inj b (r₁ := []) (r₂ := []) (by simpa using h)).1) _)
  refine ⟨by change IsProbabilityMeasure μZ; infer_instance, fun x ↦ by
    rw [hsim x]; split_ifs
    · exact (measurable_pi_apply x).comp measurable_snd
    · exact (measurable_grsOut _ _).comp measurable_fst, fun x ↦ ?_, fun z ↦ ?_⟩
  · rw [StochasticCode.simLaw_def, hsim x, show (Measure.pi fun i : Fin n ↦
        (Kernel.ofFunOfCountable fun a ↦ (pYGivenX a).toMeasure) (x i)) = Q x from
        (pmf_pi_toMeasure' fun i : Fin n ↦ pYGivenX (x i)).symm]
    have hfst : μZ.map Prod.fst = grsSeqMeasure P := Measure.fst_prod
    have hsnd : μZ.map Prod.snd = Measure.pi Q := Measure.snd_prod
    split_ifs with hx
    · change μZ.map ((Function.eval x : ((Fin n → X) → (Fin n → Y)) → (Fin n → Y)) ∘ Prod.snd) = Q x
      rw [← Measure.map_map (measurable_pi_apply x) measurable_snd, hsnd]
      exact (measurePreserving_eval Q x).map_eq
    · change μZ.map (grsOut P _ ∘ Prod.fst) = Q x
      rw [← Measure.map_map (measurable_grsOut P _) measurable_fst, hfst]
      exact grsSeqMeasure_map_grsOut P (Q x) (prod_channel_ac_of_support pX pYGivenX n hx)
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hpre
    dsimp only [C, grsStochasticCode] at hpre ⊢; split_ifs at hpre ⊢
    · simp only [List.cons_prefix_cons, true_and] at hpre
      rw [hpre.eq_of_length (by rw [offSupportCode_length, offSupportCode_length])]
    · simp at hpre
    · simp at hpre
    · simp only [List.cons_prefix_cons, true_and] at hpre
      rw [InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp
        (isPrefixFreeCode_dyadicGolombCode b) _ _ hpre]

private lemma grsStochasticCode_integrable_and_expectedLength [Fintype X] [Finite Y]
    (pX : PMF X) (pYGivenX : X → PMF Y) (n b : ℕ)
    (hsumm_x : ∀ x : Fin n → X, prodInPMF pX n x ≠ 0 → Summable (fun k : ℕ ↦
      prodStopPMF pX pYGivenX n x k * ((dyadicGolombCode b k).length : ℝ))) :
    let C := grsStochasticCode pX pYGivenX n b
    Integrable (fun p : (Fin n → X) × _ ↦ ((C.enc p.1 p.2).length : ℝ))
      ((Measure.pi fun _ : Fin n ↦ pX.toMeasure).prod C.commonRandomness) ∧
    C.expectedLength (Measure.pi fun _ : Fin n ↦ pX.toMeasure) = ∑ x : Fin n → X,
      (prodInPMF pX n x).toReal * ((∑' k : ℕ, prodStopPMF pX pYGivenX n x k *
        ((dyadicGolombCode b k).length : ℝ)) + 1) := by
  classical
  cases nonempty_fintype Y; dsimp only
  let C := grsStochasticCode pX pYGivenX n b
  let P := prodMargM pX pYGivenX n; let Q := prodCondM pYGivenX n; let r := prodRN pX pYGivenX n
  let μZ := (grsSeqMeasure P).prod (Measure.pi Q)
  let g : (Fin n → X) → (ℕ → (Fin n → Y) × ℝ) → ℝ := fun x seq ↦
    ((dyadicGolombCode b (grsStop P (r x) seq)).length : ℝ) + 1
  have _ : IsProbabilityMeasure C.commonRandomness :=
    (grsStochasticCode_exact_and_pf pX pYGivenX n b).1
  have hfst : μZ.map Prod.fst = grsSeqMeasure P := Measure.fst_prod
  have hfib_len : ∀ x, prodInPMF pX n x ≠ 0 → ∀ z, ((C.enc x z).length : ℝ) = g x z.1 :=
    fun x hx z ↦ by
      dsimp only [C, grsStochasticCode, g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), List.length_cons, Nat.cast_add, Nat.cast_one]
  have hfib_int : ∀ x, prodInPMF pX n x ≠ 0 → Integrable (g x) (grsSeqMeasure P) ∧
      (∫ seq, g x seq ∂grsSeqMeasure P) =
        (∑' k : ℕ, prodStopPMF pX pYGivenX n x k * ((dyadicGolombCode b k).length : ℝ)) + 1 :=
    fun x hx ↦ by
      set S := grsSurvival P (r x)
      have hr_one : ∫ y, r x y ∂P = 1 := by
        rw [Measure.integral_toReal_rnDeriv (prod_channel_ac_of_support pX pYGivenX n hx),
          probReal_univ]
      have hq_eq : ∀ k, prodStopPMF pX pYGivenX n x k = S k - S (k + 1) :=
        fun _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hx)
      have hhas1 := grs_stopping_prob_hasSum_one P (fun _ ↦ ENNReal.toReal_nonneg)
        Measure.integrable_toReal_rnDeriv hr_one
      have hsx : Summable (fun k ↦ (S k - S (k + 1)) * ((dyadicGolombCode b k).length : ℝ)) := by
        simpa only [hq_eq] using hsumm_x x hx
      have hrew : (fun k ↦ (S k - S (k + 1)) * (((dyadicGolombCode b k).length : ℝ) + 1)) =
          fun k ↦ (S k - S (k + 1)) * ((dyadicGolombCode b k).length : ℝ) + (S k - S (k + 1)) :=
        funext fun _ ↦ by ring
      obtain ⟨hi, heq⟩ := integrable_comp_grsStop_and_integral P (fun _ ↦ ENNReal.toReal_nonneg)
        Measure.integrable_toReal_rnDeriv hr_one (fun _ ↦ by positivity)
        (hrew ▸ hsx.add hhas1.summable)
      refine ⟨hi, heq.trans ?_⟩
      rw [hrew, hsx.tsum_add hhas1.summable, hhas1.tsum_eq]; congr 1
      exact tsum_congr fun k ↦ by rw [hq_eq k]
  have hpXn_eq : (prodInPMF pX n).toMeasure = Measure.pi fun _ : Fin n ↦ pX.toMeasure :=
    pmf_pi_toMeasure' _
  have hmeas_g : ∀ x, Measurable (g x) := fun x ↦
    (Measurable.of_discrete (f := fun k ↦ ((dyadicGolombCode b k).length : ℝ) + 1)).comp
      (measurable_grsStop P (r x))
  have hmeas_len : Measurable (fun p : (Fin n → X) × _ ↦ ((C.enc p.1 p.2).length : ℝ)) :=
    measurable_prod_of_finite_left (f := fun x z ↦ ((C.enc x z).length : ℝ)) fun x ↦ by
      by_cases hx : prodInPMF pX n x = 0
      · rw [show (fun z ↦ ((C.enc x z).length : ℝ)) = fun _ ↦ ((offSupportCode x).length : ℝ) + 1
          from funext fun _ ↦ by
            dsimp only [C, grsStochasticCode]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), List.length_cons, Nat.cast_add,
              Nat.cast_one]]
        exact measurable_const
      · rw [show (fun z ↦ ((C.enc x z).length : ℝ)) = g x ∘ Prod.fst from funext (hfib_len x hx)]
        exact (hmeas_g x).comp measurable_fst
  have hint : Integrable (fun p : (Fin n → X) × _ ↦ ((C.enc p.1 p.2).length : ℝ))
      ((Measure.pi fun _ : Fin n ↦ pX.toMeasure).prod C.commonRandomness) := by
    rw [← hpXn_eq]; refine ⟨hmeas_len.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
      lintegral_prod _ hmeas_len.ennreal_ofReal.aemeasurable, lintegral_fintype]
    refine ENNReal.sum_lt_top.mpr fun x _ ↦ ?_
    rw [(prodInPMF pX n).toMeasure_apply_singleton x (.singleton x)]
    by_cases hx : prodInPMF pX n x = 0; · simp only [hx, mul_zero, ENNReal.zero_lt_top]
    · refine ENNReal.mul_lt_top ?_ ((prodInPMF pX n).apply_ne_top x).lt_top
      simp_rw [hfib_len x hx]; change (∫⁻ z, (fun seq ↦ ENNReal.ofReal (g x seq)) z.1 ∂μZ) < ⊤
      rw [← lintegral_map (hmeas_g x).ennreal_ofReal measurable_fst, hfst]
      exact (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun _ ↦ by positivity)).mp (hfib_int x hx).1.2
  refine ⟨hint, ?_⟩
  rw [StochasticCode.expectedLength_def, ← hpXn_eq,
    integral_prod _ (hpXn_eq ▸ hint), integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, Measure.real, (prodInPMF pX n).toMeasure_apply_singleton x (.singleton x)]
  by_cases hx : prodInPMF pX n x = 0; · rw [hx, ENNReal.toReal_zero, zero_mul, zero_mul]
  · congr 1; rw [integral_congr_ae (Filter.Eventually.of_forall (hfib_len x hx))]
    change (∫ z, (g x) z.1 ∂μZ) = _
    rw [← integral_map measurable_fst.aemeasurable (hmeas_g x).aestronglyMeasurable, hfst]
    exact (hfib_int x hx).2
end GRSCodeConstruction

/-! ### Unconditional Optimal Channel Simulation Rate Bounds and Convergence -/

section PublicResults
universe u v
variable {X : Type u} {Y : Type v} [Finite X] [Finite Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Constructive GRS stochastic code achieving the logarithmic redundancy upper bound**:
for every finite channel $(p_X, p_{Y \mid X})$ and blocklength $n$, there exists an exact
prefix-free stochastic code on the product channel $X^n \to Y^n$ whose expected binary codelength
is bounded by $n I(X; Y) + \log_2(n I(X; Y) + 1) + c$, with $c = \mathrm{grsUniversalConst}$. -/
theorem exists_grsStochasticCode_expectedLength_le (pX : PMF X) (pYGivenX : X → PMF Y) (n : ℕ) :
    let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
    ∃ C : StochasticCode (Fin n → X) (Fin n → Y)
        ((ℕ → (Fin n → Y) × ℝ) × ((Fin n → X) → (Fin n → Y))),
      IsProbabilityMeasure C.commonRandomness ∧ (∀ x : Fin n → X, Measurable (C.simMap x)) ∧
      (∀ x : Fin n → X, C.simLaw x = Measure.pi fun i ↦ κ (x i)) ∧
      (∀ z, InformationTheory.IsPrefixFree (Set.range fun x ↦ C.enc x z)) ∧
      Integrable (fun p : (Fin n → X) × _ ↦ ((C.enc p.1 p.2).length : ℝ))
        ((Measure.pi fun _ : Fin n ↦ pX.toMeasure).prod C.commonRandomness) ∧
      C.expectedLength (Measure.pi fun _ : Fin n ↦ pX.toMeasure) ≤
        (n : ℝ) * channelMutualInfoBits pX.toMeasure κ +
          binaryLog ((n : ℝ) * channelMutualInfoBits pX.toMeasure κ + 1) + grsUniversalConst := by
  classical
  cases nonempty_fintype X; dsimp only
  obtain ⟨b, hsumm_x, hbd⟩ := exists_grs_mixture_golomb_param pX pYGivenX n
  obtain ⟨hprob, hmeas, hex, hpf⟩ := grsStochasticCode_exact_and_pf pX pYGivenX n b
  obtain ⟨hint, hexp⟩ := grsStochasticCode_integrable_and_expectedLength pX pYGivenX n b hsumm_x
  exact ⟨grsStochasticCode pX pYGivenX n b, hprob, hmeas, hex, hpf, hint, hexp.le.trans hbd⟩

/-- **Unconditional upper bound on the optimal $n$-shot channel simulation rate** (Section I,
eq. (4), lines 96–99): $n R_n \le n I(X; Y) + \log_2(n I(X; Y) + 1) + \mathrm{grsUniversalConst}$
for all $n \ge 1$. -/
theorem optimalChannelSimRate_le_upper (pX : PMF X) (pYGivenX : X → PMF Y) {n : ℕ} (hn : 1 ≤ n) :
    let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
    let I := channelMutualInfoBits pX.toMeasure κ
    (n : ℝ) * optimalChannelSimRate.{u, v, max u v} pX.toMeasure κ n ≤
      (n : ℝ) * I + binaryLog ((n : ℝ) * I + 1) + grsUniversalConst := by
  dsimp only
  let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
  obtain ⟨C, _, hmeas, hex, hpf, hint, hle⟩ :=
    exists_grsStochasticCode_expectedLength_le.{u, v} pX pYGivenX n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact ((mul_le_mul_of_nonneg_left (optimalChannelSimRate_le.{u, v, max u v}
    pX.toMeasure κ n C hmeas hex hpf hint) hn_pos.le).trans_eq
    (mul_inv_cancel_left₀ hn_pos.ne' _)).trans hle

/-- **Unconditional convergence of the optimal channel simulation rate** (Section I, line 99):
$R_n \to I(X; Y)$ as $n \to \infty$ for every finite discrete channel. -/
theorem tendsto_optimalChannelSimRate (pX : PMF X) (pYGivenX : X → PMF Y) :
    let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
    Tendsto (optimalChannelSimRate.{u, v, max u v} pX.toMeasure κ) atTop
      (nhds (channelMutualInfoBits pX.toMeasure κ)) :=
  tendsto_rate_of_log_sandwich (c :=
    grsUniversalConst) (channelMutualInfoBits_nonneg pX.toMeasure _)
    (fun _ hn ↦ channelMutualInfoBits_le_optimalChannelSimRate pX pYGivenX (by omega))
    (fun _ hn ↦ optimalChannelSimRate_le_upper pX pYGivenX (by omega))

/-- **Unconditional finite-$n$ logarithmic redundancy bounds**: for all $n \ge 2$,
$0 \le \frac{n(R_n - I)}{\log_2 n} \le 1 + \frac{\log_2(I + 1) + c}{\log_2 n}$. -/
theorem optimalChannelSimRate_logRedundancySeq_bounds (pX : PMF X) (pYGivenX : X → PMF Y)
    {n : ℕ} (hn : 2 ≤ n) :
    let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
    let I := channelMutualInfoBits pX.toMeasure κ
    let R := optimalChannelSimRate.{u, v, max u v} pX.toMeasure κ
    0 ≤ logRedundancySeq I R n ∧
      logRedundancySeq I R n ≤ 1 + (binaryLog (I + 1) + grsUniversalConst) / binaryLog n :=
  ⟨logRedundancySeq_nonneg (by omega)
      (channelMutualInfoBits_le_optimalChannelSimRate pX pYGivenX (by omega)),
    (logRedundancySeq_le_upper hn
      (optimalChannelSimRate_le_upper pX pYGivenX (by omega))).trans
      (upper_logRedundancy_le_one_add (channelMutualInfoBits_nonneg pX.toMeasure _) hn)⟩

/-- **Unconditional asymptotic logarithmic redundancy bounds $0 \le R^{\log} \le 1$** (Section I,
eq. (5), lines 103–105): whenever the limit $R^{\log}$ exists, $0 \le R^{\log} \le 1$. -/
theorem optimalChannelSimRate_logRedundancy_bounds_zero_one (pX : PMF X) (pYGivenX : X → PMF Y)
    {L : ℝ} (hlim : asymptoticLogRedundancy (channelMutualInfoBits pX.toMeasure
        (Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure))
      (optimalChannelSimRate.{u, v, max u v} pX.toMeasure
        (Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure)) L) : 0 ≤ L ∧ L ≤ 1 :=
  asymptoticLogRedundancy_bounds_zero_one (c := grsUniversalConst)
    (channelMutualInfoBits_nonneg pX.toMeasure _)
    (fun _ hn ↦ channelMutualInfoBits_le_optimalChannelSimRate pX pYGivenX (by omega))
    (fun _ hn ↦ optimalChannelSimRate_le_upper pX pYGivenX (by omega)) hlim

/-- **Unconditional $\liminf$ and $\limsup$ logarithmic redundancy bounds**: without assuming
existence of the limit $R^{\log}$, $0 \le \liminf \frac{n(R_n - I)}{\log_2 n}$ and
$\limsup \frac{n(R_n - I)}{\log_2 n} \le 1$. -/
theorem optimalChannelSimRate_liminf_limsup_bounds (pX : PMF X) (pYGivenX : X → PMF Y) :
    let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
    let I := channelMutualInfoBits pX.toMeasure κ
    let R := optimalChannelSimRate.{u, v, max u v} pX.toMeasure κ
    0 ≤ liminf (logRedundancySeq I R) atTop ∧ limsup (logRedundancySeq I R) atTop ≤ 1 := by
  dsimp only
  let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
  let I := channelMutualInfoBits pX.toMeasure κ
  let R := optimalChannelSimRate.{u, v, max u v} pX.toMeasure κ
  let C : ℝ := binaryLog (I + 1) + grsUniversalConst
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ (Real.exp (-1) + 1) / Real.log 2 := by
      have := Real.exp_pos (-1); have := log_two_pos'; positivity
    have h2 : 0 ≤ binaryLog ((Real.exp (-1) + 1) / Real.log 2 + 2) := binaryLog_nonneg (by linarith)
    have h3 : 0 ≤ binaryLog (I + 1) :=
      binaryLog_nonneg (by linarith [channelMutualInfoBits_nonneg pX.toMeasure κ])
    dsimp [C]; rw [grsUniversalConst_def]; linarith
  have hlo : ∀ n : ℕ, 2 ≤ n → 0 ≤ logRedundancySeq I R n := fun _ hn ↦
    (optimalChannelSimRate_logRedundancySeq_bounds pX pYGivenX hn).1
  have hhi : ∀ n : ℕ, 2 ≤ n → logRedundancySeq I R n ≤ 1 + C / binaryLog n := fun _ hn ↦
    (optimalChannelSimRate_logRedundancySeq_bounds pX pYGivenX hn).2
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (logRedundancySeq I R) :=
    ⟨0, eventually_atTop.mpr ⟨2, hlo⟩⟩
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (logRedundancySeq I R) :=
    ⟨1 + C, eventually_atTop.mpr ⟨2, fun n hn ↦ (hhi n hn).trans (add_le_add le_rfl
      (div_le_self hC_nn <| by
        rw [← binaryLog_two]; exact binaryLog_le_binaryLog (by norm_num) (by exact_mod_cast hn)))⟩⟩
  refine ⟨le_liminf_of_le hbdd_above.isCoboundedUnder_ge (eventually_atTop.mpr ⟨2, hlo⟩), ?_⟩
  have h1 : Tendsto (fun n : ℕ ↦ 1 + C / binaryLog n) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ C / binaryLog n) atTop (nhds 0) := by
      simp_rw [binaryLog_eq_log_div_log_two, div_eq_mul_inv]
      simpa using (Tendsto.inv_tendsto_atTop <| Tendsto.atTop_mul_const (inv_pos.mpr log_two_pos')
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
    simpa using tendsto_const_nhds.add h0
  exact (limsup_le_limsup (eventually_atTop.mpr ⟨2, hhi⟩)
    hbdd_below.isCoboundedUnder_le h1.isBoundedUnder_le).trans_eq h1.limsup_eq
end PublicResults
end Papers.arxiv_2604_06055
