module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.RingTheory.Binomial

/-!
# Dry-Day Bernoulli Model and Conditional Factorization

This module formalizes the dry-day Bernoulli mixture model (`0 ≤ q ≤ 1`), binomial wet-day
count law (`\label{Binomial}`), and conditional factorization of `(K_n, M_n)` given `n_W = m`
(`\label{PqKM}`) in Majumdar, Sabhapandit, and Schehr (`arXiv:2610.23217v1`). Double generating
functions and covariance formulas are formalized in
`Papers.«arxiv-2610.23217».DryDayDoubleGF` and
`Papers.«arxiv-2610.23217».DryDayCovariance`.

## Main declarations

- `Papers.«arxiv-2610.23217».wetDayCount`: number `n_W` of positive (wet-day) entries among the
  first `n` observations.
- `Papers.«arxiv-2610.23217».probReal_wetDayCount_eq`: binomial distribution
  `P(n_W = m | n) = C(n, m) (1 - q)^m q^{n - m}` (`\label{Binomial}`).
- `Papers.«arxiv-2610.23217».wetRecordCount_and_prefixMax_eq_zero_of_wetDayCount_eq_zero`,
  `Papers.«arxiv-2610.23217».ae_wetRecordCount_and_prefixMax_eq_zero_of_wetDayCount_eq_zero`:
  almost-sure vanishing `K_n = M_n = 0` when `n_W = 0` (`\label{PqKM}`).
- `Papers.«arxiv-2610.23217».hasLaw_wetSubsequence_cond_wetPattern`,
  `Papers.«arxiv-2610.23217».hasLaw_wetRecordCount_prefixMax_cond_wetPattern`,
  `Papers.«arxiv-2610.23217».hasLaw_wetRecordCount_prefixMax_cond_wetDayCount`,
  `Papers.«arxiv-2610.23217».indepFun_wetRecordCount_prefixMax_cond_wetDayCount`: conditional
  independence and product law of `(K_n, M_n)` given `n_W = m` (`\label{PqKM}`).
- `Papers.«arxiv-2610.23217».condExp_wetRecordCount_eq_harmonic`,
  `Papers.«arxiv-2610.23217».wetDensityMeasure`,
  `Papers.«arxiv-2610.23217».condExp_prefixMax_eq_integral_one_sub_wetCdf_pow`: conditional
  expectations `𝔼[K_n | n_W = m] = H_m` and `𝔼[M_n | n_W = m] = ∫_0^∞ (1 - F(M)^m) dM`
  (`\label{PqKM}`).

## Source correspondence

- `Draft_prl_sub.tex`, Dry-day model section (`\label{Binomial}`, `\label{PqKM}`, lines
  137–149).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2610_23217

/-! ### 1. Wet-Day Count and Binomial Law -/

/-- Number `n_W` of wet-day observations (`0 < X j`) among the first `n` entries
`{X 0, ..., X (n - 1)}`. -/
def wetDayCount (X : ℕ → ℝ) (n : ℕ) : ℕ := by
  classical exact #{j ∈ Finset.range n | 0 < X j}

/-- Definitional unfolding of `wetDayCount`. -/
theorem wetDayCount_def (X : ℕ → ℝ) (n : ℕ) :
    wetDayCount X n = (by classical exact #{j ∈ Finset.range n | 0 < X j}) := by
  rw [wetDayCount]

/-- At `n = 0`, `wetDayCount X 0 = 0`. -/
@[simp]
theorem wetDayCount_zero (X : ℕ → ℝ) : wetDayCount X 0 = 0 := by
  classical
  simp [wetDayCount]

/-- The wet-day count in the first `n` steps never exceeds `n`. -/
theorem wetDayCount_le (X : ℕ → ℝ) (n : ℕ) : wetDayCount X n ≤ n := by
  classical
  rw [wetDayCount_def]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- For nonnegative entries `0 ≤ X j`, `wetDayCount X n = 0` iff all `n` entries vanish. -/
theorem wetDayCount_eq_zero_iff {X : ℕ → ℝ} {n : ℕ} (hnonneg : ∀ j < n, 0 ≤ X j) :
    wetDayCount X n = 0 ↔ ∀ j < n, X j = 0 := by
  classical
  rw [wetDayCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_range, not_lt]
  refine ⟨fun h j hj ↦ le_antisymm (h hj) (hnonneg j hj), fun h j hj ↦ ?_⟩
  rw [h j hj]

/-- `wetDayCount X n = n` iff every entry `X j` (`j < n`) is strictly positive. -/
theorem wetDayCount_eq_self_iff (X : ℕ → ℝ) (n : ℕ) :
    wetDayCount X n = n ↔ ∀ j < n, 0 < X j := by
  classical
  rw [wetDayCount_def]
  have hsub : (Finset.range n).filter (fun j ↦ 0 < X j) ⊆ Finset.range n :=
    Finset.filter_subset _ _
  have hcard : #(Finset.range n) = n := Finset.card_range n
  calc
    #((Finset.range n).filter (fun j ↦ 0 < X j)) = n
        ↔ #((Finset.range n).filter (fun j ↦ 0 < X j)) = #(Finset.range n) := by rw [hcard]
    _ ↔ (Finset.range n).filter (fun j ↦ 0 < X j) = Finset.range n :=
          ⟨fun h ↦ Finset.eq_of_subset_of_card_le hsub (le_of_eq h.symm),
           fun h ↦ congrArg Finset.card h⟩
    _ ↔ ∀ j < n, 0 < X j := by simp [Finset.filter_eq_self]

/-- Event that the wet-day indices among `{0, ..., n - 1}` form the exact subset `S`. -/
def wetPatternEvent {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (S : Finset ℕ) : Set Ω :=
  {ω | ∀ j ∈ Finset.range n, j ∈ S ↔ 0 < X j ω}

/-- Definitional unfolding of `wetPatternEvent`. -/
theorem wetPatternEvent_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (S : Finset ℕ) :
    wetPatternEvent X n S = {ω | ∀ j ∈ Finset.range n, j ∈ S ↔ 0 < X j ω} := by
  rw [wetPatternEvent]

private lemma cond_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E E' : Set Ω} (hae : E =ᵐ[P] E') :
    P[| E] = P[| E'] := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hae,
    Measure.restrict_congr_set hae]

private lemma dryDayMixture_Ioi_zero {q : ℝ} (μf : Measure ℝ) [IsProbabilityMeasure μf]
    (hμf0 : μf (Set.Iic 0) = 0) :
    dryDayMixture q μf (Set.Ioi 0) = ENNReal.ofReal (1 - q) := by
  have hμf_pos : μf (Set.Ioi 0) = 1 := by
    rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top μf _), hμf0,
      measure_univ, tsub_zero]
  rw [dryDayMixture_def]
  simp [hμf_pos]

private lemma dryDayMixture_real_Ioi_zero {q : ℝ} (hq1 : q ≤ 1)
    (μf : Measure ℝ) [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0) :
    (dryDayMixture q μf).real (Set.Ioi 0) = 1 - q := by
  rw [measureReal_def, dryDayMixture_Ioi_zero μf hμf0, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]

private lemma dryDayMixture_Iic_zero {q : ℝ} (μf : Measure ℝ) (hμf0 : μf (Set.Iic 0) = 0) :
    dryDayMixture q μf (Set.Iic 0) = ENNReal.ofReal q := by
  rw [dryDayMixture_def]
  simp [hμf0]

private lemma dryDayMixture_real_Iic_zero {q : ℝ} (hq0 : 0 ≤ q)
    (μf : Measure ℝ) (hμf0 : μf (Set.Iic 0) = 0) :
    (dryDayMixture q μf).real (Set.Iic 0) = q := by
  rw [measureReal_def, dryDayMixture_Iic_zero μf hμf0, ENNReal.toReal_ofReal hq0]

private lemma dryDayMixture_Iio_zero {q : ℝ} (μf : Measure ℝ) (hμf0 : μf (Set.Iic 0) = 0) :
    dryDayMixture q μf (Set.Iio 0) = 0 := by
  have hμf_neg : μf (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self hμf0
  rw [dryDayMixture_def]
  simp [hμf_neg]

private lemma dryDayMixture_Ioi_inter {q : ℝ} (μf : Measure ℝ) (hμf0 : μf (Set.Iic 0) = 0)
    (s : Set ℝ) :
    dryDayMixture q μf (Set.Ioi 0 ∩ s) = ENNReal.ofReal (1 - q) * μf s := by
  have h0 : (0 : ℝ) ∉ Set.Ioi 0 ∩ s := fun h ↦ lt_irrefl 0 h.1
  have hμf_eq : μf (Set.Ioi 0 ∩ s) = μf s := by
    refine measure_congr ?_
    have hae : ∀ᵐ x ∂μf, x ∈ Set.Ioi 0 := by
      rw [ae_iff]
      have hset : {a | a ∉ Set.Ioi (0 : ℝ)} = Set.Iic 0 := by ext a; simp
      rw [hset]
      exact hμf0
    filter_upwards [hae] with x hx
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
  rw [dryDayMixture_def]
  simp [h0, hμf_eq]

private lemma dryDayMixture_real_Iic_of_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μf : Measure ℝ) [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    {M : ℝ} (hM : 0 ≤ M) :
    (dryDayMixture q μf).real (Set.Iic M) = q + (1 - q) * μf.real (Set.Ioc 0 M) := by
  have : IsProbabilityMeasure (dryDayMixture q μf) :=
    isProbabilityMeasure_dryDayMixture hq0 hq1 μf
  have hsplit : Set.Iic M = Set.Iic 0 ∪ Set.Ioc 0 M := (Set.Iic_union_Ioc_eq_Iic hM).symm
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 M) := Set.Iic_disjoint_Ioc le_rfl
  rw [hsplit, measureReal_union hdisj measurableSet_Ioc, dryDayMixture_real_Iic_zero hq0 μf hμf0]
  congr 1
  have hIoc_inter : Set.Ioi 0 ∩ Set.Ioc 0 M = Set.Ioc 0 M :=
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self
  rw [measureReal_def, ← hIoc_inter, dryDayMixture_Ioi_inter μf hμf0,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1), measureReal_def,
    hIoc_inter]

private lemma wetPatternEvent_eq_iInter {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (S : Finset ℕ) :
    wetPatternEvent X n S =
      ⋂ j ∈ Finset.range n, (X j) ⁻¹' (if j ∈ S then Set.Ioi 0 else Set.Iic 0) := by
  ext ω
  simp only [wetPatternEvent_def, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · by_cases hjS : j ∈ S
    · simp [hjS, (h j hj).mp hjS]
    · simp [hjS, not_lt.mp ((h j hj).not.mp hjS)]
  · have hj' := h j hj
    by_cases hjS : j ∈ S
    · simp only [hjS, ↓reduceIte, Set.mem_Ioi] at hj'
      exact ⟨fun _ ↦ hj', fun _ ↦ hjS⟩
    · simp only [hjS, ↓reduceIte, Set.mem_Iic] at hj'
      exact ⟨fun h1 ↦ (hjS h1).elim, fun h2 ↦ (not_le.mpr h2 hj').elim⟩

private lemma measurableSet_wetPatternEvent {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (n : ℕ) (S : Finset ℕ) :
    MeasurableSet (wetPatternEvent X n S) := by
  rw [wetPatternEvent_eq_iInter]
  refine Finset.measurableSet_biInter (Finset.range n) fun j _ ↦ ?_
  by_cases hjS : j ∈ S
  · simp only [hjS, ↓reduceIte]
    exact measurableSet_Ioi.preimage (hmeas j)
  · simp only [hjS, ↓reduceIte]
    exact measurableSet_Iic.preimage (hmeas j)

private lemma setOf_wetDayCount_eq_biUnion {Ω : Type*} (X : ℕ → Ω → ℝ) (n m : ℕ) :
    {ω | wetDayCount (fun j ↦ X j ω) n = m} =
      ⋃ S ∈ (Finset.range n).powersetCard m, wetPatternEvent X n S := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, wetDayCount_def, Set.mem_iUnion, Finset.mem_powersetCard,
    wetPatternEvent_def, exists_prop]
  refine ⟨fun h ↦ ⟨(Finset.range n).filter (fun j ↦ 0 < X j ω),
    ⟨Finset.filter_subset _ _, h⟩, fun j hj ↦ by simp [hj]⟩, ?_⟩
  rintro ⟨S, ⟨hSn, hScard⟩, hS⟩
  have heq : (Finset.range n).filter (fun j ↦ 0 < X j ω) = S := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hj, hx⟩ ↦ (hS j hj).mpr hx, fun hj ↦ ⟨hSn hj, (hS j (hSn hj)).mp hj⟩⟩
  rw [heq, hScard]

private lemma univ_eq_biUnion_wetPatternEvent {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) :
    (Set.univ : Set Ω) = ⋃ S ∈ (Finset.range n).powerset, wetPatternEvent X n S := by
  classical
  ext ω
  simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_powerset, wetPatternEvent_def,
    exists_prop, true_iff]
  exact ⟨(Finset.range n).filter (fun j ↦ 0 < X j ω), Finset.filter_subset _ _,
    fun j hj ↦ by simp [hj]⟩

private lemma disjoint_wetPatternEvent {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ)
    {S₁ S₂ : Finset ℕ} (hS₁ : S₁ ⊆ Finset.range n) (hS₂ : S₂ ⊆ Finset.range n)
    (hne : S₁ ≠ S₂) :
    Disjoint (wetPatternEvent X n S₁) (wetPatternEvent X n S₂) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  apply hne
  ext j
  rw [wetPatternEvent_def] at h1 h2
  exact ⟨fun hj ↦ (h2 j (hS₁ hj)).mpr ((h1 j (hS₁ hj)).mp hj),
    fun hj ↦ (h1 j (hS₂ hj)).mpr ((h2 j (hS₂ hj)).mp hj)⟩

private lemma measurable_prefixMax_of {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (fun ω ↦ prefixMax (fun j ↦ X j ω) n) := by
  by_cases hn : 0 < n
  · have heq : (fun ω ↦ prefixMax (fun j ↦ X j ω) n) =
        (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)) X := by
      ext ω; rw [prefixMax_of_pos _ hn]; simp
    rw [heq]
    exact Finset.measurable_sup' _ fun j _ ↦ hmeas j
  · have heq : (fun ω ↦ prefixMax (fun j ↦ X j ω) n) = fun _ ↦ 0 := by
      ext ω; rw [prefixMax_def, dite_eq_right hn]
    rw [heq]
    exact measurable_const

private lemma measurable_wetRecordCount_of {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (fun ω ↦ wetRecordCount (fun j ↦ X j ω) n) := by
  classical
  simp only [wetRecordCount_def]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hset : MeasurableSet {ω | IsWetRecord (fun r ↦ X r ω) j} := by
    have heq : {ω | IsWetRecord (fun r ↦ X r ω) j} =
        {ω | 0 < X j ω} ∩ ⋂ r : {r : ℕ // r < j}, {ω | X r.1 ω < X j ω} := by
      ext ω; simp [isWetRecord_iff, ProbabilityTheory.isStrictRecord_iff]
    rw [heq]
    exact (measurableSet_lt measurable_const (hmeas j)).inter
      (MeasurableSet.iInter fun r ↦ measurableSet_lt (hmeas r.1) (hmeas j))
  have hite : (fun ω ↦ wetRecordIndicator (fun r ↦ X r ω) j) =
      fun ω ↦ if IsWetRecord (fun r ↦ X r ω) j then 1 else 0 := by
    ext ω; rw [wetRecordIndicator_def]
  rw [hite]
  exact Measurable.ite hset measurable_const measurable_const

private lemma wetRecordCount_le_bound (x : ℕ → ℝ) (n : ℕ) : wetRecordCount x n ≤ n := by
  classical
  rw [wetRecordCount_def]
  calc
    ∑ j ∈ Finset.range n, wetRecordIndicator x j ≤ ∑ _j ∈ Finset.range n, 1 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [wetRecordIndicator_def]
      split_ifs <;> norm_num
    _ = n := by simp

private lemma measureReal_wetPatternEvent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) {n m : ℕ}
    {S : Finset ℕ} (hSn : S ⊆ Finset.range n) (hScard : S.card = m) :
    P.real (wetPatternEvent X n S) = (1 - q) ^ m * q ^ (n - m) := by
  rw [wetPatternEvent_eq_iInter]
  have hind' := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind (Finset.range n)
    (sets := fun j ↦ if j ∈ S then Set.Ioi 0 else Set.Iic 0) (fun j _ ↦ by
      by_cases hj : j ∈ S <;> simp [hj, measurableSet_Ioi, measurableSet_Iic])
  rw [measureReal_def, hind', ENNReal.toReal_prod]
  have hterm (j : ℕ) (_hj : j ∈ Finset.range n) :
      (P (X j ⁻¹' (if j ∈ S then Set.Ioi 0 else Set.Iic 0))).toReal =
        if j ∈ S then 1 - q else q := by
    have hmapj : P.map (X j) = dryDayMixture q μf := (hid j).map_eq.trans hmap
    by_cases hjS : j ∈ S
    · simp only [hjS, ↓reduceIte]
      rw [← Measure.map_apply_of_aemeasurable (hid j).aemeasurable_fst measurableSet_Ioi,
        hmapj, ← measureReal_def, dryDayMixture_real_Ioi_zero hq1 μf hμf0]
    · simp only [hjS, ↓reduceIte]
      rw [← Measure.map_apply_of_aemeasurable (hid j).aemeasurable_fst measurableSet_Iic,
        hmapj, ← measureReal_def, dryDayMixture_real_Iic_zero hq0 μf hμf0]
  calc
    ∏ j ∈ Finset.range n, (P (X j ⁻¹' (if j ∈ S then Set.Ioi 0 else Set.Iic 0))).toReal
        = ∏ j ∈ Finset.range n, (if j ∈ S then (1 - q) else q) :=
          Finset.prod_congr rfl hterm
    _ = (∏ _j ∈ (Finset.range n).filter (· ∈ S), (1 - q)) *
          (∏ _j ∈ (Finset.range n).filter (· ∉ S), q) := by
          classical
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n) (· ∈ S)
            (fun j ↦ if j ∈ S then 1 - q else q)]
          congr 1
          · refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp [(Finset.mem_filter.mp hj).2]
          · refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp [(Finset.mem_filter.mp hj).2]
    _ = (1 - q) ^ m * q ^ (n - m) := by
          classical
          have h1 : (Finset.range n).filter (· ∈ S) = S :=
            Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hSn)
          have h2 : (Finset.range n).filter (· ∉ S) = Finset.range n \ S := by
            ext j; simp [Finset.mem_sdiff]
          have hcard2 : #(Finset.range n \ S) = n - m := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSn, Finset.card_range, hScard]
          rw [h1, h2, Finset.prod_const, hScard, Finset.prod_const, hcard2]

/-- **Binomial distribution of wet-day count (`\label{Binomial}`):** for `n` i.i.d. observations
drawn from `dryDayMixture q μf`, the number `n_W` of wet days (`X j > 0`) follows the
`Binomial(n, 1 - q)` distribution. -/
theorem probReal_wetDayCount_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) (n m : ℕ) :
    P.real {ω | wetDayCount (fun j ↦ X j ω) n = m} =
      (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) := by
  by_cases hmn : m ≤ n
  · let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
    have hX'meas (j : ℕ) : Measurable (X' j) := (hid j).aemeasurable_fst.measurable_mk
    have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
      ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
    have hset_ae : {ω | wetDayCount (fun j ↦ X j ω) n = m} =ᵐ[P]
        {ω | wetDayCount (fun j ↦ X' j ω) n = m} := by
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [measureReal_congr hset_ae, setOf_wetDayCount_eq_biUnion, measureReal_biUnion_finset]
    · have hsum : ∑ S ∈ (Finset.range n).powersetCard m, P.real (wetPatternEvent X' n S) =
          ∑ _S ∈ (Finset.range n).powersetCard m, (1 - q) ^ m * q ^ (n - m) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [Finset.mem_powersetCard] at hS
        have hpat_ae : wetPatternEvent X' n S =ᵐ[P] wetPatternEvent X n S := by
          filter_upwards [hae] with ω hω
          simp [wetPatternEvent_def, hω]
        rw [measureReal_congr hpat_ae]
        exact measureReal_wetPatternEvent hq0 hq1 hμf0 hind hid hmap hS.1 hS.2
      rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul,
        mul_assoc]
    · intro S₁ hS₁ S₂ hS₂ hne
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
      exact disjoint_wetPatternEvent X' n hS₁.1 hS₂.1 hne
    · intro S _
      exact measurableSet_wetPatternEvent hX'meas n S
  · have hempty : {ω | wetDayCount (fun j ↦ X j ω) n = m} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hle := wetDayCount_le (fun j ↦ X j ω) n
      omega
    rw [hempty, measureReal_empty, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hmn)]
    simp

/-! ### 2. Conditional Factorization Given Wet-Day Count -/

/-- When all entries `X j` (`j < n`) are nonnegative and `wetDayCount X n = 0`, both the wet-day
record count `K` and global maximum `M` vanish (`\label{PqKM}`, `n_W = 0` case). -/
theorem wetRecordCount_and_prefixMax_eq_zero_of_wetDayCount_eq_zero
    {X : ℕ → ℝ} {n : ℕ} (hnonneg : ∀ j < n, 0 ≤ X j) (hwet : wetDayCount X n = 0) :
    wetRecordCount X n = 0 ∧ prefixMax X n = 0 :=
  wetRecordCount_and_prefixMax_eq_zero_of_all_dry
    ((wetDayCount_eq_zero_iff hnonneg).mp hwet)

private lemma ae_all_nonneg_of_dryDayMixture
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {q : ℝ} {μf : Measure ℝ}
    (hμf0 : μf (Set.Iic 0) = 0) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ j < n, 0 ≤ X j ω := by
  rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro _
  have hneg0 : P {ω | X j ω < 0} = 0 := by
    have hset : {ω | X j ω < 0} = X j ⁻¹' Set.Iio 0 := rfl
    rw [hset, ← Measure.map_apply_of_aemeasurable (hid j).aemeasurable_fst measurableSet_Iio,
      (hid j).map_eq, hmap]
    exact dryDayMixture_Iio_zero μf hμf0
  rw [ae_iff]
  have hcompl : {a | ¬ (0 ≤ X j a)} = {ω | X j ω < 0} := by ext a; simp
  rw [hcompl]
  exact hneg0

/-- Almost surely under the dry-day mixture law, if `wetDayCount = 0` then `K = 0` and `M = 0`. -/
theorem ae_wetRecordCount_and_prefixMax_eq_zero_of_wetDayCount_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {q : ℝ} {μf : Measure ℝ}
    (hμf0 : μf (Set.Iic 0) = 0) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) (n : ℕ) :
    ∀ᵐ ω ∂P, wetDayCount (fun j ↦ X j ω) n = 0 →
      wetRecordCount (fun j ↦ X j ω) n = 0 ∧ prefixMax (fun j ↦ X j ω) n = 0 := by
  filter_upwards [ae_all_nonneg_of_dryDayMixture hμf0 hid hmap n] with ω hω hwet
  exact wetRecordCount_and_prefixMax_eq_zero_of_wetDayCount_eq_zero hω hwet

private def invOrderEmb {S : Finset ℕ} {m : ℕ} (hScard : S.card = m) (j : ℕ) (hj : j ∈ S) :
    Fin m :=
  Classical.choose (by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (h := hScard)] at hj
    exact hj)

private lemma orderEmbOfFin_invOrderEmb {S : Finset ℕ} {m : ℕ} (hScard : S.card = m)
    (j : ℕ) (hj : j ∈ S) :
    S.orderEmbOfFin hScard (invOrderEmb hScard j hj) = j :=
  Classical.choose_spec (by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (h := hScard)] at hj
    exact hj)

private def subseqFromFinset {S : Finset ℕ} {m : ℕ} (hScard : S.card = m)
    (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  if hk : k < m then x (S.orderEmbOfFin hScard ⟨k, hk⟩) else 0

private lemma subseqFromFinset_of_lt {S : Finset ℕ} {m : ℕ} (hScard : S.card = m)
    (x : ℕ → ℝ) {k : ℕ} (hk : k < m) :
    subseqFromFinset hScard x k = x (S.orderEmbOfFin hScard ⟨k, hk⟩) := by
  rw [subseqFromFinset, dite_eq_left hk]

private lemma prefixMax_eq_subseq_of_wetPattern
    {x : ℕ → ℝ} {n m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ}
    (hSn : S ⊆ Finset.range n) (hScard : S.card = m)
    (hnonneg : ∀ j < n, 0 ≤ x j) (hpat : ∀ j ∈ Finset.range n, j ∈ S ↔ 0 < x j) :
    prefixMax x n = prefixMax (subseqFromFinset hScard x) m := by
  have hS_le : m ≤ n := by
    have hcard := Finset.card_le_card hSn
    rw [hScard, Finset.card_range] at hcard
    exact hcard
  have hn : 0 < n := lt_of_lt_of_le hm hS_le
  rw [prefixMax_of_pos x hn, prefixMax_of_pos (subseqFromFinset hScard x) hm]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    by_cases hjS : j ∈ S
    · have heq : x j = subseqFromFinset hScard x (invOrderEmb hScard j hjS).1 := by
        rw [subseqFromFinset_of_lt hScard x (invOrderEmb hScard j hjS).2]
        exact congrArg x (orderEmbOfFin_invOrderEmb hScard j hjS).symm
      rw [heq]
      exact Finset.le_sup' (subseqFromFinset hScard x)
        (Finset.mem_range.mpr (invOrderEmb hScard j hjS).2)
    · have hx0 : x j = 0 := le_antisymm (not_lt.mp ((hpat j hj).not.mp hjS)) (hnonneg j hjlt)
      have h0pos : 0 < subseqFromFinset hScard x 0 := by
        rw [subseqFromFinset_of_lt hScard x hm]
        have hmem0 : S.orderEmbOfFin hScard ⟨0, hm⟩ ∈ S :=
          Finset.orderEmbOfFin_mem S hScard ⟨0, hm⟩
        exact (hpat _ (hSn hmem0)).mp hmem0
      rw [hx0]
      exact le_trans (le_of_lt h0pos)
        (Finset.le_sup' (subseqFromFinset hScard x) (Finset.mem_range.mpr hm))
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    have hilt : i < m := Finset.mem_range.mp hi
    rw [subseqFromFinset_of_lt hScard x hilt]
    have hmem : S.orderEmbOfFin hScard ⟨i, hilt⟩ ∈ Finset.range n :=
      hSn (Finset.orderEmbOfFin_mem S hScard ⟨i, hilt⟩)
    exact Finset.le_sup' x hmem

private lemma wetRecordCount_eq_subseq_of_wetPattern
    {x : ℕ → ℝ} {n m : ℕ} {S : Finset ℕ}
    (hSn : S ⊆ Finset.range n) (hScard : S.card = m)
    (hnonneg : ∀ j < n, 0 ≤ x j) (hpat : ∀ j ∈ Finset.range n, j ∈ S ↔ 0 < x j) :
    wetRecordCount x n = recordCount (subseqFromFinset hScard x) m := by
  classical
  let ι : Fin m ↪o ℕ := S.orderEmbOfFin hScard
  rw [wetRecordCount_def, recordCount_def]
  have hsplit : ∑ j ∈ Finset.range n, wetRecordIndicator x j =
      ∑ j ∈ S, wetRecordIndicator x j := by
    refine (Finset.sum_subset hSn fun j hj hjS ↦ ?_).symm
    rw [wetRecordIndicator_eq_zero_iff, isWetRecord_iff, not_and_or]
    exact Or.inl ((hpat j hj).not.mp hjS)
  rw [hsplit, ← Fin.sum_univ_eq_sum_range]
  have hbij : ∑ j ∈ S, wetRecordIndicator x j =
      ∑ i : Fin m, wetRecordIndicator x (ι i) := by
    refine (Finset.sum_bij (fun (i : Fin m) _ ↦ ι i)
      (fun (i : Fin m) _ ↦ Finset.orderEmbOfFin_mem S hScard i)
      (fun i₁ _ i₂ _ h ↦ ι.injective h)
      (fun j hj ↦ ⟨invOrderEmb hScard j hj, Finset.mem_univ _,
        orderEmbOfFin_invOrderEmb hScard j hj⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiS : ι i ∈ S := Finset.orderEmbOfFin_mem S hScard i
  have hipos : 0 < x (ι i) := (hpat (ι i) (hSn hiS)).mp hiS
  have hiff : IsWetRecord x (ι i) ↔ IsStrictRecord (subseqFromFinset hScard x) i.1 := by
    rw [isWetRecord_iff, ProbabilityTheory.isStrictRecord_iff, ProbabilityTheory.isStrictRecord_iff]
    refine ⟨fun ⟨_, hrec⟩ k hk ↦ ?_, fun hrec ↦ ⟨hipos, fun r hr ↦ ?_⟩⟩
    · have hklt : k < m := lt_trans hk i.2
      rw [subseqFromFinset_of_lt hScard x hklt, subseqFromFinset_of_lt hScard x i.2]
      exact hrec (ι ⟨k, hklt⟩) (ι.strictMono (Fin.mk_lt_mk.mpr hk))
    · have hrlt : r < n := lt_trans hr (Finset.mem_range.mp (hSn hiS))
      by_cases hrS : r ∈ S
      · let k : Fin m := invOrderEmb hScard r hrS
        have hkr : ι k = r := orderEmbOfFin_invOrderEmb hScard r hrS
        have hklt : k < i := ι.strictMono.lt_iff_lt.mp (hkr.symm ▸ hr)
        have hsub := hrec k.1 hklt
        rwa [subseqFromFinset_of_lt hScard x k.2, subseqFromFinset_of_lt hScard x i.2, hkr] at hsub
      · have hr0 : x r = 0 :=
          le_antisymm (not_lt.mp ((hpat r (Finset.mem_range.mpr hrlt)).not.mp hrS))
            (hnonneg r hrlt)
        rw [hr0]
        exact hipos
  by_cases hwet : IsWetRecord x (ι i)
  · rw [(wetRecordIndicator_eq_one_iff x (ι i)).mpr hwet, ProbabilityTheory.recordIndicator_def]
    simp [hiff.mp hwet]
  · rw [(wetRecordIndicator_eq_zero_iff x (ι i)).mpr hwet, ProbabilityTheory.recordIndicator_def]
    simp [mt hiff.mpr hwet]

private lemma hasLaw_wetSubsequence_cond_wetPattern_of_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) {n m : ℕ}
    {S : Finset ℕ} (hSn : S ⊆ Finset.range n) (hScard : S.card = m)
    (hPpos : P (wetPatternEvent X n S) ≠ 0) :
    HasLaw (fun ω (i : Fin m) ↦ X (S.orderEmbOfFin hScard i) ω)
      (Measure.pi fun _ : Fin m ↦ μf) (P[| wetPatternEvent X n S]) := by
  let ι : Fin m ↪o ℕ := S.orderEmbOfFin hScard
  let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
  have hX'meas (j : ℕ) : Measurable (X' j) := (hid j).aemeasurable_fst.measurable_mk
  have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
    ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
  have hpat_ae : wetPatternEvent X n S =ᵐ[P] wetPatternEvent X' n S := by
    filter_upwards [hae] with ω hω
    simp [wetPatternEvent_def, hω]
  have hcond_eq : P[| wetPatternEvent X n S] = P[| wetPatternEvent X' n S] :=
    cond_eq_of_ae_eq hpat_ae
  have hmeas : AEMeasurable (fun ω (i : Fin m) ↦ X (ι i) ω) (P[| wetPatternEvent X n S]) := by
    refine aemeasurable_pi_iff.mpr fun i ↦ ?_
    exact ((hid (ι i)).aemeasurable_fst).mono_ac cond_absolutelyContinuous
  refine ⟨hmeas, ?_⟩
  have hpos : P (wetPatternEvent X' n S) ≠ 0 := by rwa [← measure_congr hpat_ae]
  rw [hcond_eq]
  have hsub_ae : (fun ω (i : Fin m) ↦ X (ι i) ω) =ᵐ[P[| wetPatternEvent X' n S]]
      (fun ω (i : Fin m) ↦ X' (ι i) ω) := by
    filter_upwards [cond_absolutelyContinuous hae] with ω hω
    funext i
    exact hω (ι i)
  rw [Measure.map_congr hsub_ae]
  refine (Measure.pi_eq fun A hA ↦ ?_).symm
  have hmeas' : Measurable (fun ω (i : Fin m) ↦ X' (ι i) ω) :=
    measurable_pi_iff.mpr fun i ↦ hX'meas (ι i)
  rw [Measure.map_apply hmeas' (MeasurableSet.univ_pi hA),
    cond_apply (measurableSet_wetPatternEvent hX'meas n S)]
  let B (j : ℕ) : Set ℝ :=
    if h : j ∈ S then Set.Ioi 0 ∩ A (invOrderEmb hScard j h) else Set.Iic 0
  have hinter : wetPatternEvent X' n S ∩
      (fun ω (i : Fin m) ↦ X' (ι i) ω) ⁻¹' Set.univ.pi A =
      ⋂ j ∈ Finset.range n, (X' j) ⁻¹' B j := by
    ext ω
    simp only [wetPatternEvent_eq_iInter, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_univ_pi]
    refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_, fun h ↦ ⟨fun j hj ↦ ?_, fun i ↦ ?_⟩⟩
    · have hj1 := h1 j hj
      dsimp only [B]
      by_cases hjS : j ∈ S
      · rw [dite_eq_left hjS]
        simp only [hjS, ↓reduceIte, Set.mem_Ioi] at hj1
        refine ⟨hj1, ?_⟩
        have hidx := h2 (invOrderEmb hScard j hjS)
        rwa [orderEmbOfFin_invOrderEmb hScard j hjS] at hidx
      · rw [dite_eq_right hjS]
        simpa [hjS] using hj1
    · have hj' := h j hj
      dsimp only [B] at hj'
      by_cases hjS : j ∈ S
      · rw [dite_eq_left hjS] at hj'; simp [hjS, hj'.1]
      · rw [dite_eq_right hjS] at hj'; simpa [hjS] using hj'
    · have hiS : ι i ∈ S := Finset.orderEmbOfFin_mem S hScard i
      have hj' := h (ι i) (hSn hiS)
      dsimp only [B] at hj'
      rw [dite_eq_left hiS] at hj'
      have hidx_eq : invOrderEmb hScard (ι i) hiS = i :=
        ι.injective (orderEmbOfFin_invOrderEmb hScard _ _)
      rw [hidx_eq] at hj'
      exact hj'.2
  rw [hinter]
  have hindX' : iIndepFun X' P := hind.congr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
  have hind' := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindX' (Finset.range n)
    (sets := B) (fun j _ ↦ by
      dsimp only [B]
      split_ifs with hjS
      · exact measurableSet_Ioi.inter (hA _)
      · exact measurableSet_Iic)
  rw [hind']
  have hmapX' (j : ℕ) : P.map (X' j) = dryDayMixture q μf := by
    rw [← Measure.map_congr (hid j).aemeasurable_fst.ae_eq_mk, (hid j).map_eq, hmap]
  have hprod_split :
      (∏ j ∈ Finset.range n, P (X' j ⁻¹' B j)) =
      (∏ j ∈ S, P (X' j ⁻¹' B j)) * (∏ _j ∈ Finset.range n \ S, ENNReal.ofReal q) := by
    classical
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n) (· ∈ S)
      (fun j ↦ P (X' j ⁻¹' B j))]
    have h1 : (Finset.range n).filter (· ∈ S) = S :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hSn)
    have h2 : (Finset.range n).filter (· ∉ S) = Finset.range n \ S := by
      ext j; simp [Finset.mem_sdiff]
    rw [h1, h2]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have hBj : B j = Set.Iic 0 := by dsimp only [B]; rw [dite_eq_right hjS]
    rw [hBj, ← Measure.map_apply (hX'meas j) measurableSet_Iic, hmapX' j,
      dryDayMixture_Iic_zero μf hμf0]
  have hS_prod :
      (∏ j ∈ S, P (X' j ⁻¹' B j)) =
      ENNReal.ofReal (1 - q) ^ m * ∏ i : Fin m, μf (A i) := by
    have hbij : (∏ j ∈ S, P (X' j ⁻¹' B j)) =
        ∏ i : Fin m, ENNReal.ofReal (1 - q) * μf (A i) := by
      refine (Finset.prod_bij (fun (i : Fin m) _ ↦ ι i)
        (fun (i : Fin m) _ ↦ Finset.orderEmbOfFin_mem S hScard i)
        (fun i₁ _ i₂ _ h ↦ ι.injective h)
        (fun j hj ↦ ⟨invOrderEmb hScard j hj, Finset.mem_univ _,
          orderEmbOfFin_invOrderEmb hScard j hj⟩)
        (fun i _ ↦ ?_)).symm
      have hiS : ι i ∈ S := Finset.orderEmbOfFin_mem S hScard i
      have hBi : B (ι i) = Set.Ioi 0 ∩ A i := by
        dsimp only [B]
        rw [dite_eq_left hiS]
        have hidx_eq : invOrderEmb hScard (ι i) hiS = i :=
          ι.injective (orderEmbOfFin_invOrderEmb hScard _ _)
        rw [hidx_eq]
      rw [hBi, ← Measure.map_apply (hX'meas (ι i)) (measurableSet_Ioi.inter (hA i)), hmapX' (ι i),
        dryDayMixture_Ioi_inter μf hμf0]
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hP_pat : P (wetPatternEvent X' n S) =
      ENNReal.ofReal (1 - q) ^ m * ENNReal.ofReal q ^ (n - m) := by
    have hreal := measureReal_wetPatternEvent hq0 hq1 hμf0 hind hid hmap hSn hScard
    rw [measureReal_congr hpat_ae, measureReal_def] at hreal
    have hof := congrArg ENNReal.ofReal hreal
    rwa [ENNReal.ofReal_toReal (measure_ne_top P _),
      ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hq1) m),
      ENNReal.ofReal_pow (sub_nonneg.mpr hq1),
      ENNReal.ofReal_pow hq0] at hof
  have hcompl_card : #(Finset.range n \ S) = n - m := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSn, Finset.card_range, hScard]
  rw [hprod_split, hS_prod, Finset.prod_const, hcompl_card, hP_pat]
  have hcancel : (P (wetPatternEvent X' n S))⁻¹ *
      (ENNReal.ofReal (1 - q) ^ m * (∏ i : Fin m, μf (A i)) * ENNReal.ofReal q ^ (n - m)) =
      ∏ i : Fin m, μf (A i) := by
    have heq1 : ENNReal.ofReal (1 - q) ^ m * (∏ i : Fin m, μf (A i)) * ENNReal.ofReal q ^ (n - m) =
        P (wetPatternEvent X' n S) * ∏ i : Fin m, μf (A i) := by
      rw [hP_pat]; ring
    rw [heq1, ENNReal.inv_mul_cancel_left hpos (measure_ne_top P _)]
  rw [← hP_pat, hcancel]

/-- **Conditional i.i.d. law of wet-day entries (`\label{PqKM}`):** conditioned on the exact
wet-day index set `S ⊆ Finset.range n` with `S.card = m`, the `m` wet-day observations
`i ↦ X (ι i) ω` have joint law `Measure.pi (fun _ : Fin m ↦ μf)`. -/
theorem hasLaw_wetSubsequence_cond_wetPattern
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) {n m : ℕ}
    {S : Finset ℕ} (hSn : S ⊆ Finset.range n) (hScard : S.card = m) :
    HasLaw (fun ω (i : Fin m) ↦ X (S.orderEmbOfFin hScard i) ω)
      (Measure.pi fun _ : Fin m ↦ μf) (P[| wetPatternEvent X n S]) := by
  have hpos : P (wetPatternEvent X n S) ≠ 0 := by
    intro h0
    have hreal : P.real (wetPatternEvent X n S) = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    rw [measureReal_wetPatternEvent (le_of_lt hq0) (le_of_lt hq1) hμf0 hind hid hmap hSn hScard]
      at hreal
    exact ne_of_gt (mul_pos (pow_pos (sub_pos.mpr hq1) m) (pow_pos hq0 (n - m))) hreal
  exact hasLaw_wetSubsequence_cond_wetPattern_of_ne_zero (le_of_lt hq0) (le_of_lt hq1) hμf0
    hind hid hmap hSn hScard hpos

private def pairOfSeq (m : ℕ) (y : Fin m → ℝ) : ℕ × ℝ :=
  (recordCount (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m,
   prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m)

private lemma measurable_pairOfSeq (m : ℕ) : Measurable (pairOfSeq m) := by
  classical
  refine Measurable.prodMk ?_ ?_
  · change Measurable (fun y : Fin m → ℝ ↦
      recordCount (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m)
    simp only [recordCount_def]
    refine Finset.measurable_sum _ fun j hj ↦ ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    have hset : MeasurableSet {y : Fin m → ℝ |
        IsStrictRecord (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) j} := by
      have heq : {y : Fin m → ℝ |
          IsStrictRecord (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) j} =
          ⋂ r : {r : ℕ // r < j},
            {y : Fin m → ℝ | y ⟨r.1, lt_trans r.2 hjlt⟩ < y ⟨j, hjlt⟩} := by
        ext y
        simp only [Set.mem_ofPred_eq, ProbabilityTheory.isStrictRecord_iff, Set.mem_iInter,
          Subtype.forall]
        refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
        · have h1 := h r hr
          rwa [dite_eq_left (lt_trans hr hjlt), dite_eq_left hjlt] at h1
        · rw [dite_eq_left (lt_trans hr hjlt), dite_eq_left hjlt]
          exact h r hr
      rw [heq]
      exact MeasurableSet.iInter fun r ↦
        measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    have hite : (fun y : Fin m → ℝ ↦
        ProbabilityTheory.recordIndicator (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) j) =
        fun y ↦ if IsStrictRecord (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) j
          then 1 else 0 := by
      ext y
      rw [ProbabilityTheory.recordIndicator_def]
    rw [hite]
    exact Measurable.ite hset measurable_const measurable_const
  · change Measurable (fun y : Fin m → ℝ ↦
      prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m)
    by_cases hm : 0 < m
    · have heq : (fun y : Fin m → ℝ ↦
          prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m) =
          (Finset.range m).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hm))
            (fun j y ↦ if hk : j < m then y ⟨j, hk⟩ else 0) := by
        ext y; rw [prefixMax_of_pos _ hm]; simp
      rw [heq]
      refine Finset.measurable_sup' _ fun j hj ↦ ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      have heqj : (fun y : Fin m → ℝ ↦ if hk : j < m then y ⟨j, hk⟩ else 0) =
          fun y ↦ y ⟨j, hjlt⟩ := by
        ext y; rw [dite_eq_left hjlt]
      rw [heqj]
      exact measurable_pi_apply (X := fun _ : Fin m ↦ ℝ) ⟨j, hjlt⟩
    · have heq : (fun y : Fin m → ℝ ↦
          prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m) = fun _ ↦ 0 := by
        ext y
        rw [prefixMax_def, dite_eq_right hm]
      rw [heq]
      exact measurable_const

private lemma hasLaw_wetRecordCount_prefixMax_cond_wetPattern_of_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) {n m : ℕ} (hm : 1 ≤ m)
    {S : Finset ℕ} (hSn : S ⊆ Finset.range n) (hScard : S.card = m)
    (hPpos : P (wetPatternEvent X n S) ≠ 0) :
    HasLaw (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n))
      ((Measure.pi fun _ : Fin m ↦ μf).map (pairOfSeq m))
      (P[| wetPatternEvent X n S]) := by
  have hsub := hasLaw_wetSubsequence_cond_wetPattern_of_ne_zero hq0 hq1 hμf0 hind hid hmap hSn
    hScard hPpos
  have hcomp := (hasLaw_map (measurable_pairOfSeq m).aemeasurable).comp hsub
  let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
  have hX'meas (j : ℕ) : Measurable (X' j) := (hid j).aemeasurable_fst.measurable_mk
  have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
    ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
  have hpat_ae : wetPatternEvent X n S =ᵐ[P] wetPatternEvent X' n S := by
    filter_upwards [hae] with ω hω
    simp [wetPatternEvent_def, hω]
  have hnonneg := ae_all_nonneg_of_dryDayMixture hμf0 hid hmap n
  have hpat' : ∀ᵐ ω ∂(P[| wetPatternEvent X' n S]), ω ∈ wetPatternEvent X' n S :=
    ae_cond_mem (measurableSet_wetPatternEvent hX'meas n S)
  have hpat : ∀ᵐ ω ∂(P[| wetPatternEvent X n S]), ω ∈ wetPatternEvent X n S := by
    rw [cond_eq_of_ae_eq hpat_ae]
    filter_upwards [hpat', cond_absolutelyContinuous hpat_ae] with ω hω hiff
    exact hiff.mpr hω
  have hae_pair :
      (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) =ᵐ[
        P[| wetPatternEvent X n S]]
      (pairOfSeq m ∘ fun ω (i : Fin m) ↦ X (S.orderEmbOfFin hScard i) ω) := by
    filter_upwards [cond_absolutelyContinuous hnonneg, hpat] with ω hω hωpat
    refine Prod.ext ?_ ?_
    · exact wetRecordCount_eq_subseq_of_wetPattern hSn hScard hω hωpat
    · exact prefixMax_eq_subseq_of_wetPattern hm hSn hScard hω hωpat
  exact hcomp.congr hae_pair

/-- **Conditional factorization on wet index patterns (`\label{PqKM}`):** for `1 ≤ m ≤ n` and
`S ⊆ Finset.range n` with `S.card = m`, under `P[| wetPatternEvent X n S]` the pair
`(wetRecordCount, prefixMax)` has the exact joint distribution of `(recordCount, prefixMax)`
for `m` i.i.d. `μf`-variables. -/
theorem hasLaw_wetRecordCount_prefixMax_cond_wetPattern
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) {n m : ℕ} (hm : 1 ≤ m)
    {S : Finset ℕ} (hSn : S ⊆ Finset.range n) (hScard : S.card = m) :
    HasLaw (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n))
      ((Measure.pi fun _ : Fin m ↦ μf).map
        (fun y : Fin m → ℝ ↦
          (recordCount (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m,
           prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m)))
      (P[| wetPatternEvent X n S]) := by
  have hpos : P (wetPatternEvent X n S) ≠ 0 := by
    intro h0
    have hreal : P.real (wetPatternEvent X n S) = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    rw [measureReal_wetPatternEvent (le_of_lt hq0) (le_of_lt hq1) hμf0 hind hid hmap hSn hScard]
      at hreal
    exact ne_of_gt (mul_pos (pow_pos (sub_pos.mpr hq1) m) (pow_pos hq0 (n - m))) hreal
  exact hasLaw_wetRecordCount_prefixMax_cond_wetPattern_of_ne_zero (le_of_lt hq0) (le_of_lt hq1)
    hμf0 hind hid hmap hm hSn hScard hpos

/-- **Conditional factorization given `wetDayCount = m` (`\label{PqKM}`):** for `1 ≤ m ≤ n`,
conditioned on `{ω | wetDayCount (fun j ↦ X j ω) n = m}`, the joint distribution of
`(wetRecordCount, prefixMax)` coincides with that of `(recordCount, prefixMax)` of `m` i.i.d.
`μf`-variables. -/
theorem hasLaw_wetRecordCount_prefixMax_cond_wetDayCount
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    HasLaw (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n))
      ((Measure.pi fun _ : Fin m ↦ μf).map
        (fun y : Fin m → ℝ ↦
          (recordCount (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m,
           prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m)))
      (P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) := by
  change HasLaw (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n))
    ((Measure.pi fun _ : Fin m ↦ μf).map (pairOfSeq m))
    (P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}])
  let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
  have hX'meas (j : ℕ) : Measurable (X' j) := (hid j).aemeasurable_fst.measurable_mk
  have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
    ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
  let E : Set Ω := {ω | wetDayCount (fun j ↦ X j ω) n = m}
  let E' : Set Ω := {ω | wetDayCount (fun j ↦ X' j ω) n = m}
  let ℱ : Finset (Finset ℕ) := (Finset.range n).powersetCard m
  have hE'_eq : E' = ⋃ S ∈ ℱ, wetPatternEvent X' n S := setOf_wetDayCount_eq_biUnion X' n m
  have hE'_meas : MeasurableSet E' := by
    rw [hE'_eq]
    exact Finset.measurableSet_biUnion ℱ fun S _ ↦ measurableSet_wetPatternEvent hX'meas n S
  have hE_ae : E =ᵐ[P] E' := by filter_upwards [hae] with ω hω; simp [E, E', hω]
  let Y : Ω → ℕ × ℝ :=
    fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)
  let Y' : Ω → ℕ × ℝ :=
    fun ω ↦ (wetRecordCount (fun j ↦ X' j ω) n, prefixMax (fun j ↦ X' j ω) n)
  have hY'_meas : Measurable Y' :=
    (measurable_wetRecordCount_of hX'meas n).prodMk (measurable_prefixMax_of hX'meas n)
  have hY_ae_P : Y =ᵐ[P] Y' := by filter_upwards [hae] with ω hω; simp [Y, Y', hω]
  have hmeas : AEMeasurable Y (P[| E]) :=
    hY'_meas.aemeasurable.congr (cond_absolutelyContinuous hY_ae_P.symm)
  refine ⟨hmeas, ?_⟩
  change (P[| E]).map Y = (Measure.pi fun _ : Fin m ↦ μf).map (pairOfSeq m)
  rw [cond_eq_of_ae_eq hE_ae, Measure.map_congr (cond_absolutelyContinuous hY_ae_P)]
  let ν : Measure (ℕ × ℝ) := (Measure.pi fun _ : Fin m ↦ μf).map (pairOfSeq m)
  let p₀ : ℝ := (1 - q) ^ m * q ^ (n - m)
  have hp₀_pos : 0 < p₀ := mul_pos (pow_pos (sub_pos.mpr hq1) m) (pow_pos hq0 (n - m))
  have hP_pat (S : Finset ℕ) (hS : S ∈ ℱ) : P (wetPatternEvent X' n S) = ENNReal.ofReal p₀ := by
    have hS' := Finset.mem_powersetCard.mp hS
    have hpat_ae : wetPatternEvent X' n S =ᵐ[P] wetPatternEvent X n S := by
      filter_upwards [hae] with ω hω; simp [wetPatternEvent_def, hω]
    have hreal := measureReal_wetPatternEvent (le_of_lt hq0) (le_of_lt hq1) hμf0 hind hid hmap
      hS'.1 hS'.2
    rw [← measureReal_congr hpat_ae, measureReal_def] at hreal
    have hof := congrArg ENNReal.ofReal hreal
    rwa [ENNReal.ofReal_toReal (measure_ne_top P _)] at hof
  have hPE' : P E' = (Nat.choose n m : ℝ≥0∞) * ENNReal.ofReal p₀ := by
    rw [hE'_eq, measure_biUnion_finset]
    · rw [Finset.sum_congr rfl hP_pat, Finset.sum_const]
      have hcard : #ℱ = Nat.choose n m := by
        dsimp only [ℱ]; rw [Finset.card_powersetCard, Finset.card_range]
      rw [hcard, nsmul_eq_mul]
    · intro S₁ hS₁ S₂ hS₂ hne
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
      exact disjoint_wetPatternEvent X' n hS₁.1 hS₂.1 hne
    · intro S _; exact measurableSet_wetPatternEvent hX'meas n S
  have hPE'_ne0 : P E' ≠ 0 := by
    rw [hPE']
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hmn)))
      (ne_of_gt (ENNReal.ofReal_pos.mpr hp₀_pos))
  ext A hA
  rw [Measure.map_apply hY'_meas hA, cond_apply hE'_meas]
  have hinter_eq : E' ∩ Y' ⁻¹' A = ⋃ S ∈ ℱ, (wetPatternEvent X' n S ∩ Y' ⁻¹' A) := by
    rw [hE'_eq, Set.iUnion₂_inter]
  rw [hinter_eq, measure_biUnion_finset]
  · have hterm (S : Finset ℕ) (hS : S ∈ ℱ) :
        P (wetPatternEvent X' n S ∩ Y' ⁻¹' A) = ENNReal.ofReal p₀ * ν A := by
      have hS' := Finset.mem_powersetCard.mp hS
      have hlawS := hasLaw_wetRecordCount_prefixMax_cond_wetPattern hq0 hq1 hμf0 hind hid hmap hm
        hS'.1 hS'.2
      have hpat_ae : wetPatternEvent X n S =ᵐ[P] wetPatternEvent X' n S := by
        filter_upwards [hae] with ω hω; simp [wetPatternEvent_def, hω]
      have hmapS : (P[| wetPatternEvent X' n S]).map Y' = ν := by
        rw [← cond_eq_of_ae_eq hpat_ae, ← Measure.map_congr (cond_absolutelyContinuous hY_ae_P)]
        exact hlawS.map_eq
      have hS_pos : P (wetPatternEvent X' n S) ≠ 0 := by
        rw [hP_pat S hS]; exact ne_of_gt (ENNReal.ofReal_pos.mpr hp₀_pos)
      have hcondS := cond_apply (measurableSet_wetPatternEvent hX'meas n S) (μ := P) (Y' ⁻¹' A)
      rw [← Measure.map_apply hY'_meas hA, hmapS] at hcondS
      calc
        P (wetPatternEvent X' n S ∩ Y' ⁻¹' A)
            = P (wetPatternEvent X' n S) * ((P (wetPatternEvent X' n S))⁻¹ *
                P (wetPatternEvent X' n S ∩ Y' ⁻¹' A)) :=
              (ENNReal.mul_inv_cancel_left hS_pos (measure_ne_top P _)).symm
        _ = ENNReal.ofReal p₀ * ν A := by rw [← hcondS, hP_pat S hS]
    have hsum : ∑ S ∈ ℱ, P (wetPatternEvent X' n S ∩ Y' ⁻¹' A) =
        ((Nat.choose n m : ℝ≥0∞) * ENNReal.ofReal p₀) * ν A := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const]
      have hcard : #ℱ = Nat.choose n m := by
        dsimp only [ℱ]; rw [Finset.card_powersetCard, Finset.card_range]
      rw [hcard, nsmul_eq_mul, mul_assoc]
    rw [hsum, ← hPE', ENNReal.inv_mul_cancel_left hPE'_ne0 (measure_ne_top P _)]
  · intro S₁ hS₁ S₂ hS₂ hne
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
    exact (disjoint_wetPatternEvent X' n hS₁.1 hS₂.1 hne).mono Set.inter_subset_left
      Set.inter_subset_left
  · intro S _
    exact (measurableSet_wetPatternEvent hX'meas n S).inter (hY'_meas hA)

private lemma proj_measurePreserving (μf : Measure ℝ) [IsProbabilityMeasure μf] (m : ℕ) :
    MeasurePreserving (fun (z : ℕ → ℝ) (i : Fin m) ↦ z i.1)
      (Measure.infinitePi fun _ : ℕ ↦ μf) (Measure.pi fun _ : Fin m ↦ μf) := by
  let proj : (ℕ → ℝ) → (Fin m → ℝ) := fun z i ↦ z i.1
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  refine ⟨hproj_meas, (Measure.pi_eq fun A hA ↦ ?_).symm⟩
  rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hA)]
  let idxSet : Finset ℕ := (Finset.univ : Finset (Fin m)).image Fin.val
  have hpre : proj ⁻¹' Set.univ.pi A =
      (idxSet : Set ℕ).pi (fun k ↦ if hk : k < m then A ⟨k, hk⟩ else Set.univ) := by
    ext z
    simp only [proj, idxSet, Set.mem_preimage, Set.mem_pi, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_range]
    refine ⟨fun h k ⟨i, hi⟩ ↦ ?_, fun h i _ ↦ ?_⟩
    · subst hi; rw [dite_eq_left i.2]; exact h i (Set.mem_univ i)
    · have hk := h i.1 ⟨i, rfl⟩; rwa [dite_eq_left i.2] at hk
  rw [hpre, Measure.infinitePi_pi _ (fun k _ ↦ by
      split_ifs with hk
      · exact hA ⟨k, hk⟩
      · exact MeasurableSet.univ),
    Finset.prod_image (fun a _ b _ h ↦ Fin.ext h)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [dite_eq_left i.2]

private lemma recordIndicator_trunc_eq (z : ℕ → ℝ) {m j : ℕ} (hj : j < m) :
    ProbabilityTheory.recordIndicator (fun r ↦ if _hr : r < m then z r else 0) j =
      ProbabilityTheory.recordIndicator z j := by
  have hiff : ProbabilityTheory.IsStrictRecord (fun r ↦ if _hr : r < m then z r else 0) j ↔
      ProbabilityTheory.IsStrictRecord z j := by
    rw [ProbabilityTheory.isStrictRecord_iff, ProbabilityTheory.isStrictRecord_iff]
    refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
    · have h1 := h r hr
      rwa [dite_eq_left (lt_trans hr hj), dite_eq_left hj] at h1
    · rw [dite_eq_left (lt_trans hr hj), dite_eq_left hj]
      exact h r hr
  by_cases hrec : ProbabilityTheory.IsStrictRecord z j
  · rw [(ProbabilityTheory.recordIndicator_eq_one_iff _ j).mpr (hiff.mpr hrec),
      (ProbabilityTheory.recordIndicator_eq_one_iff _ j).mpr hrec]
  · rw [(ProbabilityTheory.recordIndicator_eq_zero_iff _ j).mpr (mt hiff.mp hrec),
      (ProbabilityTheory.recordIndicator_eq_zero_iff _ j).mpr hrec]

private lemma indepFun_pairOfSeq_pi (μf : Measure ℝ) [IsProbabilityMeasure μf]
    [NullSingletonClass μf] {m : ℕ} (hm : 1 ≤ m) :
    IndepFun (fun y : Fin m → ℝ ↦ (pairOfSeq m y).1)
      (fun y : Fin m → ℝ ↦ (pairOfSeq m y).2)
      (Measure.pi fun _ : Fin m ↦ μf) := by
  let ρinf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μf
  have hindInf : iIndepFun (fun (k : ℕ) (z : ℕ → ℝ) ↦ z k) ρinf :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μf)
  have hidInf (j : ℕ) : IdentDistrib (fun z : ℕ → ℝ ↦ z j) (fun z : ℕ → ℝ ↦ z 0) ρinf ρinf :=
    Measure.identDistrib_eval_infinitePi μf j 0
  have hmap0 : ρinf.map (fun z : ℕ → ℝ ↦ z 0) = μf :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μf) 0).map_eq
  have : NullSingletonClass (ρinf.map (fun z : ℕ → ℝ ↦ z 0)) := by rwa [hmap0]
  have hind_rec_max :=
    ProbabilityTheory.indepFun_recordIndicators_prefixMax_of_iIndepFun_noAtoms hindInf hidInf hm
  have hind_sum := hind_rec_max.comp
    (φ := fun f : Fin m → ℕ ↦ ∑ k : Fin m, f k) (ψ := id) Measurable.of_discrete measurable_id
  let proj : (ℕ → ℝ) → (Fin m → ℝ) := fun z i ↦ z i.1
  have hproj := proj_measurePreserving μf m
  have hcomp_proj :
      IndepFun ((fun y ↦ (pairOfSeq m y).1) ∘ proj) ((fun y ↦ (pairOfSeq m y).2) ∘ proj) ρinf := by
    refine hind_sum.congr (Filter.Eventually.of_forall fun z ↦ ?_)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · dsimp only [Function.comp_apply, pairOfSeq, proj]
      rw [recordCount_def, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ (recordIndicator_trunc_eq z k.2).symm
    · dsimp only [Function.comp_apply, pairOfSeq, proj, id_eq]
      rw [prefixMax_of_pos _ hm]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        have hmem : i.1 ∈ Finset.range m := Finset.mem_range.mpr i.2
        calc z i.1 = if hk : i.1 < m then z i.1 else 0 := by rw [dite_eq_left i.2]
          _ ≤ (Finset.range m).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hm))
              (fun k ↦ if hk : k < m then z k else 0) :=
              Finset.le_sup' (fun k ↦ if hk : k < m then z k else 0) hmem
      · refine Finset.sup'_le _ _ fun j hj ↦ ?_
        have hjlt : j < m := Finset.mem_range.mp hj
        rw [dite_eq_left hjlt]
        exact Finset.le_sup' (fun i : Fin m ↦ z i.1) (Finset.mem_univ ⟨j, hjlt⟩)
  have h1m : Measurable (fun y : Fin m → ℝ ↦ (pairOfSeq m y).1) :=
    measurable_fst.comp (measurable_pairOfSeq m)
  have h2m : Measurable (fun y : Fin m → ℝ ↦ (pairOfSeq m y).2) :=
    measurable_snd.comp (measurable_pairOfSeq m)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map
    (h1m.aemeasurable.comp_measurable hproj.measurable)
    (h2m.aemeasurable.comp_measurable hproj.measurable)).mp hcomp_proj
  have hpair_eq : (fun ω ↦ (((fun y ↦ (pairOfSeq m y).1) ∘ proj) ω,
      ((fun y ↦ (pairOfSeq m y).2) ∘ proj) ω)) = (fun y ↦ ((pairOfSeq m y).1, (pairOfSeq m y).2)) ∘
      proj := rfl
  rw [hpair_eq, ← Measure.map_map h1m hproj.measurable, ← Measure.map_map h2m hproj.measurable,
    ← Measure.map_map (h1m.prodMk h2m) hproj.measurable, hproj.map_eq] at hprod
  exact (indepFun_iff_map_prod_eq_prod_map_map h1m.aemeasurable h2m.aemeasurable).mpr hprod

/-- **Conditional independence of `wetRecordCount` and `prefixMax` given `wetDayCount = m`
(`\label{PqKM}`):** for `1 ≤ m ≤ n`, `0 < q < 1`, and atomless wet-day distribution `μf`,
the wet-day record count and global maximum are conditionally independent given `n_W = m`. -/
theorem indepFun_wetRecordCount_prefixMax_cond_wetDayCount
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    IndepFun
      (fun ω ↦ wetRecordCount (fun j ↦ X j ω) n)
      (fun ω ↦ prefixMax (fun j ↦ X j ω) n)
      (P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) := by
  have hlaw : HasLaw (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n))
      ((Measure.pi fun _ : Fin m ↦ μf).map (pairOfSeq m))
      (P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) :=
    hasLaw_wetRecordCount_prefixMax_cond_wetDayCount hq0 hq1 hμf0 hind hid hmap hm hmn
  have hind_pi := indepFun_pairOfSeq_pi μf hm
  have hident : IdentDistrib
      (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n))
      (fun y : Fin m → ℝ ↦ ((pairOfSeq m y).1, (pairOfSeq m y).2))
      (P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}])
      (Measure.pi fun _ : Fin m ↦ μf) :=
    hlaw.identDistrib (hasLaw_map (measurable_pairOfSeq m).aemeasurable)
  exact indepFun_of_identDistrib_pair hind_pi hident.symm

private lemma integral_recordCount_pi_eq_harmonic (μf : Measure ℝ) [IsProbabilityMeasure μf]
    [NullSingletonClass μf] (m : ℕ) :
    ∫ y : Fin m → ℝ, ((pairOfSeq m y).1 : ℝ) ∂(Measure.pi fun _ : Fin m ↦ μf) =
      (harmonic m : ℝ) := by
  let ρinf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μf
  have hindInf : iIndepFun (fun (k : ℕ) (z : ℕ → ℝ) ↦ z k) ρinf :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μf)
  have hidInf (j : ℕ) : IdentDistrib (fun z : ℕ → ℝ ↦ z j) (fun z : ℕ → ℝ ↦ z 0) ρinf ρinf :=
    Measure.identDistrib_eval_infinitePi μf j 0
  have hmap0 : ρinf.map (fun z : ℕ → ℝ ↦ z 0) = μf :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μf) 0).map_eq
  have : NullSingletonClass (ρinf.map (fun z : ℕ → ℝ ↦ z 0)) := by rwa [hmap0]
  let proj : (ℕ → ℝ) → (Fin m → ℝ) := fun z i ↦ z i.1
  have hproj := proj_measurePreserving μf m
  have hmeas : Measurable (fun y : Fin m → ℝ ↦ ((pairOfSeq m y).1 : ℝ)) :=
    Measurable.of_discrete.comp (measurable_fst.comp (measurable_pairOfSeq m))
  rw [← hproj.map_eq, integral_map hproj.measurable.aemeasurable hmeas.aestronglyMeasurable]
  have heq : (fun z : ℕ → ℝ ↦ ((pairOfSeq m (proj z)).1 : ℝ)) =
      fun z ↦ ∑ j ∈ Finset.range m, (ProbabilityTheory.recordIndicator (fun k ↦ z k) j : ℝ) := by
    funext z
    dsimp only [pairOfSeq, proj]
    rw [recordCount_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact congrArg Nat.cast (recordIndicator_trunc_eq z (Finset.mem_range.mp hj))
  have hrec_meas (j : ℕ) : MeasurableSet {z : ℕ → ℝ | IsStrictRecord (fun k ↦ z k) j} := by
    have heq' : {z : ℕ → ℝ | IsStrictRecord (fun k ↦ z k) j} =
        ⋂ r : {r : ℕ // r < j}, {z : ℕ → ℝ | z r.1 < z j} := by
      ext z; simp [ProbabilityTheory.isStrictRecord_iff]
    rw [heq']
    exact MeasurableSet.iInter fun r ↦
      measurableSet_lt (measurable_pi_apply r.1) (measurable_pi_apply j)
  have hrec_ind (j : ℕ) :
      (fun z : ℕ → ℝ ↦ (ProbabilityTheory.recordIndicator (fun k ↦ z k) j : ℝ)) =
        {z : ℕ → ℝ | IsStrictRecord (fun k ↦ z k) j}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext z
    by_cases hrec : IsStrictRecord (fun k ↦ z k) j <;> simp [hrec]
  rw [heq, integral_finsetSum (Finset.range m) fun j _ ↦ ?_]
  · have hterm_val (j : ℕ) :
        ∫ z : ℕ → ℝ, (ProbabilityTheory.recordIndicator (fun k ↦ z k) j : ℝ) ∂ρinf =
          ((j : ℝ) + 1)⁻¹ := by
      rw [hrec_ind j, integral_indicator (hrec_meas j), setIntegral_const, smul_eq_mul, mul_one,
        ProbabilityTheory.probReal_isStrictRecord_of_iIndepFun_noAtoms hindInf hidInf j]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm_val j]
    have hharm (k : ℕ) : ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ = (harmonic k : ℝ) := by
      induction k with
      | zero => simp [harmonic_zero]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, harmonic_succ]
        push_cast
        ring
    exact hharm m
  · rw [hrec_ind j]
    exact (integrableOn_const (hs := measure_ne_top ρinf _)).integrable_indicator (hrec_meas j)

/-- **Conditional mean of `wetRecordCount` given `wetDayCount = m` (`\label{PqKM}`):** for
`1 ≤ m ≤ n`, `0 < q < 1`, and atomless `μf`, `𝔼[K_n | n_W = m] = H_m`. -/
theorem condExp_wetRecordCount_eq_harmonic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∫ ω, (wetRecordCount (fun j ↦ X j ω) n : ℝ)
        ∂(P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) =
      (harmonic m : ℝ) := by
  have hlaw := hasLaw_wetRecordCount_prefixMax_cond_wetDayCount hq0 hq1 hμf0 hind hid hmap hm hmn
  have hcast : Measurable (fun p : ℕ × ℝ ↦ (p.1 : ℝ)) :=
    Measurable.of_discrete.comp measurable_fst
  have hcomp := (hasLaw_map hcast.aemeasurable).comp hlaw
  change ∫ ω, id (((fun p : ℕ × ℝ ↦ (p.1 : ℝ)) ∘
      fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) ω)
      ∂(P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) = _
  rw [← integral_map hcomp.aemeasurable measurable_id.aestronglyMeasurable, hcomp.map_eq,
    integral_map hcast.aemeasurable measurable_id.aestronglyMeasurable]
  simp only [id_eq]
  change ∫ x : ℕ × ℝ, (x.1 : ℝ) ∂((Measure.pi fun _ : Fin m ↦ μf).map (pairOfSeq m)) = _
  rw [integral_map (measurable_pairOfSeq m).aemeasurable hcast.aestronglyMeasurable]
  exact integral_recordCount_pi_eq_harmonic μf m

/-- Wet-day probability measure `μ_f(A) = ∫_{A ∩ (0, ∞)} f(x) dx` induced by density `f`. -/
def wetDensityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Definitional unfolding of `wetDensityMeasure`. -/
theorem wetDensityMeasure_def (f : ℝ → ℝ) :
    wetDensityMeasure f =
      (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  rw [wetDensityMeasure]

private lemma isProbabilityMeasure_wetDensityMeasure {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1) :
    IsProbabilityMeasure (wetDensityMeasure f) := by
  refine ⟨?_⟩
  rw [wetDensityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg, hf_norm, ENNReal.ofReal_one]

private lemma wetDensityMeasure_Iic_zero (f : ℝ → ℝ) :
    wetDensityMeasure f (Set.Iic 0) = 0 := by
  rw [wetDensityMeasure_def, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict
    measurableSet_Iic, Set.Iic_inter_Ioi, Set.Ioc_eq_empty_of_le le_rfl, Measure.restrict_empty,
    lintegral_zero_measure]

private lemma nullSingletonClass_wetDensityMeasure (f : ℝ → ℝ) :
    NullSingletonClass (wetDensityMeasure f) := by
  refine ⟨fun x ↦ ?_⟩
  rw [wetDensityMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_restrict (measurableSet_singleton x)]
  have hzero : volume ({x} ∩ Set.Ioi (0 : ℝ)) = 0 :=
    measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]

private lemma wetDensityMeasure_real_Ioc_zero {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (M : ℝ) :
    (wetDensityMeasure f).real (Set.Ioc 0 M) = wetCdf f M := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 M)] f :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hf_nonneg
  rw [measureReal_def, wetDensityMeasure_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self,
    ← ofReal_integral_eq_lintegral_ofReal (hf_int.mono_set Set.Ioc_subset_Ioi_self) hae,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae), wetCdf_def]

private lemma wetCdf_nonneg {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (M : ℝ) :
    0 ≤ wetCdf f M := by
  rw [← wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int M]
  exact measureReal_nonneg

private lemma wetCdf_le_one {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1) (M : ℝ) :
    wetCdf f M ≤ 1 := by
  have : IsProbabilityMeasure (wetDensityMeasure f) :=
    isProbabilityMeasure_wetDensityMeasure hf_nonneg hf_int hf_norm
  rw [← wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int M]
  exact measureReal_le_one

private lemma wetCdf_add_wetSurvival_eq_one {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {M : ℝ} (hM : 0 ≤ M) :
    wetCdf f M + wetSurvival f M = 1 := by
  rw [wetCdf_def, wetSurvival_def,
    ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf_int.mono_set Set.Ioc_subset_Ioi_self)
      (hf_int.mono_set (Set.Ioi_subset_Ioi hM)),
    Set.Ioc_union_Ioi_eq_Ioi hM, hf_norm]

private lemma wetSurvival_nonneg {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ wetSurvival f M := by
  rw [wetSurvival_def]
  exact integral_nonneg_of_ae
    (ae_restrict_of_ae_restrict_of_subset (Set.Ioi_subset_Ioi hM) hf_nonneg)

private lemma mixedCdf_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (M : ℝ) :
    0 ≤ mixedCdf q f M := by
  rw [mixedCdf_def]
  exact add_nonneg hq0 (mul_nonneg (sub_nonneg.mpr hq1) (wetCdf_nonneg hf_nonneg hf_int M))

private lemma mixedCdf_le_one {q : ℝ} (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1) (M : ℝ) :
    mixedCdf q f M ≤ 1 := by
  rw [mixedCdf_def]
  nlinarith [sub_nonneg.mpr hq1, wetCdf_le_one hf_nonneg hf_int hf_norm M]

private lemma measurable_wetCdf {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) :
    Measurable (wetCdf f) := by
  have hmono : Monotone (wetCdf f) := by
    intro a b hab
    have hb_ne_top : wetDensityMeasure f (Set.Ioc 0 b) ≠ ⊤ := by
      have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 b)] f :=
        ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hf_nonneg
      rw [wetDensityMeasure_def, withDensity_apply _ measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self,
        ← ofReal_integral_eq_lintegral_ofReal (hf_int.mono_set Set.Ioc_subset_Ioi_self) hae]
      exact ENNReal.ofReal_ne_top
    rw [← wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int a,
      ← wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int b]
    exact ENNReal.toReal_mono hb_ne_top (measure_mono (Set.Ioc_subset_Ioc_right hab))
  exact hmono.measurable

private lemma measurable_mixedCdf {q : ℝ} {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) :
    Measurable (mixedCdf q f) := by
  have heq : mixedCdf q f = fun M ↦ q + (1 - q) * wetCdf f M := by
    ext M; rw [mixedCdf_def]
  rw [heq]
  exact measurable_const.add (measurable_const.mul (measurable_wetCdf hf_nonneg hf_int))

private lemma one_sub_pow_le_nat_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - x ^ n ≤ (n : ℝ) * (1 - x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : 1 - x ^ (k + 1) = (1 - x ^ k) + x ^ k * (1 - x) := by ring
    have htle : x ^ k * (1 - x) ≤ 1 * (1 - x) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hx0 hx1) (sub_nonneg.mpr hx1)
    rw [hstep, Nat.cast_add, Nat.cast_one]
    linarith

private lemma integrableOn_one_sub_wetCdf_pow {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0)) (m : ℕ) :
    IntegrableOn (fun M ↦ 1 - (wetCdf f M) ^ m) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun M ↦ 1 - (wetCdf f M) ^ m)
      (volume.restrict (Set.Ioi 0)) :=
    (measurable_const.sub ((measurable_wetCdf hf_nonneg hf_int).pow_const m)).aestronglyMeasurable
  refine (hsurv_int.const_mul (m : ℝ)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  have hF0 := wetCdf_nonneg hf_nonneg hf_int M
  have hF1 := wetCdf_le_one hf_nonneg hf_int hf_norm M
  have hsub : 1 - wetCdf f M = wetSurvival f M := by
    linarith [wetCdf_add_wetSurvival_eq_one hf_int hf_norm (le_of_lt hM)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hF0 hF1)), ← hsub]
  exact one_sub_pow_le_nat_mul hF0 hF1 m

private lemma integrableOn_one_sub_mixedCdf_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0)) (n : ℕ) :
    IntegrableOn (fun M ↦ 1 - (mixedCdf q f M) ^ n) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun M ↦ 1 - (mixedCdf q f M) ^ n)
      (volume.restrict (Set.Ioi 0)) :=
    (measurable_const.sub ((measurable_mixedCdf hf_nonneg hf_int).pow_const n)).aestronglyMeasurable
  refine (hsurv_int.const_mul (n : ℝ)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  have hg0 := mixedCdf_nonneg hq0 hq1 hf_nonneg hf_int M
  have hg1 := mixedCdf_le_one hq1 hf_nonneg hf_int hf_norm M
  have h1g : 1 - mixedCdf q f M ≤ wetSurvival f M := by
    rw [mixedCdf_eq_one_sub (wetCdf_add_wetSurvival_eq_one hf_int hf_norm (le_of_lt hM))]
    have hsurv0 := wetSurvival_nonneg hf_nonneg (le_of_lt hM)
    nlinarith [sub_nonneg.mpr hq1]
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hg0 hg1))]
  exact le_trans (one_sub_pow_le_nat_mul hg0 hg1 n)
    (mul_le_mul_of_nonneg_left h1g (Nat.cast_nonneg n))

private lemma probReal_pi_prefixMax_le {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM : 0 ≤ M) :
    (Measure.pi fun _ : Fin m ↦ wetDensityMeasure f).real
      {y : Fin m → ℝ | prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m ≤ M} =
      (wetCdf f M) ^ m := by
  let μf := wetDensityMeasure f
  have hprob := isProbabilityMeasure_wetDensityMeasure hf_nonneg hf_int hf_norm
  have hμf0 : μf (Set.Iic 0) = 0 := wetDensityMeasure_Iic_zero f
  have hset :
      {y : Fin m → ℝ | prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m ≤ M} =
      Set.univ.pi (fun _ : Fin m ↦ Set.Iic M) := by
    ext y
    simp only [Set.mem_ofPred_eq, prefixMax_le_iff hm, Set.mem_univ_pi, Set.mem_Iic]
    refine ⟨fun h i ↦ ?_, fun h k hk ↦ ?_⟩
    · have hi := h i.1 i.2
      rwa [dite_eq_left i.2] at hi
    · rw [dite_eq_left hk]
      exact h ⟨k, hk⟩
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hterm (i : Fin m) (_hi : i ∈ Finset.univ) : (μf (Set.Iic M)).toReal = wetCdf f M := by
    have hsplit : Set.Iic M = Set.Iic 0 ∪ Set.Ioc 0 M := (Set.Iic_union_Ioc_eq_Iic hM).symm
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 M) := Set.Iic_disjoint_Ioc le_rfl
    rw [← measureReal_def, hsplit, measureReal_union hdisj measurableSet_Ioc,
      measureReal_def, hμf0, ENNReal.toReal_zero, zero_add,
      wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int M]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integral_pi_pairOfSeq_snd {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0)) {m : ℕ} (hm : 1 ≤ m) :
    ∫ y : Fin m → ℝ, (pairOfSeq m y).2 ∂(Measure.pi fun _ : Fin m ↦ wetDensityMeasure f) =
      ∫ M in Set.Ioi 0, (1 - (wetCdf f M) ^ m) := by
  let μf := wetDensityMeasure f
  have hprob := isProbabilityMeasure_wetDensityMeasure hf_nonneg hf_int hf_norm
  have hμf0 : μf (Set.Iic 0) = 0 := wetDensityMeasure_Iic_zero f
  let ρ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μf
  let g : (Fin m → ℝ) → ℝ := fun y ↦ (pairOfSeq m y).2
  have hg_meas : Measurable g := measurable_snd.comp (measurable_pairOfSeq m)
  have hg_nonneg : 0 ≤ᵐ[ρ] g := by
    have hae_coord : ∀ᵐ y ∂ρ, ∀ i : Fin m, 0 ≤ y i := by
      rw [ae_all_iff]
      intro i
      rw [ae_iff]
      have hset : {y : Fin m → ℝ | ¬ (0 ≤ y i)} =
          (fun y : Fin m → ℝ ↦ y i) ⁻¹' Set.Iio 0 := by ext y; simp
      rw [hset, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iio,
        (measurePreserving_eval (fun _ : Fin m ↦ μf) i).map_eq]
      exact measure_mono_null Set.Iio_subset_Iic_self hμf0
    filter_upwards [hae_coord] with y hy
    refine prefixMax_nonneg fun k hk ↦ ?_
    rw [dite_eq_left hk]
    exact hy ⟨k, hk⟩
  have htail (M : ℝ) (hM : 0 < M) : ρ {y | M < g y} = ENNReal.ofReal (1 - (wetCdf f M) ^ m) := by
    have hcompl : {y | M < g y} = {y | g y ≤ M}ᶜ := by ext y; simp
    have hle_real : ρ.real {y | g y ≤ M} = (wetCdf f M) ^ m :=
      probReal_pi_prefixMax_le hf_nonneg hf_int hf_norm hm (le_of_lt hM)
    have hle_meas : ρ {y | g y ≤ M} = ENNReal.ofReal ((wetCdf f M) ^ m) := by
      rw [measureReal_def] at hle_real
      have hof := congrArg ENNReal.ofReal hle_real
      rwa [ENNReal.ofReal_toReal (measure_ne_top ρ _)] at hof
    have hmeas_le : MeasurableSet {y | g y ≤ M} := hg_meas measurableSet_Iic
    rw [hcompl, measure_compl hmeas_le (measure_ne_top ρ _), measure_univ,
      hle_meas, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (pow_nonneg (wetCdf_nonneg hf_nonneg hf_int M) m)]
  have hlint : ∫⁻ y, ENNReal.ofReal (g y) ∂ρ =
      ENNReal.ofReal (∫ M in Set.Ioi 0, (1 - (wetCdf f M) ^ m)) := by
    rw [MeasureTheory.lintegral_eq_lintegral_meas_lt ρ hg_nonneg hg_meas.aemeasurable]
    have hcongr : (fun M : ℝ ↦ ρ {y | M < g y}) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun M ↦ ENNReal.ofReal (1 - (wetCdf f M) ^ m) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
      exact htail M hM
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_one_sub_wetCdf_pow hf_nonneg hf_int hf_norm hsurv_int m) ?_]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M _
    exact sub_nonneg.mpr (pow_le_one₀ (wetCdf_nonneg hf_nonneg hf_int M)
      (wetCdf_le_one hf_nonneg hf_int hf_norm M))
  have hg_int : Integrable g ρ := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm_eq : (fun y ↦ (‖g y‖ₑ)) =ᵐ[ρ] fun y ↦ ENNReal.ofReal (g y) := by
      filter_upwards [hg_nonneg] with y hy
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy]
    rw [lintegral_congr_ae hnorm_eq, hlint]
    exact ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_int, hlint,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae ?_)]
  · have hneg0 : ∫⁻ y, ENNReal.ofReal (-g y) ∂ρ = 0 := by
      change ∫⁻ y, ENNReal.ofReal ((-g) y) ∂ρ = 0
      rw [lintegral_eq_zero_iff (hg_meas.neg.ennreal_ofReal)]
      filter_upwards [hg_nonneg] with y hy
      rw [Pi.zero_apply, ENNReal.ofReal_eq_zero, Pi.neg_apply, neg_nonpos]
      exact hy
    rw [hneg0, ENNReal.toReal_zero, sub_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with M _
    exact sub_nonneg.mpr (pow_le_one₀ (wetCdf_nonneg hf_nonneg hf_int M)
      (wetCdf_le_one hf_nonneg hf_int hf_norm M))

/-- **Conditional mean of `prefixMax` given `wetDayCount = m` (`\label{PqKM}`):** for `1 ≤ m ≤ n`,
`0 < q < 1`, and wet-day density `f` with finite first tail moment,
`𝔼[M_n | n_W = m] = ∫_0^∞ (1 - F(M)^m) dM`. -/
theorem condExp_prefixMax_eq_integral_one_sub_wetCdf_pow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f))
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∫ ω, prefixMax (fun j ↦ X j ω) n
        ∂(P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) =
      ∫ M in Set.Ioi 0, (1 - (wetCdf f M) ^ m) := by
  let μf := wetDensityMeasure f
  have hprob := isProbabilityMeasure_wetDensityMeasure hf_nonneg hf_int hf_norm
  have hμf0 : μf (Set.Iic 0) = 0 := wetDensityMeasure_Iic_zero f
  have hlaw := hasLaw_wetRecordCount_prefixMax_cond_wetDayCount hq0 hq1 hμf0 hind hid hmap hm hmn
  have hcomp := (hasLaw_map measurable_snd.aemeasurable).comp hlaw
  change ∫ ω, id ((Prod.snd ∘
      fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) ω)
      ∂(P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) = _
  rw [← integral_map hcomp.aemeasurable measurable_id.aestronglyMeasurable, hcomp.map_eq,
    integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable]
  simp only [id_eq]
  change ∫ x : ℕ × ℝ, x.2 ∂((Measure.pi fun _ : Fin m ↦ μf).map (pairOfSeq m)) = _
  rw [integral_map (measurable_pairOfSeq m).aemeasurable measurable_snd.aestronglyMeasurable]
  exact integral_pi_pairOfSeq_snd hf_nonneg hf_int hf_norm hsurv_int hm

end Papers.arxiv_2610_23217
