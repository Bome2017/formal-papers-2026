module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, Fedor Noskov, Georgy
   Sokolov, Nikolai Terekhov, "Families that intersect in an arithmetic progression",
   arXiv:2610.26243 (v1), https://arxiv.org/abs/2610.26243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_26243/README.md.
-/

public import Papers.arxiv_2610_26243.AdaptiveModel
public import Papers.arxiv_2610_26243.RandomDeletion
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part II): Adaptive Probability Space and Conditional Expectations

Constructs the probability mass function `APIntersecting.adaptivePMF` and probability measure
`APIntersecting.adaptiveMeasure` on `APIntersecting.AdaptiveOutcome n` for any nonempty lower set
`𝒞`, proves the uniform distribution of `sampleSet` and fiber-measure positivity of
`cubeFiltration`, and bridges the deterministic functions `surviveProb`, `branchSurvive`, and
coordinate products to Mathlib `MeasureTheory.condExp` (including `condSurviveProb`, the branch
expectations , and the 1-bit conditional averaging identity).

## Main declarations

- `APIntersecting.adaptiveWeight`, `APIntersecting.adaptiveWeight_def`,
  `APIntersecting.adaptiveWeight_nonneg`, `APIntersecting.sum_adaptiveWeight_eq_one`.
- `APIntersecting.adaptivePMF`, `APIntersecting.adaptivePMF_apply`,
  `APIntersecting.adaptiveMeasure`, `APIntersecting.adaptiveMeasure_def`,
  `APIntersecting.instIsProbabilityMeasureAdaptiveMeasure`.
- `APIntersecting.adaptiveMeasure_real_singleton`, `APIntersecting.integral_adaptiveMeasure`,
  `APIntersecting.integrable_adaptiveMeasure`, `APIntersecting.sampleSet_measurable`,
  `APIntersecting.deletionSet_measurable`,
  `APIntersecting.adaptiveMeasure_real_sampleSet_singleton`,
  `APIntersecting.adaptiveMeasure_real_prefixFilter`,
  `APIntersecting.adaptiveMeasure_prefixFilter_pos`.
- `APIntersecting.le_of_ae_le_prefixFilter`,
  `APIntersecting.condExp_prefixFilter_eq_of_fiber_sum`,
  `APIntersecting.condExp_survivePrefix_eq`, `APIntersecting.condExp_survivePrefix_succ_eq`,
  `APIntersecting.condSurviveProb_eq_surviveProb`, `APIntersecting.condSurviveProb_pos`,
  `APIntersecting.condExp_prefixSucc_eq`, `APIntersecting.condExp_subset_deletionSet_eq`.

## Source correspondence

From `Families_that_intersect_in_an_arithmetic_progression.tex`
(`arXiv:2610.26243v1`,  and ):

- Joint probability law of `(X, Z)` (lines 226–290): `APIntersecting.adaptivePMF`,
  `APIntersecting.adaptiveMeasure`, `APIntersecting.adaptiveMeasure_real_sampleSet_singleton`.
- Branch conditional expectations  (lines 239–250):
  `APIntersecting.condExp_survivePrefix_succ_eq`.
- Conditional probability `W_i = E[I(X \setminus Z^{(i)} ∈ 𝒞) | ℱ_i]` and `W_n = W(X) > 0`
  (lines 292–298, 335–340): `APIntersecting.condExp_survivePrefix_eq`,
  `APIntersecting.condSurviveProb_eq_surviveProb`, `APIntersecting.condSurviveProb_pos`.
- 1-bit conditional averaging for fair bit `X_i` (lines 404–425):
  `APIntersecting.condExp_prefixSucc_eq`.
- Conditional inclusion product `P_S = E[I(S ⊆ Z) | ℱ_n]` (lines 470–475):
  `APIntersecting.condExp_subset_deletionSet_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace APIntersecting

open MeasureTheory

/-! ### 1. Adaptive probability mass function and measure on `AdaptiveOutcome n` -/

section ProbabilityMeasure

/-- Joint probability weight
`(1 / 2)^n * prefixWeight (coordDelProb n 𝒞) n (sampleSet ω) (deletionSet ω)`
of an outcome `ω : AdaptiveOutcome n`. -/
noncomputable def adaptiveWeight {n : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (ω : AdaptiveOutcome n) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * prefixWeight (coordDelProb n 𝒞) n (sampleSet ω) (deletionSet ω)

/-- Definitional unfolding of `APIntersecting.adaptiveWeight`. -/
theorem adaptiveWeight_def {n : ℕ} (𝒞 : Finset (Finset (Fin n))) (ω : AdaptiveOutcome n) :
    adaptiveWeight 𝒞 ω =
      (2 : ℝ)⁻¹ ^ n * prefixWeight (coordDelProb n 𝒞) n (sampleSet ω) (deletionSet ω) := rfl

/-- Nonnegativity of `adaptiveWeight` for a nonempty lower set `𝒞`. -/
theorem adaptiveWeight_nonneg {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (ω : AdaptiveOutcome n) : 0 ≤ adaptiveWeight 𝒞 ω := by
  rw [adaptiveWeight_def]
  refine mul_nonneg (by positivity) (prefixWeight_nonneg (fun j _ ↦ ?_) _)
  exact ⟨coordDelProb_nonneg h𝒞_low h𝒞_ne j _, coordDelProb_le_one h𝒞_low h𝒞_ne j _⟩

private lemma sum_adaptiveWeight_mul {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (g : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ∑ ω : AdaptiveOutcome n, adaptiveWeight 𝒞 ω * g (sampleSet ω) (deletionSet ω) =
      (2 : ℝ)⁻¹ ^ n * ∑ x : Finset (Fin n), ∑ z : Finset (Fin n),
        prefixWeight (coordDelProb n 𝒞) n x z * g x z := by
  classical
  have hsub : (∑ ω : AdaptiveOutcome n,
      adaptiveWeight 𝒞 ω * g (sampleSet ω) (deletionSet ω)) =
      ∑ p ∈ Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) ↦ p.2 ⊆ p.1),
        (2 : ℝ)⁻¹ ^ n * (prefixWeight (coordDelProb n 𝒞) n p.1 p.2 * g p.1 p.2) := by
    refine Finset.sum_nbij' (fun ω ↦ ω.1)
      (fun p ↦ if hp : p.2 ⊆ p.1 then ⟨p, hp⟩ else ⟨(∅, ∅), Finset.Subset.rfl⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro ω _
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.2⟩)
    · intro p _
      exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro ω _
      exact Subtype.ext (by simp [dite_eq_left ω.2])
    · intro p hp
      have hp' : p.2 ⊆ p.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      simp [dite_eq_left hp']
    · intro ω _
      rw [adaptiveWeight_def, sampleSet_def, deletionSet_def, mul_assoc]
  rw [hsub, Finset.sum_filter]
  have hall : ∀ p : Finset (Fin n) × Finset (Fin n),
      (if p.2 ⊆ p.1 then
        (2 : ℝ)⁻¹ ^ n * (prefixWeight (coordDelProb n 𝒞) n p.1 p.2 * g p.1 p.2)
      else 0) =
      (2 : ℝ)⁻¹ ^ n * (prefixWeight (coordDelProb n 𝒞) n p.1 p.2 * g p.1 p.2) := fun p ↦ by
    by_cases hp : p.2 ⊆ p.1
    · rw [ite_eq_left hp]
    · rw [ite_eq_right hp, prefixWeight_coordDelProb_eq_zero_of_not_subset h𝒞_low h𝒞_ne n hp,
        zero_mul, mul_zero]
  simp_rw [hall]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]

/-- Total sum of `adaptiveWeight 𝒞` over all `ω : AdaptiveOutcome n` equals `1`. -/
theorem sum_adaptiveWeight_eq_one {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    ∑ ω : AdaptiveOutcome n, adaptiveWeight 𝒞 ω = 1 := by
  have h := sum_adaptiveWeight_mul h𝒞_low h𝒞_ne (fun _ _ ↦ (1 : ℝ))
  simp_rw [mul_one, sum_prefixWeight_eq_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- The joint probability mass function on `AdaptiveOutcome n` induced by `𝒞`. -/
noncomputable def adaptivePMF {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    PMF (AdaptiveOutcome n) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (adaptiveWeight 𝒞 ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ adaptiveWeight_nonneg h𝒞_low h𝒞_ne ω),
      sum_adaptiveWeight_eq_one h𝒞_low h𝒞_ne, ENNReal.ofReal_one])

/-- Evaluation of `APIntersecting.adaptivePMF`. -/
@[simp]
theorem adaptivePMF_apply {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (ω : AdaptiveOutcome n) :
    adaptivePMF h𝒞_low h𝒞_ne ω = ENNReal.ofReal (adaptiveWeight 𝒞 ω) :=
  PMF.ofFintype_apply _ _

/-- The probability measure on `AdaptiveOutcome n` induced by `adaptivePMF`. -/
noncomputable def adaptiveMeasure {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    Measure (AdaptiveOutcome n) :=
  (adaptivePMF h𝒞_low h𝒞_ne).toMeasure

/-- Definitional unfolding of `APIntersecting.adaptiveMeasure`. -/
theorem adaptiveMeasure_def {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    adaptiveMeasure h𝒞_low h𝒞_ne = (adaptivePMF h𝒞_low h𝒞_ne).toMeasure := rfl

/-- `adaptiveMeasure` is a probability measure. -/
instance instIsProbabilityMeasureAdaptiveMeasure {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    IsProbabilityMeasure (adaptiveMeasure h𝒞_low h𝒞_ne) :=
  PMF.toMeasure.isProbabilityMeasure (adaptivePMF h𝒞_low h𝒞_ne)

/-- Singleton real measure under `adaptiveMeasure`. -/
theorem adaptiveMeasure_real_singleton {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (ω : AdaptiveOutcome n) :
    (adaptiveMeasure h𝒞_low h𝒞_ne).real {ω} = adaptiveWeight 𝒞 ω := by
  rw [adaptiveMeasure_def, Measure.real_def,
    PMF.toMeasure_apply_singleton _ ω (MeasurableSet.singleton ω), adaptivePMF_apply,
    ENNReal.toReal_ofReal (adaptiveWeight_nonneg h𝒞_low h𝒞_ne ω)]

/-- Expectation under `adaptiveMeasure` as a finite weighted sum. -/
theorem integral_adaptiveMeasure {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (f : AdaptiveOutcome n → ℝ) :
    ∫ ω, f ω ∂(adaptiveMeasure h𝒞_low h𝒞_ne) =
      ∑ ω : AdaptiveOutcome n, adaptiveWeight 𝒞 ω * f ω := by
  rw [adaptiveMeasure_def, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [adaptivePMF_apply, ENNReal.toReal_ofReal (adaptiveWeight_nonneg h𝒞_low h𝒞_ne ω), smul_eq_mul]

/-- Every real function on the finite space `AdaptiveOutcome n` is integrable. -/
theorem integrable_adaptiveMeasure {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (f : AdaptiveOutcome n → ℝ) : Integrable f (adaptiveMeasure h𝒞_low h𝒞_ne) :=
  Integrable.of_finite

/-- `sampleSet` is measurable on `AdaptiveOutcome n`. -/
theorem sampleSet_measurable (n : ℕ) : Measurable (sampleSet (n := n)) :=
  measurable_of_countable _

/-- `deletionSet` is measurable on `AdaptiveOutcome n`. -/
theorem deletionSet_measurable (n : ℕ) : Measurable (deletionSet (n := n)) :=
  measurable_of_countable _

private lemma measure_real_preimage_eq_sum {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (s : Set (AdaptiveOutcome n)) :
    (adaptiveMeasure h𝒞_low h𝒞_ne).real s =
      ∑ ω : AdaptiveOutcome n, adaptiveWeight 𝒞 ω * s.indicator (fun _ ↦ (1 : ℝ)) ω := by
  have hmeas : MeasurableSet s := MeasurableSet.of_discrete
  rw [← integral_indicator_one hmeas, integral_adaptiveMeasure]
  rfl

/-- Marginal law of `sampleSet`: each subset `S : Finset (Fin n)` has probability `2⁻¹ ^ n`. -/
theorem adaptiveMeasure_real_sampleSet_singleton {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (S : Finset (Fin n)) :
    (adaptiveMeasure h𝒞_low h𝒞_ne).real (sampleSet ⁻¹' {S}) = (2 : ℝ)⁻¹ ^ n := by
  classical
  rw [measure_real_preimage_eq_sum]
  have h := sum_adaptiveWeight_mul h𝒞_low h𝒞_ne (fun x _ ↦ if x = S then (1 : ℝ) else 0)
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff] at h ⊢
  rw [h]
  have hinner : ∀ x : Finset (Fin n),
      (∑ z : Finset (Fin n), prefixWeight (coordDelProb n 𝒞) n x z *
        (if x = S then (1 : ℝ) else 0)) = if x = S then (1 : ℝ) else 0 := fun x ↦ by
    rw [← Finset.sum_mul, sum_prefixWeight_eq_one, one_mul]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ S (fun _ ↦ (1 : ℝ)), ite_eq_left (Finset.mem_univ S), mul_one]

private lemma card_filter_prefixFilter_eq {n : ℕ} (i : ℕ) (x : Finset (Fin n)) :
    (Finset.univ.filter fun x' : Finset (Fin n) ↦ prefixFilter i x' = prefixFilter i x).card =
      2 ^ (n - min i n) := by
  classical
  let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ i ≤ j.1)
  have hTcard : T.card = n - min i n := by
    have hcomp : Tᶜ = Finset.univ.filter (fun j : Fin n ↦ j.1 < min i n) := by
      ext j
      simp only [T, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
        lt_min_iff]
      exact ⟨fun h ↦ ⟨h, j.isLt⟩, fun h ↦ h.1⟩
    have hlt_card : (Finset.univ.filter (fun j : Fin n ↦ j.1 < min i n)).card = min i n := by
      let f : Fin (min i n) → Fin n := fun k ↦ ⟨k.1, lt_of_lt_of_le k.isLt (min_le_right i n)⟩
      have heq : Finset.univ.filter (fun j : Fin n ↦ j.1 < min i n) = Finset.univ.image f := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
      rw [heq, Finset.card_image_of_injective (s := Finset.univ) (f := f)
        (fun a b h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)),
        Finset.card_univ, Fintype.card_fin]
    have hsum := Finset.card_add_card_compl T
    rw [hcomp, hlt_card, Fintype.card_fin] at hsum
    omega
  rw [← hTcard, ← Finset.card_powerset]
  refine Finset.card_nbij' (fun x' ↦ x'.filter (fun j : Fin n ↦ i ≤ j.1))
    (fun s ↦ prefixFilter i x ∪ s) ?_ ?_ ?_ ?_
  · intro x' _
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    ext j
    simp only [mem_prefixFilter, Finset.mem_union]
    constructor
    · rintro ⟨(hj | hjs), hji⟩
      · exact hj
      · have hjT := Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hs) hjs)
        omega
    · intro hjx
      exact ⟨Or.inl hjx, hjx.2⟩
  · intro x' hx'
    have hpre := (Finset.mem_filter.mp (Finset.mem_coe.mp hx')).2
    ext j
    have hjp := Finset.ext_iff.mp hpre j
    simp only [mem_prefixFilter] at hjp
    simp only [Finset.mem_union, mem_prefixFilter, Finset.mem_filter]
    by_cases hji : j.1 < i
    · have hjp' : j ∈ x' ↔ j ∈ x := by simpa [hji] using hjp
      simp [hji, hjp', show ¬ i ≤ j.1 by omega]
    · simp [hji, show i ≤ j.1 by omega]
  · intro s hs
    have hsT := Finset.mem_powerset.mp (Finset.mem_coe.mp hs)
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, mem_prefixFilter]
    constructor
    · rintro ⟨(hj | hjs), hji⟩
      · omega
      · exact hjs
    · intro hjs
      exact ⟨Or.inr hjs, (Finset.mem_filter.mp (hsT hjs)).2⟩

/-- Real measure of every `cubeFiltration n i` atom equals `2⁻¹ ^ min i n`. -/
theorem adaptiveMeasure_real_prefixFilter {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (i : ℕ) (x : Finset (Fin n)) :
    (adaptiveMeasure h𝒞_low h𝒞_ne).real
        ((fun ω' : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω')) ⁻¹' {prefixFilter i x}) =
      (2 : ℝ)⁻¹ ^ min i n := by
  classical
  rw [measure_real_preimage_eq_sum]
  have h := sum_adaptiveWeight_mul h𝒞_low h𝒞_ne
    (fun x' _ ↦ if prefixFilter i x' = prefixFilter i x then (1 : ℝ) else 0)
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff] at h ⊢
  rw [h]
  have hinner : ∀ x' : Finset (Fin n),
      (∑ z : Finset (Fin n), prefixWeight (coordDelProb n 𝒞) n x' z *
        (if prefixFilter i x' = prefixFilter i x then (1 : ℝ) else 0)) =
        if prefixFilter i x' = prefixFilter i x then (1 : ℝ) else 0 := fun x' ↦ by
    rw [← Finset.sum_mul, sum_prefixWeight_eq_one, one_mul]
  simp_rw [hinner]
  rw [Finset.sum_boole, card_filter_prefixFilter_eq i x, Nat.cast_pow, Nat.cast_ofNat]
  have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ min i n * (2 : ℝ) ^ (n - min i n) := by
    rw [← pow_add, Nat.add_sub_of_le (min_le_right i n)]
  rw [inv_pow, inv_pow, hsplit]
  have h1 : (2 : ℝ) ^ min i n ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (n - min i n) ≠ 0 := by positivity
  field_simp

/-- Every `cubeFiltration n i` atom has strictly positive measure under `adaptiveMeasure`. -/
theorem adaptiveMeasure_prefixFilter_pos {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (i : ℕ) (x : Finset (Fin n)) :
    0 < (adaptiveMeasure h𝒞_low h𝒞_ne)
      ((fun ω' : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω')) ⁻¹' {prefixFilter i x}) := by
  have hpos : (0 : ℝ) < (adaptiveMeasure h𝒞_low h𝒞_ne).real
      ((fun ω' : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω')) ⁻¹' {prefixFilter i x}) := by
    rw [adaptiveMeasure_real_prefixFilter h𝒞_low h𝒞_ne i x]
    positivity
  by_contra hle
  have h0 : (adaptiveMeasure h𝒞_low h𝒞_ne)
      ((fun ω' : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω')) ⁻¹' {prefixFilter i x}) = 0 :=
    le_antisymm (not_lt.mp hle) bot_le
  rw [Measure.real_def, h0, ENNReal.toReal_zero] at hpos
  linarith

end ProbabilityMeasure

/-! ### 2. Conditional expectations on `cubeFiltration` and 1-bit averaging -/

section ConditionalExpectations

private lemma stronglyMeasurable_comap_eq_of_eq' {Ω α : Type*}
    [mα : MeasurableSpace α] {X : Ω → α} {g : Ω → ℝ}
    (hg : StronglyMeasurable[MeasurableSpace.comap X mα] g)
    {ω₁ ω₂ : Ω} (hX : X ω₁ = X ω₂) : g ω₁ = g ω₂ := by
  rcases hg.measurable (MeasurableSet.singleton (g ω₁)) with ⟨U, _, hU⟩
  have h1 : X ω₁ ∈ U := by rw [← Set.mem_preimage, hU]; rfl
  have h2 : ω₂ ∈ g ⁻¹' {g ω₁} := by rw [← hU]; exact show X ω₂ ∈ U from hX ▸ h1
  exact h2.symm

/-- Upgrades an almost-everywhere inequality between `cubeFiltration n i`-strongly measurable
functions to a pointwise inequality at every outcome `ω`. -/
theorem le_of_ae_le_prefixFilter {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} {g h : AdaptiveOutcome n → ℝ}
    (hg : StronglyMeasurable[cubeFiltration n i] g)
    (hh : StronglyMeasurable[cubeFiltration n i] h)
    (hle : g ≤ᵐ[adaptiveMeasure h𝒞_low h𝒞_ne] h) :
    ∀ ω : AdaptiveOutcome n, g ω ≤ h ω := by
  intro ω
  let μ := adaptiveMeasure h𝒞_low h𝒞_ne
  let atom := (fun ω' : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω')) ⁻¹'
    {prefixFilter i (sampleSet ω)}
  have hpos : μ atom ≠ 0 := (adaptiveMeasure_prefixFilter_pos h𝒞_low h𝒞_ne i (sampleSet ω)).ne'
  have hnot_sub : ¬ atom ⊆ {ω' | ¬ g ω' ≤ h ω'} := fun hsub ↦
    hpos (measure_mono_null hsub (ae_iff.mp hle))
  obtain ⟨ω', hω'_atom, hω'_le⟩ := Set.not_subset.mp hnot_sub
  simp only [Set.mem_preimage, Set.mem_singleton_iff, atom] at hω'_atom
  simp only [Set.mem_ofPred_eq, not_not] at hω'_le
  have hg' : StronglyMeasurable[MeasurableSpace.comap
      (fun ω' : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω')) inferInstance] g := by
    rw [← cubeFiltration_apply]; exact hg
  have hh' : StronglyMeasurable[MeasurableSpace.comap
      (fun ω' : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω')) inferInstance] h := by
    rw [← cubeFiltration_apply]; exact hh
  have hg_eq := stronglyMeasurable_comap_eq_of_eq' hg' hω'_atom.symm
  have hh_eq := stronglyMeasurable_comap_eq_of_eq' hh' hω'_atom
  exact hg_eq.trans_le (hω'_le.trans_eq hh_eq)

/-- Pointwise characterization of conditional expectation with respect to `cubeFiltration n i` via
fiber sums over `prefixFilter i (sampleSet ·)`. -/
theorem condExp_prefixFilter_eq_of_fiber_sum {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (i : ℕ) (h : Finset (Fin n) → ℝ) (f : AdaptiveOutcome n → ℝ)
    (hfib : ∀ x : Finset (Fin n),
      (2 : ℝ)⁻¹ ^ min i n * h (prefixFilter i x) =
        ∑ ω' : AdaptiveOutcome n with prefixFilter i (sampleSet ω') = prefixFilter i x,
          adaptiveWeight 𝒞 ω' * f ω') :
    (adaptiveMeasure h𝒞_low h𝒞_ne)[f | cubeFiltration n i] =
      fun ω : AdaptiveOutcome n ↦ h (prefixFilter i (sampleSet ω)) := by
  classical
  let μ := adaptiveMeasure h𝒞_low h𝒞_ne
  let g : AdaptiveOutcome n → ℝ := fun ω ↦ h (prefixFilter i (sampleSet ω))
  have hg_sm : StronglyMeasurable[cubeFiltration n i] g := stronglyMeasurable_prefixFilter i h
  have hfib_t : ∀ t : Finset (Fin n),
      ∑ ω' : AdaptiveOutcome n with prefixFilter i (sampleSet ω') = t,
        adaptiveWeight 𝒞 ω' * g ω' =
      ∑ ω' : AdaptiveOutcome n with prefixFilter i (sampleSet ω') = t,
        adaptiveWeight 𝒞 ω' * f ω' := by
    intro t
    by_cases hne : ∃ ω₀ : AdaptiveOutcome n, prefixFilter i (sampleSet ω₀) = t
    · rcases hne with ⟨ω₀, rfl⟩
      have hlhs : (∑ ω' : AdaptiveOutcome n with
          prefixFilter i (sampleSet ω') = prefixFilter i (sampleSet ω₀),
          adaptiveWeight 𝒞 ω' * g ω') =
          h (prefixFilter i (sampleSet ω₀)) *
            ∑ ω' : AdaptiveOutcome n with
              prefixFilter i (sampleSet ω') = prefixFilter i (sampleSet ω₀),
              adaptiveWeight 𝒞 ω' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' hω' ↦ ?_
        have heq := (Finset.mem_filter.mp hω').2
        dsimp [g]; rw [heq, mul_comm]
      have hmass : (∑ ω' : AdaptiveOutcome n with
          prefixFilter i (sampleSet ω') = prefixFilter i (sampleSet ω₀),
          adaptiveWeight 𝒞 ω') = (2 : ℝ)⁻¹ ^ min i n := by
        rw [← adaptiveMeasure_real_prefixFilter h𝒞_low h𝒞_ne i (sampleSet ω₀),
          measure_real_preimage_eq_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω' _ ↦ ?_
        simp [Set.indicator_apply]
      rw [hlhs, hmass, mul_comm, hfib (sampleSet ω₀)]
    · push Not at hne
      have hempty : Finset.univ.filter (fun ω' : AdaptiveOutcome n ↦
          prefixFilter i (sampleSet ω') = t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω' _; exact hne ω'
      rw [hempty, Finset.sum_empty, Finset.sum_empty]
  have hae : g =ᵐ[μ] μ[f | cubeFiltration n i] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (cubeFiltration n |>.le i)
      (integrable_adaptiveMeasure h𝒞_low h𝒞_ne f)
      (fun _ _ _ ↦ (integrable_adaptiveMeasure h𝒞_low h𝒞_ne g).integrableOn)
      (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable
    rw [cubeFiltration_apply] at hs
    rcases hs with ⟨U, _, rfl⟩
    let pre := (fun ω' : AdaptiveOutcome n ↦ prefixFilter i (sampleSet ω')) ⁻¹' U
    have hpre_meas : MeasurableSet pre := MeasurableSet.of_discrete
    have hint_eq : ∀ φ : AdaptiveOutcome n → ℝ,
        (∫ ω' in pre, φ ω' ∂μ) =
          ∑ t ∈ Finset.univ.filter (· ∈ U),
            ∑ ω' : AdaptiveOutcome n with prefixFilter i (sampleSet ω') = t,
              adaptiveWeight 𝒞 ω' * φ ω' := fun φ ↦ by
      rw [← integral_indicator hpre_meas, integral_adaptiveMeasure]
      have hterm : ∀ ω' : AdaptiveOutcome n,
          adaptiveWeight 𝒞 ω' * pre.indicator φ ω' =
            ∑ t ∈ Finset.univ.filter (· ∈ U),
              if prefixFilter i (sampleSet ω') = t then adaptiveWeight 𝒞 ω' * φ ω' else 0 := by
        intro ω'
        by_cases hmem : prefixFilter i (sampleSet ω') ∈ U
        · have hmem' : ω' ∈ pre := hmem
          have hind : pre.indicator φ ω' = φ ω' := Set.indicator_of_mem hmem' φ
          rw [hind, Finset.sum_eq_single (prefixFilter i (sampleSet ω'))]
          · simp
          · intro t _ ht; simp [ht.symm]
          · intro hAbs; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩) hAbs
        · have hmem' : ω' ∉ pre := hmem
          have hind : pre.indicator φ ω' = 0 := Set.indicator_of_notMem hmem' φ
          rw [hind, mul_zero]
          refine (Finset.sum_eq_zero fun t ht ↦ ?_).symm
          have htU : t ∈ U := (Finset.mem_filter.mp ht).2
          have hne : prefixFilter i (sampleSet ω') ≠ t := fun hEq ↦ hmem (hEq ▸ htU)
          simp [hne]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.sum_filter]
    rw [hint_eq g, hint_eq f]
    exact Finset.sum_congr rfl fun t _ ↦ hfib_t t
  funext ω
  exact (le_of_ae_le_prefixFilter h𝒞_low h𝒞_ne stronglyMeasurable_condExp hg_sm
    hae.symm.le ω).antisymm (le_of_ae_le_prefixFilter h𝒞_low h𝒞_ne hg_sm stronglyMeasurable_condExp
    hae.le ω)

private lemma sum_adaptiveWeight_filter_prefixFilter {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (i : ℕ) (x : Finset (Fin n)) (g : Finset (Fin n) → Finset (Fin n) → ℝ) :
    (∑ ω' : AdaptiveOutcome n with prefixFilter i (sampleSet ω') = prefixFilter i x,
        adaptiveWeight 𝒞 ω' * g (sampleSet ω') (deletionSet ω')) =
      (2 : ℝ)⁻¹ ^ n * ∑ x' : Finset (Fin n) with prefixFilter i x' = prefixFilter i x,
        ∑ z : Finset (Fin n), prefixWeight (coordDelProb n 𝒞) n x' z * g x' z := by
  have h := sum_adaptiveWeight_mul h𝒞_low h𝒞_ne
    (fun x' z ↦ if prefixFilter i x' = prefixFilter i x then g x' z else 0)
  rw [Finset.sum_filter]
  have hlhs : (∑ ω' : AdaptiveOutcome n,
      if prefixFilter i (sampleSet ω') = prefixFilter i x then
        adaptiveWeight 𝒞 ω' * g (sampleSet ω') (deletionSet ω')
      else 0) =
      ∑ ω' : AdaptiveOutcome n, adaptiveWeight 𝒞 ω' *
        (if prefixFilter i (sampleSet ω') = prefixFilter i x then
          g (sampleSet ω') (deletionSet ω')
        else 0) :=
    Finset.sum_congr rfl fun ω' _ ↦ by split_ifs <;> ring
  rw [hlhs, h]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  by_cases hx' : prefixFilter i x' = prefixFilter i x
  · simp [hx']
  · simp [hx']

/-- For `i ≤ n`, the `cubeFiltration n i`-conditional probability of `X \ Z^{(i)} ∈ 𝒞` equals
`surviveProb n 𝒞 i (sampleSet ω)` at every outcome `ω`. -/
theorem condExp_survivePrefix_eq {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i ≤ n) :
    (adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦
        if sampleSet ω' \ deletionPrefix i ω' ∈ 𝒞 then (1 : ℝ) else 0 |
        cubeFiltration n i] =
      fun ω : AdaptiveOutcome n ↦ surviveProb n 𝒞 i (sampleSet ω) := by
  have hsp : ∀ ω : AdaptiveOutcome n,
      surviveProb n 𝒞 i (prefixFilter i (sampleSet ω)) = surviveProb n 𝒞 i (sampleSet ω) :=
    fun ω ↦ surviveProb_congr_prefix 𝒞 i (prefixFilter_prefixFilter le_rfl (sampleSet ω))
  have hfib : (adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦
      if sampleSet ω' \ deletionPrefix i ω' ∈ 𝒞 then (1 : ℝ) else 0 | cubeFiltration n i] =
      fun ω : AdaptiveOutcome n ↦ surviveProb n 𝒞 i (prefixFilter i (sampleSet ω)) := by
    refine condExp_prefixFilter_eq_of_fiber_sum h𝒞_low h𝒞_ne i (surviveProb n 𝒞 i) _ fun x ↦ ?_
    have hsum := sum_adaptiveWeight_filter_prefixFilter h𝒞_low h𝒞_ne i x
      (fun x' z ↦ if x' \ prefixFilter i z ∈ 𝒞 then (1 : ℝ) else 0)
    have heq : (∑ ω' : AdaptiveOutcome n with prefixFilter i (sampleSet ω') = prefixFilter i x,
        adaptiveWeight 𝒞 ω' * (if sampleSet ω' \ deletionPrefix i ω' ∈ 𝒞 then (1 : ℝ) else 0)) =
        (2 : ℝ)⁻¹ ^ n * ∑ x' : Finset (Fin n) with prefixFilter i x' = prefixFilter i x,
          ∑ z : Finset (Fin n),
            prefixWeight (coordDelProb n 𝒞) n x' z *
              (if x' \ prefixFilter i z ∈ 𝒞 then (1 : ℝ) else 0) := by
      simp_rw [deletionPrefix_def] at hsum ⊢; exact hsum
    rw [heq, min_eq_left hi, surviveProb_eq_sum_prefixWeight 𝒞 hi (prefixFilter i x),
      prefixFilter_prefixFilter le_rfl x, ← mul_assoc]
    congr 1
    rw [← pow_add, show i + (n - i) = n by omega]
  ext ω
  exact (congrFun hfib ω).trans (hsp ω)

/-- For `i < n`, conditioning `I(X \ Z^{(i)} ∈ 𝒞)` on `cubeFiltration n (i + 1)` gives
`branchSurvive n 𝒞 i hi false` when `i ∉ X` and `branchSurvive n 𝒞 i hi true` when `i ∈ X`. -/
theorem condExp_survivePrefix_succ_eq {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i < n) :
    (adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦
        if sampleSet ω' \ deletionPrefix i ω' ∈ 𝒞 then (1 : ℝ) else 0 |
        cubeFiltration n (i + 1)] =
      fun ω : AdaptiveOutcome n ↦
        if ⟨i, hi⟩ ∈ sampleSet ω then
          branchSurvive n 𝒞 i hi true (sampleSet ω)
        else
          branchSurvive n 𝒞 i hi false (sampleSet ω) := by
  let h : Finset (Fin n) → ℝ := fun p ↦
    if ⟨i, hi⟩ ∈ p then branchSurvive n 𝒞 i hi true p else branchSurvive n 𝒞 i hi false p
  have hfactor : ∀ ω : AdaptiveOutcome n,
      (if ⟨i, hi⟩ ∈ sampleSet ω then branchSurvive n 𝒞 i hi true (sampleSet ω)
       else branchSurvive n 𝒞 i hi false (sampleSet ω)) =
        h (prefixFilter (i + 1) (sampleSet ω)) := fun ω ↦ by
    dsimp [h]
    have hmem : (⟨i, hi⟩ ∈ prefixFilter (i + 1) (sampleSet ω) ↔ ⟨i, hi⟩ ∈ sampleSet ω) := by
      simp
    have hpre : prefixFilter i (prefixFilter (i + 1) (sampleSet ω)) =
        prefixFilter i (sampleSet ω) := prefixFilter_prefixFilter (Nat.le_succ i) (sampleSet ω)
    have hb_eq : ∀ b : Bool, branchSurvive n 𝒞 i hi b (prefixFilter (i + 1) (sampleSet ω)) =
        branchSurvive n 𝒞 i hi b (sampleSet ω) := fun b ↦ by
      rw [branchSurvive_eq_sum_prefixWeight, branchSurvive_eq_sum_prefixWeight, hpre]
    rw [hb_eq true, hb_eq false]
    simp only [hmem]
  have hfib : (adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦
      if sampleSet ω' \ deletionPrefix i ω' ∈ 𝒞 then (1 : ℝ) else 0 |
      cubeFiltration n (i + 1)] =
      fun ω : AdaptiveOutcome n ↦ h (prefixFilter (i + 1) (sampleSet ω)) := by
    refine condExp_prefixFilter_eq_of_fiber_sum h𝒞_low h𝒞_ne (i + 1) h _ fun x ↦ ?_
    have hsum := sum_adaptiveWeight_filter_prefixFilter h𝒞_low h𝒞_ne (i + 1) x
      (fun x' z ↦ if x' \ prefixFilter i z ∈ 𝒞 then (1 : ℝ) else 0)
    have heq : (∑ ω' : AdaptiveOutcome n with
          prefixFilter (i + 1) (sampleSet ω') = prefixFilter (i + 1) x,
        adaptiveWeight 𝒞 ω' * (if sampleSet ω' \ deletionPrefix i ω' ∈ 𝒞 then (1 : ℝ) else 0)) =
        (2 : ℝ)⁻¹ ^ n * ∑ x' : Finset (Fin n) with
            prefixFilter (i + 1) x' = prefixFilter (i + 1) x,
          ∑ z : Finset (Fin n),
            prefixWeight (coordDelProb n 𝒞) n x' z *
              (if x' \ prefixFilter i z ∈ 𝒞 then (1 : ℝ) else 0) := by
      simp_rw [deletionPrefix_def] at hsum ⊢; exact hsum
    rw [heq, min_eq_left (Nat.succ_le_of_lt hi)]
    have hmem_pre : (⟨i, hi⟩ ∈ prefixFilter (i + 1) x ↔ ⟨i, hi⟩ ∈ x) := by simp
    have hpre_eq : prefixFilter i (prefixFilter (i + 1) x) = prefixFilter i x :=
      prefixFilter_prefixFilter (Nat.le_succ i) x
    dsimp [h]
    simp only [hmem_pre]
    by_cases hkx : ⟨i, hi⟩ ∈ x
    · rw [ite_eq_left hkx, branchSurvive_eq_sum_prefixWeight 𝒞 hi true (prefixFilter (i + 1) x),
        hpre_eq]
      have hfilt : (Finset.univ.filter fun x' : Finset (Fin n) ↦
            prefixFilter (i + 1) x' = prefixFilter (i + 1) x) =
          Finset.univ.filter fun x' : Finset (Fin n) ↦
            prefixFilter i x' = prefixFilter i x ∧ decide (⟨i, hi⟩ ∈ x') = true := by
        ext x'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          prefixFilter_succ_eq_iff hi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, decide_eq_true (h2.mpr hkx)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨fun _ ↦ hkx, fun _ ↦ of_decide_eq_true h2⟩⟩⟩
      rw [hfilt, ← mul_assoc]
      congr 1
      rw [← pow_add, show i + 1 + (n - i - 1) = n by omega]
    · rw [ite_eq_right hkx, branchSurvive_eq_sum_prefixWeight 𝒞 hi false (prefixFilter (i + 1) x),
        hpre_eq]
      have hfilt : (Finset.univ.filter fun x' : Finset (Fin n) ↦
            prefixFilter (i + 1) x' = prefixFilter (i + 1) x) =
          Finset.univ.filter fun x' : Finset (Fin n) ↦
            prefixFilter i x' = prefixFilter i x ∧ decide (⟨i, hi⟩ ∈ x') = false := by
        ext x'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          prefixFilter_succ_eq_iff hi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, decide_eq_false (mt h2.mp hkx)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨fun h ↦ absurd h (of_decide_eq_false h2), fun h ↦ absurd h hkx⟩⟩⟩
      rw [hfilt, ← mul_assoc]
      congr 1
      rw [← pow_add, show i + 1 + (n - i - 1) = n by omega]
  ext ω
  exact (congrFun hfib ω).trans (hfactor ω).symm

/-- `condSurviveProb` under `adaptiveMeasure` coincides pointwise with `surviveProb n 𝒞 n`. -/
theorem condSurviveProb_eq_surviveProb {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty) :
    condSurviveProb (adaptiveMeasure h𝒞_low h𝒞_ne) sampleSet deletionSet 𝒞 =
      fun ω : AdaptiveOutcome n ↦ surviveProb n 𝒞 n (sampleSet ω) := by
  rw [condSurviveProb_def, ← cubeFiltration_eq_comap_sampleSet (le_refl n)]
  have heq := condExp_survivePrefix_eq h𝒞_low h𝒞_ne (le_refl n)
  simpa [deletionPrefix_of_le (le_refl n)] using heq

/-- Strict positivity `0 < condSurviveProb` at every outcome `ω : AdaptiveOutcome n`. -/
theorem condSurviveProb_pos {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (ω : AdaptiveOutcome n) :
    0 < condSurviveProb (adaptiveMeasure h𝒞_low h𝒞_ne) sampleSet deletionSet 𝒞 ω := by
  rw [condSurviveProb_eq_surviveProb h𝒞_low h𝒞_ne]
  exact surviveProb_pos h𝒞_low h𝒞_ne n (sampleSet ω)

/-- 1-bit conditional averaging identity: for `i < n` and any `F` factoring through
`prefixFilter (i + 1)`, `E[F(X) | ℱ_i] = (F(X \ {i}) + F(X ∪ {i})) / 2` everywhere. -/
theorem condExp_prefixSucc_eq {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    {i : ℕ} (hi : i < n) (F : Finset (Fin n) → ℝ)
    (hF : ∀ x₁ x₂ : Finset (Fin n), prefixFilter (i + 1) x₁ = prefixFilter (i + 1) x₂ →
      F x₁ = F x₂) :
    (adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦ F (sampleSet ω') |
        cubeFiltration n i] =
      fun ω : AdaptiveOutcome n ↦
        (F ((sampleSet ω).erase ⟨i, hi⟩) + F (insert ⟨i, hi⟩ (sampleSet ω))) / 2 := by
  let h : Finset (Fin n) → ℝ := fun p ↦ (F (p.erase ⟨i, hi⟩) + F (insert ⟨i, hi⟩ p)) / 2
  have hpre_erase : ∀ x : Finset (Fin n),
      prefixFilter (i + 1) ((prefixFilter i x).erase ⟨i, hi⟩) =
        prefixFilter (i + 1) (x.erase ⟨i, hi⟩) := fun x ↦ by
    rw [prefixFilter_eq_iff]; intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hji | hjeq
    · have hne : j ≠ ⟨i, hi⟩ := fun hEq ↦ by
        have hv := congrArg Fin.val hEq; dsimp at hv; omega
      simp [Finset.mem_erase, hne, hji]
    · have hj_eq : j = ⟨i, hi⟩ := Fin.ext hjeq
      simp [hj_eq]
  have hpre_insert : ∀ x : Finset (Fin n),
      prefixFilter (i + 1) (insert ⟨i, hi⟩ (prefixFilter i x)) =
        prefixFilter (i + 1) (insert ⟨i, hi⟩ x) := fun x ↦ by
    rw [prefixFilter_eq_iff]; intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hji | hjeq
    · have hne : j ≠ ⟨i, hi⟩ := fun hEq ↦ by
        have hv := congrArg Fin.val hEq; dsimp at hv; omega
      simp [Finset.mem_insert, hne, hji]
    · have hj_eq : j = ⟨i, hi⟩ := Fin.ext hjeq
      simp [hj_eq]
  have hfactor : ∀ ω : AdaptiveOutcome n,
      (F ((sampleSet ω).erase ⟨i, hi⟩) + F (insert ⟨i, hi⟩ (sampleSet ω))) / 2 =
        h (prefixFilter i (sampleSet ω)) := fun ω ↦ by
    dsimp [h]
    rw [hF _ _ (hpre_erase (sampleSet ω)), hF _ _ (hpre_insert (sampleSet ω))]
  have hfib : (adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦ F (sampleSet ω') |
      cubeFiltration n i] =
      fun ω : AdaptiveOutcome n ↦ h (prefixFilter i (sampleSet ω)) := by
    refine condExp_prefixFilter_eq_of_fiber_sum h𝒞_low h𝒞_ne i h _ fun x ↦ ?_
    have hsum := sum_adaptiveWeight_filter_prefixFilter h𝒞_low h𝒞_ne i x (fun x' _ ↦ F x')
    have hinner : ∀ x' : Finset (Fin n),
        (∑ z : Finset (Fin n), prefixWeight (coordDelProb n 𝒞) n x' z * F x') = F x' :=
      fun x' ↦ by rw [← Finset.sum_mul, sum_prefixWeight_eq_one, one_mul]
    simp_rw [hinner] at hsum
    rw [hsum, min_eq_left hi.le]
    let S₀ := Finset.univ.filter (fun x' : Finset (Fin n) ↦
      prefixFilter (i + 1) x' = prefixFilter (i + 1) (x.erase ⟨i, hi⟩))
    let S₁ := Finset.univ.filter (fun x' : Finset (Fin n) ↦
      prefixFilter (i + 1) x' = prefixFilter (i + 1) (insert ⟨i, hi⟩ x))
    have hS_split :
        Finset.univ.filter (fun x' : Finset (Fin n) ↦ prefixFilter i x' = prefixFilter i x) =
        S₀ ∪ S₁ := by
      ext x'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₀, S₁,
        prefixFilter_succ_eq_iff hi]
      have hpre0 : prefixFilter i (x.erase ⟨i, hi⟩) = prefixFilter i x :=
        prefixFilter_erase_of_le (le_refl i) x
      have hpre1 : prefixFilter i (insert ⟨i, hi⟩ x) = prefixFilter i x :=
        prefixFilter_insert_of_le (le_refl i) x
      rw [hpre0, hpre1]
      constructor
      · intro hpre
        by_cases hmem : ⟨i, hi⟩ ∈ x'
        · exact Or.inr ⟨hpre, ⟨fun _ ↦ Finset.mem_insert_self _ _, fun _ ↦ hmem⟩⟩
        · exact Or.inl ⟨hpre, ⟨fun h ↦ absurd h hmem, fun h ↦ absurd h (Finset.notMem_erase _ _)⟩⟩
      · rintro (h0 | h1)
        · exact h0.1
        · exact h1.1
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun x' hx₀ hx₁ ↦ by
      have h0 := ((prefixFilter_succ_eq_iff hi).mp (Finset.mem_filter.mp hx₀).2).2
      have h1 := ((prefixFilter_succ_eq_iff hi).mp (Finset.mem_filter.mp hx₁).2).2
      have hnot : ⟨i, hi⟩ ∉ x' := fun hmem ↦ (Finset.notMem_erase ⟨i, hi⟩ x) (h0.mp hmem)
      exact hnot (h1.mpr (Finset.mem_insert_self _ _))
    rw [hS_split, Finset.sum_union hdisj]
    have hsum0 : ∑ x' ∈ S₀, F x' = (2 : ℝ) ^ (n - (i + 1)) * F (x.erase ⟨i, hi⟩) := by
      have hcongr : ∑ x' ∈ S₀, F x' = ∑ _ ∈ S₀, F (x.erase ⟨i, hi⟩) :=
        Finset.sum_congr rfl fun x' hx' ↦ hF x' _ (Finset.mem_filter.mp hx').2
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        show S₀.card = 2 ^ (n - min (i + 1) n) from card_filter_prefixFilter_eq (i + 1) _,
        min_eq_left (Nat.succ_le_of_lt hi), Nat.cast_pow, Nat.cast_ofNat]
    have hsum1 : ∑ x' ∈ S₁, F x' = (2 : ℝ) ^ (n - (i + 1)) * F (insert ⟨i, hi⟩ x) := by
      have hcongr : ∑ x' ∈ S₁, F x' = ∑ _ ∈ S₁, F (insert ⟨i, hi⟩ x) :=
        Finset.sum_congr rfl fun x' hx' ↦ hF x' _ (Finset.mem_filter.mp hx').2
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        show S₁.card = 2 ^ (n - min (i + 1) n) from card_filter_prefixFilter_eq (i + 1) _,
        min_eq_left (Nat.succ_le_of_lt hi), Nat.cast_pow, Nat.cast_ofNat]
    rw [hsum0, hsum1]
    dsimp [h]
    rw [← hF _ _ (hpre_erase x), ← hF _ _ (hpre_insert x)]
    have hpow_n : (2 : ℝ) ^ n = (2 : ℝ) ^ i * 2 * (2 : ℝ) ^ (n - (i + 1)) := by
      calc (2 : ℝ) ^ n = (2 : ℝ) ^ (i + 1 + (n - (i + 1))) := by
            rw [Nat.add_sub_of_le (Nat.succ_le_of_lt hi)]
        _ = (2 : ℝ) ^ i * 2 * (2 : ℝ) ^ (n - (i + 1)) := by rw [pow_add, pow_add, pow_one]
    rw [inv_pow, inv_pow, hpow_n]
    have hi0 : (2 : ℝ) ^ i ≠ 0 := by positivity
    have hrem0 : (2 : ℝ) ^ (n - (i + 1)) ≠ 0 := by positivity
    field_simp
  ext ω
  exact (congrFun hfib ω).trans (hfactor ω).symm

/-- Conditional inclusion probability
`P_S = E[I(S ⊆ Z) | ℱ_n] = ∏ j ∈ S, coordDelProb n 𝒞 j.1 X`. -/
theorem condExp_subset_deletionSet_eq {n : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_low : IsLowerSet (𝒞 : Set (Finset (Fin n)))) (h𝒞_ne : 𝒞.Nonempty)
    (S : Finset (Fin n)) :
    (adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦
        if S ⊆ deletionSet ω' then (1 : ℝ) else 0 | cubeFiltration n n] =
      fun ω : AdaptiveOutcome n ↦ ∏ j ∈ S, coordDelProb n 𝒞 j.1 (sampleSet ω) := by
  let h : Finset (Fin n) → ℝ := fun x ↦ ∏ j ∈ S, coordDelProb n 𝒞 j.1 x
  have hfactor : ∀ ω : AdaptiveOutcome n,
      (∏ j ∈ S, coordDelProb n 𝒞 j.1 (sampleSet ω)) = h (prefixFilter n (sampleSet ω)) := by
    intro ω; dsimp [h]; rw [prefixFilter_of_le (le_refl n)]
  have hfib : (adaptiveMeasure h𝒞_low h𝒞_ne)[fun ω' : AdaptiveOutcome n ↦
      if S ⊆ deletionSet ω' then (1 : ℝ) else 0 | cubeFiltration n n] =
      fun ω : AdaptiveOutcome n ↦ h (prefixFilter n (sampleSet ω)) := by
    refine condExp_prefixFilter_eq_of_fiber_sum h𝒞_low h𝒞_ne n h _ fun x ↦ ?_
    have hsum := sum_adaptiveWeight_filter_prefixFilter h𝒞_low h𝒞_ne n x
      (fun _ z ↦ if S ⊆ z then (1 : ℝ) else 0)
    rw [hsum, min_self]
    have hfilt : (Finset.univ.filter fun x' : Finset (Fin n) ↦
        prefixFilter n x' = prefixFilter n x) = {x} := by
      ext x'; simp [prefixFilter_of_le (le_refl n)]
    rw [hfilt, Finset.sum_singleton, sum_prefixWeight_subset (coordDelProb n 𝒞) x S]
    dsimp [h]
    rw [prefixFilter_of_le (le_refl n), mul_comm]
  ext ω
  exact (congrFun hfib ω).trans (hfactor ω).symm

end ConditionalExpectations

end APIntersecting
