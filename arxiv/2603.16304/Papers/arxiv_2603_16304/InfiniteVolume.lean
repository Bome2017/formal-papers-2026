module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser,
   "Stochastic Sandpiles with Uniform Toppling Rule on the Line", arXiv:2603.16304,
   https://arxiv.org/abs/2603.16304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16304.VacantTransitions
public import Mathlib.Order.Filter.AtTopBot.Ring
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Stationary Distribution and Infinite Volume Limit on the Integer Line

Formalizes Section 4.3 and Theorem 1.1 (`\label{thm:main}`,
parts `(USS1)`, `(USS2)`, and `(USS3)`) of Beck-Tiefenbach & Kaiser (`arXiv:2603.16304`), proved
under standard Lean axioms:

1. **Existence and uniqueness of the stationary distribution (`stationaryMeasure`)**: constructs the
   exact stationary probability measure `μ^{stoch}_{a,b}` supported on `R_{a,b}` for every finite
   integer interval `[[a, b]]` (`a ≤ b`), proves its invariance under `sandpileKernel hab`, and
   proves that it is the unique invariant probability measure of the stochastic sandpile Markov
   chain on `[[a, b]]`.
2. **Exact finite-volume stationary masses (`thm_main_USS1`, `thm_main_USS2`)**: establishes
   `μ^{stoch}_{a,b}({𝟙_{[[a,b]]}}) = 1 / 2 + 1 / (2 * (|a| + b + 2))` and
   `μ^{stoch}_{a,b}({𝟙_{[[a,b]]} - δ_j}) = 1 / (2 * (|a| + b + 2))` for `a < 0 < b` and every
   `j ∈ [[a, b]]`.
3. **Uniform weak infinite-volume limit (`tendsto_stationaryMeasure_cylinder`, `thm_main_USS3`,
   `thm_main`)**: proves that as `a_n → -∞` and `b_n → +∞` (`a_n < 0 < b_n`), every finite-volume
   cylinder marginal of `μ^{stoch}_{a_n,b_n}` converges to the corresponding marginal of the Dirac
   measure `δ_{𝟙_ℤ}` on `ℤ → ℤ`.

## Main declarations

* `stationaryMeasure`: exact stationary distribution `μ^{stoch}_{a,b}` on `[[a, b]]`.
* `stationaryMeasure_real_fullStable`, `stationaryMeasure_real_vacantStable`,
  `stationaryMeasure_compl_recurrentSet`, `isProbabilityMeasure_stationaryMeasure`,
  `invariant_stationaryMeasure`, `unique_stationaryMeasure`: existence, uniqueness, and exact
  formula for the stationary distribution on `[[a, b]]`.
* `ZConfig`, `fullZConfig`, `diracFullZConfig`, `cylinderEvent`, `zCylinderEvent`,
  `TendstoUniformWeak`: configurations on `ℤ`, the full configuration `𝟙_ℤ`, and uniform weak
  convergence of finite marginals.
* `tendsto_stationaryMeasure_cylinder`, `thm_main_USS1`, `thm_main_USS2`, `thm_main_USS3`,
  `thm_main`: main results `(USS1)`, `(USS2)`, and `(USS3)` of Theorem 1.1.

## Source correspondence

* `paper.tex`:
  * Section 1, Theorem 1.1: `thm_main_USS1`, `thm_main_USS2`, `thm_main_USS3`,
    `thm_main`.
  * Section 2 (`\label{sec:prelim}`, "Stochastic Sandpile Markov Chain" & "Infinite Volume Limit"):
    `stationaryMeasure`, `invariant_stationaryMeasure`, `unique_stationaryMeasure`,
    `TendstoUniformWeak`.
  * Section 4.2 & Section 4.3:
    `tendsto_stationaryMeasure_cylinder`, `thm_main_USS3`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2603_16304

/-! ### 1. Existence, Uniqueness, and Exact Formula for `stationaryMeasure` -/

section StationaryDistribution

/-- The stationary distribution `μ^{stoch}_{a,b}` of the stochastic sandpile Markov chain with
uniform toppling rule on `[[a, b]]` (`a ≤ b`), supported on `R_{a,b}`. -/
noncomputable def stationaryMeasure (a b : ℤ) (_hab : a ≤ b) : Measure (StableConfig a b) :=
  ENNReal.ofReal (1 / 2 + 1 / (2 * ((b - a + 2 : ℤ) : ℝ))) •
      Measure.dirac (fullStable a b) +
    ∑ j : IntervalSite a b,
      ENNReal.ofReal (1 / (2 * ((b - a + 2 : ℤ) : ℝ))) •
        Measure.dirac (vacantStable a b j.1)

/-- Definitional expansion of `stationaryMeasure`. -/
theorem stationaryMeasure_def (a b : ℤ) (hab : a ≤ b) :
    stationaryMeasure a b hab =
      ENNReal.ofReal (1 / 2 + 1 / (2 * ((b - a + 2 : ℤ) : ℝ))) •
          Measure.dirac (fullStable a b) +
        ∑ j : IntervalSite a b,
          ENNReal.ofReal (1 / (2 * ((b - a + 2 : ℤ) : ℝ))) •
            Measure.dirac (vacantStable a b j.1) := by rfl

private theorem full_weight_pos {a b : ℤ} (hab : a ≤ b) :
    0 < 1 / 2 + 1 / (2 * ((b - a + 2 : ℤ) : ℝ)) := by
  have hden : (0 : ℝ) < 2 * ((b - a + 2 : ℤ) : ℝ) := by
    have : (2 : ℤ) ≤ b - a + 2 := by omega
    have : (2 : ℝ) ≤ ((b - a + 2 : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  positivity

private theorem vacant_weight_pos {a b : ℤ} (hab : a ≤ b) :
    0 < 1 / (2 * ((b - a + 2 : ℤ) : ℝ)) := by
  have hden : (0 : ℝ) < 2 * ((b - a + 2 : ℤ) : ℝ) := by
    have : (2 : ℤ) ≤ b - a + 2 := by omega
    have : (2 : ℝ) ≤ ((b - a + 2 : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  positivity

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, f i) S = ∑ i ∈ s, f i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

/-- Mass assigned by `stationaryMeasure a b hab` to `fullStable a b` in `ℝ≥0∞`. -/
theorem stationaryMeasure_apply_fullStable {a b : ℤ} (hab : a ≤ b) :
    stationaryMeasure a b hab {fullStable a b} =
      ENNReal.ofReal (1 / 2 + 1 / (2 * ((b - a + 2 : ℤ) : ℝ))) := by
  rw [stationaryMeasure_def, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul, mul_one,
    measure_finset_sum_apply]
  have hsum0 :
      ∑ j : IntervalSite a b,
          (ENNReal.ofReal (1 / (2 * ((b - a + 2 : ℤ) : ℝ))) •
            Measure.dirac (vacantStable a b j.1)) {fullStable a b} = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (fullStable_ne_vacantStable j).symm),
      mul_zero]
  rw [hsum0, add_zero]

/-- Real-valued mass assigned by `stationaryMeasure a b hab` to `fullStable a b`. -/
theorem stationaryMeasure_real_fullStable {a b : ℤ} (hab : a ≤ b) :
    (stationaryMeasure a b hab).real {fullStable a b} =
      1 / 2 + 1 / (2 * ((b - a + 2 : ℤ) : ℝ)) := by
  rw [Measure.real, stationaryMeasure_apply_fullStable hab,
    ENNReal.toReal_ofReal (le_of_lt (full_weight_pos hab))]

/-- Mass assigned by `stationaryMeasure a b hab` to `vacantStable a b j.1` in `ℝ≥0∞`. -/
theorem stationaryMeasure_apply_vacantStable {a b : ℤ} (hab : a ≤ b) (j : IntervalSite a b) :
    stationaryMeasure a b hab {vacantStable a b j.1} =
      ENNReal.ofReal (1 / (2 * ((b - a + 2 : ℤ) : ℝ))) := by
  rw [stationaryMeasure_def, add_apply, smul_apply, smul_eq_mul,
    measure_finset_sum_apply]
  have hfull0 :
      ENNReal.ofReal (1 / 2 + 1 / (2 * ((b - a + 2 : ℤ) : ℝ))) *
        Measure.dirac (fullStable a b) {vacantStable a b j.1} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (fullStable_ne_vacantStable j)),
      mul_zero]
  have hsum :
      ∑ k : IntervalSite a b,
          (ENNReal.ofReal (1 / (2 * ((b - a + 2 : ℤ) : ℝ))) •
            Measure.dirac (vacantStable a b k.1)) {vacantStable a b j.1} =
        ENNReal.ofReal (1 / (2 * ((b - a + 2 : ℤ) : ℝ))) := by
    rw [Finset.sum_eq_single j]
    · rw [smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
    · intro k _ hkj
      have hne : vacantStable a b k.1 ≠ vacantStable a b j.1 :=
        fun h ↦ hkj (vacantStable_inj h)
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne), mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hfull0, zero_add, hsum]

/-- Real-valued mass assigned by `stationaryMeasure a b hab` to `vacantStable a b j.1`. -/
theorem stationaryMeasure_real_vacantStable {a b : ℤ} (hab : a ≤ b) (j : IntervalSite a b) :
    (stationaryMeasure a b hab).real {vacantStable a b j.1} =
      1 / (2 * ((b - a + 2 : ℤ) : ℝ)) := by
  rw [Measure.real, stationaryMeasure_apply_vacantStable hab j,
    ENNReal.toReal_ofReal (le_of_lt (vacant_weight_pos hab))]

/-- `stationaryMeasure a b hab` assigns zero mass to any configuration outside
`recurrentSet a b`. -/
theorem stationaryMeasure_apply_singleton_of_notMem {a b : ℤ} (hab : a ≤ b)
    {η : StableConfig a b} (hη : η ∉ recurrentSet a b) :
    stationaryMeasure a b hab {η} = 0 := by
  rw [mem_recurrentSet_iff, not_or, not_exists] at hη
  rw [stationaryMeasure_def, add_apply, smul_apply, smul_eq_mul,
    measure_finset_sum_apply]
  have h1 :
      ENNReal.ofReal (1 / 2 + 1 / (2 * ((b - a + 2 : ℤ) : ℝ))) *
        Measure.dirac (fullStable a b) {η} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (Ne.symm hη.1)), mul_zero]
  have h2 :
      ∑ j : IntervalSite a b,
          (ENNReal.ofReal (1 / (2 * ((b - a + 2 : ℤ) : ℝ))) •
            Measure.dirac (vacantStable a b j.1)) {η} = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (Ne.symm (hη.2 j))), mul_zero]
  rw [h1, h2, add_zero]

/-- `stationaryMeasure a b hab` is supported on `recurrentSet a b`. -/
theorem stationaryMeasure_compl_recurrentSet {a b : ℤ} (hab : a ≤ b) :
    stationaryMeasure a b hab (recurrentSet a b)ᶜ = 0 := by
  rw [← Set.biUnion_of_singleton (recurrentSet a b)ᶜ,
    measure_biUnion_null_iff (Set.to_countable _)]
  intro η hη
  exact stationaryMeasure_apply_singleton_of_notMem hab hη

/-- `stationaryMeasure a b hab` is a probability measure on `StableConfig a b`. -/
instance instIsProbabilityMeasureStationaryMeasure {a b : ℤ} (hab : a ≤ b) :
    IsProbabilityMeasure (stationaryMeasure a b hab) := by
  refine ⟨?_⟩
  rw [stationaryMeasure_def, add_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one, measure_finset_sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (IntervalSite a b) : ℝ) = ((b - a + 1 : ℤ) : ℝ) := by
    exact_mod_cast card_intervalSite_int hab
  have hden : ((b - a + 2 : ℤ) : ℝ) ≠ 0 := by
    have : (2 : ℤ) ≤ b - a + 2 := by omega
    have : (2 : ℝ) ≤ ((b - a + 2 : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  have hsplit : ((b - a + 1 : ℤ) : ℝ) = ((b - a + 2 : ℤ) : ℝ) - 1 := by
    push_cast
    ring
  have hnonneg : (0 : ℝ) ≤ ((b - a + 2 : ℤ) : ℝ) - 1 := by
    have : (2 : ℤ) ≤ b - a + 2 := by omega
    have : (2 : ℝ) ≤ ((b - a + 2 : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  rw [← ENNReal.ofReal_natCast, hcard, hsplit,
    ← ENNReal.ofReal_mul hnonneg,
    ← ENNReal.ofReal_add (le_of_lt (full_weight_pos hab))
      (mul_nonneg hnonneg (le_of_lt (vacant_weight_pos hab)))]
  have hsum :
      1 / 2 + 1 / (2 * ((b - a + 2 : ℤ) : ℝ)) +
          (((b - a + 2 : ℤ) : ℝ) - 1) * (1 / (2 * ((b - a + 2 : ℤ) : ℝ))) = 1 := by
    field_simp
    ring
  rw [hsum, ENNReal.ofReal_one]

private theorem invariant_stationaryMeasure_one {n : ℕ} (hn : 1 ≤ n) :
    (sandpileKernel (by omega : (1 : ℤ) ≤ (n : ℤ))).Invariant
      (stationaryMeasure 1 (n : ℤ) (by omega)) := by
  refine invariant_of_balance_on_recurrent (by omega : (1 : ℤ) ≤ (n : ℤ))
    (stationaryMeasure_compl_recurrentSet (by omega : (1 : ℤ) ≤ (n : ℤ))) ?_
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n1_eq : (((n : ℤ) - 1 + 2 : ℤ) : ℝ) = (n : ℝ) + 1 := by
    push_cast
    ring
  have h2n1_ne : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfull_m :
      (stationaryMeasure 1 (n : ℤ) (by omega)).real {fullStable 1 (n : ℤ)} =
        1 / 2 + 1 / (2 * ((n : ℝ) + 1)) := by
    rw [stationaryMeasure_real_fullStable, h2n1_eq]
  have hvac_m : ∀ j : IntervalSite 1 (n : ℤ),
      (stationaryMeasure 1 (n : ℤ) (by omega)).real {vacantStable 1 (n : ℤ) j.1} =
        1 / (2 * ((n : ℝ) + 1)) := fun j ↦ by
    rw [stationaryMeasure_real_vacantStable, h2n1_eq]
  intro η' hη'
  simp_rw [hfull_m, hvac_m]
  rcases mem_recurrentSet_iff.mp hη' with rfl | ⟨v, rfl⟩
  · have hself :
        (sandpileKernel (by omega : (1 : ℤ) ≤ (n : ℤ)) (fullStable 1 (n : ℤ))).real
          {fullStable 1 (n : ℤ)} = 2 / 3 := by
      rw [← transProb_def n hn]
      exact lemma_transition_to_full_self hn
    have hvac : ∀ j : IntervalSite 1 (n : ℤ),
        (sandpileKernel (by omega : (1 : ℤ) ≤ (n : ℤ)) (vacantStable 1 (n : ℤ) j.1)).real
          {fullStable 1 (n : ℤ)} = ((n : ℝ) + 2) / (3 * (n : ℝ)) := fun j ↦ by
      rw [← transProb_def n hn]
      exact lemma_transition_to_full_vacant hn j
    simp_rw [hself, hvac]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (IntervalSite 1 (n : ℤ)) : ℝ) = (n : ℝ) := by
      have h := card_intervalSite_int (by omega : (1 : ℤ) ≤ (n : ℤ))
      have : Fintype.card (IntervalSite 1 (n : ℤ)) = n := by omega
      exact_mod_cast this
    rw [hcard, hfull_m]
    field_simp
    ring
  · have hfrom_full :
        (sandpileKernel (by omega : (1 : ℤ) ≤ (n : ℤ)) (fullStable 1 (n : ℤ))).real
          {vacantStable 1 (n : ℤ) v.1} = 1 / (3 * (n : ℝ)) := by
      rw [← transProb_def n hn]
      exact cor_hole_transitions_from_full hn v
    rw [hfrom_full, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
    have hself :
        (sandpileKernel (by omega : (1 : ℤ) ≤ (n : ℤ)) (vacantStable 1 (n : ℤ) v.1)).real
          {vacantStable 1 (n : ℤ) v.1} = ((n : ℝ) - 1) / (3 * (n : ℝ)) := by
      rw [← transProb_def n hn]
      exact cor_hole_transitions_vacant_self hn v
    have hne : ∀ j ∈ Finset.univ.erase v,
        (sandpileKernel (by omega : (1 : ℤ) ≤ (n : ℤ)) (vacantStable 1 (n : ℤ) j.1)).real
          {vacantStable 1 (n : ℤ) v.1} = 1 / (3 * (n : ℝ)) := fun j hj ↦ by
      rw [← transProb_def n hn]
      exact cor_hole_transitions_vacant_ne hn (Finset.ne_of_mem_erase hj).symm
    rw [hself, Finset.sum_congr rfl fun j hj ↦ by rw [hne j hj],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul]
    have hcard : Fintype.card (IntervalSite 1 (n : ℤ)) = n := by
      have h := card_intervalSite_int (by omega : (1 : ℤ) ≤ (n : ℤ))
      omega
    rw [hcard, Nat.cast_sub hn, Nat.cast_one, hvac_m v]
    field_simp
    ring

private theorem stationaryMeasure_eq_map_shiftStable {a b : ℤ} (hab : a ≤ b) :
    stationaryMeasure a b hab =
      (stationaryMeasure 1 (b - a + 1) (by omega)).map (shiftStable a b) := by
  refine Measure.ext_of_singleton fun η ↦ ?_
  obtain ⟨η₀, rfl⟩ := (shiftStable a b).surjective η
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : (shiftStable a b) ⁻¹' {shiftStable a b η₀} = {η₀} := by
    ext x
    simp [(shiftStable a b).injective.eq_iff]
  rw [hpre]
  by_cases hη₀ : η₀ ∈ recurrentSet 1 (b - a + 1)
  · rcases mem_recurrentSet_iff.mp hη₀ with rfl | ⟨k, rfl⟩
    · rw [shiftStable_fullStable, stationaryMeasure_apply_fullStable,
        stationaryMeasure_apply_fullStable]
      congr 2
      push_cast
      ring
    · rw [shiftStable_vacantStable, stationaryMeasure_apply_vacantStable,
        stationaryMeasure_apply_vacantStable]
      congr 2
      push_cast
      ring
  · have hnot : shiftStable a b η₀ ∉ recurrentSet a b := by
      intro hmem
      rcases mem_recurrentSet_iff.mp hmem with heq | ⟨j, heq⟩
      · rw [← shiftStable_fullStable a b] at heq
        exact hη₀ ((shiftStable a b).injective heq ▸ fullStable_mem_recurrentSet 1 (b - a + 1))
      · obtain ⟨k, rfl⟩ := (shiftSite a b).surjective j
        rw [← shiftStable_vacantStable a b] at heq
        exact hη₀ ((shiftStable a b).injective heq ▸ vacantStable_mem_recurrentSet k)
    rw [stationaryMeasure_apply_singleton_of_notMem hab hnot,
      stationaryMeasure_apply_singleton_of_notMem (by omega) hη₀]

private theorem sandpileKernel_one_cast_invariant {n : ℕ} (hn : 1 ≤ n) {m : ℤ}
    (hnm : (n : ℤ) = m) {μ : Measure (StableConfig 1 (n : ℤ))}
    (hμ : (sandpileKernel (by omega : (1 : ℤ) ≤ (n : ℤ))).Invariant μ) :
    (sandpileKernel (by omega : (1 : ℤ) ≤ m)).Invariant (hnm ▸ μ) := by
  subst hnm
  exact hμ

private theorem sandpileKernel_one_cast_invariant_symm {n : ℕ} (hn : 1 ≤ n) {m : ℤ}
    (hnm : (n : ℤ) = m) {μ : Measure (StableConfig 1 m)}
    (hμ : (sandpileKernel (by omega : (1 : ℤ) ≤ m)).Invariant μ) :
    (sandpileKernel (by omega : (1 : ℤ) ≤ (n : ℤ))).Invariant (hnm.symm ▸ μ) := by
  subst hnm
  exact hμ

private theorem isProbabilityMeasure_one_cast {m₁ m₂ : ℤ} (hm : m₁ = m₂)
    (μ : Measure (StableConfig 1 m₁)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (hm ▸ μ) := by
  subst hm
  infer_instance

private theorem measure_one_cast_eq_of_symm {n : ℕ} {m : ℤ} (hnm : (n : ℤ) = m)
    {μ : Measure (StableConfig 1 m)} {ν : Measure (StableConfig 1 (n : ℤ))}
    (h : (hnm.symm ▸ μ : Measure (StableConfig 1 (n : ℤ))) = ν) :
    μ = (hnm ▸ ν : Measure (StableConfig 1 m)) := by
  subst hnm
  exact h

private theorem stationaryMeasure_one_cast {n : ℕ} (hn : 1 ≤ n) {m : ℤ} (hnm : (n : ℤ) = m) :
    (hnm ▸ stationaryMeasure 1 (n : ℤ) (by omega) : Measure (StableConfig 1 m)) =
      stationaryMeasure 1 m (by omega) := by
  subst hnm
  rfl

/-- `stationaryMeasure a b hab` is invariant under `sandpileKernel hab`. -/
theorem invariant_stationaryMeasure {a b : ℤ} (hab : a ≤ b) :
    (sandpileKernel hab).Invariant (stationaryMeasure a b hab) := by
  rw [stationaryMeasure_eq_map_shiftStable hab, invariant_map_shiftStable_iff hab]
  set n := (b - a + 1).toNat
  have hn : 1 ≤ n := by omega
  have hncast : (n : ℤ) = b - a + 1 := by omega
  have hstat :
      (hncast ▸ stationaryMeasure 1 (n : ℤ) (by omega) : Measure (StableConfig 1 (b - a + 1))) =
        stationaryMeasure 1 (b - a + 1) (by omega) :=
    stationaryMeasure_one_cast hn hncast
  rw [← hstat]
  exact sandpileKernel_one_cast_invariant hn hncast (invariant_stationaryMeasure_one hn)

private theorem unique_stationaryMeasure_one {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (StableConfig 1 (n : ℤ))) [IsProbabilityMeasure μ]
    (hμ : (sandpileKernel (by omega : (1 : ℤ) ≤ (n : ℤ))).Invariant μ) :
    μ = stationaryMeasure 1 (n : ℤ) (by omega) := by
  refine Measure.ext_of_singleton fun η ↦ ?_
  have h2n1_eq : (((n : ℤ) - 1 + 2 : ℤ) : ℝ) = (n : ℝ) + 1 := by
    push_cast
    ring
  by_cases hη : η ∈ recurrentSet 1 (n : ℤ)
  · rcases mem_recurrentSet_iff.mp hη with rfl | ⟨w, rfl⟩
    · have hfull := prop_concentration_on_full hn μ hμ
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← ENNReal.ofReal_toReal (measure_ne_top (stationaryMeasure 1 (n : ℤ) (by omega)) _)]
      congr 1
      change μ.real {fullStable 1 (n : ℤ)} =
        (stationaryMeasure 1 (n : ℤ) (by omega)).real {fullStable 1 (n : ℤ)}
      rw [stationaryMeasure_real_fullStable (by omega : (1 : ℤ) ≤ (n : ℤ)), h2n1_eq]
      exact hfull
    · have hvac := prop_vacant_stat hn μ hμ w
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← ENNReal.ofReal_toReal (measure_ne_top (stationaryMeasure 1 (n : ℤ) (by omega)) _)]
      congr 1
      change μ.real {vacantStable 1 (n : ℤ) w.1} =
        (stationaryMeasure 1 (n : ℤ) (by omega)).real {vacantStable 1 (n : ℤ) w.1}
      rw [stationaryMeasure_real_vacantStable (by omega : (1 : ℤ) ≤ (n : ℤ)) w, h2n1_eq]
      exact hvac
  · rw [invariant_apply_singleton_eq_zero_of_notMem (by omega : (1 : ℤ) ≤ (n : ℤ)) hμ hη,
      stationaryMeasure_apply_singleton_of_notMem (by omega : (1 : ℤ) ≤ (n : ℤ)) hη]

/-- **Uniqueness of the Stationary Distribution**: any invariant probability measure `μ` of the
stochastic sandpile Markov chain on `[[a, b]]` (`a ≤ b`) coincides with `stationaryMeasure a b hab`.
-/
theorem unique_stationaryMeasure {a b : ℤ} (hab : a ≤ b)
    (μ : Measure (StableConfig a b)) [IsProbabilityMeasure μ]
    (hμ : (sandpileKernel hab).Invariant μ) :
    μ = stationaryMeasure a b hab := by
  set n := (b - a + 1).toNat
  have hn : 1 ≤ n := by omega
  have hncast : (n : ℤ) = b - a + 1 := by omega
  have hprob_map : IsProbabilityMeasure (μ.map (shiftStable a b).symm) :=
    ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hinv_map : (sandpileKernel (by omega : (1 : ℤ) ≤ b - a + 1)).Invariant
      (μ.map (shiftStable a b).symm) :=
    (invariant_map_shiftStable_symm_iff hab μ).mpr hμ
  have hprob' : IsProbabilityMeasure (hncast.symm ▸ μ.map (shiftStable a b).symm) :=
    isProbabilityMeasure_one_cast hncast.symm _
  have hinv' : (sandpileKernel (by omega : (1 : ℤ) ≤ (n : ℤ))).Invariant
      (hncast.symm ▸ μ.map (shiftStable a b).symm) :=
    sandpileKernel_one_cast_invariant_symm hn hncast hinv_map
  have heq' :=
    unique_stationaryMeasure_one hn (hncast.symm ▸ μ.map (shiftStable a b).symm) hinv'
  have heq_map : μ.map (shiftStable a b).symm = stationaryMeasure 1 (b - a + 1) (by omega) :=
    (measure_one_cast_eq_of_symm hncast heq').trans (stationaryMeasure_one_cast hn hncast)
  rw [stationaryMeasure_eq_map_shiftStable hab, ← heq_map,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Equiv.self_comp_symm, Measure.map_id]

/-- **Theorem 1.1 (`(USS1)`)**: for `a < 0 < b`, the stationary distribution `μ^{stoch}_{a,b}`
assigns mass `1 / 2 + 1 / (2 * (|a| + b + 2))` to the full configuration `𝟙_{[[a,b]]}`. -/
theorem thm_main_USS1 {a b : ℤ} (ha : a < 0) (hb : 0 < b) :
    (stationaryMeasure a b (by omega)).real {fullStable a b} =
      1 / 2 + 1 / (2 * ((|a| : ℝ) + (b : ℝ) + 2)) := by
  rw [stationaryMeasure_real_fullStable]
  have habs : (|a| : ℝ) = -(a : ℝ) := by
    have : |a| = -a := abs_of_neg ha
    exact_mod_cast this
  rw [habs]
  push_cast
  ring

/-- **Theorem 1.1 (`(USS2)`)**: for `a < 0 < b` and every `j ∈ [[a, b]]`, the stationary
distribution `μ^{stoch}_{a,b}` assigns mass `1 / (2 * (|a| + b + 2))` to `𝟙_{[[a,b]]} - δ_j`. -/
theorem thm_main_USS2 {a b : ℤ} (ha : a < 0) (hb : 0 < b) (j : IntervalSite a b) :
    (stationaryMeasure a b (by omega)).real {vacantStable a b j.1} =
      1 / (2 * ((|a| : ℝ) + (b : ℝ) + 2)) := by
  rw [stationaryMeasure_real_vacantStable]
  have habs : (|a| : ℝ) = -(a : ℝ) := by
    have : |a| = -a := abs_of_neg ha
    exact_mod_cast this
  rw [habs]
  push_cast
  ring

end StationaryDistribution

/-! ### 2. Infinite Volume Limit (`(USS3)`) and Main Theorem -/

section InfiniteVolumeLimit

/-- A sandpile configuration `η : ℤ → ℤ` on the infinite integer line. -/
abbrev ZConfig : Type := ℤ → ℤ

/-- The full configuration `𝟙_ℤ` assigning `1` particle to every integer site. -/
def fullZConfig : ZConfig := fun _ ↦ 1

/-- Definitional expansion of `fullZConfig`. -/
theorem fullZConfig_def : fullZConfig = fun _ ↦ 1 := by rfl

/-- Evaluation of `fullZConfig` at any integer `x`. -/
@[simp, grind =] theorem fullZConfig_apply (x : ℤ) : fullZConfig x = 1 := by rfl

/-- The Dirac probability measure `δ_{𝟙_ℤ}` concentrated on `fullZConfig`. -/
noncomputable def diracFullZConfig : Measure ZConfig := Measure.dirac fullZConfig

/-- Cylinder event `{η ∈ StableConfig a b | ∀ x ∈ A ∩ [[a, b]], η x = s x}` on `[[a, b]]`. -/
def cylinderEvent (a b : ℤ) (A : Finset ℤ) (s : ℤ → ℤ) : Set (StableConfig a b) :=
  {η | ∀ x ∈ A, ∀ hx : x ∈ Finset.Icc a b, η.1 ⟨x, hx⟩ = s x}

/-- Cylinder event `{η : ℤ → ℤ | ∀ x ∈ A, η x = s x}` on `ℤ`. -/
def zCylinderEvent (A : Finset ℤ) (s : ℤ → ℤ) : Set ZConfig :=
  {η | ∀ x ∈ A, η x = s x}

private theorem measurableSet_zCylinderEvent (A : Finset ℤ) (s : ℤ → ℤ) :
    MeasurableSet (zCylinderEvent A s) := by
  have heq : zCylinderEvent A s = ⋂ x ∈ A, (fun η : ZConfig ↦ η x) ⁻¹' {s x} := by
    ext η
    simp [zCylinderEvent]
  rw [heq]
  exact Finset.measurableSet_biInter A fun x _ ↦
    (measurable_pi_apply x) (MeasurableSet.singleton (s x))

/-- Uniform weak convergence `lim_{[[a, b]] ↑ ℤ} μ^{stoch}_{a,b} = μ` of finite-volume stationary
distributions to a measure `μ` on `ℤ → ℤ` via finite-dimensional cylinder marginals. -/
def TendstoUniformWeak (μ : Measure ZConfig) : Prop :=
  ∀ (a b : ℕ → ℤ) (hab : ∀ n, a n < 0 ∧ 0 < b n),
    Tendsto a atTop atBot →
    Tendsto b atTop atTop →
    ∀ (A : Finset ℤ) (s : ℤ → ℤ),
      Tendsto
        (fun n ↦ (stationaryMeasure (a n) (b n) (by have := hab n; omega)).real
          (cylinderEvent (a n) (b n) A s))
        atTop
        (nhds (μ.real (zCylinderEvent A s)))

private theorem stationaryMeasure_real_cylinder_full {a b : ℤ} (ha : a < 0) (hb : 0 < b)
    (A : Finset ℤ) (hA : ∀ x ∈ A, x ∈ Finset.Icc a b) :
    (stationaryMeasure a b (by omega)).real (cylinderEvent a b A (fun _ ↦ 1)) =
      1 - (A.card : ℝ) / (2 * ((|a| : ℝ) + (b : ℝ) + 2)) := by
  have hab : a ≤ b := by omega
  let E : Set (StableConfig a b) := cylinderEvent a b A (fun _ ↦ 1)
  have hE_meas : MeasurableSet E := MeasurableSet.of_discrete
  have hprob : (stationaryMeasure a b hab).real E + (stationaryMeasure a b hab).real Eᶜ = 1 := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hE_meas, measure_univ, ENNReal.toReal_one]
  let V_A : Finset (StableConfig a b) := A.image (fun x ↦ vacantStable a b x)
  have hcompl_inter : Eᶜ ∩ recurrentSet a b = (V_A : Set (StableConfig a b)) := by
    ext η
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, E, cylinderEvent, Set.mem_ofPred_eq,
      not_forall, mem_recurrentSet_iff, V_A, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨x, hxA, hx_icc, hne⟩, rfl | ⟨j, rfl⟩⟩
      · simp at hne
      · by_cases hxj : x = j.1
        · exact ⟨x, hxA, by rw [hxj]⟩
        · exfalso
          apply hne
          simp [vacantStable_val, hxj]
    · rintro ⟨x, hxA, rfl⟩
      refine ⟨⟨x, hxA, hA x hxA, ?_⟩, Or.inr ⟨⟨x, hA x hxA⟩, rfl⟩⟩
      simp [vacantStable_val]
  have hcompl_eq : (stationaryMeasure a b hab).real Eᶜ =
      (stationaryMeasure a b hab).real (V_A : Set (StableConfig a b)) := by
    rw [Measure.real, Measure.real]
    congr 1
    have hsplit := measure_inter_add_sdiff Eᶜ (measurableSet_recurrentSet a b)
      (μ := stationaryMeasure a b hab)
    have hdiff0 : stationaryMeasure a b hab (Eᶜ \ recurrentSet a b) = 0 :=
      le_antisymm ((measure_mono (Set.sdiff_subset_compl _ _)).trans
        (stationaryMeasure_compl_recurrentSet hab).le) zero_le
    rw [hdiff0, add_zero, hcompl_inter] at hsplit
    exact hsplit.symm
  have hVA_real :
      (stationaryMeasure a b hab).real (V_A : Set (StableConfig a b)) =
        (A.card : ℝ) / (2 * ((|a| : ℝ) + (b : ℝ) + 2)) := by
    have hunion :
        (V_A : Set (StableConfig a b)) = ⋃ x ∈ V_A, ({x} : Set (StableConfig a b)) := by
      ext η
      simp
    rw [Measure.real, hunion,
      measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    have hinj : Set.InjOn (fun x : ℤ ↦ vacantStable a b x) (A : Set ℤ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      let h1 : IntervalSite a b := ⟨x₁, hA x₁ hx₁⟩
      let h2 : IntervalSite a b := ⟨x₂, hA x₂ hx₂⟩
      exact congrArg (fun v : IntervalSite a b ↦ v.1)
        (vacantStable_inj (j₁ := h1) (j₂ := h2) heq)
    rw [Finset.sum_image hinj]
    have hterm : ∀ x ∈ A, ((stationaryMeasure a b hab) {vacantStable a b x}).toReal =
        1 / (2 * ((|a| : ℝ) + (b : ℝ) + 2)) := fun x hxA ↦
      thm_main_USS2 ha hb ⟨x, hA x hxA⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  linarith

private theorem tendsto_inv_norm_zero {a b : ℕ → ℤ}
    (hab : ∀ n, a n < 0 ∧ 0 < b n)
    (ha_lim : Tendsto a atTop atBot) (hb_lim : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ 1 / (2 * ((|a n| : ℝ) + (b n : ℝ) + 2))) atTop (nhds 0) := by
  have hden_lim : Tendsto (fun n ↦ 2 * ((|a n| : ℝ) + (b n : ℝ) + 2)) atTop atTop := by
    have hb_real : Tendsto (fun n ↦ (b n : ℝ)) atTop atTop :=
      tendsto_intCast_atTop_atTop.comp hb_lim
    have ha_real : Tendsto (fun n ↦ (|a n| : ℝ)) atTop atTop := by
      rw [tendsto_atTop]
      intro C
      obtain ⟨N, hN⟩ := exists_nat_ge C
      filter_upwards [ha_lim.eventually (eventually_le_atBot (-(N : ℤ)))] with n ha
      have h1 : (N : ℝ) ≤ (|a n| : ℝ) := by
        have : (N : ℤ) ≤ |a n| := by
          rw [abs_of_neg (hab n).1]
          omega
        exact_mod_cast this
      exact hN.trans h1
    have hsum : Tendsto (fun n ↦ (|a n| : ℝ) + (b n : ℝ)) atTop atTop := by
      have _ := ha_real
      exact tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_left (abs_nonneg _)) hb_real
    have hplus : Tendsto (fun n ↦ (|a n| : ℝ) + (b n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)) hsum
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hplus
  exact (tendsto_inv_atTop_zero.comp hden_lim).congr fun _ ↦ (one_div _).symm

private theorem eventually_subset_Icc {a b : ℕ → ℤ}
    (ha_lim : Tendsto a atTop atBot) (hb_lim : Tendsto b atTop atTop) (A : Finset ℤ) :
    ∀ᶠ n in atTop, ∀ x ∈ A, x ∈ Finset.Icc (a n) (b n) := by
  rw [Finset.eventually_all]
  intro x _
  filter_upwards [ha_lim.eventually (eventually_le_atBot x),
    hb_lim.eventually (eventually_ge_atTop x)] with n ha hx
  exact Finset.mem_Icc.mpr ⟨ha, hx⟩

/-- **Cylinder Convergence to `δ_{𝟙_ℤ}`**: for all sequences `a_n → -∞`, `b_n → +∞`
(`a_n < 0 < b_n`), every finite subset `A ⊆ ℤ`, and every configuration `s : ℤ → ℤ`, the cylinder
probability `(μ^{stoch}_{a_n,b_n})(η|_A = s|_A)` converges to `δ_{𝟙_ℤ}(η|_A = s|_A)`. -/
theorem tendsto_stationaryMeasure_cylinder (a b : ℕ → ℤ)
    (hab : ∀ n, a n < 0 ∧ 0 < b n)
    (ha_lim : Tendsto a atTop atBot) (hb_lim : Tendsto b atTop atTop)
    (A : Finset ℤ) (s : ℤ → ℤ) :
    Tendsto
      (fun n ↦ (stationaryMeasure (a n) (b n) (by have := hab n; omega)).real
        (cylinderEvent (a n) (b n) A s))
      atTop
      (nhds (diracFullZConfig.real (zCylinderEvent A s))) := by
  have hinv := tendsto_inv_norm_zero hab ha_lim hb_lim
  by_cases hs1 : ∀ x ∈ A, s x = 1
  · have hdirac : diracFullZConfig.real (zCylinderEvent A s) = 1 := by
      have hmem : fullZConfig ∈ zCylinderEvent A s := fun x hxA ↦ (hs1 x hxA).symm
      rw [diracFullZConfig, Measure.real,
        Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one]
    rw [hdirac]
    have hev : ∀ᶠ n in atTop,
        (stationaryMeasure (a n) (b n) (by have := hab n; omega)).real
          (cylinderEvent (a n) (b n) A s) =
          1 - (A.card : ℝ) * (1 / (2 * ((|a n| : ℝ) + (b n : ℝ) + 2))) := by
      filter_upwards [eventually_subset_Icc ha_lim hb_lim A] with n hA
      have hcyl : cylinderEvent (a n) (b n) A s = cylinderEvent (a n) (b n) A (fun _ ↦ 1) := by
        ext η
        simp only [cylinderEvent, Set.mem_ofPred_eq]
        exact ⟨fun h x hxA hx_icc ↦ (h x hxA hx_icc).trans (hs1 x hxA),
          fun h x hxA hx_icc ↦ (h x hxA hx_icc).trans (hs1 x hxA).symm⟩
      rw [hcyl, stationaryMeasure_real_cylinder_full (hab n).1 (hab n).2 A hA, mul_one_div]
    have hlim : Tendsto
        (fun n ↦ 1 - (A.card : ℝ) * (1 / (2 * ((|a n| : ℝ) + (b n : ℝ) + 2))))
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul (A.card : ℝ))
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  · push Not at hs1
    obtain ⟨x₀, hx₀A, hx₀_ne⟩ := hs1
    have hdirac : diracFullZConfig.real (zCylinderEvent A s) = 0 := by
      have hnotmem : fullZConfig ∉ zCylinderEvent A s := fun h ↦ hx₀_ne (h x₀ hx₀A).symm
      rw [diracFullZConfig, Measure.real,
        Measure.dirac_apply' _ (measurableSet_zCylinderEvent A s),
        Set.indicator_of_notMem hnotmem, ENNReal.toReal_zero]
    rw [hdirac]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_subset_Icc ha_lim hb_lim A] with n hA
    have hab_n : a n ≤ b n := by have := hab n; omega
    let E := cylinderEvent (a n) (b n) A s
    have hE_meas : MeasurableSet E := MeasurableSet.of_discrete
    have hsub : E ∩ recurrentSet (a n) (b n) ⊆ {vacantStable (a n) (b n) x₀} := by
      intro η ⟨hηE, hηR⟩
      rcases mem_recurrentSet_iff.mp hηR with rfl | ⟨j, rfl⟩
      · exfalso
        have h1 := hηE x₀ hx₀A (hA x₀ hx₀A)
        simp [fullStable_val] at h1
        exact hx₀_ne h1.symm
      · by_cases hxj : x₀ = j.1
        · simp [hxj]
        · exfalso
          have h1 := hηE x₀ hx₀A (hA x₀ hx₀A)
          simp [vacantStable_val, hxj] at h1
          exact hx₀_ne h1.symm
    have hsplit := measure_inter_add_sdiff E (measurableSet_recurrentSet (a n) (b n))
      (μ := stationaryMeasure (a n) (b n) hab_n)
    have hdiff0 : stationaryMeasure (a n) (b n) hab_n (E \ recurrentSet (a n) (b n)) = 0 :=
      le_antisymm ((measure_mono (Set.sdiff_subset_compl _ _)).trans
        (stationaryMeasure_compl_recurrentSet hab_n).le) zero_le
    rw [hdiff0, add_zero] at hsplit
    have hle_enn : stationaryMeasure (a n) (b n) hab_n E ≤
        stationaryMeasure (a n) (b n) hab_n {vacantStable (a n) (b n) x₀} := by
      rw [← hsplit]
      exact measure_mono hsub
    calc
      (stationaryMeasure (a n) (b n) hab_n).real E
          ≤ (stationaryMeasure (a n) (b n) hab_n).real {vacantStable (a n) (b n) x₀} :=
        ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
      _ = 1 / (2 * ((|a n| : ℝ) + (b n : ℝ) + 2)) :=
        thm_main_USS2 (hab n).1 (hab n).2 ⟨x₀, hA x₀ hx₀A⟩

/-- **Theorem 1.1 (`(USS3)`)**: the infinite volume limit of the stationary distributions
`μ^{stoch}_{a,b}` exists in the uniform weak sense and equals `δ_{𝟙_ℤ}`. -/
theorem thm_main_USS3 : TendstoUniformWeak diracFullZConfig :=
  fun a b hab ha_lim hb_lim A s ↦ tendsto_stationaryMeasure_cylinder a b hab ha_lim hb_lim A s

/-- **Theorem 1.1 (Main Theorem)**: for `a < 0 < b`, the stationary distribution `μ^{stoch}_{a,b}`
of the stochastic sandpile Markov chain with uniform toppling rule on `[[a, b]]` satisfies
`(USS1)`, `(USS2)`, and `(USS3)`. -/
theorem thm_main :
    (∀ {a b : ℤ} (ha : a < 0) (hb : 0 < b),
      (stationaryMeasure a b (by omega)).real {fullStable a b} =
        1 / 2 + 1 / (2 * ((|a| : ℝ) + (b : ℝ) + 2))) ∧
    (∀ {a b : ℤ} (ha : a < 0) (hb : 0 < b) (j : IntervalSite a b),
      (stationaryMeasure a b (by omega)).real {vacantStable a b j.1} =
        1 / (2 * ((|a| : ℝ) + (b : ℝ) + 2))) ∧
    TendstoUniformWeak diracFullZConfig :=
  ⟨fun ha hb ↦ thm_main_USS1 ha hb, fun ha hb j ↦ thm_main_USS2 ha hb j, thm_main_USS3⟩

end InfiniteVolumeLimit

end Papers.arxiv_2603_16304
