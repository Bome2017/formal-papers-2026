module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "Anticoncentration of Random
   Sums in $\mathbb{Z}_p$", arXiv:2602.16595 (v1), https://arxiv.org/abs/2602.16595. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Shared Definitions and Discrete Sum-Probability Infrastructure

This module develops the shared probability and combinatorics infrastructure for sums of
independent random variables in `ℤ`, `ℝ`, and `ZMod k`, formalizing the standing setup of
Simone Costa, *Anticoncentration of Random Sums in $\mathbb{Z}_p$* (`arXiv:2602.16595v1`) under
standard Lean axioms:

1. **Centered arithmetic progressions and the Leader–Radcliffe mode** (`centeredProgression`,
   `leaderRadcliffeMode`): the symmetric progression `{-(n - 1) / 2, ..., (n - 1) / 2} ⊆ ℝ` of
   cardinality `n` and its mode `0` (when `ℓ` is even or `n` is odd) or `-1 / 2` (when `ℓ` is
   odd and `n` is even).
2. **Tuple-counting reduction for independent uniform random variables** (`tupleSumCount`,
   `measureReal_sum_eq_card_div_of_uniformOn`): for mutually independent random variables
   `Y : Fin ℓ → Ω → α` on any probability space `(Ω, P)` whose marginals equal `uniformOn A` on
   a nonempty finite set `A : Finset α` (`[MeasurableSingletonClass α]`), the point mass
   `P.real {ω | ∑ i, Y i ω = x}` equals `tupleSumCount A ℓ x / |A| ^ ℓ`.
3. **Canonical finite product-space realizations** (`uniformTupleMeasure`, `uniformTupleCoord`):
   concrete probability spaces realizing `ℓ` independent uniform variables on any nonempty finite
   set `A`, providing non-vacuous witnesses across `ℤ`, `ℝ`, and `ZMod k`.
4. **Discrete convolution identities on finite abelian groups** (`measureReal_add_eq_sum_mul`,
   `measureReal_sum_three_inter_eq`, `measureReal_sum_three_le_inter_add_compl`,
   `measureReal_sum_three_compl_le`): exact convolution and conditioning bounds for sums of
   independent discrete random variables.

## Main declarations

* `Papers.arxiv_2602_16595.centeredProgression`,
  `Papers.arxiv_2602_16595.leaderRadcliffeMode`
* `Papers.arxiv_2602_16595.tupleSumFinset`,
  `Papers.arxiv_2602_16595.tupleSumCount`,
  `Papers.arxiv_2602_16595.measureReal_sum_eq_card_div_of_uniformOn`
* `Papers.arxiv_2602_16595.uniformTupleMeasure`,
  `Papers.arxiv_2602_16595.uniformTupleCoord`,
  `Papers.arxiv_2602_16595.isProbabilityMeasure_uniformTupleMeasure`,
  `Papers.arxiv_2602_16595.iIndepFun_uniformTupleCoord`,
  `Papers.arxiv_2602_16595.map_uniformTupleCoord`
* `Papers.arxiv_2602_16595.measureReal_add_eq_sum_mul`,
  `Papers.arxiv_2602_16595.measureReal_sum_three_inter_eq`,
  `Papers.arxiv_2602_16595.measureReal_sum_three_le_inter_add_compl`,
  `Papers.arxiv_2602_16595.measureReal_sum_three_compl_le`

## Source correspondence

* `Anticoncentration.tex`, lines 131–138 (`\label{LRthm}` setup):
  `centeredProgression`, `leaderRadcliffeMode`, `measureReal_sum_eq_card_div_of_uniformOn`.
* `Anticoncentration.tex`, lines 161–163,
  lines 320–322, lines 348–355, lines 406–413, lines 442–470:
  `measureReal_add_eq_sum_mul`, `measureReal_sum_three_inter_eq`,
  `measureReal_sum_three_le_inter_add_compl`, `measureReal_sum_three_compl_le`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 2 statement notes).
-/

public section

namespace Papers.arxiv_2602_16595

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ### 1. Centered Arithmetic Progression and Mode Point -/

/-- The centered arithmetic progression `{-(n - 1) / 2, ..., (n - 1) / 2}` in `ℝ` of size `n`,
obtained as `{j - (n - 1) / 2 | j ∈ {0, ..., n - 1}}`. -/
noncomputable def centeredProgression (n : ℕ) : Finset ℝ :=
  (Finset.range n).image fun j : ℕ ↦ (j : ℝ) - ((n : ℝ) - 1) / 2

theorem centeredProgression_def (n : ℕ) :
    centeredProgression n = (Finset.range n).image fun j : ℕ ↦ (j : ℝ) - ((n : ℝ) - 1) / 2 := by
  rfl

@[simp]
theorem mem_centeredProgression_iff {n : ℕ} {x : ℝ} :
    x ∈ centeredProgression n ↔ ∃ j < n, (j : ℝ) - ((n : ℝ) - 1) / 2 = x := by
  simp [centeredProgression]

@[simp]
theorem card_centeredProgression (n : ℕ) : (centeredProgression n).card = n := by
  rw [centeredProgression, Finset.card_image_of_injective]
  · exact Finset.card_range n
  · intro i j hij
    exact Nat.cast_injective (R := ℝ) (by linarith)

theorem centeredProgression_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (centeredProgression n).Nonempty := by
  rw [← Finset.card_pos, card_centeredProgression]
  omega

/-- The mode value `M` of the `ℓ`-fold sum of variables uniform on `centeredProgression n`:
`0` if `ℓ` is even or `n` is odd, and `-1 / 2` otherwise. -/
noncomputable def leaderRadcliffeMode (n ℓ : ℕ) : ℝ :=
  if ℓ % 2 = 0 ∨ n % 2 = 1 then 0 else -(1 / 2 : ℝ)

theorem leaderRadcliffeMode_def (n ℓ : ℕ) :
    leaderRadcliffeMode n ℓ = if ℓ % 2 = 0 ∨ n % 2 = 1 then 0 else -(1 / 2 : ℝ) := by
  rfl

@[simp]
theorem leaderRadcliffeMode_of_even_len {n ℓ : ℕ} (hℓ : ℓ % 2 = 0) :
    leaderRadcliffeMode n ℓ = 0 := by
  simp [leaderRadcliffeMode, hℓ]

@[simp]
theorem leaderRadcliffeMode_of_odd_card {n ℓ : ℕ} (hn : n % 2 = 1) :
    leaderRadcliffeMode n ℓ = 0 := by
  simp [leaderRadcliffeMode, hn]

theorem leaderRadcliffeMode_of_odd_len_even_card {n ℓ : ℕ} (hℓ : ℓ % 2 = 1) (hn : n % 2 = 0) :
    leaderRadcliffeMode n ℓ = -(1 / 2 : ℝ) := by
  rw [leaderRadcliffeMode, ite_eq_right_iff]
  rintro (h1 | h2) <;> omega

theorem leaderRadcliffeMode_eq_floor_sub (n ℓ : ℕ) (hn : 1 ≤ n) :
    leaderRadcliffeMode n ℓ =
      ((ℓ * (n - 1) / 2 : ℕ) : ℝ) - (ℓ : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [← hn1]
  rcases Nat.even_or_odd ℓ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 = 0 := by omega
    rw [leaderRadcliffeMode_of_even_len hmod]
    have hmul : (k + k) * (n - 1) = 2 * (k * (n - 1)) := by ring
    have hdiv : (k + k) * (n - 1) / 2 = k * (n - 1) := by
      rw [hmul, Nat.mul_div_right _ (by positivity)]
    rw [hdiv]
    push_cast
    ring
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : 1 ≤ m := by omega
      have hℓ_odd : (2 * k + 1) % 2 = 1 := by omega
      have hn_even : (m + m) % 2 = 0 := by omega
      rw [leaderRadcliffeMode_of_odd_len_even_card hℓ_odd hn_even]
      have hsub : m + m - 1 = 2 * (m - 1) + 1 := by omega
      have hmul : (2 * k + 1) * (2 * (m - 1) + 1) =
          1 + 2 * ((2 * k + 1) * (m - 1) + k) := by ring
      have hdiv : (2 * k + 1) * (m + m - 1) / 2 =
          (2 * k + 1) * (m - 1) + k := by
        rw [hsub, hmul, Nat.add_mul_div_left _ _ (by positivity)]
        simp
      rw [hdiv, hsub]
      push_cast
      ring
    · have hn_odd : (2 * m + 1) % 2 = 1 := by omega
      rw [leaderRadcliffeMode_of_odd_card hn_odd]
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      have hmul : (2 * k + 1) * (2 * m) = 2 * ((2 * k + 1) * m) := by ring
      have hdiv : (2 * k + 1) * (2 * m + 1 - 1) / 2 = (2 * k + 1) * m := by
        rw [hsub, hmul, Nat.mul_div_right _ (by positivity)]
      rw [hdiv, hsub]
      push_cast
      ring

/-! ### 2. Tuple Solution Sets and Independent Uniform Sum Reduction -/

/-- The finite set of tuples `a : Fin ℓ → α` with entries in `A` summing to `x`. -/
def tupleSumFinset {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (A : Finset α) (ℓ : ℕ) (x : α) : Finset (Fin ℓ → α) :=
  (Fintype.piFinset fun _ : Fin ℓ ↦ A).filter fun a ↦ ∑ i : Fin ℓ, a i = x

theorem tupleSumFinset_def {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (A : Finset α) (ℓ : ℕ) (x : α) :
    tupleSumFinset A ℓ x =
      (Fintype.piFinset fun _ : Fin ℓ ↦ A).filter fun a ↦ ∑ i : Fin ℓ, a i = x := by
  rfl

@[simp]
theorem mem_tupleSumFinset_iff {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {A : Finset α} {ℓ : ℕ} {x : α} {a : Fin ℓ → α} :
    a ∈ tupleSumFinset A ℓ x ↔ (∀ i : Fin ℓ, a i ∈ A) ∧ ∑ i : Fin ℓ, a i = x := by
  simp [tupleSumFinset]

/-- Number of `ℓ`-tuples in `A ^ ℓ` whose coordinates sum to `x` (without requiring a
`[DecidableEq α]` instance at call sites such as `α = ℝ`). -/
noncomputable def tupleSumCount {α : Type*} [AddCommMonoid α]
    (A : Finset α) (ℓ : ℕ) (x : α) : ℕ := by
  classical
  exact ((Fintype.piFinset fun _ : Fin ℓ ↦ A).filter fun a ↦ ∑ i : Fin ℓ, a i = x).card

theorem tupleSumCount_eq_card_tupleSumFinset {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (A : Finset α) (ℓ : ℕ) (x : α) :
    tupleSumCount A ℓ x = (tupleSumFinset A ℓ x).card := by
  rw [tupleSumCount, tupleSumFinset]
  congr 1
  ext a
  simp

private lemma measurableSet_finset_of_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (A : Finset α) : MeasurableSet (A : Set α) :=
  A.finite_toSet.measurableSet

private lemma measure_preimage_singleton_of_map_uniformOn {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} {Y : Ω → α} {A : Finset α}
    (hY : AEMeasurable Y P) (hmap : P.map Y = uniformOn (A : Set α)) {a : α} (ha : a ∈ A) :
    P (Y ⁻¹' {a}) = (A.card : ℝ≥0∞)⁻¹ := by
  rw [← Measure.map_apply_of_aemeasurable hY (measurableSet_singleton a), hmap,
    Finset.uniformOn_coe_finset_apply_singleton]
  simp [ha]

private lemma ae_mem_of_map_uniformOn {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω}
    {Y : Ω → α} {A : Finset α} (hA : A.Nonempty) (hY : AEMeasurable Y P)
    (hmap : P.map Y = uniformOn (A : Set α)) :
    ∀ᵐ ω ∂P, Y ω ∈ A := by
  rw [ae_iff]
  have hcompl : {ω | Y ω ∉ A} = Y ⁻¹' (A : Set α)ᶜ := rfl
  rw [hcompl, ← Measure.map_apply_of_aemeasurable hY (measurableSet_finset_of_singleton A).compl,
    hmap]
  have : IsProbabilityMeasure (uniformOn (A : Set α)) :=
    isProbabilityMeasure_uniformOn A.finite_toSet (Finset.coe_nonempty.mpr hA)
  have huniv : uniformOn (A : Set α) (A : Set α) = 1 :=
    uniformOn_self A.finite_toSet (Finset.coe_nonempty.mpr hA)
  rw [prob_compl_eq_one_sub (measurableSet_finset_of_singleton A), huniv, tsub_self]

/-- **Tuple-counting formula for sums of independent uniform random variables**: if
`Y : Fin ℓ → Ω → α` are mutually independent on `(Ω, P)` and each `Y i` has law `uniformOn A`
for a nonempty `A : Finset α`, then `P.real {ω | ∑ i, Y i ω = x}` equals
`tupleSumCount A ℓ x / |A| ^ ℓ`. -/
theorem measureReal_sum_eq_card_div_of_uniformOn {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [AddCommMonoid α]
    {P : Measure Ω} {A : Finset α} (hA : A.Nonempty) {ℓ : ℕ}
    {Y : Fin ℓ → Ω → α} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set α)) (x : α) :
    P.real {ω | ∑ i : Fin ℓ, Y i ω = x} =
      (tupleSumCount A ℓ x : ℝ) / (A.card : ℝ) ^ ℓ := by
  classical
  let Y' : Fin ℓ → Ω → α := fun i ↦ (hY i).mk (Y i)
  have hY'_meas : ∀ i, Measurable (Y' i) := fun i ↦ (hY i).measurable_mk
  have hY'_ae : ∀ i, Y i =ᵐ[P] Y' i := fun i ↦ (hY i).ae_eq_mk
  have hind' : iIndepFun Y' P := hind.congr hY'_ae
  have hmap' : ∀ i, P.map (Y' i) = uniformOn (A : Set α) := fun i ↦ by
    rw [← Measure.map_congr (hY'_ae i)]
    exact hmap i
  have hall_eq : ∀ᵐ ω ∂P, ∀ i : Fin ℓ, Y i ω = Y' i ω :=
    ae_all_iff.mpr hY'_ae
  have hall_mem : ∀ᵐ ω ∂P, ∀ i : Fin ℓ, Y' i ω ∈ A :=
    ae_all_iff.mpr fun i ↦ ae_mem_of_map_uniformOn hA (hY'_meas i).aemeasurable (hmap' i)
  let S : Finset (Fin ℓ → α) := tupleSumFinset A ℓ x
  let cell : (Fin ℓ → α) → Set Ω := fun a ↦ ⋂ i ∈ (Finset.univ : Finset (Fin ℓ)), Y' i ⁻¹' {a i}
  have hset_ae :
      ({ω | ∑ i : Fin ℓ, Y i ω = x} : Set Ω) =ᵐ[P] ⋃ a ∈ S, cell a := by
    filter_upwards [hall_eq, hall_mem] with ω hω_eq hω_mem
    simp only [Set.mem_iUnion, exists_prop, S, mem_tupleSumFinset_iff, cell,
      Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hsum
      refine ⟨fun i ↦ Y' i ω, ⟨hω_mem, ?_⟩, fun _ ↦ rfl⟩
      simpa [← hω_eq] using hsum
    · rintro ⟨a, ⟨_, hsum⟩, ha⟩
      calc
        ∑ i : Fin ℓ, Y i ω = ∑ i : Fin ℓ, Y' i ω := Finset.sum_congr rfl fun i _ ↦ hω_eq i
        _ = ∑ i : Fin ℓ, a i := Finset.sum_congr rfl fun i _ ↦ ha i
        _ = x := hsum
  have hcell_meas : ∀ a : Fin ℓ → α, MeasurableSet (cell a) := fun a ↦
    Finset.measurableSet_biInter _ fun i _ ↦ (hY'_meas i) (measurableSet_singleton (a i))
  have hind_mul := (iIndepFun_iff_measure_inter_preimage_eq_mul).mp hind'
  have hcell_prob : ∀ a ∈ S, P (cell a) = ((A.card : ℝ≥0∞) ^ ℓ)⁻¹ := by
    intro a ha
    have haA : ∀ i, a i ∈ A := (mem_tupleSumFinset_iff.mp ha).1
    rw [hind_mul Finset.univ (sets := fun i ↦ {a i}) (fun i _ ↦ measurableSet_singleton (a i))]
    have hprod : ∏ i ∈ (Finset.univ : Finset (Fin ℓ)), P (Y' i ⁻¹' {a i}) =
        ∏ _i ∈ (Finset.univ : Finset (Fin ℓ)), (A.card : ℝ≥0∞)⁻¹ :=
      Finset.prod_congr rfl fun i _ ↦
        measure_preimage_singleton_of_map_uniformOn (hY'_meas i).aemeasurable (hmap' i) (haA i)
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
  have hdisj : (S : Set (Fin ℓ → α)).PairwiseDisjoint cell := by
    intro a₁ _ a₂ _ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (funext fun i ↦ ?_)
    simp only [cell, Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_preimage,
      Set.mem_singleton_iff] at h₁ h₂
    exact (h₁ i).symm.trans (h₂ i)
  have hmeas_eq : P {ω | ∑ i : Fin ℓ, Y i ω = x} =
      (S.card : ℝ≥0∞) * ((A.card : ℝ≥0∞) ^ ℓ)⁻¹ := by
    rw [measure_congr hset_ae, measure_biUnion_finset hdisj fun a _ ↦ hcell_meas a,
      Finset.sum_congr rfl hcell_prob, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : S.card = tupleSumCount A ℓ x := by
    dsimp [S]
    rw [tupleSumCount_eq_card_tupleSumFinset]
  rw [Measure.real, hmeas_eq, hcard_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, div_eq_mul_inv]

/-! ### 3. Canonical Product-Space Realization -/

/-- Canonical finite product measure on `Fin ℓ → α` with i.i.d. `uniformOn A` coordinates. -/
noncomputable def uniformTupleMeasure {α : Type*} [MeasurableSpace α]
    (A : Finset α) (ℓ : ℕ) : Measure (Fin ℓ → α) :=
  Measure.pi fun _ : Fin ℓ ↦ uniformOn (A : Set α)

theorem uniformTupleMeasure_def {α : Type*} [MeasurableSpace α]
    (A : Finset α) (ℓ : ℕ) :
    uniformTupleMeasure A ℓ = Measure.pi fun _ : Fin ℓ ↦ uniformOn (A : Set α) := by
  rfl

/-- Coordinate projection random variables on `Fin ℓ → α`. -/
def uniformTupleCoord {α : Type*} (ℓ : ℕ) (i : Fin ℓ) (ω : Fin ℓ → α) : α :=
  ω i

@[simp]
theorem uniformTupleCoord_apply {α : Type*} (ℓ : ℕ) (i : Fin ℓ) (ω : Fin ℓ → α) :
    uniformTupleCoord ℓ i ω = ω i := by
  rfl

/-- `uniformTupleMeasure A ℓ` is a probability measure whenever `A` is nonempty. -/
theorem isProbabilityMeasure_uniformTupleMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {A : Finset α} (hA : A.Nonempty) (ℓ : ℕ) :
    IsProbabilityMeasure (uniformTupleMeasure A ℓ) := by
  have : IsProbabilityMeasure (uniformOn (A : Set α)) :=
    isProbabilityMeasure_uniformOn A.finite_toSet (Finset.coe_nonempty.mpr hA)
  rw [uniformTupleMeasure_def]
  infer_instance

/-- Coordinate projections are mutually independent under `uniformTupleMeasure A ℓ`. -/
theorem iIndepFun_uniformTupleCoord {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {A : Finset α} (hA : A.Nonempty) (ℓ : ℕ) :
    iIndepFun (uniformTupleCoord (α := α) ℓ) (uniformTupleMeasure A ℓ) := by
  have : IsProbabilityMeasure (uniformOn (A : Set α)) :=
    isProbabilityMeasure_uniformOn A.finite_toSet (Finset.coe_nonempty.mpr hA)
  rw [uniformTupleMeasure_def]
  exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- Each coordinate projection under `uniformTupleMeasure A ℓ` has marginal `uniformOn A`. -/
theorem map_uniformTupleCoord {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {A : Finset α} (hA : A.Nonempty) (ℓ : ℕ) (i : Fin ℓ) :
    (uniformTupleMeasure A ℓ).map (uniformTupleCoord ℓ i) = uniformOn (A : Set α) := by
  have : IsProbabilityMeasure (uniformOn (A : Set α)) :=
    isProbabilityMeasure_uniformOn A.finite_toSet (Finset.coe_nonempty.mpr hA)
  rw [uniformTupleMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin ℓ ↦ uniformOn (A : Set α)) i).map_eq

/-! ### 4. Discrete Convolution Identities on Finite Abelian Groups -/

/-- **Two-variable discrete convolution formula**: for independent `P`-a.e. measurable random
variables `U, V : Ω → G` taking values in a finite discrete additive commutative group `G`,
`P.real {ω | U ω + V ω = x} = ∑ v : G, P.real {ω | U ω = x - v} * P.real {ω | V ω = v}`. -/
theorem measureReal_add_eq_sum_mul {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] [AddCommGroup G] [Fintype G]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → G}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hind : IndepFun U V P) (x : G) :
    P.real {ω | U ω + V ω = x} =
      ∑ v : G, P.real {ω | U ω = x - v} * P.real {ω | V ω = v} := by
  let U' : Ω → G := hU.mk U
  let V' : Ω → G := hV.mk V
  have hU'_meas : Measurable U' := hU.measurable_mk
  have hV'_meas : Measurable V' := hV.measurable_mk
  have hU'_ae : U =ᵐ[P] U' := hU.ae_eq_mk
  have hV'_ae : V =ᵐ[P] V' := hV.ae_eq_mk
  have hind' : IndepFun U' V' P := hind.congr hU'_ae hV'_ae
  have hset_ae : ({ω | U ω + V ω = x} : Set Ω) =ᵐ[P]
      ⋃ v ∈ (Finset.univ : Finset G), (U' ⁻¹' {x - v} ∩ V' ⁻¹' {v}) := by
    filter_upwards [hU'_ae, hV'_ae] with ω hωU hωV
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hωU, hωV]
    exact ⟨fun h ↦ ⟨V' ω, eq_sub_of_add_eq h, rfl⟩,
      fun ⟨v, hu, hv⟩ ↦ by rw [hu, hv, sub_add_cancel]⟩
  have hdisj : ((Finset.univ : Finset G) : Set G).PairwiseDisjoint
      fun v ↦ (U' ⁻¹' {x - v} ∩ V' ⁻¹' {v} : Set Ω) := by
    intro v₁ _ v₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  have hmeas : ∀ v : G, MeasurableSet (U' ⁻¹' {x - v} ∩ V' ⁻¹' {v} : Set Ω) := fun v ↦
    (hU'_meas (measurableSet_singleton (x - v))).inter (hV'_meas (measurableSet_singleton v))
  have hp_eq : P {ω | U ω + V ω = x} =
      ∑ v : G, P (U' ⁻¹' {x - v}) * P (V' ⁻¹' {v}) := by
    rw [measure_congr hset_ae, measure_biUnion_finset hdisj fun v _ ↦ hmeas v]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact hind'.measure_inter_preimage_eq_mul {x - v} {v}
      (measurableSet_singleton (x - v)) (measurableSet_singleton v)
  rw [Measure.real, hp_eq, ENNReal.toReal_sum fun v _ ↦
    ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hU_congr : P (U' ⁻¹' {x - v}) = P {ω | U ω = x - v} :=
    measure_congr (hU'_ae.symm.mono fun ω hω ↦ by simp [hω])
  have hV_congr : P (V' ⁻¹' {v}) = P {ω | V ω = v} :=
    measure_congr (hV'_ae.symm.mono fun ω hω ↦ by simp [hω])
  rw [ENNReal.toReal_mul, hU_congr, hV_congr]
  rfl

/-- **Three-summand subset-restriction formula**: for mutually independent `P`-a.e. measurable
random variables `Y : Fin 3 → Ω → G` in a discrete additive commutative group `G` and
`S : Finset G`, the joint event `{Y 0 + Y 1 + Y 2 = x ∧ ∀ i, Y i ∈ S}` decomposes over pairs
`(y₁, y₂) ∈ S × S` with `x - y₁ - y₂ ∈ S`. -/
theorem measureReal_sum_three_inter_eq {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] [AddCommGroup G] [DecidableEq G]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin 3 → Ω → G}
    (hY : ∀ i, AEMeasurable (Y i) P) (hind : iIndepFun Y P) (S : Finset G) (x : G) :
    P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ ∀ i : Fin 3, Y i ω ∈ S} =
      ∑ y₁ ∈ S, ∑ y₂ ∈ S,
        if x - y₁ - y₂ ∈ S then
          P.real {ω | Y 0 ω = y₁} * P.real {ω | Y 1 ω = y₂} * P.real {ω | Y 2 ω = x - y₁ - y₂}
        else 0 := by
  let Y' : Fin 3 → Ω → G := fun i ↦ (hY i).mk (Y i)
  have hY'_meas : ∀ i, Measurable (Y' i) := fun i ↦ (hY i).measurable_mk
  have hY'_ae : ∀ i, Y i =ᵐ[P] Y' i := fun i ↦ (hY i).ae_eq_mk
  have hind' : iIndepFun Y' P := hind.congr hY'_ae
  have hall_ae : ∀ᵐ ω ∂P, ∀ i : Fin 3, Y i ω = Y' i ω := ae_all_iff.mpr hY'_ae
  let T : Finset (G × G) := (S ×ˢ S).filter fun q ↦ x - q.1 - q.2 ∈ S
  let cell : G × G → Set Ω := fun q ↦
    Y' 0 ⁻¹' {q.1} ∩ Y' 1 ⁻¹' {q.2} ∩ Y' 2 ⁻¹' {x - q.1 - q.2}
  have hset_ae : ({ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ ∀ i : Fin 3, Y i ω ∈ S} : Set Ω) =ᵐ[P]
      ⋃ q ∈ T, cell q := by
    filter_upwards [hall_ae] with ω hω
    simp only [Set.mem_iUnion, exists_prop, T, Finset.mem_filter,
      Finset.mem_product, cell, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hω]
    constructor
    · rintro ⟨hsum, hmem⟩
      refine ⟨(Y' 0 ω, Y' 1 ω), ⟨⟨hmem 0, hmem 1⟩, ?_⟩, ⟨rfl, rfl⟩, ?_⟩
      · have h2 : x - Y' 0 ω - Y' 1 ω = Y' 2 ω := by
          calc x - Y' 0 ω - Y' 1 ω = (Y' 0 ω + Y' 1 ω + Y' 2 ω) - Y' 0 ω - Y' 1 ω := by rw [hsum]
            _ = Y' 2 ω := by abel
        exact h2.symm ▸ hmem 2
      · calc Y' 2 ω = (Y' 0 ω + Y' 1 ω + Y' 2 ω) - Y' 0 ω - Y' 1 ω := by abel
          _ = x - Y' 0 ω - Y' 1 ω := by rw [hsum]
    · rintro ⟨⟨y₁, y₂⟩, ⟨⟨hy₁, hy₂⟩, hy₃⟩, ⟨h0, h1⟩, h2⟩
      refine ⟨by rw [h0, h1, h2]; abel, fun i ↦ ?_⟩
      fin_cases i
      · exact h0.symm ▸ hy₁
      · exact h1.symm ▸ hy₂
      · exact h2.symm ▸ hy₃
  have hdisj : (T : Set (G × G)).PairwiseDisjoint cell := by
    intro q₁ _ q₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦
      hne (Prod.ext (h₁.1.1.symm.trans h₂.1.1) (h₁.1.2.symm.trans h₂.1.2))
  have hcell_meas : ∀ q : G × G, MeasurableSet (cell q) := fun q ↦
    ((hY'_meas 0 (measurableSet_singleton q.1)).inter
      (hY'_meas 1 (measurableSet_singleton q.2))).inter
      (hY'_meas 2 (measurableSet_singleton (x - q.1 - q.2)))
  have hind_mul := (iIndepFun_iff_measure_inter_preimage_eq_mul).mp hind'
  have hcell_prob : ∀ q : G × G,
      P.real (cell q) =
        P.real {ω | Y 0 ω = q.1} * P.real {ω | Y 1 ω = q.2} *
          P.real {ω | Y 2 ω = x - q.1 - q.2} := by
    intro q
    let a : Fin 3 → G := ![q.1, q.2, x - q.1 - q.2]
    have hinter : cell q = ⋂ i ∈ (Finset.univ : Finset (Fin 3)), Y' i ⁻¹' {a i} := by
      ext ω
      simp only [cell, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
        Finset.mem_univ, forall_true_left]
      constructor
      · rintro ⟨⟨h0, h1⟩, h2⟩ i
        fin_cases i <;> assumption
      · intro h
        exact ⟨⟨h 0, h 1⟩, h 2⟩
    have hp := hind_mul Finset.univ (sets := fun i ↦ {a i})
      (fun i _ ↦ measurableSet_singleton (a i))
    rw [Measure.real, hinter, hp, Fin.prod_univ_three]
    have hc : ∀ i : Fin 3, P (Y' i ⁻¹' {a i}) = P {ω | Y i ω = a i} := fun i ↦
      measure_congr ((hY'_ae i).symm.mono fun ω hω ↦ by simp [hω])
    rw [hc 0, hc 1, hc 2, ENNReal.toReal_mul, ENNReal.toReal_mul]
    rfl
  have hmeas_sum : P {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ ∀ i : Fin 3, Y i ω ∈ S} =
      ∑ q ∈ T, P (cell q) := by
    rw [measure_congr hset_ae, measure_biUnion_finset hdisj fun q _ ↦ hcell_meas q]
  rw [Measure.real, hmeas_sum, ENNReal.toReal_sum fun q _ ↦ measure_ne_top P _]
  have hrw : ∑ q ∈ T, P.real (cell q) =
      ∑ q ∈ T, P.real {ω | Y 0 ω = q.1} * P.real {ω | Y 1 ω = q.2} *
        P.real {ω | Y 2 ω = x - q.1 - q.2} :=
    Finset.sum_congr rfl fun q _ ↦ hcell_prob q
  change (∑ q ∈ T, P.real (cell q)) = _
  rw [hrw, Finset.sum_filter, Finset.sum_product]

/-- **Three-summand union bound around a high-density core `S`**: for any random variables
`Y : Fin 3 → Ω → G` (`P`-a.e. measurable into an additive commutative group `G`) and
`S : Finset G`, `P.real {Y 0 + Y 1 + Y 2 = x}` is bounded by
`P.real {Y 0 + Y 1 + Y 2 = x ∧ ∀ i, Y i ∈ S}` plus
`∑ i : Fin 3, P.real {Y 0 + Y 1 + Y 2 = x ∧ Y i ∉ S}`. -/
theorem measureReal_sum_three_le_inter_add_compl {Ω G : Type*} [MeasurableSpace Ω]
    [MeasurableSpace G] [AddCommGroup G]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin 3 → Ω → G}
    (hY : ∀ i, AEMeasurable (Y i) P) (S : Finset G) (x : G) :
    P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x} ≤
      P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ ∀ i : Fin 3, Y i ω ∈ S} +
        ∑ i : Fin 3, P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ Y i ω ∉ S} := by
  let Y' : Fin 3 → Ω → G := fun i ↦ (hY i).mk (Y i)
  have hY'_ae : ∀ i, Y i =ᵐ[P] Y' i := fun i ↦ (hY i).ae_eq_mk
  have hall_ae : ∀ᵐ ω ∂P, ∀ i : Fin 3, Y i ω = Y' i ω := ae_all_iff.mpr hY'_ae
  let E : Set Ω := {ω | Y' 0 ω + Y' 1 ω + Y' 2 ω = x}
  let E_in : Set Ω := {ω | Y' 0 ω + Y' 1 ω + Y' 2 ω = x ∧ ∀ i : Fin 3, Y' i ω ∈ S}
  let E_out : Fin 3 → Set Ω := fun i ↦ {ω | Y' 0 ω + Y' 1 ω + Y' 2 ω = x ∧ Y' i ω ∉ S}
  have hsub : E ⊆ E_in ∪ ⋃ i ∈ (Finset.univ : Finset (Fin 3)), E_out i := by
    intro ω hω
    by_cases hall : ∀ i : Fin 3, Y' i ω ∈ S
    · exact Or.inl ⟨hω, hall⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact Or.inr (Set.mem_biUnion (Finset.mem_univ i) ⟨hω, hi⟩)
  have hle_enn : P E ≤ P E_in + ∑ i : Fin 3, P (E_out i) := by
    calc
      P E ≤ P (E_in ∪ ⋃ i ∈ (Finset.univ : Finset (Fin 3)), E_out i) := measure_mono hsub
      _ ≤ P E_in + P (⋃ i ∈ (Finset.univ : Finset (Fin 3)), E_out i) := measure_union_le _ _
      _ ≤ P E_in + ∑ i ∈ (Finset.univ : Finset (Fin 3)), P (E_out i) :=
          add_le_add le_rfl (measure_biUnion_finset_le _ _)
  have hE_eq : P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x} = P.real E := by
    simp only [Measure.real]
    exact congrArg ENNReal.toReal
      (measure_congr (hall_ae.mono fun ω hω ↦ by simp [E, hω]))
  have hEin_eq :
      P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ ∀ i : Fin 3, Y i ω ∈ S} = P.real E_in := by
    simp only [Measure.real]
    exact congrArg ENNReal.toReal
      (measure_congr (hall_ae.mono fun ω hω ↦ by simp [E_in, hω]))
  have hEout_eq : ∀ i : Fin 3,
      P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ Y i ω ∉ S} = P.real (E_out i) := fun i ↦ by
    simp only [Measure.real]
    exact congrArg ENNReal.toReal
      (measure_congr (hall_ae.mono fun ω hω ↦ by simp [E_out, hω]))
  rw [hE_eq, hEin_eq, Finset.sum_congr rfl fun i _ ↦ hEout_eq i]
  have hfin_rhs : P E_in + ∑ i : Fin 3, P (E_out i) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _⟩
  have hreal := ENNReal.toReal_mono hfin_rhs hle_enn
  rw [ENNReal.toReal_add (measure_ne_top P _) (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _] at hreal
  exact hreal

/-- **Bound on a single-coordinate complement event**: if `Y : Fin 3 → Ω → G` are mutually
independent (`G` finite discrete) and `P.real {ω | Y k ω = z} ≤ lam` for all `z : G` (for some
`k ≠ i`), then `P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ Y i ω ∉ S}` is at most
`lam * P.real {ω | Y i ω ∉ S}`. -/
theorem measureReal_sum_three_compl_le {Ω G : Type*} [MeasurableSpace Ω]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] [AddCommGroup G] [Finite G]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin 3 → Ω → G}
    (hY : ∀ j, AEMeasurable (Y j) P) (hind : iIndepFun Y P) {lam : ℝ}
    (i k : Fin 3) (hik : i ≠ k)
    (hbound : ∀ z : G, P.real {ω | Y k ω = z} ≤ lam) (S : Finset G) (x : G) :
    P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ Y i ω ∉ S} ≤
      lam * P.real {ω | Y i ω ∉ S} := by
  classical
  let _instFin : Fintype G := Fintype.ofFinite G
  obtain ⟨j, hij, hjk, hset3⟩ : ∃ j : Fin 3, j ≠ i ∧ j ≠ k ∧
      ∀ ω, Y 0 ω + Y 1 ω + Y 2 ω = Y i ω + Y j ω + Y k ω := by
    fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · refine ⟨2, by decide, by decide, fun ω ↦ ?_⟩; dsimp; abel
    · exact ⟨1, by decide, by decide, fun _ ↦ rfl⟩
    · refine ⟨2, by decide, by decide, fun ω ↦ ?_⟩; dsimp; abel
    · exact absurd rfl hik
    · refine ⟨0, by decide, by decide, fun ω ↦ ?_⟩; dsimp; abel
    · refine ⟨1, by decide, by decide, fun ω ↦ ?_⟩; dsimp; abel
    · refine ⟨0, by decide, by decide, fun ω ↦ ?_⟩; dsimp; abel
    · exact absurd rfl hik
  let Y' : Fin 3 → Ω → G := fun r ↦ (hY r).mk (Y r)
  have hY'_meas : ∀ r, Measurable (Y' r) := fun r ↦ (hY r).measurable_mk
  have hY'_ae : ∀ r, Y r =ᵐ[P] Y' r := fun r ↦ (hY r).ae_eq_mk
  have hind' : iIndepFun Y' P := hind.congr hY'_ae
  have hall_ae : ∀ᵐ ω ∂P, ∀ r : Fin 3, Y r ω = Y' r ω := ae_all_iff.mpr hY'_ae
  let U : Finset (G × G) := Sᶜ ×ˢ Finset.univ
  let cell : G × G → Set Ω := fun q ↦
    Y' i ⁻¹' {q.1} ∩ Y' j ⁻¹' {q.2} ∩ Y' k ⁻¹' {x - q.1 - q.2}
  have hset_ae : ({ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ Y i ω ∉ S} : Set Ω) =ᵐ[P]
      ⋃ q ∈ U, cell q := by
    filter_upwards [hall_ae] with ω hω
    have hsum_eq : Y 0 ω + Y 1 ω + Y 2 ω = Y' i ω + Y' j ω + Y' k ω := by
      rw [hset3 ω, hω i, hω j, hω k]
    simp only [Set.mem_iUnion, exists_prop, U, Finset.mem_product,
      Finset.mem_compl, Finset.mem_univ, and_true, cell, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, hsum_eq, hω i]
    constructor
    · rintro ⟨hsum, hnot⟩
      refine ⟨(Y' i ω, Y' j ω), hnot, ⟨rfl, rfl⟩, ?_⟩
      calc Y' k ω = (Y' i ω + Y' j ω + Y' k ω) - Y' i ω - Y' j ω := by abel
        _ = x - Y' i ω - Y' j ω := by rw [hsum]
    · rintro ⟨⟨u, v⟩, hu, ⟨hi, hj⟩, hk⟩
      exact ⟨by rw [hi, hj, hk]; abel, hi.symm ▸ hu⟩
  have hdisj : (U : Set (G × G)).PairwiseDisjoint cell := by
    intro q₁ _ q₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦
      hne (Prod.ext (h₁.1.1.symm.trans h₂.1.1) (h₁.1.2.symm.trans h₂.1.2))
  have hcell_meas : ∀ q : G × G, MeasurableSet (cell q) := fun q ↦
    ((hY'_meas i (measurableSet_singleton q.1)).inter
      (hY'_meas j (measurableSet_singleton q.2))).inter
      (hY'_meas k (measurableSet_singleton (x - q.1 - q.2)))
  have hind_mul := (iIndepFun_iff_measure_inter_preimage_eq_mul).mp hind'
  have hcell_prob : ∀ q : G × G,
      P.real (cell q) =
        P.real {ω | Y i ω = q.1} * P.real {ω | Y j ω = q.2} *
          P.real {ω | Y k ω = x - q.1 - q.2} := by
    intro q
    let Tset : Finset (Fin 3) := {i, j, k}
    let fset : Fin 3 → Set G := fun r ↦
      if r = i then {q.1} else if r = j then {q.2} else {x - q.1 - q.2}
    have hfi : fset i = {q.1} := by simp [fset]
    have hfj : fset j = {q.2} := by simp [fset, hij]
    have hfk : fset k = {x - q.1 - q.2} := by simp [fset, hik.symm, hjk.symm]
    have hinter : cell q = ⋂ r ∈ Tset, Y' r ⁻¹' (fset r) := by
      ext ω
      simp only [cell, Tset, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        hfi, hfj, hfk]
      exact and_assoc
    have hp := hind_mul Tset (sets := fset) (fun r _ ↦ (fset r).toFinite.measurableSet)
    have hij_ne : i ≠ j := hij.symm
    have hj_not : j ∉ ({k} : Finset (Fin 3)) := by simp [hjk]
    have hi_not : i ∉ ({j, k} : Finset (Fin 3)) := by simp [hij_ne, hik]
    have hprod : ∏ r ∈ Tset, P (Y' r ⁻¹' (fset r)) =
        P (Y' i ⁻¹' {q.1}) * P (Y' j ⁻¹' {q.2}) * P (Y' k ⁻¹' {x - q.1 - q.2}) := by
      simp only [Tset, Finset.prod_insert hi_not, Finset.prod_insert hj_not, Finset.prod_singleton,
        hfi, hfj, hfk, mul_assoc]
    rw [Measure.real, hinter, hp, hprod, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hc : ∀ r (z : G), P (Y' r ⁻¹' {z}) = P {ω | Y r ω = z} := fun r z ↦
      measure_congr ((hY'_ae r).symm.mono fun ω hω ↦ by simp [hω])
    rw [hc i q.1, hc j q.2, hc k (x - q.1 - q.2)]
    rfl
  have hmeas_sum : P {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ Y i ω ∉ S} =
      ∑ q ∈ U, P (cell q) := by
    rw [measure_congr hset_ae, measure_biUnion_finset hdisj fun q _ ↦ hcell_meas q]
  have hlhs_eq : P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ Y i ω ∉ S} =
      ∑ u ∈ Sᶜ, ∑ v : G,
        P.real {ω | Y i ω = u} * P.real {ω | Y j ω = v} * P.real {ω | Y k ω = x - u - v} := by
    rw [Measure.real, hmeas_sum, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    change (∑ q ∈ U, P.real (cell q)) = _
    rw [Finset.sum_congr rfl fun q _ ↦ hcell_prob q, Finset.sum_product]
  have hsum_v : ∑ v : G, P.real {ω | Y j ω = v} = 1 := by
    have huniv_ae : (Set.univ : Set Ω) =ᵐ[P] ⋃ v ∈ (Finset.univ : Finset G), Y' j ⁻¹' {v} := by
      filter_upwards [] with ω
      simp
    have hdisj_v : ((Finset.univ : Finset G) : Set G).PairwiseDisjoint
        fun v ↦ (Y' j ⁻¹' {v} : Set Ω) := by
      intro v₁ _ v₂ _ hne
      exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have h1 : (1 : ℝ) = P.real Set.univ := probReal_univ.symm
    rw [h1, Measure.real, measure_congr huniv_ae,
      measure_biUnion_finset hdisj_v fun v _ ↦ hY'_meas j (measurableSet_singleton v),
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Measure.real]
    exact congrArg ENNReal.toReal
      (measure_congr ((hY'_ae j).mono fun ω hω ↦ by simp [hω]))
  have hcompl_eq : P.real {ω | Y i ω ∉ S} = ∑ u ∈ Sᶜ, P.real {ω | Y i ω = u} := by
    have hc_ae : ({ω | Y i ω ∉ S} : Set Ω) =ᵐ[P] ⋃ u ∈ Sᶜ, Y' i ⁻¹' {u} := by
      filter_upwards [hY'_ae i] with ω hω
      simp [hω]
    have hdisj_u : ((Sᶜ : Finset G) : Set G).PairwiseDisjoint
        fun u ↦ (Y' i ⁻¹' {u} : Set Ω) := by
      intro u₁ _ u₂ _ hne
      exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    rw [Measure.real, measure_congr hc_ae,
      measure_biUnion_finset hdisj_u fun u _ ↦ hY'_meas i (measurableSet_singleton u),
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Measure.real]
    exact congrArg ENNReal.toReal
      (measure_congr ((hY'_ae i).symm.mono fun ω hω ↦ by simp [hω]))
  rw [hlhs_eq, hcompl_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  calc
    ∑ v : G, P.real {ω | Y i ω = u} * P.real {ω | Y j ω = v} * P.real {ω | Y k ω = x - u - v}
      ≤ ∑ v : G, P.real {ω | Y i ω = u} * P.real {ω | Y j ω = v} * lam := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hbound (x - u - v))
            (mul_nonneg measureReal_nonneg measureReal_nonneg)
    _ = lam * P.real {ω | Y i ω = u} * ∑ v : G, P.real {ω | Y j ω = v} := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
    _ = lam * P.real {ω | Y i ω = u} := by rw [hsum_v, mul_one]

end Papers.arxiv_2602_16595
