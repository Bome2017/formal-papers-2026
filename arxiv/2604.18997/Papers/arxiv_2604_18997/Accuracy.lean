module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Li, "A Data-embedded Solution
   Paradigm for Nonconvex Probable Event Constrained Optimization", arXiv:2604.18997,
   https://arxiv.org/abs/2604.18997. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.18997/README.md.
-/

public import Papers.arxiv_2604_18997.DEP

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Accuracy Guarantee for Random Data Embedding and Neighborhood Filtering

Formalization of Section 3.3.2 (Proposition 5 and Theorem 6) and Section 4.1 (Definition 5 and
Algorithm 1) of Qifeng Li, *A Data-embedded Solution Paradigm for Nonconvex Probable Event
Constrained Optimization* (`arXiv:2604.18997`).

## Main declarations

- `Papers.«arxiv-2604.18997».solver_eq_peco_iff_exists_sdds_subset`: Proposition 5
  (`\label{pro:adpos2}`), proving that under solver sandwich consistency (`IsSandwichConsistent`),
  a finite embedded subset `D_emb ⊆ probableRealizations p α` yields the PECO optimal solution
  `xStarD (probableRealizations p α)` if and only if `D_emb` contains at least one SDDS.
- `Papers.«arxiv-2604.18997».accuracyMetric`: the closed-form inclusion-exclusion reliability
  formula `ϱ(z)` (`\label{varrho}`).
- `Papers.«arxiv-2604.18997».card_powersetCard_exists_superset`: exact combinatorial count of
  `z`-element subsets of a finite set `U` containing at least one SDDS `R i` (`i ∈ I`).
- `Papers.«arxiv-2604.18997».theorem_1_accuracy_guarantee`: Theorem 6 (`\label{thm:varrho}`),
  showing that under Assumption 1 (`∀ i ∈ I, R i ⊆ U`) and Condition 1 (`IsSandwichConsistent`),
  the uniform probability over `z`-subsets `D_emb ∈ U.powersetCard z` that
  `xStarD D_emb = xStarD (probableRealizations p α)` equals `accuracyMetric U.card z I rBar`.
- `Papers.«arxiv-2604.18997».vicinityCount`,
  `Papers.«arxiv-2604.18997».empiricalNeighborhoodProb`,
  `Papers.«arxiv-2604.18997».neighborhoodProbableData`: neighborhood empirical probability
  `D_j^η / D` and Algorithm 1 (`\label{alg:alpha}`) construction of `𝒟_α`.

## Source correspondence

- `\label{pro:adpos2}` (`sn-article.tex:475-484`):
  `solver_eq_peco_iff_exists_sdds_subset`.
- `\label{thm:varrho}` / `\label{varrho}` (`sn-article.tex:500-523`): `accuracyMetric`,
  `accuracyMetric_empty`, `accuracyMetric_singleton`, `card_powersetCard_exists_superset`,
  `theorem_1_accuracy_guarantee`.
- `\label{alg:alpha}` (`sn-article.tex:543-572`): `vicinityCount`,
  `empiricalNeighborhoodProb`, `neighborhoodProbableData`,
  `vicinityCount_pos_of_mem`, `empiricalNeighborhoodProb_le_one`,
  `neighborhoodProbableData_le`, `neighborhoodProbableData_anti`,
  `mem_neighborhoodProbableData_iff_mul`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2604_18997

/-! ### Finite DEP Optimality Characterization (Proposition 5, `\label{pro:adpos2}`) -/

section FiniteOptimality

variable {X Ξ : Type*}

/-- Proposition 5 (`\label{pro:adpos2}`): under Condition 1 (`IsSandwichConsistent xStarD`), for any
finite embedded data set `D_emb : Finset Ξ` contained in `probableRealizations p α`, the DEP
solution `xStarD (D_emb : Set Ξ)` matches the PECO solution `xStarD (probableRealizations p α)` if
and only if `D_emb` contains at least one SDDS `R : Finset Ξ` of `probableRealizations p α`. -/
theorem solver_eq_peco_iff_exists_sdds_subset {xStarD : Set Ξ → X}
    (hcons : IsSandwichConsistent xStarD) (p : Ξ → ℝ) (α : ℝ) (D_emb : Finset Ξ)
    (hsub : (D_emb : Set Ξ) ⊆ probableRealizations p α) :
    xStarD (D_emb : Set Ξ) = xStarD (probableRealizations p α) ↔
      ∃ R : Finset Ξ, (R : Set Ξ) ∈ sddsFamily xStarD (probableRealizations p α) ∧ R ⊆ D_emb := by
  classical
  constructor
  · intro heq
    let good : Finset (Finset Ξ) :=
      D_emb.powerset.filter fun S ↦ xStarD (S : Set Ξ) = xStarD (probableRealizations p α)
    have hgood_ne : good.Nonempty := ⟨D_emb, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), heq⟩⟩
    obtain ⟨R, hRgood, hRmin⟩ := Finset.exists_min_image good Finset.card hgood_ne
    rw [Finset.mem_filter, Finset.mem_powerset] at hRgood
    refine ⟨R, ⟨(Finset.coe_subset.mpr hRgood.1).trans hsub, hRgood.2, ?_⟩, hRgood.1⟩
    intro ξ hξR heq_erase
    have hξmem : ξ ∈ R := Finset.mem_coe.mp hξR
    have herase_good : R.erase ξ ∈ good := by
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.coe_erase]
      exact ⟨(Finset.erase_subset _ _).trans hRgood.1, heq_erase⟩
    exact Nat.not_lt_of_ge (hRmin (R.erase ξ) herase_good) (Finset.card_erase_lt_of_mem hξmem)
  · rintro ⟨R, hR, hRD⟩
    exact hcons (R : Set Ξ) (D_emb : Set Ξ) (probableRealizations p α)
      (Finset.coe_subset.mpr hRD) hsub hR.2.1

end FiniteOptimality

/-! ### Probabilistic Accuracy Metric `ϱ(z)` and Theorem 6 (`\label{thm:varrho}`) -/

section AccuracyTheorem

variable {ι Ξ : Type*}

/-- Closed-form inclusion-exclusion reliability formula `ϱ(z)` (`\label{varrho}`):
given `dAlpha = |𝔲[𝒟_α]|`, sample size `z`, SDDS index set `I`, and union cardinalities
`rBar J = |⋃_{i ∈ J} ℛ_i|`, returns the probability that a uniformly chosen `z`-subset of
`𝔲[𝒟_α]` contains at least one SDDS `ℛ_i` (`i ∈ I`). -/
noncomputable def accuracyMetric (dAlpha z : ℕ)
    (I : Finset ι) (rBar : Finset ι → ℕ) : ℝ :=
  (∑ J ∈ I.powerset.filter (·.Nonempty),
      (-1 : ℝ) ^ (J.card + 1) * (Nat.choose (dAlpha - rBar J) (z - rBar J) : ℝ)) /
    (Nat.choose dAlpha z : ℝ)

theorem accuracyMetric_def (dAlpha z : ℕ)
    (I : Finset ι) (rBar : Finset ι → ℕ) :
    accuracyMetric dAlpha z I rBar =
      (∑ J ∈ I.powerset.filter (·.Nonempty),
          (-1 : ℝ) ^ (J.card + 1) * (Nat.choose (dAlpha - rBar J) (z - rBar J) : ℝ)) /
        (Nat.choose dAlpha z : ℝ) := rfl

/-- When the SDDS family is empty (`I = ∅`), `accuracyMetric` vanishes (`sn-article.tex:463`). -/
@[simp] theorem accuracyMetric_empty (dAlpha z : ℕ) (rBar : Finset ι → ℕ) :
    accuracyMetric dAlpha z (∅ : Finset ι) rBar = 0 := by
  have hfilt : (∅ : Finset ι).powerset.filter (·.Nonempty) = ∅ := by
    ext J; simp
  rw [accuracyMetric_def, hfilt]
  simp

/-- Single-SDDS specialization (`I = {i₀}`): `ϱ(z) = C(dAlpha - r₀, z - r₀) / C(dAlpha, z)`. -/
theorem accuracyMetric_singleton (dAlpha z : ℕ) (i₀ : ι)
    (rBar : Finset ι → ℕ) :
    accuracyMetric dAlpha z {i₀} rBar =
      (Nat.choose (dAlpha - rBar {i₀}) (z - rBar {i₀}) : ℝ) / (Nat.choose dAlpha z : ℝ) := by
  have hfilt : ({i₀} : Finset ι).powerset.filter (·.Nonempty) = {{i₀}} := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · exact False.elim (Finset.not_nonempty_empty hne)
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Finset.singleton_nonempty i₀⟩
  simp [accuracyMetric_def, hfilt]

/-- Exact combinatorial count of `z`-element subsets `D ∈ U.powersetCard z` containing at least
one `R i` (`i ∈ I`), under `∀ i ∈ I, R i ⊆ U` and `∀ J ≠ ∅, (J.biUnion R).card ≤ z`. -/
theorem card_powersetCard_exists_superset [DecidableEq Ξ]
    (U : Finset Ξ) (z : ℕ) (I : Finset ι) (R : ι → Finset Ξ)
    (hRU : ∀ i ∈ I, R i ⊆ U)
    (hzR : ∀ J ∈ I.powerset.filter (·.Nonempty), (J.biUnion R).card ≤ z) :
    (((U.powersetCard z).filter fun D ↦ ∃ i ∈ I, R i ⊆ D).card : ℝ) =
      ∑ J ∈ I.powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (J.card + 1) *
          (Nat.choose (U.card - (J.biUnion R).card) (z - (J.biUnion R).card) : ℝ) := by
  classical
  let E : ι → Finset (Finset Ξ) := fun i ↦ (U.powersetCard z).filter (R i ⊆ ·)
  have hunion : ((U.powersetCard z).filter fun D ↦ ∃ i ∈ I, R i ⊆ D) = I.biUnion E := by
    ext D
    simp only [E, Finset.mem_filter, Finset.mem_biUnion]
    tauto
  have hie := Finset.inclusion_exclusion_card_biUnion I E
  rw [hunion]
  have hint : (((I.biUnion E).card : ℤ) : ℝ) =
      ∑ J ∈ I.powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (J.card + 1) *
          (Nat.choose (U.card - (J.biUnion R).card) (z - (J.biUnion R).card) : ℝ) := by
    rw [hie, Int.cast_sum, ← Finset.sum_coe_sort (I.powerset.filter (·.Nonempty))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht_mem := Finset.mem_filter.mp t.2
    have ht_sub : t.1 ⊆ I := Finset.mem_powerset.mp ht_mem.1
    have ht_ne : t.1.Nonempty := ht_mem.2
    have hinf_eq : t.1.inf' ht_ne E = (U.powersetCard z).filter ((t.1.biUnion R) ⊆ ·) := by
      ext D
      simp only [E, Finset.mem_inf', Finset.mem_filter, Finset.biUnion_subset]
      constructor
      · intro h
        obtain ⟨i₀, hi₀⟩ := ht_ne
        exact ⟨(h i₀ hi₀).1, fun i hi ↦ (h i hi).2⟩
      · rintro ⟨hD, hRall⟩ i hi
        exact ⟨hD, hRall i hi⟩
    have hbi_sub : t.1.biUnion R ⊆ U := Finset.biUnion_subset.mpr fun i hi ↦ hRU i (ht_sub hi)
    have hcard_inf : (t.1.inf' ht_ne E).card =
        Nat.choose (U.card - (t.1.biUnion R).card) (z - (t.1.biUnion R).card) := by
      rw [hinf_eq]
      exact Finset.card_filter_powersetCard_subset (t.1.biUnion R) U z hbi_sub (hzR t.1 t.2)
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, hcard_inf]
  simpa using hint

/-- Theorem 6 (`\label{thm:varrho}`): under Assumption 1 (`∀ i ∈ I, R i ⊆ U`, i.e.
`𝔲[𝒟_α] ⊇ ℛ_i^{𝒮_α^∀}`) and Condition 1 (`IsSandwichConsistent xStarD`), when `I` enumerates the
SDDS family of `probableRealizations p α`, `(U : Set Ξ) ⊆ probableRealizations p α`, and `z`
satisfies `(J.biUnion R).card ≤ z` for every non-empty `J ⊆ I`, the uniform probability over
`z`-element subsets `D_emb ∈ U.powersetCard z` with
`xStarD D_emb = xStarD (probableRealizations p α)` equals
`accuracyMetric U.card z I (fun J ↦ (J.biUnion R).card)`. -/
theorem theorem_1_accuracy_guarantee {X : Type*} [DecidableEq Ξ] [DecidableEq X]
    {xStarD : Set Ξ → X} (hcons : IsSandwichConsistent xStarD)
    (p : Ξ → ℝ) (α : ℝ) (U : Finset Ξ)
    (hU_sub : (U : Set Ξ) ⊆ probableRealizations p α)
    (I : Finset ι) (R : ι → Finset Ξ)
    (hR_enum : ∀ R' : Finset Ξ,
      (R' : Set Ξ) ∈ sddsFamily xStarD (probableRealizations p α) ↔ ∃ i ∈ I, R' = R i)
    (hAssump1 : ∀ i ∈ I, R i ⊆ U)
    (z : ℕ)
    (hzR : ∀ J ∈ I.powerset.filter (·.Nonempty), (J.biUnion R).card ≤ z) :
    (((U.powersetCard z).filter fun D_emb : Finset Ξ ↦
        xStarD (D_emb : Set Ξ) = xStarD (probableRealizations p α)).card : ℝ) /
      ((U.powersetCard z).card : ℝ) =
      accuracyMetric U.card z I (fun J ↦ (J.biUnion R).card) := by
  classical
  have hfilt :
      ((U.powersetCard z).filter fun D_emb : Finset Ξ ↦
          xStarD (D_emb : Set Ξ) = xStarD (probableRealizations p α)) =
        ((U.powersetCard z).filter fun D_emb ↦ ∃ i ∈ I, R i ⊆ D_emb) := by
    ext D_emb
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨hDU, hcard⟩, heq⟩ ↦ ?_, fun ⟨⟨hDU, hcard⟩, i, hi, hRi⟩ ↦ ?_⟩
    · have hDsub : (D_emb : Set Ξ) ⊆ probableRealizations p α :=
        (Finset.coe_subset.mpr hDU).trans hU_sub
      obtain ⟨R', hR'sdds, hR'D⟩ :=
        (solver_eq_peco_iff_exists_sdds_subset hcons p α D_emb hDsub).mp heq
      obtain ⟨i, hi, rfl⟩ := (hR_enum R').mp hR'sdds
      exact ⟨⟨hDU, hcard⟩, i, hi, hR'D⟩
    · have hDsub : (D_emb : Set Ξ) ⊆ probableRealizations p α :=
        (Finset.coe_subset.mpr hDU).trans hU_sub
      have hRisdds : ((R i : Finset Ξ) : Set Ξ) ∈ sddsFamily xStarD (probableRealizations p α) :=
        (hR_enum (R i)).mpr ⟨i, hi, rfl⟩
      exact ⟨⟨hDU, hcard⟩,
        (solver_eq_peco_iff_exists_sdds_subset hcons p α D_emb hDsub).mpr ⟨R i, hRisdds, hRi⟩⟩
  rw [hfilt, Finset.card_powersetCard, accuracyMetric_def]
  rw [card_powersetCard_exists_superset U z I R hAssump1 hzR]

end AccuracyTheorem

/-! ### Neighborhood Empirical Probability and Algorithm 1 (`\label{alg:alpha}`) -/

section NeighborhoodConstruction

variable {Ξ : Type*} [PseudoMetricSpace Ξ]

/-- Number `D_j^η = |{ξ' ∈ 𝒟 | dist ξ' ξ ≤ η}|` of historical data points in `D` within
bandwidth `η` of `ξ` (`sn-article.tex:546-548`). -/
noncomputable def vicinityCount (D : Multiset Ξ) (η : ℝ) (ξ : Ξ) : ℕ := by
  classical
  exact (D.filter fun y ↦ dist y ξ ≤ η).card

theorem vicinityCount_def (D : Multiset Ξ) (η : ℝ) (ξ : Ξ) :
    vicinityCount D η ξ = by classical exact (D.filter fun y ↦ dist y ξ ≤ η).card := rfl

/-- For `0 ≤ η`, every member `ξ ∈ D` lies in its own `η`-vicinity, so `1 ≤ vicinityCount D η ξ`. -/
theorem vicinityCount_pos_of_mem {D : Multiset Ξ} {η : ℝ} (hη : 0 ≤ η) {ξ : Ξ} (hξ : ξ ∈ D) :
    1 ≤ vicinityCount D η ξ := by
  classical
  rw [vicinityCount_def, Nat.one_le_iff_ne_zero, ne_eq, Multiset.card_eq_zero,
    Multiset.eq_zero_iff_forall_notMem]
  intro hall
  exact hall ξ (Multiset.mem_filter.mpr ⟨hξ, by simpa using hη⟩)

/-- Upper bound `vicinityCount D η ξ ≤ D.card`. -/
theorem vicinityCount_le_card (D : Multiset Ξ) (η : ℝ) (ξ : Ξ) :
    vicinityCount D η ξ ≤ D.card := by
  classical
  exact Multiset.card_le_card (Multiset.filter_le _ _)

/-- Neighborhood-based empirical probability `ℙ[ξ = ξ^{(j)}_d] = D_j^η / D`
(`sn-article.tex:550`). -/
noncomputable def empiricalNeighborhoodProb (D : Multiset Ξ) (η : ℝ) (ξ : Ξ) : ℝ :=
  (vicinityCount D η ξ : ℝ) / (D.card : ℝ)

theorem empiricalNeighborhoodProb_def (D : Multiset Ξ) (η : ℝ) (ξ : Ξ) :
    empiricalNeighborhoodProb D η ξ = (vicinityCount D η ξ : ℝ) / (D.card : ℝ) := rfl

/-- Nonnegativity of `empiricalNeighborhoodProb`. -/
theorem empiricalNeighborhoodProb_nonneg (D : Multiset Ξ) (η : ℝ) (ξ : Ξ) :
    0 ≤ empiricalNeighborhoodProb D η ξ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `empiricalNeighborhoodProb D η ξ ≤ 1`. -/
theorem empiricalNeighborhoodProb_le_one (D : Multiset Ξ) (η : ℝ) (ξ : Ξ) :
    empiricalNeighborhoodProb D η ξ ≤ 1 := by
  rcases Nat.eq_zero_or_pos D.card with h0 | hpos
  · simp [empiricalNeighborhoodProb_def, h0]
  · rw [empiricalNeighborhoodProb_def, div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (vicinityCount_le_card D η ξ)

/-- Algorithm 1 (`\label{alg:alpha}`, `sn-article.tex:564-572`): the probable data multiset `𝒟_α`
constructed by retaining all historical data points `ξ ∈ D` whose empirical neighborhood
probability satisfies `α ≤ empiricalNeighborhoodProb D η ξ`. -/
noncomputable def neighborhoodProbableData (D : Multiset Ξ) (η α : ℝ) : Multiset Ξ := by
  classical
  exact D.filter fun ξ ↦ α ≤ empiricalNeighborhoodProb D η ξ

theorem neighborhoodProbableData_def (D : Multiset Ξ) (η α : ℝ) :
    neighborhoodProbableData D η α =
      by classical exact D.filter fun ξ ↦ α ≤ empiricalNeighborhoodProb D η ξ := rfl

/-- Every element of `neighborhoodProbableData D η α` belongs to `D` (`𝒟_α ⊆ 𝒟`). -/
theorem neighborhoodProbableData_le (D : Multiset Ξ) (η α : ℝ) :
    neighborhoodProbableData D η α ≤ D := by
  classical
  exact Multiset.filter_le _ _

/-- Antitonicity of `neighborhoodProbableData` in the threshold `α`: larger `α` retains fewer
probable data points. -/
theorem neighborhoodProbableData_anti (D : Multiset Ξ) (η : ℝ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    neighborhoodProbableData D η α₂ ≤ neighborhoodProbableData D η α₁ := by
  classical
  rw [neighborhoodProbableData_def, neighborhoodProbableData_def, Multiset.le_iff_count]
  intro ξ
  rw [Multiset.count_filter, Multiset.count_filter]
  split_ifs with h₂ h₁
  · exact le_rfl
  · exact False.elim (h₁ (hα.trans h₂))
  · exact Nat.zero_le _
  · exact le_rfl

/-- Equivalence with the multiplication test `α * D.card ≤ vicinityCount D η ξ` in Algorithm 1,
Step 1 (`sn-article.tex:569`) when `0 < D.card`. -/
theorem mem_neighborhoodProbableData_iff_mul {D : Multiset Ξ} (hD : 0 < D.card) (η α : ℝ) (ξ : Ξ) :
    ξ ∈ neighborhoodProbableData D η α ↔
      ξ ∈ D ∧ α * (D.card : ℝ) ≤ (vicinityCount D η ξ : ℝ) := by
  classical
  rw [neighborhoodProbableData_def, Multiset.mem_filter, empiricalNeighborhoodProb_def,
    le_div_iff₀ (Nat.cast_pos.mpr hD)]

end NeighborhoodConstruction

end Papers.arxiv_2604_18997
