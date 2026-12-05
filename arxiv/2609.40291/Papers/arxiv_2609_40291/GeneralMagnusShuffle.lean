module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40291.GeneralMagnusShuffleBase
public import Papers.arxiv_2609_40291.SolomonIdempotent

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Ring

/-!
# Descent Decomposition, Proper-Time Isomorphism, General Shuffle Formula, and Tree Survival

This module formalizes Sections 3.3, 4.0, and 4.2 of `arXiv:2609.40291v1`, proved under standard
Lean axioms:

- Descent decomposition `subsetHeaviside_eq_sum_orderedRegion` (`eq:ThetaDescentDecomposition`) and
  the Eulerian-weight region expansion `dressedThetaN_eq_sum_orderedRegion`
  (`eq:DressedThetaFinalForm`).
- Proper-time region space `RegionSpace n` on `DistinctProperTimes n`, linear independence
  `linearIndependent_orderedRegionFun`, the linear isomorphism
  `regionWordEquiv n : RegionSpace n ≃ₗ[ℝ] multilinearSubspace ℝ n` (`𝒯`), and the central
  dictionary `regionWordEquiv_dressedThetaN` (`eq:ThetaAdjointEulerian`).
- Iterated list shuffles `listIteratedShuffle`, shuffle permutation finsets `shufflePermFinset`,
  and the general shuffle annihilation identity `sum_shuffle_dressedThetaN_eq_zero`
  (`eq:GeneralShuffleFormula`, `eq:proof-GeneralShuffleFormula`).
- Disconnected multigraph factorization `magnusGraphCoeff_disconnected_eq`
  (`eq:disconnectedmonomialcoefficient`), vanishing of disconnected diagrams
  `magnusGraphCoeff_eq_zero_of_not_connected` (`eq:discvan`), hyperclassical vanishing
  `magnusGraphCoeff_eq_zero_of_edgeCount_lt`, parity edge reduction
  `magnusGraphCoeff_eq_edgeReducedGraph`,
  `magnusGraphCoeff_eq_zero_of_not_connected_edgeReduced`, and survival at classical order only on
  simple spanning trees `isTree_of_classical_magnusGraphCoeff_ne_zero`.

## Main declarations

- `Papers.«arxiv-2609.40291».subsetHeaviside_eq_sum_orderedRegion`,
  `Papers.«arxiv-2609.40291».dressedThetaN_eq_sum_orderedRegion`.
- `Papers.«arxiv-2609.40291».DistinctProperTimes`,
  `Papers.«arxiv-2609.40291».orderedRegionFun`,
  `Papers.«arxiv-2609.40291».linearIndependent_orderedRegionFun`,
  `Papers.«arxiv-2609.40291».RegionSpace`, `Papers.«arxiv-2609.40291».regionWordEquiv`,
  `Papers.«arxiv-2609.40291».dressedThetaNFun`,
  `Papers.«arxiv-2609.40291».dressedThetaN_mem_regionSpace`,
  `Papers.«arxiv-2609.40291».regionWordEquiv_dressedThetaN`.
- `Papers.«arxiv-2609.40291».listIteratedShuffle`,
  `Papers.«arxiv-2609.40291».shufflePermFinset`,
  `Papers.«arxiv-2609.40291».sum_shuffle_dressedThetaN_eq_zero`.
- `Papers.«arxiv-2609.40291».magnusGraphCoeff_disconnected_eq`,
  `Papers.«arxiv-2609.40291».magnusGraphCoeff_eq_zero_of_not_connected`,
  `Papers.«arxiv-2609.40291».magnusGraphCoeff_eq_zero_of_edgeCount_lt`,
  `Papers.«arxiv-2609.40291».toEdgeReducedMultigraph`,
  `Papers.«arxiv-2609.40291».magnusGraphCoeff_eq_edgeReducedGraph`,
  `Papers.«arxiv-2609.40291».magnusGraphCoeff_eq_zero_of_not_connected_edgeReduced`,
  `Papers.«arxiv-2609.40291».isTree_of_classical_magnusGraphCoeff_ne_zero`.

## Source correspondence

- `arXiv:2609.40291v1`, Section 3.3 (`eq:disconnectedmonomialcoefficient`,
  `eq:GeneralShuffleFormula`, `eq:discvan`, edge reduction, hyperclassical, classical, and quantum
  criteria), Section 4.0 (`eq:ThetaDescentDecomposition`, `eq:DressedThetaFinalForm`), and
  Section 4.2 (`eq:RProperTimeRegion`, `eq:T-linear-map`, `eq:ThetaAdjointEulerian`,
  `eq:shuffle-theta-under-T`, `eq:proof-GeneralShuffleFormula`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open scoped BigOperators TensorProduct

/-! ### Descent decomposition of `subsetHeaviside` and `dressedThetaN` -/

private lemma perm_eq_tupleSort_of_strictMono {n : ℕ} {τ : Fin n → ℝ}
    (hτ : Pairwise fun i j ↦ τ i ≠ τ j) (π : Equiv.Perm (Fin n)) :
    StrictMono (τ ∘ π) ↔ π = Tuple.sort τ := by
  have hinj : Function.Injective τ := fun i j hij ↦ by
    by_contra hne
    exact hτ hne hij
  have hmono₀ : StrictMono (τ ∘ Tuple.sort τ) :=
    (Tuple.monotone_sort τ).strictMono_of_injective (hinj.comp (Tuple.sort τ).injective)
  refine ⟨fun hmono ↦ ?_, fun h ↦ h ▸ hmono₀⟩
  have hrel : StrictMono ((Tuple.sort τ)⁻¹ * π : Equiv.Perm (Fin n)) := by
    intro a b hab
    exact hmono₀.lt_iff_lt.mp (by simpa using hmono hab)
  let iso : Fin n ≃o Fin n :=
    hrel.orderIsoOfSurjective _ ((Tuple.sort τ)⁻¹ * π : Equiv.Perm (Fin n)).surjective
  have hiso : iso = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  have hmul : (Tuple.sort τ)⁻¹ * π = 1 :=
    Equiv.ext fun k ↦ congr_arg (fun f : Fin n ≃o Fin n ↦ f k) hiso
  exact (inv_mul_eq_one.mp hmul).symm

private lemma subsetHeaviside_eq_ite {n : ℕ} (σ₀ : Equiv.Perm (Fin n))
    (D : Finset (Fin (n - 1))) {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    subsetHeaviside σ₀ D τ =
      if (∀ j : Fin (n - 1),
          τ (σ₀ ⟨j.1 + 1, by omega⟩) < τ (σ₀ ⟨j.1, by omega⟩) ↔ j ∈ D)
      then 1 else 0 := by
  classical
  rw [subsetHeaviside_def]
  split_ifs with h
  · have h1 : (∏ j ∈ D, heaviside (τ (σ₀ ⟨j.1, by omega⟩) - τ (σ₀ ⟨j.1 + 1, by omega⟩))) =
        1 := by
      refine Finset.prod_eq_one fun j hj ↦ heaviside_of_pos (sub_pos.mpr ((h j).mpr hj))
    have h2 : (∏ j ∈ Dᶜ, heaviside (τ (σ₀ ⟨j.1 + 1, by omega⟩) - τ (σ₀ ⟨j.1, by omega⟩))) =
        1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hne : τ (σ₀ ⟨j.1, by omega⟩) ≠ τ (σ₀ ⟨j.1 + 1, by omega⟩) :=
        hτ (σ₀.injective.ne (by simp [Fin.ext_iff]))
      have hnot : ¬ τ (σ₀ ⟨j.1 + 1, by omega⟩) < τ (σ₀ ⟨j.1, by omega⟩) :=
        fun hlt ↦ (Finset.mem_compl.mp hj) ((h j).mp hlt)
      exact heaviside_of_pos (sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hnot) hne))
    rw [h1, h2, mul_one]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rcases hj with ⟨hlt, hjD⟩ | ⟨hnlt, hjD⟩
    · have hjc : j ∈ Dᶜ := Finset.mem_compl.mpr hjD
      have hz : (∏ k ∈ Dᶜ, heaviside (τ (σ₀ ⟨k.1 + 1, by omega⟩) -
          τ (σ₀ ⟨k.1, by omega⟩))) = 0 :=
        Finset.prod_eq_zero hjc (heaviside_of_nonpos (sub_nonpos.mpr hlt.le))
      rw [hz, mul_zero]
    · have hz : (∏ k ∈ D, heaviside (τ (σ₀ ⟨k.1, by omega⟩) -
          τ (σ₀ ⟨k.1 + 1, by omega⟩))) = 0 :=
        Finset.prod_eq_zero hjD (heaviside_of_nonpos (sub_nonpos.mpr hnlt))
      rw [hz, zero_mul]

/-- Canonical embedding of the `n - 1` adjacent-position indices `Fin (n - 1)` into `Fin n`. -/
def finPredEmbed (n : ℕ) : Fin (n - 1) ↪ Fin n where
  toFun j := ⟨j.1, lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)

@[simp]
lemma finPredEmbed_coe (n : ℕ) (j : Fin (n - 1)) : (finPredEmbed n j : ℕ) = j.1 := by rfl

private lemma mem_descentSet_iff_finPred {n : ℕ} (ρ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    finPredEmbed n j ∈ ρ.descentSet ↔
      ρ ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩ <
        ρ ⟨j.1, lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩ := by
  rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
  have h0 : finPredEmbed n j = ⟨j.1, lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩ := Fin.ext rfl
  constructor
  · rintro ⟨hlt, hdesc⟩
    have h1 : (⟨(finPredEmbed n j : ℕ) + 1, hlt⟩ : Fin n) =
        ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩ := Fin.ext (by simp [finPredEmbed_coe])
    rwa [← h1, ← h0]
  · intro hdesc
    refine ⟨Nat.lt_sub_iff_add_lt.mp j.isLt, ?_⟩
    have h1 : (⟨(finPredEmbed n j : ℕ) + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩ : Fin n) =
        ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩ := Fin.ext (by simp [finPredEmbed_coe])
    rwa [h1, h0]

private lemma descentSet_subset_range_finPred {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : i ∈ ρ.descentSet) : ∃ j : Fin (n - 1), finPredEmbed n j = i := by
  rcases (Equiv.Perm.isDescentAt_iff ρ i).mp ((Equiv.Perm.mem_descentSet_iff ρ i).mp hi) with
    ⟨hlt, _⟩
  exact ⟨⟨i.1, Nat.lt_sub_iff_add_lt.mpr hlt⟩, Fin.ext rfl⟩

/-- **Descent decomposition** (`eq:ThetaDescentDecomposition`): on pairwise distinct proper times
`τ : Fin n → ℝ`, each subset Heaviside product `subsetHeaviside σ₀ D τ` decomposes as the sum of
ordered regions `orderedRegion (σ₀ * ρ⁻¹) τ` over all permutations `ρ` whose descent set equals
`D`. -/
theorem subsetHeaviside_eq_sum_orderedRegion {n : ℕ} (σ₀ : Equiv.Perm (Fin n))
    (D : Finset (Fin (n - 1))) {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    subsetHeaviside σ₀ D τ =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin n) ↦
          ρ.descentSet = D.map (finPredEmbed n)),
        orderedRegion (σ₀ * ρ⁻¹) τ := by
  classical
  have hτ' : Pairwise fun i j ↦ (τ ∘ σ₀) i ≠ (τ ∘ σ₀) j :=
    fun _ _ hij ↦ hτ (σ₀.injective.ne hij)
  let π₀ : Equiv.Perm (Fin n) := Tuple.sort (τ ∘ σ₀)
  have hmono₀ : StrictMono ((τ ∘ σ₀) ∘ π₀) := by
    have hinj : Function.Injective (τ ∘ σ₀) := fun i j hij ↦ by
      by_contra hne; exact hτ' hne hij
    exact (Tuple.monotone_sort (τ ∘ σ₀)).strictMono_of_injective (hinj.comp π₀.injective)
  have hord (ρ : Equiv.Perm (Fin n)) :
      orderedRegion (σ₀ * ρ⁻¹) τ = if ρ = π₀⁻¹ then 1 else 0 := by
    rw [orderedRegion_eq_ite]
    have heq : StrictMono (τ ∘ ⇑(σ₀ * ρ⁻¹)) ↔ StrictMono ((τ ∘ σ₀) ∘ ⇑ρ⁻¹) := Iff.rfl
    rw [if_congr (heq.trans ((perm_eq_tupleSort_of_strictMono hτ' ρ⁻¹).trans inv_eq_iff_eq_inv))
      rfl rfl]
  have hdes (ρ : Equiv.Perm (Fin n)) :
      ρ.descentSet = D.map (finPredEmbed n) ↔
        ∀ j : Fin (n - 1),
          ρ ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩ <
            ρ ⟨j.1, lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩ ↔ j ∈ D := by
    constructor
    · intro h j
      rw [← mem_descentSet_iff_finPred, h, Finset.mem_map]
      exact ⟨fun ⟨k, hk, hkeq⟩ ↦ (finPredEmbed n).injective hkeq ▸ hk,
        fun hj ↦ ⟨j, hj, rfl⟩⟩
    · intro h
      ext i
      rw [Finset.mem_map]
      constructor
      · intro hi
        obtain ⟨j, rfl⟩ := descentSet_subset_range_finPred ρ i hi
        exact ⟨j, (h j).mp ((mem_descentSet_iff_finPred ρ j).mp hi), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact (mem_descentSet_iff_finPred ρ j).mpr ((h j).mpr hj)
  have hcomp (j : Fin (n - 1)) :
      τ (σ₀ ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩) <
          τ (σ₀ ⟨j.1, lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩) ↔
        π₀⁻¹ ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩ <
          π₀⁻¹ ⟨j.1, lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩ := by
    let a : Fin n := ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩
    let b : Fin n := ⟨j.1, lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩
    have h1 : τ (σ₀ a) = ((τ ∘ σ₀) ∘ π₀) (π₀⁻¹ a) := by simp
    have h2 : τ (σ₀ b) = ((τ ∘ σ₀) ∘ π₀) (π₀⁻¹ b) := by simp
    change τ (σ₀ a) < τ (σ₀ b) ↔ π₀⁻¹ a < π₀⁻¹ b
    rw [h1, h2, hmono₀.lt_iff_lt]
  simp_rw [subsetHeaviside_eq_ite σ₀ D hτ, hord]
  rw [Finset.sum_ite_eq']
  have hiff :
      (∀ j : Fin (n - 1),
          τ (σ₀ ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩) <
              τ (σ₀ ⟨j.1, lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩) ↔
            j ∈ D) ↔
        π₀⁻¹ ∈ Finset.univ.filter fun ρ : Equiv.Perm (Fin n) ↦
          ρ.descentSet = D.map (finPredEmbed n) := by
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hdes, hcomp]
  exact if_congr hiff rfl rfl

/-- **Dressed theta region expansion** (`eq:DressedThetaFinalForm`): on pairwise distinct proper
times `τ : Fin n → ℝ`, `dressedThetaN σ₀ τ` expands as the Eulerian-weighted sum of ordered
regions `∑_{ρ ∈ S_n} eulerianWeight ℝ n ρ.descentCount * orderedRegion (σ₀ * ρ⁻¹) τ`. -/
theorem dressedThetaN_eq_sum_orderedRegion {n : ℕ} (σ₀ : Equiv.Perm (Fin n))
    {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    dressedThetaN σ₀ τ =
      ∑ ρ : Equiv.Perm (Fin n),
        eulerianWeight ℝ n ρ.descentCount * orderedRegion (σ₀ * ρ⁻¹) τ := by
  classical
  rw [dressedThetaN_def]
  have hsub (D : Finset (Fin (n - 1))) :
      eulerianWeight ℝ n D.card * subsetHeaviside σ₀ D τ =
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin n) ↦
            ρ.descentSet = D.map (finPredEmbed n)),
          eulerianWeight ℝ n ρ.descentCount * orderedRegion (σ₀ * ρ⁻¹) τ := by
    rw [subsetHeaviside_eq_sum_orderedRegion σ₀ D hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hd : ρ.descentCount = D.card := by
      rw [Equiv.Perm.descentCount_def, (Finset.mem_filter.mp hρ).2, Finset.card_map]
    rw [hd]
  simp_rw [hsub]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ρ
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    let D : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun j : Fin (n - 1) ↦ finPredEmbed n j ∈ ρ.descentSet
    refine ⟨D, ?_⟩
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, D]
    exact ⟨fun hi ↦ let ⟨j, hj⟩ := descentSet_subset_range_finPred ρ i hi; ⟨j, hj ▸ hi, hj⟩,
      fun ⟨j, hj, hji⟩ ↦ hji ▸ hj⟩
  · intro D₁ _ D₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    intro ρ h1 h2
    exact hne (Finset.map_injective (finPredEmbed n) (h1.symm.trans h2))

/-! ### Proper-time region space and isomorphism `𝒯 : 𝓡_n ≃ E_n` -/

/-- Type of pairwise distinct proper-time configurations `τ : Fin n → ℝ`. -/
abbrev DistinctProperTimes (n : ℕ) : Type :=
  {τ : Fin n → ℝ // Pairwise fun i j ↦ τ i ≠ τ j}

/-- Totally ordered proper-time region indicator `R_ρ` viewed as a function on
`DistinctProperTimes n`. -/
noncomputable def orderedRegionFun (n : ℕ) (ρ : Equiv.Perm (Fin n)) :
    DistinctProperTimes n → ℝ :=
  fun τ ↦ orderedRegion ρ τ.1

lemma orderedRegionFun_def (n : ℕ) (ρ : Equiv.Perm (Fin n)) :
    orderedRegionFun n ρ = fun τ : DistinctProperTimes n ↦ orderedRegion ρ τ.1 := by rfl

lemma orderedRegionFun_apply (n : ℕ) (ρ : Equiv.Perm (Fin n)) (τ : DistinctProperTimes n) :
    orderedRegionFun n ρ τ = orderedRegion ρ τ.1 := by rfl

/-- Canonical distinct proper-time configuration `τ_i = σ⁻¹(i)` witnessing the region `R_σ`. -/
noncomputable def distinctProperTimesOfPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    DistinctProperTimes n :=
  ⟨fun i ↦ ((σ⁻¹ i : ℕ) : ℝ), fun _ _ hij h ↦
    hij (σ⁻¹.injective (Fin.ext (Nat.cast_injective h)))⟩

lemma distinctProperTimesOfPerm_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    distinctProperTimesOfPerm n σ =
      ⟨fun i ↦ ((σ⁻¹ i : ℕ) : ℝ), fun _ _ hij h ↦
        hij (σ⁻¹.injective (Fin.ext (Nat.cast_injective h)))⟩ := by rfl

@[simp]
lemma distinctProperTimesOfPerm_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (distinctProperTimesOfPerm n σ).1 i = ((σ⁻¹ i : ℕ) : ℝ) := by rfl

/-- Evaluating `orderedRegionFun n ρ` on `distinctProperTimesOfPerm n σ` gives `δ_{ρ, σ}`. -/
@[simp]
theorem orderedRegionFun_distinctProperTimesOfPerm (n : ℕ) (ρ σ : Equiv.Perm (Fin n)) :
    orderedRegionFun n ρ (distinctProperTimesOfPerm n σ) = if ρ = σ then 1 else 0 := by
  rw [orderedRegionFun_apply, orderedRegion_eq_ite]
  have hiff : StrictMono ((distinctProperTimesOfPerm n σ).1 ∘ ⇑ρ) ↔ ρ = σ := by
    constructor
    · intro hmono
      have hrel : StrictMono (σ⁻¹ * ρ : Equiv.Perm (Fin n)) := fun a b hab ↦ by
        have hlt := hmono hab
        simp only [Function.comp_apply, distinctProperTimesOfPerm_apply, Nat.cast_lt] at hlt
        exact hlt
      let iso : Fin n ≃o Fin n :=
        hrel.orderIsoOfSurjective _ (σ⁻¹ * ρ : Equiv.Perm (Fin n)).surjective
      have hiso : iso = OrderIso.refl (Fin n) := Subsingleton.elim _ _
      have hmul : σ⁻¹ * ρ = 1 :=
        Equiv.ext fun k ↦ congr_arg (fun f : Fin n ≃o Fin n ↦ f k) hiso
      exact (inv_mul_eq_one.mp hmul).symm
    · rintro rfl a b hab
      simpa [Function.comp_apply] using hab
  rw [if_congr hiff rfl rfl]

/-- Linear independence of the `n!` totally ordered region functions `orderedRegionFun n ρ` on
`DistinctProperTimes n`. -/
theorem linearIndependent_orderedRegionFun (n : ℕ) :
    LinearIndependent ℝ (orderedRegionFun n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg σ
  have h := congr_fun hg (distinctProperTimesOfPerm n σ)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    orderedRegionFun_distinctProperTimesOfPerm, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- Vector space `𝓡_n` spanned by the `n!` totally ordered proper-time region functions on
`DistinctProperTimes n` (`Sec 4.2`). -/
noncomputable def RegionSpace (n : ℕ) : Submodule ℝ (DistinctProperTimes n → ℝ) :=
  Submodule.span ℝ (Set.range (orderedRegionFun n))

lemma RegionSpace_def (n : ℕ) :
    RegionSpace n = Submodule.span ℝ (Set.range (orderedRegionFun n)) := by rfl

lemma orderedRegionFun_mem_regionSpace (n : ℕ) (ρ : Equiv.Perm (Fin n)) :
    orderedRegionFun n ρ ∈ RegionSpace n :=
  Submodule.subset_span ⟨ρ, rfl⟩

private noncomputable def regionCoordEquiv (n : ℕ) :
    (Equiv.Perm (Fin n) → ℝ) ≃ₗ[ℝ] RegionSpace n where
  toFun f := ⟨∑ ρ : Equiv.Perm (Fin n), f ρ • orderedRegionFun n ρ,
    Submodule.sum_mem _ fun ρ _ ↦
      Submodule.smul_mem _ _ (orderedRegionFun_mem_regionSpace n ρ)⟩
  map_add' f g := by ext1; simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by ext1; simp [Finset.smul_sum, smul_smul]
  invFun F ρ := F.1 (distinctProperTimesOfPerm n ρ)
  left_inv f := by
    ext ρ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      orderedRegionFun_distinctProperTimesOfPerm, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  right_inv := by
    rintro ⟨F, hF⟩; ext1; dsimp only
    rw [RegionSpace_def] at hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨σ, rfl⟩
      simp [orderedRegionFun_distinctProperTimesOfPerm]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
    | smul c x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]

/-- Linear isomorphism `𝒯 : 𝓡_n ≃ₗ[ℝ] E_n` sending each ordered proper-time region `R_ρ` to the
multilinear permutation word `w_ρ` (`eq:T-linear-map`). -/
noncomputable def regionWordEquiv (n : ℕ) : RegionSpace n ≃ₗ[ℝ] multilinearSubspace ℝ n :=
  (regionCoordEquiv n).symm.trans (multilinearEquiv ℝ n)

@[simp]
lemma regionWordEquiv_apply_coe (n : ℕ) (F : RegionSpace n) :
    ((regionWordEquiv n F : multilinearSubspace ℝ n) : FreeAlgebra ℝ (Fin n)) =
      ∑ ρ : Equiv.Perm (Fin n),
        F.1 (distinctProperTimesOfPerm n ρ) • wordOfPerm ℝ ρ := by
  rw [regionWordEquiv, LinearEquiv.trans_apply, multilinearEquiv_apply_coe]
  rfl

/-- `𝒯(R_ρ) = w_ρ` (`eq:T-linear-map`). -/
@[simp]
theorem regionWordEquiv_orderedRegionFun (n : ℕ) (ρ : Equiv.Perm (Fin n)) :
    regionWordEquiv n ⟨orderedRegionFun n ρ, orderedRegionFun_mem_regionSpace n ρ⟩ =
      ⟨wordOfPerm ℝ ρ, wordOfPerm_mem_multilinearSubspace ℝ ρ⟩ := by
  ext1
  rw [regionWordEquiv_apply_coe]
  simp [orderedRegionFun_distinctProperTimesOfPerm]

/-- Dressed Magnus theta weight `Θ_σ^M` viewed as a function on `DistinctProperTimes n`. -/
noncomputable def dressedThetaNFun (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    DistinctProperTimes n → ℝ :=
  fun τ ↦ dressedThetaN σ τ.1

lemma dressedThetaNFun_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    dressedThetaNFun n σ = fun τ : DistinctProperTimes n ↦ dressedThetaN σ τ.1 := by rfl

@[simp]
lemma dressedThetaNFun_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (τ : DistinctProperTimes n) :
    dressedThetaNFun n σ τ = dressedThetaN σ τ.1 := by rfl

lemma dressedThetaNFun_eq_sum_orderedRegionFun (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    dressedThetaNFun n σ =
      ∑ ρ : Equiv.Perm (Fin n),
        eulerianWeight ℝ n ρ.descentCount • orderedRegionFun n (σ * ρ⁻¹) := by
  ext τ
  simp only [dressedThetaNFun_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    orderedRegionFun_apply]
  exact dressedThetaN_eq_sum_orderedRegion σ τ.2

/-- Every dressed Magnus theta function `Θ_σ^M` belongs to `RegionSpace n`. -/
theorem dressedThetaN_mem_regionSpace (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    dressedThetaNFun n σ ∈ RegionSpace n := by
  rw [dressedThetaNFun_eq_sum_orderedRegionFun]
  exact Submodule.sum_mem _ fun ρ _ ↦
    Submodule.smul_mem _ _ (orderedRegionFun_mem_regionSpace n (σ * ρ⁻¹))

/-- For `1 ≤ n`, `adjointEulerianProj (wordOfPerm ℝ σ)` belongs to `multilinearSubspace ℝ n`. -/
theorem adjointEulerianProj_wordOfPerm_mem_multilinearSubspace {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    adjointEulerianProj (wordOfPerm ℝ σ) ∈ multilinearSubspace ℝ n := by
  rw [adjointEulerianProj_wordOfPerm hn]
  exact Submodule.sum_mem _ fun ρ _ ↦
    Submodule.smul_mem _ _ (wordOfPerm_mem_multilinearSubspace ℝ (σ * ρ⁻¹))

/-- **Central dictionary** (`eq:ThetaAdjointEulerian`): under `𝒯 = regionWordEquiv n`, the dressed
Magnus theta function `Θ_σ^M` maps to the adjoint Eulerian projection `π₁*(w_σ)`. -/
theorem regionWordEquiv_dressedThetaN {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    regionWordEquiv n ⟨dressedThetaNFun n σ, dressedThetaN_mem_regionSpace n σ⟩ =
      ⟨adjointEulerianProj (wordOfPerm ℝ σ),
        adjointEulerianProj_wordOfPerm_mem_multilinearSubspace hn σ⟩ := by
  ext1
  have hmem :
      (⟨dressedThetaNFun n σ, dressedThetaN_mem_regionSpace n σ⟩ : RegionSpace n) =
        ∑ ρ : Equiv.Perm (Fin n),
          eulerianWeight ℝ n ρ.descentCount •
            ⟨orderedRegionFun n (σ * ρ⁻¹), orderedRegionFun_mem_regionSpace n (σ * ρ⁻¹)⟩ := by
    ext1
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul]
    exact dressedThetaNFun_eq_sum_orderedRegionFun n σ
  rw [hmem, map_sum, Submodule.coe_sum]
  simp only [map_smul, SetLike.val_smul, regionWordEquiv_orderedRegionFun,
    adjointEulerianProj_wordOfPerm hn]

/-! ### Iterated list shuffles and general shuffle cancellation -/

/-- Recursive binary list shuffle producing all interleavings of two lists while preserving
internal orderings. -/
def listBinaryShuffle {A : Type*} : List A → List A → List (List A)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
    (listBinaryShuffle u (b :: v)).map (a :: ·) ++
      (listBinaryShuffle (a :: u) v).map (b :: ·)

@[simp]
lemma listBinaryShuffle_nil_left {A : Type*} (v : List A) : listBinaryShuffle [] v = [v] := by
  rw [listBinaryShuffle]

@[simp]
lemma listBinaryShuffle_nil_right {A : Type*} : ∀ u : List A, listBinaryShuffle u [] = [u]
  | [] => by rw [listBinaryShuffle]
  | _ :: _ => by rw [listBinaryShuffle]

@[simp]
lemma listBinaryShuffle_cons_cons {A : Type*} (a : A) (u : List A) (b : A) (v : List A) :
    listBinaryShuffle (a :: u) (b :: v) =
      (listBinaryShuffle u (b :: v)).map (a :: ·) ++
        (listBinaryShuffle (a :: u) v).map (b :: ·) := by
  rw [listBinaryShuffle]

/-- Iterated list shuffle collecting all interleavings of a list of lists `Ls`. -/
def listIteratedShuffle {A : Type*} : List (List A) → List (List A)
  | [] => [[]]
  | l :: ls => (listIteratedShuffle ls).flatMap (listBinaryShuffle l)

@[simp]
lemma listIteratedShuffle_nil {A : Type*} :
    listIteratedShuffle ([] : List (List A)) = [[]] := by rfl

@[simp]
lemma listIteratedShuffle_cons {A : Type*} (l : List A) (ls : List (List A)) :
    listIteratedShuffle (l :: ls) = (listIteratedShuffle ls).flatMap (listBinaryShuffle l) := by
  rfl

private lemma length_mem_listBinaryShuffle {A : Type*} :
    ∀ {u v w : List A}, w ∈ listBinaryShuffle u v → w.length = u.length + v.length
  | [], v, w, hw => by rw [listBinaryShuffle_nil_left, List.mem_singleton] at hw; subst hw; simp
  | a :: u, [], w, hw => by
    rw [listBinaryShuffle_nil_right, List.mem_singleton] at hw; subst hw; simp
  | a :: u, b :: v, w, hw => by
    rw [listBinaryShuffle_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · have ih := length_mem_listBinaryShuffle hw'; simp only [List.length_cons] at ih ⊢; omega
    · have ih := length_mem_listBinaryShuffle hw'; simp only [List.length_cons] at ih ⊢; omega

private lemma sum_map_cons_wordBasis (R : Type*) [CommRing R] {A : Type*} (x : A)
    (L : List (List A)) :
    ((L.map (x :: ·)).map fun z ↦ wordBasis R (FreeMonoid.ofList z)).sum =
      FreeAlgebra.ι R x * (L.map fun z ↦ wordBasis R (FreeMonoid.ofList z)).sum := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    have hz : FreeMonoid.ofList (x :: z) = FreeMonoid.of x * FreeMonoid.ofList z := rfl
    simp only [List.map_cons, List.sum_cons, hz, wordBasis_mul, wordBasis_of, ih, mul_add]

private lemma tensorWordPairing_ι_mul {R A : Type*} [CommRing R] [DecidableEq A]
    (c a b : A) (T : FreeAlgebra R A ⊗[R] FreeAlgebra R A) (U V : FreeAlgebra R A) :
    tensorWordPairing ((FreeAlgebra.ι R c ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R c) * T)
        ((FreeAlgebra.ι R a * U) ⊗ₜ[R] (FreeAlgebra.ι R b * V)) =
      (if c = a then tensorWordPairing T (U ⊗ₜ[R] (FreeAlgebra.ι R b * V)) else 0) +
        (if c = b then tensorWordPairing T ((FreeAlgebra.ι R a * U) ⊗ₜ[R] V) else 0) := by
  induction T using TensorProduct.inductionOn with
  | tmul T₁ T₂ =>
    simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
      LinearMap.add_apply, tensorWordPairing_tmul, wordPairing_ι_mul_left]
    split_ifs <;> simp
  | add X Y hX hY =>
    simp only [mul_add, map_add, LinearMap.add_apply, hX, hY]
    split_ifs <;> abel

private lemma wordPairing_shuffleProduct_eq_listBinaryShuffle (R : Type*) [CommRing R]
    {A : Type*} :
    ∀ (w u v : List A),
      wordPairing (wordBasis R (FreeMonoid.ofList w))
          (shuffleProduct (wordBasis R (FreeMonoid.ofList u))
            (wordBasis R (FreeMonoid.ofList v))) =
        wordPairing (wordBasis R (FreeMonoid.ofList w))
          ((listBinaryShuffle u v).map fun z ↦ wordBasis R (FreeMonoid.ofList z)).sum
  | w, [], v => by
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    simp [h1]
  | w, a :: u, [] => by
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    simp [h1]
  | [], a :: u, b :: v => by
    classical
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    have ha : FreeMonoid.ofList (a :: u) = FreeMonoid.of a * FreeMonoid.ofList u := rfl
    have hb : FreeMonoid.ofList (b :: v) = FreeMonoid.of b * FreeMonoid.ofList v := rfl
    rw [h1, wordBasis_one, ← wordEpsilon_eq_wordPairing_one, ← wordEpsilon_eq_wordPairing_one,
      wordEpsilon_shuffleProduct, ha, wordBasis_mul, wordBasis_of, map_mul, wordEpsilon_ι,
      zero_mul, zero_mul, map_list_sum, List.map_map]
    symm
    refine List.sum_eq_zero fun r hr ↦ ?_
    rcases List.mem_map.mp hr with ⟨z, hz, rfl⟩
    have hlen := length_mem_listBinaryShuffle hz
    simp only [List.length_cons] at hlen
    have hne : FreeMonoid.ofList z ≠ (1 : FreeMonoid A) := fun h ↦ by
      have hl : z.length = 0 := by simpa using congr_arg (fun m : FreeMonoid A ↦ m.toList.length) h
      omega
    simp [wordEpsilon_wordBasis, hne]
  | c :: w', a :: u, b :: v => by
    classical
    have hc : FreeMonoid.ofList (c :: w') = FreeMonoid.of c * FreeMonoid.ofList w' := rfl
    have ha : FreeMonoid.ofList (a :: u) = FreeMonoid.of a * FreeMonoid.ofList u := rfl
    have hb : FreeMonoid.ofList (b :: v) = FreeMonoid.of b * FreeMonoid.ofList v := rfl
    have ha' : FreeAlgebra.ι R a * wordBasis R (FreeMonoid.ofList u) =
        wordBasis R (FreeMonoid.ofList (a :: u)) := by rw [ha, wordBasis_mul, wordBasis_of]
    have hb' : FreeAlgebra.ι R b * wordBasis R (FreeMonoid.ofList v) =
        wordBasis R (FreeMonoid.ofList (b :: v)) := by rw [hb, wordBasis_mul, wordBasis_of]
    have hB :
        ((listBinaryShuffle (a :: u) (b :: v)).map fun z ↦
            wordBasis R (FreeMonoid.ofList z)).sum =
          FreeAlgebra.ι R a *
              ((listBinaryShuffle u (b :: v)).map fun z ↦ wordBasis R (FreeMonoid.ofList z)).sum +
            FreeAlgebra.ι R b *
              ((listBinaryShuffle (a :: u) v).map fun z ↦
                wordBasis R (FreeMonoid.ofList z)).sum := by
      rw [listBinaryShuffle_cons_cons, List.map_append, List.sum_append, sum_map_cons_wordBasis,
        sum_map_cons_wordBasis]
    rw [hB, hc, wordBasis_mul, wordBasis_of, wordPairing_shuffleProduct_eq, map_mul,
      shuffleCoprod_ι]
    nth_rw 1 [ha]
    nth_rw 1 [hb]
    rw [wordBasis_mul, wordBasis_of, wordBasis_mul, wordBasis_of, tensorWordPairing_ι_mul,
      ← wordPairing_shuffleProduct_eq, ← wordPairing_shuffleProduct_eq, ha', hb',
      wordPairing_shuffleProduct_eq_listBinaryShuffle R w' u (b :: v),
      wordPairing_shuffleProduct_eq_listBinaryShuffle R w' (a :: u) v,
      map_add, wordPairing_ι_mul_left, wordPairing_ι_mul_left]

private lemma shuffleProduct_wordBasis_eq_listBinaryShuffle (R : Type*) [CommRing R]
    {A : Type*} (u v : List A) :
    shuffleProduct (wordBasis R (FreeMonoid.ofList u)) (wordBasis R (FreeMonoid.ofList v)) =
      ((listBinaryShuffle u v).map fun w ↦ wordBasis R (FreeMonoid.ofList w)).sum := by
  classical
  refine wordCoeff_inj R fun w ↦ ?_
  rw [← wordPairing_wordBasis_left, ← wordPairing_wordBasis_left]
  have hw : w = FreeMonoid.ofList w.toList := (FreeMonoid.ofList_toList w).symm
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  exact wordPairing_shuffleProduct_eq_listBinaryShuffle R w.toList u v

private lemma perm_of_mem_listBinaryShuffle {A : Type*} :
    ∀ {u v w : List A}, w ∈ listBinaryShuffle u v → w.Perm (u ++ v)
  | [], v, w, hw => by
    rw [listBinaryShuffle_nil_left, List.mem_singleton] at hw; subst hw; simp
  | a :: u, [], w, hw => by
    rw [listBinaryShuffle_nil_right, List.mem_singleton] at hw; subst hw; simp
  | a :: u, b :: v, w, hw => by
    rw [listBinaryShuffle_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · exact (perm_of_mem_listBinaryShuffle hw').cons a
    · exact ((perm_of_mem_listBinaryShuffle hw').cons b).trans
        (List.perm_middle (a := b) (l₁ := a :: u) (l₂ := v)).symm

private lemma perm_of_mem_listIteratedShuffle {A : Type*} :
    ∀ {Ls : List (List A)} {w : List A}, w ∈ listIteratedShuffle Ls → w.Perm Ls.flatten
  | [], w, hw => by rw [listIteratedShuffle_nil, List.mem_singleton] at hw; subst hw; simp
  | l :: ls, w, hw => by
    rw [listIteratedShuffle_cons, List.mem_flatMap] at hw
    rcases hw with ⟨w', hw', hww'⟩
    exact (perm_of_mem_listBinaryShuffle hww').trans
      ((perm_of_mem_listIteratedShuffle hw').append_left l)

private lemma filter_mem_of_mem_listBinaryShuffle {A : Type*} [DecidableEq A] :
    ∀ {u v w : List A}, List.Disjoint u v → w ∈ listBinaryShuffle u v →
      w.filter (· ∈ u) = u ∧ w.filter (· ∈ v) = v
  | [], v, w, _, hw => by
    rw [listBinaryShuffle_nil_left, List.mem_singleton] at hw; subst hw
    exact ⟨by simp, by simp [List.filter_eq_self]⟩
  | a :: u, [], w, _, hw => by
    rw [listBinaryShuffle_nil_right, List.mem_singleton] at hw; subst hw
    refine ⟨List.filter_eq_self.mpr fun x hx ↦ by simp [hx], by simp⟩
  | a :: u, b :: v, w, hdisj, hw => by
    have ha_v : a ∉ v := fun h ↦ hdisj List.mem_cons_self (List.mem_cons_of_mem b h)
    have hb_u : b ∉ u := fun h ↦ hdisj (List.mem_cons_of_mem a h) List.mem_cons_self
    have hab : a ≠ b := fun h ↦ hdisj List.mem_cons_self (h ▸ List.mem_cons_self)
    have hdisj1 : List.Disjoint u (b :: v) := fun x hx ↦ hdisj (List.mem_cons_of_mem a hx)
    have hdisj2 : List.Disjoint (a :: u) v := fun x hx hv ↦ hdisj hx (List.mem_cons_of_mem b hv)
    rw [listBinaryShuffle_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · have ih := filter_mem_of_mem_listBinaryShuffle hdisj1 hw'
      have hfu : w'.filter (· ∈ a :: u) = w'.filter (· ∈ u) :=
        List.filter_congr fun x hx ↦ by
          have hxm : x ∈ u ∨ x = b ∨ x ∈ v := by
            simpa using (perm_of_mem_listBinaryShuffle hw').mem_iff.mp hx
          rcases eq_or_ne x a with rfl | hxa
          · have hxu : x ∈ u := hxm.elim id fun h ↦ h.elim (absurd · hab) (absurd · ha_v)
            simp [hxu]
          · simp [hxa]
      have ha_bv : a ∉ b :: v := by simp [hab, ha_v]
      refine ⟨?_, ?_⟩
      · rw [List.filter_cons]
        simp only [decide_eq_true_eq, List.mem_cons_self, ↓reduceIte, hfu, ih.1]
      · rw [List.filter_cons]; simp only [decide_eq_true_eq, ha_bv, ↓reduceIte, ih.2]
    · have ih := filter_mem_of_mem_listBinaryShuffle hdisj2 hw'
      have hfv : w'.filter (· ∈ b :: v) = w'.filter (· ∈ v) :=
        List.filter_congr fun x hx ↦ by
          have hxm : x = a ∨ x ∈ u ∨ x ∈ v := by
            simpa [or_assoc] using (perm_of_mem_listBinaryShuffle hw').mem_iff.mp hx
          rcases eq_or_ne x b with rfl | hxb
          · have hxv : x ∈ v := hxm.elim (absurd · hab.symm) (·.elim (absurd · hb_u) id)
            simp [hxv]
          · simp [hxb]
      have hb_au : b ∉ a :: u := by simp [hab.symm, hb_u]
      refine ⟨?_, ?_⟩
      · rw [List.filter_cons]; simp only [decide_eq_true_eq, hb_au, ↓reduceIte, ih.1]
      · rw [List.filter_cons]
        simp only [decide_eq_true_eq, List.mem_cons_self, ↓reduceIte, hfv, ih.2]

private lemma filter_not_mem_of_mem_listBinaryShuffle {A : Type*} [DecidableEq A]
    {u v w : List A} (hdisj : List.Disjoint u v) (hw : w ∈ listBinaryShuffle u v) :
    w.filter (· ∉ u) = v := by
  have hp : w.Perm (u ++ v) := perm_of_mem_listBinaryShuffle hw
  have hcongr : w.filter (· ∉ u) = w.filter (· ∈ v) :=
    List.filter_congr fun x hx ↦ by
      rcases List.mem_append.mp (hp.mem_iff.mp hx) with hxu | hxv
      · have hnv : x ∉ v := fun h ↦ hdisj hxu h
        simp [hxu, hnv]
      · have hnu : x ∉ u := fun h ↦ hdisj h hxv
        simp [hxv, hnu]
  rw [hcongr, (filter_mem_of_mem_listBinaryShuffle hdisj hw).2]

private lemma nodup_listBinaryShuffle {A : Type*} :
    ∀ {u v : List A}, (u ++ v).Nodup → (listBinaryShuffle u v).Nodup
  | [], v, _ => by simp
  | a :: u, [], _ => by simp
  | a :: u, b :: v, hnd => by
    have hnd1 : (u ++ b :: v).Nodup := hnd.of_cons
    have hnd2 : ((a :: u) ++ v).Nodup :=
      ((List.perm_middle (a := b) (l₁ := a :: u) (l₂ := v)).symm.nodup_iff.mpr hnd).of_cons
    have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    rw [listBinaryShuffle_cons_cons, List.nodup_append]
    refine ⟨(nodup_listBinaryShuffle hnd1).map fun _ _ h ↦ (List.cons.inj h).2,
      (nodup_listBinaryShuffle hnd2).map fun _ _ h ↦ (List.cons.inj h).2, ?_⟩
    intro w₁ hw1 w₂ hw2 h
    rcases List.mem_map.mp hw1 with ⟨u₁, _, rfl⟩
    rcases List.mem_map.mp hw2 with ⟨u₂, _, rfl⟩
    exact hab (List.cons.inj h).1

private lemma nodup_listIteratedShuffle {A : Type*} :
    ∀ {Ls : List (List A)}, Ls.flatten.Nodup → (listIteratedShuffle Ls).Nodup
  | [], _ => by simp
  | l :: ls, hnd => by
    classical
    rw [List.flatten_cons, List.nodup_append] at hnd
    rcases hnd with ⟨hl_nd, hls_nd, hdisj⟩
    have ih := nodup_listIteratedShuffle hls_nd
    rw [listIteratedShuffle_cons, List.nodup_flatMap]
    refine ⟨fun w' hw' ↦ nodup_listBinaryShuffle ?_, ?_⟩
    · have hp : w'.Perm ls.flatten := perm_of_mem_listIteratedShuffle hw'
      rw [List.nodup_append]
      exact ⟨hl_nd, hp.symm.nodup hls_nd,
        fun x hxl y hxw heq ↦ hdisj x hxl y (hp.mem_iff.mp hxw) heq⟩
    · refine (List.nodup_iff_pairwise_ne.mp ih).imp_of_mem fun {w₁ w₂} hw₁ hw₂ hne ↦ ?_
      rw [Function.onFun, List.disjoint_left]
      intro w h1 h2
      have hd1 : List.Disjoint l w₁ := fun x hxl hxw ↦
        hdisj x hxl x ((perm_of_mem_listIteratedShuffle hw₁).mem_iff.mp hxw) rfl
      have hd2 : List.Disjoint l w₂ := fun x hxl hxw ↦
        hdisj x hxl x ((perm_of_mem_listIteratedShuffle hw₂).mem_iff.mp hxw) rfl
      exact hne ((filter_not_mem_of_mem_listBinaryShuffle hd1 h1).symm.trans
        (filter_not_mem_of_mem_listBinaryShuffle hd2 h2))

private lemma sum_map_flatMap {A B : Type*} [AddCommMonoid B] (L : List (List A))
    (f : List A → List (List A)) (g : List A → B) :
    ((L.flatMap f).map g).sum = (L.map fun x ↦ ((f x).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma wordBasis_listIteratedShuffle (R : Type*) [CommRing R] {A : Type*} :
    ∀ Ls : List (List A),
      ((listIteratedShuffle Ls).map fun w ↦ wordBasis R (FreeMonoid.ofList w)).sum =
        iteratedShuffle (Ls.map fun l ↦ wordBasis R (FreeMonoid.ofList l))
  | [] => by
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    simp [h1]
  | l :: ls => by
    rw [listIteratedShuffle_cons, List.map_cons, iteratedShuffle_cons,
      ← wordBasis_listIteratedShuffle R ls, sum_map_flatMap, map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun w' _ ↦ ?_
    exact (shuffleProduct_wordBasis_eq_listBinaryShuffle R l w').symm

private lemma filter_cons_eq_of_notMem {A : Type*} [DecidableEq A] {x : A} {w s : List A}
    (hx : x ∉ w) : w.filter (· ∈ x :: s) = w.filter (· ∈ s) :=
  List.filter_congr fun y hy ↦ by simp [show y ≠ x from fun h ↦ hx (h ▸ hy)]

private lemma mem_listBinaryShuffle_iff {A : Type*} [DecidableEq A] :
    ∀ {w u v : List A}, (u ++ v).Nodup → w.Perm (u ++ v) →
      (w ∈ listBinaryShuffle u v ↔ w.filter (· ∈ u) = u ∧ w.filter (· ∈ v) = v)
  | [], u, v, _, hp => by
    have huv : u = [] ∧ v = [] := by simpa using hp.symm.length_eq
    rcases huv with ⟨rfl, rfl⟩; simp
  | x :: w', u, v, hnd, hp => by
    have hdisj : List.Disjoint u v :=
      fun a hau hav ↦ (List.nodup_append.mp hnd).2.2 a hau a hav rfl
    refine ⟨fun hw ↦ filter_mem_of_mem_listBinaryShuffle hdisj hw, ?_⟩
    rintro ⟨hfu, hfv⟩
    have hx_notin : x ∉ w' := (List.nodup_cons.mp (hp.symm.nodup hnd)).1
    have hx_uv : x ∈ u ++ v := hp.mem_iff.mp List.mem_cons_self
    rcases List.mem_append.mp hx_uv with hxu | hxv
    · rcases u with _ | ⟨a, u'⟩
      · simp at hxu
      · have hxa : x = a := by
          have hfu' := hfu
          rw [List.filter_cons] at hfu'
          simp only [decide_eq_true_eq, hxu, ↓reduceIte] at hfu'
          exact (List.cons.inj hfu').1
        subst hxa
        have hx_v : x ∉ v := fun h ↦ hdisj List.mem_cons_self h
        have hf_u' : w'.filter (· ∈ u') = u' := by
          rw [List.filter_cons] at hfu
          simp only [decide_eq_true_eq, List.mem_cons_self, ↓reduceIte] at hfu
          exact (filter_cons_eq_of_notMem hx_notin) ▸ (List.cons.inj hfu).2
        have hf_v : w'.filter (· ∈ v) = v := by simpa [List.filter_cons, hx_v] using hfv
        have hw' := (mem_listBinaryShuffle_iff hnd.of_cons
          (by simpa using hp.cons_inv)).mpr ⟨hf_u', hf_v⟩
        rcases v with _ | ⟨b, v'⟩
        · rw [listBinaryShuffle_nil_right, List.mem_singleton] at hw'
          subst hw'; simp
        · rw [listBinaryShuffle_cons_cons, List.mem_append, List.mem_map]
          exact Or.inl ⟨w', hw', rfl⟩
    · have hnxu : x ∉ u := fun h ↦ hdisj h hxv
      rcases v with _ | ⟨b, v'⟩
      · simp at hxv
      · have hxb : x = b := by
          have hfv' := hfv
          rw [List.filter_cons] at hfv'
          simp only [decide_eq_true_eq, hxv, ↓reduceIte] at hfv'
          exact (List.cons.inj hfv').1
        subst hxb
        have hnd' : (u ++ v').Nodup :=
          ((List.perm_middle (a := x) (l₁ := u) (l₂ := v')).symm.nodup_iff.mpr hnd).of_cons
        have hf_u : w'.filter (· ∈ u) = u := by simpa [List.filter_cons, hnxu] using hfu
        have hf_v' : w'.filter (· ∈ v') = v' := by
          rw [List.filter_cons] at hfv
          simp only [decide_eq_true_eq, List.mem_cons_self, ↓reduceIte] at hfv
          exact (filter_cons_eq_of_notMem hx_notin) ▸ (List.cons.inj hfv).2
        have hp' : w'.Perm (u ++ v') :=
          (hp.trans (List.perm_middle (a := x) (l₁ := u) (l₂ := v'))).cons_inv
        have hw' := (mem_listBinaryShuffle_iff hnd' hp').mpr ⟨hf_u, hf_v'⟩
        rcases u with _ | ⟨a, u'⟩
        · rw [listBinaryShuffle_nil_left, List.mem_singleton] at hw'
          subst hw'; simp
        · rw [listBinaryShuffle_cons_cons, List.mem_append]
          exact Or.inr (List.mem_map.mpr ⟨w', hw', rfl⟩)

private lemma filter_mem_filter_notMem {A : Type*} [DecidableEq A] {w l l' : List A}
    (hd : List.Disjoint l l') :
    (w.filter (· ∉ l)).filter (· ∈ l') = w.filter (· ∈ l') := by
  rw [List.filter_filter]
  refine List.filter_congr fun x _ ↦ ?_
  by_cases hx : x ∈ l'
  · simp [hx, show x ∉ l from fun h ↦ hd h hx]
  · simp [hx]

private lemma mem_listIteratedShuffle_iff {A : Type*} [DecidableEq A] :
    ∀ {Ls : List (List A)} {w : List A}, Ls.flatten.Nodup → w.Perm Ls.flatten →
      (w ∈ listIteratedShuffle Ls ↔ ∀ l ∈ Ls, w.filter (· ∈ l) = l)
  | [], w, _, hp => by
    rw [List.flatten_nil] at hp
    have hw : w = [] := hp.eq_nil
    subst hw; simp
  | l :: ls, w, hnd, hp => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    rcases hnd with ⟨hl_nd, hls_nd, hdisj⟩
    constructor
    · intro hw l' hl'
      rw [listIteratedShuffle_cons, List.mem_flatMap] at hw
      rcases hw with ⟨w', hw', hww'⟩
      have hd' : List.Disjoint l w' := fun x hxl hxw ↦
        hdisj x hxl x ((perm_of_mem_listIteratedShuffle hw').mem_iff.mp hxw) rfl
      rcases List.mem_cons.mp hl' with rfl | hl's
      · exact (filter_mem_of_mem_listBinaryShuffle hd' hww').1
      · have ih := (mem_listIteratedShuffle_iff hls_nd
          (perm_of_mem_listIteratedShuffle hw')).mp hw' l' hl's
        have hdl' : List.Disjoint l l' := fun x hxl hxl' ↦
          hdisj x hxl x (List.mem_flatten.mpr ⟨l', hl's, hxl'⟩) rfl
        rw [← filter_mem_filter_notMem hdl', filter_not_mem_of_mem_listBinaryShuffle hd' hww']
        exact ih
    · intro hfilt
      let w' := w.filter (· ∉ l)
      have hpw' : w'.Perm ls.flatten := by
        have hf := hp.filter (fun x ↦ decide (x ∉ l))
        have hl0 : l.filter (· ∉ l) = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [hx]
        have hls0 : ls.flatten.filter (· ∉ l) = ls.flatten :=
          List.filter_eq_self.mpr fun x hx ↦ by
            simp only [decide_eq_true_eq]
            exact fun hxl ↦ hdisj x hxl x hx rfl
        rw [List.flatten_cons, List.filter_append, hl0, hls0, List.nil_append] at hf
        exact hf
      have hw'_mem : w' ∈ listIteratedShuffle ls := by
        refine (mem_listIteratedShuffle_iff hls_nd hpw').mpr fun l' hl's ↦ ?_
        have hdl' : List.Disjoint l l' := fun x hxl hxl' ↦
          hdisj x hxl x (List.mem_flatten.mpr ⟨l', hl's, hxl'⟩) rfl
        rw [filter_mem_filter_notMem hdl']
        exact hfilt l' (List.mem_cons_of_mem l hl's)
      have hnd2 : (l ++ w').Nodup :=
        List.nodup_append.mpr ⟨hl_nd, hpw'.symm.nodup hls_nd,
          fun x hxl y hxw heq ↦ hdisj x hxl y (hpw'.mem_iff.mp hxw) heq⟩
      have hp2 : w.Perm (l ++ w') := hp.trans (hpw'.symm.append_left l)
      have hw'_filt : w.filter (· ∈ w') = w' :=
        List.filter_congr fun x hx ↦ by simp [w', hx]
      rw [listIteratedShuffle_cons, List.mem_flatMap]
      exact ⟨w', hw'_mem, (mem_listBinaryShuffle_iff hnd2 hp2).mpr
        ⟨hfilt l List.mem_cons_self, hw'_filt⟩⟩

/-- Finite set of permutations `ρ : Equiv.Perm (Fin n)` whose one-line word `List.ofFn ρ`
belongs to the iterated list shuffle `listIteratedShuffle Ls`. -/
def shufflePermFinset {n : ℕ} (Ls : List (List (Fin n))) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun ρ : Equiv.Perm (Fin n) ↦ List.ofFn ρ ∈ listIteratedShuffle Ls

lemma shufflePermFinset_def {n : ℕ} (Ls : List (List (Fin n))) :
    shufflePermFinset Ls =
      Finset.univ.filter fun ρ : Equiv.Perm (Fin n) ↦ List.ofFn ρ ∈ listIteratedShuffle Ls := by
  rfl

@[simp]
lemma mem_shufflePermFinset_iff {n : ℕ} (Ls : List (List (Fin n))) (ρ : Equiv.Perm (Fin n)) :
    ρ ∈ shufflePermFinset Ls ↔ List.ofFn ρ ∈ listIteratedShuffle Ls := by
  simp [shufflePermFinset_def]

private lemma perm_of_list_perm_finRange {n : ℕ} {w : List (Fin n)}
    (hw : w.Perm (List.finRange n)) : ∃ ρ : Equiv.Perm (Fin n), List.ofFn ρ = w := by
  have hlen : w.length = n := by simpa using hw.length_eq
  have hnd : w.Nodup := hw.symm.nodup (List.nodup_finRange n)
  let f : Fin n → Fin n := fun i ↦ w[i.1]'(by omega)
  have hinj : Function.Injective f := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp [f]

/-- When `Ls.flatten` is a permutation of `List.finRange n`, the iterated shuffle product of the
block words equals `∑ ρ ∈ shufflePermFinset Ls, wordOfPerm R ρ`. -/
theorem iteratedShuffle_of_perm_flatten (R : Type*) [CommRing R] {n : ℕ}
    {Ls : List (List (Fin n))} (hperm : Ls.flatten.Perm (List.finRange n)) :
    iteratedShuffle (Ls.map fun l ↦ wordBasis R (FreeMonoid.ofList l)) =
      ∑ ρ ∈ shufflePermFinset Ls, wordOfPerm R ρ := by
  rw [← wordBasis_listIteratedShuffle R Ls]
  have hnd : (listIteratedShuffle Ls).Nodup :=
    nodup_listIteratedShuffle (hperm.symm.nodup (List.nodup_finRange n))
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_bij (fun w hw ↦ Classical.choose
      (perm_of_list_perm_finRange ((perm_of_mem_listIteratedShuffle
        (List.mem_toFinset.mp hw)).trans hperm)))
    ?_ ?_ ?_ ?_
  · intro w hw
    have hspec := Classical.choose_spec (perm_of_list_perm_finRange
      ((perm_of_mem_listIteratedShuffle (List.mem_toFinset.mp hw)).trans hperm))
    rw [mem_shufflePermFinset_iff, hspec]
    exact List.mem_toFinset.mp hw
  · intro w₁ hw₁ w₂ hw₂ heq
    have hs1 := Classical.choose_spec (perm_of_list_perm_finRange
      ((perm_of_mem_listIteratedShuffle (List.mem_toFinset.mp hw₁)).trans hperm))
    have hs2 := Classical.choose_spec (perm_of_list_perm_finRange
      ((perm_of_mem_listIteratedShuffle (List.mem_toFinset.mp hw₂)).trans hperm))
    rw [← hs1, ← hs2, heq]
  · intro ρ hρ
    have hmem : List.ofFn ρ ∈ (listIteratedShuffle Ls).toFinset :=
      List.mem_toFinset.mpr ((mem_shufflePermFinset_iff Ls ρ).mp hρ)
    refine ⟨List.ofFn ρ, hmem, ?_⟩
    have hs := Classical.choose_spec (perm_of_list_perm_finRange
      ((perm_of_mem_listIteratedShuffle (List.mem_toFinset.mp hmem)).trans hperm))
    exact Equiv.coe_fn_injective (List.ofFn_inj.mp hs)
  · intro w hw
    have hs := Classical.choose_spec (perm_of_list_perm_finRange
      ((perm_of_mem_listIteratedShuffle (List.mem_toFinset.mp hw)).trans hperm))
    rw [wordOfPerm_def, wordOfTuple_def, hs]

/-- **General shuffle annihilation formula** (`eq:GeneralShuffleFormula`,
`eq:proof-GeneralShuffleFormula`): for any partition of `{0, …, n - 1}` into `k ≥ 2` non-empty
disjoint blocks `Ls` and any pairwise distinct proper times `τ`,
`∑_{ρ ∈ shufflePermFinset Ls} Θ_ρ^M(τ) = 0`. -/
theorem sum_shuffle_dressedThetaN_eq_zero {n : ℕ} {Ls : List (List (Fin n))}
    (hlen : 2 ≤ Ls.length) (hne : ∀ l ∈ Ls, l ≠ [])
    (hperm : Ls.flatten.Perm (List.finRange n)) {τ : Fin n → ℝ}
    (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    ∑ ρ ∈ shufflePermFinset Ls, dressedThetaN ρ τ = 0 := by
  have hn : 1 ≤ n := by
    rcases Ls with _ | ⟨l, _⟩
    · simp at hlen
    · have hlpos : 0 < l.length := List.length_pos_of_ne_nil (hne l List.mem_cons_self)
      have hfl := hperm.length_eq
      simp only [List.flatten_cons, List.length_append, List.length_finRange] at hfl
      omega
  have heps : ∀ U ∈ Ls.map fun l ↦ wordBasis ℝ (FreeMonoid.ofList l),
      wordEpsilon ℝ (Fin n) U = 0 := by
    intro U hU
    rcases List.mem_map.mp hU with ⟨l, hl, rfl⟩
    have hlpos : 1 ≤ l.length := List.length_pos_of_ne_nil (hne l hl)
    have hword : wordBasis ℝ (FreeMonoid.ofList l) =
        wordOfTuple ℝ (fun i : Fin l.length ↦ l[i.1]'(i.2)) := by
      rw [wordOfTuple_def, List.ofFn_getElem]
    rw [hword]
    exact wordEpsilon_wordOfTuple ℝ hlpos _
  have hann : adjointEulerianProj (∑ ρ ∈ shufflePermFinset Ls, wordOfPerm ℝ ρ) = 0 := by
    rw [← iteratedShuffle_of_perm_flatten ℝ hperm]
    exact adjointEulerianProj_iteratedShuffle_eq_zero (by simpa using hlen) heps
  let F : DistinctProperTimes n → ℝ := fun t ↦ ∑ ρ ∈ shufflePermFinset Ls, dressedThetaN ρ t.1
  have hF_eq : F = ∑ ρ ∈ shufflePermFinset Ls, dressedThetaNFun n ρ := by ext t; simp [F]
  have hF_mem : F ∈ RegionSpace n := by
    rw [hF_eq]
    exact Submodule.sum_mem _ fun ρ _ ↦ dressedThetaN_mem_regionSpace n ρ
  have hF_sum : (⟨F, hF_mem⟩ : RegionSpace n) =
      ∑ ρ ∈ shufflePermFinset Ls, ⟨dressedThetaNFun n ρ, dressedThetaN_mem_regionSpace n ρ⟩ := by
    ext1; simp [hF_eq]
  have hTF : (regionWordEquiv n ⟨F, hF_mem⟩ : multilinearSubspace ℝ n) = 0 := by
    ext1
    rw [hF_sum, map_sum, Submodule.coe_sum]
    simp only [regionWordEquiv_dressedThetaN hn]
    rw [← map_sum]
    exact hann
  have hF0 : (⟨F, hF_mem⟩ : RegionSpace n) = 0 := (regionWordEquiv n).injective (by simpa using hTF)
  exact congr_fun (congr_arg Subtype.val hF0) ⟨τ, hτ⟩

/-! ### Disconnected vanishing, hyperclassical vanishing, edge reduction, and tree survival -/

/-- Ordered block word obtained by permuting the sorted vertex finset `S` via `e`. -/
def blockWord {n : ℕ} (S : Finset (Fin n)) (e : Equiv.Perm (Fin S.card)) : List (Fin n) :=
  List.ofFn (S.orderEmbOfFin rfl ∘ e)

lemma blockWord_def {n : ℕ} (S : Finset (Fin n)) (e : Equiv.Perm (Fin S.card)) :
    blockWord S e = List.ofFn (S.orderEmbOfFin rfl ∘ e) := by rfl

@[simp]
lemma mem_blockWord_iff {n : ℕ} (S : Finset (Fin n)) (e : Equiv.Perm (Fin S.card)) (x : Fin n) :
    x ∈ blockWord S e ↔ x ∈ S := by
  rw [blockWord_def, List.mem_ofFn]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem S rfl (e i), fun hx ↦ ?_⟩
  have hr : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
  rcases hr with ⟨j, rfl⟩
  exact ⟨e⁻¹ j, by simp⟩

lemma nodup_blockWord {n : ℕ} (S : Finset (Fin n)) (e : Equiv.Perm (Fin S.card)) :
    (blockWord S e).Nodup := by
  rw [blockWord_def, List.nodup_ofFn]
  exact (S.orderEmbOfFin rfl).injective.comp e.injective

/-- List of ordered block words associated with a vertex partition `V` and block orderings `e`. -/
def blockLists {n k : ℕ} (V : Fin k → Finset (Fin n))
    (e : ∀ a : Fin k, Equiv.Perm (Fin (V a).card)) : List (List (Fin n)) :=
  List.ofFn fun a : Fin k ↦ blockWord (V a) (e a)

lemma blockLists_def {n k : ℕ} (V : Fin k → Finset (Fin n))
    (e : ∀ a : Fin k, Equiv.Perm (Fin (V a).card)) :
    blockLists V e = List.ofFn fun a : Fin k ↦ blockWord (V a) (e a) := by rfl

private lemma blockLists_flatten_perm {n k : ℕ} {V : Fin k → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (V a) (V b))
    (hcov : Finset.univ.biUnion V = Finset.univ)
    (e : ∀ a : Fin k, Equiv.Perm (Fin (V a).card)) :
    (blockLists V e).flatten.Perm (List.finRange n) := by
  have hnd : (blockLists V e).flatten.Nodup := by
    rw [blockLists_def, List.nodup_flatten]
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · rcases List.mem_ofFn.mp hl with ⟨a, rfl⟩; exact nodup_blockWord (V a) (e a)
    · rw [List.pairwise_ofFn]
      intro a b hab x hx1 hx2
      rw [mem_blockWord_iff] at hx1 hx2
      exact Finset.disjoint_left.mp (hdisj hab.ne) hx1 hx2
  rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)]
  intro x
  simp only [List.mem_finRange, iff_true, blockLists_def, List.mem_flatten, List.mem_ofFn]
  rcases Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ x) with ⟨a, _, hxa⟩
  exact ⟨blockWord (V a) (e a), ⟨a, rfl⟩, (mem_blockWord_iff (V a) (e a) x).mpr hxa⟩

private lemma blockOrderOfPerm_exists {n : ℕ} (S : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)) :
    ∃! e : Equiv.Perm (Fin S.card), (List.ofFn ρ).filter (· ∈ S) = blockWord S e := by
  let l := (List.ofFn ρ).filter (· ∈ S)
  have hl_nd : l.Nodup := (List.nodup_ofFn.mpr ρ.injective).filter _
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ S := fun x ↦
    ⟨fun h ↦ of_decide_eq_true (List.mem_filter.mp h).2,
      fun hx ↦ List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨ρ⁻¹ x, by simp⟩, decide_eq_true hx⟩⟩
  have hp : l.Perm (List.ofFn (S.orderEmbOfFin rfl)) := by
    rw [List.perm_ext_iff_of_nodup hl_nd (List.nodup_ofFn.mpr (S.orderEmbOfFin rfl).injective)]
    intro x
    rw [hl_mem, List.mem_ofFn]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem S rfl i⟩
    exact ⟨(S.orderIsoOfFin rfl).symm ⟨x, hx⟩,
      congr_arg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)⟩
  have hlen : l.length = S.card := by simpa using hp.length_eq
  let g : Fin S.card → Fin S.card := fun i ↦
    (S.orderIsoOfFin rfl).symm ⟨l[i.1]'(by omega), (hl_mem _).mp (List.getElem_mem _)⟩
  have hinj : Function.Injective g := fun i j hij ↦ by
    have h1 := congr_arg (fun t ↦ (S.orderIsoOfFin rfl t).1) hij
    simp only [g, OrderIso.apply_symm_apply] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hl_nd).mp h1)
  let e : Equiv.Perm (Fin S.card) :=
    Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)
  have hblock : l = blockWord S e := by
    refine List.ext_getElem (by rw [hlen, blockWord_def, List.length_ofFn]) fun i hi _ ↦ ?_
    simp only [blockWord_def, List.getElem_ofFn, Function.comp_apply, e, Equiv.ofBijective_apply,
      g]
    have heq : (S.orderEmbOfFin rfl) ((S.orderIsoOfFin rfl).symm
        ⟨l[i]'(by omega), (hl_mem _).mp (List.getElem_mem _)⟩) =
        ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm
          ⟨l[i]'(by omega), (hl_mem _).mp (List.getElem_mem _)⟩)).1 := rfl
    rw [heq, OrderIso.apply_symm_apply]
  refine ⟨e, hblock, fun e' he' ↦ ?_⟩
  have heq : blockWord S e' = blockWord S e := he'.symm.trans hblock
  rw [blockWord_def, blockWord_def, List.ofFn_inj] at heq
  exact Equiv.ext fun i ↦ (S.orderEmbOfFin rfl).injective (congr_fun heq i)

private noncomputable def blockOrderOfPerm {n k : ℕ} (V : Fin k → Finset (Fin n))
    (ρ : Equiv.Perm (Fin n)) (a : Fin k) : Equiv.Perm (Fin (V a).card) :=
  Classical.choose (blockOrderOfPerm_exists (V a) ρ)

private lemma filter_eq_blockWord_blockOrderOfPerm {n k : ℕ} (V : Fin k → Finset (Fin n))
    (ρ : Equiv.Perm (Fin n)) (a : Fin k) :
    (List.ofFn ρ).filter (· ∈ V a) = blockWord (V a) (blockOrderOfPerm V ρ a) :=
  (Classical.choose_spec (blockOrderOfPerm_exists (V a) ρ)).1

private lemma mem_shufflePermFinset_blockLists_iff {n k : ℕ} {V : Fin k → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (V a) (V b))
    (hcov : Finset.univ.biUnion V = Finset.univ)
    (e : ∀ a : Fin k, Equiv.Perm (Fin (V a).card)) (ρ : Equiv.Perm (Fin n)) :
    ρ ∈ shufflePermFinset (blockLists V e) ↔ blockOrderOfPerm V ρ = e := by
  have hp_fin : (blockLists V e).flatten.Perm (List.finRange n) :=
    blockLists_flatten_perm hdisj hcov e
  have hnd : (blockLists V e).flatten.Nodup := hp_fin.symm.nodup (List.nodup_finRange n)
  have hp_ρ : (List.ofFn ρ).Perm (blockLists V e).flatten := by
    have h1 : (List.ofFn ρ).Perm (List.finRange n) := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr ρ.injective) (List.nodup_finRange n)]
      intro x; exact ⟨fun _ ↦ List.mem_finRange x, fun _ ↦ List.mem_ofFn.mpr ⟨ρ⁻¹ x, by simp⟩⟩
    exact h1.trans hp_fin.symm
  rw [mem_shufflePermFinset_iff, mem_listIteratedShuffle_iff hnd hp_ρ]
  refine ⟨fun h ↦ funext fun a ↦ ?_, ?_⟩
  · have hfa := h (blockWord (V a) (e a))
      (by rw [blockLists_def, List.mem_ofFn]; exact ⟨a, rfl⟩)
    have hcongr : (List.ofFn ρ).filter (· ∈ blockWord (V a) (e a)) =
        (List.ofFn ρ).filter (· ∈ V a) := List.filter_congr fun x _ ↦ by simp
    rw [hcongr] at hfa
    exact ((Classical.choose_spec (blockOrderOfPerm_exists (V a) ρ)).2 (e a) hfa).symm
  · rintro rfl l hl
    rw [blockLists_def, List.mem_ofFn] at hl
    rcases hl with ⟨a, rfl⟩
    have hcongr : (List.ofFn ρ).filter (· ∈ blockWord (V a) (blockOrderOfPerm V ρ a)) =
        (List.ofFn ρ).filter (· ∈ V a) := List.filter_congr fun x _ ↦ by simp
    rw [hcongr, filter_eq_blockWord_blockOrderOfPerm]

private lemma idxOf_lt_of_sublist {α : Type*} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, List.Sublist l₁ l₂ → l₂.Nodup → ∀ {a b : α}, a ∈ l₁ → b ∈ l₁ →
      (l₁.idxOf a < l₁.idxOf b ↔ l₂.idxOf a < l₂.idxOf b)
  | _, _, .slnil, _, _, _, ha, _ => by simp at ha
  | l₁, c :: l₂, .cons _ hl, hnd, a, b, ha, hb => by
    have hac : a ≠ c := fun h ↦ (List.nodup_cons.mp hnd).1 (hl.subset (h ▸ ha))
    have hbc : b ≠ c := fun h ↦ (List.nodup_cons.mp hnd).1 (hl.subset (h ▸ hb))
    have ih := idxOf_lt_of_sublist hl hnd.of_cons ha hb
    rw [List.idxOf_cons_ne _ hac.symm, List.idxOf_cons_ne _ hbc.symm]
    omega
  | c :: l₁, _ :: l₂, .cons_cons _ hl, hnd, a, b, ha, hb => by
    rcases eq_or_ne a c with rfl | hac
    · rcases eq_or_ne b a with rfl | hba
      · simp
      · simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hba.symm]; omega
    · rcases eq_or_ne b c with rfl | hbc
      · simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hac.symm]; omega
      · have ih := idxOf_lt_of_sublist hl hnd.of_cons (by simpa [hac] using ha)
          (by simpa [hbc] using hb)
        rw [List.idxOf_cons_ne _ hac.symm, List.idxOf_cons_ne _ hbc.symm,
          List.idxOf_cons_ne _ hac.symm, List.idxOf_cons_ne _ hbc.symm]
        omega

private lemma idxOf_ofFn_injective {m : ℕ} {α : Type*} [DecidableEq α]
    {f : Fin m → α} (hf : Function.Injective f) (i : Fin m) :
    (List.ofFn f).idxOf (f i) = (i : ℕ) := by
  have hget : (List.ofFn f)[(i : ℕ)] = f i := List.getElem_ofFn _
  rw [← hget, List.Nodup.idxOf_getElem (List.nodup_ofFn.mpr hf)]

private lemma orderSign_blockWord {n k : ℕ} (V : Fin k → Finset (Fin n))
    (ρ : Equiv.Perm (Fin n)) (a : Fin k) (r s : Fin (V a).card) (hrs : r ≠ s) :
    orderSign ρ ((V a).orderEmbOfFin rfl r) ((V a).orderEmbOfFin rfl s) =
      orderSign (blockOrderOfPerm V ρ a) r s := by
  let emb := (V a).orderEmbOfFin rfl
  let e := blockOrderOfPerm V ρ a
  have hsub : List.Sublist (blockWord (V a) e) (List.ofFn ρ) := by
    rw [← filter_eq_blockWord_blockOrderOfPerm]; exact List.filter_sublist
  have hidx := idxOf_lt_of_sublist hsub (List.nodup_ofFn.mpr ρ.injective)
    ((mem_blockWord_iff (V a) e _).mpr (Finset.orderEmbOfFin_mem (V a) rfl r))
    ((mem_blockWord_iff (V a) e _).mpr (Finset.orderEmbOfFin_mem (V a) rfl s))
  have hb (t : Fin (V a).card) : (blockWord (V a) e).idxOf (emb t) = (e⁻¹ t : ℕ) := by
    rw [blockWord_def, show emb t = (emb ∘ e) (e⁻¹ t) by simp]
    exact idxOf_ofFn_injective (emb.injective.comp e.injective) _
  have hp (t : Fin (V a).card) : (List.ofFn ρ).idxOf (emb t) = (ρ⁻¹ (emb t) : ℕ) := by
    conv_lhs => rw [show emb t = ρ (ρ⁻¹ (emb t)) by simp]
    exact idxOf_ofFn_injective ρ.injective _
  rw [hb r, hb s, hp r, hp s] at hidx
  have hlt_iff : e⁻¹ r < e⁻¹ s ↔ ρ⁻¹ (emb r) < ρ⁻¹ (emb s) := hidx
  rw [orderSign_def, orderSign_def]
  rcases lt_or_gt_of_ne (ρ⁻¹.injective.ne (emb.injective.ne hrs)) with hlt | hgt
  · have he : e⁻¹ r < e⁻¹ s := hlt_iff.mpr hlt
    dsimp only [emb, e] at hlt he
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd he h]
  · have hnot : ¬ ρ⁻¹ (emb r) < ρ⁻¹ (emb s) := not_lt.mpr hgt.le
    have hnote : ¬ e⁻¹ r < e⁻¹ s := fun h ↦ hnot (hlt_iff.mp h)
    dsimp only [emb, e] at hnot hnote
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_right_iff.mpr fun h ↦ absurd h hnote]

private lemma prod_orderSign_disconnected {n k : ℕ} {G : UndirectedMultigraph n}
    {V : Fin k → Finset (Fin n)} (hdisj : Pairwise fun a b ↦ Disjoint (V a) (V b))
    (hcov : Finset.univ.biUnion V = Finset.univ)
    (hno : ∀ a b, a ≠ b → ∀ i ∈ V a, ∀ j ∈ V b, G.mult i j = 0)
    (ρ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (orderSign ρ i j : ℂ) ^ G.mult i j) =
      ∏ a : Fin k, ∏ r : Fin (V a).card, ∏ s ∈ Finset.univ.filter (r < ·),
        (orderSign (blockOrderOfPerm V ρ a) r s : ℂ) ^
          G.mult ((V a).orderEmbOfFin rfl r) ((V a).orderEmbOfFin rfl s) := by
  simp_rw [Finset.prod_filter]
  have huniv : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion V := hcov.symm
  have hdisj_mem : Set.Pairwise ↑(Finset.univ : Finset (Fin k)) fun a b ↦ Disjoint (V a) (V b) :=
    fun a _ b _ hab ↦ hdisj hab
  rw [huniv, Finset.prod_biUnion hdisj_mem]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hinner (i : Fin n) (hi : i ∈ V a) :
      (∏ j ∈ Finset.univ.biUnion V, if i < j then (orderSign ρ i j : ℂ) ^ G.mult i j else 1) =
        ∏ j ∈ V a, if i < j then (orderSign ρ i j : ℂ) ^ G.mult i j else 1 := by
    rw [Finset.prod_biUnion hdisj_mem]
    refine Finset.prod_eq_single a (fun b _ hba ↦ Finset.prod_eq_one fun j hj ↦ ?_)
      (fun ha ↦ absurd (Finset.mem_univ a) ha)
    rw [hno a b hba.symm i hi j hj, pow_zero, ite_self]
  have himg : V a = (Finset.univ : Finset (Fin (V a).card)).image ((V a).orderEmbOfFin rfl) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨((V a).orderIsoOfFin rfl).symm ⟨x, hx⟩,
      congr_arg Subtype.val (((V a).orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)⟩,
      fun ⟨r, hr⟩ ↦ hr ▸ Finset.orderEmbOfFin_mem (V a) rfl r⟩
  calc (∏ i ∈ V a, ∏ j ∈ Finset.univ.biUnion V,
          if i < j then (orderSign ρ i j : ℂ) ^ G.mult i j else 1)
      = ∏ i ∈ V a, ∏ j ∈ V a, if i < j then (orderSign ρ i j : ℂ) ^ G.mult i j else 1 :=
          Finset.prod_congr rfl fun i hi ↦ hinner i hi
    _ = ∏ r : Fin (V a).card, ∏ s : Fin (V a).card,
          if r < s then (orderSign ρ ((V a).orderEmbOfFin rfl r)
              ((V a).orderEmbOfFin rfl s) : ℂ) ^
              G.mult ((V a).orderEmbOfFin rfl r) ((V a).orderEmbOfFin rfl s) else 1 := by
          conv_lhs => rw [himg]
          rw [Finset.prod_image (fun _ _ _ _ h ↦ (V a).orderEmbOfFin rfl |>.injective h)]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [Finset.prod_image (fun _ _ _ _ h ↦ (V a).orderEmbOfFin rfl |>.injective h)]
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          simp only [((V a).orderEmbOfFin rfl).strictMono.lt_iff_lt]
    _ = ∏ r : Fin (V a).card, ∏ s : Fin (V a).card,
          if r < s then (orderSign (blockOrderOfPerm V ρ a) r s : ℂ) ^
              G.mult ((V a).orderEmbOfFin rfl r) ((V a).orderEmbOfFin rfl s) else 1 := by
          refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun s _ ↦ ?_
          by_cases hrs : r < s
          · simp [hrs, orderSign_blockWord V ρ a r s hrs.ne]
          · simp [hrs]

/-- **Disconnected multigraph factorization** (`eq:disconnectedmonomialcoefficient`): when the
vertices of `G` decompose into disjoint blocks `V : Fin k → Finset (Fin n)` with no edges between
different blocks, `magnusGraphCoeff G τ` factors into a sum over internal block orderings of
component sign products times shuffle sums `∑_{ρ ∈ shufflePermFinset (blockLists V e)} Θ_ρ^M(τ)`.
-/
theorem magnusGraphCoeff_disconnected_eq {n k : ℕ} (G : UndirectedMultigraph n)
    (V : Fin k → Finset (Fin n)) (hdisj : Pairwise fun a b ↦ Disjoint (V a) (V b))
    (hcov : Finset.univ.biUnion V = Finset.univ)
    (hno : ∀ a b, a ≠ b → ∀ i ∈ V a, ∀ j ∈ V b, G.mult i j = 0) (τ : Fin n → ℝ) :
    magnusGraphCoeff G τ =
      (Complex.I ^ G.edgeCount /
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), ((G.mult i j).factorial : ℂ)) *
        ∑ e : (∀ a : Fin k, Equiv.Perm (Fin (V a).card)),
          (∏ a : Fin k, ∏ r : Fin (V a).card, ∏ s ∈ Finset.univ.filter (r < ·),
            (orderSign (e a) r s : ℂ) ^
              G.mult ((V a).orderEmbOfFin rfl r) ((V a).orderEmbOfFin rfl s)) *
          ∑ ρ ∈ shufflePermFinset (blockLists V e), (dressedThetaN ρ τ : ℂ) := by
  classical
  rw [magnusGraphCoeff_def]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ (blockOrderOfPerm V)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hfib : (Finset.univ.filter fun ρ : Equiv.Perm (Fin n) ↦ blockOrderOfPerm V ρ = e) =
      shufflePermFinset (blockLists V e) := by
    ext ρ; simp [mem_shufflePermFinset_blockLists_iff hdisj hcov e ρ]
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have he : blockOrderOfPerm V ρ = e :=
    (mem_shufflePermFinset_blockLists_iff hdisj hcov e ρ).mp hρ
  rw [prod_orderSign_disconnected hdisj hcov hno ρ, he, mul_comm]

/-- **Vanishing of disconnected multigraphs** (`eq:discvan`): for `2 ≤ n` and pairwise distinct
proper times `τ`, any undirected multigraph `G` whose underlying simple graph is not connected has
`magnusGraphCoeff G τ = 0`. -/
theorem magnusGraphCoeff_eq_zero_of_not_connected {n : ℕ} (hn : 2 ≤ n)
    (G : UndirectedMultigraph n) (hnot : ¬ G.toSimpleGraph.Connected)
    {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    magnusGraphCoeff G τ = 0 := by
  classical
  let v₀ : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter fun w ↦ G.toSimpleGraph.Reachable v₀ w
  have hv₀ : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, SimpleGraph.Reachable.refl v₀⟩
  have hSc_ne : Sᶜ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
    have : Nonempty (Fin n) := ⟨v₀⟩
    exact hnot ⟨fun u v ↦ ((Finset.mem_filter.mp (hemp ▸ Finset.mem_univ u)).2).symm.trans
      (Finset.mem_filter.mp (hemp ▸ Finset.mem_univ v)).2⟩
  let V : Fin 2 → Finset (Fin n) := ![S, Sᶜ]
  have hdisj : Pairwise fun a b ↦ Disjoint (V a) (V b) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [V, disjoint_compl_right, disjoint_compl_left]
  have hcov : Finset.univ.biUnion V = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Fin.exists_fin_two, V,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, true_and, iff_true]
    exact em (x ∈ S) |>.imp_right Finset.mem_compl.mpr
  have hno : ∀ a b, a ≠ b → ∀ i ∈ V a, ∀ j ∈ V b, G.mult i j = 0 := by
    intro a b hab i hi j hj
    have hadj_not : ¬ G.toSimpleGraph.Adj i j := fun hadj ↦ by
      fin_cases a <;> fin_cases b
      · exact hab rfl
      · exact (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, (Finset.mem_filter.mp hi).2.trans hadj.reachable⟩)
      · exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, (Finset.mem_filter.mp hj).2.trans hadj.symm.reachable⟩)
      · exact hab rfl
    rw [UndirectedMultigraph.toSimpleGraph_adj, not_lt, Nat.le_zero] at hadj_not
    exact hadj_not
  rw [magnusGraphCoeff_disconnected_eq G V hdisj hcov hno τ]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ ↦ mul_eq_zero_of_right _ ?_)
  have hsum0 : ∑ ρ ∈ shufflePermFinset (blockLists V e), dressedThetaN ρ τ = 0 := by
    refine sum_shuffle_dressedThetaN_eq_zero (by simp [blockLists_def]) (fun l hl hemp ↦ ?_)
      (blockLists_flatten_perm hdisj hcov e) hτ
    rcases List.mem_ofFn.mp (blockLists_def V e ▸ hl) with ⟨a, rfl⟩
    have hcard0 : (V a).card = 0 := by simpa [blockWord_def] using congr_arg List.length hemp
    have hne : (V a).Nonempty := by fin_cases a <;> [exact ⟨v₀, hv₀⟩; exact hSc_ne]
    exact hne.ne_empty (Finset.card_eq_zero.mp hcard0)
  rw [← Complex.ofReal_sum, hsum0, Complex.ofReal_zero]

private lemma card_edgeFinset_le_sum {n : ℕ} (G' : SimpleGraph (Fin n)) [Fintype ↑G'.edgeSet]
    (w : Fin n → Fin n → ℕ) (hw : ∀ i j, G'.Adj i j → 1 ≤ w i j) :
    G'.edgeFinset.card ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j := by
  classical
  let up : Finset (Σ _i : Fin n, Fin n) :=
    Finset.univ.sigma fun i ↦ (Finset.univ.filter (i < ·)).filter (G'.Adj i)
  have hcard : up.card = G'.edgeFinset.card := by
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ SimpleGraph.mem_edgeFinset.mpr
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2) ?_ ?_
    · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      have ha1 : a₁ < b₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_sigma.mp h1).2).1).2
      have ha2 : a₂ < b₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_sigma.mp h2).2).1).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (ha1.trans ha2) (lt_irrefl _)
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G'.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
        · exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hadj⟩⟩, rfl⟩
        · exact ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hadj.symm⟩⟩, Sym2.eq_swap⟩
  rw [← hcard, Finset.card_sigma]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hadj
  · exact hw i j hadj
  · exact Nat.zero_le _

/-- **Hyperclassical vanishing** (`Sec 3.3`): for `1 ≤ n`, pairwise distinct proper times `τ`, and
`G.edgeCount < n - 1`, `magnusGraphCoeff G τ = 0`. -/
theorem magnusGraphCoeff_eq_zero_of_edgeCount_lt {n : ℕ} (hn : 1 ≤ n)
    (G : UndirectedMultigraph n) (hlt : G.edgeCount < n - 1)
    {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    magnusGraphCoeff G τ = 0 := by
  classical
  by_cases hn2 : 2 ≤ n
  · refine magnusGraphCoeff_eq_zero_of_not_connected hn2 G ?_ hτ
    intro hconn
    have hcard := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← SimpleGraph.edgeFinset_card] at hcard
    have hle := card_edgeFinset_le_sum G.toSimpleGraph G.mult fun i j hadj ↦
      (UndirectedMultigraph.toSimpleGraph_adj G i j).mp hadj
    rw [← UndirectedMultigraph.edgeCount_def] at hle
    omega
  · omega

/-- Parity-reduced multigraph with multiplicity `1` where `Odd (G.mult i j)` and `0` otherwise. -/
def toEdgeReducedMultigraph {n : ℕ} (G : UndirectedMultigraph n) : UndirectedMultigraph n where
  mult i j := if Odd (G.mult i j) then 1 else 0
  symm i j := by rw [G.symm]
  loopless i := by simp [G.loopless]

lemma toEdgeReducedMultigraph_def {n : ℕ} (G : UndirectedMultigraph n) :
    toEdgeReducedMultigraph G = {
      mult := fun i j ↦ if Odd (G.mult i j) then 1 else 0
      symm := fun i j ↦ by rw [G.symm], loopless := fun i ↦ by simp [G.loopless] } := by rfl

@[simp]
lemma toEdgeReducedMultigraph_mult {n : ℕ} (G : UndirectedMultigraph n) (i j : Fin n) :
    (toEdgeReducedMultigraph G).mult i j = if Odd (G.mult i j) then 1 else 0 := by rfl

@[simp]
lemma toEdgeReducedMultigraph_toSimpleGraph {n : ℕ} (G : UndirectedMultigraph n) :
    (toEdgeReducedMultigraph G).toSimpleGraph = G.edgeReducedGraph := by
  ext i j
  simp only [UndirectedMultigraph.toSimpleGraph_adj, toEdgeReducedMultigraph_mult,
    UndirectedMultigraph.edgeReducedGraph_adj]
  split_ifs with h <;> simp [h]

private lemma orderSign_pow_eq_odd {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i j : Fin n) (m : ℕ) :
    orderSign ρ i j ^ m = orderSign ρ i j ^ (if Odd m then 1 else 0) := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr ⟨k, hk⟩), pow_zero,
      show m = 2 * k by omega, pow_mul, orderSign_sq ρ i j, one_pow]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), pow_one]
    rcases hodd with ⟨k, rfl⟩
    rw [pow_add, pow_mul, orderSign_sq ρ i j, one_pow, one_mul, pow_one]

/-- Edge reduction mod 2 for ordering sign products (`Sec 3.3`). -/
theorem prod_orderSign_eq_toEdgeReducedMultigraph {n : ℕ} (G : UndirectedMultigraph n)
    (ρ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), orderSign ρ i j ^ G.mult i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        orderSign ρ i j ^ (toEdgeReducedMultigraph G).mult i j :=
  Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
    rw [toEdgeReducedMultigraph_mult]; exact orderSign_pow_eq_odd ρ i j (G.mult i j)

/-- Edge reduction mod 2 for `magnusGraphSum` (`Sec 3.3`). -/
theorem magnusGraphSum_eq_toEdgeReducedMultigraph {n : ℕ} (G : UndirectedMultigraph n)
    (τ : Fin n → ℝ) : magnusGraphSum G τ = magnusGraphSum (toEdgeReducedMultigraph G) τ := by
  rw [magnusGraphSum_def, magnusGraphSum_def]
  exact Finset.sum_congr rfl fun ρ _ ↦ by rw [prod_orderSign_eq_toEdgeReducedMultigraph]

/-- Edge reduction mod 2 for `magnusGraphCoeff` (`Sec 3.3`): `X_n(ĝ; τ)` equals the parity-reduced
real sum `magnusGraphSum (toEdgeReducedMultigraph G) τ` up to the non-zero prefactor
`i^{|E|} / ∏ a_{ij}!`. -/
theorem magnusGraphCoeff_eq_edgeReducedGraph {n : ℕ} (G : UndirectedMultigraph n)
    (τ : Fin n → ℝ) :
    magnusGraphCoeff G τ =
      (Complex.I ^ G.edgeCount /
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), ((G.mult i j).factorial : ℂ)) *
        (magnusGraphSum (toEdgeReducedMultigraph G) τ : ℂ) := by
  rw [magnusGraphCoeff_eq_mul_magnusGraphSum, magnusGraphSum_eq_toEdgeReducedMultigraph]

/-- **Edge-reduced disconnected vanishing** (`Sec 3.3`): for `2 ≤ n` and pairwise distinct proper
times `τ`, if the parity-reduced graph `G.edgeReducedGraph` is not connected, then
`magnusGraphCoeff G τ = 0`. -/
theorem magnusGraphCoeff_eq_zero_of_not_connected_edgeReduced {n : ℕ} (hn : 2 ≤ n)
    (G : UndirectedMultigraph n) (hnot : ¬ G.edgeReducedGraph.Connected)
    {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    magnusGraphCoeff G τ = 0 := by
  have hdisc : ¬ (toEdgeReducedMultigraph G).toSimpleGraph.Connected := by
    simpa [toEdgeReducedMultigraph_toSimpleGraph] using hnot
  rw [magnusGraphCoeff_eq_edgeReducedGraph, (magnusGraphCoeff_eq_zero_iff _ τ).mp
    (magnusGraphCoeff_eq_zero_of_not_connected hn _ hdisc hτ), Complex.ofReal_zero, mul_zero]

/-- **Classical survival only on simple spanning trees** (`Sec 3.3`): at classical order
(`1 ≤ n`, `G.edgeCount = n - 1`) and pairwise distinct proper times `τ`, any multigraph with
`magnusGraphCoeff G τ ≠ 0` is a simple spanning tree
(`G.toSimpleGraph.IsTree ∧ ∀ i j, G.mult i j ≤ 1`). -/
theorem isTree_of_classical_magnusGraphCoeff_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (G : UndirectedMultigraph n) (hcard : G.edgeCount = n - 1)
    {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j)
    (hne : magnusGraphCoeff G τ ≠ 0) :
    G.toSimpleGraph.IsTree ∧ ∀ i j, G.mult i j ≤ 1 := by
  classical
  by_cases hn2 : 2 ≤ n
  · have hconn : G.edgeReducedGraph.Connected := by_contra fun hnot ↦
      hne (magnusGraphCoeff_eq_zero_of_not_connected_edgeReduced hn2 G hnot hτ)
    have hconn_card := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← SimpleGraph.edgeFinset_card] at hconn_card
    have hred_le : G.edgeReducedGraph.edgeFinset.card ≤ (toEdgeReducedMultigraph G).edgeCount := by
      rw [UndirectedMultigraph.edgeCount_def]
      refine card_edgeFinset_le_sum G.edgeReducedGraph (toEdgeReducedMultigraph G).mult
        fun i j hadj ↦ ?_
      rw [UndirectedMultigraph.edgeReducedGraph_adj] at hadj; simp [hadj]
    have hle_sum : ∀ i : Fin n, ∀ j ∈ Finset.univ.filter (i < ·),
        (toEdgeReducedMultigraph G).mult i j ≤ G.mult i j := fun i j _ ↦ by
      rw [toEdgeReducedMultigraph_mult]
      split_ifs with hodd
      · exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
      · exact Nat.zero_le _
    have htot_le : (toEdgeReducedMultigraph G).edgeCount ≤ G.edgeCount := by
      rw [UndirectedMultigraph.edgeCount_def, UndirectedMultigraph.edgeCount_def]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hle_sum i j hj
    have htot_eq : (toEdgeReducedMultigraph G).edgeCount = G.edgeCount := by omega
    have hpair_eq : ∀ i j : Fin n, i < j → (toEdgeReducedMultigraph G).mult i j = G.mult i j := by
      have hi_eq := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦
        Finset.sum_le_sum fun j hj ↦ hle_sum i j hj)).mp
          (by simpa [UndirectedMultigraph.edgeCount_def] using htot_eq)
      intro i j hij
      exact (Finset.sum_eq_sum_iff_of_le (fun k hk ↦ hle_sum i k hk)).mp
        (hi_eq i (Finset.mem_univ i)) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
    have hmult_le : ∀ i j : Fin n, G.mult i j ≤ 1 := fun i j ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [← hpair_eq i j hij, toEdgeReducedMultigraph_mult]; split_ifs <;> omega
      · simp [G.loopless]
      · rw [G.symm i j, ← hpair_eq j i hji, toEdgeReducedMultigraph_mult]; split_ifs <;> omega
    have hsimple_eq : G.toSimpleGraph = G.edgeReducedGraph := by
      ext i j
      simp only [UndirectedMultigraph.toSimpleGraph_adj, UndirectedMultigraph.edgeReducedGraph_adj]
      have hm := hmult_le i j
      exact ⟨fun hp ↦ by rw [show G.mult i j = 1 by omega]; decide,
        fun ho ↦ Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ho⟩
    have htree_red : G.edgeReducedGraph.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, ← SimpleGraph.edgeFinset_card]
      exact ⟨hconn, by omega⟩
    exact ⟨hsimple_eq ▸ htree_red, hmult_le⟩
  · obtain rfl : n = 1 := by omega
    have hmult_le : ∀ i j : Fin 1, G.mult i j ≤ 1 := fun i j ↦ by
      rw [Subsingleton.elim i j, G.loopless]; omega
    have hedge0 : Fintype.card ↑G.toSimpleGraph.edgeSet = 0 := Fintype.card_eq_zero_iff.mpr
      ⟨fun ⟨e, he⟩ ↦ Sym2.ind (fun a b hadj ↦ hadj.ne (Subsingleton.elim a b)) e he⟩
    have htree : G.toSimpleGraph.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, hedge0]
      exact ⟨⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩, rfl⟩
    exact ⟨htree, hmult_le⟩

end Papers.arxiv_2609_40291
