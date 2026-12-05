module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Gyenis, Miklós Rédei, Leszek
   Wroński, "Uncountably many conditionally inaccessible decisions exist in every finite
   probability space", arXiv:2605.02865, https://arxiv.org/abs/2605.02865. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Conditionally Inaccessible Decisions

Formalizes Section 2 and the auxiliary definitions of Sections 3–4 of Zalán Gyenis,
Miklós Rédei, and Leszek Wroński,
*Uncountably many conditionally inaccessible decisions exist in every finite probability space*
(`arXiv:2605.02865`).

## Main declarations

- `Papers.«arxiv-2605.02865».properPartitions`: the finset $\mathfrak{P}$ of proper non-trivial
  partitions $P$ of a finite state space $X$ ($2 \le |P| \le |X| - 1$).
- `Papers.«arxiv-2605.02865».card_properPartitions`: cardinality
  $|\mathfrak{P}| = \mathrm{Bell}(|X|) - 2$ for $|X| \ge 3$.
- `Papers.«arxiv-2605.02865».expectedUtility`: expected value
  $\mathbb{E}_q[f] = \sum_i f(i) q(i)$.
- `Papers.«arxiv-2605.02865».jeffreyPosterior`: the Jeffrey posterior $q_P$ obtained by
  updating prior $p$ on evidence from $p^*$ along partition $P$.
- `Papers.«arxiv-2605.02865».IsNonTrivialDecisionContext`,
  `Papers.«arxiv-2605.02865».IsCondInaccessible`,
  `Papers.«arxiv-2605.02865».IsStronglyCondInaccessible`: decision contexts and conditional
  $p$-inaccessibility (Definitions 2.2 and 2.3).
- `Papers.«arxiv-2605.02865».InBayesBlindSpot`: the Bayes $p$-blind spot (Definition 3.1).
- `Papers.«arxiv-2605.02865».inaccessibleSet`, `Papers.«arxiv-2605.02865».inaccessibilityDegree`,
  `Papers.«arxiv-2605.02865».AchievableDegrees`, `Papers.«arxiv-2605.02865».posteriorSet`,
  `Papers.«arxiv-2605.02865».posteriorMultiplicity`: degree of conditional $p$-inaccessibility
  and posterior multiplicities (Definitions 4.1, 4.2, and 4.3).

## Source correspondence

- `properPartitions`, `card_properPartitions`: Section 2 (`main.tex:163`),
  Section 4 (`main.tex:418`).
- `expectedUtility`: Section 2 (`main.tex:161`).
- `jeffreyPosterior`: Definition 2.1 (`eq:Jeffrey-mixture`, `main.tex:166-175`).
- `IsNonTrivialDecisionContext`: Definition 2.2 (`eq:decision-1`, `eq:decision-2`,
  `main.tex:178-192`).
- `IsCondInaccessible`, `IsStronglyCondInaccessible`: Definition 2.3 (`eq:decision-3`,
  `eq:cond-inacc`, `main.tex:202-219`).
- `InBayesBlindSpot`: Definition 3.1 (`main.tex:253-255`).
- `likelihoodRatio`, `logLikelihoodRatio`: (`eq:def-of-r`, `def:g`, `main.tex:278-280`,
  `main.tex:321-328`).
- `inaccessibleSet`, `inaccessibilityDegree`: Definition 4.1 (`main.tex:408-417`).
- `AchievableDegrees`: Definition 4.2 (`main.tex:429-431`).
- `posteriorSet`, `posteriorMultiplicity`: Definition 4.3 (`main.tex:436-446`).

## Formalization notes

None in this module; see `README.md#formalization-notes` for a statement note on
Theorem 4.4 and Corollary 4.5.
-/

public section

namespace Papers.arxiv_2605_02865

open Finset

section Partitions

/-- The finset $\mathfrak{P}$ of proper non-trivial partitions $P$ of the finite state space `X`,
consisting of partitions of `Finset.univ` with `2 ≤ #P.parts` and
`#P.parts ≤ Fintype.card X - 1`. -/
def properPartitions (X : Type*) [Fintype X] [DecidableEq X] :
    Finset (Finpartition (Finset.univ : Finset X)) :=
  Finset.univ.filter fun P ↦ 2 ≤ P.parts.card ∧ P.parts.card ≤ Fintype.card X - 1

/-- Membership characterization for `properPartitions`. -/
@[simp, grind =]
lemma mem_properPartitions {X : Type*} [Fintype X] [DecidableEq X]
    {P : Finpartition (Finset.univ : Finset X)} :
    P ∈ properPartitions X ↔ 2 ≤ P.parts.card ∧ P.parts.card ≤ Fintype.card X - 1 := by
  simp [properPartitions]

private lemma sum_parts_card_eq {X : Type*} [Fintype X] [DecidableEq X]
    (P : Finpartition (Finset.univ : Finset X)) :
    ∑ C ∈ P.parts, C.card = Fintype.card X := by
  have hbu := P.biUnion_parts
  have hcard := congrArg Finset.card hbu
  rw [Finset.card_biUnion (fun C _ D _ hCD ↦ P.disjoint ‹_› ‹_› hCD), Finset.card_univ] at hcard
  exact hcard

/-- Every block of a proper non-trivial partition has size at most `Fintype.card X - 1`. -/
lemma card_part_lt_card_of_mem_properPartitions {X : Type*} [Fintype X] [DecidableEq X]
    {P : Finpartition (Finset.univ : Finset X)} (hP : P ∈ properPartitions X)
    {B : Finset X} (hB : B ∈ P.parts) :
    B.card < Fintype.card X := by
  have hcard_sum := sum_parts_card_eq P
  obtain ⟨h2, _⟩ := (mem_properPartitions).mp hP
  obtain ⟨C, hC, hCB⟩ := Finset.exists_mem_ne (by omega : 1 < P.parts.card) B
  have hCpos : 1 ≤ C.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hC)
  have hle : B.card + C.card ≤ ∑ D ∈ P.parts, D.card := by
    have hsub : ({B, C} : Finset (Finset X)) ⊆ P.parts := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum2 := Finset.sum_le_sum_of_subset (f := Finset.card) hsub
    rw [Finset.sum_pair hCB.symm] at hsum2
    exact hsum2
  omega

/-- Every proper non-trivial partition contains at least one block of cardinality at least `2`. -/
lemma exists_card_part_ge_two_of_mem_properPartitions {X : Type*} [Fintype X] [DecidableEq X]
    {P : Finpartition (Finset.univ : Finset X)} (hP : P ∈ properPartitions X) :
    ∃ B ∈ P.parts, 2 ≤ B.card := by
  by_contra! hall
  have hcard_sum := sum_parts_card_eq P
  have hle : ∑ C ∈ P.parts, C.card ≤ P.parts.card := by
    calc ∑ C ∈ P.parts, C.card ≤ ∑ _ ∈ P.parts, 1 :=
          Finset.sum_le_sum fun C hC ↦ by have := hall C hC; omega
      _ = P.parts.card := by simp
  obtain ⟨_, hmax⟩ := (mem_properPartitions).mp hP
  omega

/-- A partition `P` of `Finset.univ` is in `properPartitions X` if and only if `P ≠ ⊥` and
`P ≠ ⊤` when `3 ≤ Fintype.card X`. -/
lemma mem_properPartitions_iff_ne_bot_and_ne_top {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (P : Finpartition (Finset.univ : Finset X)) :
    P ∈ properPartitions X ↔ P ≠ ⊥ ∧ P ≠ ⊤ := by
  rw [mem_properPartitions]
  have huniv_ne : (Finset.univ : Finset X) ≠ ∅ := by
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  constructor
  · rintro ⟨h2, hmax⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      have hbot : (⊥ : Finpartition (Finset.univ : Finset X)).parts.card = Fintype.card X := by
        simp [Finpartition.parts_bot]
      omega
    · rintro rfl
      have htop : (⊤ : Finpartition (Finset.univ : Finset X)).parts.card ≤ 1 :=
        Finset.card_le_one.mpr (Finpartition.parts_top_subsingleton _)
      omega
  · rintro ⟨hbot, htop⟩
    have hcard_sum := sum_parts_card_eq P
    have hpos : 1 ≤ P.parts.card :=
      Finset.card_pos.mpr (P.parts_nonempty huniv_ne)
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      have h1 : P.parts.card = 1 := by omega
      obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h1
      have hBu : B = Finset.univ := by
        have := P.biUnion_parts
        rw [hB] at this
        simpa using this
      apply htop
      ext C
      have htop_mem : C ∈ (⊤ : Finpartition (Finset.univ : Finset X)).parts ↔
          C = Finset.univ := by
        constructor
        · intro hC
          have hsub := Finpartition.parts_top_subset (Finset.univ : Finset X) hC
          simpa using hsub
        · rintro rfl
          obtain ⟨D, hD⟩ := (⊤ : Finpartition (Finset.univ : Finset X)).parts_nonempty huniv_ne
          have hDeq : D = Finset.univ := by
            simpa using Finpartition.parts_top_subset (Finset.univ : Finset X) hD
          exact hDeq ▸ hD
      rw [htop_mem, hB, Finset.mem_singleton, hBu]
    · by_contra! hgt
      have hall1 : ∀ C ∈ P.parts, C.card = 1 := by
        by_contra! hex
        obtain ⟨C₀, hC₀, hC₀_ne⟩ := hex
        have hC₀_ge2 : 2 ≤ C₀.card := by
          have := Finset.card_pos.mpr (P.nonempty_of_mem_parts hC₀)
          omega
        have hsum_ge : P.parts.card + 1 ≤ ∑ C ∈ P.parts, C.card := by
          have hsub : ∀ C ∈ P.parts, (if C = C₀ then 2 else 1) ≤ C.card := by
            intro C hC
            split_ifs with h
            · subst h; exact hC₀_ge2
            · exact Finset.card_pos.mpr (P.nonempty_of_mem_parts hC)
          calc P.parts.card + 1
              = ∑ C ∈ P.parts, (if C = C₀ then 2 else 1) := by
                rw [← Finset.add_sum_erase _ _ hC₀]
                simp only [↓reduceIte]
                have hrest : ∑ C ∈ P.parts.erase C₀, (if C = C₀ then 2 else 1) =
                    (P.parts.erase C₀).card := by
                  calc ∑ C ∈ P.parts.erase C₀, (if C = C₀ then 2 else 1)
                      = ∑ _ ∈ P.parts.erase C₀, 1 :=
                        Finset.sum_congr rfl fun C hC ↦ by
                          rw [ite_eq_right (Finset.ne_of_mem_erase hC)]
                    _ = (P.parts.erase C₀).card := by simp
                rw [hrest, Finset.card_erase_of_mem hC₀]
                omega
            _ ≤ ∑ C ∈ P.parts, C.card := Finset.sum_le_sum hsub
        omega
      apply hbot
      ext C
      rw [Finpartition.parts_bot, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hC
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hall1 C hC)
        exact ⟨x, Finset.mem_univ x, hx.symm⟩
      · rintro ⟨x, _, rfl⟩
        obtain ⟨D, hD, hxD⟩ := P.exists_mem (Finset.mem_univ x)
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hall1 D hD)
        rw [hy] at hxD
        simp only [Finset.mem_singleton] at hxD
        subst hxD
        rwa [← hy]

/-- Total number of partitions of a finite type `X` equals `Nat.bell (Fintype.card X)`. -/
lemma card_finpartition_univ {X : Type*} [Fintype X] [DecidableEq X] :
    Fintype.card (Finpartition (Finset.univ : Finset X)) = Nat.bell (Fintype.card X) := by
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let eSet : Finset X ≃o Finset (Fin (Fintype.card X)) :=
    { toFun := fun s ↦ s.map e.toEmbedding
      invFun := fun t ↦ t.map e.symm.toEmbedding
      left_inv := fun s ↦ by ext x; simp
      right_inv := fun t ↦ by ext i; simp
      map_rel_iff' := fun {s t} ↦ by simp [Finset.map_subset_map] }
  have huniv : eSet (Finset.univ : Finset X) = Finset.univ := by
    ext i; simp [eSet]
  let ePart : Finpartition (Finset.univ : Finset X) ≃
      Finpartition (Finset.univ : Finset (Fin (Fintype.card X))) :=
    { toFun := fun P ↦ (P.map eSet).copy huniv
      invFun := fun Q ↦ (Q.map eSet.symm).copy (by
        rw [← huniv, OrderIso.symm_apply_apply])
      left_inv := fun P ↦ by
        ext B
        simp only [Finpartition.copy, Finpartition.parts_map, Finset.mem_map]
        constructor
        · rintro ⟨C, ⟨D, hD, rfl⟩, rfl⟩
          simpa using hD
        · intro hB
          exact ⟨eSet B, ⟨B, hB, rfl⟩, eSet.symm_apply_apply B⟩
      right_inv := fun Q ↦ by
        ext B
        simp only [Finpartition.copy, Finpartition.parts_map, Finset.mem_map]
        constructor
        · rintro ⟨C, ⟨D, hD, rfl⟩, rfl⟩
          simpa using hD
        · intro hB
          exact ⟨eSet.symm B, ⟨B, hB, rfl⟩, eSet.apply_symm_apply B⟩ }
  rw [Fintype.card_congr ePart, PowerSeries.card_finpartition_univ_fin]

/-- For `3 ≤ Fintype.card X`, the number of proper non-trivial partitions is
`Nat.bell (Fintype.card X) - 2`. -/
theorem card_properPartitions {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) :
    (properPartitions X).card = Nat.bell (Fintype.card X) - 2 := by
  have hbot_ne_top : (⊥ : Finpartition (Finset.univ : Finset X)) ≠ ⊤ := by
    intro h
    have h1 := congrArg (fun P ↦ P.parts.card) h
    have hbot : (⊥ : Finpartition (Finset.univ : Finset X)).parts.card = Fintype.card X := by
      simp [Finpartition.parts_bot]
    have htop : (⊤ : Finpartition (Finset.univ : Finset X)).parts.card ≤ 1 :=
      Finset.card_le_one.mpr (Finpartition.parts_top_subsingleton _)
    omega
  have hcompl : properPartitions X = Finset.univ \ {⊥, ⊤} := by
    ext P
    simp [mem_properPartitions_iff_ne_bot_and_ne_top hX]
  have hadd := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ ({⊥, ⊤} : Finset (Finpartition (Finset.univ : Finset X))))
  rw [← hcompl, Finset.card_univ, card_finpartition_univ, Finset.card_pair hbot_ne_top] at hadd
  omega

end Partitions

section ExpectationAndEvents

/-- Expected value $\mathbb{E}_q[f] = \sum_{i \in X} f(i) q(i)$ of a random variable
`f : X → ℝ` with respect to a discrete probability measure `q : PMF X`. -/
def expectedUtility {X : Type*} [Fintype X] (q : PMF X) (f : X → ℝ) : ℝ :=
  ∑ i : X, f i * (q i).toReal

/-- Unfolding lemma for `expectedUtility`. -/
lemma expectedUtility_def {X : Type*} [Fintype X] (q : PMF X) (f : X → ℝ) :
    expectedUtility q f = ∑ i : X, f i * (q i).toReal := by
  unfold expectedUtility; rfl

/-- Linearity of `expectedUtility` in addition. -/
lemma expectedUtility_add {X : Type*} [Fintype X] (q : PMF X) (f g : X → ℝ) :
    expectedUtility q (fun i ↦ f i + g i) = expectedUtility q f + expectedUtility q g := by
  simp [expectedUtility, add_mul, Finset.sum_add_distrib]

/-- Linearity of `expectedUtility` in subtraction. -/
lemma expectedUtility_sub {X : Type*} [Fintype X] (q : PMF X) (f g : X → ℝ) :
    expectedUtility q (fun i ↦ f i - g i) = expectedUtility q f - expectedUtility q g := by
  simp [expectedUtility, sub_mul, Finset.sum_sub_distrib]

/-- Scalar multiplication for `expectedUtility`. -/
lemma expectedUtility_const_mul {X : Type*} [Fintype X] (q : PMF X) (c : ℝ) (f : X → ℝ) :
    expectedUtility q (fun i ↦ c * f i) = c * expectedUtility q f := by
  simp only [expectedUtility, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Expected value of a constant function under a `PMF` equals that constant. -/
lemma expectedUtility_const {X : Type*} [Fintype X] (q : PMF X) (c : ℝ) :
    expectedUtility q (fun _ ↦ c) = c := by
  have hsum : ∑ i : X, (q i).toReal = 1 := by
    have htsum : ∑' i : X, q i = 1 := q.tsum_coe
    rw [tsum_fintype] at htsum
    have hne : ∀ i ∈ (Finset.univ : Finset X), q i ≠ ⊤ := fun i _ ↦ q.apply_ne_top i
    have htoReal := ENNReal.toReal_sum hne
    rw [htsum, ENNReal.toReal_one] at htoReal
    exact htoReal.symm
  simp [expectedUtility, ← Finset.mul_sum, hsum]

/-- Real-valued mass of a finite event `B : Finset X` under `q : PMF X`. -/
def eventProb {X : Type*} (q : PMF X) (B : Finset X) : ℝ :=
  ∑ i ∈ B, (q i).toReal

/-- Unfolding lemma for `eventProb`. -/
lemma eventProb_def {X : Type*} (q : PMF X) (B : Finset X) :
    eventProb q B = ∑ i ∈ B, (q i).toReal := by
  unfold eventProb; rfl

/-- Nonnegativity of `eventProb`. -/
lemma eventProb_nonneg {X : Type*} (q : PMF X) (B : Finset X) : 0 ≤ eventProb q B :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Strict positivity of `eventProb p B` when `B` is nonempty and `p` is strictly positive. -/
lemma eventProb_pos {X : Type*} {p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    {B : Finset X} (hB : B.Nonempty) :
    0 < eventProb p B :=
  Finset.sum_pos (fun i _ ↦ hp i) hB

/-- Likelihood ratio $r(i) = p^*(i) / p(i)$ (`eq:def-of-r`, `main.tex:278-280`). -/
noncomputable def likelihoodRatio {X : Type*} (pStar p : PMF X) (i : X) : ℝ :=
  (pStar i).toReal / (p i).toReal

/-- Unfolding lemma for `likelihoodRatio`. -/
lemma likelihoodRatio_def {X : Type*} (pStar p : PMF X) (i : X) :
    likelihoodRatio pStar p i = (pStar i).toReal / (p i).toReal := by
  unfold likelihoodRatio; rfl

/-- Logarithmic likelihood ratio $g(i) = \log(p^*(i) / p(i))$ when $p(i) \neq 0$, and $0$ otherwise
(`def:g`, `main.tex:321-328`). -/
noncomputable def logLikelihoodRatio {X : Type*} (pStar p : PMF X) (i : X) : ℝ :=
  if (p i).toReal ≠ 0 then Real.log ((pStar i).toReal / (p i).toReal) else 0

/-- Unfolding lemma for `logLikelihoodRatio`. -/
lemma logLikelihoodRatio_def {X : Type*} (pStar p : PMF X) (i : X) :
    logLikelihoodRatio pStar p i =
      if (p i).toReal ≠ 0 then Real.log ((pStar i).toReal / (p i).toReal) else 0 := by
  unfold logLikelihoodRatio; rfl

/-- Simplification of `logLikelihoodRatio` when `0 < (p i).toReal`. -/
@[simp, grind =]
lemma logLikelihoodRatio_of_pos {X : Type*} {pStar p : PMF X} {i : X} (hp : 0 < (p i).toReal) :
    logLikelihoodRatio pStar p i = Real.log ((pStar i).toReal / (p i).toReal) := by
  unfold logLikelihoodRatio
  split_ifs with h
  · rfl
  · exact absurd hp.ne' h

end ExpectationAndEvents

section JeffreyPosterior

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Raw real-valued Jeffrey posterior weight function for prior `p` updated with `pStar`
along a partition `P`. -/
private noncomputable def jeffreyWeight (pStar p : PMF X)
    (P : Finpartition (Finset.univ : Finset X)) (i : X) : ℝ :=
  ∑ B ∈ P.parts, if i ∈ B then eventProb pStar B * ((p i).toReal / eventProb p B) else 0

private lemma jeffreyWeight_nonneg (pStar p : PMF X)
    (P : Finpartition (Finset.univ : Finset X)) (i : X) :
    0 ≤ jeffreyWeight pStar p P i := by
  refine Finset.sum_nonneg fun B _ ↦ ?_
  split_ifs
  · exact mul_nonneg (eventProb_nonneg pStar B)
      (div_nonneg ENNReal.toReal_nonneg (eventProb_nonneg p B))
  · exact le_rfl

private lemma sum_jeffreyWeight (pStar p : PMF X) (hp : ∀ i, 0 < (p i).toReal)
    (P : Finpartition (Finset.univ : Finset X)) :
    ∑ i : X, jeffreyWeight pStar p P i = 1 := by
  simp only [jeffreyWeight]
  rw [Finset.sum_comm]
  have hterm : ∀ B ∈ P.parts,
      ∑ i : X, (if i ∈ B then eventProb pStar B * ((p i).toReal / eventProb p B) else 0) =
        eventProb pStar B := by
    intro B hB
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hBne : B.Nonempty := P.nonempty_of_mem_parts hB
    have hpB : eventProb p B ≠ 0 := (eventProb_pos hp hBne).ne'
    calc ∑ i ∈ B, eventProb pStar B * ((p i).toReal / eventProb p B)
        = eventProb pStar B * ((∑ i ∈ B, (p i).toReal) * (eventProb p B)⁻¹) := by
          simp only [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = eventProb pStar B := by
          rw [← eventProb_def, mul_inv_cancel₀ hpB, mul_one]
  rw [Finset.sum_congr rfl hterm]
  have htsum : ∑' i : X, pStar i = 1 := pStar.tsum_coe
  rw [tsum_fintype] at htsum
  have htoReal := ENNReal.toReal_sum (s := Finset.univ) (fun i _ ↦ pStar.apply_ne_top i)
  rw [htsum, ENNReal.toReal_one] at htoReal
  simp only [eventProb_def]
  change ∑ B ∈ P.parts, ∑ i ∈ id B, (pStar i).toReal = 1
  rw [← Finset.sum_biUnion (fun B _ D _ hBD ↦ P.disjoint ‹_› ‹_› hBD), P.biUnion_parts]
  exact htoReal.symm

private lemma isProbDist_jeffreyWeight (pStar p : PMF X) (hp : ∀ i, 0 < (p i).toReal)
    (P : Finpartition (Finset.univ : Finset X)) :
    ProbabilityTheory.IsProbDist (jeffreyWeight pStar p P) :=
  ⟨jeffreyWeight_nonneg pStar p P, sum_jeffreyWeight pStar p hp P⟩

/-- The Jeffrey posterior $q_P$ (Definition 2.1, `eq:Jeffrey-mixture`) obtained by
conditioning prior `p` on evidence from `pStar` along a partition `P`. When `∀ i, 0 < (p i).toReal`,
$(q_P(i)) = p^*(B) \frac{p(i)}{p(B)}$ for the unique block $B \in P$ containing $i$. -/
noncomputable def jeffreyPosterior (pStar p : PMF X)
    (P : Finpartition (Finset.univ : Finset X)) : PMF X :=
  if hp : ∀ i, 0 < (p i).toReal then
    (isProbDist_jeffreyWeight pStar p hp P).toPMF
  else
    pStar

/-- Real-valued point mass `(jeffreyPosterior pStar p P i).toReal` for `i ∈ B ∈ P.parts`
under a strictly positive prior `p`. -/
lemma toReal_jeffreyPosterior_apply_of_mem {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    (P : Finpartition (Finset.univ : Finset X)) {B : Finset X} (hB : B ∈ P.parts)
    {i : X} (hi : i ∈ B) :
    (jeffreyPosterior pStar p P i).toReal = eventProb pStar B * ((p i).toReal / eventProb p B) := by
  have hdef : jeffreyPosterior pStar p P = (isProbDist_jeffreyWeight pStar p hp P).toPMF := by
    unfold jeffreyPosterior
    split_ifs
    rfl
  rw [hdef, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
  unfold jeffreyWeight
  rw [Finset.sum_eq_single B]
  · split_ifs
    rfl
  · intro D hD hDB
    split_ifs with hiD
    · exact absurd (P.eq_of_mem_parts hD hB hiD hi) hDB
    · rfl
  · intro hB_notMem
    exact absurd hB hB_notMem

/-- Block-level formula for `(jeffreyPosterior pStar p P i).toReal` using `P.part i`. -/
lemma toReal_jeffreyPosterior_apply {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    (P : Finpartition (Finset.univ : Finset X)) (i : X) :
    (jeffreyPosterior pStar p P i).toReal =
      eventProb pStar (P.part i) * ((p i).toReal / eventProb p (P.part i)) :=
  toReal_jeffreyPosterior_apply_of_mem hp P
    (P.part_mem.mpr (Finset.mem_univ i))
    (P.mem_part_self.mpr (Finset.mem_univ i))

/-- Summed block formula (`eq:Jeffrey-mixture`) for `(jeffreyPosterior pStar p P i).toReal`. -/
lemma toReal_jeffreyPosterior_eq_sum {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    (P : Finpartition (Finset.univ : Finset X)) (i : X) :
    (jeffreyPosterior pStar p P i).toReal =
      ∑ B ∈ P.parts,
        if i ∈ B then eventProb pStar B * ((p i).toReal / eventProb p B) else 0 := by
  have hdef : jeffreyPosterior pStar p P = (isProbDist_jeffreyWeight pStar p hp P).toPMF := by
    unfold jeffreyPosterior
    split_ifs
    rfl
  rw [hdef, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
  rfl

/-- Block probability under `jeffreyPosterior pStar p P` matches `eventProb pStar B`. -/
lemma eventProb_jeffreyPosterior_part {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    (P : Finpartition (Finset.univ : Finset X)) {B : Finset X} (hB : B ∈ P.parts) :
    eventProb (jeffreyPosterior pStar p P) B = eventProb pStar B := by
  rw [eventProb_def]
  have hcongr : ∀ i ∈ B, (jeffreyPosterior pStar p P i).toReal =
      eventProb pStar B * ((p i).toReal / eventProb p B) :=
    fun i hi ↦ toReal_jeffreyPosterior_apply_of_mem hp P hB hi
  rw [Finset.sum_congr rfl hcongr]
  simp only [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
  have hpB : eventProb p B ≠ 0 := (eventProb_pos hp (P.nonempty_of_mem_parts hB)).ne'
  rw [← eventProb_def, mul_inv_cancel₀ hpB, mul_one, eventProb_def]

end JeffreyPosterior

section DecisionAndDegrees

/-- A non-trivial decision context $\langle (X, \mathcal{S}, p^*), f_1, f_2 \rangle$ with decision
$\mathbb{E}_{p^*}[f_1] > \mathbb{E}_{p^*}[f_2]$ (Definition 2.2, `main.tex:178-192`). Non-triviality
requires that $f_1$ does not strictly dominate $f_2$ everywhere (`∃ x, f₁ x ≤ f₂ x`). -/
def IsNonTrivialDecisionContext {X : Type*} [Fintype X] (pStar : PMF X) (f₁ f₂ : X → ℝ) : Prop :=
  (∃ x : X, f₁ x ≤ f₂ x) ∧ expectedUtility pStar f₂ < expectedUtility pStar f₁

/-- Characterization of `IsNonTrivialDecisionContext`. -/
@[simp, grind =]
lemma isNonTrivialDecisionContext_iff {X : Type*} [Fintype X]
    {pStar : PMF X} {f₁ f₂ : X → ℝ} :
    IsNonTrivialDecisionContext pStar f₁ f₂ ↔
      (∃ x : X, f₁ x ≤ f₂ x) ∧ expectedUtility pStar f₂ < expectedUtility pStar f₁ := by
  unfold IsNonTrivialDecisionContext; rfl

/-- A decision $\mathbb{E}_{p^*}[f_1] > \mathbb{E}_{p^*}[f_2]$ is conditionally $p$-inaccessible
if $\mathbb{E}_{q_P}[f_1 - f_2] \le 0$ for every proper non-trivial partition $P \in \mathfrak{P}$
(Definition 2.3, `eq:cond-inacc`, `main.tex:202-212`). -/
def IsCondInaccessible {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p : PMF X) (f₁ f₂ : X → ℝ) : Prop :=
  ∀ P ∈ properPartitions X,
    expectedUtility (jeffreyPosterior pStar p P) (fun i ↦ f₁ i - f₂ i) ≤ 0

/-- Characterization of `IsCondInaccessible`. -/
@[simp, grind =]
lemma isCondInaccessible_iff {X : Type*} [Fintype X] [DecidableEq X]
    {pStar p : PMF X} {f₁ f₂ : X → ℝ} :
    IsCondInaccessible pStar p f₁ f₂ ↔
      ∀ P ∈ properPartitions X,
        expectedUtility (jeffreyPosterior pStar p P) (fun i ↦ f₁ i - f₂ i) ≤ 0 := by
  unfold IsCondInaccessible; rfl

/-- A decision $\mathbb{E}_{p^*}[f_1] > \mathbb{E}_{p^*}[f_2]$ is conditionally strongly
$p$-inaccessible if $\mathbb{E}_{q_P}[f_1 - f_2] < 0$ for every $P \in \mathfrak{P}$
(Definition 2.3, `main.tex:214-218`). -/
def IsStronglyCondInaccessible {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p : PMF X) (f₁ f₂ : X → ℝ) : Prop :=
  ∀ P ∈ properPartitions X,
    expectedUtility (jeffreyPosterior pStar p P) (fun i ↦ f₁ i - f₂ i) < 0

/-- Characterization of `IsStronglyCondInaccessible`. -/
@[simp, grind =]
lemma isStronglyCondInaccessible_iff {X : Type*} [Fintype X] [DecidableEq X]
    {pStar p : PMF X} {f₁ f₂ : X → ℝ} :
    IsStronglyCondInaccessible pStar p f₁ f₂ ↔
      ∀ P ∈ properPartitions X,
        expectedUtility (jeffreyPosterior pStar p P) (fun i ↦ f₁ i - f₂ i) < 0 := by
  unfold IsStronglyCondInaccessible; rfl

/-- Every conditionally strongly $p$-inaccessible decision is conditionally $p$-inaccessible. -/
lemma IsStronglyCondInaccessible.isCondInaccessible {X : Type*} [Fintype X] [DecidableEq X]
    {pStar p : PMF X} {f₁ f₂ : X → ℝ}
    (h : IsStronglyCondInaccessible pStar p f₁ f₂) :
    IsCondInaccessible pStar p f₁ f₂ :=
  isCondInaccessible_iff.mpr fun P hP ↦ (isStronglyCondInaccessible_iff.mp h P hP).le

/-- The Bayes $p$-blind spot of a prior `p` (Definition 3.1, `main.tex:253-255`): the set of
probability measures `pStar` on `X` that cannot be obtained as `jeffreyPosterior pStar p P` for
any proper non-trivial partition `P ∈ properPartitions X`. (On finite `X` with strictly positive
`p`, every `pStar` is automatically absolutely continuous with respect to `p`.) -/
def InBayesBlindSpot {X : Type*} [Fintype X] [DecidableEq X] (pStar p : PMF X) : Prop :=
  ∀ P ∈ properPartitions X, jeffreyPosterior pStar p P ≠ pStar

/-- Characterization of `InBayesBlindSpot`. -/
@[simp, grind =]
lemma inBayesBlindSpot_iff {X : Type*} [Fintype X] [DecidableEq X]
    {pStar p : PMF X} :
    InBayesBlindSpot pStar p ↔
      ∀ P ∈ properPartitions X, jeffreyPosterior pStar p P ≠ pStar := by
  unfold InBayesBlindSpot; rfl

/-- The inaccessible partition set
$\mathcal{I}(d) = \{P \in \mathfrak{P} : \mathbb{E}_{q_P}[d] \le 0\}$
for a utility difference $d = f_1 - f_2$ (Definition 4.1, `main.tex:408-411`). -/
noncomputable def inaccessibleSet {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p : PMF X) (d : X → ℝ) :
    Finset (Finpartition (Finset.univ : Finset X)) :=
  by classical exact (properPartitions X).filter fun P ↦
    expectedUtility (jeffreyPosterior pStar p P) d ≤ 0

/-- Membership characterization for `inaccessibleSet`. -/
@[simp, grind =]
lemma mem_inaccessibleSet {X : Type*} [Fintype X] [DecidableEq X]
    {pStar p : PMF X} {d : X → ℝ} {P : Finpartition (Finset.univ : Finset X)} :
    P ∈ inaccessibleSet pStar p d ↔
      P ∈ properPartitions X ∧ expectedUtility (jeffreyPosterior pStar p P) d ≤ 0 := by
  classical simp [inaccessibleSet]

/-- The degree $\deg(d) = |\mathcal{I}(d)|$ of conditional $p$-inaccessibility
(Definition 4.1, `main.tex:412-417`). -/
noncomputable def inaccessibilityDegree {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p : PMF X) (d : X → ℝ) : ℕ :=
  (inaccessibleSet pStar p d).card

/-- Unfolding lemma for `inaccessibilityDegree`. -/
lemma inaccessibilityDegree_def {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p : PMF X) (d : X → ℝ) :
    inaccessibilityDegree pStar p d = (inaccessibleSet pStar p d).card := by
  unfold inaccessibilityDegree; rfl

/-- `inaccessibilityDegree pStar p d` is bounded above by `(properPartitions X).card`. -/
lemma inaccessibilityDegree_le_card_properPartitions {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p : PMF X) (d : X → ℝ) :
    inaccessibilityDegree pStar p d ≤ (properPartitions X).card := by
  classical
  rw [inaccessibilityDegree_def, inaccessibleSet]
  exact Finset.card_filter_le _ _

/-- `inaccessibilityDegree pStar p (f₁ - f₂) = Nat.bell (Fintype.card X) - 2` if and only if
the decision is conditionally $p$-inaccessible (for `3 ≤ Fintype.card X`). -/
lemma inaccessibilityDegree_eq_max_iff {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (pStar p : PMF X) (f₁ f₂ : X → ℝ) :
    inaccessibilityDegree pStar p (fun i ↦ f₁ i - f₂ i) = Nat.bell (Fintype.card X) - 2 ↔
      IsCondInaccessible pStar p f₁ f₂ := by
  classical
  rw [inaccessibilityDegree_def, ← card_properPartitions hX, inaccessibleSet,
    Finset.card_filter_eq_iff]
  rfl

/-- The set of achievable degrees of conditional $p$-inaccessibility for a fixed decision
context $\langle (X, \mathcal{S}, p^*), f_1, f_2 \rangle$ (Definition 4.2, `main.tex:429-431`). -/
def AchievableDegrees {X : Type*} [Fintype X] [DecidableEq X]
    (pStar : PMF X) (f₁ f₂ : X → ℝ) : Set ℕ :=
  {k : ℕ | k ≤ Nat.bell (Fintype.card X) - 2 ∧
    ∃ p : PMF X, (∀ i, 0 < (p i).toReal) ∧
      inaccessibilityDegree pStar p (fun i ↦ f₁ i - f₂ i) = k}

/-- Membership characterization for `AchievableDegrees`. -/
@[simp, grind =]
lemma mem_achievableDegrees {X : Type*} [Fintype X] [DecidableEq X]
    {pStar : PMF X} {f₁ f₂ : X → ℝ} {k : ℕ} :
    k ∈ AchievableDegrees pStar f₁ f₂ ↔
      k ≤ Nat.bell (Fintype.card X) - 2 ∧
        ∃ p : PMF X, (∀ i, 0 < (p i).toReal) ∧
          inaccessibilityDegree pStar p (fun i ↦ f₁ i - f₂ i) = k := by
  unfold AchievableDegrees; rfl

/-- The finite set $\mathcal{Q} = \{q_P : P \in \mathfrak{P}\}$ of Jeffrey posteriors
(Definition 4.3, `main.tex:436-440`). -/
noncomputable def posteriorSet {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p : PMF X) : Finset (PMF X) :=
  by classical exact (properPartitions X).image (jeffreyPosterior pStar p)

/-- Membership characterization for `posteriorSet`. -/
@[simp, grind =]
lemma mem_posteriorSet {X : Type*} [Fintype X] [DecidableEq X] {pStar p q : PMF X} :
    q ∈ posteriorSet pStar p ↔ ∃ P ∈ properPartitions X, jeffreyPosterior pStar p P = q := by
  classical simp [posteriorSet]

/-- Multiplicity $m(q) = |\{P \in \mathfrak{P} : q_P = q\}|$ of a posterior $q$
(Definition 4.3, `main.tex:441-445`). -/
noncomputable def posteriorMultiplicity {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p q : PMF X) : ℕ :=
  by classical exact
    ((properPartitions X).filter fun P ↦ jeffreyPosterior pStar p P = q).card

/-- Unfolding lemma for `posteriorMultiplicity`. -/
lemma posteriorMultiplicity_def {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p q : PMF X) :
    posteriorMultiplicity pStar p q =
      by classical exact
        ((properPartitions X).filter fun P ↦ jeffreyPosterior pStar p P = q).card := by
  unfold posteriorMultiplicity; rfl

/-- Partitioning `properPartitions X` by fibers of `jeffreyPosterior pStar p` gives
$\sum_{q \in \mathcal{Q}} m(q) = \mathrm{Bell}(|X|) - 2$ (`main.tex:445`). -/
lemma sum_posteriorMultiplicity {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (pStar p : PMF X) :
    ∑ q ∈ posteriorSet pStar p, posteriorMultiplicity pStar p q =
      Nat.bell (Fintype.card X) - 2 := by
  classical
  simp only [posteriorMultiplicity, posteriorSet]
  rw [← Finset.card_biUnion]
  · have hbu : (Finset.biUnion ((properPartitions X).image (jeffreyPosterior pStar p))
        fun q ↦ (properPartitions X).filter fun P ↦ jeffreyPosterior pStar p P = q) =
        properPartitions X := by
      ext P
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hP, _⟩; exact hP
      · intro hP; exact ⟨jeffreyPosterior pStar p P, ⟨P, hP, rfl⟩, hP, rfl⟩
    rw [hbu, card_properPartitions hX]
  · intro q₁ _ q₂ _ hq
    rw [Function.onFun, Finset.disjoint_left]
    intro P h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hq (h₁.2.symm.trans h₂.2)

end DecisionAndDegrees

end Papers.arxiv_2605_02865
