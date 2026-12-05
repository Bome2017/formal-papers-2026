module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Asymmetric Stream Allocation and Linear Decodability in MIMO Coded
   Caching", arXiv:2603.06534 (v3), https://arxiv.org/abs/2603.06534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Multiset.Count
public import Papers.arxiv_2603_06534.SystemModel
public import Papers.arxiv_2603_06534.DecodabilityModel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Basic

/-!
# Linear Feasibility Check and Balanced Greedy Selection Algorithms

This module formalizes the two scheduling construction algorithms for asymmetric MIMO coded
caching: the linear decodability feasibility filter `linearFeasibleCheck` and the balanced greedy
overlap-minimizing codeword-selection and swap procedure `balancedGreedySelection`, certified
linearly decodable by Lemma 1.

## Main declarations

- `Papers.«arxiv-2603.06534».linearFeasibleCheck`, `mem_linearFeasibleCheck_iff`,
  `linearFeasibleCheck_eq_sup_filter`: computable linear-decodability feasibility filter and its
  exact characterization via `CondC1`, `CondC2`, and `Finset.sup` maxima.
- `Papers.«arxiv-2603.06534».HasBoundedOverlap`, `hasBoundedOverlap_insert`,
  `overlap_implies_notMem`, `inter_card_bounds_of_ne`, `greedyObjScore`: pairwise overlap bound,
  injectivity into fresh candidates when `τ ≤ t`, admissible overlap-threshold bounds
  `\tau \in [[2(t+1)-\Omega]^+, t]` for distinct `(t + 1)`-subsets, and the greedy objective score.
- `Papers.«arxiv-2603.06534».balancedGreedyStep`, `balancedGreedySelection`,
  `balancedGreedySelection_length_le`, `balancedGreedySelection_sound`,
  `balancedGreedySelection_step_invariant`, `balancedGreedySelection_quota_conservation`,
  `balancedGreedySelection_regular`, `balancedGreedySelection_regular_toFinset`: deterministic
  balanced greedy algorithm with swap repair, size bound, linear-decodability soundness, quota
  conservation, and `σ`-regularity on multiset donor columns.

## Source correspondence

Corresponds to
`Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex`
(Subsection IV-B, Algorithms 1 and 2, lines 341–443, `arXiv:2603.06534v3`), where `iMax` models the
inner iteration budget `J_max`, `σ` is the regularity target, `(s, s̄)` index target and donor
columns, and returned schedules are certified linearly decodable by Lemma 1.

## Formalization notes

In Algorithm 1, `swapValid` enforces both the pairwise overlap bound `τ` and `CondC1`/`CondC2`
(plus `T_B ∉ A`, `T_A ∉ B`), matching the Subsection IV-B prose (line 347), and
`balancedGreedyStep` halts cleanly when `candList` and `trySwap𝒞` are empty rather than evaluating
`argmin` over `∅`. See `Papers/arxiv-2603.06534/README.md` for details. -/

public section

namespace Papers.arxiv_2603_06534

/-! ### Algorithm 2: Linear decodability feasibility check -/

/-- Computably filters candidate multicast indices `T ∈ donorCol` whose inclusion in
`colI + A.val + {T}` preserves the linear decodability conditions `C₁` (`L` transmit antennas) and
`C₂` (`G` receive antennas) of Lemma 1, implementing `LinearFeasibleCheck` (Algorithm 2). -/
@[expose]
def linearFeasibleCheck {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorCol : Finset (Finset (Fin K)))
    (A : Finset (Finset (Fin K))) : Finset (Finset (Fin K)) :=
  donorCol.filter fun T ↦
    let U := colI + A.val + ({T} : Multiset (Finset (Fin K)))
    𝒦.sup (userStreamCount U) ≤ G ∧
      U.toFinset.sup
        (fun T' ↦ groupMultiplicity U T' + ∑ k ∈ 𝒦 \ T', userStreamCount U k) ≤ L

/-- Equivalence of `linearFeasibleCheck` with the `Finset.sup` maximum formulation. -/
theorem linearFeasibleCheck_eq_sup_filter {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorCol : Finset (Finset (Fin K)))
    (A : Finset (Finset (Fin K))) :
    linearFeasibleCheck L G 𝒦 colI donorCol A =
      donorCol.filter fun T ↦
        let U := colI + A.val + ({T} : Multiset (Finset (Fin K)))
        𝒦.sup (userStreamCount U) ≤ G ∧
          U.toFinset.sup
            (fun T' ↦ groupMultiplicity U T' + ∑ k ∈ 𝒦 \ T', userStreamCount U k) ≤ L := by
  rw [linearFeasibleCheck]

/-- Exact characterization of `linearFeasibleCheck` in terms of `CondC1` and `CondC2`
(Lemma 1 and Algorithm 2). -/
theorem mem_linearFeasibleCheck_iff {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorCol : Finset (Finset (Fin K)))
    (A : Finset (Finset (Fin K))) (T : Finset (Fin K)) :
    T ∈ linearFeasibleCheck L G 𝒦 colI donorCol A ↔
      T ∈ donorCol ∧
        CondC1 L 𝒦 (colI + A.val + ({T} : Multiset (Finset (Fin K)))) ∧
        CondC2 G 𝒦 (colI + A.val + ({T} : Multiset (Finset (Fin K)))) := by
  rw [linearFeasibleCheck_eq_sup_filter, Finset.mem_filter]
  dsimp only
  rw [Finset.sup_le_iff, Finset.sup_le_iff, condC1_iff, condC2_iff]
  simp only [Multiset.mem_toFinset]
  constructor
  · rintro ⟨hT, hC2, hC1⟩
    exact ⟨hT, fun T' hU ↦ by rw [add_comm]; exact hC1 T' hU, hC2⟩
  · rintro ⟨hT, hC1, hC2⟩
    exact ⟨hT, hC2, fun T' hU ↦ by rw [add_comm]; exact hC1 T' hU⟩

/-- Decidable Boolean check for simultaneous satisfaction of `CondC1` and `CondC2` on `U`. -/
@[expose]
def checkLinearConditions {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (U : Multiset (Finset (Fin K))) : Bool :=
  decide (𝒦.sup (userStreamCount U) ≤ G ∧
    U.toFinset.sup
      (fun T' ↦ groupMultiplicity U T' + ∑ k ∈ 𝒦 \ T', userStreamCount U k) ≤ L)

private lemma checkLinearConditions_eq_true_iff {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (U : Multiset (Finset (Fin K))) :
    checkLinearConditions L G 𝒦 U = true ↔ CondC1 L 𝒦 U ∧ CondC2 G 𝒦 U := by
  rw [checkLinearConditions, decide_eq_true_eq, Finset.sup_le_iff, Finset.sup_le_iff,
    condC1_iff, condC2_iff]
  simp only [Multiset.mem_toFinset]
  constructor
  · rintro ⟨hC2, hC1⟩
    exact ⟨fun T' hU ↦ by rw [add_comm]; exact hC1 T' hU, hC2⟩
  · rintro ⟨hC1, hC2⟩
    exact ⟨hC2, fun T' hU ↦ by rw [add_comm]; exact hC1 T' hU⟩

/-! ### Overlap threshold and greedy objective score -/

/-- Pairwise intersection bound `|T₁ ∩ T₂| ≤ τ` across distinct sets in `A`. -/
def HasBoundedOverlap {K : ℕ} (τ : ℕ) (A : Finset (Finset (Fin K))) : Prop :=
  ∀ T₁ ∈ A, ∀ T₂ ∈ A, T₁ ≠ T₂ → (T₁ ∩ T₂).card ≤ τ

lemma hasBoundedOverlap_iff {K : ℕ} (τ : ℕ) (A : Finset (Finset (Fin K))) :
    HasBoundedOverlap τ A ↔ ∀ T₁ ∈ A, ∀ T₂ ∈ A, T₁ ≠ T₂ → (T₁ ∩ T₂).card ≤ τ := by
  rw [HasBoundedOverlap]

@[simp]
lemma hasBoundedOverlap_empty {K : ℕ} (τ : ℕ) :
    HasBoundedOverlap τ (∅ : Finset (Finset (Fin K))) := by
  rw [hasBoundedOverlap_iff]
  intro T₁ h₁
  exact False.elim (Finset.notMem_empty T₁ h₁)

theorem hasBoundedOverlap_subset {K : ℕ} {τ : ℕ} {A B : Finset (Finset (Fin K))}
    (hsub : A ⊆ B) (hB : HasBoundedOverlap τ B) : HasBoundedOverlap τ A := by
  rw [hasBoundedOverlap_iff] at hB ⊢
  intro T₁ h₁ T₂ h₂ hne
  exact hB T₁ (hsub h₁) T₂ (hsub h₂) hne

theorem hasBoundedOverlap_erase {K : ℕ} {τ : ℕ} {A : Finset (Finset (Fin K))}
    (T : Finset (Fin K)) (hA : HasBoundedOverlap τ A) :
    HasBoundedOverlap τ (A.erase T) :=
  hasBoundedOverlap_subset (Finset.erase_subset T A) hA

theorem hasBoundedOverlap_insert {K : ℕ} (τ : ℕ) (A : Finset (Finset (Fin K)))
    (T : Finset (Fin K)) :
    HasBoundedOverlap τ (insert T A) ↔
      HasBoundedOverlap τ A ∧ ∀ T' ∈ A, T' ≠ T → (T' ∩ T).card ≤ τ := by
  rw [hasBoundedOverlap_iff, hasBoundedOverlap_iff]
  constructor
  · intro h
    refine ⟨fun T₁ h₁ T₂ h₂ hne ↦
      h T₁ (Finset.mem_insert_of_mem h₁) T₂ (Finset.mem_insert_of_mem h₂) hne, ?_⟩
    intro T' hT' hne
    exact h T' (Finset.mem_insert_of_mem hT') T (Finset.mem_insert_self T A) hne
  · rintro ⟨hA, hT⟩ T₁ h₁ T₂ h₂ hne
    rcases Finset.mem_insert.mp h₁ with rfl | h₁'
    · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact False.elim (hne rfl)
      · rw [Finset.inter_comm]
        exact hT T₂ h₂' hne.symm
    · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact hT T₁ h₁' hne
      · exact hA T₁ h₁' T₂ h₂' hne

/-- Any `(t + 1)`-subset whose overlap with every member of `A` is at most `τ ≤ t` cannot belong
to `A`. -/
theorem overlap_implies_notMem {K t τ : ℕ} {A : Finset (Finset (Fin K))}
    {T : Finset (Fin K)} (hT : T.card = t + 1) (hτ : τ ≤ t)
    (hov : ∀ T' ∈ A, (T' ∩ T).card ≤ τ) : T ∉ A := by
  intro hmem
  have hle := hov T hmem
  rw [Finset.inter_self, hT] at hle
  omega

/-- Admissible overlap-threshold range for Algorithm 1
(`Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex:348`,
`\tau \in [[2(t+1)-\Omega]^+, t]`): any two distinct `(t + 1)`-subsets `T₁, T₂` of an
`Ω`-element user set `𝒦` satisfy `2 * (t + 1) - Ω ≤ |T₁ ∩ T₂| ≤ t`. -/
theorem inter_card_bounds_of_ne {K t Ω : ℕ} {𝒦 T₁ T₂ : Finset (Fin K)}
    (hΩ : 𝒦.card = Ω) (hT₁ : T₁ ⊆ 𝒦) (hT₂ : T₂ ⊆ 𝒦)
    (hcard₁ : T₁.card = t + 1) (hcard₂ : T₂.card = t + 1) (hne : T₁ ≠ T₂) :
    2 * (t + 1) - Ω ≤ (T₁ ∩ T₂).card ∧ (T₁ ∩ T₂).card ≤ t := by
  refine ⟨?_, ?_⟩
  · have hunion_card : (T₁ ∪ T₂).card ≤ Ω :=
      (Finset.card_le_card (Finset.union_subset hT₁ hT₂)).trans_eq hΩ
    have hsum := Finset.card_union_add_card_inter T₁ T₂
    omega
  · by_contra hgt
    have h1 : T₁ ∩ T₂ = T₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : T₁ ∩ T₂ = T₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (h1.symm.trans h2)

/-- Greedy candidate score `\beta \sum_{T' \in A} |T' \cap T| - q(T)` minimized in Algorithm 1. -/
@[expose]
def greedyObjScore {K : ℕ} (β : ℕ) (A : Finset (Finset (Fin K)))
    (q : Finset (Fin K) → ℕ) (T : Finset (Fin K)) : ℤ :=
  (β : ℤ) * (∑ T' ∈ A, ((T' ∩ T).card : ℤ)) - (q T : ℤ)

lemma greedyObjScore_def {K : ℕ} (β : ℕ) (A : Finset (Finset (Fin K)))
    (q : Finset (Fin K) → ℕ) (T : Finset (Fin K)) :
    greedyObjScore β A q T = (β : ℤ) * (∑ T' ∈ A, ((T' ∩ T).card : ℤ)) - (q T : ℤ) := by
  rw [greedyObjScore]

/-! ### Algorithm 1: Balanced greedy selection with swap repair -/

/-- Decidable Boolean check for the pairwise overlap bound `HasBoundedOverlap τ A`. -/
@[expose]
def checkBoundedOverlap {K : ℕ} (τ : ℕ) (A : Finset (Finset (Fin K))) : Bool :=
  decide ((A.sup fun T₁ ↦ (A.erase T₁).sup fun T₂ ↦ (T₁ ∩ T₂).card) ≤ τ)

private lemma checkBoundedOverlap_eq_true_iff {K : ℕ} (τ : ℕ)
    (A : Finset (Finset (Fin K))) :
    checkBoundedOverlap τ A = true ↔ HasBoundedOverlap τ A := by
  rw [checkBoundedOverlap, decide_eq_true_eq, Finset.sup_le_iff, hasBoundedOverlap_iff]
  simp only [Finset.sup_le_iff, Finset.mem_erase, ne_eq]
  constructor
  · intro h T₁ h₁ T₂ h₂ hne
    exact h T₁ h₁ T₂ ⟨Ne.symm hne, h₂⟩
  · rintro h T₁ h₁ T₂ ⟨hne, h₂⟩
    exact h T₁ h₁ T₂ h₂ (Ne.symm hne)

/-- Selects the element of `best :: ts` minimizing `greedyObjScore β A q` (first on ties). -/
@[expose]
def minByScore {K : ℕ} (β : ℕ) (A : Finset (Finset (Fin K)))
    (q : Finset (Fin K) → ℕ) :
    Finset (Fin K) → List (Finset (Fin K)) → Finset (Fin K)
  | best, [] => best
  | best, T :: ts =>
      if greedyObjScore β A q T < greedyObjScore β A q best then
        minByScore β A q T ts
      else
        minByScore β A q best ts

private lemma minByScore_mem {K : ℕ} (β : ℕ) (A : Finset (Finset (Fin K)))
    (q : Finset (Fin K) → ℕ) (best : Finset (Fin K)) (ts : List (Finset (Fin K))) :
    minByScore β A q best ts ∈ best :: ts := by
  induction ts generalizing best with
  | nil => simp [minByScore]
  | cons T ts ih =>
      dsimp only [minByScore]
      split_ifs
      · exact List.mem_cons_of_mem best (ih T)
      · rcases List.mem_cons.mp (ih best) with h1 | hmem
        · rw [h1]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem best (List.mem_cons_of_mem T hmem)

/-- `minByScore` achieves the minimum `greedyObjScore` over `best :: ts`. -/
theorem minByScore_le {K : ℕ} (β : ℕ) (A : Finset (Finset (Fin K)))
    (q : Finset (Fin K) → ℕ) (best : Finset (Fin K)) (ts : List (Finset (Fin K))) :
    ∀ T ∈ best :: ts,
      greedyObjScore β A q (minByScore β A q best ts) ≤ greedyObjScore β A q T := by
  induction ts generalizing best with
  | nil =>
      intro T hT
      rcases List.mem_singleton.mp hT with rfl
      exact le_rfl
  | cons T₀ ts ih =>
      intro T hT
      dsimp only [minByScore]
      split_ifs with hlt
      · rcases List.mem_cons.mp hT with hEq | hT'
        · rw [hEq]
          exact (ih T₀ T₀ List.mem_cons_self).trans hlt.le
        · exact ih T₀ T hT'
      · rcases List.mem_cons.mp hT with hEq | hT'
        · rw [hEq]
          exact ih best best List.mem_cons_self
        · rcases List.mem_cons.mp hT' with hEq2 | hT''
          · rw [hEq2]
            exact (ih best best List.mem_cons_self).trans (not_lt.mp hlt)
          · exact ih best T (List.mem_cons_of_mem best hT'')

/-- Boolean validity check for swapping `T_B ∈ B` with `T_A ∈ A` preserving overlap bounds, `C₁`,
and `C₂` (Lemma 1) on both sets. -/
@[expose]
def swapValid {K : ℕ} (L G τ : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K)))
    (B A : Finset (Finset (Fin K))) (T_B T_A : Finset (Fin K)) : Bool :=
  let A' := insert T_B (A.erase T_A)
  let B' := insert T_A (B.erase T_B)
  decide (T_B ∉ A ∧ T_A ∉ B) &&
    checkBoundedOverlap τ A' &&
    checkBoundedOverlap τ B' &&
    checkLinearConditions L G 𝒦 (colI + A'.val) &&
    checkLinearConditions L G 𝒦 (colI + B'.val)

private lemma swapValid_spec {K : ℕ} {L G τ : ℕ} {𝒦 : Finset (Fin K)}
    {colI : Multiset (Finset (Fin K))}
    {B A : Finset (Finset (Fin K))} {T_B T_A : Finset (Fin K)}
    (h : swapValid L G τ 𝒦 colI B A T_B T_A = true) :
    let A' := insert T_B (A.erase T_A)
    let B' := insert T_A (B.erase T_B)
    T_B ∉ A ∧ T_A ∉ B ∧
      HasBoundedOverlap τ A' ∧ HasBoundedOverlap τ B' ∧
      CondC1 L 𝒦 (colI + A'.val) ∧ CondC2 G 𝒦 (colI + A'.val) ∧
      CondC1 L 𝒦 (colI + B'.val) ∧ CondC2 G 𝒦 (colI + B'.val) := by
  dsimp only [swapValid] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkBoundedOverlap_eq_true_iff,
    checkLinearConditions_eq_true_iff] at h
  rcases h with ⟨⟨⟨⟨⟨hTB, hTA⟩, hovA⟩, hovB⟩, hLA⟩, hLB⟩
  exact ⟨hTB, hTA, hovA, hovB, hLA.1, hLA.2, hLB.1, hLB.2⟩

/-- Searches candidate list for an element `T_A ∈ A` validly swappable with `T_B ∈ B`. -/
@[expose]
def findSwapTA {K : ℕ} (L G τ : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K)))
    (B A : Finset (Finset (Fin K))) (T_B : Finset (Fin K)) :
    List (Finset (Fin K)) → Option (Finset (Fin K))
  | [] => none
  | T_A :: ts =>
      if T_A ∈ A ∧ swapValid L G τ 𝒦 colI B A T_B T_A then some T_A
      else findSwapTA L G τ 𝒦 colI B A T_B ts

private lemma findSwapTA_spec {K : ℕ} {L G τ : ℕ} {𝒦 : Finset (Fin K)}
    {colI : Multiset (Finset (Fin K))}
    {B A : Finset (Finset (Fin K))} {T_B : Finset (Fin K)}
    {ts : List (Finset (Fin K))} {T_A : Finset (Fin K)}
    (h : findSwapTA L G τ 𝒦 colI B A T_B ts = some T_A) :
    T_A ∈ A ∧ swapValid L G τ 𝒦 colI B A T_B T_A = true := by
  induction ts with
  | nil => simp [findSwapTA] at h
  | cons x xs ih =>
      dsimp only [findSwapTA] at h
      split_ifs at h with hx
      · cases h
        exact hx
      · exact ih h

/-- Searches for a valid swap pair `(T_B, T_A)` between committed set `B` and current set `A`. -/
@[expose]
def findSwapPair {K : ℕ} (L G τ : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K)))
    (B A : Finset (Finset (Fin K))) (donorList : List (Finset (Fin K))) :
    List (Finset (Fin K)) → Option (Finset (Fin K) × Finset (Fin K))
  | [] => none
  | T_B :: ts =>
      if T_B ∈ B then
        match findSwapTA L G τ 𝒦 colI B A T_B donorList with
        | some T_A => some (T_B, T_A)
        | none => findSwapPair L G τ 𝒦 colI B A donorList ts
      else findSwapPair L G τ 𝒦 colI B A donorList ts

private lemma findSwapPair_spec {K : ℕ} {L G τ : ℕ} {𝒦 : Finset (Fin K)}
    {colI : Multiset (Finset (Fin K))}
    {B A : Finset (Finset (Fin K))} {donorList ts : List (Finset (Fin K))}
    {T_B T_A : Finset (Fin K)}
    (h : findSwapPair L G τ 𝒦 colI B A donorList ts = some (T_B, T_A)) :
    T_B ∈ B ∧ T_A ∈ A ∧ swapValid L G τ 𝒦 colI B A T_B T_A = true := by
  induction ts with
  | nil => simp [findSwapPair] at h
  | cons x xs ih =>
      dsimp only [findSwapPair] at h
      split_ifs at h with hx
      · cases hfind : findSwapTA L G τ 𝒦 colI B A x donorList with
        | none =>
            rw [hfind] at h
            exact ih h
        | some tA =>
            rw [hfind] at h
            cases h
            obtain ⟨htA, hval⟩ := findSwapTA_spec hfind
            exact ⟨hx, htA, hval⟩
      · exact ih h

/-- Attempts a valid repair swap between working set `A` and one committed set in `𝒞`. -/
@[expose]
def trySwap𝒞 {K : ℕ} (L G τ : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K)))
    (A : Finset (Finset (Fin K))) :
    List (Finset (Finset (Fin K))) →
      Option (List (Finset (Finset (Fin K))) × Finset (Finset (Fin K)))
  | [] => none
  | B :: rest =>
      match findSwapPair L G τ 𝒦 colI B A donorList donorList with
      | some (T_B, T_A) =>
          some (insert T_A (B.erase T_B) :: rest, insert T_B (A.erase T_A))
      | none =>
          match trySwap𝒞 L G τ 𝒦 colI donorList A rest with
          | some (rest', A') => some (B :: rest', A')
          | none => none

private lemma swap_indicator_sum_eq {K : ℕ} {A B : Finset (Finset (Fin K))}
    {T_A T_B T : Finset (Fin K)} (hTA : T_A ∈ A) (hTB : T_B ∈ B)
    (hTB_nA : T_B ∉ A) (hTA_nB : T_A ∉ B) :
    (if T ∈ insert T_B (A.erase T_A) then 1 else 0) +
        (if T ∈ insert T_A (B.erase T_B) then 1 else 0) =
      (if T ∈ A then 1 else 0) + (if T ∈ B then 1 else 0) := by
  have hne : T_A ≠ T_B := fun h ↦ hTA_nB (h ▸ hTB)
  by_cases h1 : T = T_A
  · subst h1
    simp [hTA, hTA_nB, hne]
  · by_cases h2 : T = T_B
    · subst h2
      simp [hTB, hTB_nA, hne.symm]
    · simp [Finset.mem_insert, Finset.mem_erase, h1, h2]

private lemma trySwap𝒞_spec {K : ℕ} {L G τ : ℕ} {𝒦 : Finset (Fin K)}
    {colI : Multiset (Finset (Fin K))} {donorList : List (Finset (Fin K))}
    {A : Finset (Finset (Fin K))} {𝒞 𝒞' : List (Finset (Finset (Fin K)))}
    {A' : Finset (Finset (Fin K))}
    (h : trySwap𝒞 L G τ 𝒦 colI donorList A 𝒞 = some (𝒞', A')) :
    ∃ B ∈ 𝒞, ∃ T_B ∈ B, ∃ T_A ∈ A,
      let B' := insert T_A (B.erase T_B)
      𝒞'.length = 𝒞.length ∧
      T_B ∉ A ∧ T_A ∉ B ∧
      A' = insert T_B (A.erase T_A) ∧
      HasBoundedOverlap τ A' ∧ HasBoundedOverlap τ B' ∧
      CondC1 L 𝒦 (colI + A'.val) ∧ CondC2 G 𝒦 (colI + A'.val) ∧
      CondC1 L 𝒦 (colI + B'.val) ∧ CondC2 G 𝒦 (colI + B'.val) ∧
      (∀ X ∈ 𝒞', X ∈ 𝒞 ∨ X = B') ∧
      (∀ T, (𝒞'.map (fun X ↦ if T ∈ X then 1 else 0)).sum + (if T ∈ A' then 1 else 0) =
        (𝒞.map (fun X ↦ if T ∈ X then 1 else 0)).sum + (if T ∈ A then 1 else 0)) := by
  induction 𝒞 generalizing 𝒞' with
  | nil => simp [trySwap𝒞] at h
  | cons B rest ih =>
      dsimp only [trySwap𝒞] at h
      cases hpair : findSwapPair L G τ 𝒦 colI B A donorList donorList with
      | some p =>
          rw [hpair] at h
          rcases p with ⟨T_B, T_A⟩
          cases h
          obtain ⟨hTB, hTA, hval⟩ := findSwapPair_spec hpair
          obtain ⟨hTB_nA, hTA_nB, hovA, hovB, hLA1, hLA2, hLB1, hLB2⟩ := swapValid_spec hval
          refine ⟨B, List.mem_cons_self, T_B, hTB, T_A, hTA,
            rfl, hTB_nA, hTA_nB, rfl, hovA, hovB, hLA1, hLA2, hLB1, hLB2, ?_, ?_⟩
          · intro X hX
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact Or.inr rfl
            · exact Or.inl (List.mem_cons_of_mem B hX')
          · intro T
            simp only [List.map_cons, List.sum_cons]
            have hsw := swap_indicator_sum_eq (T := T) hTA hTB hTB_nA hTA_nB
            omega
      | none =>
          rw [hpair] at h
          cases hrec : trySwap𝒞 L G τ 𝒦 colI donorList A rest with
          | none =>
              rw [hrec] at h
              simp at h
          | some res =>
              rw [hrec] at h
              rcases res with ⟨rest', A''⟩
              cases h
              obtain ⟨B₀, hB₀, T_B, hTB, T_A, hTA, hlen, hTB_nA, hTA_nB, hA',
                hovA, hovB, hLA1, hLA2, hLB1, hLB2, hmem, hsum⟩ := ih hrec
              refine ⟨B₀, List.mem_cons_of_mem B hB₀, T_B, hTB, T_A, hTA,
                by simp [hlen], hTB_nA, hTA_nB, hA', hovA, hovB, hLA1, hLA2, hLB1, hLB2, ?_, ?_⟩
              · intro X hX
                rcases List.mem_cons.mp hX with rfl | hX'
                · exact Or.inl List.mem_cons_self
                · rcases hmem X hX' with hXrest | hXB'
                  · exact Or.inl (List.mem_cons_of_mem B hXrest)
                  · exact Or.inr hXB'
              · intro T
                simp only [List.map_cons, List.sum_cons]
                have hT := hsum T
                omega

/-- Single iteration step of Algorithm 1 inner loop: either selects a greedy feasible candidate
`T⋆` minimizing `greedyObjScore`, or performs a valid swap with an already committed set `B ∈ 𝒞`
if the candidate set is empty. Returns `none` when `m ≤ A.card` or no candidate or swap exists. -/
@[expose]
def balancedGreedyStep {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K)))
    (m τ β : ℕ)
    (state : List (Finset (Finset (Fin K))) × Finset (Finset (Fin K)) ×
      (Finset (Fin K) → ℕ)) :
    Option (List (Finset (Finset (Fin K))) × Finset (Finset (Fin K)) ×
      (Finset (Fin K) → ℕ)) :=
  let (𝒞, A, q) := state
  if A.card < m then
    let donorCol := donorList.toFinset
    let P := linearFeasibleCheck L G 𝒦 colI donorCol A
    let candList := donorList.filter fun T ↦
      T ∈ P ∧ T ∉ A ∧ 0 < q T ∧ A.sup (fun T' ↦ (T' ∩ T).card) ≤ τ
    match candList with
    | T₀ :: ts =>
        let Tstar := minByScore β A q T₀ ts
        let q' : Finset (Fin K) → ℕ := fun T ↦ if T = Tstar then q T - 1 else q T
        some (𝒞, insert Tstar A, q')
    | [] =>
        match trySwap𝒞 L G τ 𝒦 colI donorList A 𝒞 with
        | some (𝒞', A') => some (𝒞', A', q)
        | none => none
  else
    none

/-- Inner bounded iteration loop of Algorithm 1 executing up to `steps` calls to
`balancedGreedyStep`. -/
@[expose]
def balancedGreedyInner {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K)))
    (m τ β : ℕ) :
    ℕ → List (Finset (Finset (Fin K))) × Finset (Finset (Fin K)) ×
      (Finset (Fin K) → ℕ) →
    List (Finset (Finset (Fin K))) × Finset (Finset (Fin K)) ×
      (Finset (Fin K) → ℕ)
  | 0, state => state
  | steps + 1, state =>
      match balancedGreedyStep L G 𝒦 colI donorList m τ β state with
      | some state' => balancedGreedyInner L G 𝒦 colI donorList m τ β steps state'
      | none => state

/-- Outer loop of Algorithm 1 constructing up to `rounds` committed `m`-element sets from
`donorList` using up to `iMax` (`J_max`) inner iterations per round. -/
@[expose]
def balancedGreedyOuter {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K)))
    (m τ β iMax : ℕ) :
    ℕ → List (Finset (Finset (Fin K))) × (Finset (Fin K) → ℕ) →
    List (Finset (Finset (Fin K))) × (Finset (Fin K) → ℕ)
  | 0, (𝒞, q) => (𝒞, q)
  | rounds + 1, (𝒞, q) =>
      let (𝒞₁, A₁, q₁) := balancedGreedyInner L G 𝒦 colI donorList m τ β iMax (𝒞, ∅, q)
      if A₁.card = m then
        balancedGreedyOuter L G 𝒦 colI donorList m τ β iMax rounds (A₁ :: 𝒞₁, q₁)
      else
        (𝒞₁, q₁)

/-- Deterministic balanced greedy selection (Algorithm 1) constructing up to `d` sets of `m`
distinct donor codewords from `donorList` with pairwise overlap at most `τ`, target regularity
`σ = (d * m) / donorList.length` and initial quota `q₀ T = σ * donorList.count T` supporting
multiset donor columns, up to `iMax` (`J_max`) inner iterations per round, and preserved linear
decodability (`C₁`/`C₂` of Lemma 1) with `colI`. Returns `(𝒞_out, q_out)`. -/
@[expose]
def balancedGreedySelection {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K)))
    (m d τ β iMax : ℕ) :
    List (Finset (Finset (Fin K))) × (Finset (Fin K) → ℕ) :=
  let σ := (d * m) / donorList.length
  let q₀ : Finset (Fin K) → ℕ := fun T ↦ σ * donorList.count T
  balancedGreedyOuter L G 𝒦 colI donorList m τ β iMax d ([], q₀)

/-! ### Algorithm 1 invariants, soundness, quota conservation, and regularity -/

private def AlgStateInv {K : ℕ} (L G τ m : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K))) (σ : ℕ)
    (𝒞 : List (Finset (Finset (Fin K)))) (A : Finset (Finset (Fin K)))
    (q : Finset (Fin K) → ℕ) : Prop :=
  (∀ B ∈ 𝒞, B ⊆ donorList.toFinset ∧ B.card = m ∧ HasBoundedOverlap τ B ∧
    CondC1 L 𝒦 (colI + B.val) ∧ CondC2 G 𝒦 (colI + B.val)) ∧
  (A ⊆ donorList.toFinset ∧ A.card ≤ m ∧ HasBoundedOverlap τ A ∧
    CondC1 L 𝒦 (colI + A.val) ∧ CondC2 G 𝒦 (colI + A.val)) ∧
  (∀ T ∈ donorList.toFinset,
    (𝒞.map (fun B ↦ if T ∈ B then 1 else 0)).sum + (if T ∈ A then 1 else 0) + q T =
      σ * donorList.count T)

private lemma algStateInv_step {K : ℕ} {L G τ m β : ℕ} {𝒦 : Finset (Fin K)}
    {colI : Multiset (Finset (Fin K))} {donorList : List (Finset (Fin K))} {σ : ℕ}
    {𝒞 𝒞' : List (Finset (Finset (Fin K)))} {A A' : Finset (Finset (Fin K))}
    {q q' : Finset (Fin K) → ℕ}
    (hinv : AlgStateInv L G τ m 𝒦 colI donorList σ 𝒞 A q)
    (hstep : balancedGreedyStep L G 𝒦 colI donorList m τ β (𝒞, A, q) = some (𝒞', A', q')) :
    AlgStateInv L G τ m 𝒦 colI donorList σ 𝒞' A' q' ∧ 𝒞'.length = 𝒞.length := by
  rw [balancedGreedyStep] at hstep
  dsimp only at hstep
  split_ifs at hstep with hlt
  · set P := linearFeasibleCheck L G 𝒦 colI donorList.toFinset A
    set candList := donorList.filter fun T ↦
      T ∈ P ∧ T ∉ A ∧ 0 < q T ∧ A.sup (fun T' ↦ (T' ∩ T).card) ≤ τ
    cases hcand : candList with
    | nil =>
        rw [hcand] at hstep
        cases hswap : trySwap𝒞 L G τ 𝒦 colI donorList A 𝒞 with
        | none =>
            rw [hswap] at hstep
            simp at hstep
        | some res =>
            rw [hswap] at hstep
            rcases res with ⟨𝒞₁, A₁⟩
            cases hstep
            obtain ⟨B, hB, T_B, hTB, T_A, hTA, hlen, hTB_nA, hTA_nB, rfl,
              hovA', hovB', hLA1, hLA2, hLB1, hLB2, hmem, hsum⟩ := trySwap𝒞_spec hswap
            rcases hinv with ⟨h𝒞, ⟨hAsub, hAcard, _, _, _⟩, hq⟩
            obtain ⟨hBsub, hBcard, _⟩ := h𝒞 B hB
            have hB'sub : insert T_A (B.erase T_B) ⊆ donorList.toFinset := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hAsub hTA
              · exact hBsub (Finset.mem_of_mem_erase hx')
            have hB'card : (insert T_A (B.erase T_B)).card = m := by
              have hn : T_A ∉ B.erase T_B := fun hm ↦ hTA_nB (Finset.mem_of_mem_erase hm)
              rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem hTB, hBcard]
              have hpos : 0 < m := hBcard ▸ Finset.card_pos.mpr ⟨T_B, hTB⟩
              omega
            have hA'sub : insert T_B (A.erase T_A) ⊆ donorList.toFinset := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hBsub hTB
              · exact hAsub (Finset.mem_of_mem_erase hx')
            have hA'card : (insert T_B (A.erase T_A)).card ≤ m := by
              have hn : T_B ∉ A.erase T_A := fun hm ↦ hTB_nA (Finset.mem_of_mem_erase hm)
              rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem hTA]
              have hpos : 0 < A.card := Finset.card_pos.mpr ⟨T_A, hTA⟩
              omega
            refine ⟨⟨?_, ⟨hA'sub, hA'card, hovA', hLA1, hLA2⟩, ?_⟩, hlen⟩
            · intro X hX
              rcases hmem X hX with hXC | rfl
              · exact h𝒞 X hXC
              · exact ⟨hB'sub, hB'card, hovB', hLB1, hLB2⟩
            · intro T hT
              rw [hsum T]
              exact hq T hT
    | cons T₀ ts =>
        rw [hcand] at hstep
        cases hstep
        set Tstar := minByScore β A q T₀ ts
        have hmem_cand : Tstar ∈ candList := by
          rw [hcand]
          exact minByScore_mem β A q T₀ ts
        obtain ⟨_, hfilt⟩ := List.mem_filter.mp hmem_cand
        simp only [decide_eq_true_eq] at hfilt
        rcases hfilt with ⟨hP, hnotA, hqpos, hsup⟩
        obtain ⟨hTstar_col, hC1, hC2⟩ := (mem_linearFeasibleCheck_iff L G 𝒦 colI
          donorList.toFinset A Tstar).mp hP
        rcases hinv with ⟨h𝒞, ⟨hAsub, hAcard, hovA, _, _⟩, hq⟩
        have hval : (insert Tstar A).val = A.val + ({Tstar} : Multiset (Finset (Fin K))) := by
          rw [Finset.insert_val_of_notMem hnotA, ← Multiset.singleton_add, add_comm]
        have hA'sub : insert Tstar A ⊆ donorList.toFinset :=
          Finset.insert_subset_iff.mpr ⟨hTstar_col, hAsub⟩
        have hA'card : (insert Tstar A).card ≤ m := by
          rw [Finset.card_insert_of_notMem hnotA]
          omega
        have hovA' : HasBoundedOverlap τ (insert Tstar A) := by
          rw [hasBoundedOverlap_insert]
          refine ⟨hovA, fun T' hT' _ ↦ ?_⟩
          exact (Finset.sup_le_iff.mp hsup) T' hT'
        refine ⟨⟨h𝒞, ⟨hA'sub, hA'card, hovA', ?_, ?_⟩, ?_⟩, rfl⟩
        · simpa only [hval, add_assoc] using hC1
        · simpa only [hval, add_assoc] using hC2
        · intro T hT
          have hqT := hq T hT
          dsimp only
          by_cases heq : T = Tstar
          · subst heq
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_insert_self Tstar A) hn),
              ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
            rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnotA)] at hqT
            omega
          · rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm heq)]
            by_cases hTA : T ∈ A
            · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_insert_of_mem hTA) hn)]
              rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hTA hn)] at hqT
              exact hqT
            · rw [ite_eq_right_iff.mpr
                (fun hm ↦ absurd hm (fun h ↦ (Finset.mem_insert.mp h).elim heq hTA))]
              rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hTA)] at hqT
              exact hqT

/-- Exact step-level quota and soundness invariant of `balancedGreedyStep`. -/
theorem balancedGreedyStep_invariant {K : ℕ} {L G τ m β σ : ℕ} {𝒦 : Finset (Fin K)}
    {colI : Multiset (Finset (Fin K))} {donorList : List (Finset (Fin K))}
    {𝒞 𝒞' : List (Finset (Finset (Fin K)))} {A A' : Finset (Finset (Fin K))}
    {q q' : Finset (Fin K) → ℕ}
    (h𝒞 : ∀ B ∈ 𝒞, B ⊆ donorList.toFinset ∧ B.card = m ∧ HasBoundedOverlap τ B ∧
      CondC1 L 𝒦 (colI + B.val) ∧ CondC2 G 𝒦 (colI + B.val))
    (hA : A ⊆ donorList.toFinset ∧ A.card ≤ m ∧ HasBoundedOverlap τ A ∧
      CondC1 L 𝒦 (colI + A.val) ∧ CondC2 G 𝒦 (colI + A.val))
    (hq : ∀ T ∈ donorList.toFinset,
      (𝒞.map (fun B ↦ if T ∈ B then 1 else 0)).sum + (if T ∈ A then 1 else 0) + q T =
        σ * donorList.count T)
    (hstep : balancedGreedyStep L G 𝒦 colI donorList m τ β (𝒞, A, q) = some (𝒞', A', q')) :
    (∀ B ∈ 𝒞', B ⊆ donorList.toFinset ∧ B.card = m ∧ HasBoundedOverlap τ B ∧
      CondC1 L 𝒦 (colI + B.val) ∧ CondC2 G 𝒦 (colI + B.val)) ∧
    (A' ⊆ donorList.toFinset ∧ A'.card ≤ m ∧ HasBoundedOverlap τ A' ∧
      CondC1 L 𝒦 (colI + A'.val) ∧ CondC2 G 𝒦 (colI + A'.val)) ∧
    (∀ T ∈ donorList.toFinset,
      (𝒞'.map (fun B ↦ if T ∈ B then 1 else 0)).sum + (if T ∈ A' then 1 else 0) + q' T =
        σ * donorList.count T) :=
  (algStateInv_step ⟨h𝒞, hA, hq⟩ hstep).1

private lemma algStateInv_inner {K : ℕ} {L G τ m β σ : ℕ} {𝒦 : Finset (Fin K)}
    {colI : Multiset (Finset (Fin K))} {donorList : List (Finset (Fin K))}
    (steps : ℕ) {𝒞 : List (Finset (Finset (Fin K)))} {A : Finset (Finset (Fin K))}
    {q : Finset (Fin K) → ℕ}
    (hinv : AlgStateInv L G τ m 𝒦 colI donorList σ 𝒞 A q) :
    let res := balancedGreedyInner L G 𝒦 colI donorList m τ β steps (𝒞, A, q)
    AlgStateInv L G τ m 𝒦 colI donorList σ res.1 res.2.1 res.2.2 ∧
      res.1.length = 𝒞.length := by
  induction steps generalizing 𝒞 A q with
  | zero => exact ⟨hinv, rfl⟩
  | succ n ih =>
      dsimp only [balancedGreedyInner]
      cases hstep : balancedGreedyStep L G 𝒦 colI donorList m τ β (𝒞, A, q) with
      | none => exact ⟨hinv, rfl⟩
      | some st' =>
          rcases st' with ⟨𝒞', A', q'⟩
          obtain ⟨hinv', hlen'⟩ := algStateInv_step hinv hstep
          obtain ⟨hinv'', hlen''⟩ := ih hinv'
          exact ⟨hinv'', hlen''.trans hlen'⟩

private lemma algStateInv_outer {K : ℕ} {L G τ m β iMax σ : ℕ} {𝒦 : Finset (Fin K)}
    {colI : Multiset (Finset (Fin K))} {donorList : List (Finset (Fin K))}
    (hcolI : CondC1 L 𝒦 colI ∧ CondC2 G 𝒦 colI)
    (rounds : ℕ) {𝒞 : List (Finset (Finset (Fin K)))} {q : Finset (Fin K) → ℕ}
    (h𝒞 : ∀ B ∈ 𝒞, B ⊆ donorList.toFinset ∧ B.card = m ∧ HasBoundedOverlap τ B ∧
      CondC1 L 𝒦 (colI + B.val) ∧ CondC2 G 𝒦 (colI + B.val))
    (hq : ∀ T ∈ donorList.toFinset,
      (𝒞.map (fun B ↦ if T ∈ B then 1 else 0)).sum + q T = σ * donorList.count T) :
    let res := balancedGreedyOuter L G 𝒦 colI donorList m τ β iMax rounds (𝒞, q)
    (∀ B ∈ res.1, B ⊆ donorList.toFinset ∧ B.card = m ∧ HasBoundedOverlap τ B ∧
      CondC1 L 𝒦 (colI + B.val) ∧ CondC2 G 𝒦 (colI + B.val)) ∧
    res.1.length ≤ 𝒞.length + rounds ∧
    (∃ A : Finset (Finset (Fin K)), A ⊆ donorList.toFinset ∧ A.card ≤ m ∧
      HasBoundedOverlap τ A ∧
      CondC1 L 𝒦 (colI + A.val) ∧ CondC2 G 𝒦 (colI + A.val) ∧
      ∀ T ∈ donorList.toFinset,
        (res.1.map (fun B ↦ if T ∈ B then 1 else 0)).sum + (if T ∈ A then 1 else 0) +
          res.2 T = σ * donorList.count T) ∧
    (res.1.length = 𝒞.length + rounds →
      ∀ T ∈ donorList.toFinset,
        (res.1.map (fun B ↦ if T ∈ B then 1 else 0)).sum + res.2 T =
          σ * donorList.count T) := by
  induction rounds generalizing 𝒞 q with
  | zero =>
      dsimp only [balancedGreedyOuter]
      refine ⟨h𝒞, Nat.le_refl _, ⟨∅, Finset.empty_subset _, Nat.zero_le m,
        hasBoundedOverlap_empty τ, ?_, ?_, ?_⟩, fun _ ↦ hq⟩
      · simpa using hcolI.1
      · simpa using hcolI.2
      · intro T hT
        simpa using hq T hT
  | succ n ih =>
      dsimp only [balancedGreedyOuter]
      have hinit : AlgStateInv L G τ m 𝒦 colI donorList σ 𝒞 ∅ q := by
        refine ⟨h𝒞, ⟨Finset.empty_subset _, Nat.zero_le m, hasBoundedOverlap_empty τ, ?_, ?_⟩, ?_⟩
        · simpa using hcolI.1
        · simpa using hcolI.2
        · intro T hT
          simpa using hq T hT
      have hinner := algStateInv_inner (β := β) iMax hinit
      dsimp only at hinner
      rcases hinner_eq : balancedGreedyInner L G 𝒦 colI donorList m τ β iMax (𝒞, ∅, q) with
        ⟨𝒞₁, A₁, q₁⟩
      rw [hinner_eq] at hinner
      dsimp only at hinner ⊢
      rcases hinner with ⟨⟨h𝒞₁, hA₁, hq₁⟩, hlen₁⟩
      split_ifs with hcard
      · have h𝒞' : ∀ B ∈ A₁ :: 𝒞₁, B ⊆ donorList.toFinset ∧ B.card = m ∧
            HasBoundedOverlap τ B ∧ CondC1 L 𝒦 (colI + B.val) ∧
            CondC2 G 𝒦 (colI + B.val) := by
          intro B hB
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact ⟨hA₁.1, hcard, hA₁.2.2⟩
          · exact h𝒞₁ B hB'
        have hq' : ∀ T ∈ donorList.toFinset,
            ((A₁ :: 𝒞₁).map (fun B ↦ if T ∈ B then 1 else 0)).sum + q₁ T =
              σ * donorList.count T := by
          intro T hT
          simp only [List.map_cons, List.sum_cons]
          have hT1 := hq₁ T hT
          omega
        obtain ⟨hres𝒞, hreslen, hresA, hresfull⟩ := ih h𝒞' hq'
        refine ⟨hres𝒞, ?_, hresA, fun hlen ↦ hresfull ?_⟩
        · simp only [List.length_cons, hlen₁] at hreslen
          omega
        · simp only [List.length_cons, hlen₁]
          omega
      · refine ⟨h𝒞₁, ?_, ⟨A₁, hA₁.1, hA₁.2.1, hA₁.2.2.1, hA₁.2.2.2.1,
            hA₁.2.2.2.2, hq₁⟩, fun hlen ↦ ?_⟩
        · dsimp only
          omega
        · dsimp only at hlen
          omega

/-- The number of sets returned by `balancedGreedySelection` is at most `d` (both as a list and as
a `Finset`). -/
theorem balancedGreedySelection_length_le {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K)))
    (m d τ β iMax : ℕ)
    (hcolI : CondC1 L 𝒦 colI ∧ CondC2 G 𝒦 colI) :
    let res := balancedGreedySelection L G 𝒦 colI donorList m d τ β iMax
    res.1.length ≤ d ∧ res.1.toFinset.card ≤ d := by
  rw [balancedGreedySelection]
  dsimp only
  have h0 := algStateInv_outer (τ := τ) (m := m) (β := β) (iMax := iMax)
    (σ := (d * m) / donorList.length) (donorList := donorList) hcolI d (𝒞 := [])
    (q := fun T ↦ ((d * m) / donorList.length) * donorList.count T)
    (fun _ h ↦ False.elim (List.not_mem_nil h))
    (fun T _ ↦ by simp)
  have hlen : (balancedGreedyOuter L G 𝒦 colI donorList m τ β iMax d
      ([], fun T ↦ ((d * m) / donorList.length) * donorList.count T)).1.length ≤ d := by
    simpa using h0.2.1
  exact ⟨hlen, (List.toFinset_card_le _).trans hlen⟩

/-- Soundness of Algorithm 1: assuming `colI` is linearly decodable (`CondC1` and `CondC2`,
Lemma 1), every committed set `A ∈ 𝒞_out` is an `m`-subset of `donorList` with pairwise overlap
at most `τ` and preserves `CondC1` and `CondC2` when added to `colI`. -/
theorem balancedGreedySelection_sound {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K)))
    (m d τ β iMax : ℕ)
    (hcolI : CondC1 L 𝒦 colI ∧ CondC2 G 𝒦 colI) :
    let 𝒞_out := (balancedGreedySelection L G 𝒦 colI donorList m d τ β iMax).1
    ∀ A ∈ 𝒞_out, A ⊆ donorList.toFinset ∧ A.card = m ∧ HasBoundedOverlap τ A ∧
      CondC1 L 𝒦 (colI + A.val) ∧ CondC2 G 𝒦 (colI + A.val) := by
  rw [balancedGreedySelection]
  dsimp only
  exact (algStateInv_outer (τ := τ) (m := m) (β := β) (iMax := iMax)
    (σ := (d * m) / donorList.length) (donorList := donorList) hcolI d (𝒞 := [])
    (q := fun T ↦ ((d * m) / donorList.length) * donorList.count T)
    (fun _ h ↦ False.elim (List.not_mem_nil h))
    (fun T _ ↦ by simp)).1

/-- Every committed set `A ∈ 𝒞_out` returned by `balancedGreedySelection` produces a
`(t + 1)`-valid, `C₁`/`C₂`-decodable (Lemma 1) retained schedule column `colI + A.val` of size
`colI.card + m`. -/
theorem balancedGreedySelection_valid_and_conds {K t : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K)))
    (m d τ β iMax : ℕ)
    (hvalidI : ValidGroupSet t 𝒦 colI)
    (hvalidD : ∀ T ∈ donorList, T ⊆ 𝒦 ∧ T.card = t + 1)
    (hcolI : CondC1 L 𝒦 colI ∧ CondC2 G 𝒦 colI) :
    let 𝒞_out := (balancedGreedySelection L G 𝒦 colI donorList m d τ β iMax).1
    ∀ A ∈ 𝒞_out,
      ValidGroupSet t 𝒦 (colI + A.val) ∧
      CondC1 L 𝒦 (colI + A.val) ∧
      CondC2 G 𝒦 (colI + A.val) ∧
      (colI + A.val).card = colI.card + m := by
  dsimp only
  intro A hA
  obtain ⟨hAsub, hAcard, _, hC1, hC2⟩ :=
    balancedGreedySelection_sound L G 𝒦 colI donorList m d τ β iMax hcolI A hA
  have hvalidA : ValidGroupSet t 𝒦 A.val := by
    rw [validGroupSet_iff]
    intro T hT
    exact hvalidD T (List.mem_toFinset.mp (hAsub (Finset.mem_val.mp hT)))
  refine ⟨(validGroupSet_add t 𝒦 colI A.val).mpr ⟨hvalidI, hvalidA⟩, hC1, hC2, ?_⟩
  rw [Multiset.card_add]
  exact congrArg (colI.card + ·) hAcard

/-- General step invariant of `balancedGreedySelection` upon arbitrary termination (including
early interruption with an uncommitted working set `A` of size at most `m`). -/
theorem balancedGreedySelection_step_invariant {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K)))
    (m d τ β iMax : ℕ)
    (hcolI : CondC1 L 𝒦 colI ∧ CondC2 G 𝒦 colI) :
    let res := balancedGreedySelection L G 𝒦 colI donorList m d τ β iMax
    let σ := (d * m) / donorList.length
    ∃ A : Finset (Finset (Fin K)),
      A ⊆ donorList.toFinset ∧ A.card ≤ m ∧ HasBoundedOverlap τ A ∧
        CondC1 L 𝒦 (colI + A.val) ∧ CondC2 G 𝒦 (colI + A.val) ∧
        ∀ T ∈ donorList.toFinset,
          (res.1.map (fun B ↦ if T ∈ B then 1 else 0)).sum + (if T ∈ A then 1 else 0) +
            res.2 T = σ * donorList.count T := by
  rw [balancedGreedySelection]
  dsimp only
  exact (algStateInv_outer (τ := τ) (m := m) (β := β) (iMax := iMax)
    (σ := (d * m) / donorList.length) (donorList := donorList) hcolI d (𝒞 := [])
    (q := fun T ↦ ((d * m) / donorList.length) * donorList.count T)
    (fun _ h ↦ False.elim (List.not_mem_nil h))
    (fun T _ ↦ by simp)).2.2.1

private lemma sum_indicator_list_eq {K : ℕ} (donorCol : Finset (Finset (Fin K)))
    (𝒞 : List (Finset (Finset (Fin K)))) (m : ℕ)
    (hB : ∀ B ∈ 𝒞, B ⊆ donorCol ∧ B.card = m) :
    ∑ T ∈ donorCol, (𝒞.map (fun B ↦ if T ∈ B then 1 else 0)).sum = 𝒞.length * m := by
  induction 𝒞 with
  | nil => simp
  | cons B bs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
      have hB0 := hB B List.mem_cons_self
      have hsumB : ∑ T ∈ donorCol, (if T ∈ B then 1 else 0) = m := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hB0.1, hB0.2]
      have ih' := ih fun B' hB' ↦ hB B' (List.mem_cons_of_mem B hB')
      rw [hsumB, ih']
      ring

private lemma sum_count_toFinset_eq_length {K : ℕ} (donorList : List (Finset (Fin K))) :
    ∑ T ∈ donorList.toFinset, donorList.count T = donorList.length := by
  calc
    ∑ T ∈ donorList.toFinset, donorList.count T
        = ∑ T ∈ (donorList : Multiset (Finset (Fin K))).toFinset,
            (donorList : Multiset (Finset (Fin K))).count T := by
          simp only [List.toFinset_coe, Multiset.coe_count]
    _ = (donorList : Multiset (Finset (Fin K))).card :=
          Multiset.toFinset_sum_count_eq _
    _ = donorList.length := Multiset.coe_card _

/-- Quota conservation upon full completion: if `balancedGreedySelection` reaches
`𝒞_out.length = d` and `donorList.length * σ = d * m` (with regularity target
`σ = (d * m) / donorList.length`), then every `T ∈ donorList.toFinset` exhausts its quota
(`q_out T = 0`) and appears in exactly `σ * donorList.count T` committed sets of `𝒞_out`. -/
theorem balancedGreedySelection_quota_conservation {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K)))
    (m d τ β iMax : ℕ)
    (hcolI : CondC1 L 𝒦 colI ∧ CondC2 G 𝒦 colI)
    (hlen : (balancedGreedySelection L G 𝒦 colI donorList m d τ β iMax).1.length = d)
    (hdiv : donorList.length * ((d * m) / donorList.length) = d * m) :
    let res := balancedGreedySelection L G 𝒦 colI donorList m d τ β iMax
    let σ := (d * m) / donorList.length
    ∀ T ∈ donorList.toFinset,
      res.2 T = 0 ∧
        (res.1.map (fun B ↦ if T ∈ B then 1 else 0)).sum = σ * donorList.count T := by
  rw [balancedGreedySelection] at hlen ⊢
  dsimp only at hlen ⊢
  set donorCol := donorList.toFinset
  set σ := (d * m) / donorList.length
  have hout := algStateInv_outer (τ := τ) (m := m) (β := β) (iMax := iMax)
    (σ := σ) (donorList := donorList) hcolI d (𝒞 := [])
    (q := fun T ↦ σ * donorList.count T)
    (fun _ h ↦ False.elim (List.not_mem_nil h))
    (fun T _ ↦ by simp)
  set res := balancedGreedyOuter L G 𝒦 colI donorList m τ β iMax d
    ([], fun T ↦ σ * donorList.count T)
  have hcons := hout.2.2.2 (by simpa using hlen)
  have hsum_eq : ∑ T ∈ donorCol, (res.1.map (fun B ↦ if T ∈ B then 1 else 0)).sum = d * m := by
    rw [sum_indicator_list_eq donorCol res.1 m (fun B hB ↦ ⟨(hout.1 B hB).1, (hout.1 B hB).2.1⟩),
      hlen]
  have htot : (∑ T ∈ donorCol, (res.1.map (fun B ↦ if T ∈ B then 1 else 0)).sum) +
      ∑ T ∈ donorCol, res.2 T = d * m := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ T ∈ donorCol, ((res.1.map (fun B ↦ if T ∈ B then 1 else 0)).sum + res.2 T)
          = ∑ T ∈ donorCol, σ * donorList.count T := Finset.sum_congr rfl fun T hT ↦ hcons T hT
      _ = σ * ∑ T ∈ donorCol, donorList.count T := by rw [← Finset.mul_sum]
      _ = donorList.length * σ := by
            rw [show donorCol = donorList.toFinset from rfl, sum_count_toFinset_eq_length,
              mul_comm]
      _ = d * m := hdiv
  have hqsum : ∑ T ∈ donorCol, res.2 T = 0 := by omega
  have hqzero : ∀ T ∈ donorCol, res.2 T = 0 := by
    intro T hT
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := res.2)
      (fun _ _ ↦ Nat.zero_le _) hT).trans_eq hqsum)
  intro T hT
  have hqT := hqzero T hT
  have hcnt := hcons T hT
  rw [hqT, add_zero] at hcnt
  exact ⟨hqT, hcnt⟩

private lemma multiset_coe_filter_card_eq_sum {K : ℕ}
    (𝒞 : List (Finset (Finset (Fin K)))) (T : Finset (Fin K)) :
    ((𝒞 : Multiset (Finset (Finset (Fin K)))).filter fun B ↦ T ∈ B).card =
      (𝒞.map (fun B ↦ if T ∈ B then 1 else 0)).sum := by
  rw [Multiset.filter_coe, Multiset.coe_card]
  induction 𝒞 with
  | nil => simp
  | cons B bs ih =>
      by_cases hTB : T ∈ B
      · simp [hTB, ih, add_comm]
      · simp [hTB, ih]

/-- Regularity on the `Multiset` collection without requiring `Nodup` or deduplication: upon
full completion (`𝒞_out.length = d` and `donorList.length * σ = d * m`), `(𝒞_out : Multiset _)`
has cardinality `d`, consists of `m`-subsets of `donorList`, and contains each codeword `T` in
exactly `σ * (donorList : Multiset _).count T` sets. -/
theorem balancedGreedySelection_regular {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K)))
    (m d τ β iMax : ℕ)
    (hcolI : CondC1 L 𝒦 colI ∧ CondC2 G 𝒦 colI)
    (hlen : (balancedGreedySelection L G 𝒦 colI donorList m d τ β iMax).1.length = d)
    (hdiv : donorList.length * ((d * m) / donorList.length) = d * m) :
    let 𝒞_out : Multiset (Finset (Finset (Fin K))) :=
      (balancedGreedySelection L G 𝒦 colI donorList m d τ β iMax).1
    𝒞_out.card = d ∧
      (∀ A ∈ 𝒞_out,
        (∀ T ∈ A, T ∈ (donorList : Multiset (Finset (Fin K)))) ∧ A.card = m) ∧
      (∀ T ∈ (donorList : Multiset (Finset (Fin K))),
        (𝒞_out.filter fun A ↦ T ∈ A).card =
          ((d * m) / donorList.length) *
            (donorList : Multiset (Finset (Fin K))).count T) := by
  refine ⟨by rw [Multiset.coe_card, hlen], fun A hA ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨hAsub, hAcard, _, _, _⟩ :=
      balancedGreedySelection_sound L G 𝒦 colI donorList m d τ β iMax hcolI A
        (Multiset.mem_coe.mp hA)
    exact ⟨fun T hT ↦ Multiset.mem_coe.mpr (List.mem_toFinset.mp (hAsub hT)), hAcard⟩
  · have hTd : T ∈ donorList.toFinset := List.mem_toFinset.mpr (Multiset.mem_coe.mp hT)
    have hcnt := (balancedGreedySelection_quota_conservation L G 𝒦 colI donorList
      m d τ β iMax hcolI hlen hdiv T hTd).2
    rw [multiset_coe_filter_card_eq_sum, hcnt, Multiset.coe_count]

private lemma count_toFinset_filter_eq_sum {K : ℕ} {𝒞 : List (Finset (Finset (Fin K)))}
    (hnd : 𝒞.Nodup) (T : Finset (Fin K)) :
    (𝒞.toFinset.filter (fun B ↦ T ∈ B)).card =
      (𝒞.map (fun B ↦ if T ∈ B then 1 else 0)).sum := by
  have hfilt : (𝒞.filter (fun B ↦ decide (T ∈ B))).toFinset =
      𝒞.toFinset.filter (fun B ↦ T ∈ B) := by
    ext B
    simp [List.mem_toFinset]
  rw [← hfilt, List.toFinset_card_of_nodup (hnd.filter _)]
  induction 𝒞 with
  | nil => simp
  | cons B bs ih =>
      by_cases hTB : T ∈ B
      · simp [hTB, ih (List.nodup_cons.mp hnd).2, add_comm]
      · simp [hTB, ih (List.nodup_cons.mp hnd).2]

/-- Regularity of the deduplicated `Finset` collection: upon full completion with distinct sets
(`𝒞_out.Nodup`) and distinct donor entries (`donorList.Nodup`), `𝒞_out.toFinset` has cardinality
`d` and every codeword `T ∈ donorList.toFinset` appears in exactly
`σ = (d * m) / donorList.toFinset.card` sets of `𝒞_out.toFinset`. -/
theorem balancedGreedySelection_regular_toFinset {K : ℕ} (L G : ℕ) (𝒦 : Finset (Fin K))
    (colI : Multiset (Finset (Fin K))) (donorList : List (Finset (Fin K)))
    (m d τ β iMax : ℕ)
    (hcolI : CondC1 L 𝒦 colI ∧ CondC2 G 𝒦 colI)
    (hlen : (balancedGreedySelection L G 𝒦 colI donorList m d τ β iMax).1.length = d)
    (hdnd : donorList.Nodup)
    (hnd : (balancedGreedySelection L G 𝒦 colI donorList m d τ β iMax).1.Nodup)
    (hdiv : donorList.toFinset.card * ((d * m) / donorList.toFinset.card) = d * m) :
    let 𝒞_out := (balancedGreedySelection L G 𝒦 colI donorList m d τ β iMax).1
    𝒞_out.toFinset.card = d ∧
      ∀ T ∈ donorList.toFinset,
        (𝒞_out.toFinset.filter (fun B ↦ T ∈ B)).card =
          (d * m) / donorList.toFinset.card := by
  have hlenD : donorList.length = donorList.toFinset.card :=
    (List.toFinset_card_of_nodup hdnd).symm
  have hdiv' : donorList.length * ((d * m) / donorList.length) = d * m := by
    simpa [hlenD] using hdiv
  have hreg := balancedGreedySelection_regular L G 𝒦 colI donorList m d τ β iMax
    hcolI hlen hdiv'
  refine ⟨(List.toFinset_card_of_nodup hnd).trans hlen, fun T hT ↦ ?_⟩
  have hTm : T ∈ (donorList : Multiset (Finset (Fin K))) :=
    Multiset.mem_coe.mpr (List.mem_toFinset.mp hT)
  have hcnt := hreg.2.2 T hTm
  rw [multiset_coe_filter_card_eq_sum] at hcnt
  rw [count_toFinset_filter_eq_sum hnd T, hcnt, Multiset.coe_count,
    List.count_eq_one_of_mem hdnd (List.mem_toFinset.mp hT), hlenD, Nat.mul_one]

end Papers.arxiv_2603_06534
