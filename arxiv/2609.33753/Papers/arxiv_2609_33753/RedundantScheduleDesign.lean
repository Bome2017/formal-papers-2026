module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Yuan Shen, "Concurrent Coded
   Signal-Multiplexing Ranging for Half-Duplex Asynchronous Networks", arXiv:2609.33753 (v1),
   https://arxiv.org/abs/2609.33753. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.33753/README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2609_33753.Defs
public import Papers.arxiv_2609_33753.ConstrainedRounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greedy Schedule Extension for Higher Observation Redundancy (`q > 1`)

This module formalizes Section V-B (`subsec:qgreater1_construction`) and the sequential
`q`-redundant SM-NR baseline (`\label{eq:sim_smnr_q}`, `\label{eq:sim_costs}`) of Zhang and Shen
(`arXiv:2609.33753v1`, `CC_SMNR_v8.tex`) under standard Lean axioms.

## Source correspondence

* `arXiv:2609.33753v1`, `CC_SMNR_v8.tex`, Section V-B (`subsec:qgreater1_construction`,
  lines 755--907): `\label{eq:q_hamming_relation}`, Algorithm 2 (`\label{alg:qgreater1_greedy}`),
  `\label{eq:admissible_candidate_set}`, `\label{eq:greedy_load_metric}`, Algorithm 3
  (`\label{alg:qgreater1_adaptive}`), `\label{eq:W_R_set}`, deterministic disjoint-block fallback
  (eq. `(32)`), and round-count bounds `R_{\mathrm{cw,LB}} \le R_{\mathrm{alg}} \le M q`.
* `arXiv:2609.33753v1`, `CC_SMNR_v8.tex`, Section VI-C--D (`\label{eq:sim_costs}`,
  `\label{eq:sim_smnr_q}`, lines 1070--1096).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_33753

open Finset

/-! ### Hamming Distance and Intersection Characterization (`\label{eq:q_hamming_relation}`) -/

/-- Hamming distance between two binary length-`R` codewords equals the cardinality of the
symmetric difference of their supports. -/
theorem hammingDist_eq_card_sdiff_union {R : ℕ} (x₁ x₂ : Fin R → Fin 2) :
    hammingDist x₁ x₂ =
      #(codewordSupport x₁ \ codewordSupport x₂) + #(codewordSupport x₂ \ codewordSupport x₁) := by
  have hdisj : Disjoint (codewordSupport x₁ \ codewordSupport x₂)
      (codewordSupport x₂ \ codewordSupport x₁) := disjoint_sdiff_sdiff
  rw [← card_union_of_disjoint hdisj, hammingDist]
  congr 1
  ext r
  simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff, mem_codewordSupport]
  rcases (by omega : x₁ r = 0 ∨ x₁ r = 1) with h1 | h1 <;>
    rcases (by omega : x₂ r = 0 ∨ x₂ r = 1) with h2 | h2 <;> simp [h1, h2]

/-- For two constant-weight-`w` codewords, both directional observation counts equal
`w - |A₁ ∩ A₂|`, and `hammingDist x₁ x₂ = 2 * (w - |A₁ ∩ A₂|)` (`\label{eq:q_hamming_relation}`). -/
theorem cw_dirObsCount_and_hammingDist {R M w : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hcw : IsConstantWeight w X) (j₁ j₂ : Fin M) :
    let A₁ := codewordSupport (nodeCodeword X j₁)
    let A₂ := codewordSupport (nodeCodeword X j₂)
    dirObsCount X j₁ j₂ = w - #(A₁ ∩ A₂) ∧
      dirObsCount X j₂ j₁ = w - #(A₁ ∩ A₂) ∧
      hammingDist (nodeCodeword X j₁) (nodeCodeword X j₂) = 2 * dirObsCount X j₁ j₂ ∧
      (dirObsCount X j₁ j₂ : ℝ) =
        (1 / 2 : ℝ) * (hammingDist (nodeCodeword X j₁) (nodeCodeword X j₂) : ℝ) := by
  dsimp only
  set A₁ := codewordSupport (nodeCodeword X j₁)
  set A₂ := codewordSupport (nodeCodeword X j₂)
  have hw₁ : #A₁ = w := isConstantWeight_iff.mp hcw j₁
  have hw₂ : #A₂ = w := isConstantWeight_iff.mp hcw j₂
  have hs₁ : #(A₁ \ A₂) = w - #(A₁ ∩ A₂) := by
    have h := card_sdiff_add_card_inter A₁ A₂
    omega
  have hs₂ : #(A₂ \ A₁) = w - #(A₁ ∩ A₂) := by
    have h := card_sdiff_add_card_inter A₂ A₁
    rw [inter_comm] at h
    omega
  have hd₁ : dirObsCount X j₁ j₂ = w - #(A₁ ∩ A₂) := by
    rw [dirObsCount_eq_card_sdiff]
    exact hs₁
  have hd₂ : dirObsCount X j₂ j₁ = w - #(A₁ ∩ A₂) := by
    rw [dirObsCount_eq_card_sdiff]
    exact hs₂
  have hham : hammingDist (nodeCodeword X j₁) (nodeCodeword X j₂) = 2 * dirObsCount X j₁ j₂ := by
    rw [hammingDist_eq_card_sdiff_union, ← dirObsCount_eq_card_sdiff, ← dirObsCount_eq_card_sdiff]
    omega
  refine ⟨hd₁, hd₂, hham, ?_⟩
  have hcast : (hammingDist (nodeCodeword X j₁) (nodeCodeword X j₂) : ℝ) =
      2 * (dirObsCount X j₁ j₂ : ℝ) := by exact_mod_cast hham
  linarith

/-- Redundancy equivalence (`\label{eq:q_hamming_relation}`): for `q ≤ w`, two weight-`w` codewords
have at least `q` directional observations in both directions iff their Hamming distance is at
least `2 * q`, iff their supports intersect in at most `w - q` rounds. -/
theorem cw_redundancy_iff_hammingDist_and_inter {R M w q : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hcw : IsConstantWeight w X) (hqw : q ≤ w)
    (j₁ j₂ : Fin M) :
    (q ≤ dirObsCount X j₁ j₂ ∧ q ≤ dirObsCount X j₂ j₁) ↔
      2 * q ≤ hammingDist (nodeCodeword X j₁) (nodeCodeword X j₂) ∧
      #(codewordSupport (nodeCodeword X j₁) ∩ codewordSupport (nodeCodeword X j₂)) ≤ w - q := by
  obtain ⟨hd₁, hd₂, hham, _⟩ := cw_dirObsCount_and_hammingDist hcw j₁ j₂
  have hinter :
      #(codewordSupport (nodeCodeword X j₁) ∩ codewordSupport (nodeCodeword X j₂)) ≤ w := by
    have h := card_le_card (inter_subset_left :
      codewordSupport (nodeCodeword X j₁) ∩ codewordSupport (nodeCodeword X j₂) ⊆
        codewordSupport (nodeCodeword X j₁))
    have hw₁ : #(codewordSupport (nodeCodeword X j₁)) = w := isConstantWeight_iff.mp hcw j₁
    omega
  omega

/-- Weight range restriction (`\label{subsec:qgreater1_construction}`): in any network with
`2 ≤ M` (`N ≥ 3`), every feasible constant-weight-`w` schedule with redundancy `q` satisfies
`q ≤ w ≤ R - q`. -/
theorem cw_weight_bounds_of_redundant {R M w q : ℕ} (hM : 2 ≤ M)
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hcw : IsConstantWeight w X)
    (hobs : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → q ≤ dirObsCount X j₁ j₂) :
    q ≤ w ∧ w ≤ R - q := by
  let j₀ : Fin M := ⟨0, by omega⟩
  let j₁ : Fin M := ⟨1, by omega⟩
  have hjne : j₀ ≠ j₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [j₀, j₁] at hv
    omega
  have hw₀ : #(codewordSupport (nodeCodeword X j₀)) = w := isConstantWeight_iff.mp hcw j₀
  have hq_le_w : q ≤ w := by
    have h1 := hobs j₀ j₁ hjne
    have h2 := dirObsCount_le_card_codewordSupport X j₀ j₁
    omega
  have hw_le_Rq : w ≤ R - q := by
    have h1 := hobs j₁ j₀ hjne.symm
    rw [dirObsCount_eq_card_sdiff] at h1
    have hsub : codewordSupport (nodeCodeword X j₁) \ codewordSupport (nodeCodeword X j₀) ⊆
        univ \ codewordSupport (nodeCodeword X j₀) := sdiff_subset_sdiff (subset_univ _) subset_rfl
    have hcard_le := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hw₀] at hcard_le
    have hw_le_R : w ≤ R := by
      rw [← hw₀]
      simpa using card_le_univ (codewordSupport (nodeCodeword X j₀))
    omega
  exact ⟨hq_le_w, hw_le_Rq⟩

/-! ### Admissible Candidate Set and Greedy Construction (`alg:qgreater1_greedy`) -/

/-- Admissible candidate set `\mathcal C(\mathcal F)` (`\label{eq:admissible_candidate_set}`) for
fixed `(R, w, q, KMax)` given currently selected weight-`w` codeword supports `ℱ`. -/
def admissibleCandidates (R w q KMax : ℕ) (ℱ : Finset (Finset (Fin R))) :
    Finset (Finset (Fin R)) :=
  (univ.powersetCard w).filter fun A ↦
    (∀ B ∈ ℱ, #(A ∩ B) ≤ w - q) ∧ (∀ r ∈ A, familyRoundLoad ℱ r + 1 ≤ KMax)

theorem admissibleCandidates_def (R w q KMax : ℕ) (ℱ : Finset (Finset (Fin R))) :
    admissibleCandidates R w q KMax ℱ =
      (univ.powersetCard w).filter fun A ↦
        (∀ B ∈ ℱ, #(A ∩ B) ≤ w - q) ∧ (∀ r ∈ A, familyRoundLoad ℱ r + 1 ≤ KMax) := by
  rfl

@[simp]
theorem mem_admissibleCandidates {R w q KMax : ℕ} {ℱ : Finset (Finset (Fin R))}
    {A : Finset (Fin R)} :
    A ∈ admissibleCandidates R w q KMax ℱ ↔
      #A = w ∧ (∀ B ∈ ℱ, #(A ∩ B) ≤ w - q) ∧ (∀ r ∈ A, familyRoundLoad ℱ r + 1 ≤ KMax) := by
  simp [admissibleCandidates, mem_powersetCard]

/-- Invariant predicate for a partially constructed `q`-redundant constant-weight family `ℱ`. -/
def IsValidRedundantFamily (R w q KMax : ℕ) (ℱ : Finset (Finset (Fin R))) : Prop :=
  ℱ ⊆ univ.powersetCard w ∧
    (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → #(A ∩ B) ≤ w - q) ∧
    ∀ r : Fin R, familyRoundLoad ℱ r ≤ KMax

theorem isValidRedundantFamily_empty (R w q KMax : ℕ) :
    IsValidRedundantFamily R w q KMax ∅ := by
  refine ⟨empty_subset _, fun A hA ↦ by simp at hA, fun r ↦ ?_⟩
  simp [familyRoundLoad_apply]

/-- Adding any candidate `A ∈ admissibleCandidates R w q KMax ℱ` (`1 ≤ q ≤ w`) increases `#ℱ` by
`1` and preserves `IsValidRedundantFamily R w q KMax`. -/
theorem isValidRedundantFamily_insert {R w q KMax : ℕ} (hq : 1 ≤ q) (hqw : q ≤ w)
    {ℱ : Finset (Finset (Fin R))} (hℱ : IsValidRedundantFamily R w q KMax ℱ)
    {A : Finset (Fin R)} (hA : A ∈ admissibleCandidates R w q KMax ℱ) :
    A ∉ ℱ ∧ #(insert A ℱ) = #ℱ + 1 ∧ IsValidRedundantFamily R w q KMax (insert A ℱ) := by
  rcases mem_admissibleCandidates.mp hA with ⟨hAw, hinter, hloadA⟩
  rcases hℱ with ⟨hsub, hpair, hloadℱ⟩
  have hnotMem : A ∉ ℱ := by
    intro hAℱ
    have hself := hinter A hAℱ
    rw [inter_self, hAw] at hself
    omega
  refine ⟨hnotMem, card_insert_of_notMem hnotMem, ?_, ?_, ?_⟩
  · intro B hB
    rcases mem_insert.mp hB with rfl | hBℱ
    · exact mem_powersetCard.mpr ⟨subset_univ _, hAw⟩
    · exact hsub hBℱ
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases mem_insert.mp hB₁ with rfl | hB₁ℱ <;> rcases mem_insert.mp hB₂ with rfl | hB₂ℱ
    · exact False.elim (hne rfl)
    · exact hinter B₂ hB₂ℱ
    · rw [inter_comm]
      exact hinter B₁ hB₁ℱ
    · exact hpair B₁ hB₁ℱ B₂ hB₂ℱ hne
  · intro r
    rw [familyRoundLoad_apply, card_eq_sum_ones, sum_filter, Finset.sum_insert hnotMem]
    by_cases hr : r ∈ A
    · have h1 := hloadA r hr
      rw [familyRoundLoad_apply, card_eq_sum_ones, sum_filter] at h1
      simp only [hr, ↓reduceIte]
      omega
    · have h1 := hloadℱ r
      rw [familyRoundLoad_apply, card_eq_sum_ones, sum_filter] at h1
      simp only [hr, ↓reduceIte, zero_add]
      exact h1

/-- Greedy per-round load sum `\sum_{r \in \mathcal A} K_r` (`\label{eq:greedy_load_metric}`). -/
def candidateLoadMetric {R : ℕ} (ℱ : Finset (Finset (Fin R))) (A : Finset (Fin R)) : ℕ :=
  ∑ r ∈ A, familyRoundLoad ℱ r

theorem candidateLoadMetric_def {R : ℕ} (ℱ : Finset (Finset (Fin R))) :
    candidateLoadMetric ℱ = fun A ↦ ∑ r ∈ A, familyRoundLoad ℱ r := by
  rfl

@[simp]
theorem candidateLoadMetric_apply {R : ℕ} (ℱ : Finset (Finset (Fin R))) (A : Finset (Fin R)) :
    candidateLoadMetric ℱ A = ∑ r ∈ A, familyRoundLoad ℱ r := by
  rfl

/-- Minimum-load candidate selection (`\label{eq:greedy_load_metric}`, line 7 of Algorithm 2):
selects an admissible candidate minimizing `candidateLoadMetric ℱ`, or `none` if
`admissibleCandidates R w q KMax ℱ` is empty. -/
noncomputable def greedySelectCandidate (R w q KMax : ℕ) (ℱ : Finset (Finset (Fin R))) :
    Option (Finset (Fin R)) :=
  let C := admissibleCandidates R w q KMax ℱ
  if hC : C.Nonempty then
    let m := C.inf' hC (candidateLoadMetric ℱ)
    let best := C.filter fun A ↦ candidateLoadMetric ℱ A = m
    have hbest : best.Nonempty := by
      obtain ⟨A, hAC, hAm⟩ := exists_mem_eq_inf' hC (candidateLoadMetric ℱ)
      exact ⟨A, mem_filter.mpr ⟨hAC, hAm.symm⟩⟩
    some (Classical.choose hbest)
  else none

/-- Whenever `greedySelectCandidate` returns `some A`, `A` belongs to `admissibleCandidates` and
achieves the global minimum of `candidateLoadMetric ℱ` over `admissibleCandidates`. -/
theorem greedySelectCandidate_spec {R w q KMax : ℕ} {ℱ : Finset (Finset (Fin R))}
    {A : Finset (Fin R)} (h : greedySelectCandidate R w q KMax ℱ = some A) :
    A ∈ admissibleCandidates R w q KMax ℱ ∧
      ∀ B ∈ admissibleCandidates R w q KMax ℱ,
        candidateLoadMetric ℱ A ≤ candidateLoadMetric ℱ B := by
  dsimp only [greedySelectCandidate] at h
  split_ifs at h with hC
  injection h with hA_eq
  subst hA_eq
  set C := admissibleCandidates R w q KMax ℱ
  set m := C.inf' hC (candidateLoadMetric ℱ)
  set best := C.filter fun B ↦ candidateLoadMetric ℱ B = m
  have hbest : best.Nonempty := by
    obtain ⟨B, hBC, hBm⟩ := exists_mem_eq_inf' hC (candidateLoadMetric ℱ)
    exact ⟨B, mem_filter.mpr ⟨hBC, hBm.symm⟩⟩
  have hA_in := Classical.choose_spec hbest
  rcases mem_filter.mp hA_in with ⟨hAC, hAm⟩
  refine ⟨hAC, fun B hBC ↦ ?_⟩
  rw [hAm]
  exact Finset.inf'_le (candidateLoadMetric ℱ) hBC

/-- Recursive greedy loop executing `steps` codeword selections for Algorithm 2
(`alg:qgreater1_greedy`). -/
noncomputable def greedyConstructLoop :
    ℕ → (R w q KMax : ℕ) → Finset (Finset (Fin R)) → Option (Finset (Finset (Fin R)))
  | 0, _, _, _, _, ℱ => some ℱ
  | steps + 1, R, w, q, KMax, ℱ =>
    match greedySelectCandidate R w q KMax ℱ with
    | none => none
    | some A => greedyConstructLoop steps R w q KMax (insert A ℱ)

/-- Algorithm 2 (`alg:qgreater1_greedy`): greedy constant-weight codeword construction for fixed
`(M, R, w, q, KMax)`. -/
noncomputable def greedyConstructCW (M R w q KMax : ℕ) : Option (Finset (Finset (Fin R))) :=
  greedyConstructLoop M R w q KMax ∅

private theorem greedyConstructLoop_sound :
    ∀ (steps R w q KMax : ℕ) {ℱ₀ ℱ : Finset (Finset (Fin R))},
      1 ≤ q → q ≤ w → IsValidRedundantFamily R w q KMax ℱ₀ →
      greedyConstructLoop steps R w q KMax ℱ₀ = some ℱ →
      #ℱ = #ℱ₀ + steps ∧ IsValidRedundantFamily R w q KMax ℱ
  | 0, _, _, _, _, _, _, _, _, hvalid, h => by
    injection h with hEq
    subst hEq
    exact ⟨rfl, hvalid⟩
  | steps + 1, R, w, q, KMax, ℱ₀, ℱ, hq, hqw, hℱ₀, h => by
    simp only [greedyConstructLoop] at h
    cases hsel : greedySelectCandidate R w q KMax ℱ₀ with
    | none => simp [hsel] at h
    | some A =>
      simp only [hsel] at h
      obtain ⟨hAC, _⟩ := greedySelectCandidate_spec hsel
      obtain ⟨_, hcard1, hℱ1⟩ := isValidRedundantFamily_insert hq hqw hℱ₀ hAC
      obtain ⟨hcard2, hℱ2⟩ := greedyConstructLoop_sound steps R w q KMax hq hqw hℱ1 h
      exact ⟨by omega, hℱ2⟩

/-- Soundness of Algorithm 2 (`alg:qgreater1_greedy`): whenever `1 ≤ q ≤ w` and
`greedyConstructCW M R w q KMax = some ℱ`, `ℱ` has cardinality `M` and induces a constant-weight-`w`
schedule satisfying `IsConstrainedFeasible q KMax`. -/
theorem greedyConstructCW_sound {M R w q KMax : ℕ} (hq : 1 ≤ q) (hqw : q ≤ w)
    {ℱ : Finset (Finset (Fin R))} (h : greedyConstructCW M R w q KMax = some ℱ) :
    #ℱ = M ∧ IsValidRedundantFamily R w q KMax ℱ ∧
      ∃ X : Matrix (Fin R) (Fin M) (Fin 2),
        IsConstantWeight w X ∧ IsConstrainedFeasible q KMax X := by
  obtain ⟨hcard0, hvalid⟩ :=
    greedyConstructLoop_sound M R w q KMax hq hqw (isValidRedundantFamily_empty R w q KMax) h
  have hcard : #ℱ = M := by simpa using hcard0
  rcases hvalid with ⟨hsub, hpair, hload⟩
  have hcard_coe : Fintype.card ℱ = M := by simpa using hcard
  let e : Fin M ≃ {S : Finset (Fin R) // S ∈ ℱ} := (Fintype.equivFinOfCardEq hcard_coe).symm
  let A : Fin M → Finset (Fin R) := fun j ↦ (e j).1
  have hA_inj : Function.Injective A := Subtype.val_injective.comp e.injective
  have hA_card : ∀ j : Fin M, #(A j) = w := fun j ↦ (mem_powersetCard.mp (hsub (e j).2)).2
  have himg : univ.image A = ℱ := by
    ext S
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hS ↦ ⟨e.symm ⟨S, hS⟩, by simp [A]⟩⟩
  let X : Matrix (Fin R) (Fin M) (Fin 2) := scheduleOfSupports A
  have hcw : IsConstantWeight w X :=
    isConstantWeight_iff.mpr fun j ↦ (codewordSupport_nodeCodeword_scheduleOfSupports A j).symm ▸
      hA_card j
  refine ⟨hcard, ⟨hsub, hpair, hload⟩, X, hcw, ?_⟩
  rw [isConstrainedFeasible_iff]
  refine ⟨?_, ?_⟩
  · intro j₁ j₂ hjne
    have hAne : A j₁ ≠ A j₂ := fun hEq ↦ hjne (hA_inj hEq)
    have hinter : #(A j₁ ∩ A j₂) ≤ w - q := hpair (A j₁) (e j₁).2 (A j₂) (e j₂).2 hAne
    obtain ⟨hd₁, _, _, _⟩ := cw_dirObsCount_and_hammingDist hcw j₁ j₂
    simp only [X, codewordSupport_nodeCodeword_scheduleOfSupports] at hd₁
    rw [hd₁]
    have hsub_le : w - (w - q) ≤ w - #(A j₁ ∩ A j₂) := Nat.sub_le_sub_left hinter w
    have hwwq : w - (w - q) = q := Nat.sub_sub_self hqw
    omega
  · intro r
    rw [roundLoad_scheduleOfSupports_eq_familyRoundLoad hA_inj r, himg]
    exact hload r

/-! ### Candidate Weight Set, Disjoint-Block Fallback, and Algorithm 3 (`alg:qgreater1_adaptive`) -/

/-- Candidate weight set `\mathcal W_R` (`\label{eq:W_R_set}`) for round count `R`. -/
def candidateWeightSet (R M q KMax : ℕ) : Finset ℕ :=
  (Icc q (R - q)).filter fun w ↦ M ≤ R.choose w ∧ M * w ≤ R * KMax

theorem candidateWeightSet_def (R M q KMax : ℕ) :
    candidateWeightSet R M q KMax =
      (Icc q (R - q)).filter fun w ↦ M ≤ R.choose w ∧ M * w ≤ R * KMax := by
  rfl

@[simp]
theorem mem_candidateWeightSet {R M q KMax w : ℕ} :
    w ∈ candidateWeightSet R M q KMax ↔
      w ∈ Icc q (R - q) ∧ M ≤ R.choose w ∧ M * w ≤ R * KMax := by
  simp [candidateWeightSet]

/-- Deterministic disjoint-block support `𝒜_j = {j * q, ..., (j + 1) * q - 1} ⊆ [M * q]`
(eq. `(32)`). -/
def disjointBlockSupport (M q : ℕ) (j : Fin M) : Finset (Fin (M * q)) :=
  univ.filter fun r : Fin (M * q) ↦ j.val * q ≤ r.val ∧ r.val < (j.val + 1) * q

@[simp]
theorem mem_disjointBlockSupport {M q : ℕ} {j : Fin M} {r : Fin (M * q)} :
    r ∈ disjointBlockSupport M q j ↔ j.val * q ≤ r.val ∧ r.val < (j.val + 1) * q := by
  simp [disjointBlockSupport]

/-- Distinct nodes have pairwise disjoint block supports in `disjointBlockSupport M q`. -/
theorem disjoint_disjointBlockSupport {M q : ℕ} {j₁ j₂ : Fin M} (hne : j₁ ≠ j₂) :
    Disjoint (disjointBlockSupport M q j₁) (disjointBlockSupport M q j₂) := by
  rw [disjoint_left]
  intro r h1 h2
  rw [mem_disjointBlockSupport] at h1 h2
  have hv : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hv with hlt | hgt
  · have : (j₁.val + 1) * q ≤ j₂.val * q := Nat.mul_le_mul_right q (by omega)
    omega
  · have : (j₂.val + 1) * q ≤ j₁.val * q := Nat.mul_le_mul_right q (by omega)
    omega

/-- Each block support `disjointBlockSupport M q j` has cardinality `q`. -/
theorem card_disjointBlockSupport (M q : ℕ) (j : Fin M) :
    #(disjointBlockSupport M q j) = q := by
  have hbij : #(disjointBlockSupport M q j) = #(univ : Finset (Fin q)) := by
    refine Finset.card_bij (fun (r : Fin (M * q)) hr ↦
      ⟨r.val - j.val * q, by
        obtain ⟨h1, h2⟩ := mem_disjointBlockSupport.mp hr
        rw [Nat.succ_mul] at h2
        omega⟩) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro r₁ hr₁ r₂ hr₂ hEq
      have h1 := (mem_disjointBlockSupport.mp hr₁).1
      have h2 := (mem_disjointBlockSupport.mp hr₂).1
      have hv := congrArg Fin.val hEq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro k _
      have hk_lt : j.val * q + k.val < M * q := by
        have hj1 : j.val + 1 ≤ M := j.isLt
        calc j.val * q + k.val < j.val * q + q := by omega
          _ = (j.val + 1) * q := by ring
          _ ≤ M * q := Nat.mul_le_mul_right q hj1
      have hmul : (j.val + 1) * q = j.val * q + q := by ring
      refine ⟨⟨j.val * q + k.val, hk_lt⟩,
        mem_disjointBlockSupport.mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      ext
      dsimp
      omega
  rw [hbij, card_univ, Fintype.card_fin]

/-- Deterministic worst-case fallback schedule (`R = M * q`, `w = q`, eq. `(32)`). -/
def disjointBlockSchedule (M q : ℕ) : Matrix (Fin (M * q)) (Fin M) (Fin 2) :=
  scheduleOfSupports (disjointBlockSupport M q)

/-- Exact properties of `disjointBlockSchedule M q` (eq. `(32)`): constant weight `q`, pairwise
Hamming distance `2 * q`, unit per-round load `K_r = 1`, and `IsConstrainedFeasible q KMax` for
any `1 ≤ KMax`. -/
theorem disjointBlockSchedule_spec {M q KMax : ℕ} (hq : 1 ≤ q) (hK : 1 ≤ KMax) :
    IsConstantWeight q (disjointBlockSchedule M q) ∧
      (∀ j₁ j₂ : Fin M, j₁ ≠ j₂ →
        hammingDist (nodeCodeword (disjointBlockSchedule M q) j₁)
          (nodeCodeword (disjointBlockSchedule M q) j₂) = 2 * q) ∧
      (∀ r : Fin (M * q), roundLoad (disjointBlockSchedule M q) r = 1) ∧
      IsConstrainedFeasible q KMax (disjointBlockSchedule M q) := by
  have hcw : IsConstantWeight q (disjointBlockSchedule M q) := by
    rw [isConstantWeight_iff]
    intro j
    rw [disjointBlockSchedule, codewordSupport_nodeCodeword_scheduleOfSupports,
      card_disjointBlockSupport]
  have hham : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ →
      hammingDist (nodeCodeword (disjointBlockSchedule M q) j₁)
        (nodeCodeword (disjointBlockSchedule M q) j₂) = 2 * q := by
    intro j₁ j₂ hjne
    obtain ⟨hd₁, _, hh, _⟩ := cw_dirObsCount_and_hammingDist hcw j₁ j₂
    have hinter0 :
        #(codewordSupport (nodeCodeword (disjointBlockSchedule M q) j₁) ∩
            codewordSupport (nodeCodeword (disjointBlockSchedule M q) j₂)) = 0 := by
      rw [disjointBlockSchedule, codewordSupport_nodeCodeword_scheduleOfSupports,
        codewordSupport_nodeCodeword_scheduleOfSupports,
        Finset.disjoint_iff_inter_eq_empty.mp (disjoint_disjointBlockSupport hjne)]
      simp
    omega
  have hload1 : ∀ r : Fin (M * q), roundLoad (disjointBlockSchedule M q) r = 1 := by
    intro r
    have hq_pos : 0 < q := by omega
    let j₀ : Fin M :=
      ⟨r.val / q, (Nat.div_lt_iff_lt_mul hq_pos).mpr r.isLt⟩
    have hr_in : r ∈ disjointBlockSupport M q j₀ := by
      rw [mem_disjointBlockSupport]
      refine ⟨Nat.div_mul_le_self r.val q, ?_⟩
      have hmul : (j₀.val + 1) * q = (r.val / q) * q + q := by dsimp [j₀]; ring
      rw [hmul]
      have hdm := Nat.div_add_mod r.val q
      have hmod := Nat.mod_lt r.val hq_pos
      have hcomm : q * (r.val / q) = (r.val / q) * q := mul_comm _ _
      omega
    have huniq : roundTransmitters (disjointBlockSchedule M q) r = {j₀} := by
      ext j
      simp only [mem_roundTransmitters, disjointBlockSchedule, scheduleOfSupports_apply,
        mem_singleton]
      split_ifs with hj
      · simp only [true_iff]
        by_contra hne
        exact Finset.disjoint_left.mp (disjoint_disjointBlockSupport hne) hj hr_in
      · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd hr_in (h ▸ hj)⟩
    rw [← card_roundTransmitters_eq_roundLoad, huniq, card_singleton]
  refine ⟨hcw, hham, hload1, ?_⟩
  rw [isConstrainedFeasible_iff]
  refine ⟨?_, fun r ↦ by rw [hload1 r]; exact hK⟩
  intro j₁ j₂ hjne
  obtain ⟨_, _, hh, _⟩ := cw_dirObsCount_and_hammingDist hcw j₁ j₂
  have h2q := hham j₁ j₂ hjne
  omega

/-- Lower bound `R_{\mathrm{cw,LB}} = \max\{R_{\mathrm{cw}}^\star, 2 q\}` for Algorithm 3
(`alg:qgreater1_adaptive`). -/
@[expose] noncomputable def redundantRoundLowerBound (M q KMax : ℕ) : ℕ :=
  max (constantWeightMinRounds M KMax) (2 * q)

theorem redundantRoundLowerBound_def (M q KMax : ℕ) :
    redundantRoundLowerBound M q KMax = max (constantWeightMinRounds M KMax) (2 * q) := rfl

/-- Algorithm 3 (`alg:qgreater1_adaptive`): searches `R ∈ [R_{\mathrm{cw,LB}}, M * q - 1]` and
`w ∈ \mathcal W_R` using `greedyConstructCW`, falling back to `disjointBlockSchedule M q` at
`R = M * q`, `w = q`. -/
noncomputable def adaptiveScheduleExtension (M q KMax : ℕ) :
    (R : ℕ) × ℕ × Matrix (Fin R) (Fin M) (Fin 2) :=
  let R_lb := redundantRoundLowerBound M q KMax
  let candidates := (Icc R_lb (M * q - 1)).sort (· ≤ ·)
  let found := candidates.findSome? fun R ↦
    ((candidateWeightSet R M q KMax).sort (· ≤ ·)).findSome? fun w ↦
      match greedyConstructCW M R w q KMax with
      | none => none
      | some ℱ =>
        if h : ℱ.card = M then
          let e : Fin M ≃ {S : Finset (Fin R) // S ∈ ℱ} :=
            (Fintype.equivFinOfCardEq (by simpa using h)).symm
          some ⟨R, w, scheduleOfSupports fun j ↦ (e j).1⟩
        else none
  match found with
  | some res => res
  | none => ⟨M * q, q, disjointBlockSchedule M q⟩

/-- Soundness and round-count bounds (`R_{\mathrm{cw,LB}} \le R_{\mathrm{alg}} \le M q`,
eq. `(33)`) of Algorithm 3 (`alg:qgreater1_adaptive`) for `2 ≤ M` (`N ≥ 3`), `1 ≤ q`, and
`1 ≤ KMax`. -/
theorem adaptiveScheduleExtension_spec {M q KMax : ℕ} (hM : 2 ≤ M) (hq : 1 ≤ q) (hK : 1 ≤ KMax) :
    let res := adaptiveScheduleExtension M q KMax
    IsConstantWeight res.2.1 res.2.2 ∧
      IsConstrainedFeasible q KMax res.2.2 ∧
      redundantRoundLowerBound M q KMax ≤ res.1 ∧
      res.1 ≤ M * q := by
  dsimp only [adaptiveScheduleExtension]
  set R_lb := redundantRoundLowerBound M q KMax
  have hfallback :
      IsConstantWeight q (disjointBlockSchedule M q) ∧
        IsConstrainedFeasible q KMax (disjointBlockSchedule M q) ∧
        R_lb ≤ M * q ∧ M * q ≤ M * q := by
    obtain ⟨hcw, _, _, hcon⟩ := disjointBlockSchedule_spec (M := M) hq hK
    refine ⟨hcw, hcon, ?_, le_rfl⟩
    rw [show R_lb = max (constantWeightMinRounds M KMax) (2 * q) from rfl, max_le_iff]
    refine ⟨?_, Nat.mul_le_mul_right q hM⟩
    calc constantWeightMinRounds M KMax ≤ M := constantWeightMinRounds_le_self (by omega) hK
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * q := Nat.mul_le_mul_left M hq
  let fR : ℕ → Option ((R : ℕ) × ℕ × Matrix (Fin R) (Fin M) (Fin 2)) := fun R ↦
    ((candidateWeightSet R M q KMax).sort (· ≤ ·)).findSome? fun w ↦
      match greedyConstructCW M R w q KMax with
      | none => none
      | some ℱ =>
        if h : ℱ.card = M then
          let e : Fin M ≃ {S : Finset (Fin R) // S ∈ ℱ} :=
            (Fintype.equivFinOfCardEq (by simpa using h)).symm
          some ⟨R, w, scheduleOfSupports fun j ↦ (e j).1⟩
        else none
  cases hfound : ((Icc R_lb (M * q - 1)).sort (· ≤ ·)).findSome? fR with
  | none => exact hfallback
  | some res =>
    obtain ⟨_, R, _, hcand_eq, hfR, _⟩ := List.findSome?_eq_some_iff.mp hfound
    have hR_mem : R ∈ (Icc R_lb (M * q - 1)).sort (· ≤ ·) := by
      rw [hcand_eq]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    rw [mem_sort] at hR_mem
    obtain ⟨_, w, _, hw_eq, hfw, _⟩ := List.findSome?_eq_some_iff.mp hfR
    have hw_mem : w ∈ (candidateWeightSet R M q KMax).sort (· ≤ ·) := by
      rw [hw_eq]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    rw [mem_sort] at hw_mem
    have hqw : q ≤ w := (mem_Icc.mp (mem_candidateWeightSet.mp hw_mem).1).1
    cases hgreedy : greedyConstructCW M R w q KMax with
    | none => simp [hgreedy] at hfw
    | some ℱ =>
      simp only [hgreedy] at hfw
      split_ifs at hfw with hcard
      injection hfw with hres_eq
      subst hres_eq
      obtain ⟨_, ⟨hsub, hpair, hload⟩, _, _, _⟩ := greedyConstructCW_sound hq hqw hgreedy
      have hcard_coe : Fintype.card ℱ = M := by simpa using hcard
      let e : Fin M ≃ {S : Finset (Fin R) // S ∈ ℱ} := (Fintype.equivFinOfCardEq hcard_coe).symm
      let A : Fin M → Finset (Fin R) := fun j ↦ (e j).1
      have hA_inj : Function.Injective A := Subtype.val_injective.comp e.injective
      have hA_card : ∀ j : Fin M, #(A j) = w := fun j ↦ (mem_powersetCard.mp (hsub (e j).2)).2
      have himg : univ.image A = ℱ := by
        ext S
        simp only [mem_image, mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hS ↦ ⟨e.symm ⟨S, hS⟩, by simp [A]⟩⟩
      let X : Matrix (Fin R) (Fin M) (Fin 2) := scheduleOfSupports A
      have hcw : IsConstantWeight w X :=
        isConstantWeight_iff.mpr fun j ↦
          (codewordSupport_nodeCodeword_scheduleOfSupports A j).symm ▸ hA_card j
      refine ⟨hcw, ?_, (mem_Icc.mp hR_mem).1, (mem_Icc.mp hR_mem).2.trans (Nat.sub_le _ _)⟩
      rw [isConstrainedFeasible_iff]
      refine ⟨?_, ?_⟩
      · intro j₁ j₂ hjne
        have hAne : A j₁ ≠ A j₂ := fun hEq ↦ hjne (hA_inj hEq)
        have hinter : #(A j₁ ∩ A j₂) ≤ w - q := hpair (A j₁) (e j₁).2 (A j₂) (e j₂).2 hAne
        obtain ⟨hd₁, _, _, _⟩ := cw_dirObsCount_and_hammingDist hcw j₁ j₂
        simp only [X, codewordSupport_nodeCodeword_scheduleOfSupports] at hd₁
        rw [hd₁]
        have hsub_le : w - (w - q) ≤ w - #(A j₁ ∩ A j₂) := Nat.sub_le_sub_left hinter w
        have hwwq : w - (w - q) = q := Nat.sub_sub_self hqw
        omega
      · intro r
        rw [roundLoad_scheduleOfSupports_eq_familyRoundLoad hA_inj r, himg]
        exact hload r

/-! ### Sequential `q`-Redundant SM-NR Baseline (`\label{eq:sim_smnr_q}`, `\label{eq:sim_costs}`) -/

/-- Non-reference transmit--listen schedule matrix for the sequential `q`-redundant SM-NR
baseline (`\label{eq:sim_smnr_q}`): node `j` transmits `q` consecutive times in block
`{j * q, ..., (j + 1) * q - 1}`. -/
def smnrRedundantSchedule (M q : ℕ) : Matrix (Fin (M * q)) (Fin M) (Fin 2) :=
  disjointBlockSchedule M q

/-- Full `(M * q + 2)`-round three-stage protocol matrix for the sequential `q`-redundant SM-NR
baseline (`\label{eq:sim_smnr_q}`, `\label{eq:sim_costs}`), enclosed by initial and final
broadcasts from reference node `0`. -/
def smnrRedundantProtocolSchedule (M q : ℕ) :
    Matrix (Fin (M * q + 2)) (Fin (M + 1)) (Fin 2) :=
  protocolSchedule (smnrRedundantSchedule M q)

/-- Exact feasibility, constant-weight, and single-transmitter TDMA properties of the sequential
`q`-redundant SM-NR baseline (`\label{eq:sim_smnr_q}`, `\label{eq:sim_costs}`). -/
theorem smnrRedundantSchedule_spec {M q KMax : ℕ} (hq : 1 ≤ q) (hK : 1 ≤ KMax) :
    IsConstantWeight q (smnrRedundantSchedule M q) ∧
      IsConstrainedFeasible q 1 (smnrRedundantSchedule M q) ∧
      IsConstrainedFeasible q KMax (smnrRedundantSchedule M q) ∧
      ∀ r : Fin (M * q + 2),
        ∑ n : Fin (M + 1), (smnrRedundantProtocolSchedule M q r n : ℕ) = 1 := by
  obtain ⟨hcw, _, hload1, hconK⟩ := disjointBlockSchedule_spec (M := M) hq hK
  obtain ⟨_, _, _, hcon1⟩ := disjointBlockSchedule_spec (M := M) hq (le_rfl : 1 ≤ 1)
  refine ⟨hcw, hcon1, hconK, fun r ↦ ?_⟩
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
  · simp [smnrRedundantProtocolSchedule, Fin.sum_univ_succ]
  · rcases Fin.eq_castSucc_or_eq_last r' with ⟨r'', rfl⟩ | rfl
    · simp only [smnrRedundantProtocolSchedule, Fin.sum_univ_succ,
        protocolSchedule_middle_zero, Fin.val_zero, protocolSchedule_middle_succ, zero_add]
      simpa [roundLoad_apply, smnrRedundantSchedule] using hload1 r''
    · simp [smnrRedundantProtocolSchedule, Fin.sum_univ_succ]

end Papers.arxiv_2609_33753
