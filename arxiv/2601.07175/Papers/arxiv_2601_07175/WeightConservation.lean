module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Radisic, "Optimal Equivariant
   Matchings on the 6-Cube with an Application to the King Wen Sequence", arXiv:2601.07175 (v3),
   https://arxiv.org/abs/2601.07175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07175.KingWen

import Papers.arxiv_2601_07175.OrbitCostBreakdown
import Mathlib.Algebra.BigOperators.Fin

/-!
# Hamming-Weight Conservation and Lexicographic Optimality on the 6-Cube

This module formalizes (under standard Lean axioms) Hamming-weight parity and rigidity lemmas,
forced weight-preservation failures on palindromes, and lexicographic optimality of
`reversePriorityMatching 6 _` and `kingWenMatching` over all Klein-orbit matchings.

## Main declarations

* `Papers.arxiv_2601_07175.weightViolationIndicator`,
  `Papers.arxiv_2601_07175.weightViolationCount`: Indicator and edge count of
  Hamming-weight preservation failures in a matching.
* `Papers.arxiv_2601_07175.LexWeightCostLe`,
  `Papers.arxiv_2601_07175.LexWeightCostLt`: Lexicographic comparison ordering matchings
  first by weight-preservation failures and second by total Hamming cost.

## Main results

* `Papers.arxiv_2601_07175.even_hammingNorm_of_isPalindrome`,
  `Papers.arxiv_2601_07175.hammingNorm_eq_of_isAntiSymmetric`,
  `Papers.arxiv_2601_07175.hammingDist_cubeRev_eq_two_of_generic_hammingNorm_three`:
  Hamming-weight parity and rigidity lemmas for palindromic, anti-symmetric, and weight-`3`
  generic vertices.
* `Papers.arxiv_2601_07175.weightViolationCount_reversePriorityMatching_six`,
  `Papers.arxiv_2601_07175.weightViolationCount_kingWenMatching`,
  `Papers.arxiv_2601_07175.weightViolationCount_ge_four_of_isOrbitMatching`: Exact count
  `4` of weight-violating pairs and lower bound `4` for all orbit perfect matchings.
* `Papers.arxiv_2601_07175.reversePriorityMatching_six_lex_lt_of_ne`,
  `Papers.arxiv_2601_07175.reversePriorityMatching_six_existsUnique_lex_optimal`,
  `Papers.arxiv_2601_07175.kingWenMatching_is_unique_lex_optimal`: Unique lexicographic
  optimality of `reversePriorityMatching 6 _` and `kingWenMatching`.

## Source correspondence

Formalizes Section 4.3 (`prop:forcedviolations`, `thm:lex`) of Radisic (`arXiv:2601.07175v3`)
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_07175

open SimpleGraph

/-! ### Hamming Weight Lemmas (Section 4.3) -/

/-- For any even dimension `2 * m`, every palindrome has even Hamming weight. -/
theorem even_hammingNorm_of_isPalindrome {m : ℕ} {h : CubeVertex (2 * m)} (hp : IsPalindrome h) :
    Even (hammingNorm h) := by
  rw [hammingNorm_cubeVertex_eq_card_eq_one]
  let S : Finset (Fin (2 * m)) := Finset.univ.filter fun i ↦ h i = 1
  have hsplit : (S.filter fun i ↦ i.val < m).card + (S.filter fun i ↦ ¬i.val < m).card = S.card :=
    Finset.card_filter_add_card_filter_not (fun i : Fin (2 * m) ↦ i.val < m)
  have hrev_eq : ∀ i : Fin (2 * m), h (Fin.rev i) = h i := fun i ↦ by
    have hpi : cubeRev h i = h i := congrFun ((isPalindrome_def h).mp hp) i
    simpa [cubeRev_apply] using hpi
  have hbij : (S.filter fun i ↦ i.val < m).card = (S.filter fun i ↦ ¬i.val < m).card := by
    refine Finset.card_bij (fun i _ ↦ Fin.rev i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
      refine ⟨(hrev_eq i).trans hi.1, ?_⟩
      rw [Fin.val_rev]
      omega
    · intro i₁ _ i₂ _ heq
      exact Fin.rev_injective heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj ⊢
      refine ⟨Fin.rev j, ⟨(hrev_eq j).trans hj.1, ?_⟩, Fin.rev_rev j⟩
      rw [Fin.val_rev]
      omega
  rw [← hsplit, ← hbij]
  exact ⟨(S.filter fun i ↦ i.val < m).card, rfl⟩

/-- No palindromic hexagram has Hamming weight `3`. -/
theorem hammingNorm_ne_three_of_isPalindrome {h : Hexagram} (hp : IsPalindrome h) :
    hammingNorm h ≠ 3 := by
  have heven : Even (hammingNorm h) := even_hammingNorm_of_isPalindrome (m := 3) hp
  rcases heven with ⟨k, hk⟩
  omega

/-- Every anti-symmetric vertex in even dimension `2 * m` has Hamming weight `m`. -/
theorem hammingNorm_eq_of_isAntiSymmetric {m : ℕ} {h : CubeVertex (2 * m)}
    (ha : IsAntiSymmetric h) :
    hammingNorm h = m := by
  have h1 := hammingNorm_cubeRev h
  have h2 := hammingNorm_cubeComp h
  have h3 : cubeRev h = cubeComp h := (isAntiSymmetric_iff_cubeRev_eq_cubeComp h).mp ha
  have h4 := hammingNorm_cubeVertex_le h
  rw [h3, h2] at h1
  omega

private lemma parity_mirror_pair (a b : Fin 2) :
    ((if a ≠ b then 1 else 0) + (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0)) % 2 = 0 := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma hammingDist_cubeRev_hexagram_eq' (h : Hexagram) :
    hammingDist h (cubeRev h) =
      2 * ((if h 0 ≠ h 5 then 1 else 0) +
           (if h 1 ≠ h 4 then 1 else 0) +
           (if h 2 ≠ h 3 then 1 else 0)) := by
  rw [hammingDist, Finset.card_filter, Fin.sum_univ_six]
  have hr0 : cubeRev h 0 = h 5 := rfl
  have hr1 : cubeRev h 1 = h 4 := rfl
  have hr2 : cubeRev h 2 = h 3 := rfl
  have hr3 : cubeRev h 3 = h 2 := rfl
  have hr4 : cubeRev h 4 = h 1 := rfl
  have hr5 : cubeRev h 5 = h 0 := rfl
  rw [hr0, hr1, hr2, hr3, hr4, hr5]
  have h50 : (h 5 ≠ h 0) ↔ (h 0 ≠ h 5) := ne_comm
  have h41 : (h 4 ≠ h 1) ↔ (h 1 ≠ h 4) := ne_comm
  have h32 : (h 3 ≠ h 2) ↔ (h 2 ≠ h 3) := ne_comm
  simp only [h50, h41, h32]
  omega

private lemma hammingNorm_hexagram_eq (h : Hexagram) :
    hammingNorm h =
      (if h 0 = 1 then 1 else 0) + (if h 5 = 1 then 1 else 0) +
      ((if h 1 = 1 then 1 else 0) + (if h 4 = 1 then 1 else 0)) +
      ((if h 2 = 1 then 1 else 0) + (if h 3 = 1 then 1 else 0)) := by
  rw [hammingNorm_cubeVertex_eq_card_eq_one, Finset.card_filter, Fin.sum_univ_six]
  omega

/-- Any generic hexagram of Hamming weight `3` has reversal distance `2`. -/
theorem hammingDist_cubeRev_eq_two_of_generic_hammingNorm_three {h : Hexagram}
    (hp : ¬IsPalindrome h) (ha : ¬IsAntiSymmetric h) (hw : hammingNorm h = 3) :
    hammingDist h (cubeRev h) = 2 := by
  have hle : hammingDist h (cubeRev h) ≤ 6 := hammingDist_cubeRev_le h
  have hne0 : hammingDist h (cubeRev h) ≠ 0 := fun h0 ↦
    hp ((isPalindrome_iff_eq_cubeRev h).mpr (hammingDist_eq_zero.mp h0))
  have hne6 : hammingDist h (cubeRev h) ≠ 6 :=
    (hammingDist_cubeRev_eq_iff h).not.mpr ha
  have hdist := hammingDist_cubeRev_hexagram_eq' h
  have hnorm := hammingNorm_hexagram_eq h
  have hp0 := parity_mirror_pair (h 0) (h 5)
  have hp1 := parity_mirror_pair (h 1) (h 4)
  have hp2 := parity_mirror_pair (h 2) (h 3)
  omega

/-! ### Forced Failures of Weight Preservation (Proposition 4.7) -/

/-- Indicator equal to `1` if `u` and `v` have distinct Hamming weights, and `0` otherwise. -/
@[expose] def weightViolationIndicator {n : ℕ} (u v : CubeVertex n) : ℕ :=
  if hammingNorm u ≠ hammingNorm v then 1 else 0

/-- Definitional unfolding of `weightViolationIndicator`. -/
theorem weightViolationIndicator_def {n : ℕ} (u v : CubeVertex n) :
    weightViolationIndicator u v = if hammingNorm u ≠ hammingNorm v then 1 else 0 :=
  rfl

/-- `weightViolationIndicator` vanishes when two vertices have equal Hamming weight. -/
@[simp]
theorem weightViolationIndicator_of_eq {n : ℕ} {u v : CubeVertex n}
    (h : hammingNorm u = hammingNorm v) :
    weightViolationIndicator u v = 0 := by
  simp [weightViolationIndicator_def, h]

/-- `weightViolationIndicator` equals `1` when two vertices have distinct Hamming weights. -/
@[simp]
theorem weightViolationIndicator_of_ne {n : ℕ} {u v : CubeVertex n}
    (h : hammingNorm u ≠ hammingNorm v) :
    weightViolationIndicator u v = 1 := by
  simp [weightViolationIndicator_def, h]

/-- `weightViolationIndicator` is symmetric in its two vertex arguments. -/
theorem weightViolationIndicator_symm {n : ℕ} (u v : CubeVertex n) :
    weightViolationIndicator u v = weightViolationIndicator v u := by
  simp only [weightViolationIndicator_def, ne_comm]

/-- Number of edges in a matching `M` whose endpoints have different Hamming weights. -/
noncomputable def weightViolationCount {n : ℕ}
    (M : Subgraph (⊤ : SimpleGraph (CubeVertex n))) : ℕ :=
  matchingCost weightViolationIndicator weightViolationIndicator_symm M

/-- Definitional edge-sum expansion of `weightViolationCount`. -/
theorem weightViolationCount_def {n : ℕ}
    (M : Subgraph (⊤ : SimpleGraph (CubeVertex n))) [Fintype M.spanningCoe.edgeSet] :
    weightViolationCount M =
      ∑ e ∈ M.spanningCoe.edgeFinset,
        Sym2.lift ⟨weightViolationIndicator, weightViolationIndicator_symm⟩ e :=
  matchingCost_def weightViolationIndicator weightViolationIndicator_symm M

/-- `weightViolationCount M` equals the number of edges of `M` whose endpoints have distinct
Hamming weights. -/
theorem weightViolationCount_eq_card_filter {n : ℕ}
    (M : Subgraph (⊤ : SimpleGraph (CubeVertex n))) [Fintype M.spanningCoe.edgeSet]
    [DecidablePred (Sym2.lift ⟨fun u v : CubeVertex n ↦ hammingNorm u ≠ hammingNorm v,
      fun _ _ ↦ propext ne_comm⟩)] :
    weightViolationCount M =
      (M.spanningCoe.edgeFinset.filter (Sym2.lift
        ⟨fun u v ↦ hammingNorm u ≠ hammingNorm v, fun _ _ ↦ propext ne_comm⟩)).card := by
  rw [weightViolationCount_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.lift_mk, weightViolationIndicator_def]
  by_cases h : hammingNorm u = hammingNorm v <;> simp [h]

/-- Twice the weight-violation count of a perfect matching `M` equals the number of vertices whose
partner has a different Hamming weight. -/
theorem two_mul_weightViolationCount_eq_card {n : ℕ}
    {M : Subgraph (⊤ : SimpleGraph (CubeVertex n))} (hM : M.IsPerfectMatching) :
    2 * weightViolationCount M =
      (Finset.univ.filter fun h : CubeVertex n ↦ hammingNorm h ≠
        hammingNorm (partnerOf hM h)).card := by
  rw [weightViolationCount, two_mul_matchingCost_eq_sum weightViolationIndicator
    weightViolationIndicator_symm hM, Finset.card_filter]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  exact weightViolationIndicator_def h (partnerOf hM h)

/-- On `Hexagram`, `priorityPartner h` changes Hamming weight if and only if `h` is a
palindrome. -/
theorem reversePriorityMatching_weightViolation_iff_isPalindrome (h : Hexagram) :
    hammingNorm h ≠ hammingNorm (priorityPartner h) ↔ IsPalindrome h := by
  by_cases hp : IsPalindrome h
  · rw [priorityPartner_of_isPalindrome hp, hammingNorm_cubeComp]
    have hne : hammingNorm h ≠ 3 := hammingNorm_ne_three_of_isPalindrome hp
    have hle : hammingNorm h ≤ 6 := hammingNorm_cubeVertex_le h
    constructor <;> intro _
    · exact hp
    · omega
  · rw [priorityPartner_of_not_isPalindrome hp, hammingNorm_cubeRev]
    simp [hp]

/-- Exactly `8` hexagrams have their Hamming weight changed by `priorityPartner`. -/
theorem card_vertexWeightViolation_reversePriorityMatching_six :
    (Finset.univ.filter fun h : Hexagram ↦
      hammingNorm h ≠ hammingNorm (priorityPartner h)).card = 8 := by
  have hfilt :
      (Finset.univ.filter fun h : Hexagram ↦ hammingNorm h ≠ hammingNorm (priorityPartner h)) =
      Finset.univ.filter (IsPalindrome (n := 6)) :=
    Finset.filter_congr fun h _ ↦ reversePriorityMatching_weightViolation_iff_isPalindrome h
  rw [hfilt, card_palindrome_hexagram]

/-- `reversePriorityMatching 6 _` fails to preserve Hamming weight on exactly `4` edges. -/
theorem weightViolationCount_reversePriorityMatching_six :
    weightViolationCount (reversePriorityMatching 6 (by omega)) = 4 := by
  have h2 := two_mul_weightViolationCount_eq_card
    (reversePriorityMatching_isPerfectMatching 6 (by omega))
  simp only [partnerOf_reversePriorityMatching] at h2
  rw [card_vertexWeightViolation_reversePriorityMatching_six] at h2
  omega

/-- `kingWenMatching` fails to preserve Hamming weight on exactly `4` edges. -/
theorem weightViolationCount_kingWenMatching :
    weightViolationCount kingWenMatching = 4 := by
  rw [kingWenMatching_eq_reversePriorityMatching, weightViolationCount_reversePriorityMatching_six]

/-- In any orbit perfect matching `M` on `Hexagram`, every palindrome `h` must be paired with
`cubeComp h`, and therefore fails Hamming-weight preservation. -/
theorem partnerOf_eq_cubeComp_of_isPalindrome_of_isOrbitMatching
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching)
    (hOrb : IsOrbitMatching M) {h : Hexagram} (hp : IsPalindrome h) :
    partnerOf hM h = cubeComp h ∧ hammingNorm h ≠ hammingNorm (partnerOf hM h) := by
  have horb := (isOrbitMatching_def M).mp hOrb h (partnerOf hM h) (partnerOf_spec hM h)
  rw [kleinOrbit_eq_insert] at horb
  have hne : partnerOf hM h ≠ h := partnerOf_ne_self hM h
  have hrev : cubeRev h = h := (isPalindrome_def h).mp hp
  have hcr : cubeCompRev h = cubeComp h := (cubeCompRev_eq_cubeComp_iff h).mpr hrev
  have hpartner : partnerOf hM h = cubeComp h := by
    rcases horb with heq | heq | heq | heq
    · exact absurd heq hne
    · exact heq
    · exact absurd (heq.trans hrev) hne
    · exact heq.trans hcr
  refine ⟨hpartner, ?_⟩
  rw [hpartner, hammingNorm_cubeComp]
  have hne3 : hammingNorm h ≠ 3 := hammingNorm_ne_three_of_isPalindrome hp
  have hle : hammingNorm h ≤ 6 := hammingNorm_cubeVertex_le h
  omega

/-- Every orbit perfect matching on `Hexagram` has at least `8` vertices whose partner changes
Hamming weight. -/
theorem card_vertexWeightViolation_ge_eight_of_isOrbitMatching
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching)
    (hOrb : IsOrbitMatching M) :
    8 ≤ (Finset.univ.filter fun h : Hexagram ↦
      hammingNorm h ≠ hammingNorm (partnerOf hM h)).card := by
  have hsub :
      Finset.univ.filter (IsPalindrome (n := 6)) ⊆
      Finset.univ.filter fun h : Hexagram ↦ hammingNorm h ≠ hammingNorm (partnerOf hM h) := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact (partnerOf_eq_cubeComp_of_isPalindrome_of_isOrbitMatching hM hOrb hh).2
  have hle := Finset.card_le_card hsub
  rwa [card_palindrome_hexagram] at hle

/-- Every orbit perfect matching on `Hexagram` violates Hamming-weight preservation on at least `4`
edges. -/
theorem weightViolationCount_ge_four_of_isOrbitMatching
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching)
    (hOrb : IsOrbitMatching M) :
    4 ≤ weightViolationCount M := by
  have h2 : 2 * weightViolationCount M =
      (Finset.univ.filter fun h : Hexagram ↦ hammingNorm h ≠ hammingNorm (partnerOf hM h)).card :=
    two_mul_weightViolationCount_eq_card hM
  have h8 := card_vertexWeightViolation_ge_eight_of_isOrbitMatching hM hOrb
  rw [← h2] at h8
  omega

/-! ### Lexicographic Optimality (Theorem 4.8) -/

/-- Lexicographic order on hexagram matchings comparing
`(weightViolationCount M, matchingCost ... M)` with `≤`. -/
@[expose] def LexWeightCostLe (M₁ M₂ : Subgraph (⊤ : SimpleGraph Hexagram)) : Prop :=
  weightViolationCount M₁ < weightViolationCount M₂ ∨
  (weightViolationCount M₁ = weightViolationCount M₂ ∧
    matchingCost hammingDist hammingDist_comm M₁ ≤ matchingCost hammingDist hammingDist_comm M₂)

/-- Definitional unfolding of `LexWeightCostLe`. -/
theorem lexWeightCostLe_def (M₁ M₂ : Subgraph (⊤ : SimpleGraph Hexagram)) :
    LexWeightCostLe M₁ M₂ ↔
      weightViolationCount M₁ < weightViolationCount M₂ ∨
      (weightViolationCount M₁ = weightViolationCount M₂ ∧
        matchingCost hammingDist hammingDist_comm M₁ ≤
          matchingCost hammingDist hammingDist_comm M₂) :=
  Iff.rfl

/-- Strict lexicographic order on hexagram matchings comparing
`(weightViolationCount M, matchingCost ... M)` with `<`. -/
@[expose] def LexWeightCostLt (M₁ M₂ : Subgraph (⊤ : SimpleGraph Hexagram)) : Prop :=
  weightViolationCount M₁ < weightViolationCount M₂ ∨
  (weightViolationCount M₁ = weightViolationCount M₂ ∧
    matchingCost hammingDist hammingDist_comm M₁ < matchingCost hammingDist hammingDist_comm M₂)

/-- Definitional unfolding of `LexWeightCostLt`. -/
theorem lexWeightCostLt_def (M₁ M₂ : Subgraph (⊤ : SimpleGraph Hexagram)) :
    LexWeightCostLt M₁ M₂ ↔
      weightViolationCount M₁ < weightViolationCount M₂ ∨
      (weightViolationCount M₁ = weightViolationCount M₂ ∧
        matchingCost hammingDist hammingDist_comm M₁ <
          matchingCost hammingDist hammingDist_comm M₂) :=
  Iff.rfl

private lemma vertexWeightViolation_iff_isPalindrome_of_count_eq_four
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching)
    (hOrb : IsOrbitMatching M) (hw : weightViolationCount M = 4) (h : Hexagram) :
    hammingNorm h ≠ hammingNorm (partnerOf hM h) ↔ IsPalindrome h := by
  have h2 : 2 * weightViolationCount M =
      (Finset.univ.filter fun x : Hexagram ↦
        hammingNorm x ≠ hammingNorm (partnerOf hM x)).card :=
    two_mul_weightViolationCount_eq_card hM
  have hcard8 :
      (Finset.univ.filter fun x : Hexagram ↦
        hammingNorm x ≠ hammingNorm (partnerOf hM x)).card = 8 := by
    omega
  have hsub :
      Finset.univ.filter (IsPalindrome (n := 6)) ⊆
      Finset.univ.filter fun x : Hexagram ↦ hammingNorm x ≠ hammingNorm (partnerOf hM x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (partnerOf_eq_cubeComp_of_isPalindrome_of_isOrbitMatching hM hOrb hx).2
  have heq :
      Finset.univ.filter (IsPalindrome (n := 6)) =
      Finset.univ.filter fun x : Hexagram ↦ hammingNorm x ≠ hammingNorm (partnerOf hM x) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_palindrome_hexagram, hcard8])
  have hmem := Finset.ext_iff.mp heq h
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem.symm

private lemma hammingDist_priorityPartner_le_partnerOf_of_count_eq_four
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching)
    (hOrb : IsOrbitMatching M) (hw : weightViolationCount M = 4) (h : Hexagram) :
    hammingDist h (priorityPartner h) ≤ hammingDist h (partnerOf hM h) ∧
    (partnerOf hM h ≠ priorityPartner h →
      hammingDist h (priorityPartner h) < hammingDist h (partnerOf hM h)) := by
  have horb := (isOrbitMatching_def M).mp hOrb h (partnerOf hM h) (partnerOf_spec hM h)
  have hne : partnerOf hM h ≠ h := partnerOf_ne_self hM h
  by_cases hp : IsPalindrome h
  · have hpc := (partnerOf_eq_cubeComp_of_isPalindrome_of_isOrbitMatching hM hOrb hp).1
    rw [priorityPartner_of_isPalindrome hp, hpc]
    exact ⟨le_rfl, fun hc ↦ absurd rfl hc⟩
  · have hpres : hammingNorm h = hammingNorm (partnerOf hM h) := by
      by_contra hneq
      exact hp ((vertexWeightViolation_iff_isPalindrome_of_count_eq_four hM hOrb hw h).mp hneq)
    rw [priorityPartner_of_not_isPalindrome hp]
    by_cases ha : IsAntiSymmetric h
    · have hrev_comp : cubeRev h = cubeComp h :=
        (isAntiSymmetric_iff_cubeRev_eq_cubeComp h).mp ha
      have hcr : cubeCompRev h = h := (cubeCompRev_eq_self_iff h).mpr hrev_comp
      rw [kleinOrbit_eq_insert] at horb
      have hpartner : partnerOf hM h = cubeRev h := by
        rcases horb with heq | heq | heq | heq
        · exact absurd heq hne
        · exact heq.trans hrev_comp.symm
        · exact heq
        · exact absurd (heq.trans hcr) hne
      rw [hpartner]
      exact ⟨le_rfl, fun hc ↦ absurd rfl hc⟩
    · by_cases hw3 : hammingNorm h = 3
      · have hdist2 : hammingDist h (cubeRev h) = 2 :=
          hammingDist_cubeRev_eq_two_of_generic_hammingNorm_three hp ha hw3
        have hcr4 : hammingDist h (cubeCompRev h) = 4 :=
          hammingDist_cubeCompRev_eq_of_dist_cubeRev.2 hdist2
        rw [kleinOrbit_eq_insert] at horb
        rcases horb with heq | heq | heq | heq
        · exact absurd heq hne
        · rw [heq, hdist2, hammingDist_cubeComp]
          exact ⟨by omega, fun _ ↦ by omega⟩
        · rw [heq]
          exact ⟨le_rfl, fun hc ↦ absurd rfl hc⟩
        · rw [heq, hdist2, hcr4]
          exact ⟨by omega, fun _ ↦ by omega⟩
      · have hnc : hammingNorm (cubeComp h) ≠ hammingNorm h := by
          rw [ne_eq, hammingNorm_cubeComp_eq_iff]
          omega
        have hncr : hammingNorm (cubeCompRev h) ≠ hammingNorm h := by
          rw [ne_eq, hammingNorm_cubeCompRev_eq_iff]
          omega
        rw [kleinOrbit_eq_insert] at horb
        have hpartner : partnerOf hM h = cubeRev h := by
          rcases horb with heq | heq | heq | heq
          · exact absurd heq hne
          · rw [heq] at hpres
            exact absurd hpres.symm hnc
          · exact heq
          · rw [heq] at hpres
            exact absurd hpres.symm hncr
        rw [hpartner]
        exact ⟨le_rfl, fun hc ↦ absurd rfl hc⟩

/-- Among all Klein-orbit perfect matchings on `Hexagram`, `reversePriorityMatching 6 _` is
lexicographically minimal for `(weightViolationCount, matchingCost)`. -/
theorem reversePriorityMatching_six_lex_le
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching)
    (hOrb : IsOrbitMatching M) :
    LexWeightCostLe (reversePriorityMatching 6 (by omega)) M := by
  rw [lexWeightCostLe_def, weightViolationCount_reversePriorityMatching_six]
  have hge := weightViolationCount_ge_four_of_isOrbitMatching hM hOrb
  rcases Nat.lt_or_eq_of_le hge with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2)
    have hrp := two_mul_matchingCost_eq_sum hammingDist hammingDist_comm
      (reversePriorityMatching_isPerfectMatching 6 (by omega))
    have hm := two_mul_matchingCost_eq_sum hammingDist hammingDist_comm hM
    simp only [partnerOf_reversePriorityMatching] at hrp
    rw [hrp, hm]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    exact (hammingDist_priorityPartner_le_partnerOf_of_count_eq_four hM hOrb heq.symm h).1

/-- Among all Klein-orbit perfect matchings on `Hexagram`, `reversePriorityMatching 6 _` is the
unique lexicographic minimizer for `(weightViolationCount, matchingCost)`. -/
theorem reversePriorityMatching_six_unique_lex_optimal
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching)
    (hOrb : IsOrbitMatching M)
    (hLex : LexWeightCostLe M (reversePriorityMatching 6 (by omega))) :
    M = reversePriorityMatching 6 (by omega) := by
  rw [lexWeightCostLe_def, weightViolationCount_reversePriorityMatching_six] at hLex
  have hge := weightViolationCount_ge_four_of_isOrbitMatching hM hOrb
  rcases hLex with hlt | ⟨hw, hcost⟩
  · omega
  · have h_pt : ∀ h ∈ (Finset.univ : Finset Hexagram),
        hammingDist h (priorityPartner h) ≤ hammingDist h (partnerOf hM h) :=
      fun h _ ↦ (hammingDist_priorityPartner_le_partnerOf_of_count_eq_four hM hOrb hw h).1
    have h_sum_le :
        (∑ h : Hexagram, hammingDist h (partnerOf hM h)) ≤
        ∑ h : Hexagram, hammingDist h (priorityPartner h) := by
      have hrp := two_mul_matchingCost_eq_sum hammingDist hammingDist_comm
        (reversePriorityMatching_isPerfectMatching 6 (by omega))
      have hm := two_mul_matchingCost_eq_sum hammingDist hammingDist_comm hM
      simp only [partnerOf_reversePriorityMatching] at hrp
      rw [← hrp, ← hm]
      exact Nat.mul_le_mul_left 2 hcost
    have h_sum_eq :
        (∑ h : Hexagram, hammingDist h (priorityPartner h)) =
        ∑ h : Hexagram, hammingDist h (partnerOf hM h) :=
      le_antisymm (Finset.sum_le_sum h_pt) h_sum_le
    have h_pt_eq : ∀ h : Hexagram,
        hammingDist h (priorityPartner h) = hammingDist h (partnerOf hM h) :=
      fun h ↦ (Finset.sum_eq_sum_iff_of_le h_pt).mp h_sum_eq h (Finset.mem_univ h)
    refine eq_of_partnerOf_eq hM (reversePriorityMatching_isPerfectMatching 6 (by omega)) fun h ↦ ?_
    rw [partnerOf_reversePriorityMatching]
    by_contra hne
    have hlt' := (hammingDist_priorityPartner_le_partnerOf_of_count_eq_four hM hOrb hw h).2 hne
    have heq' := h_pt_eq h
    omega

/-- Among all Klein-orbit perfect matchings on `Hexagram` distinct from
`reversePriorityMatching 6 _`, `reversePriorityMatching 6 _` is strictly better in the
lexicographic order `LexWeightCostLt`. -/
theorem reversePriorityMatching_six_lex_lt_of_ne
    {M : Subgraph (⊤ : SimpleGraph Hexagram)} (hM : M.IsPerfectMatching)
    (hOrb : IsOrbitMatching M) (hne : M ≠ reversePriorityMatching 6 (by omega)) :
    LexWeightCostLt (reversePriorityMatching 6 (by omega)) M := by
  have hge := weightViolationCount_ge_four_of_isOrbitMatching hM hOrb
  rw [lexWeightCostLt_def, weightViolationCount_reversePriorityMatching_six]
  rcases Nat.lt_or_eq_of_le hge with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    rcases reversePriorityMatching_six_lex_le hM hOrb with hlt' | ⟨_, hle⟩
    · rw [weightViolationCount_reversePriorityMatching_six] at hlt'
      omega
    · refine lt_of_le_of_ne hle fun hcost_eq ↦ hne ?_
      refine reversePriorityMatching_six_unique_lex_optimal hM hOrb ?_
      rw [lexWeightCostLe_def, weightViolationCount_reversePriorityMatching_six]
      exact Or.inr ⟨heq.symm, hcost_eq.symm.le⟩

/-- There exists a unique `kleinPermSubgroup 6`-equivariant Klein-orbit perfect matching on
`Hexagram` minimizing `(weightViolationCount, matchingCost)` lexicographically; it is
`reversePriorityMatching 6 _`. -/
theorem reversePriorityMatching_six_existsUnique_lex_optimal :
    ∃! M : Subgraph (⊤ : SimpleGraph Hexagram),
      M.IsPerfectMatching ∧ IsEquivariantMatching (kleinPermSubgroup 6) M ∧
      IsOrbitMatching M ∧
      ∀ M' : Subgraph (⊤ : SimpleGraph Hexagram),
        M'.IsPerfectMatching → IsEquivariantMatching (kleinPermSubgroup 6) M' →
        IsOrbitMatching M' → LexWeightCostLe M M' := by
  refine ⟨reversePriorityMatching 6 (by omega),
    ⟨reversePriorityMatching_isPerfectMatching 6 (by omega),
      isEquivariantMatching_reversePriorityMatching 6 (by omega),
      isOrbitMatching_reversePriorityMatching 6 (by omega),
      fun M' hM' _ hOrb' ↦ reversePriorityMatching_six_lex_le hM' hOrb'⟩, ?_⟩
  rintro M ⟨hM, _, hOrb, hMin⟩
  exact reversePriorityMatching_six_unique_lex_optimal hM hOrb
    (hMin (reversePriorityMatching 6 (by omega))
      (reversePriorityMatching_isPerfectMatching 6 (by omega))
      (isEquivariantMatching_reversePriorityMatching 6 (by omega))
      (isOrbitMatching_reversePriorityMatching 6 (by omega)))

/-- `kingWenMatching` is the unique `kleinPermSubgroup 6`-equivariant Klein-orbit perfect matching
on `Hexagram` minimizing `(weightViolationCount, matchingCost)` lexicographically. -/
theorem kingWenMatching_is_unique_lex_optimal :
    kingWenMatching.IsPerfectMatching ∧
    IsEquivariantMatching (kleinPermSubgroup 6) kingWenMatching ∧
    IsOrbitMatching kingWenMatching ∧
    (∀ M : Subgraph (⊤ : SimpleGraph Hexagram),
      M.IsPerfectMatching → IsOrbitMatching M → LexWeightCostLe kingWenMatching M) ∧
    (∀ M : Subgraph (⊤ : SimpleGraph Hexagram),
      M.IsPerfectMatching → IsOrbitMatching M →
      LexWeightCostLe M kingWenMatching → M = kingWenMatching) := by
  rw [kingWenMatching_eq_reversePriorityMatching]
  exact ⟨reversePriorityMatching_isPerfectMatching 6 (by omega),
    isEquivariantMatching_reversePriorityMatching 6 (by omega),
    isOrbitMatching_reversePriorityMatching 6 (by omega),
    fun _ hM hOrb ↦ reversePriorityMatching_six_lex_le hM hOrb,
    fun _ hM hOrb hLex ↦ reversePriorityMatching_six_unique_lex_optimal hM hOrb hLex⟩

end Papers.arxiv_2601_07175
