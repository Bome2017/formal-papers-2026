

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Hatem, Sara Mohamed, Isabel Müller,
   Daoud Siniora, "Cofinality of Regular Tournaments", arXiv:2605.04846,
   https://arxiv.org/abs/2605.04846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04846.Preliminaries

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Complement Score Sequences and the Griggs--Reid Induction

Formalization of Section 4 (Part 2) of Omar Hatem, Sara Mohamed, Isabel Müller, and Daoud Siniora,
*Cofinality of Regular Tournaments* (`arXiv:2605.04846`), proving that the complement score
sequence `r i = n - s i` of every finite tournament satisfies both the Griggs--Reid condition
and the Gale--Ryser criterion:

1. **Complement scores and realizability criteria**: `Digraph.complementScore`,
   `Digraph.SatisfiesGaleRyserCriterion`, `Digraph.SatisfiesComplementLandau`,
   `Digraph.SatisfiesGriggsReidCondition`, the binomial bound `Digraph.choose_two_le_mul`, and the
   implication `Digraph.satisfiesGaleRyserCriterion_of_satisfiesGriggsReidCondition`.
2. **Tournament score sequences and complement Landau condition**: `Digraph.IsTournamentScoreSeq`,
   `Digraph.isTournamentScoreSeq_scoreSeq`, the Landau equivalence
   `Digraph.isTournamentScoreSeq_iff_landau`, degree bounds
   `Digraph.IsTournamentScoreSeq.le_sub_one`, and `(\star)` for tournament complement scores
   (`Digraph.IsTournamentScoreSeq.satisfiesComplementLandau`).
3. **Griggs--Reid induction step and termination order**: `Digraph.griggsReidRepeatIdx`,
   `Digraph.griggsReidMultiplicity`, `Digraph.griggsReidNext`, invariants at the smallest repeat
   index (`Digraph.exists_repeat_of_isTournamentScoreSeq_ne`), unconditional score-sequence
   preservation (`Digraph.isTournamentScoreSeq_griggsReidNext`), colexicographic order
   (`Digraph.ScoreLexLt`, `Digraph.scoreLexLt_griggsReidNext`, `Digraph.scoreLexLt_transitive`,
   `Digraph.scoreLexLt_val_of_isTournamentScoreSeq_ne`), and quadratic termination bounds
   (`Digraph.sum_sq_lt_sum_sq_griggsReidNext`, `Digraph.sum_sq_le_choose_two_sq`).
4. **Main theorem and Gale--Ryser corollary**: transitive base case
   (`Digraph.transitiveScoreSeq_satisfiesGriggsReidCondition`), strict inequality at the repeat
   index (`Digraph.strict_griggsReidCondition_at_repeat`), equivalence across one induction step
   (`Digraph.satisfiesGriggsReidCondition_iff_griggsReidNext`), universal satisfaction of
   `(\ddagger)` (`Digraph.isTournamentScoreSeq_satisfiesGriggsReidCondition`,
   `Digraph.IsTournament.scoreSeq_satisfiesGriggsReidCondition`), and the Gale--Ryser criterion
   `(\dagger)` (`Digraph.IsTournament.scoreSeq_satisfiesGaleRyserCriterion`).
5. **Concrete witnesses**: explicit verification on `![1, 1, 1]`, `![1, 1, 2, 2]`, and negative
   counterexamples separating the predicates.

## Main declarations

- `Digraph.complementScore`, `Digraph.complementScore_le`, `Digraph.antitone_complementScore`
- `Digraph.SatisfiesGaleRyserCriterion`, `Digraph.SatisfiesComplementLandau`,
  `Digraph.SatisfiesGriggsReidCondition`, `Digraph.choose_two_le_mul`,
  `Digraph.satisfiesGaleRyserCriterion_of_satisfiesGriggsReidCondition`
- `Digraph.IsTournamentScoreSeq`, `Digraph.isTournamentScoreSeq_scoreSeq`,
  `Digraph.isTournamentScoreSeq_iff_landau`, `Digraph.IsTournamentScoreSeq.le_sub_one`,
  `Digraph.IsTournamentScoreSeq.satisfiesComplementLandau`
- `Digraph.griggsReidRepeatIdx`, `Digraph.griggsReidMultiplicity`, `Digraph.griggsReidNext`,
  `Digraph.exists_repeat_of_isTournamentScoreSeq_ne`, `Digraph.isTournamentScoreSeq_griggsReidNext`
- `Digraph.ScoreLexLt`, `Digraph.scoreLexLt_griggsReidNext`, `Digraph.scoreLexLt_transitive`,
  `Digraph.scoreLexLt_val_of_isTournamentScoreSeq_ne`,
  `Digraph.sum_sq_lt_sum_sq_griggsReidNext`, `Digraph.sum_sq_le_choose_two_sq`
- `Digraph.transitiveScoreSeq_satisfiesGriggsReidCondition`,
  `Digraph.strict_griggsReidCondition_at_repeat`,
  `Digraph.satisfiesGriggsReidCondition_iff_griggsReidNext`,
  `Digraph.isTournamentScoreSeq_satisfiesGriggsReidCondition`,
  `Digraph.IsTournament.scoreSeq_satisfiesGriggsReidCondition`,
  `Digraph.IsTournament.scoreSeq_satisfiesGaleRyserCriterion`
- `Digraph.griggsReidNext_fin3_regular`, `Digraph.griggsReidNext_fin4_nontransitive`,
  `Digraph.not_isTournamentScoreSeq_fin3_bad`, `Digraph.not_satisfiesGaleRyserCriterion_fin3_bad`,
  `Digraph.cycTournamentFinThree_scoreSeq_galeRyser`

## Source correspondence

- `arxiv.tex` (`arXiv:2605.04846`), Section 4:
  - Complement score sequence `r_i = n - s_i`: `Digraph.complementScore`,
    `Digraph.antitone_complementScore`.
  - `\label{GaleRyserCriterion}` (`(\dagger)`): `Digraph.SatisfiesGaleRyserCriterion`.
  - `\label{landau}` (`(\star)`): `Digraph.SatisfiesComplementLandau`,
    `Digraph.IsTournamentScoreSeq.satisfiesComplementLandau`.
  - `\label{easier-condition}` (`(\ddagger)`): `Digraph.SatisfiesGriggsReidCondition`,
    `Digraph.satisfiesGaleRyserCriterion_of_satisfiesGriggsReidCondition`.
  - `\label{defi:Griggs-ReidInduction}`: `Digraph.griggsReidRepeatIdx`,
    `Digraph.griggsReidMultiplicity`, `Digraph.griggsReidNext`,
    `Digraph.exists_repeat_of_isTournamentScoreSeq_ne`,
    `Digraph.isTournamentScoreSeq_griggsReidNext`.
  - Main theorem, transitive base case, Claim (A), Claim (B), and colexicographic induction:
    `Digraph.transitiveScoreSeq_satisfiesGriggsReidCondition`,
    `Digraph.strict_griggsReidCondition_at_repeat`,
    `Digraph.satisfiesGriggsReidCondition_iff_griggsReidNext`,
    `Digraph.ScoreLexLt`, `Digraph.scoreLexLt_griggsReidNext`,
    `Digraph.isTournamentScoreSeq_satisfiesGriggsReidCondition`,
    `Digraph.IsTournament.scoreSeq_satisfiesGriggsReidCondition`,
    `Digraph.IsTournament.scoreSeq_satisfiesGaleRyserCriterion`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### 1. Complement Scores and Matrix-Realizability Criteria -/

section ComplementAndCriteria

/-- The complement score `n - s i` associated to a sequence `s : Fin n → ℕ`. -/
def complementScore {n : ℕ} (s : Fin n → ℕ) (i : Fin n) : ℕ :=
  n - s i

/-- Definitional unfolding of `Digraph.complementScore`. -/
lemma complementScore_def {n : ℕ} (s : Fin n → ℕ) :
    complementScore s = fun i ↦ n - s i := rfl

/-- Evaluation of `Digraph.complementScore` at an index `i`. -/
@[simp, grind =] theorem complementScore_apply {n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    complementScore s i = n - s i := rfl

/-- If `s` is nondecreasing, then `complementScore s` is nonincreasing (`Antitone`). -/
theorem antitone_complementScore {n : ℕ} {s : Fin n → ℕ} (hs : Monotone s) :
    Antitone (complementScore s) :=
  fun _ _ hij ↦ Nat.sub_le_sub_left (hs hij) n

/-- The Gale--Ryser realizability criterion `(\dagger)` for a sequence `r : Fin n → ℕ`: every
`k`-prefix sum is at most `∑ i, min (r i) k` for `1 ≤ k ≤ n`. -/
def SatisfiesGaleRyserCriterion {n : ℕ} (r : Fin n → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i : Fin n with i.1 < k, r i ≤ ∑ i : Fin n, min (r i) k

/-- Definitional unfolding of `Digraph.SatisfiesGaleRyserCriterion`. -/
lemma satisfiesGaleRyserCriterion_def {n : ℕ} (r : Fin n → ℕ) :
    SatisfiesGaleRyserCriterion r =
      (∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i : Fin n with i.1 < k, r i ≤ ∑ i : Fin n, min (r i) k) :=
  rfl

/-- Characterization of `Digraph.SatisfiesGaleRyserCriterion`. -/
@[grind =] theorem satisfiesGaleRyserCriterion_iff {n : ℕ} {r : Fin n → ℕ} :
    SatisfiesGaleRyserCriterion r ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i : Fin n with i.1 < k, r i ≤ ∑ i : Fin n, min (r i) k :=
  .rfl

/-- The complement Landau upper bound `(\star)` for a sequence `r : Fin n → ℕ`: every `k`-prefix
sum is at most `n * k - k.choose 2` for `1 ≤ k ≤ n`. -/
def SatisfiesComplementLandau {n : ℕ} (r : Fin n → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i : Fin n with i.1 < k, r i ≤ n * k - k.choose 2

/-- Definitional unfolding of `Digraph.SatisfiesComplementLandau`. -/
lemma satisfiesComplementLandau_def {n : ℕ} (r : Fin n → ℕ) :
    SatisfiesComplementLandau r =
      (∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i : Fin n with i.1 < k, r i ≤ n * k - k.choose 2) :=
  rfl

/-- Characterization of `Digraph.SatisfiesComplementLandau`. -/
@[grind =] theorem satisfiesComplementLandau_iff {n : ℕ} {r : Fin n → ℕ} :
    SatisfiesComplementLandau r ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i : Fin n with i.1 < k, r i ≤ n * k - k.choose 2 :=
  .rfl

/-- The Griggs--Reid condition `(\ddagger)` for a sequence `r : Fin n → ℕ`: for all `1 ≤ k ≤ n`,
`n * k - k.choose 2 ≤ ∑ i, min (r i) k`. -/
def SatisfiesGriggsReidCondition {n : ℕ} (r : Fin n → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → n * k - k.choose 2 ≤ ∑ i : Fin n, min (r i) k

/-- Definitional unfolding of `Digraph.SatisfiesGriggsReidCondition`. -/
lemma satisfiesGriggsReidCondition_def {n : ℕ} (r : Fin n → ℕ) :
    SatisfiesGriggsReidCondition r =
      (∀ k : ℕ, 1 ≤ k → k ≤ n → n * k - k.choose 2 ≤ ∑ i : Fin n, min (r i) k) :=
  rfl

/-- Characterization of `Digraph.SatisfiesGriggsReidCondition`. -/
@[grind =] theorem satisfiesGriggsReidCondition_iff {n : ℕ} {r : Fin n → ℕ} :
    SatisfiesGriggsReidCondition r ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → n * k - k.choose 2 ≤ ∑ i : Fin n, min (r i) k :=
  .rfl

/-- When `k ≤ n`, `k.choose 2 ≤ n * k`, guarding the truncated natural subtraction in
`n * k - k.choose 2`. -/
theorem choose_two_le_mul {n k : ℕ} (hk : k ≤ n) : k.choose 2 ≤ n * k := by
  have hk2 : k.choose 2 ≤ k * k := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
  exact hk2.trans (Nat.mul_le_mul_right k hk)

/-- Combining the complement Landau condition `(\star)` and the Griggs--Reid condition `(\ddagger)`
yields the Gale--Ryser criterion `(\dagger)`. -/
theorem satisfiesGaleRyserCriterion_of_satisfiesGriggsReidCondition {n : ℕ} {r : Fin n → ℕ}
    (hlandau : SatisfiesComplementLandau r) (hgr : SatisfiesGriggsReidCondition r) :
    SatisfiesGaleRyserCriterion r :=
  fun k hk1 hkn ↦ (hlandau k hk1 hkn).trans (hgr k hk1 hkn)

end ComplementAndCriteria

/-! ### 2. Tournament Score Sequences and Complement Landau Condition -/

section ScoreSequences

private lemma card_filter_lt_val {n k : ℕ} (hk : k ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.1 < k) = k := by
  refine (Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_).trans (Finset.card_range k)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    exact mem_range.mpr hi
  · exact fun _ _ _ _ h ↦ Fin.ext h
  · intro m hm
    exact ⟨⟨m, (mem_range.mp hm).trans_le hk⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩

private lemma sum_filter_lt_succ {n k : ℕ} (hk : k < n) (f : Fin n → ℕ) :
    ∑ i : Fin n with i.1 < k + 1, f i = f ⟨k, hk⟩ + ∑ i : Fin n with i.1 < k, f i := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < k) := by
    ext ⟨j, hj⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hk_not : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter fun i : Fin n ↦ i.1 < k := by simp
  rw [hfilt, Finset.sum_insert hk_not]

private lemma sum_erase_two {n : ℕ} {u v : Fin n} (huv : u ≠ v) (f : Fin n → ℕ) :
    ∑ i : Fin n, f i = f u + f v + ∑ i ∈ (Finset.univ.erase u).erase v, f i := by
  have hv : v ∈ (Finset.univ : Finset (Fin n)).erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
  rw [← Finset.add_sum_erase Finset.univ f (mem_univ u),
    ← Finset.add_sum_erase (Finset.univ.erase u) f hv]
  omega

/-- A sequence `s : Fin n → ℕ` is a tournament score sequence if it is nondecreasing and equals
the outdegree function of some tournament on `Fin n`. -/
def IsTournamentScoreSeq {n : ℕ} (s : Fin n → ℕ) : Prop :=
  Monotone s ∧ ∃ D : Digraph (Fin n), D.IsTournament ∧ ∀ i : Fin n, D.outDegree i = s i

/-- Definitional unfolding of `Digraph.IsTournamentScoreSeq`. -/
lemma isTournamentScoreSeq_def {n : ℕ} (s : Fin n → ℕ) :
    IsTournamentScoreSeq s =
      (Monotone s ∧ ∃ D : Digraph (Fin n), D.IsTournament ∧ ∀ i : Fin n, D.outDegree i = s i) :=
  rfl

/-- Characterization of `Digraph.IsTournamentScoreSeq`. -/
@[grind =] theorem isTournamentScoreSeq_iff {n : ℕ} {s : Fin n → ℕ} :
    IsTournamentScoreSeq s ↔
      Monotone s ∧ ∃ D : Digraph (Fin n), D.IsTournament ∧ ∀ i : Fin n, D.outDegree i = s i :=
  .rfl

/-- Every tournament score sequence is nondecreasing (`Monotone`). -/
theorem IsTournamentScoreSeq.monotone {n : ℕ} {s : Fin n → ℕ} (hs : IsTournamentScoreSeq s) :
    Monotone s :=
  hs.1

/-- The score sequence `D.scoreSeq` of any finite tournament `D` satisfies
`Digraph.IsTournamentScoreSeq`. -/
theorem isTournamentScoreSeq_scoreSeq {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) : IsTournamentScoreSeq D.scoreSeq := by
  refine ⟨D.scoreSeq_monotone, ?_⟩
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_incSort (D.outDegree ∘ (Fintype.equivFin V).symm)
  let e : Fin (Fintype.card V) ≃ V := σ.trans (Fintype.equivFin V).symm
  let D' : Digraph (Fin (Fintype.card V)) := { Adj := fun i j ↦ D.Adj (e i) (e j) }
  let φ : D'.Iso D := { toEquiv := e, map_rel_iff' := .rfl }
  refine ⟨D', φ.isTournament_iff.mpr hD, fun i ↦ ?_⟩
  rw [← φ.outDegree_eq i]
  change ((D.outDegree ∘ (Fintype.equivFin V).symm) ∘ σ) i = D.scoreSeq i
  rw [← hσ, ← D.scoreSeq_def]

/-- Landau's characterization of tournament score sequences: `s : Fin n → ℕ` is a tournament
score sequence if and only if `s` is nondecreasing, sums to `n.choose 2`, and every `k`-prefix
sum (`k ≤ n`) is at least `k.choose 2`. -/
theorem isTournamentScoreSeq_iff_landau {n : ℕ} {s : Fin n → ℕ} :
    IsTournamentScoreSeq s ↔
      Monotone s ∧ ∑ i : Fin n, s i = n.choose 2 ∧
        ∀ k : ℕ, k ≤ n → k.choose 2 ≤ ∑ i : Fin n with i.1 < k, s i := by
  refine ⟨fun ⟨hmono, hex⟩ ↦ ⟨hmono, ?_⟩, fun ⟨hmono, hlandau⟩ ↦ ?_⟩
  · exact (exists_isTournament_fin_outDegree_eq_iff_of_monotone hmono).mp hex
  · exact ⟨hmono, (exists_isTournament_fin_outDegree_eq_iff_of_monotone hmono).mpr hlandau⟩

/-- Every entry of a tournament score sequence on `Fin n` is at most `n - 1`. -/
theorem IsTournamentScoreSeq.le_sub_one {n : ℕ} {s : Fin n → ℕ} (hs : IsTournamentScoreSeq s)
    (i : Fin n) : s i ≤ n - 1 := by
  obtain ⟨D, hD, hout⟩ := hs.2
  have hsum := hD.outDegree_add_inDegree i
  rw [Fintype.card_fin, hout i] at hsum
  omega

/-- Every entry of a tournament score sequence on `Fin n` is strictly less than `n`. -/
theorem IsTournamentScoreSeq.lt_card {n : ℕ} {s : Fin n → ℕ} (hs : IsTournamentScoreSeq s)
    (i : Fin n) : s i < n := by
  have hle := hs.le_sub_one i
  have hpos : 0 < n := Fin.pos i
  omega

/-- Every entry of `complementScore s` for a tournament score sequence `s` is at least `1`. -/
theorem IsTournamentScoreSeq.one_le_complementScore {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (i : Fin n) : 1 ≤ complementScore s i := by
  have hlt := hs.lt_card i
  rw [complementScore_apply]
  omega

/-- Every entry of `complementScore s` is at most `n`. -/
theorem complementScore_le {n : ℕ} (s : Fin n → ℕ) (i : Fin n) : complementScore s i ≤ n :=
  Nat.sub_le n (s i)

/-- The complement score sequence of any tournament score sequence satisfies the complement Landau
condition `(\star)`. -/
theorem IsTournamentScoreSeq.satisfiesComplementLandau {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) : SatisfiesComplementLandau (complementScore s) := by
  intro k hk1 hkn
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  have hcard : #S = k := card_filter_lt_val hkn
  have hadd : ∑ i ∈ S, complementScore s i + ∑ i ∈ S, s i = ∑ _i ∈ S, n := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [complementScore_apply]
    exact Nat.sub_add_cancel (hs.lt_card i).le
  have hconst : ∑ _i ∈ S, n = n * k := by
    rw [Finset.sum_const, smul_eq_mul, hcard, Nat.mul_comm]
  have hlandau : k.choose 2 ≤ ∑ i ∈ S, s i :=
    (isTournamentScoreSeq_iff_landau.mp hs).2.2 k hkn
  rw [hconst] at hadd
  change ∑ i ∈ S, complementScore s i ≤ n * k - k.choose 2
  omega

end ScoreSequences

/-! ### 3. Griggs--Reid Induction Operation and Termination Orders -/

section GriggsReidInduction

/-- The smallest index `t` with `t + 1 < n` and `s t = s (t + 1)`, or `0` if `s` has no
adjacent repetition. -/
def griggsReidRepeatIdx {n : ℕ} (s : Fin n → ℕ) : ℕ :=
  let S : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦
    (if h : t.1 + 1 < n then decide (s t = s ⟨t.1 + 1, h⟩) else false) = true
  if h : S.Nonempty then (S.min' h).1 else 0

/-- Definitional unfolding of `Digraph.griggsReidRepeatIdx`. -/
lemma griggsReidRepeatIdx_def {n : ℕ} (s : Fin n → ℕ) :
    griggsReidRepeatIdx s =
      let S : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦
        (if h : t.1 + 1 < n then decide (s t = s ⟨t.1 + 1, h⟩) else false) = true
      if h : S.Nonempty then (S.min' h).1 else 0 :=
  rfl

/-- The multiplicity of the repeated value `s (griggsReidRepeatIdx s)` in `s`, returning `0` when
`n = 0`. -/
def griggsReidMultiplicity {n : ℕ} (s : Fin n → ℕ) : ℕ :=
  if h : griggsReidRepeatIdx s < n then
    #(Finset.univ.filter fun i : Fin n ↦ s i = s ⟨griggsReidRepeatIdx s, h⟩)
  else 0

/-- Definitional unfolding of `Digraph.griggsReidMultiplicity`. -/
lemma griggsReidMultiplicity_def {n : ℕ} (s : Fin n → ℕ) :
    griggsReidMultiplicity s =
      if h : griggsReidRepeatIdx s < n then
        #(Finset.univ.filter fun i : Fin n ↦ s i = s ⟨griggsReidRepeatIdx s, h⟩)
      else 0 :=
  rfl

/-- One step of the Griggs--Reid induction on `s : Fin n → ℕ`: if `s` repeats at
`t = griggsReidRepeatIdx s` with multiplicity `m = griggsReidMultiplicity s`, decrement `s t` by
`1` and increment `s (t + m - 1)` by `1`, leaving all other entries unchanged. -/
def griggsReidNext {n : ℕ} (s : Fin n → ℕ) (i : Fin n) : ℕ :=
  let t := griggsReidRepeatIdx s
  let m := griggsReidMultiplicity s
  if h : t + 1 < n then
    if s ⟨t, Nat.lt_of_succ_lt h⟩ = s ⟨t + 1, h⟩ then
      if i.1 = t then s i - 1
      else if i.1 = t + m - 1 then s i + 1
      else s i
    else s i
  else s i

/-- Definitional unfolding of `Digraph.griggsReidNext`. -/
lemma griggsReidNext_def {n : ℕ} (s : Fin n → ℕ) :
    griggsReidNext s = fun i ↦
      let t := griggsReidRepeatIdx s
      let m := griggsReidMultiplicity s
      if h : t + 1 < n then
        if s ⟨t, Nat.lt_of_succ_lt h⟩ = s ⟨t + 1, h⟩ then
          if i.1 = t then s i - 1
          else if i.1 = t + m - 1 then s i + 1
          else s i
        else s i
      else s i :=
  rfl

/-- Evaluation of `Digraph.griggsReidNext` at an index `i`. -/
lemma griggsReidNext_apply {n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    griggsReidNext s i =
      let t := griggsReidRepeatIdx s
      let m := griggsReidMultiplicity s
      if h : t + 1 < n then
        if s ⟨t, Nat.lt_of_succ_lt h⟩ = s ⟨t + 1, h⟩ then
          if i.1 = t then s i - 1
          else if i.1 = t + m - 1 then s i + 1
          else s i
        else s i
      else s i :=
  rfl

private lemma mem_repeatFilter_iff {n : ℕ} (s : Fin n → ℕ) (t : Fin n) :
    t ∈ (Finset.univ.filter fun u : Fin n ↦
        (if h : u.1 + 1 < n then decide (s u = s ⟨u.1 + 1, h⟩) else false) = true) ↔
      ∃ h : t.1 + 1 < n, s t = s ⟨t.1 + 1, h⟩ := by
  simp only [mem_filter, mem_univ, true_and]
  split_ifs with h
  · rw [decide_eq_true_eq]
    exact ⟨fun hs ↦ ⟨h, hs⟩, fun ⟨_, hs⟩ ↦ hs⟩
  · simp only [false_iff]
    exact fun ⟨h', _⟩ ↦ h h'

private lemma exists_adj_repeat_of_isTournamentScoreSeq_ne {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1) :
    ∃ t : Fin n, ∃ h : t.1 + 1 < n, s t = s ⟨t.1 + 1, h⟩ := by
  by_contra hno
  push Not at hno
  have hstrict : StrictMono s := by
    intro i j hij
    have hi1 : i.1 + 1 < n := lt_of_le_of_lt hij j.isLt
    have hne_i : s i ≠ s ⟨i.1 + 1, hi1⟩ := hno i hi1
    have hle_i : s i ≤ s ⟨i.1 + 1, hi1⟩ := hs.monotone (Nat.le_succ i.1)
    have hlt_i : s i < s ⟨i.1 + 1, hi1⟩ := lt_of_le_of_ne hle_i hne_i
    exact lt_of_lt_of_le hlt_i (hs.monotone hij)
  have hval_le : ∀ i : Fin n, i.1 ≤ s i := by
    intro i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hlt : s ⟨k, hk'⟩ < s ⟨k + 1, hk⟩ := hstrict (Nat.lt_succ_self k)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)
  have hsum_s : ∑ i : Fin n, s i = n.choose 2 := (isTournamentScoreSeq_iff_landau.mp hs).2.1
  have hsum_id : ∑ i : Fin n, i.1 = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id, Nat.choose_two_right]
  have hsum_eq : ∑ i : Fin n, i.1 = ∑ i : Fin n, s i := hsum_id.trans hsum_s.symm
  have heq : ∀ i : Fin n, i.1 = s i := by
    intro i
    have hdiff : ∑ j ∈ Finset.univ, (s j - j.1) = 0 := by
      have hadd : ∑ j : Fin n, j.1 + ∑ j : Fin n, (s j - j.1) = ∑ j : Fin n, s j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Nat.add_sub_cancel' (hval_le j)
      omega
    have hzero : s i - i.1 = 0 :=
      (Finset.sum_eq_zero_iff.mp hdiff) i (Finset.mem_univ i)
    have hle := hval_le i
    omega
  exact hne (funext fun i ↦ (heq i).symm)

private lemma downward_closed_eq_range (A : Finset ℕ) (hdown : ∀ x ∈ A, ∀ y < x, y ∈ A) :
    A = Finset.range #A := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp)
  rw [Finset.mem_range]
  have hsub : Finset.range (x + 1) ⊆ A := by
    intro y hy
    rw [Finset.mem_range] at hy
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hy) with hlt | rfl
    · exact hdown x hx y hlt
    · exact hx
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  omega

private lemma strict_step_le {n : ℕ} (s : Fin n → ℕ) (t : ℕ) (ht : t < n)
    (hstrict : ∀ i (hi : i < t),
      s ⟨i, hi.trans ht⟩ < s ⟨i + 1, (Nat.lt_of_le_of_lt hi ht)⟩)
    {i j : ℕ} (hij : i ≤ j) (hjt : j ≤ t) :
    s ⟨i, (hij.trans hjt).trans_lt ht⟩ + (j - i) ≤ s ⟨j, hjt.trans_lt ht⟩ := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    simp
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hj_lt : j < t := lt_of_lt_of_le (Nat.lt_succ_self j) hjt
      have hstep := hstrict j hj_lt
      have ih' := ih (Nat.lt_succ_iff.mp hlt) hj_lt.le
      omega

private lemma strict_step_le_fin {n : ℕ} (s : Fin n → ℕ) (u : Fin n)
    (hstrict : ∀ i (hi : i < u.1),
      s ⟨i, hi.trans u.isLt⟩ < s ⟨i + 1, Nat.lt_of_le_of_lt hi u.isLt⟩)
    {i : Fin n} (hiu : i.1 ≤ u.1) :
    s i + (u.1 - i.1) ≤ s u := by
  have h := strict_step_le s u.1 u.isLt hstrict hiu le_rfl
  simpa only [Fin.eta] using h

private lemma repeat_block_bounds {n : ℕ} {s : Fin n → ℕ} (hs : IsTournamentScoreSeq s)
    (ht : griggsReidRepeatIdx s + 1 < n)
    (hseq : s ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht⟩ = s ⟨griggsReidRepeatIdx s + 1, ht⟩)
    (hstrict : ∀ i (hi : i < griggsReidRepeatIdx s),
      s ⟨i, hi.trans (Nat.lt_of_succ_lt ht)⟩ <
        s ⟨i + 1, Nat.lt_of_le_of_lt hi (Nat.lt_of_succ_lt ht)⟩) :
    2 ≤ griggsReidMultiplicity s ∧
      griggsReidRepeatIdx s + griggsReidMultiplicity s ≤ n ∧
      ∀ i : Fin n, s i = s ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht⟩ ↔
        griggsReidRepeatIdx s ≤ i.1 ∧
          i.1 < griggsReidRepeatIdx s + griggsReidMultiplicity s := by
  let u : Fin n := ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht⟩
  have hm_eq : griggsReidMultiplicity s = #(Finset.univ.filter fun i : Fin n ↦ s i = s u) := by
    rw [griggsReidMultiplicity_def]
    split_ifs with h'
    · rfl
    · exact (h' (Nat.lt_of_succ_lt ht)).elim
  let F : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s i = s u
  have hm_ge2 : 2 ≤ griggsReidMultiplicity s := by
    rw [hm_eq]
    have hsub : {u, ⟨griggsReidRepeatIdx s + 1, ht⟩} ⊆ F := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, hseq.symm⟩
    have hne_pair : u ≠ ⟨griggsReidRepeatIdx s + 1, ht⟩ :=
      Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self _))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne_pair] at hcard
    exact hcard
  have hF_ge : ∀ i ∈ F, griggsReidRepeatIdx s ≤ i.1 := by
    intro i hi
    have hsi : s i = s u := (Finset.mem_filter.mp hi).2
    by_contra hlt
    have hlt' : i.1 < griggsReidRepeatIdx s := Nat.lt_of_not_le hlt
    have hle := strict_step_le_fin s u hstrict hlt'.le
    change s i + (griggsReidRepeatIdx s - i.1) ≤ s u at hle
    omega
  let A : Finset ℕ := F.image fun i : Fin n ↦ i.1 - griggsReidRepeatIdx s
  have hA_card : #A = griggsReidMultiplicity s := by
    rw [hm_eq]
    refine Finset.card_image_of_injOn fun i hi j hj hxy ↦ ?_
    have hit := hF_ge i hi
    have hjt := hF_ge j hj
    exact Fin.ext (by omega)
  have hA_down : ∀ x ∈ A, ∀ y < x, y ∈ A := by
    intro x hx y hyx
    obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp hx
    have hj_ge := hF_ge j hjF
    have hty_lt : griggsReidRepeatIdx s + y < j.1 := by omega
    have hty_n : griggsReidRepeatIdx s + y < n := hty_lt.trans j.isLt
    have hj_eq : s j = s u := (Finset.mem_filter.mp hjF).2
    have h1 : s u ≤ s ⟨griggsReidRepeatIdx s + y, hty_n⟩ := hs.monotone (Nat.le_add_right _ _)
    have h2 : s ⟨griggsReidRepeatIdx s + y, hty_n⟩ ≤ s j := hs.monotone (Nat.le_of_lt hty_lt)
    have hmemF : (⟨griggsReidRepeatIdx s + y, hty_n⟩ : Fin n) ∈ F :=
      mem_filter.mpr ⟨mem_univ _, by omega⟩
    exact Finset.mem_image.mpr ⟨_, hmemF, by simp⟩
  have hA_eq : A = Finset.range (griggsReidMultiplicity s) := by
    rw [← hA_card]; exact downward_closed_eq_range A hA_down
  have htm_le : griggsReidRepeatIdx s + griggsReidMultiplicity s ≤ n := by
    have hmemA : griggsReidMultiplicity s - 1 ∈ A := by rw [hA_eq, Finset.mem_range]; omega
    obtain ⟨j, hjF, hjt⟩ := Finset.mem_image.mp hmemA
    have hj_ge := hF_ge j hjF
    have hjn := j.isLt
    omega
  refine ⟨hm_ge2, htm_le, fun i ↦ ⟨fun hsi ↦ ?_, fun ⟨hit, him⟩ ↦ ?_⟩⟩
  · have hiF : i ∈ F := mem_filter.mpr ⟨mem_univ _, hsi⟩
    have hit := hF_ge i hiF
    have hiA : i.1 - griggsReidRepeatIdx s ∈ A := Finset.mem_image_of_mem _ hiF
    rw [hA_eq, Finset.mem_range] at hiA
    exact ⟨hit, by omega⟩
  · have hiA : i.1 - griggsReidRepeatIdx s ∈ A := by rw [hA_eq, Finset.mem_range]; omega
    obtain ⟨j, hjF, hjt⟩ := Finset.mem_image.mp hiA
    have hj_ge := hF_ge j hjF
    rw [← Fin.ext (by omega : j.1 = i.1)]
    exact (Finset.mem_filter.mp hjF).2

private lemma repeat_val_lt_sub_one {n : ℕ} {s : Fin n → ℕ} (hs : IsTournamentScoreSeq s)
    (ht : griggsReidRepeatIdx s + 1 < n) :
    s ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht⟩ < n - 1 := by
  have hle := hs.le_sub_one ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht⟩
  by_contra hnot
  have heq_n1 : s ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht⟩ = n - 1 := by omega
  have hn2 : 2 ≤ n := by omega
  let d := n - 2
  have hnd : n = d + 2 := by omega
  have hd_lt : d < n := by omega
  have hd1_lt : d + 1 < n := by omega
  have htd : griggsReidRepeatIdx s ≤ d := by omega
  have hsd : s ⟨d, hd_lt⟩ = n - 1 := by
    have h1 := hs.monotone (show (⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht⟩ : Fin n) ≤
      ⟨d, hd_lt⟩ from htd)
    have h2 := hs.le_sub_one ⟨d, hd_lt⟩
    omega
  have hsd1 : s ⟨d + 1, hd1_lt⟩ = n - 1 := by
    have h1 := hs.monotone (show (⟨d, hd_lt⟩ : Fin n) ≤ ⟨d + 1, hd1_lt⟩ from Nat.le_succ d)
    have h2 := hs.le_sub_one ⟨d + 1, hd1_lt⟩
    omega
  have hlandau_d := (isTournamentScoreSeq_iff_landau.mp hs).2.2 d (Nat.sub_le n 2)
  have hsum_all : ∑ i : Fin n, s i = n.choose 2 := (isTournamentScoreSeq_iff_landau.mp hs).2.1
  have hsplit : ∑ i : Fin n, s i =
      (∑ i : Fin n with i.1 < d, s i) + s ⟨d, hd_lt⟩ + s ⟨d + 1, hd1_lt⟩ := by
    have hpart1 : Finset.univ =
        insert ⟨d + 1, hd1_lt⟩
          (insert ⟨d, hd_lt⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < d)) := by
      rw [eq_comm, Finset.eq_univ_iff_forall]
      rintro ⟨k, hk⟩
      simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]
      omega
    have hd1_not : (⟨d + 1, hd1_lt⟩ : Fin n) ∉
        insert ⟨d, hd_lt⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < d) := by
      simp [Fin.ext_iff]
    have hd_not : (⟨d, hd_lt⟩ : Fin n) ∉ Finset.univ.filter fun i : Fin n ↦ i.1 < d := by
      simp
    conv_lhs => rw [hpart1, Finset.sum_insert hd1_not, Finset.sum_insert hd_not]
    change s ⟨d + 1, hd1_lt⟩ + (s ⟨d, hd_lt⟩ + ∑ i : Fin n with i.1 < d, s i) = _
    omega
  have hch_eq : n.choose 2 = d.choose 2 + d + (d + 1) := by
    rw [hnd, Nat.choose_succ_succ (d + 1) 1, Nat.choose_succ_succ d 1,
      Nat.choose_one_right, Nat.choose_one_right]
    change d + 1 + (d + d.choose 2) = _
    ring
  rw [hsplit, hsd, hsd1, hch_eq] at hsum_all
  omega

/-- On a nontransitive tournament score sequence `s : Fin n → ℕ`, the smallest repeat index
`t = griggsReidRepeatIdx s` satisfies `t + 1 < n`, `s t = s (t + 1)`, strict increase below `t`,
`1 ≤ s t < n - 1`, multiplicity `m ≥ 2`, `t + m ≤ n`, and `s i = s t ↔ t ≤ i.1 ∧ i.1 < t + m`. -/
theorem exists_repeat_of_isTournamentScoreSeq_ne {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1) :
    let t := griggsReidRepeatIdx s
    let m := griggsReidMultiplicity s
    ∃ ht : t + 1 < n,
      s ⟨t, Nat.lt_of_succ_lt ht⟩ = s ⟨t + 1, ht⟩ ∧
      (∀ i (hi : i < t),
        s ⟨i, hi.trans (Nat.lt_of_succ_lt ht)⟩ <
          s ⟨i + 1, (Nat.succ_lt_succ hi).trans ht⟩) ∧
      1 ≤ s ⟨t, Nat.lt_of_succ_lt ht⟩ ∧
      2 ≤ m ∧
      t + m ≤ n ∧
      (∀ i : Fin n, s i = s ⟨t, Nat.lt_of_succ_lt ht⟩ ↔ t ≤ i.1 ∧ i.1 < t + m) ∧
      s ⟨t, Nat.lt_of_succ_lt ht⟩ < n - 1 := by
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦
    (if h : u.1 + 1 < n then decide (s u = s ⟨u.1 + 1, h⟩) else false) = true
  obtain ⟨u₀, hu₀, hsu₀⟩ := exists_adj_repeat_of_isTournamentScoreSeq_ne hs hne
  have hS_ne : S.Nonempty := ⟨u₀, (mem_repeatFilter_iff s u₀).mpr ⟨hu₀, hsu₀⟩⟩
  let t0 : Fin n := S.min' hS_ne
  have ht_eq : griggsReidRepeatIdx s = t0.1 := by
    rw [griggsReidRepeatIdx_def]
    dsimp only
    split_ifs with h'
    · rfl
    · exact (h' hS_ne).elim
  have ht0_mem : t0 ∈ S := Finset.min'_mem S hS_ne
  obtain ⟨ht0_lt, hseq0⟩ := (mem_repeatFilter_iff s t0).mp ht0_mem
  have ht_lt : griggsReidRepeatIdx s + 1 < n := ht_eq ▸ ht0_lt
  have htu : (⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht_lt⟩ : Fin n) = t0 := Fin.ext ht_eq
  have htu1 : (⟨griggsReidRepeatIdx s + 1, ht_lt⟩ : Fin n) = ⟨t0.1 + 1, ht0_lt⟩ :=
    Fin.ext (by simp only [ht_eq])
  have hseq : s ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht_lt⟩ =
      s ⟨griggsReidRepeatIdx s + 1, ht_lt⟩ := by
    rw [htu, htu1]; exact hseq0
  have hstrict : ∀ i (hi : i < griggsReidRepeatIdx s),
      s ⟨i, hi.trans (Nat.lt_of_succ_lt ht_lt)⟩ <
        s ⟨i + 1, (Nat.succ_lt_succ hi).trans ht_lt⟩ := by
    intro i hi
    have hi_lt : i.succ < n := (Nat.succ_lt_succ hi).trans ht_lt
    have hi_not : (⟨i, hi.trans (Nat.lt_of_succ_lt ht_lt)⟩ : Fin n) ∉ S := by
      intro hmem
      have hle : t0 ≤ ⟨i, hi.trans (Nat.lt_of_succ_lt ht_lt)⟩ := Finset.min'_le S _ hmem
      rw [ht_eq] at hi
      exact Nat.not_le_of_gt hi hle
    have hne_i : s ⟨i, hi.trans (Nat.lt_of_succ_lt ht_lt)⟩ ≠ s ⟨i + 1, hi_lt⟩ := by
      intro heq
      exact hi_not ((mem_repeatFilter_iff s _).mpr ⟨hi_lt, heq⟩)
    exact lt_of_le_of_ne (hs.monotone (Nat.le_succ i)) hne_i
  have hstrict' : ∀ i (hi : i < griggsReidRepeatIdx s),
      s ⟨i, hi.trans (Nat.lt_of_succ_lt ht_lt)⟩ <
        s ⟨i + 1, Nat.lt_of_le_of_lt hi (Nat.lt_of_succ_lt ht_lt)⟩ := hstrict
  have hs_pos : 1 ≤ s ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht_lt⟩ := by
    by_cases ht0 : griggsReidRepeatIdx s = 0
    · have h2n : 2 ≤ n := by omega
      have hlandau2 := (isTournamentScoreSeq_iff_landau.mp hs).2.2 2 h2n
      have hfilt2 : (Finset.univ.filter fun i : Fin n ↦ i.1 < 2) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext ⟨k, hk⟩
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
        omega
      have hsum2 : ∑ i : Fin n with i.1 < 2, s i = s ⟨0, by omega⟩ + s ⟨1, by omega⟩ := by
        rw [hfilt2, Finset.sum_pair (by simp [Fin.ext_iff])]
      have h01 : s ⟨0, by omega⟩ = s ⟨1, by omega⟩ := by
        have h0' : (⟨0, by omega⟩ : Fin n) = ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht_lt⟩ :=
          Fin.ext ht0.symm
        have h1' : (⟨1, by omega⟩ : Fin n) = ⟨griggsReidRepeatIdx s + 1, ht_lt⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h0', h1', hseq]
      have hch2 : (2 : ℕ).choose 2 = 1 := by decide
      rw [hch2, hsum2, h01] at hlandau2
      have hs_zero : (⟨0, by omega⟩ : Fin n) =
          ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht_lt⟩ := Fin.ext ht0.symm
      rw [← hs_zero]
      omega
    · have hge := strict_step_le s (griggsReidRepeatIdx s) (Nat.lt_of_succ_lt ht_lt) hstrict'
        (Nat.zero_le _) le_rfl
      omega
  obtain ⟨hm_ge2, htm_le, hblock⟩ := repeat_block_bounds hs ht_lt hseq hstrict'
  exact ⟨ht_lt, hseq, hstrict, hs_pos, hm_ge2, htm_le, hblock,
    repeat_val_lt_sub_one hs ht_lt⟩

/-- For a nontransitive tournament score sequence `s : Fin n → ℕ`,
`griggsReidRepeatIdx s + 1 < n`. -/
theorem griggsReidRepeatIdx_succ_lt {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1) :
    griggsReidRepeatIdx s + 1 < n :=
  (exists_repeat_of_isTournamentScoreSeq_ne hs hne).1

/-- For a nontransitive tournament score sequence `s : Fin n → ℕ`,
`griggsReidRepeatIdx s < n`. -/
theorem griggsReidRepeatIdx_lt {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1) :
    griggsReidRepeatIdx s < n :=
  Nat.lt_of_succ_lt (griggsReidRepeatIdx_succ_lt hs hne)

private lemma sum_swap_pm_one {n : ℕ} (f : Fin n → ℕ) (f' : Fin n → ℕ) (u v : Fin n)
    (huv : u ≠ v) (hfu : 1 ≤ f u) (hfu' : f' u = f u - 1) (hfv' : f' v = f v + 1)
    (hother : ∀ i, i ≠ u → i ≠ v → f' i = f i) (S : Finset (Fin n)) :
    (u ∈ S → v ∈ S → ∑ i ∈ S, f' i = ∑ i ∈ S, f i) ∧
    (u ∉ S → v ∉ S → ∑ i ∈ S, f' i = ∑ i ∈ S, f i) ∧
    (u ∈ S → v ∉ S → ∑ i ∈ S, f' i + 1 = ∑ i ∈ S, f i) := by
  refine ⟨fun hu hv ↦ ?_, fun hu hv ↦ ?_, fun hu hv ↦ ?_⟩
  · have hv' : v ∈ S.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
    rw [← Finset.add_sum_erase S f' hu, ← Finset.add_sum_erase (S.erase u) f' hv',
      ← Finset.add_sum_erase S f hu, ← Finset.add_sum_erase (S.erase u) f hv']
    have hcongr : ∑ i ∈ (S.erase u).erase v, f' i = ∑ i ∈ (S.erase u).erase v, f i :=
      Finset.sum_congr rfl fun i hi ↦
        hother i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
    rw [hfu', hfv', hcongr]; omega
  · exact Finset.sum_congr rfl fun i hi ↦
      hother i (fun h ↦ hu (h ▸ hi)) (fun h ↦ hv (h ▸ hi))
  · rw [← Finset.add_sum_erase S f' hu, ← Finset.add_sum_erase S f hu]
    have hcongr : ∑ i ∈ S.erase u, f' i = ∑ i ∈ S.erase u, f i :=
      Finset.sum_congr rfl fun i hi ↦
        hother i (mem_erase.mp hi).1 (fun h ↦ hv (h ▸ mem_of_mem_erase hi))
    rw [hfu', hcongr]; omega

private lemma griggsReidNext_pointwise {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1) :
    let t := griggsReidRepeatIdx s
    let m := griggsReidMultiplicity s
    ∃ ht : t + 1 < n, ∃ htm : t + m - 1 < n,
      let u : Fin n := ⟨t, Nat.lt_of_succ_lt ht⟩
      let v : Fin n := ⟨t + m - 1, htm⟩
      u ≠ v ∧ s v = s u ∧ 1 ≤ s u ∧
      griggsReidNext s u = s u - 1 ∧
      griggsReidNext s v = s v + 1 ∧
      (∀ i, i ≠ u → i ≠ v → griggsReidNext s i = s i) := by
  obtain ⟨ht, hseq, _, hs_pos, hm2, htm_le, hblock, _⟩ :=
    exists_repeat_of_isTournamentScoreSeq_ne hs hne
  have htm : griggsReidRepeatIdx s + griggsReidMultiplicity s - 1 < n := by omega
  let u : Fin n := ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht⟩
  let v : Fin n := ⟨griggsReidRepeatIdx s + griggsReidMultiplicity s - 1, htm⟩
  have huv : u ≠ v := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp only [u, v]; omega))
  have hsv : s v = s u := (hblock v).mpr
    ⟨by dsimp only [v]; omega, by dsimp only [v]; omega⟩
  have hv_ne : griggsReidRepeatIdx s + griggsReidMultiplicity s - 1 ≠ griggsReidRepeatIdx s := by
    omega
  refine ⟨ht, htm, huv, hsv, hs_pos, ?_, ?_, ?_⟩
  · rw [griggsReidNext_apply]
    dsimp only
    simp only [ht, ↓reduceDIte, hseq, ↓reduceIte]
  · rw [griggsReidNext_apply]
    dsimp only
    simp only [ht, ↓reduceDIte, hseq, hv_ne, ↓reduceIte]
  · intro i hiu hiv
    have h1 : i.1 ≠ griggsReidRepeatIdx s := fun h ↦ hiu (Fin.ext h)
    have h2 : i.1 ≠ griggsReidRepeatIdx s + griggsReidMultiplicity s - 1 :=
      fun h ↦ hiv (Fin.ext h)
    rw [griggsReidNext_apply]
    dsimp only
    simp only [ht, ↓reduceDIte, hseq, h1, h2, ↓reduceIte]

private lemma monotone_griggsReidNext {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1) :
    Monotone (griggsReidNext s) := by
  obtain ⟨ht, _, hstrict, hs_pos, hm2, _, hblock, _⟩ :=
    exists_repeat_of_isTournamentScoreSeq_ne hs hne
  obtain ⟨ht', htm, _, hsv, _, hgu, hgv, hother⟩ := griggsReidNext_pointwise hs hne
  let t := griggsReidRepeatIdx s
  let m := griggsReidMultiplicity s
  let u : Fin n := ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht'⟩
  let v : Fin n := ⟨griggsReidRepeatIdx s + griggsReidMultiplicity s - 1, htm⟩
  have hgu' : griggsReidNext s u = s u - 1 := hgu
  have hgv' : griggsReidNext s v = s v + 1 := hgv
  have hsv' : s v = s u := hsv
  have hsu_pos : 1 ≤ s u := hs_pos
  have hu_val : u.1 = t := rfl
  have hv_val : v.1 = t + m - 1 := rfl
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  have hlt_val : i.1 < j.1 := hlt
  by_cases hiu : i.1 < t
  · have hiu_ne : i ≠ u := Fin.ne_of_lt (Fin.lt_def.mpr (by rw [hu_val]; exact hiu))
    have hiv_ne : i ≠ v := Fin.ne_of_lt (Fin.lt_def.mpr (by rw [hv_val]; omega))
    have hsi_eq : griggsReidNext s i = s i := hother i hiu_ne hiv_ne
    have hsu : s i < s u := by
      have hstep := strict_step_le_fin s u hstrict hiu.le
      omega
    rw [hsi_eq]
    by_cases hju : j = u
    · rw [hju, hgu']; omega
    · by_cases hjv : j = v
      · rw [hjv, hgv', hsv']; omega
      · rw [hother j hju hjv]; exact hs.monotone hij
  · have hti : t ≤ i.1 := Nat.le_of_not_lt hiu
    by_cases hiu_eq : i = u
    · subst hiu_eq
      have hj_ne_u : j ≠ u := ne_of_gt hlt
      rw [hgu']
      by_cases hjv : j = v
      · rw [hjv, hgv', hsv']; omega
      · rw [hother j hj_ne_u hjv]
        have hle := hs.monotone hij
        omega
    · have hti_lt : t < i.1 := lt_of_le_of_ne hti fun h ↦ hiu_eq (Fin.ext h.symm)
      have hjt_lt : t < j.1 := hti_lt.trans hlt_val
      have hj_ne_u : j ≠ u := Fin.ne_of_gt (Fin.lt_def.mpr (by rw [hu_val]; exact hjt_lt))
      by_cases hiv_lt : i.1 < t + m - 1
      · have hi_ne_v : i ≠ v := Fin.ne_of_lt (Fin.lt_def.mpr (by rw [hv_val]; exact hiv_lt))
        have hi_eq : griggsReidNext s i = s i := hother i hiu_eq hi_ne_v
        have hsi_eq_su : s i = s u := (hblock i).mpr ⟨hti, by omega⟩
        rw [hi_eq, hsi_eq_su]
        by_cases hjv : j = v
        · rw [hjv, hgv', hsv']; omega
        · rw [hother j hj_ne_u hjv]
          have hle := hs.monotone (Fin.le_def.mpr (show u.1 ≤ j.1 from le_of_lt hjt_lt))
          omega
      · by_cases hiv_eq : i = v
        · subst hiv_eq
          have hj_gt : t + m ≤ j.1 := by rw [hv_val] at hlt_val; omega
          have hj_ne_v : j ≠ v := ne_of_gt hlt
          rw [hgv', hsv', hother j hj_ne_u hj_ne_v]
          have hj_ne_su : s j ≠ s u := fun h ↦ by
            have hb := (hblock j).mp h
            omega
          have hu_le_j : s u ≤ s j :=
            hs.monotone (Fin.le_def.mpr (show u.1 ≤ j.1 by rw [hu_val]; omega))
          omega
        · have hi_ge : t + m ≤ i.1 := by
            have hne_v : i.1 ≠ t + m - 1 := fun h ↦ hiv_eq (Fin.ext h)
            omega
          have hj_ne_v : j ≠ v := Fin.ne_of_gt (Fin.lt_def.mpr (by rw [hv_val]; omega))
          rw [hother i hiu_eq hiv_eq, hother j hj_ne_u hj_ne_v]
          exact hs.monotone hij

private lemma prefix_landau_griggsReidNext {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1) (k : ℕ) (hk : k ≤ n) :
    k.choose 2 ≤ ∑ i : Fin n with i.1 < k, griggsReidNext s i := by
  obtain ⟨_, _, _, hs_pos, hm2, htm_le, hblock, _⟩ :=
    exists_repeat_of_isTournamentScoreSeq_ne hs hne
  obtain ⟨ht', htm, huv, _, _, hgu, hgv, hother⟩ := griggsReidNext_pointwise hs hne
  let t := griggsReidRepeatIdx s
  let m := griggsReidMultiplicity s
  let u : Fin n := ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht'⟩
  let v : Fin n := ⟨griggsReidRepeatIdx s + griggsReidMultiplicity s - 1, htm⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  have hsw := sum_swap_pm_one s (griggsReidNext s) u v huv hs_pos hgu hgv hother S
  have hlandau_k : k.choose 2 ≤ ∑ i ∈ S, s i :=
    (isTournamentScoreSeq_iff_landau.mp hs).2.2 k hk
  by_cases hkt : k ≤ t
  · have huS : u ∉ S := by simp [S, u]; omega
    have hvS : v ∉ S := by simp [S, v]; omega
    change k.choose 2 ≤ ∑ i ∈ S, griggsReidNext s i
    rw [hsw.2.1 huS hvS]
    exact hlandau_k
  · have htk : t < k := Nat.lt_of_not_le hkt
    by_cases hkm : t + m ≤ k
    · have huS : u ∈ S := by simp [S, u]; omega
      have hvS : v ∈ S := by simp [S, v]; omega
      change k.choose 2 ≤ ∑ i ∈ S, griggsReidNext s i
      rw [hsw.1 huS hvS]
      exact hlandau_k
    · have hktm : k < t + m := Nat.lt_of_not_le hkm
      have huS : u ∈ S := by simp [S, u]; omega
      have hvS : v ∉ S := by simp [S, v]; omega
      have hsub1 := hsw.2.2 huS hvS
      change k.choose 2 ≤ ∑ i ∈ S, griggsReidNext s i
      suffices hstrict_k : k.choose 2 < ∑ i ∈ S, s i by omega
      refine lt_of_le_of_ne hlandau_k fun hch ↦ ?_
      have hk1 : 1 ≤ k := by omega
      have hk_n : k < n := hktm.trans_le htm_le
      have hlandau_prev : (k - 1).choose 2 ≤ ∑ i : Fin n with i.1 < k - 1, s i :=
        (isTournamentScoreSeq_iff_landau.mp hs).2.2 (k - 1) (by omega)
      have hlandau_next : (k + 1).choose 2 ≤ ∑ i : Fin n with i.1 < k + 1, s i :=
        (isTournamentScoreSeq_iff_landau.mp hs).2.2 (k + 1) (by omega)
      have hsum_prev : ∑ i ∈ S, s i = s ⟨k - 1, by omega⟩ + ∑ i : Fin n with i.1 < k - 1, s i := by
        have h := sum_filter_lt_succ (show k - 1 < n by omega) s
        rwa [show k - 1 + 1 = k by omega] at h
      have hsum_next : ∑ i : Fin n with i.1 < k + 1, s i = s ⟨k, hk_n⟩ + ∑ i ∈ S, s i :=
        sum_filter_lt_succ hk_n s
      have hch_prev : k.choose 2 = (k - 1).choose 2 + (k - 1) := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Nat.choose_succ_succ k' 1, Nat.choose_one_right]
        simp [Nat.add_comm]
      have hch_next : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, Nat.add_comm]
      have hsk1 : s ⟨k - 1, by omega⟩ = s u :=
        (hblock ⟨k - 1, by omega⟩).mpr
          ⟨by change t ≤ k - 1; omega, by change k - 1 < t + m; omega⟩
      have hsk : s ⟨k, hk_n⟩ = s u :=
        (hblock ⟨k, hk_n⟩).mpr ⟨by change t ≤ k; omega, hktm⟩
      omega

/-- Applying one Griggs--Reid step to any nontransitive tournament score sequence `s` produces
another valid tournament score sequence `griggsReidNext s`. -/
theorem isTournamentScoreSeq_griggsReidNext {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1) :
    IsTournamentScoreSeq (griggsReidNext s) := by
  obtain ⟨ht', htm, huv, _, hs_pos, hgu, hgv, hother⟩ := griggsReidNext_pointwise hs hne
  let u : Fin n := ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht'⟩
  let v : Fin n := ⟨griggsReidRepeatIdx s + griggsReidMultiplicity s - 1, htm⟩
  have hsum_eq : ∑ i : Fin n, griggsReidNext s i = n.choose 2 := by
    have hsw := (sum_swap_pm_one s (griggsReidNext s) u v huv hs_pos hgu hgv hother Finset.univ).1
      (Finset.mem_univ u) (Finset.mem_univ v)
    rw [hsw]
    exact (isTournamentScoreSeq_iff_landau.mp hs).2.1
  exact isTournamentScoreSeq_iff_landau.mpr
    ⟨monotone_griggsReidNext hs hne, hsum_eq, prefix_landau_griggsReidNext hs hne⟩

/-- Colexicographic strict order `a ≺ b` on sequences `Fin n → ℕ`: at the largest index `i`
where `a` and `b` differ, `a i < b i`. -/
def ScoreLexLt {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  ∃ i : Fin n, a i < b i ∧ ∀ j : Fin n, i < j → a j = b j

/-- Definitional unfolding of `Digraph.ScoreLexLt`. -/
lemma scoreLexLt_def {n : ℕ} (a b : Fin n → ℕ) :
    ScoreLexLt a b = ∃ i : Fin n, a i < b i ∧ ∀ j : Fin n, i < j → a j = b j := rfl

/-- Characterization of `Digraph.ScoreLexLt`. -/
@[grind =] theorem scoreLexLt_iff {n : ℕ} {a b : Fin n → ℕ} :
    ScoreLexLt a b ↔ ∃ i : Fin n, a i < b i ∧ ∀ j : Fin n, i < j → a j = b j := .rfl

/-- Every Griggs--Reid step strictly increases `s` in the colexicographic order `ScoreLexLt`. -/
theorem scoreLexLt_griggsReidNext {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1) :
    ScoreLexLt s (griggsReidNext s) := by
  obtain ⟨ht, htm, huv, _, _, _, hgv, hother⟩ := griggsReidNext_pointwise hs hne
  let u : Fin n := ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht⟩
  let v : Fin n := ⟨griggsReidRepeatIdx s + griggsReidMultiplicity s - 1, htm⟩
  refine ⟨v, ?_, fun j hj ↦ ?_⟩
  · rw [hgv]; exact Nat.lt_succ_self _
  · have hju : j ≠ u := by
      have : u.1 < v.1 := by
        have hm2 := (exists_repeat_of_isTournamentScoreSeq_ne hs hne).2.2.2.2.1
        change griggsReidRepeatIdx s < griggsReidRepeatIdx s + griggsReidMultiplicity s - 1
        omega
      exact ne_of_gt (lt_trans this hj)
    have hjv : j ≠ v := ne_of_gt hj
    exact (hother j hju hjv).symm

/-- `ScoreLexLt` is transitive. -/
theorem scoreLexLt_transitive {n : ℕ} {a b c : Fin n → ℕ}
    (hab : ScoreLexLt a b) (hbc : ScoreLexLt b c) : ScoreLexLt a c := by
  obtain ⟨i₁, hi₁, htail₁⟩ := hab
  obtain ⟨i₂, hi₂, htail₂⟩ := hbc
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · refine ⟨i₂, ?_, fun j hj ↦ (htail₁ j (hlt.trans hj)).trans (htail₂ j hj)⟩
    rw [htail₁ i₂ hlt]
    exact hi₂
  · refine ⟨i₁, hi₁.trans hi₂, fun j hj ↦ (htail₁ j hj).trans (htail₂ j hj)⟩
  · refine ⟨i₁, ?_, fun j hj ↦ (htail₁ j hj).trans (htail₂ j (hgt.trans hj))⟩
    rw [← htail₂ i₁ hgt]
    exact hi₁

private lemma sum_val_filter_lt {n k : ℕ} (hk : k ≤ n) :
    ∑ j : Fin n with j.1 < k, j.1 = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_filter_lt_succ hk (fun j : Fin n ↦ j.1), ih (Nat.le_of_succ_le hk),
      Nat.choose_succ_succ k 1, Nat.choose_one_right]

/-- Any nontransitive tournament score sequence is strictly below the transitive score sequence
`fun i ↦ i.1` in `ScoreLexLt`. -/
theorem scoreLexLt_val_of_isTournamentScoreSeq_ne {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1) :
    ScoreLexLt s (fun i ↦ i.1) := by
  let D : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s i ≠ i.1
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext i
    by_contra hne_i
    have hi : i ∈ D := mem_filter.mpr ⟨mem_univ _, hne_i⟩
    rw [h] at hi
    exact notMem_empty i hi
  let i := D.max' hD_ne
  have hi_mem : i ∈ D := Finset.max'_mem D hD_ne
  have hsi_ne : s i ≠ i.1 := (Finset.mem_filter.mp hi_mem).2
  have htail : ∀ j : Fin n, i < j → s j = j.1 := by
    intro j hj
    by_contra hj_ne
    have hj_mem : j ∈ D := mem_filter.mpr ⟨mem_univ _, hj_ne⟩
    exact Nat.not_le_of_gt hj (Finset.le_max' D j hj_mem)
  have hsum_s : ∑ j : Fin n, s j = n.choose 2 := (isTournamentScoreSeq_iff_landau.mp hs).2.1
  have hsum_id : ∑ j : Fin n, j.1 = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id, Nat.choose_two_right]
  have htail_sum : ∑ j : Fin n with i < j, s j = ∑ j : Fin n with i < j, j.1 :=
    Finset.sum_congr rfl fun j hj ↦ htail j (Finset.mem_filter.mp hj).2
  have hpart (f : Fin n → ℕ) :
      ∑ j : Fin n, f j = (∑ j : Fin n with j.1 < i.1, f j) + f i + ∑ j : Fin n with i < j, f j := by
    have hsplit1 : Finset.univ =
        insert i ((Finset.univ.filter fun j : Fin n ↦ j.1 < i.1) ∪
          (Finset.univ.filter fun j : Fin n ↦ i < j)) := by
      rw [eq_comm, Finset.eq_univ_iff_forall]
      intro j
      simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and, Fin.lt_def, Fin.ext_iff]
      omega
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.1 < i.1)
        (Finset.univ.filter fun j : Fin n ↦ i < j) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hj1 hj2
      omega
    have hi_not : i ∉ (Finset.univ.filter fun j : Fin n ↦ j.1 < i.1) ∪
        (Finset.univ.filter fun j : Fin n ↦ i < j) := by
      simp only [mem_union, mem_filter, mem_univ, true_and, Fin.lt_def]
      omega
    conv_lhs => rw [hsplit1, Finset.sum_insert hi_not, Finset.sum_union hdisj]
    omega
  have hlandau_i : i.1.choose 2 ≤ ∑ j : Fin n with j.1 < i.1, s j :=
    (isTournamentScoreSeq_iff_landau.mp hs).2.2 i.1 i.isLt.le
  have hid_pref : ∑ j : Fin n with j.1 < i.1, j.1 = i.1.choose 2 :=
    sum_val_filter_lt i.isLt.le
  have hs_all := hpart s
  have hid_all := hpart (fun j : Fin n ↦ j.1)
  rw [hsum_s, htail_sum] at hs_all
  rw [hsum_id] at hid_all
  have hsi_lt : s i < i.1 := by omega
  exact ⟨i, hsi_lt, htail⟩

/-- Each Griggs--Reid step strictly increases the sum of squared scores (by `2`). -/
theorem sum_sq_lt_sum_sq_griggsReidNext {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1) :
    ∑ i : Fin n, s i ^ 2 < ∑ i : Fin n, griggsReidNext s i ^ 2 := by
  obtain ⟨ht, htm, huv, hsv, hs_pos, hgu, hgv, hother⟩ := griggsReidNext_pointwise hs hne
  let u : Fin n := ⟨griggsReidRepeatIdx s, Nat.lt_of_succ_lt ht⟩
  let v : Fin n := ⟨griggsReidRepeatIdx s + griggsReidMultiplicity s - 1, htm⟩
  have hsu_pos : 1 ≤ s u := hs_pos
  rw [@sum_erase_two _ u v huv (fun i ↦ s i ^ 2),
    @sum_erase_two _ u v huv (fun i ↦ griggsReidNext s i ^ 2)]
  have hrest : ∑ i ∈ (Finset.univ.erase u).erase v, griggsReidNext s i ^ 2 =
      ∑ i ∈ (Finset.univ.erase u).erase v, s i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [hother i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1]
  rw [hgu, hgv, hsv, hrest]
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s u ≠ 0)
  rw [hc]
  have h2 : (c.succ - 1) ^ 2 + (c.succ + 1) ^ 2 = c.succ ^ 2 + c.succ ^ 2 + 2 := by
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  rw [h2]
  omega

/-- For any tournament score sequence `s : Fin n → ℕ`, the sum of squared scores is bounded above
by `(n.choose 2) ^ 2`. -/
theorem sum_sq_le_choose_two_sq {n : ℕ} {s : Fin n → ℕ} (hs : IsTournamentScoreSeq s) :
    ∑ i : Fin n, s i ^ 2 ≤ (n.choose 2) ^ 2 := by
  have hsum : ∑ i : Fin n, s i = n.choose 2 := (isTournamentScoreSeq_iff_landau.mp hs).2.1
  rw [← hsum]
  have hgen : ∀ S : Finset (Fin n), ∑ i ∈ S, s i ^ 2 ≤ (∑ i ∈ S, s i) ^ 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hsq : s a ^ 2 + (∑ i ∈ S, s i) ^ 2 ≤ (s a + ∑ i ∈ S, s i) ^ 2 := by
        have hexp : (s a + ∑ i ∈ S, s i) ^ 2 =
            s a ^ 2 + 2 * (s a * ∑ i ∈ S, s i) + (∑ i ∈ S, s i) ^ 2 := by ring
        omega
      omega
  exact hgen Finset.univ

end GriggsReidInduction

/-! ### 4. Main Theorem: Griggs--Reid and Gale--Ryser for Tournaments -/

section MainTheorem

private lemma sum_sub_filter_lt {n k : ℕ} (hk : k ≤ n) :
    ∑ i : Fin n with i.1 < k, (n - i.1) = n * k - k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_filter_lt_succ hk (fun i : Fin n ↦ n - i.1), ih (Nat.le_of_succ_le hk)]
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, Nat.add_comm]
    have hle : k.choose 2 ≤ n * k := choose_two_le_mul (Nat.le_of_succ_le hk)
    have hmul : n * (k + 1) = n * k + n := Nat.mul_succ n k
    rw [hch]; dsimp only; omega

/-- **Base case of Theorem**: the complement score sequence `complementScore (fun i : Fin n ↦ i.1)`
of the transitive tournament satisfies the Griggs--Reid condition `(\ddagger)`. -/
theorem transitiveScoreSeq_satisfiesGriggsReidCondition (n : ℕ) :
    SatisfiesGriggsReidCondition (complementScore (fun i : Fin n ↦ i.1)) := by
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hmin : ∀ i : Fin n, min (complementScore (fun j : Fin n ↦ j.1) i) 1 = 1 := by
        intro i
        rw [complementScore_apply]
        have hi : i.1 < n := i.isLt
        omega
      have hch1 : (1 : ℕ).choose 2 = 0 := by decide
      simp only [hmin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
      rw [Nat.zero_add, Nat.mul_one, hch1, Nat.sub_zero]
    | succ k =>
      set m := k + 1
      have hm1 : 1 ≤ m := Nat.succ_pos k
      have hmn : m ≤ n := Nat.le_of_succ_le hkn
      have ih' := ih hm1 hmn
      have hdiff : ∑ i : Fin n, min (complementScore (fun j : Fin n ↦ j.1) i) (m + 1) =
          (n - m) + ∑ i : Fin n, min (complementScore (fun j : Fin n ↦ j.1) i) m := by
        have hpt : ∀ i : Fin n,
            min (complementScore (fun j : Fin n ↦ j.1) i) (m + 1) =
              min (complementScore (fun j : Fin n ↦ j.1) i) m +
                (if i.1 < n - m then 1 else 0) := by
          intro i
          rw [complementScore_apply]
          split_ifs <;> omega
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
        have hcard : #(Finset.univ.filter fun i : Fin n ↦ i.1 < n - m) = n - m :=
          card_filter_lt_val (Nat.sub_le n m)
        change _ + #(Finset.univ.filter fun i : Fin n ↦ i.1 < n - m) = _
        rw [hcard]
        omega
      have hch : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, Nat.add_comm]
      have hle : m.choose 2 ≤ n * m := choose_two_le_mul hmn
      have hmul : n * (m + 1) = n * m + n := Nat.mul_succ n m
      rw [hdiff]
      change n * (m + 1) - (m + 1).choose 2 ≤ _
      rw [hch]
      omega

/-- **Claim (A)**: if `s` is a nontransitive tournament score sequence and `r = complementScore s`
satisfies `(\ddagger)`, then strict inequality holds in `(\ddagger)` at `k = r t`, where
`t = griggsReidRepeatIdx s`. -/
theorem strict_griggsReidCondition_at_repeat {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1)
    (hgr : SatisfiesGriggsReidCondition (complementScore s)) :
    let r := complementScore s
    let rt := r ⟨griggsReidRepeatIdx s, griggsReidRepeatIdx_lt hs hne⟩
    n * rt - rt.choose 2 < ∑ i : Fin n, min (r i) rt := by
  let t := griggsReidRepeatIdx s
  let r := complementScore s
  obtain ⟨ht, hseq, hstrict, hs_pos, _, _, _, hs_lt⟩ :=
    exists_repeat_of_isTournamentScoreSeq_ne hs hne
  let u : Fin n := ⟨t, Nat.lt_of_succ_lt ht⟩
  let rt := r u
  have hsu_pos : 1 ≤ s u := hs_pos
  have hsu_le : s u ≤ n := (hs.lt_card u).le
  have hrt_1 : 1 ≤ rt := hs.one_le_complementScore u
  have hrt_eq : rt = n - s u := rfl
  have hrt_lt : rt < n := by omega
  have hgr_rt : n * rt - rt.choose 2 ≤ ∑ i : Fin n, min (r i) rt :=
    hgr rt hrt_1 hrt_lt.le
  refine lt_of_le_of_ne hgr_rt fun heq ↦ ?_
  have heq' : ∑ i : Fin n, min (r i) rt = n * rt - rt.choose 2 := heq.symm
  have hgr_succ : n * (rt + 1) - (rt + 1).choose 2 ≤ ∑ i : Fin n, min (r i) (rt + 1) :=
    hgr (rt + 1) (Nat.le_add_left 1 rt) hrt_lt
  have hstep_sum : ∑ i : Fin n, min (r i) (rt + 1) =
      ∑ i : Fin n, min (r i) rt + #{i : Fin n | rt < r i} := by
    have hpt : ∀ i : Fin n, min (r i) (rt + 1) = min (r i) rt + (if rt < r i then 1 else 0) := by
      intro i
      split_ifs <;> omega
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  have hch : (rt + 1).choose 2 = rt.choose 2 + rt := by
    rw [Nat.choose_succ_succ rt 1, Nat.choose_one_right, Nat.add_comm]
  have hle_mul : rt.choose 2 ≤ n * rt := choose_two_le_mul hrt_lt.le
  have hmul_succ : n * (rt + 1) = n * rt + n := Nat.mul_succ n rt
  have hcard_ge : n - rt ≤ #{i : Fin n | rt < r i} := by
    rw [hstep_sum, heq', hch] at hgr_succ
    omega
  have hfilt_eq : Finset.univ.filter (fun i : Fin n ↦ rt < r i) =
      Finset.univ.filter (fun i : Fin n ↦ i.1 < t) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hi
      by_contra hnot
      have hti : t ≤ i.1 := Nat.le_of_not_lt hnot
      have hsi : s u ≤ s i := hs.monotone (show u ≤ i from hti)
      have hri : r i ≤ rt := by
        change n - s i ≤ n - s u
        exact Nat.sub_le_sub_left hsi n
      exact Nat.not_lt_of_le hri hi
    · intro hi
      have hsi := strict_step_le_fin s u hstrict (le_of_lt hi)
      have hu_val : u.1 = t := rfl
      rw [hu_val] at hsi
      change n - s u < n - s i
      omega
  have hcard_eq : #{i : Fin n | rt < r i} = t := by
    rw [hfilt_eq]
    exact card_filter_lt_val (Nat.lt_of_succ_lt ht).le
  have hnt_le_rt : n - t ≤ rt := by
    rw [hcard_eq] at hcard_ge
    omega
  have hr_lb : ∀ i : Fin n, i.1 ≤ t → n - i.1 ≤ r i := by
    intro i hit
    have hsi := strict_step_le_fin s u hstrict hit
    have hu_val : u.1 = t := rfl
    rw [hu_val] at hsi
    change n - i.1 ≤ n - s i
    omega
  have hsum_t1 : n * (t + 1) - (t + 1).choose 2 ≤ ∑ i : Fin n with i.1 < t + 1, r i := by
    have hle_sum : ∑ i : Fin n with i.1 < t + 1, (n - i.1) ≤
        ∑ i : Fin n with i.1 < t + 1, r i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : i.1 < t + 1 := (Finset.mem_filter.mp hi).2
      exact hr_lb i (Nat.lt_succ_iff.mp hi')
    rw [sum_sub_filter_lt ht.le] at hle_sum
    exact hle_sum
  have hr_u1 : n - t ≤ r ⟨t + 1, ht⟩ := by
    have hr_eq : r ⟨t + 1, ht⟩ = rt := by
      change n - s ⟨t + 1, ht⟩ = n - s u
      rw [← hseq]
    rw [hr_eq]
    exact hnt_le_rt
  have hsum_t2 : n * (t + 2) - (t + 2).choose 2 + 1 ≤ ∑ i : Fin n with i.1 < t + 2, r i := by
    rw [sum_filter_lt_succ ht r]
    have hch_t2 : (t + 2).choose 2 = (t + 1).choose 2 + (t + 1) := by
      rw [Nat.choose_succ_succ (t + 1) 1, Nat.choose_one_right, Nat.add_comm]
    have hle_t1 : (t + 1).choose 2 ≤ n * (t + 1) := choose_two_le_mul ht.le
    have hmul_t2 : n * (t + 2) = n * (t + 1) + n := Nat.mul_succ n (t + 1)
    dsimp only [t] at *
    omega
  have hlandau_t2 : ∑ i : Fin n with i.1 < t + 2, r i ≤ n * (t + 2) - (t + 2).choose 2 :=
    hs.satisfiesComplementLandau (t + 2) (by omega) ht
  omega

/-- **Claim (B)**: for any nontransitive tournament score sequence `s`, `complementScore s`
satisfies the Griggs--Reid condition `(\ddagger)` if and only if
`complementScore (griggsReidNext s)` does. -/
theorem satisfiesGriggsReidCondition_iff_griggsReidNext {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (hne : s ≠ fun i ↦ i.1) :
    SatisfiesGriggsReidCondition (complementScore s) ↔
      SatisfiesGriggsReidCondition (complementScore (griggsReidNext s)) := by
  let t := griggsReidRepeatIdx s
  let m := griggsReidMultiplicity s
  let r := complementScore s
  let r' := complementScore (griggsReidNext s)
  obtain ⟨ht, htm, huv, hsv, hs_pos, hgu, hgv, hother⟩ := griggsReidNext_pointwise hs hne
  let u : Fin n := ⟨t, Nat.lt_of_succ_lt ht⟩
  let v : Fin n := ⟨t + m - 1, htm⟩
  let rt := r u
  have hsu_pos : 1 ≤ s u := hs_pos
  have hsu_lt : s u < n - 1 := (exists_repeat_of_isTournamentScoreSeq_ne hs hne).2.2.2.2.2.2.2
  have hsu_le : s u ≤ n := (hs.lt_card u).le
  have hrt_1 : 1 ≤ rt := hs.one_le_complementScore u
  have hrt_eq : rt = n - s u := rfl
  have hru : r u = rt := rfl
  have hrv : r v = rt := by change n - s v = n - s u; rw [hsv]
  have hgu' : griggsReidNext s u = s u - 1 := hgu
  have hgv' : griggsReidNext s v = s v + 1 := hgv
  have hsv' : s v = s u := hsv
  have hr'u : r' u = rt + 1 := by
    change n - griggsReidNext s u = rt + 1
    rw [hgu']
    omega
  have hr'v : r' v = rt - 1 := by
    change n - griggsReidNext s v = rt - 1
    rw [hgv', hsv']
    omega
  have hr'_other : ∀ i, i ≠ u → i ≠ v → r' i = r i := by
    intro i hiu hiv
    change n - griggsReidNext s i = n - s i
    rw [hother i hiu hiv]
  have hsum_cmp : ∀ k : ℕ,
      (k ≠ rt → ∑ i : Fin n, min (r' i) k = ∑ i : Fin n, min (r i) k) ∧
      (k = rt → ∑ i : Fin n, min (r' i) k + 1 = ∑ i : Fin n, min (r i) k) := by
    intro k
    rw [@sum_erase_two _ u v huv (fun i ↦ min (r' i) k),
      @sum_erase_two _ u v huv (fun i ↦ min (r i) k)]
    have hrest : ∑ i ∈ (Finset.univ.erase u).erase v, min (r' i) k =
        ∑ i ∈ (Finset.univ.erase u).erase v, min (r i) k :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hr'_other i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1]
    rw [hrest, hr'u, hr'v, hru, hrv]
    constructor
    · intro hne_k
      rcases lt_or_gt_of_ne hne_k with hlt | hgt <;> omega
    · rintro rfl
      omega
  constructor
  · intro hgr k hk1 hkn
    by_cases hkr : k = rt
    · subst hkr
      have hstrict_rt : n * rt - rt.choose 2 < ∑ i : Fin n, min (r i) rt :=
        strict_griggsReidCondition_at_repeat hs hne hgr
      have hcmp := (hsum_cmp rt).2 rfl
      change n * rt - rt.choose 2 ≤ ∑ i : Fin n, min (r' i) rt
      omega
    · have hcmp := (hsum_cmp k).1 hkr
      change n * k - k.choose 2 ≤ ∑ i : Fin n, min (r' i) k
      rw [hcmp]
      exact hgr k hk1 hkn
  · intro hgr' k hk1 hkn
    have hle_sum : ∑ i : Fin n, min (r' i) k ≤ ∑ i : Fin n, min (r i) k := by
      by_cases hkr : k = rt
      · have hcmp := (hsum_cmp k).2 hkr
        omega
      · exact le_of_eq ((hsum_cmp k).1 hkr)
    exact (hgr' k hk1 hkn).trans hle_sum

/-- **Griggs--Reid Theorem (Score-Sequence Form)**: for every tournament score sequence
`s : Fin n → ℕ`, the complement score sequence `complementScore s` satisfies the Griggs--Reid
condition `(\ddagger)`. -/
theorem isTournamentScoreSeq_satisfiesGriggsReidCondition {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) : SatisfiesGriggsReidCondition (complementScore s) := by
  have hind : ∀ N : ℕ, ∀ s : Fin n → ℕ, IsTournamentScoreSeq s →
      (n.choose 2) ^ 2 - ∑ i : Fin n, s i ^ 2 = N →
        SatisfiesGriggsReidCondition (complementScore s) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro s hs hN
      by_cases heq : s = fun i ↦ i.1
      · rw [heq]
        exact transitiveScoreSeq_satisfiesGriggsReidCondition n
      · have hs' : IsTournamentScoreSeq (griggsReidNext s) :=
          isTournamentScoreSeq_griggsReidNext hs heq
        have hlt : ∑ i : Fin n, s i ^ 2 < ∑ i : Fin n, griggsReidNext s i ^ 2 :=
          sum_sq_lt_sum_sq_griggsReidNext hs heq
        have hle' : ∑ i : Fin n, griggsReidNext s i ^ 2 ≤ (n.choose 2) ^ 2 :=
          sum_sq_le_choose_two_sq hs'
        have hdrop : (n.choose 2) ^ 2 - ∑ i : Fin n, griggsReidNext s i ^ 2 < N := by omega
        have hgr' := ih _ hdrop (griggsReidNext s) hs' rfl
        exact (satisfiesGriggsReidCondition_iff_griggsReidNext hs heq).mpr hgr'
  exact hind ((n.choose 2) ^ 2 - ∑ i : Fin n, s i ^ 2) s hs rfl

/-- For every finite tournament `D`, `complementScore D.scoreSeq` satisfies the Griggs--Reid
condition `(\ddagger)`. -/
theorem IsTournament.scoreSeq_satisfiesGriggsReidCondition {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) :
    SatisfiesGriggsReidCondition (complementScore D.scoreSeq) :=
  isTournamentScoreSeq_satisfiesGriggsReidCondition (isTournamentScoreSeq_scoreSeq hD)

/-- For every finite tournament `D`, `complementScore D.scoreSeq` satisfies the Gale--Ryser
criterion `(\dagger)`. -/
theorem IsTournament.scoreSeq_satisfiesGaleRyserCriterion {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) :
    SatisfiesGaleRyserCriterion (complementScore D.scoreSeq) :=
  satisfiesGaleRyserCriterion_of_satisfiesGriggsReidCondition
    (isTournamentScoreSeq_scoreSeq hD).satisfiesComplementLandau
    hD.scoreSeq_satisfiesGriggsReidCondition

end MainTheorem

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- On the regular `3`-tournament score sequence `![1, 1, 1]`, one Griggs--Reid step yields the
transitive score sequence `![0, 1, 2]`. -/
theorem griggsReidNext_fin3_regular :
    IsTournamentScoreSeq ![1, 1, 1] ∧
      griggsReidRepeatIdx ![1, 1, 1] = 0 ∧
      griggsReidMultiplicity ![1, 1, 1] = 3 ∧
      griggsReidNext ![1, 1, 1] = ![0, 1, 2] ∧
      SatisfiesGaleRyserCriterion (complementScore ![1, 1, 1]) := by
  have hs : IsTournamentScoreSeq ![1, 1, 1] := by
    rw [isTournamentScoreSeq_iff_landau]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · decide
    · intro k hk
      interval_cases k <;> decide
  have hr : SatisfiesGaleRyserCriterion (complementScore ![1, 1, 1]) :=
    satisfiesGaleRyserCriterion_of_satisfiesGriggsReidCondition
      hs.satisfiesComplementLandau (isTournamentScoreSeq_satisfiesGriggsReidCondition hs)
  refine ⟨hs, ?_, ?_, ?_, hr⟩
  · decide
  · decide
  · ext i; fin_cases i <;> decide

/-- On the nontransitive `4`-tournament score sequence `![1, 1, 2, 2]`, two Griggs--Reid steps
reach the transitive score sequence `![0, 1, 2, 3]`. -/
theorem griggsReidNext_fin4_nontransitive :
    IsTournamentScoreSeq ![1, 1, 2, 2] ∧
      griggsReidRepeatIdx ![1, 1, 2, 2] = 0 ∧
      griggsReidMultiplicity ![1, 1, 2, 2] = 2 ∧
      griggsReidNext ![1, 1, 2, 2] = ![0, 2, 2, 2] ∧
      griggsReidNext ![0, 2, 2, 2] = ![0, 1, 2, 3] := by
  have hs : IsTournamentScoreSeq ![1, 1, 2, 2] := by
    rw [isTournamentScoreSeq_iff_landau]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · decide
    · intro k hk
      interval_cases k <;> decide
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · ext i; fin_cases i <;> decide
  · ext i; fin_cases i <;> decide

/-- Negative witness: `![0, 0, 3]` fails Landau's condition and is not a tournament score
sequence. -/
theorem not_isTournamentScoreSeq_fin3_bad : ¬ IsTournamentScoreSeq ![0, 0, 3] := by
  intro hs
  have hle := hs.le_sub_one 2
  simp at hle

/-- Negative witness: `![3, 3, 0]` fails the Gale--Ryser criterion `(\dagger)` (and `(\ddagger)`).
-/
theorem not_satisfiesGaleRyserCriterion_fin3_bad :
    ¬ SatisfiesGaleRyserCriterion ![3, 3, 0] ∧ ¬ SatisfiesGriggsReidCondition ![3, 3, 0] := by
  constructor
  · intro h
    have h1 := h 1 le_rfl (by decide)
    revert h1
    decide
  · intro h
    have h2 := h 2 (by decide) (by decide)
    revert h2
    decide

/-- On `cycTournamentFinThree`, the complement score sequence satisfies both the Griggs--Reid
condition `(\ddagger)` and the Gale--Ryser criterion `(\dagger)`. -/
theorem cycTournamentFinThree_scoreSeq_galeRyser :
    SatisfiesGriggsReidCondition (complementScore cycTournamentFinThree.scoreSeq) ∧
      SatisfiesGaleRyserCriterion (complementScore cycTournamentFinThree.scoreSeq) :=
  ⟨isTournament_cycTournamentFinThree.scoreSeq_satisfiesGriggsReidCondition,
    isTournament_cycTournamentFinThree.scoreSeq_satisfiesGaleRyserCriterion⟩

end Witnesses

end Digraph
