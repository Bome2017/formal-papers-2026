module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Discrepancy
   and Fisher information", arXiv:2605.13107, https://arxiv.org/abs/2605.13107. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval

/-!
# Lower Bound for Random Walk Discrepancy by Discarding

This module formalizes the combinatorial and probabilistic lower bound showing that any algorithm
discarding steps from a sequence of `n` independent Rademacher signs to keep all accepted partial
sums inside `[-T, T]` must discard at least `n / (2 * T + 1) - T` steps in expectation, proved
under standard Lean axioms.

## Main declarations

* `rademacherSignInt`, `rademacherSignReal`, `signSeqOfReal`: encodings between `{±1}^n` and
  Boolean strings `Fin n → Bool`.
* `IsSValid`, `maxSValidLen`: `s`-valid subsequences and the maximal length `ℓ(ε, s)`.
* `maxSValidLen_zero_le_add_abs`: starting-point invariance `ℓ(ε, 0) ≤ ℓ(ε, s) + |s|`.
* `reflectedStep`, `reflectedWalkState`, `reflectedWalkSubseq`, `SubseqLexLt`: the reflected walk
  on `[-M, M]` and lexicographic order on subsequences.
* `reflectedWalkSubseq_is_lex_min_longest`: optimality of the reflected walk as the
  lexicographically smallest longest `s`-valid subsequence.
* `reflectedStep_preimage_card`, `reflectedWalkState_uniform_count`,
  `reflectedWalk_expected_discards`, `maxSValidLen_zero_discard_average_ge`: stationarity of the
  uniform distribution on `[-M, M] ∩ ℤ` under the reflected random walk and the resulting
  finite-sum lower bound.
* `proposition_lower_bound_deterministic`, `proposition_lower_bound_deterministic_of_signs`,
  `proposition_lower_bound_deterministic_ae`, `proposition_lower_bound_randomized`: deterministic
  and randomized lower bounds for arbitrary `T ≥ 0` and any discarding rule.
* `fairRademacherProduct`, `reflectedDiscard_satisfies_hypotheses`: concrete non-vacuity
  instantiation on `Fin n → Bool`.

## Source correspondence

* Definition 3.1 (`s`-valid subsequences and `ℓ(ε, s)`): `IsSValid`, `maxSValidLen`.
* Lemma 3.2: `maxSValidLen_zero_le_add_abs`.
* Reflected walk and Lemma 3.3: `reflectedWalkState`,
  `reflectedWalkSubseq`, `SubseqLexLt`, `reflectedWalkSubseq_is_lex_min_longest`.
* Section 3 stationarity and Proposition 1.4:
  `reflectedStep_preimage_card`, `reflectedWalkState_uniform_count`,
  `reflectedWalk_expected_discards`, `maxSValidLen_zero_discard_average_ge`,
  `proposition_lower_bound_deterministic`, `proposition_lower_bound_deterministic_of_signs`,
  `proposition_lower_bound_randomized`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_13107

/-! ### Sign encodings and `s`-valid subsequences -/

/-- Integer sign `±1` corresponding to a Boolean entry (`true ↦ 1`, `false ↦ -1`). -/
@[expose] def rademacherSignInt {n : ℕ} (b : Fin n → Bool) (j : Fin n) : ℤ :=
  if b j then 1 else -1

/-- Real sign `±1` corresponding to a Boolean entry (`true ↦ 1`, `false ↦ -1`). -/
@[expose] def rademacherSignReal {n : ℕ} (b : Fin n → Bool) (j : Fin n) : ℝ :=
  if b j then 1 else -1

/-- Boolean sign sequence extracted from a real vector via `0 ≤ σ j`. -/
@[expose] noncomputable def signSeqOfReal {n : ℕ} (σ : Fin n → ℝ) : Fin n → Bool :=
  fun j ↦ decide (0 ≤ σ j)

/-- Definitional unfolding of `Papers.arxiv_2605_13107.rademacherSignInt`. -/
lemma rademacherSignInt_def {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    rademacherSignInt b j = if b j then 1 else -1 := rfl

/-- Definitional unfolding of `Papers.arxiv_2605_13107.rademacherSignReal`. -/
lemma rademacherSignReal_def {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    rademacherSignReal b j = if b j then 1 else -1 := rfl

/-- Definitional unfolding of `Papers.arxiv_2605_13107.signSeqOfReal`. -/
lemma signSeqOfReal_def {n : ℕ} (σ : Fin n → ℝ) :
    signSeqOfReal σ = fun j ↦ decide (0 ≤ σ j) := rfl

/-- Coercion of `rademacherSignInt` to `ℝ` equals `rademacherSignReal`. -/
@[simp] lemma coe_rademacherSignInt {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    (rademacherSignInt b j : ℝ) = rademacherSignReal b j := by
  unfold rademacherSignInt rademacherSignReal; split_ifs <;> simp

/-- Negation of a Boolean string negates `rademacherSignInt`. -/
@[simp] lemma rademacherSignInt_not {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    rademacherSignInt (fun i ↦ !(b i)) j = -rademacherSignInt b j := by
  unfold rademacherSignInt; by_cases h : b j = true <;> simp [h]

/-- Every entry of `rademacherSignInt` has absolute value `1`. -/
@[simp] lemma abs_rademacherSignInt {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    |rademacherSignInt b j| = 1 := by
  unfold rademacherSignInt; by_cases h : b j = true <;> simp [h]

private lemma rademacherSignInt_eq_one_or_neg_one {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    rademacherSignInt b j = 1 ∨ rademacherSignInt b j = -1 := by
  unfold rademacherSignInt; by_cases h : b j = true <;> simp [h]

private lemma rademacherSignReal_eq_one_or_neg_one {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    rademacherSignReal b j = 1 ∨ rademacherSignReal b j = -1 := by
  unfold rademacherSignReal; by_cases h : b j = true <;> simp [h]

/-- Left inverse of `rademacherSignReal` under `signSeqOfReal`. -/
@[simp] lemma signSeqOfReal_rademacherSignReal {n : ℕ} (b : Fin n → Bool) :
    signSeqOfReal (rademacherSignReal b) = b := by
  ext j
  by_cases h : b j = true <;> simp [signSeqOfReal, rademacherSignReal, h]

private lemma rademacherSignReal_signSeqOfReal {n : ℕ} {σ : Fin n → ℝ}
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (j : Fin n) :
    rademacherSignReal (signSeqOfReal σ) j = σ j := by
  unfold rademacherSignReal signSeqOfReal
  rcases hσ j with hj | hj <;> simp [hj]

private lemma rademacherSignReal_injective {n : ℕ} :
    Function.Injective (rademacherSignReal (n := n)) := by
  intro b₁ b₂ h
  simpa [signSeqOfReal_rademacherSignReal] using congr_arg signSeqOfReal h

/-- A subsequence `I` of indices in `Fin n` is `s`-valid within `[-M, M]` if `|s| ≤ M` and every
nonempty partial sum starting at `s` stays within `[-M, M]`. -/
@[expose] def IsSValid {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ)
    (I : Finset (Fin n)) : Prop :=
  |s| ≤ (M : ℤ) ∧ ∀ k ∈ I, |s + ∑ j ∈ I.filter (· ≤ k), rademacherSignInt b j| ≤ (M : ℤ)

/-- Decidability of `IsSValid M b s`. -/
instance instDecidablePredIsSValid {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) :
    DecidablePred (IsSValid M b s) :=
  fun I ↦ inferInstanceAs
    (Decidable (|s| ≤ (M : ℤ) ∧
      ∀ k ∈ I, |s + ∑ j ∈ I.filter (· ≤ k), rademacherSignInt b j| ≤ (M : ℤ)))

/-- Definitional characterization of `Papers.arxiv_2605_13107.IsSValid`. -/
lemma isSValid_def {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) (I : Finset (Fin n)) :
    IsSValid M b s I ↔
      |s| ≤ (M : ℤ) ∧ ∀ k ∈ I, |s + ∑ j ∈ I.filter (· ≤ k), rademacherSignInt b j| ≤ (M : ℤ) :=
  Iff.rfl

/-- The empty subsequence is `s`-valid iff `|s| ≤ M`. -/
@[simp] lemma isSValid_empty {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) :
    IsSValid M b s (∅ : Finset (Fin n)) ↔ |s| ≤ (M : ℤ) := by simp [IsSValid]

/-- Sign-and-start symmetry of `IsSValid`. -/
@[simp] lemma isSValid_neg {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) (I : Finset (Fin n)) :
    IsSValid M (fun j ↦ !(b j)) (-s) I ↔ IsSValid M b s I := by
  simp only [IsSValid, abs_neg, rademacherSignInt_not, Finset.sum_neg_distrib]
  refine and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ ?_
  rw [← neg_add, abs_neg]

private lemma sort_take_toFinset {α : Type*} [LinearOrder α] (I : Finset α)
    {r : ℕ} (hr : r < (I.sort (· ≤ ·)).length) :
    ((I.sort (· ≤ ·)).take (r + 1)).toFinset = I.filter (· ≤ (I.sort (· ≤ ·))[r]) := by
  have hmono := I.sortedLT_sort.strictMono_get
  ext x; simp only [List.mem_toFinset, Finset.mem_filter, ← I.mem_sort (· ≤ ·)]
  constructor
  · intro hx
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 hx
    rw [List.length_take] at hi; rw [List.getElem_take] at hix; subst hix
    exact ⟨List.getElem_mem _, hmono.monotone (Fin.mk_le_mk.2 (by omega))⟩
  · rintro ⟨hx, hxr⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hir : i ≤ r := Fin.mk_le_mk.1 (hmono.le_iff_le.1 hxr)
    refine List.mem_iff_getElem.2 ⟨i, ?_, List.getElem_take⟩
    rw [List.length_take]; exact lt_min (Nat.lt_succ_of_le hir) hi

/-- Equivalence between `IsSValid` and prefix bounds along the sorted index list. -/
lemma isSValid_iff_sorted {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) (I : Finset (Fin n)) :
    IsSValid M b s I ↔ |s| ≤ (M : ℤ) ∧
      ∀ (r : ℕ) (_hr : r < (I.sort (· ≤ ·)).length),
        |s + (((I.sort (· ≤ ·)).take (r + 1)).map (rademacherSignInt b)).sum| ≤ (M : ℤ) := by
  refine and_congr_right fun _ ↦ ?_
  have hnodup := I.sort_nodup (· ≤ ·)
  constructor
  · intro h r hr
    have hsum : (((I.sort (· ≤ ·)).take (r + 1)).map (rademacherSignInt b)).sum =
        ∑ j ∈ I.filter (· ≤ (I.sort (· ≤ ·))[r]), rademacherSignInt b j := by
      rw [← sort_take_toFinset I hr, List.sum_toFinset _ hnodup.take]
    rw [hsum]; exact h _ ((I.mem_sort (· ≤ ·)).1 (List.getElem_mem hr))
  · intro h k hk
    obtain ⟨r, hr, hrk⟩ := List.mem_iff_getElem.1 ((I.mem_sort (· ≤ ·)).2 hk)
    have hsum : ∑ j ∈ I.filter (· ≤ k), rademacherSignInt b j =
        (((I.sort (· ≤ ·)).take (r + 1)).map (rademacherSignInt b)).sum := by
      rw [← hrk, ← sort_take_toFinset I hr, List.sum_toFinset _ hnodup.take]
    rw [hsum]; exact h r hr

/-- Maximum cardinality of an `s`-valid subsequence of `b` within `[-M, M]`. -/
@[expose] def maxSValidLen {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) : ℕ :=
  (Finset.univ.filter (IsSValid M b s)).sup Finset.card

/-- Definitional unfolding of `Papers.arxiv_2605_13107.maxSValidLen`. -/
lemma maxSValidLen_def {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) :
    maxSValidLen M b s = (Finset.univ.filter (IsSValid M b s)).sup Finset.card := rfl

/-- Cardinality of any `s`-valid subsequence is bounded by `maxSValidLen`. -/
lemma card_le_maxSValidLen {n : ℕ} {M : ℕ} {b : Fin n → Bool} {s : ℤ} {I : Finset (Fin n)}
    (hI : IsSValid M b s I) :
    I.card ≤ maxSValidLen M b s :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ I, hI⟩)

/-- Existence of an `s`-valid subsequence attaining `maxSValidLen` whenever `|s| ≤ M`. -/
lemma exists_isSValid_card_eq_maxSValidLen {n : ℕ} (M : ℕ) (b : Fin n → Bool) {s : ℤ}
    (hs : |s| ≤ (M : ℤ)) :
    ∃ I : Finset (Fin n), IsSValid M b s I ∧ I.card = maxSValidLen M b s := by
  have hne : (Finset.univ.filter (IsSValid M b s)).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, (isSValid_empty M b s).2 hs⟩⟩
  obtain ⟨I, hImem, hIeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨I, (Finset.mem_filter.1 hImem).2, hIeq.symm⟩

/-- Any `maxSValidLen` is at most the ambient length `n`. -/
lemma maxSValidLen_le {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) :
    maxSValidLen M b s ≤ n :=
  Finset.sup_le fun I _ ↦ by simpa using I.card_le_univ

/-- Sign-and-start symmetry of `maxSValidLen`. -/
@[simp] lemma maxSValidLen_neg {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) :
    maxSValidLen M (fun j ↦ !(b j)) (-s) = maxSValidLen M b s := by
  simp [maxSValidLen, isSValid_neg]

/-! ### Starting-point invariance -/

private lemma sum_rad_le_neg_one {n : ℕ} (b : Fin n → Bool) {S : Finset (Fin n)} {m : Fin n}
    (hm : m ∈ S) (hfalse : ∀ j ∈ S, b j = false) :
    ∑ j ∈ S, rademacherSignInt b j ≤ -1 := by
  rw [← Finset.add_sum_erase S (rademacherSignInt b) hm]
  have hrest : ∑ j ∈ S.erase m, rademacherSignInt b j ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ by simp [rademacherSignInt, hfalse j (Finset.mem_of_mem_erase hj)]
  have hm_val : rademacherSignInt b m = -1 := by simp [rademacherSignInt, hfalse m hm]
  omega

private lemma exists_isSValid_succ_of_isSValid {n : ℕ} (M : ℕ) (b : Fin n → Bool) {t : ℤ}
    (ht0 : 0 ≤ t) (htM : t + 1 ≤ (M : ℤ)) {I : Finset (Fin n)} (hI : IsSValid M b t I) :
    ∃ I' : Finset (Fin n), IsSValid M b (t + 1) I' ∧ I.card ≤ I'.card + 1 := by
  have hbounds : |t + 1| ≤ (M : ℤ) := abs_le.2 ⟨by omega, htM⟩
  let P := I.filter fun j ↦ b j = true
  by_cases hP : P.Nonempty
  · let j₀ := P.min' hP
    have hj₀P : j₀ ∈ P := P.min'_mem hP
    have hj₀I : j₀ ∈ I := (Finset.mem_filter.1 hj₀P).1
    have hj₀b : b j₀ = true := (Finset.mem_filter.1 hj₀P).2
    refine ⟨I.erase j₀, ⟨hbounds, fun k hk ↦ ?_⟩, ?_⟩
    · have hkI : k ∈ I := Finset.mem_of_mem_erase hk
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
      · have hfilt : (I.erase j₀).filter (· ≤ k) = I.filter (· ≤ k) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hjI⟩, hjk⟩ ↦ ⟨hjI, hjk⟩,
            fun ⟨hjI, hjk⟩ ↦ ⟨⟨fun heq ↦ by omega, hjI⟩, hjk⟩⟩
        rw [hfilt]
        have hkmem : k ∈ I.filter (· ≤ k) := Finset.mem_filter.2 ⟨hkI, le_rfl⟩
        have hnonpos : ∑ j ∈ I.filter (· ≤ k), rademacherSignInt b j ≤ -1 := by
          refine sum_rad_le_neg_one b hkmem fun j hj ↦ ?_
          obtain ⟨hjI, hjk⟩ := Finset.mem_filter.1 hj; by_contra htrue
          have hjle : j₀ ≤ j := P.min'_le j (Finset.mem_filter.2
            ⟨hjI, Bool.eq_true_of_not_eq_false htrue⟩)
          omega
        have hvalidk := abs_le.1 (hI.2 k hkI); exact abs_le.2 ⟨by omega, by omega⟩
      · have hfilt : (I.erase j₀).filter (· ≤ k) = (I.filter (· ≤ k)).erase j₀ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        have hj₀mem : j₀ ∈ I.filter (· ≤ k) := Finset.mem_filter.2 ⟨hj₀I, hgt.le⟩
        have hsum : ∑ j ∈ (I.erase j₀).filter (· ≤ k), rademacherSignInt b j =
            (∑ j ∈ I.filter (· ≤ k), rademacherSignInt b j) - 1 := by
          rw [hfilt]
          have hadd := Finset.add_sum_erase (I.filter (· ≤ k)) (rademacherSignInt b) hj₀mem
          have hsign : rademacherSignInt b j₀ = 1 := by simp [rademacherSignInt, hj₀b]
          omega
        rw [hsum]; simpa [add_assoc] using hI.2 k hkI
    · rw [Finset.card_erase_of_mem hj₀I]; omega
  · refine ⟨I, ⟨hbounds, fun k hkI ↦ ?_⟩, by omega⟩
    have hkmem : k ∈ I.filter (· ≤ k) := Finset.mem_filter.2 ⟨hkI, le_rfl⟩
    have hno : ∀ j ∈ I.filter (· ≤ k), b j = false := by
      intro j hj; by_contra htrue
      exact hP ⟨j, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).1,
        Bool.eq_true_of_not_eq_false htrue⟩⟩
    have hnonpos := sum_rad_le_neg_one b hkmem hno
    have hvalidk := abs_le.1 (hI.2 k hkI); exact abs_le.2 ⟨by omega, by omega⟩

private lemma maxSValidLen_le_succ {n : ℕ} (M : ℕ) (b : Fin n → Bool) {t : ℤ}
    (ht0 : 0 ≤ t) (htM : t + 1 ≤ (M : ℤ)) :
    maxSValidLen M b t ≤ maxSValidLen M b (t + 1) + 1 := by
  obtain ⟨I, hI, hIcard⟩ :=
    exists_isSValid_card_eq_maxSValidLen M b (s := t) (abs_le.2 ⟨by omega, by omega⟩)
  obtain ⟨I', hI', hle⟩ := exists_isSValid_succ_of_isSValid M b ht0 htM hI
  have hle' := card_le_maxSValidLen hI'; omega

private lemma maxSValidLen_zero_le_add_of_nat {n : ℕ} (M : ℕ) (b : Fin n → Bool) :
    ∀ k : ℕ, (k : ℤ) ≤ (M : ℤ) → maxSValidLen M b 0 ≤ maxSValidLen M b k + k
  | 0, _ => by simp
  | k + 1, hk => by
    have hstep := maxSValidLen_le_succ M b (Int.natCast_nonneg k) (by omega)
    have hind := maxSValidLen_zero_le_add_of_nat M b k (by omega)
    rw [Nat.cast_add, Nat.cast_one]; omega

/-- Starting-point invariance: shifting the initial position from `0` to `s` reduces the maximum
length of a valid subsequence by at most `|s|`. -/
theorem maxSValidLen_zero_le_add_abs {n : ℕ} (M : ℕ) (b : Fin n → Bool) {s : ℤ}
    (hs : |s| ≤ (M : ℤ)) :
    maxSValidLen M b 0 ≤ maxSValidLen M b s + s.natAbs := by
  rcases le_total 0 s with hs0 | hs0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    simpa using maxSValidLen_zero_le_add_of_nat M b k ((le_abs_self (k : ℤ)).trans hs)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hs0)
    have hkM : (k : ℤ) ≤ (M : ℤ) := by
      rw [← hk]; exact (le_abs_self (-s)).trans (by simpa using hs)
    have hmain := maxSValidLen_zero_le_add_of_nat M (fun j ↦ !(b j)) k hkM
    have h0 : maxSValidLen M (fun j ↦ !(b j)) (0 : ℤ) = maxSValidLen M b 0 := by
      simpa using maxSValidLen_neg M b 0
    rw [← hk, maxSValidLen_neg, h0] at hmain
    have hnat : k = s.natAbs := by omega
    rwa [← hnat]

/-! ### Reflected walk and lexicographic optimality -/

/-- One step of the reflected walk on `[-M, M]`: accepts the step `±1` when it stays in
`[-M, M]`, and otherwise remains at `s`. -/
@[expose] def reflectedStep (M : ℕ) (s : ℤ) (σ : Bool) : ℤ :=
  let step : ℤ := if σ then 1 else -1
  if |s + step| ≤ (M : ℤ) then s + step else s

/-- Definitional unfolding of `Papers.arxiv_2605_13107.reflectedStep`. -/
lemma reflectedStep_def (M : ℕ) (s : ℤ) (σ : Bool) :
    reflectedStep M s σ =
      if |s + (if σ then (1 : ℤ) else -1)| ≤ (M : ℤ) then s + (if σ then (1 : ℤ) else -1) else s :=
  rfl

private lemma abs_reflectedStep_le {M : ℕ} {s : ℤ} (hs : |s| ≤ (M : ℤ)) (σ : Bool) :
    |reflectedStep M s σ| ≤ (M : ℤ) := by
  unfold reflectedStep
  by_cases h : |s + (if σ then (1 : ℤ) else -1)| ≤ (M : ℤ) <;> simp [h, hs]

private lemma reflectedStep_neg (M : ℕ) (s : ℤ) (σ : Bool) :
    reflectedStep M (-s) (!σ) = -reflectedStep M s σ := by
  unfold reflectedStep; cases σ
  · change (if |-s + 1| ≤ (M : ℤ) then -s + 1 else -s) =
      -(if |s + (-1)| ≤ (M : ℤ) then s + (-1) else s)
    rw [show |-s + 1| = |s + (-1)| by rw [← abs_neg (s + (-1))]; congr 1; ring]
    split_ifs <;> ring
  · change (if |-s + (-1)| ≤ (M : ℤ) then -s + (-1) else -s) =
      -(if |s + 1| ≤ (M : ℤ) then s + 1 else s)
    rw [show |-s + (-1)| = |s + 1| by rw [← abs_neg (s + 1)]; congr 1; ring]
    split_ifs <;> ring

private lemma not_accept_iff {M : ℕ} {s : ℤ} (hs : |s| ≤ (M : ℤ)) (σ : Bool) :
    ¬(|s + (if σ then (1 : ℤ) else -1)| ≤ (M : ℤ)) ↔
      (s = (M : ℤ) ∧ σ = true) ∨ (s = -(M : ℤ) ∧ σ = false) := by
  rcases abs_le.1 hs with ⟨h1, h2⟩
  cases σ <;> simp [abs_le] <;> omega

/-- State trajectory of the reflected walk on `[-M, M]` started at `s`. -/
@[expose] def reflectedWalkState {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) :
    Fin (n + 1) → ℤ :=
  Fin.induction s (fun i acc ↦ reflectedStep M acc (b i))

/-- Initial state of `reflectedWalkState` equals `s`. -/
@[simp] lemma reflectedWalkState_zero {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) :
    reflectedWalkState M b s 0 = s := by simp [reflectedWalkState]

/-- Step recurrence for `reflectedWalkState`. -/
@[simp] lemma reflectedWalkState_succ {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) (k : Fin n) :
    reflectedWalkState M b s k.succ =
      reflectedStep M (reflectedWalkState M b s k.castSucc) (b k) := by
  simp [reflectedWalkState]

private lemma abs_reflectedWalkState_le {n : ℕ} {M : ℕ} (b : Fin n → Bool) {s : ℤ}
    (hs : |s| ≤ (M : ℤ)) (i : Fin (n + 1)) :
    |reflectedWalkState M b s i| ≤ (M : ℤ) := by
  induction i using Fin.induction with
  | zero => simpa using hs
  | succ k ih => rw [reflectedWalkState_succ]; exact abs_reflectedStep_le ih (b k)

/-- Sign-and-start negation symmetry of `reflectedWalkState`. -/
@[simp] lemma reflectedWalkState_neg {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) (i : Fin (n + 1)) :
    reflectedWalkState M (fun j ↦ !(b j)) (-s) i = -reflectedWalkState M b s i := by
  induction i using Fin.induction with
  | zero => simp
  | succ k ih => simp [reflectedWalkState_succ, ih, reflectedStep_neg]

/-- The accepted index subsequence produced by the reflected walk on `[-M, M]` started at `s`. -/
@[expose] def reflectedWalkSubseq {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦
    |reflectedWalkState M b s k.castSucc + rademacherSignInt b k| ≤ (M : ℤ)

/-- Membership criterion for `Papers.arxiv_2605_13107.reflectedWalkSubseq`. -/
lemma mem_reflectedWalkSubseq_iff {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) (k : Fin n) :
    k ∈ reflectedWalkSubseq M b s ↔
      |reflectedWalkState M b s k.castSucc + rademacherSignInt b k| ≤ (M : ℤ) := by
  simp [reflectedWalkSubseq]

/-- Sign-and-start negation invariance of `reflectedWalkSubseq`. -/
@[simp] lemma reflectedWalkSubseq_neg {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ) :
    reflectedWalkSubseq M (fun j ↦ !(b j)) (-s) = reflectedWalkSubseq M b s := by
  ext k; simp only [mem_reflectedWalkSubseq_iff, reflectedWalkState_neg, rademacherSignInt_not]
  rw [← neg_add, abs_neg]

/-- Boundary condition characterizing discarded steps in `reflectedWalkSubseq`. -/
lemma not_mem_reflectedWalkSubseq_iff {n : ℕ} {M : ℕ} (b : Fin n → Bool) {s : ℤ}
    (hs : |s| ≤ (M : ℤ)) (k : Fin n) :
    k ∉ reflectedWalkSubseq M b s ↔
      (reflectedWalkState M b s k.castSucc = (M : ℤ) ∧ b k = true) ∨
        (reflectedWalkState M b s k.castSucc = -(M : ℤ) ∧ b k = false) := by
  rw [mem_reflectedWalkSubseq_iff]
  simpa [rademacherSignInt] using not_accept_iff (abs_reflectedWalkState_le b hs k.castSucc) (b k)

private lemma filter_castSucc_lt_succ {n : ℕ} (I : Finset (Fin n)) (k : Fin n) :
    I.filter (fun j : Fin n ↦ j.castSucc < k.succ) =
      if k ∈ I then insert k (I.filter fun j : Fin n ↦ j.castSucc < k.castSucc)
      else I.filter fun j : Fin n ↦ j.castSucc < k.castSucc := by
  split_ifs with hk <;> ext j <;> simp only [Finset.mem_filter, Finset.mem_insert] <;>
    constructor <;> intro h
  · rcases h with ⟨hj, hlt⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with hjlt | hjeq
    · exact Or.inr ⟨hj, hjlt⟩
    · exact Or.inl (Fin.ext (by simpa using hjeq))
  · rcases h with rfl | ⟨hj, hlt⟩
    · exact ⟨hk, Fin.castSucc_lt_succ⟩
    · exact ⟨hj, Nat.lt_succ_of_lt hlt⟩
  · rcases h with ⟨hj, hlt⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with hjlt | hjeq
    · exact ⟨hj, hjlt⟩
    · exact False.elim (hk (Fin.ext (by simpa using hjeq) ▸ hj))
  · exact ⟨h.1, Nat.lt_succ_of_lt h.2⟩

/-- Expresses `reflectedWalkState M b s i` as `s` plus the sum of accepted signs before `i`. -/
lemma reflectedWalkState_eq_add_sum {n : ℕ} (M : ℕ) (b : Fin n → Bool) (s : ℤ)
    (i : Fin (n + 1)) :
    reflectedWalkState M b s i = s +
      ∑ j ∈ (reflectedWalkSubseq M b s).filter fun j : Fin n ↦ j.castSucc < i,
        rademacherSignInt b j := by
  induction i using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [reflectedWalkState_succ, filter_castSucc_lt_succ]
    by_cases hk : k ∈ reflectedWalkSubseq M b s
    · have hk' : |reflectedWalkState M b s k.castSucc + rademacherSignInt b k| ≤ (M : ℤ) :=
        (mem_reflectedWalkSubseq_iff M b s k).1 hk
      have hnot : k ∉ (reflectedWalkSubseq M b s).filter
          fun j : Fin n ↦ j.castSucc < k.castSucc := by simp
      rw [ite_eq_left hk, Finset.sum_insert hnot]
      unfold reflectedStep; dsimp only
      rw [ite_eq_left (by simpa [rademacherSignInt] using hk'), ih]
      change s + (∑ j ∈ (reflectedWalkSubseq M b s).filter
          fun j : Fin n ↦ j.castSucc < k.castSucc, rademacherSignInt b j) +
        rademacherSignInt b k = _
      ring
    · have hk' : ¬(|reflectedWalkState M b s k.castSucc + rademacherSignInt b k| ≤ (M : ℤ)) :=
        mt (mem_reflectedWalkSubseq_iff M b s k).2 hk
      rw [ite_eq_right hk]
      unfold reflectedStep; dsimp only
      rw [ite_eq_right (by simpa [rademacherSignInt] using hk'), ih]

/-- The subsequence produced by the reflected walk started at `s ∈ [-M, M]` is `s`-valid. -/
theorem isSValid_reflectedWalkSubseq {n : ℕ} (M : ℕ) (b : Fin n → Bool) {s : ℤ}
    (hs : |s| ≤ (M : ℤ)) :
    IsSValid M b s (reflectedWalkSubseq M b s) := by
  refine ⟨hs, fun k hk ↦ ?_⟩
  have hfilt : (reflectedWalkSubseq M b s).filter (· ≤ k) =
      insert k ((reflectedWalkSubseq M b s).filter fun j : Fin n ↦ j.castSucc < k.castSucc) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hj, hjk⟩; rcases lt_or_eq_of_le hjk with hlt | rfl
      · exact Or.inr ⟨hj, hlt⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hj, hlt⟩)
      · exact ⟨hk, le_rfl⟩
      · exact ⟨hj, le_of_lt hlt⟩
  have hnot : k ∉ (reflectedWalkSubseq M b s).filter fun j : Fin n ↦ j.castSucc < k.castSucc := by
    simp
  rw [hfilt, Finset.sum_insert hnot]
  have hsum : s + (rademacherSignInt b k +
      ∑ j ∈ (reflectedWalkSubseq M b s).filter fun j ↦ j.castSucc < k.castSucc,
        rademacherSignInt b j) =
      reflectedWalkState M b s k.castSucc + rademacherSignInt b k := by
    rw [reflectedWalkState_eq_add_sum]; ring
  rw [hsum]; exact (mem_reflectedWalkSubseq_iff M b s k).1 hk

/-- Strict lexicographic order on subsequences of `Fin n`, compared as sorted lists. -/
@[expose] def SubseqLexLt {n : ℕ} (I J : Finset (Fin n)) : Prop :=
  List.Lex (· < ·) (I.sort (· ≤ ·)) (J.sort (· ≤ ·))

/-- Definitional unfolding of `Papers.arxiv_2605_13107.SubseqLexLt`. -/
lemma subseqLexLt_def {n : ℕ} (I J : Finset (Fin n)) :
    SubseqLexLt I J ↔ List.Lex (· < ·) (I.sort (· ≤ ·)) (J.sort (· ≤ ·)) := Iff.rfl

private lemma list_lex_sortedLT_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.SortedLT → l₂.SortedLT → l₁.length = l₂.length →
      (List.Lex (· < ·) l₁ l₂ ↔ ∃ k, k ∈ l₁ ∧ k ∉ l₂ ∧ ∀ j < k, j ∈ l₁ ↔ j ∈ l₂)
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen
  | a :: t₁, b :: t₂, h₁, h₂, hlen => by
    have hp₁ := List.pairwise_cons.1 h₁.pairwise
    have hp₂ := List.pairwise_cons.1 h₂.pairwise
    have ht₁ : t₁.SortedLT := hp₁.2.sortedLT
    have ht₂ : t₂.SortedLT := hp₂.2.sortedLT
    have ha_min : ∀ x ∈ t₁, a < x := hp₁.1
    have hb_min : ∀ y ∈ t₂, b < y := hp₂.1
    rcases lt_trichotomy a b with hab | rfl | hba
    · refine ⟨fun _ ↦ ⟨a, by simp, ?_, fun j hj ↦ ?_⟩, fun _ ↦ List.Lex.rel hab⟩
      · simp only [List.mem_cons, not_or]
        exact ⟨hab.ne, fun ha2 ↦ (hab.trans (hb_min a ha2)).false⟩
      · have hj1 : j ∉ a :: t₁ := by
          simp only [List.mem_cons, not_or]; exact ⟨hj.ne, fun h ↦ (hj.trans (ha_min j h)).false⟩
        have hj2 : j ∉ b :: t₂ := by
          simp only [List.mem_cons, not_or]
          exact ⟨(hj.trans hab).ne, fun h ↦ ((hj.trans hab).trans (hb_min j h)).false⟩
        simp [hj1, hj2]
    · rw [List.lex_cons_iff, list_lex_sortedLT_iff ht₁ ht₂ (by simpa using hlen)]
      constructor
      · rintro ⟨k, hk1, hk2, hpref⟩
        refine ⟨k, List.mem_cons_of_mem _ hk1, ?_, fun j hj ↦ ?_⟩
        · simp only [List.mem_cons, not_or]; exact ⟨(ha_min k hk1).ne', hk2⟩
        · rcases lt_trichotomy j a with hja | rfl | haj
          · have hj1 : j ∉ t₁ := fun ht ↦ (hja.trans (ha_min j ht)).false
            have hj2 : j ∉ t₂ := fun ht ↦ (hja.trans (hb_min j ht)).false
            simp [hja.ne, hj1, hj2]
          · simp
          · simpa [haj.ne'] using hpref j hj
      · rintro ⟨k, hk1, hk2, hpref⟩
        simp only [List.mem_cons] at hk1 hk2
        rcases hk1 with rfl | hk1'
        · exact False.elim (hk2 (Or.inl rfl))
        · refine ⟨k, hk1', fun hk2' ↦ hk2 (Or.inr hk2'), fun j hj ↦ ?_⟩
          rcases eq_or_ne j a with hja | hja
          · subst hja
            exact ⟨fun h ↦ False.elim (ha_min j h).false, fun h ↦ False.elim (hb_min j h).false⟩
          · simpa [hja] using hpref j hj
    · refine ⟨fun hlex ↦ ?_, fun ⟨k, hk1, _, hpref⟩ ↦ ?_⟩
      · cases hlex with
        | rel h => exact False.elim (lt_asymm hba h)
        | cons _ => exact False.elim (hba.ne rfl)
      · have hka : a ≤ k :=
          (List.mem_cons.1 hk1).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (ha_min k h).le)
        rcases List.mem_cons.1 ((hpref b (hba.trans_le hka)).2 (by simp)) with rfl | hb1'
        · exact False.elim (hba.ne rfl)
        · exact False.elim (lt_asymm hba (ha_min b hb1'))

/-- Equivalence between `SubseqLexLt I J` and the smallest distinguishing element in `I \ J`. -/
lemma subseqLexLt_iff_exists_diff {n : ℕ} {I J : Finset (Fin n)} (hcard : I.card = J.card) :
    SubseqLexLt I J ↔ ∃ k ∈ I \ J, ∀ j < k, j ∈ I ↔ j ∈ J := by
  have hlen : (I.sort (· ≤ ·)).length = (J.sort (· ≤ ·)).length := by simp [hcard]
  rw [subseqLexLt_def, list_lex_sortedLT_iff (I.sortedLT_sort) (J.sortedLT_sort) hlen]
  simp only [Finset.mem_sort, Finset.mem_sdiff]
  exact ⟨fun ⟨k, hk1, hk2, h⟩ ↦ ⟨k, ⟨hk1, hk2⟩, h⟩, fun ⟨k, ⟨hk1, hk2⟩, h⟩ ↦ ⟨k, hk1, hk2, h⟩⟩

private lemma prefix_sum_abs_le_of_isSValid {n : ℕ} {M : ℕ} {b : Fin n → Bool} {s : ℤ}
    {I : Finset (Fin n)} (hI : IsSValid M b s I) (k : Fin n) :
    |s + ∑ j ∈ I.filter (· < k), rademacherSignInt b j| ≤ (M : ℤ) := by
  by_cases hP : (I.filter (· < k)).Nonempty
  · let m := (I.filter (· < k)).max' hP
    have hmP : m ∈ I.filter (· < k) := Finset.max'_mem _ hP
    have hmfilt : I.filter (· ≤ m) = I.filter (· < k) := by
      ext j; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hjI, hjm⟩ ↦ ⟨hjI, hjm.trans_lt (Finset.mem_filter.1 hmP).2⟩,
        fun ⟨hjI, hjk⟩ ↦ ⟨hjI, Finset.le_max' (I.filter (· < k)) j
          (Finset.mem_filter.2 ⟨hjI, hjk⟩)⟩⟩
    rw [← hmfilt]; exact hI.2 m (Finset.mem_filter.1 hmP).1
  · rw [Finset.not_nonempty_iff_eq_empty.1 hP]; simpa using hI.1

private lemma filter_le_insert_erase_lt {α : Type*} [LinearOrder α] {I : Finset α}
    {k j₀ r : α} (hkj : k < j₀) (hrk : r < k) :
    (insert k (I.erase j₀)).filter (· ≤ r) = I.filter (· ≤ r) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
  exact ⟨fun ⟨h, hjr⟩ ↦ h.elim (fun heq ↦ False.elim (hrk.not_ge (heq ▸ hjr))) fun ⟨_, hjI⟩ ↦
      ⟨hjI, hjr⟩,
    fun ⟨hjI, hjr⟩ ↦ ⟨Or.inr ⟨fun hj ↦ (hkj.trans_le ((hj ▸ hjr).trans hrk.le)).false, hjI⟩, hjr⟩⟩

private lemma filter_le_insert_erase_eq {α : Type*} [LinearOrder α] {I : Finset α}
    {k j₀ : α} (hkI : k ∉ I) (hkj : k < j₀) :
    (insert k (I.erase j₀)).filter (· ≤ k) = insert k (I.filter (· < k)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
  exact ⟨fun ⟨h, hjk⟩ ↦ h.imp id
      (fun ⟨_, hjI⟩ ↦ ⟨hjI, lt_of_le_of_ne hjk (fun heq ↦ hkI (heq ▸ hjI))⟩),
    fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ le_rfl⟩) fun ⟨hjI, hjk⟩ ↦
      ⟨Or.inr ⟨fun hj ↦ (hkj.trans (hj ▸ hjk)).false, hjI⟩, hjk.le⟩⟩

private lemma filter_le_insert_erase_mid {α : Type*} [LinearOrder α] {I : Finset α}
    {k j₀ r : α} (hkr : k < r) (hrj : r < j₀) :
    (insert k (I.erase j₀)).filter (· ≤ r) = insert k (I.filter (· ≤ r)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
  exact ⟨fun ⟨h, hjr⟩ ↦ h.elim Or.inl fun ⟨_, hjI⟩ ↦ Or.inr ⟨hjI, hjr⟩,
    fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ hkr.le⟩) fun ⟨hjI, hjr⟩ ↦
      ⟨Or.inr ⟨fun hj ↦ (hrj.trans_le (hj ▸ hjr)).false, hjI⟩, hjr⟩⟩

private lemma filter_le_insert_erase_gt {α : Type*} [LinearOrder α] {I : Finset α}
    {k j₀ r : α} (hkr : k < r) :
    (insert k (I.erase j₀)).filter (· ≤ r) = insert k ((I.filter (· ≤ r)).erase j₀) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
  exact ⟨fun ⟨h, hjr⟩ ↦ h.elim Or.inl fun ⟨hne, hjI⟩ ↦ Or.inr ⟨hne, hjI, hjr⟩,
    fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ hkr.le⟩) fun ⟨hne, hjI, hjr⟩ ↦
      ⟨Or.inr ⟨hne, hjI⟩, hjr⟩⟩

private lemma valid_mid_step_after_pos_insert {n : ℕ} {M : ℕ} {b : Fin n → Bool} {s : ℤ}
    {I I' : Finset (Fin n)} (hI : IsSValid M b s I) {k r : Fin n} (hkI : k ∉ I) (hrI : r ∈ I)
    (hkr : k < r) (hbk : b k = true)
    (hno : ∀ j ∈ I.filter (fun j ↦ k < j ∧ j ≤ r), b j = false)
    (hfilt : I'.filter (· ≤ r) = insert k (I.filter (· ≤ r))) :
    |s + ∑ j ∈ I'.filter (· ≤ r), rademacherSignInt b j| ≤ (M : ℤ) := by
  have hknot : k ∉ I.filter (· ≤ r) := fun h ↦ hkI (Finset.mem_filter.1 h).1
  rw [hfilt, Finset.sum_insert hknot,
    show rademacherSignInt b k = 1 by simp [rademacherSignInt, hbk]]
  have hsplit : I.filter (· ≤ r) = I.filter (· < k) ∪ I.filter (fun j ↦ k < j ∧ j ≤ r) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hjI, hjr⟩ ↦ (lt_trichotomy j k).elim (fun h ↦ Or.inl ⟨hjI, h⟩)
        (fun h ↦ h.elim (fun heq ↦ False.elim (hkI (heq ▸ hjI))) fun h ↦ Or.inr ⟨hjI, h, hjr⟩),
      fun h ↦ h.elim (fun ⟨hjI, hjk⟩ ↦ ⟨hjI, (hjk.trans hkr).le⟩)
        fun ⟨hjI, _, hjr⟩ ↦ ⟨hjI, hjr⟩⟩
  have hdisj : Disjoint (I.filter (· < k)) (I.filter (fun j ↦ k < j ∧ j ≤ r)) :=
    Finset.disjoint_left.2 fun _ hj1 hj2 ↦
      lt_asymm (Finset.mem_filter.1 hj1).2 (Finset.mem_filter.1 hj2).2.1
  have hmid_nonpos :=
    sum_rad_le_neg_one b (Finset.mem_filter.2 ⟨hrI, hkr, le_rfl⟩ :
      r ∈ I.filter (fun j ↦ k < j ∧ j ≤ r)) hno
  have hsum_r : ∑ j ∈ I.filter (· ≤ r), rademacherSignInt b j =
      (∑ j ∈ I.filter (· < k), rademacherSignInt b j) +
        ∑ j ∈ I.filter (fun j ↦ k < j ∧ j ≤ r), rademacherSignInt b j := by
    rw [hsplit, Finset.sum_union hdisj]
  have hvalidr := abs_le.1 (hI.2 r hrI)
  have hS_le := abs_le.1 (prefix_sum_abs_le_of_isSValid hI k)
  rw [hsum_r] at hvalidr
  exact abs_le.2 ⟨by omega, by omega⟩

private lemma valid_insert_k_at_k {n : ℕ} {M : ℕ} {b : Fin n → Bool} {s : ℤ}
    {I I' : Finset (Fin n)} {k : Fin n} (hbk : b k = true)
    (hstep : |s + ∑ j ∈ I.filter (· < k), rademacherSignInt b j + 1| ≤ (M : ℤ))
    (hfilt : I'.filter (· ≤ k) = insert k (I.filter (· < k))) :
    |s + ∑ j ∈ I'.filter (· ≤ k), rademacherSignInt b j| ≤ (M : ℤ) := by
  have hknot : k ∉ I.filter (· < k) := by simp
  rw [hfilt, Finset.sum_insert hknot,
    show rademacherSignInt b k = 1 by simp [rademacherSignInt, hbk]]
  simpa [add_assoc, add_comm, add_left_comm] using hstep

private lemma mem_of_lex_min_longest_pos {n : ℕ} {M : ℕ} {b : Fin n → Bool} {s : ℤ}
    {I : Finset (Fin n)} (hI : IsSValid M b s I) (hIlen : I.card = maxSValidLen M b s)
    (hmin : ∀ J : Finset (Fin n), IsSValid M b s J → J.card = maxSValidLen M b s →
      J ≠ I → SubseqLexLt I J)
    {k : Fin n} (hbk : b k = true)
    (hstep : |s + ∑ j ∈ I.filter (· < k), rademacherSignInt b j + 1| ≤ (M : ℤ)) :
    k ∈ I := by
  by_contra hkI
  let P := I.filter fun j ↦ k < j ∧ b j = true
  by_cases hP : P.Nonempty
  · let j₀ := P.min' hP
    have hj₀P : j₀ ∈ P := P.min'_mem hP
    have hj₀I : j₀ ∈ I := (Finset.mem_filter.1 hj₀P).1
    have hkj₀ : k < j₀ := (Finset.mem_filter.1 hj₀P).2.1
    have hj₀b : b j₀ = true := (Finset.mem_filter.1 hj₀P).2.2
    let I' := insert k (I.erase j₀)
    have hkn : k ∉ I.erase j₀ := fun h ↦ hkI (Finset.mem_of_mem_erase h)
    have hI'card : I'.card = maxSValidLen M b s := by
      rw [Finset.card_insert_of_notMem hkn, Finset.card_erase_of_mem hj₀I]
      have hpos : 0 < I.card := Finset.card_pos.2 ⟨j₀, hj₀I⟩; omega
    have hI'valid : IsSValid M b s I' := by
      refine ⟨hI.1, fun r hr ↦ ?_⟩
      rcases lt_trichotomy r k with hrk | rfl | hkr
      · have hrI : r ∈ I := (Finset.mem_insert.1 hr).elim
          (fun h ↦ False.elim (lt_asymm (h ▸ hrk) hrk)) Finset.mem_of_mem_erase
        rw [filter_le_insert_erase_lt hkj₀ hrk]; exact hI.2 r hrI
      · exact valid_insert_k_at_k hbk hstep (filter_le_insert_erase_eq hkI hkj₀)
      · have hrI : r ∈ I := (Finset.mem_insert.1 hr).elim
          (fun h ↦ False.elim (lt_asymm (h ▸ hkr) hkr)) Finset.mem_of_mem_erase
        have hrj₀ne : r ≠ j₀ := by
          intro h; rcases Finset.mem_insert.1 hr with rfl | hr'
          · exact hkj₀.ne h
          · exact (Finset.notMem_erase j₀ I) (h ▸ hr')
        rcases lt_or_gt_of_ne hrj₀ne with hrj₀ | hj₀r
        · refine valid_mid_step_after_pos_insert hI hkI hrI hkr hbk (fun j hj ↦ ?_)
            (filter_le_insert_erase_mid hkr hrj₀)
          obtain ⟨hjI, hkj, hjr⟩ := Finset.mem_filter.1 hj; by_contra htrue
          have hjle : j₀ ≤ j := P.min'_le j (Finset.mem_filter.2
            ⟨hjI, hkj, Bool.eq_true_of_not_eq_false htrue⟩)
          exact (hjle.trans hjr).not_gt hrj₀
        · have hknot : k ∉ (I.filter (· ≤ r)).erase j₀ :=
            fun h ↦ hkI (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).1
          have hj₀mem : j₀ ∈ I.filter (· ≤ r) := Finset.mem_filter.2 ⟨hj₀I, hj₀r.le⟩
          have hsum : ∑ j ∈ I'.filter (· ≤ r), rademacherSignInt b j =
              ∑ j ∈ I.filter (· ≤ r), rademacherSignInt b j := by
            rw [filter_le_insert_erase_gt hkr, Finset.sum_insert hknot]
            have hadd := Finset.add_sum_erase (I.filter (· ≤ r)) (rademacherSignInt b) hj₀mem
            have hkrad : rademacherSignInt b k = 1 := by simp [rademacherSignInt, hbk]
            have hj₀rad : rademacherSignInt b j₀ = 1 := by simp [rademacherSignInt, hj₀b]
            omega
          rw [hsum]; exact hI.2 r hrI
    have hne : I' ≠ I := fun heq ↦ hkI (heq ▸ Finset.mem_insert_self k _)
    have hlex1 : SubseqLexLt I' I := by
      rw [subseqLexLt_iff_exists_diff (hI'card.trans hIlen.symm)]
      refine ⟨k, Finset.mem_sdiff.2 ⟨Finset.mem_insert_self k _, hkI⟩, fun j hj ↦ ?_⟩
      simp only [I', Finset.mem_insert, Finset.mem_erase, hj.ne, false_or]
      simp [(hj.trans hkj₀).ne]
    have h1 : I'.sort (· ≤ ·) < I.sort (· ≤ ·) := (List.lt_iff_lex_lt _ _).2 hlex1
    have h2 : I.sort (· ≤ ·) < I'.sort (· ≤ ·) :=
      (List.lt_iff_lex_lt _ _).2 (hmin I' hI'valid hI'card hne)
    exact lt_asymm h1 h2
  · let I' := insert k I
    have hI'valid : IsSValid M b s I' := by
      refine ⟨hI.1, fun r hr ↦ ?_⟩
      rcases lt_trichotomy r k with hrk | rfl | hkr
      · have hrI : r ∈ I := (Finset.mem_insert.1 hr).elim
          (fun h ↦ False.elim (lt_asymm (h ▸ hrk) hrk)) id
        have hfilt : I'.filter (· ≤ r) = I.filter (· ≤ r) := by
          ext j; simp only [I', Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h, hjr⟩ ↦ ⟨h.elim (fun heq ↦ False.elim (hrk.not_ge (heq ▸ hjr))) id, hjr⟩,
            fun ⟨hjI, hjr⟩ ↦ ⟨Or.inr hjI, hjr⟩⟩
        rw [hfilt]; exact hI.2 r hrI
      · refine valid_insert_k_at_k hbk hstep ?_
        ext j; simp only [I', Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h, hjk⟩ ↦ h.imp id
            (fun hjI ↦ ⟨hjI, lt_of_le_of_ne hjk (fun h' ↦ hkI (h' ▸ hjI))⟩),
          fun h ↦ h.elim (fun h' ↦ ⟨Or.inl h', h' ▸ le_rfl⟩) fun ⟨hjI, hjk⟩ ↦ ⟨Or.inr hjI, hjk.le⟩⟩
      · have hrI : r ∈ I := (Finset.mem_insert.1 hr).elim
          (fun h ↦ False.elim (lt_asymm (h ▸ hkr) hkr)) id
        refine valid_mid_step_after_pos_insert hI hkI hrI hkr hbk (fun j hj ↦ ?_) ?_
        · obtain ⟨hjI, hkj, _⟩ := Finset.mem_filter.1 hj; by_contra htrue
          exact hP ⟨j, Finset.mem_filter.2 ⟨hjI, hkj, Bool.eq_true_of_not_eq_false htrue⟩⟩
        · ext j; simp only [I', Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h, hjr⟩ ↦ h.imp id (fun hjI ↦ ⟨hjI, hjr⟩),
            fun h ↦ h.elim (fun h' ↦ ⟨Or.inl h', h' ▸ hkr.le⟩) fun ⟨hjI, hjr⟩ ↦ ⟨Or.inr hjI, hjr⟩⟩
    have hcard_le := card_le_maxSValidLen hI'valid
    rw [Finset.card_insert_of_notMem hkI, hIlen] at hcard_le; omega

private lemma mem_of_lex_min_longest {n : ℕ} {M : ℕ} {b : Fin n → Bool} {s : ℤ}
    {I : Finset (Fin n)} (hI : IsSValid M b s I) (hIlen : I.card = maxSValidLen M b s)
    (hmin : ∀ J : Finset (Fin n), IsSValid M b s J → J.card = maxSValidLen M b s →
      J ≠ I → SubseqLexLt I J)
    {k : Fin n}
    (hstep : |s + ∑ j ∈ I.filter (· < k), rademacherSignInt b j + rademacherSignInt b k| ≤
      (M : ℤ)) :
    k ∈ I := by
  cases hbk : b k
  · have hstep' : |(-s) + ∑ j ∈ I.filter (· < k), rademacherSignInt (fun i ↦ !(b i)) j + 1| ≤
        (M : ℤ) := by
      have hkrad : rademacherSignInt b k = -1 := by simp [rademacherSignInt, hbk]
      simp only [rademacherSignInt_not, Finset.sum_neg_distrib]
      rw [show -s + -∑ j ∈ I.filter (· < k), rademacherSignInt b j + 1 =
        -(s + ∑ j ∈ I.filter (· < k), rademacherSignInt b j + (-1)) by ring, abs_neg]
      simpa [hkrad] using hstep
    refine mem_of_lex_min_longest_pos (b := fun i ↦ !(b i)) (s := -s)
      ((isSValid_neg M b s I).2 hI) (by rw [maxSValidLen_neg, hIlen]) ?_ (by simp [hbk]) hstep'
    intro J hJ hJlen hne; rw [maxSValidLen_neg] at hJlen
    exact hmin J ((isSValid_neg M b s J).1 hJ) hJlen hne
  · have hkrad : rademacherSignInt b k = 1 := by simp [rademacherSignInt, hbk]
    rw [hkrad] at hstep; exact mem_of_lex_min_longest_pos hI hIlen hmin hbk hstep

/-- Optimality of the reflected walk: for any `s ∈ [-M, M]`, the reflected walk started at `s`
produces the lexicographically smallest among all longest `s`-valid subsequences. -/
theorem reflectedWalkSubseq_is_lex_min_longest {n : ℕ} (M : ℕ) (b : Fin n → Bool) {s : ℤ}
    (hs : |s| ≤ (M : ℤ)) :
    IsSValid M b s (reflectedWalkSubseq M b s) ∧
      (reflectedWalkSubseq M b s).card = maxSValidLen M b s ∧
      ∀ I : Finset (Fin n), IsSValid M b s I → I.card = maxSValidLen M b s →
        I ≠ reflectedWalkSubseq M b s → SubseqLexLt (reflectedWalkSubseq M b s) I := by
  let Sset := Finset.univ.filter fun I : Finset (Fin n) ↦
    IsSValid M b s I ∧ I.card = maxSValidLen M b s
  obtain ⟨I₀, hI₀valid, hI₀len⟩ := exists_isSValid_card_eq_maxSValidLen M b hs
  obtain ⟨I, hImem, hImin⟩ := Finset.exists_min_image Sset (fun J ↦ J.sort (· ≤ ·))
    ⟨I₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hI₀valid, hI₀len⟩⟩
  have hIvalid : IsSValid M b s I := (Finset.mem_filter.1 hImem).2.1
  have hIlen : I.card = maxSValidLen M b s := (Finset.mem_filter.1 hImem).2.2
  have hmin : ∀ J : Finset (Fin n), IsSValid M b s J → J.card = maxSValidLen M b s →
      J ≠ I → SubseqLexLt I J := fun J hJvalid hJlen hJI ↦
    (List.lt_iff_lex_lt _ _).1 (lt_of_le_of_ne
      (hImin J (Finset.mem_filter.2 ⟨Finset.mem_univ _, hJvalid, hJlen⟩))
      fun heq ↦ hJI.symm (by simpa using congr_arg List.toFinset heq))
  have hpref : ∀ m ≤ n, ∀ j : Fin n, j.1 < m → (j ∈ I ↔ j ∈ reflectedWalkSubseq M b s) := by
    intro m; induction m with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hm j hj
      have hlt_eq : ∀ k : Fin n, k.1 ≤ m →
          I.filter (· < k) = (reflectedWalkSubseq M b s).filter (· < k) := by
        intro k hk; ext r; simp only [Finset.mem_filter, Fin.lt_def]
        exact and_congr_left fun hr ↦ ih (by omega) r (lt_of_lt_of_le hr hk)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjm | hjeq
      · exact ih (by omega) j hjm
      · let k : Fin n := ⟨m, by omega⟩
        rw [show j = k from Fin.ext hjeq]
        have hsum_eq : s + ∑ r ∈ I.filter (· < k), rademacherSignInt b r =
            reflectedWalkState M b s k.castSucc := by
          rw [hlt_eq k le_rfl, reflectedWalkState_eq_add_sum]; congr 2
        constructor
        · intro hkI; rw [mem_reflectedWalkSubseq_iff, ← hsum_eq]
          have hfilt : I.filter (· ≤ k) = insert k (I.filter (· < k)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨hrI, hrk⟩ ↦ (lt_or_eq_of_le hrk).elim (fun h ↦ Or.inr ⟨hrI, h⟩) Or.inl,
              fun h ↦ h.elim (fun h' ↦ ⟨h' ▸ hkI, h' ▸ le_rfl⟩) fun ⟨hrI, hlt⟩ ↦ ⟨hrI, hlt.le⟩⟩
          have hvalidk := hIvalid.2 k hkI
          rw [hfilt, Finset.sum_insert (by simp)] at hvalidk
          simpa [add_assoc, add_comm, add_left_comm] using hvalidk
        · intro hkR; rw [mem_reflectedWalkSubseq_iff, ← hsum_eq] at hkR
          exact mem_of_lex_min_longest hIvalid hIlen hmin hkR
  have hIeq : I = reflectedWalkSubseq M b s := by ext j; exact hpref n le_rfl j j.2
  subst hIeq; exact ⟨hIvalid, hIlen, hmin⟩

/-! ### Stationarity and finite-sum lower bound -/

private lemma reflectedStep_true_preimage_card (M : ℕ) (hM : 0 < M) {y : ℤ}
    (hy : y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) :
    ∑ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (if reflectedStep M s true = y then (1 : ℕ) else 0) =
      if y = -(M : ℤ) then 0 else if y = (M : ℤ) then 2 else 1 := by
  simp only [Finset.mem_Icc] at hy
  have hstep : ∀ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      reflectedStep M s true = if s = (M : ℤ) then (M : ℤ) else s + 1 := by
    intro s hs; simp only [Finset.mem_Icc] at hs
    have hdef : reflectedStep M s true = if |s + 1| ≤ (M : ℤ) then s + 1 else s := rfl
    rw [hdef]
    by_cases h : |s + 1| ≤ (M : ℤ)
    · rw [ite_eq_left h]; rcases abs_le.1 h with ⟨_, _⟩; split_ifs <;> omega
    · rw [ite_eq_right h]; rw [abs_le, not_and_or, not_le, not_le] at h; split_ifs <;> omega
  rw [Finset.sum_congr rfl fun s hs ↦ by rw [hstep s hs]]
  split_ifs with hyneg hypos
  · subst hyneg; refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs; split_ifs <;> omega
  · subst hypos
    have hsplit : ∑ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (if (if s = (M : ℤ) then (M : ℤ) else s + 1) = (M : ℤ) then (1 : ℕ) else 0) =
        ∑ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ((if s = (M : ℤ) - 1 then (1 : ℕ) else 0) + if s = (M : ℤ) then 1 else 0) :=
      Finset.sum_congr rfl fun s hs ↦ by simp only [Finset.mem_Icc] at hs; split_ifs <;> omega
    rw [hsplit, Finset.sum_add_distrib]
    have h1 : (M : ℤ) - 1 ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have h2 : (M : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    simp [Finset.sum_ite_eq', h1, h2]
  · have hy1 : y - 1 ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have heq : ∀ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (if (if s = (M : ℤ) then (M : ℤ) else s + 1) = y then (1 : ℕ) else 0) =
          if s = y - 1 then 1 else 0 := fun s hs ↦ by
      simp only [Finset.mem_Icc] at hs; split_ifs <;> omega
    rw [Finset.sum_congr rfl heq]; simp [Finset.sum_ite_eq', hy1]

/-- Combinatorial two-preimage invariance of the reflected walk transition on `[-M, M] ∩ ℤ`. -/
theorem reflectedStep_preimage_card (M : ℕ) {y : ℤ}
    (hy : y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) :
    ∑ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ σ : Bool,
      (if reflectedStep M s σ = y then (1 : ℕ) else 0) = 2 := by
  by_cases hM : M = 0
  · subst hM
    have hy0 : y = 0 := by simp only [Finset.mem_Icc, Nat.cast_zero, neg_zero] at hy; omega
    subst hy0
    have hIcc : Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ) = {0} := by
      ext z; simp only [Finset.mem_Icc, Nat.cast_zero, neg_zero, Finset.mem_singleton]; omega
    rw [hIcc]; simp [reflectedStep]
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    have hswap : ∑ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ σ : Bool,
        (if reflectedStep M s σ = y then (1 : ℕ) else 0) =
        (∑ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (if reflectedStep M s true = y then (1 : ℕ) else 0)) +
        ∑ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (if reflectedStep M s false = y then (1 : ℕ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Fintype.sum_bool, add_comm]
    have hfalse : ∑ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (if reflectedStep M s false = y then (1 : ℕ) else 0) =
        ∑ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (if reflectedStep M s true = -y then (1 : ℕ) else 0) := by
      refine Finset.sum_bij (fun s _ ↦ -s)
        (fun s hs ↦ by simp only [Finset.mem_Icc] at hs ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun s hs ↦ ⟨-s, by simp only [Finset.mem_Icc] at hs ⊢; omega, by ring⟩) fun s _ ↦ ?_
      have hneg := reflectedStep_neg M (-s) true
      simp only [Bool.not_true, neg_neg] at hneg
      rw [hneg]; split_ifs with h1 h2 <;> omega
    have hny : -y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by simp only [Finset.mem_Icc] at hy ⊢; omega
    rw [hswap, hfalse, reflectedStep_true_preimage_card M hMpos hy,
      reflectedStep_true_preimage_card M hMpos hny]
    simp only [Finset.mem_Icc] at hy; split_ifs <;> omega

private def splitBoolEquiv {n : ℕ} (k : Fin n) :
    (Bool × ({j : Fin n // j ≠ k} → Bool)) ≃ (Fin n → Bool) where
  toFun p j := if h : j = k then p.1 else p.2 ⟨j, h⟩
  invFun b := (b k, fun j ↦ b j.1)
  left_inv p := Prod.ext (by simp) (funext fun x ↦ by simp [x.2])
  right_inv b := by ext j; by_cases h : j = k <;> simp [h]

private lemma reflectedWalkState_castSucc_splitBool {n : ℕ} (M : ℕ) (k : Fin n)
    (σ : Bool) (g : {j : Fin n // j ≠ k} → Bool) (s₀ : ℤ) :
    reflectedWalkState M (splitBoolEquiv k (σ, g)) s₀ k.castSucc =
      reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc := by
  have hgen : ∀ (i : Fin (n + 1)), i.1 ≤ k.1 →
      reflectedWalkState M (splitBoolEquiv k (σ, g)) s₀ i =
        reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ i := by
    intro i; induction i using Fin.induction with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hrk : r.1 < k.1 := Nat.lt_of_succ_le hr
      have hrne : r ≠ k := fun h ↦ hrk.ne (congr_arg Fin.val h)
      rw [reflectedWalkState_succ, reflectedWalkState_succ, ih (Nat.le_of_lt hrk)]
      simp [splitBoolEquiv, hrne]
  exact hgen k.castSucc le_rfl

private lemma reflectedWalkState_uniform_count_split {n : ℕ} (M : ℕ) (k : Fin n)
    (hih : ∀ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
        (if reflectedWalkState M b s₀ k.castSucc = y then (1 : ℕ) else 0) = 2 ^ n)
    {x : ℤ} (hx : x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) :
    ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ g : {j : Fin n // j ≠ k} → Bool,
      (if reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = x
        then (1 : ℕ) else 0) = 2 ^ (n - 1) := by
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) k.2)
  have hrew : ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
      (if reflectedWalkState M b s₀ k.castSucc = x then (1 : ℕ) else 0) =
      2 * ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ g : {j : Fin n // j ≠ k} → Bool,
        (if reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = x
          then (1 : ℕ) else 0) := by
    calc
      _ = ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ p : Bool × ({j : Fin n // j ≠ k} → Bool),
            (if reflectedWalkState M (splitBoolEquiv k p) s₀ k.castSucc = x then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ (Fintype.sum_equiv (splitBoolEquiv k) _ _ fun _ ↦ rfl).symm
      _ = ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ _σ : Bool, ∑ g : {j : Fin n // j ≠ k} → Bool,
            (if reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = x
              then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun s₀ _ ↦ ?_; rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [reflectedWalkState_castSucc_splitBool]
      _ = 2 * _ := by simp [Finset.mul_sum]
  rw [hih x hx] at hrew
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
  omega

private lemma reflectedWalkState_uniform_count_aux {n : ℕ} (M : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) {y : ℤ}, y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) →
      ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
        (if reflectedWalkState M b s₀ ⟨m, Nat.lt_succ_of_le hm⟩ = y then (1 : ℕ) else 0) = 2 ^ n
  | 0, _, y, hy => by
    have hsum_b : ∀ s₀ : ℤ, ∑ _b : Fin n → Bool, (if s₀ = y then (1 : ℕ) else 0) =
        if s₀ = y then 2 ^ n else 0 := fun s₀ ↦ by split_ifs <;> simp
    simp only [Fin.zero_eta, reflectedWalkState_zero, hsum_b, Finset.sum_ite_eq', hy, ↓reduceIte]
  | m + 1, hm, y, hy => by
    let k : Fin n := ⟨m, hm⟩
    have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le m) hm)
    have hih : ∀ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
          (if reflectedWalkState M b s₀ k.castSucc = x then (1 : ℕ) else 0) = 2 ^ n :=
      fun _ hx ↦ reflectedWalkState_uniform_count_aux M m (Nat.le_of_lt hm) hx
    have hsplit_ih : ∀ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ g : {j : Fin n // j ≠ k} → Bool,
          (if reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = x
            then (1 : ℕ) else 0) = 2 ^ (n - 1) :=
      fun _ hx ↦ reflectedWalkState_uniform_count_split M k hih hx
    have hsucc_eq :
        ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
          (if reflectedWalkState M b s₀ ⟨m + 1, Nat.lt_succ_of_le hm⟩ = y then (1 : ℕ) else 0) =
        ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ g : {j : Fin n // j ≠ k} → Bool, ∑ σ : Bool,
          (if reflectedStep M
            (reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc) σ = y
            then (1 : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
      rw [← Fintype.sum_equiv (splitBoolEquiv k) _ _ fun _ ↦ rfl, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      change (if reflectedWalkState M (splitBoolEquiv k (σ, g)) s₀ k.succ = y then 1 else 0) = _
      rw [reflectedWalkState_succ, reflectedWalkState_castSucc_splitBool]; simp [splitBoolEquiv]
    have hpart : ∀ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ g : {j : Fin n // j ≠ k} → Bool,
        (∑ σ : Bool, if reflectedStep M
            (reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc) σ = y
            then (1 : ℕ) else 0) =
        ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (if reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = x then 1 else 0) *
            ∑ σ : Bool, (if reflectedStep M x σ = y then (1 : ℕ) else 0) := by
      intro s₀ hs₀ g
      have hmem : reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc ∈
          Finset.Icc (-(M : ℤ)) (M : ℤ) :=
        Finset.mem_Icc.2
          (abs_le.1 (abs_reflectedWalkState_le _ (abs_le.2 (Finset.mem_Icc.1 hs₀)) _))
      symm; rw [Finset.sum_eq_single_of_mem _ hmem]
      · simp
      · intro x _ hxne; simp [Ne.symm hxne]
    calc
      _ = ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ g : {j : Fin n // j ≠ k} → Bool,
            ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              (if reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = x
                then (1 : ℕ) else 0) *
                ∑ σ : Bool, (if reflectedStep M x σ = y then (1 : ℕ) else 0) := by
          rw [hsucc_eq]
          exact Finset.sum_congr rfl fun s₀ hs₀ ↦ Finset.sum_congr rfl fun g _ ↦ hpart s₀ hs₀ g
      _ = ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ∑ g : {j : Fin n // j ≠ k} → Bool,
              (if reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = x
                then (1 : ℕ) else 0) *
                ∑ σ : Bool, (if reflectedStep M x σ = y then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ g : {j : Fin n // j ≠ k} → Bool,
              (if reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = x
                then (1 : ℕ) else 0)) *
              ∑ σ : Bool, (if reflectedStep M x σ = y then (1 : ℕ) else 0) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.sum_mul]
      _ = 2 ^ (n - 1) * ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ∑ σ : Bool, (if reflectedStep M x σ = y then (1 : ℕ) else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx ↦ by rw [hsplit_ih x hx]
      _ = 2 ^ n := by
          rw [reflectedStep_preimage_card M hy, mul_comm, ← pow_succ', Nat.sub_add_cancel hn1]

/-- Uniform stationarity: at every step `k`, every state in `[-M, M] ∩ ℤ` occurs `2 ^ n` times
across all `(s₀, b) ∈ ([-M, M] ∩ ℤ) × (Fin n → Bool)`. -/
theorem reflectedWalkState_uniform_count {n : ℕ} (M : ℕ) (k : Fin (n + 1)) {y : ℤ}
    (hy : y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) :
    ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
      (if reflectedWalkState M b s₀ k = y then (1 : ℕ) else 0) = 2 ^ n :=
  reflectedWalkState_uniform_count_aux M k.1 (Nat.lt_succ_iff.1 k.2) hy

private lemma card_Icc_neg_nat (M : ℕ) :
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by rw [Int.card_Icc]; omega

private lemma reflectedWalk_discard_count_at_step {n : ℕ} (M : ℕ) (k : Fin n) :
    ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
      (if k ∉ reflectedWalkSubseq M b s₀ then (1 : ℕ) else 0) = 2 ^ n := by
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) k.2)
  have hih : ∀ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
        (if reflectedWalkState M b s₀ k.castSucc = y then (1 : ℕ) else 0) = 2 ^ n :=
    fun _ hy ↦ reflectedWalkState_uniform_count M k.castSucc hy
  have hsplit := fun {x : ℤ} (hx : x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) ↦
    reflectedWalkState_uniform_count_split M k hih hx
  have hMmem : (M : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have hnMmem : -(M : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hrew : ∀ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ b : Fin n → Bool, (if k ∉ reflectedWalkSubseq M b s₀ then (1 : ℕ) else 0) =
      ∑ g : {j : Fin n // j ≠ k} → Bool,
        ((if reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = (M : ℤ)
            then (1 : ℕ) else 0) +
          (if reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = -(M : ℤ)
            then (1 : ℕ) else 0)) := by
    intro s₀ hs₀
    have hs₀_abs : |s₀| ≤ (M : ℤ) := abs_le.2 (Finset.mem_Icc.1 hs₀)
    rw [← Fintype.sum_equiv (splitBoolEquiv k) _ _ fun _ ↦ rfl, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hsum_bool : ∀ σ : Bool,
        (k ∉ reflectedWalkSubseq M (splitBoolEquiv k (σ, g)) s₀) ↔
          ((reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = (M : ℤ) ∧
              σ = true) ∨
            (reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = -(M : ℤ) ∧
              σ = false)) := fun σ ↦ by
      rw [not_mem_reflectedWalkSubseq_iff _ hs₀_abs k, reflectedWalkState_castSucc_splitBool]
      simp [splitBoolEquiv]
    rw [Fintype.sum_bool]; simp only [hsum_bool]; simp
  calc
    _ = ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ g : {j : Fin n // j ≠ k} → Bool,
          ((if reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = (M : ℤ)
              then (1 : ℕ) else 0) +
            (if reflectedWalkState M (splitBoolEquiv k (false, g)) s₀ k.castSucc = -(M : ℤ)
              then (1 : ℕ) else 0)) := Finset.sum_congr rfl hrew
    _ = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        simp_rw [Finset.sum_add_distrib]; rw [hsplit hMmem, hsplit hnMmem]
    _ = 2 ^ n := by rw [← two_mul]; conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ']

/-- Exact finite-sum expected number of discards for the reflected walk started uniformly on
`[-M, M] ∩ ℤ`. -/
theorem reflectedWalk_expected_discards {n : ℕ} (M : ℕ) :
    ((2 * (M : ℝ) + 1) * 2 ^ n)⁻¹ *
      ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
        ((n - (reflectedWalkSubseq M b s₀).card : ℕ) : ℝ) =
      (n : ℝ) / (2 * (M : ℝ) + 1) := by
  have hnat : ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
      (n - (reflectedWalkSubseq M b s₀).card) = n * 2 ^ n := by
    have hcard : ∀ (s₀ : ℤ) (b : Fin n → Bool),
        n - (reflectedWalkSubseq M b s₀).card =
          ∑ k : Fin n, if k ∉ reflectedWalkSubseq M b s₀ then (1 : ℕ) else 0 := fun s₀ b ↦ by
      have hc : (Finset.univ \ reflectedWalkSubseq M b s₀).card =
          n - (reflectedWalkSubseq M b s₀).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [← hc, Finset.sdiff_eq_filter]; simp [Finset.card_filter]
    calc
      _ = ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
            ∑ k : Fin n, if k ∉ reflectedWalkSubseq M b s₀ then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun b _ ↦ hcard s₀ b
      _ = ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ k : Fin n, ∑ b : Fin n → Bool,
            if k ∉ reflectedWalkSubseq M b s₀ then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin n, ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
            if k ∉ reflectedWalkSubseq M b s₀ then (1 : ℕ) else 0 := Finset.sum_comm
      _ = n * 2 ^ n := by simp_rw [reflectedWalk_discard_count_at_step M]; simp
  have hreal : (∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
      ((n - (reflectedWalkSubseq M b s₀).card : ℕ) : ℝ)) = (n : ℝ) * 2 ^ n := by
    exact_mod_cast hnat
  rw [hreal]
  have hden : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- Finite-sum lower bound on the average number of discards for `s = 0`. -/
theorem maxSValidLen_zero_discard_average_ge {n : ℕ} (M : ℕ) :
    (n : ℝ) / (2 * (M : ℝ) + 1) - (M : ℝ) ≤
      (2 ^ n : ℝ)⁻¹ * ∑ b : Fin n → Bool, ((n - maxSValidLen M b 0 : ℕ) : ℝ) := by
  have hle : ∀ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ b : Fin n → Bool,
      ((n - (reflectedWalkSubseq M b s₀).card : ℕ) : ℝ) ≤
        ((n - maxSValidLen M b 0 : ℕ) : ℝ) + (M : ℝ) := by
    intro s₀ hs₀ b
    have hs₀_abs : |s₀| ≤ (M : ℤ) := abs_le.2 (Finset.mem_Icc.1 hs₀)
    have hnatAbs : s₀.natAbs ≤ M := Int.ofNat_le.1 (by simpa using hs₀_abs)
    have h0s := maxSValidLen_zero_le_add_abs M b hs₀_abs
    have hcard_eq := (reflectedWalkSubseq_is_lex_min_longest M b hs₀_abs).2.1
    have hle_n1 := maxSValidLen_le M b 0
    have hle_n2 : (reflectedWalkSubseq M b s₀).card ≤ n := by
      simpa using (reflectedWalkSubseq M b s₀).card_le_univ
    exact_mod_cast (by omega : n - (reflectedWalkSubseq M b s₀).card ≤ n - maxSValidLen M b 0 + M)
  have hsum_le :
      ∑ s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
        ((n - (reflectedWalkSubseq M b s₀).card : ℕ) : ℝ) ≤
      ∑ _s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
        (((n - maxSValidLen M b 0 : ℕ) : ℝ) + (M : ℝ)) :=
    Finset.sum_le_sum fun s₀ hs₀ ↦ Finset.sum_le_sum fun b _ ↦ hle s₀ hs₀ b
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤
    ((2 * (M : ℝ) + 1) * 2 ^ n)⁻¹)
  rw [reflectedWalk_expected_discards M] at hmul
  have hrhs : ((2 * (M : ℝ) + 1) * 2 ^ n)⁻¹ *
      ∑ _s₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ b : Fin n → Bool,
        (((n - maxSValidLen M b 0 : ℕ) : ℝ) + (M : ℝ)) =
      (2 ^ n : ℝ)⁻¹ * ∑ b : Fin n → Bool, ((n - maxSValidLen M b 0 : ℕ) : ℝ) + (M : ℝ) := by
    have hinner : ∑ b : Fin n → Bool, (((n - maxSValidLen M b 0 : ℕ) : ℝ) + (M : ℝ)) =
        (∑ b : Fin n → Bool, ((n - maxSValidLen M b 0 : ℕ) : ℝ)) + 2 ^ n * (M : ℝ) := by
      rw [Finset.sum_add_distrib]; simp [Finset.card_univ]
    rw [Finset.sum_const, card_Icc_neg_nat M, nsmul_eq_mul, hinner]; push_cast
    have hden : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  linarith

/-! ### Probabilistic lower bound (Proposition 1.4) and non-vacuity -/

private lemma measure_eventOfSignSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (ε : Fin n → Ω → ℝ) (hind : ProbabilityTheory.iIndepFun ε P)
    (hlaw : ∀ j, ProbabilityTheory.HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    (b : Fin n → Bool) :
    P {ω | ∀ j, ε j ω = rademacherSignReal b j} = (1 / 2 : ℝ≥0∞) ^ n := by
  have heq : {ω | ∀ j, ε j ω = rademacherSignReal b j} =
      ⋂ j : Fin n, ε j ⁻¹' {rademacherSignReal b j} := by ext ω; simp
  rw [heq, hind.meas_iInter]
  · have hcoord : ∀ j : Fin n, P (ε j ⁻¹' {rademacherSignReal b j}) = (1 / 2 : ℝ≥0∞) := by
      intro j; change P {ω | ε j ω = rademacherSignReal b j} = (1 / 2 : ℝ≥0∞)
      rw [(hlaw j).measure_eq (measurableSet_singleton _),
        show {x : ℝ | x = rademacherSignReal b j} = {rademacherSignReal b j} by ext; simp,
        TauCeti.Probability.rademacherMeasure_singleton]
      rcases rademacherSignReal_eq_one_or_neg_one b j with hj | hj <;> simp [hj]
    simp [hcoord]
  · intro j; exact ⟨{rademacherSignReal b j}, measurableSet_singleton _, rfl⟩

private lemma exists_mem_of_ae_signSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (ε : Fin n → Ω → ℝ) (hind : ProbabilityTheory.iIndepFun ε P)
    (hlaw : ∀ j, ProbabilityTheory.HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) (b : Fin n → Bool) :
    ∃ ω, (∀ j, ε j ω = rademacherSignReal b j) ∧ p ω := by
  by_contra hnone
  have hle : P {ω | ∀ j, ε j ω = rademacherSignReal b j} ≤ P {ω | ¬ p ω} :=
    measure_mono fun ω hω hpω ↦ hnone ⟨ω, hω, hpω⟩
  rw [measure_eventOfSignSeq ε hind hlaw b, ae_iff.1 hp] at hle
  exact (ENNReal.pow_pos (by norm_num) n).not_ge hle

private lemma integrable_and_integral_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (ε : Fin n → Ω → ℝ)
    (hind : ProbabilityTheory.iIndepFun ε P)
    (hlaw : ∀ j, ProbabilityTheory.HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    (f : (Fin n → ℝ) → ℝ) :
    Integrable (fun ω ↦ f (fun j ↦ ε j ω)) P ∧
      ∫ ω, f (fun j ↦ ε j ω) ∂P = (2 ^ n : ℝ)⁻¹ * ∑ b : Fin n → Bool, f (rademacherSignReal b) := by
  let ε' : Fin n → Ω → ℝ := fun j ↦ (hlaw j).aemeasurable.mk (ε j)
  have hε'_meas : ∀ j, Measurable (ε' j) := fun j ↦ (hlaw j).aemeasurable.measurable_mk
  have hε_ae_all : ∀ᵐ ω ∂P, ∀ j, ε j ω = ε' j ω :=
    ae_all_iff.2 fun j ↦ (hlaw j).aemeasurable.ae_eq_mk
  let E' : (Fin n → Bool) → Set Ω := fun b ↦ ⋂ j : Fin n, ε' j ⁻¹' {rademacherSignReal b j}
  have hE'_meas : ∀ b, MeasurableSet (E' b) :=
    fun b ↦ MeasurableSet.iInter fun j ↦ (hε'_meas j) (measurableSet_singleton _)
  have hE'_disj : Pairwise fun b₁ b₂ ↦ Disjoint (E' b₁) (E' b₂) := fun _ _ hne ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ hne (rademacherSignReal_injective (funext fun j ↦
      (Set.mem_iInter.1 h1 j).symm.trans (Set.mem_iInter.1 h2 j)))
  have hE'_meas_eq : ∀ b, P (E' b) = (1 / 2 : ℝ≥0∞) ^ n := by
    intro b; let E : Set Ω := {ω | ∀ j, ε j ω = rademacherSignReal b j}
    have hnull : P {ω | ¬ ∀ j, ε j ω = ε' j ω} = 0 := ae_iff.1 hε_ae_all
    have h1 : P (E' b \ E) = 0 := measure_mono_null (s := E' b \ E)
      (t := {ω | ¬ ∀ j, ε j ω = ε' j ω})
      (fun _ hω h_all ↦ hω.2 fun j ↦ (h_all j).trans (Set.mem_iInter.1 hω.1 j)) hnull
    have h2 : P (E \ E' b) = 0 := measure_mono_null (s := E \ E' b)
      (t := {ω | ¬ ∀ j, ε j ω = ε' j ω})
      (fun _ hω h_all ↦ hω.2 (Set.mem_iInter.2 fun j ↦ (h_all j).symm.trans (hω.1 j))) hnull
    have hle1 : P (E' b) ≤ P E :=
      (measure_mono fun ω h ↦ (em (ω ∈ E)).elim Or.inl fun hne ↦ Or.inr ⟨h, hne⟩).trans
        ((measure_union_le E (E' b \ E)).trans (by simp [h1]))
    have hle2 : P E ≤ P (E' b) :=
      (measure_mono fun ω h ↦ (em (ω ∈ E' b)).elim Or.inl fun hne ↦ Or.inr ⟨h, hne⟩).trans
        ((measure_union_le (E' b) (E \ E' b)).trans (by simp [h2]))
    exact le_antisymm (hle1.trans (measure_eventOfSignSeq ε hind hlaw b).le)
      ((measure_eventOfSignSeq ε hind hlaw b).symm.le.trans hle2)
  have hUnion_meas : P (⋃ b : Fin n → Bool, E' b) = 1 := by
    rw [measure_iUnion hE'_disj hE'_meas]
    simp only [hE'_meas_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rw [← mul_pow]; simp [ENNReal.mul_inv_cancel]
  have hae_cover : ∀ᵐ ω ∂P, ∃ b : Fin n → Bool, ω ∈ E' b := by
    rw [ae_iff, show {ω | ¬ ∃ b : Fin n → Bool, ω ∈ E' b} = (⋃ b, E' b)ᶜ by ext; simp,
      measure_compl (MeasurableSet.iUnion hE'_meas) (measure_ne_top _ _), hUnion_meas]
    simp
  let g : Ω → ℝ := fun ω ↦
    ∑ b : Fin n → Bool, (E' b).indicator (fun _ ↦ f (rademacherSignReal b)) ω
  have hg_int : Integrable g P :=
    integrable_finsetSum _ fun b _ ↦ (integrable_const _).indicator (hE'_meas b)
  have hf_ae : (fun ω ↦ f (fun j ↦ ε j ω)) =ᵐ[P] g := by
    filter_upwards [hε_ae_all, hae_cover] with ω hω ⟨b₀, hb₀⟩
    rw [show (fun j ↦ ε j ω) = rademacherSignReal b₀ from
      funext fun j ↦ (hω j).trans (Set.mem_iInter.1 hb₀ j)]
    dsimp only [g]; rw [Finset.sum_eq_single b₀]
    · simp [Set.indicator_of_mem hb₀]
    · intro b _ hne
      simp [Set.indicator_of_notMem (fun hb ↦ (Set.disjoint_left.1 (hE'_disj hne)) hb hb₀)]
    · intro hb₀_univ; exact False.elim (hb₀_univ (Finset.mem_univ b₀))
  refine ⟨hg_int.congr hf_ae.symm, ?_⟩
  rw [integral_congr_ae hf_ae]; dsimp only [g]
  rw [integral_finsetSum _ fun b _ ↦ (integrable_const _).indicator (hE'_meas b)]
  have hterm : ∀ b : Fin n → Bool,
      ∫ ω, (E' b).indicator (fun _ ↦ f (rademacherSignReal b)) ω ∂P =
        (2 ^ n : ℝ)⁻¹ * f (rademacherSignReal b) := fun b ↦ by
    rw [integral_indicator (hE'_meas b), setIntegral_const, smul_eq_mul, measureReal_def,
      hE'_meas_eq b, ENNReal.toReal_pow]
    simp [one_div, inv_pow]
  simp_rw [hterm, ← Finset.mul_sum]

private lemma lower_bound_floor_le {n : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    (n : ℝ) / (2 * T + 1) - T ≤
      (n : ℝ) / (2 * ((Nat.floor T : ℕ) : ℝ) + 1) - (Nat.floor T : ℝ) := by
  have hfl : (Nat.floor T : ℝ) ≤ T := Nat.floor_le hT
  have hdiv : (n : ℝ) / (2 * T + 1) ≤ (n : ℝ) / (2 * (Nat.floor T : ℝ) + 1) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
  linarith

private lemma sum_prefix_not_discard_eq {n : ℕ} (b : Fin n → Bool) (D : Finset (Fin n))
    (k : Fin n) :
    (∑ j : Fin (k.1 + 1), if (⟨j.1, by omega⟩ : Fin n) ∈ D then (0 : ℝ)
      else rademacherSignReal b ⟨j.1, by omega⟩) =
    ((∑ j ∈ (Finset.univ \ D).filter (· ≤ k), rademacherSignInt b j : ℤ) : ℝ) := by
  push_cast [coe_rademacherSignInt]
  let e : Fin (k.1 + 1) ↪ Fin n :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have himg : Finset.univ.map e = Finset.univ.filter (· ≤ k) := by
    ext r; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Nat.lt_succ_iff.1 j.2,
      fun hr ↦ ⟨⟨r.1, Nat.lt_succ_of_le hr⟩, Fin.ext rfl⟩⟩
  have hsum1 :
      (∑ j : Fin (k.1 + 1), if (⟨j.1, by omega⟩ : Fin n) ∈ D then (0 : ℝ)
        else rademacherSignReal b ⟨j.1, by omega⟩) =
      ∑ r ∈ Finset.univ.filter (· ≤ k), if r ∈ D then 0 else rademacherSignReal b r := by
    rw [← himg, Finset.sum_map]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum1, show (Finset.univ \ D).filter (· ≤ k) = Finset.univ.filter (fun r ↦ r ≤ k ∧ r ∉ D)
      by ext r; simp [and_comm], Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hrk : r ≤ k <;> by_cases hrD : r ∈ D <;> simp [hrk, hrD]

private lemma isSValid_of_valid_sum {n : ℕ} {T : ℝ} (b : Fin n → Bool) (D : Finset (Fin n))
    (hvalid : ∀ k : Fin n,
      |∑ j : Fin (k.1 + 1), if (⟨j.1, by omega⟩ : Fin n) ∈ D then 0
        else rademacherSignReal b ⟨j.1, by omega⟩| ≤ T) :
    IsSValid (Nat.floor T) b 0 (Finset.univ \ D) := by
  refine ⟨by simp, fun k _ ↦ ?_⟩
  have hreal_abs :
      |((0 + ∑ j ∈ (Finset.univ \ D).filter (· ≤ k), rademacherSignInt b j : ℤ) : ℝ)| ≤ T := by
    rw [zero_add, ← sum_prefix_not_discard_eq b D k]; exact hvalid k
  have hnat_real :
      ((0 + ∑ j ∈ (Finset.univ \ D).filter (· ≤ k), rademacherSignInt b j).natAbs : ℝ) ≤ T := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]; exact hreal_abs
  rw [← Int.natCast_natAbs]; exact Int.ofNat_le.2 (Nat.le_floor hnat_real)

/-- Almost-everywhere formulation of the lower bound: if a discarding algorithm keeps all
accepted partial sums within `[-T, T]` almost surely, then the expected number of discarded
steps is at least `n / (2 * T + 1) - T`. -/
theorem proposition_lower_bound_deterministic_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (ε : Fin n → Ω → ℝ) (hind : ProbabilityTheory.iIndepFun ε P)
    (hlaw : ∀ j, ProbabilityTheory.HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    {T : ℝ} (hT : 0 ≤ T) (discard : (Fin n → ℝ) → Finset (Fin n))
    (hvalid : ∀ᵐ ω ∂P, ∀ k : Fin n,
      |∑ j : Fin (k.1 + 1),
        if (⟨j.1, by omega⟩ : Fin n) ∈ discard (fun i ↦ ε i ω) then 0
        else ε ⟨j.1, by omega⟩ ω| ≤ T) :
    Integrable (fun ω ↦ ((discard (fun j ↦ ε j ω)).card : ℝ)) P ∧
      (n : ℝ) / (2 * T + 1) - T ≤
        ∫ ω, ((discard (fun j ↦ ε j ω)).card : ℝ) ∂P := by
  obtain ⟨hint, heq⟩ :=
    integrable_and_integral_rademacher ε hind hlaw (fun σ ↦ ((discard σ).card : ℝ))
  refine ⟨hint, ?_⟩
  rw [heq]
  have hpoint : ∀ b : Fin n → Bool,
      ((n - maxSValidLen (Nat.floor T) b 0 : ℕ) : ℝ) ≤
        ((discard (rademacherSignReal b)).card : ℝ) := by
    intro b
    obtain ⟨ω, hω, hω_valid⟩ := exists_mem_of_ae_signSeq ε hind hlaw hvalid b
    have hεω : (fun i ↦ ε i ω) = rademacherSignReal b := funext hω
    have hb_valid : IsSValid (Nat.floor T) b 0 (Finset.univ \ discard (rademacherSignReal b)) := by
      refine isSValid_of_valid_sum b (discard (rademacherSignReal b)) fun k ↦ ?_
      have hk := hω_valid k; rw [hεω] at hk
      refine le_trans (le_of_eq (congr_arg abs (Finset.sum_congr rfl fun j _ ↦ ?_))) hk
      rw [hω ⟨j.1, by omega⟩]
    have hcard := card_le_maxSValidLen hb_valid
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hcard
    exact_mod_cast (by omega : n - maxSValidLen (Nat.floor T) b 0 ≤
      (discard (rademacherSignReal b)).card)
  have hsum_le :
      (2 ^ n : ℝ)⁻¹ * ∑ b : Fin n → Bool, ((n - maxSValidLen (Nat.floor T) b 0 : ℕ) : ℝ) ≤
        (2 ^ n : ℝ)⁻¹ * ∑ b : Fin n → Bool, ((discard (rademacherSignReal b)).card : ℝ) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hpoint b) (by positivity)
  exact (lower_bound_floor_le hT).trans
    ((maxSValidLen_zero_discard_average_ge (Nat.floor T)).trans hsum_le)

/-- Deterministic lower bound: any discarding algorithm keeping all accepted partial sums of `n`
independent Rademacher signs inside `[-T, T]` deterministically discards at least
`n / (2 * T + 1) - T` steps in expectation. -/
theorem proposition_lower_bound_deterministic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (ε : Fin n → Ω → ℝ) (hind : ProbabilityTheory.iIndepFun ε P)
    (hlaw : ∀ j, ProbabilityTheory.HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    {T : ℝ} (hT : 0 ≤ T) (discard : (Fin n → ℝ) → Finset (Fin n))
    (hvalid : ∀ ω : Ω, ∀ k : Fin n,
      |∑ j : Fin (k.1 + 1),
        if (⟨j.1, by omega⟩ : Fin n) ∈ discard (fun i ↦ ε i ω) then 0
        else ε ⟨j.1, by omega⟩ ω| ≤ T) :
    Integrable (fun ω ↦ ((discard (fun j ↦ ε j ω)).card : ℝ)) P ∧
      (n : ℝ) / (2 * T + 1) - T ≤
        ∫ ω, ((discard (fun j ↦ ε j ω)).card : ℝ) ∂P :=
  proposition_lower_bound_deterministic_ae ε hind hlaw hT discard
    (Filter.Eventually.of_forall hvalid)

/-- Sign-string formulation of the deterministic lower bound: assumes validity on all `{±1}^n`
sign strings rather than everywhere on `Ω`. -/
theorem proposition_lower_bound_deterministic_of_signs
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (ε : Fin n → Ω → ℝ) (hind : ProbabilityTheory.iIndepFun ε P)
    (hlaw : ∀ j, ProbabilityTheory.HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    {T : ℝ} (hT : 0 ≤ T) (discard : (Fin n → ℝ) → Finset (Fin n))
    (hvalid : ∀ σ : Fin n → ℝ, (∀ j, σ j = 1 ∨ σ j = -1) → ∀ k : Fin n,
      |∑ j : Fin (k.1 + 1),
        if (⟨j.1, by omega⟩ : Fin n) ∈ discard σ then 0 else σ ⟨j.1, by omega⟩| ≤ T) :
    Integrable (fun ω ↦ ((discard (fun j ↦ ε j ω)).card : ℝ)) P ∧
      (n : ℝ) / (2 * T + 1) - T ≤
        ∫ ω, ((discard (fun j ↦ ε j ω)).card : ℝ) ∂P := by
  have hae_signs : ∀ᵐ ω ∂P, ∀ j : Fin n, ε j ω = 1 ∨ ε j ω = -1 := ae_all_iff.2 fun j ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hlaw j).map_eq
  refine proposition_lower_bound_deterministic_ae ε hind hlaw hT discard ?_
  filter_upwards [hae_signs] with ω hω k
  exact hvalid (fun i ↦ ε i ω) hω k

/-- Randomized lower bound (Fubini extension): any randomized discarding algorithm whose discard
count is integrable on `P.prod Pₐ` and maintains partial sums inside `[-T, T]` discards at least
`n / (2 * T + 1) - T` steps in expectation. -/
theorem proposition_lower_bound_randomized
    {Ω Ωₐ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωₐ]
    {P : Measure Ω} {Pₐ : Measure Ωₐ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Pₐ]
    {n : ℕ} (ε : Fin n → Ω → ℝ) (hind : ProbabilityTheory.iIndepFun ε P)
    (hlaw : ∀ j, ProbabilityTheory.HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    {T : ℝ} (hT : 0 ≤ T) (discard : Ωₐ → (Fin n → ℝ) → Finset (Fin n))
    (hint : Integrable
      (fun p : Ω × Ωₐ ↦ ((discard p.2 (fun j ↦ ε j p.1)).card : ℝ)) (P.prod Pₐ))
    (hvalid : ∀ ω : Ω, ∀ a : Ωₐ, ∀ k : Fin n,
      |∑ j : Fin (k.1 + 1),
        if (⟨j.1, by omega⟩ : Fin n) ∈ discard a (fun i ↦ ε i ω) then 0
        else ε ⟨j.1, by omega⟩ ω| ≤ T) :
    (n : ℝ) / (2 * T + 1) - T ≤
      ∫ p : Ω × Ωₐ, ((discard p.2 (fun j ↦ ε j p.1)).card : ℝ) ∂(P.prod Pₐ) := by
  rw [integral_prod_symm _ hint]
  have hpoint : ∀ a : Ωₐ, (n : ℝ) / (2 * T + 1) - T ≤
      ∫ ω : Ω, ((discard a (fun j ↦ ε j ω)).card : ℝ) ∂P :=
    fun a ↦ (proposition_lower_bound_deterministic ε hind hlaw hT (discard a)
      (fun ω k ↦ hvalid ω a k)).2
  rw [← show ∫ _ : Ωₐ, ((n : ℝ) / (2 * T + 1) - T) ∂Pₐ = (n : ℝ) / (2 * T + 1) - T by simp]
  exact integral_mono (integrable_const _) hint.integral_prod_right hpoint

/-! ### Non-vacuity check on `Fin n → Bool` -/

/-- Fair coin probability measure on `Bool`. -/
@[expose] noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false

/-- Fair coin probability measure instance on `Bool`. -/
instance : IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩
  simp only [fairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, ← add_smul]
  norm_num

/-- Product measure of `n` fair coin flips on `Fin n → Bool`. -/
@[expose] noncomputable def fairRademacherProduct (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ fairCoinMeasure

/-- Product probability measure instance for `fairRademacherProduct`. -/
instance (n : ℕ) : IsProbabilityMeasure (fairRademacherProduct n) := by
  unfold fairRademacherProduct; infer_instance

/-- Coordinate Rademacher sign variable on `Fin n → Bool`. -/
@[expose] def coordSign (n : ℕ) (j : Fin n) (ω : Fin n → Bool) : ℝ :=
  rademacherSignReal ω j

private lemma iIndepFun_coordSign (n : ℕ) :
    ProbabilityTheory.iIndepFun (coordSign n) (fairRademacherProduct n) := by
  let X : Fin n → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  have hmeas : ∀ j : Fin n, AEMeasurable (X j) fairCoinMeasure :=
    fun _ ↦ Measurable.aemeasurable (measurable_of_finite _)
  exact ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ fairCoinMeasure) hmeas

private lemma hasLaw_coordSign (n : ℕ) (j : Fin n) :
    ProbabilityTheory.HasLaw (coordSign n j) TauCeti.Probability.rademacherMeasure
      (fairRademacherProduct n) := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hmap : fairCoinMeasure.map f = TauCeti.Probability.rademacherMeasure := by
    have hf : Measurable f := measurable_of_finite f
    rw [fairCoinMeasure, Measure.map_add _ _ hf,
      Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable,
      Measure.map_dirac' hf, Measure.map_dirac' hf, TauCeti.Probability.rademacherMeasure_eq]
    simp [f, add_comm]
  exact (⟨(measurable_of_finite f).aemeasurable, hmap⟩ :
    ProbabilityTheory.HasLaw f TauCeti.Probability.rademacherMeasure fairCoinMeasure).comp
    (measurePreserving_eval (fun _ : Fin n ↦ fairCoinMeasure) j).hasLaw

/-- Complement of the reflected walk subsequence, viewed as a discarding algorithm. -/
@[expose] noncomputable def reflectedDiscard {n : ℕ} (T : ℝ) (σ : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ \ reflectedWalkSubseq (Nat.floor T) (signSeqOfReal σ) 0

/-- Intended-domain non-vacuity: on `Ω = Fin n → Bool` with `fairRademacherProduct n`, the
reflected walk satisfies every hypothesis of `proposition_lower_bound_deterministic` for all
`n : ℕ` and `T ≥ 0`. -/
theorem reflectedDiscard_satisfies_hypotheses (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ω ↦ ((reflectedDiscard T (fun j ↦ coordSign n j ω)).card : ℝ))
        (fairRademacherProduct n) ∧
      (n : ℝ) / (2 * T + 1) - T ≤
        ∫ ω, ((reflectedDiscard T (fun j ↦ coordSign n j ω)).card : ℝ)
          ∂(fairRademacherProduct n) := by
  refine proposition_lower_bound_deterministic (coordSign n) (iIndepFun_coordSign n)
    (hasLaw_coordSign n) hT (reflectedDiscard T) fun ω k ↦ ?_
  have hvalid := isSValid_reflectedWalkSubseq (Nat.floor T) ω (s := 0) (by simp)
  let I := reflectedWalkSubseq (Nat.floor T) ω 0
  have hdiscard : reflectedDiscard T (fun i ↦ coordSign n i ω) = Finset.univ \ I := by
    simp [reflectedDiscard, coordSign, I]
  have hsum_eq :
      ∑ j : Fin (k.1 + 1),
        (if (⟨j.1, by omega⟩ : Fin n) ∈ reflectedDiscard T (fun i ↦ coordSign n i ω) then (0 : ℝ)
          else coordSign n ⟨j.1, by omega⟩ ω) =
      ((∑ j ∈ I.filter (· ≤ k), rademacherSignInt ω j : ℤ) : ℝ) := by
    rw [hdiscard]
    have hsub := sum_prefix_not_discard_eq ω (Finset.univ \ I) k
    rwa [show Finset.univ \ (Finset.univ \ I) = I by ext x; simp] at hsub
  rw [hsum_eq]
  by_cases hne : (I.filter (· ≤ k)).Nonempty
  · let m := (I.filter (· ≤ k)).max' hne
    have hm_mem : m ∈ I.filter (· ≤ k) := Finset.max'_mem _ hne
    have hmfilt : I.filter (· ≤ m) = I.filter (· ≤ k) := by
      ext r; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hrI, hrm⟩ ↦ ⟨hrI, hrm.trans (Finset.mem_filter.1 hm_mem).2⟩,
        fun ⟨hrI, hrk⟩ ↦ ⟨hrI, Finset.le_max' (I.filter (· ≤ k)) r
          (Finset.mem_filter.2 ⟨hrI, hrk⟩)⟩⟩
    have hbound : |0 + ∑ j ∈ I.filter (· ≤ k), rademacherSignInt ω j| ≤ (Nat.floor T : ℤ) := by
      rw [← hmfilt]; exact hvalid.2 m (Finset.mem_filter.1 hm_mem).1
    rw [zero_add] at hbound
    exact (by exact_mod_cast hbound :
      |((∑ j ∈ I.filter (· ≤ k), rademacherSignInt ω j : ℤ) : ℝ)| ≤ (Nat.floor T : ℝ)).trans
      (Nat.floor_le hT)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simpa using hT

example : (4 / 3 : ℝ) - 1 ≤
    ∫ ω, ((reflectedDiscard 1 (fun j ↦ coordSign 4 j ω)).card : ℝ)
      ∂(fairRademacherProduct 4) := by
  have h := (reflectedDiscard_satisfies_hypotheses 4 (T := 1) (by norm_num)).2
  norm_num at h ⊢; exact h

example : (1 : ℝ) ≤
    ∫ ω, ((reflectedDiscard (3 / 2) (fun j ↦ coordSign 10 j ω)).card : ℝ)
      ∂(fairRademacherProduct 10) := by
  have h := (reflectedDiscard_satisfies_hypotheses 10 (T := 3 / 2) (by norm_num)).2
  norm_num at h ⊢; exact h

end Papers.arxiv_2605_13107
