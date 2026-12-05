module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma Recioui, Hacène Belbachir,
   Abdelhakim AitZai, "Circular s-choice parking functions: an exact closed formula via rotational
   symmetry", arXiv:2609.23607, https://arxiv.org/abs/2609.23607. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23607/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Kaplansky

import Mathlib.Tactic.Linarith

/-!
# Circular $s$-Choice Parking Model

Formalization of Section 2 of *Circular $s$-choice parking functions: an
exact closed formula via rotational symmetry* (`arXiv:2609.23607`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_23607.IsAdmissibleTuple`,
  `Papers.arxiv_2609_23607.isAdmissibleTuple_iff_isCircularGapTuple`,
  `Papers.arxiv_2609_23607.card_admissibleTuples`: bridge to
  `Combinatorics.IsCircularGapTuple` and `Combinatorics.circularGapTuples` from
  `PaperLib.Combinatorics.Enumerative.Kaplansky`.
* `Papers.arxiv_2609_23607.circularPreferences`,
  `Papers.arxiv_2609_23607.IsCircularPreference`,
  `Papers.arxiv_2609_23607.card_circularPreferences_of_le`: the set $\mathcal{C}_m^{s,d}$ of
  circular $s$-choice preferences for $n$ cars.
* `Papers.arxiv_2609_23607.parkStep`, `Papers.arxiv_2609_23607.occupiedAfter`,
  `Papers.arxiv_2609_23607.occupiedSet`, `Papers.arxiv_2609_23607.emptySpot`:
  the sequential circular $s$-choice parking rule with clockwise sweep from the last choice and the
  resulting unique empty spot $E(A)$ when $n = m - 1$.

## Source correspondence

* Source preprint: `ARXIV_Papier3.tex` (`arXiv:2609.23607`),
  Section 2: `\label{def:ctuples}`,
  `\label{def:cpark}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23607

open Combinatorics
open scoped Finset

/-! ### 1. Admissible $s$-tuples and circular preferences -/

section ModelDefinitions

/-- Admissibility of an ordered $s$-tuple `t : Fin s → Fin m` with spacing parameter `d`:
there exist an anchor `a : Fin m` and increments `κ : Fin (s - 1) → ℕ` with `∀ i, d ≤ κ i`
and `d + ∑ i, κ i ≤ m` (encoding `∑ i, κ i ≤ m - d` and return gap `≥ d` even at `s = 1`)
such that `t = circularGapTuple a κ`. -/
def IsAdmissibleTuple (m s d : ℕ) [NeZero m] (t : Fin s → Fin m) : Prop :=
  ∃ (a : Fin m) (κ : Fin (s - 1) → ℕ),
    (∀ i, d ≤ κ i) ∧ d + ∑ i, κ i ≤ m ∧ t = circularGapTuple a κ

/-- Definitional unfolding of `IsAdmissibleTuple`. -/
theorem isAdmissibleTuple_def (m s d : ℕ) [NeZero m] (t : Fin s → Fin m) :
    IsAdmissibleTuple m s d t =
      ∃ (a : Fin m) (κ : Fin (s - 1) → ℕ),
        (∀ i, d ≤ κ i) ∧ d + ∑ i, κ i ≤ m ∧ t = circularGapTuple a κ := by
  rfl

/-- `IsAdmissibleTuple m s d` coincides with `Combinatorics.IsCircularGapTuple m s d`. -/
@[simp, grind =]
theorem isAdmissibleTuple_iff_isCircularGapTuple {m s d : ℕ} [NeZero m]
    {t : Fin s → Fin m} :
    IsAdmissibleTuple m s d t ↔ IsCircularGapTuple m s d t := by
  simp only [isAdmissibleTuple_def, isCircularGapTuple_def, mem_circularGapIncrements_iff]
  constructor
  · rintro ⟨a, κ, hd, hsum, rfl⟩
    exact ⟨a, κ, ⟨hd, hsum⟩, rfl⟩
  · rintro ⟨a, κ, ⟨hd, hsum⟩, rfl⟩
    exact ⟨a, κ, hd, hsum, rfl⟩

/-- When `1 ≤ d`, the return-gap bound `d + ∑ i, κ i ≤ m` is equivalent to `d ≤ m` and
`∑ i, κ i ≤ m - d`. -/
theorem isAdmissibleTuple_iff_sub {m s d : ℕ} [NeZero m] (_hd : 1 ≤ d)
    {t : Fin s → Fin m} :
    IsAdmissibleTuple m s d t ↔
      ∃ (a : Fin m) (κ : Fin (s - 1) → ℕ),
        (∀ i, d ≤ κ i) ∧ d ≤ m ∧ ∑ i, κ i ≤ m - d ∧ t = circularGapTuple a κ := by
  rw [isAdmissibleTuple_def]
  constructor
  · rintro ⟨a, κ, h1, h2, rfl⟩
    exact ⟨a, κ, h1, by omega, by omega, rfl⟩
  · rintro ⟨a, κ, h1, hdm, h2, rfl⟩
    exact ⟨a, κ, h1, by omega, rfl⟩

/-- Cardinality of admissible circular `s`-tuples: equals
`m * (m - s * d + s - 1).choose (s - 1)` when `s * d ≤ m` and `0` when `m < s * d`. -/
theorem card_admissibleTuples (m s d : ℕ) [NeZero m] (hs : 1 ≤ s) (hd : 1 ≤ d) :
    (circularGapTuples m s d).card =
      if s * d ≤ m then m * (m - s * d + s - 1).choose (s - 1) else 0 :=
  card_circularGapTuples hs hd

/-- Cardinality of admissible circular `s`-tuples when `s * d ≤ m`. -/
theorem card_admissibleTuples_of_le {m s d : ℕ} [NeZero m] (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hmsd : s * d ≤ m) :
    (circularGapTuples m s d).card = m * (m - s * d + s - 1).choose (s - 1) :=
  card_circularGapTuples_of_le hs hd hmsd

/-- Vanishing criterion for admissible circular `s`-tuples: empty iff `m < s * d`. -/
theorem admissibleTuples_eq_empty_iff {m s d : ℕ} [NeZero m] (hs : 1 ≤ s) (hd : 1 ≤ d) :
    circularGapTuples m s d = ∅ ↔ m < s * d :=
  circularGapTuples_eq_empty_iff hs hd

/-- The finite set $\mathcal{C}_m^{s,d}$ of circular preferences for `n` cars on `Fin m`,
where each car carries an admissible `s`-tuple in `circularGapTuples m s d`. -/
def circularPreferences (m n s d : ℕ) [NeZero m] : Finset (Fin n → Fin s → Fin m) :=
  Fintype.piFinset fun _ : Fin n ↦ circularGapTuples m s d

/-- Definitional unfolding of `circularPreferences`. -/
theorem circularPreferences_def (m n s d : ℕ) [NeZero m] :
    circularPreferences m n s d =
      Fintype.piFinset fun _ : Fin n ↦ circularGapTuples m s d := by
  rfl

/-- Predicate asserting that every car in `A : Fin n → Fin s → Fin m` carries an admissible
circular `s`-tuple with spacing `d`. -/
def IsCircularPreference (m n s d : ℕ) [NeZero m] (A : Fin n → Fin s → Fin m) : Prop :=
  ∀ c : Fin n, IsCircularGapTuple m s d (A c)

/-- Definitional unfolding of `IsCircularPreference`. -/
theorem isCircularPreference_def (m n s d : ℕ) [NeZero m] (A : Fin n → Fin s → Fin m) :
    IsCircularPreference m n s d A = ∀ c : Fin n, IsCircularGapTuple m s d (A c) := by
  rfl

/-- Membership characterization for `circularPreferences`. -/
@[simp, grind =]
theorem mem_circularPreferences_iff {m n s d : ℕ} [NeZero m]
    {A : Fin n → Fin s → Fin m} :
    A ∈ circularPreferences m n s d ↔ IsCircularPreference m n s d A := by
  simp [circularPreferences_def, isCircularPreference_def, Fintype.mem_piFinset,
    mem_circularGapTuples_iff]

/-- Decidability of `IsCircularPreference`. -/
instance instDecidablePredIsCircularPreference (m n s d : ℕ) [NeZero m] :
    DecidablePred (IsCircularPreference m n s d) :=
  fun A ↦ decidable_of_iff (A ∈ circularPreferences m n s d) mem_circularPreferences_iff

/-- Cardinality of $\mathcal{C}_m^{s,d}$ when `1 ≤ s`, `1 ≤ d`, and `s * d ≤ m`. -/
theorem card_circularPreferences_of_le {m n s d : ℕ} [NeZero m] (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hmsd : s * d ≤ m) :
    (circularPreferences m n s d).card =
      (m * (m - s * d + s - 1).choose (s - 1)) ^ n := by
  rw [circularPreferences_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_circularGapTuples_of_le hs hd hmsd]

/-- General cardinality of $\mathcal{C}_m^{s,d}$ for `1 ≤ s` and `1 ≤ d`. -/
theorem card_circularPreferences (m n s d : ℕ) [NeZero m] (hs : 1 ≤ s) (hd : 1 ≤ d) :
    (circularPreferences m n s d).card =
      (if s * d ≤ m then m * (m - s * d + s - 1).choose (s - 1) else 0) ^ n := by
  rw [circularPreferences_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_circularGapTuples hs hd]

end ModelDefinitions

/-! ### 2. Sequential circular $s$-choice parking rule and empty spot -/

section ParkingRule

/-- One-step circular $s$-choice parking rule: given the currently occupied spots
`occ : Finset (Fin m)` and a car's tuple `t : Fin s → Fin m` (`1 ≤ s`), the car tries
`t 0, t 1, …, t ⟨s - 1, _⟩` in order and takes the first free spot; if all `s` choices
are occupied, it sweeps clockwise from its last choice `t ⟨s - 1, _⟩` to the first free spot.
(If `occ = Finset.univ`, which cannot occur when `occ.card < m`, it returns `t ⟨s - 1, _⟩`.) -/
def parkStep {m s : ℕ} (hs : 1 ≤ s) (occ : Finset (Fin m))
    (t : Fin s → Fin m) : Fin m :=
  match (List.finRange s).find? fun i ↦ decide (t i ∉ occ) with
  | some i => t i
  | none =>
    let last : Fin m := t ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
    match (List.finRange m).find? fun k ↦ decide (last + k ∉ occ) with
    | some k => last + k
    | none => last

/-- Definitional unfolding of `parkStep`. -/
theorem parkStep_def {m s : ℕ} (hs : 1 ≤ s) (occ : Finset (Fin m))
    (t : Fin s → Fin m) :
    parkStep hs occ t =
      match (List.finRange s).find? fun i ↦ decide (t i ∉ occ) with
      | some i => t i
      | none =>
        let last : Fin m := t ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
        match (List.finRange m).find? fun k ↦ decide (last + k ∉ occ) with
        | some k => last + k
        | none => last := by
  rfl

/-- If some choice `t i` is unoccupied, `parkStep` selects `t i₀` for the least index `i₀`
with `t i₀ ∉ occ`. -/
theorem parkStep_eq_of_exists {m s : ℕ} (hs : 1 ≤ s) (occ : Finset (Fin m))
    (t : Fin s → Fin m) (hex : ∃ i : Fin s, t i ∉ occ) :
    ∃ i₀ : Fin s, t i₀ ∉ occ ∧ (∀ j : Fin s, j < i₀ → t j ∈ occ) ∧
      parkStep hs occ t = t i₀ := by
  have hsome : ((List.finRange s).find? fun i ↦ decide (t i ∉ occ)).isSome := by
    rw [List.find?_isSome]
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, List.mem_finRange i, decide_eq_true hi⟩
  obtain ⟨i₀, hi₀⟩ := Option.isSome_iff_exists.mp hsome
  have hget := List.find?_eq_some_iff_getElem.mp hi₀
  rcases hget with ⟨hpred, idx, hidx, hgetElem, hprev⟩
  simp only [List.length_finRange, List.getElem_finRange] at hidx hgetElem hprev
  have hi₀_eq : (⟨idx, hidx⟩ : Fin s) = i₀ := hgetElem
  subst hi₀_eq
  refine ⟨⟨idx, hidx⟩, decide_eq_true_eq.mp hpred, fun j hj ↦ ?_, ?_⟩
  · have hjnot := hprev j.1 hj
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, not_not] at hjnot
    exact hjnot
  · rw [parkStep_def, hi₀]

/-- If all `s` choices of `t` are occupied and `occ.card < m`, `parkStep` sweeps clockwise from
`t ⟨s - 1, _⟩` by the least positive offset `k₀ : Fin m` with `t ⟨s - 1, _⟩ + k₀ ∉ occ`. -/
theorem parkStep_eq_sweep {m s : ℕ} (hs : 1 ≤ s) (occ : Finset (Fin m))
    (t : Fin s → Fin m) (hocc : occ.card < m) (hall : ∀ i : Fin s, t i ∈ occ) :
    ∃ k₀ : Fin m, 1 ≤ k₀.val ∧ t ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ + k₀ ∉ occ ∧
      (∀ k : Fin m, k < k₀ → t ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ + k ∈ occ) ∧
      parkStep hs occ t = t ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ + k₀ := by
  have hnone : ((List.finRange s).find? fun i ↦ decide (t i ∉ occ)) = none := by
    rw [List.find?_eq_none]
    intro i _
    simp [hall i]
  have hne_univ : occ ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hocc
    exact lt_irrefl m hocc
  have hex_free : ∃ y : Fin m, y ∉ occ := by
    by_contra h
    push Not at h
    apply hne_univ
    ext y
    simp [h y]
  obtain ⟨y, hy⟩ := hex_free
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hocc
  let _ : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let last : Fin m := t ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
  have hsome : ((List.finRange m).find? fun k ↦ decide (last + k ∉ occ)).isSome := by
    rw [List.find?_isSome]
    refine ⟨y - last, List.mem_finRange _, decide_eq_true ?_⟩
    simpa [last, add_sub_cancel] using hy
  obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp hsome
  have hget := List.find?_eq_some_iff_getElem.mp hk₀
  rcases hget with ⟨hpred, idx, hidx, hgetElem, hprev⟩
  simp only [List.length_finRange, List.getElem_finRange] at hidx hgetElem hprev
  have hk₀_eq : (⟨idx, hidx⟩ : Fin m) = k₀ := hgetElem
  subst hk₀_eq
  have hnot_mem : last + ⟨idx, hidx⟩ ∉ occ := decide_eq_true_eq.mp hpred
  have hk₀_pos : 1 ≤ idx := by
    by_contra h0
    have hz : idx = 0 := by omega
    subst hz
    have h0eq : (⟨0, hidx⟩ : Fin m) = 0 := rfl
    rw [h0eq, add_zero] at hnot_mem
    exact hnot_mem (hall ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩)
  refine ⟨⟨idx, hidx⟩, hk₀_pos, hnot_mem, fun k hk ↦ ?_, ?_⟩
  · have hknot := hprev k.1 hk
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, not_not] at hknot
    exact hknot
  · rw [parkStep_def, hnone]
    dsimp only
    rw [hk₀]

/-- Whenever `occ.card < m`, `parkStep` always produces a previously unoccupied spot. -/
theorem parkStep_notMem {m s : ℕ} (hs : 1 ≤ s) {occ : Finset (Fin m)}
    (hocc : occ.card < m) (t : Fin s → Fin m) :
    parkStep hs occ t ∉ occ := by
  by_cases hex : ∃ i : Fin s, t i ∉ occ
  · obtain ⟨i₀, hi₀, _, heq⟩ := parkStep_eq_of_exists hs occ t hex
    exact heq ▸ hi₀
  · push Not at hex
    obtain ⟨k₀, _, hk₀, _, heq⟩ := parkStep_eq_sweep hs occ t hocc hex
    exact heq ▸ hk₀

/-- Helper lemma: `List.find?` returns the same element for pointwise equivalent predicates. -/
private theorem list_find?_congr_decide {α : Type*} (l : List α) {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x, p x ↔ q x) :
    l.find? (fun x ↦ decide (p x)) = l.find? (fun x ↦ decide (q x)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.find?_cons]
    have hd : decide (p a) = decide (q a) := by simp [hpq a]
    rw [hd]
    cases decide (q a) <;> simp [ih]

/-- Equivariance of one parking step under clockwise rotation `x ↦ x + 1`. -/
theorem parkStep_rotate {m s : ℕ} [NeZero m] (hs : 1 ≤ s) (occ : Finset (Fin m))
    (t : Fin s → Fin m) :
    parkStep hs (occ.image (· + 1)) (fun i ↦ t i + 1) = parkStep hs occ t + 1 := by
  have hinj : Function.Injective (fun x : Fin m ↦ x + 1) := add_left_injective 1
  have hmem_iff : ∀ x : Fin m, x + 1 ∉ occ.image (· + 1) ↔ x ∉ occ := fun x ↦ by
    simp
  have hfind_s :
      ((List.finRange s).find? fun i ↦ decide (t i + 1 ∉ occ.image (· + 1))) =
        ((List.finRange s).find? fun i ↦ decide (t i ∉ occ)) :=
    list_find?_congr_decide (List.finRange s) fun i ↦ hmem_iff (t i)
  have hfind_m :
      ((List.finRange m).find? fun k ↦
          decide ((t ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ + 1) + k ∉ occ.image (· + 1))) =
        ((List.finRange m).find? fun k ↦
          decide (t ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ + k ∉ occ)) := by
    refine list_find?_congr_decide (List.finRange m) fun k ↦ ?_
    rw [add_right_comm]
    exact hmem_iff (t ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ + k)
  rw [parkStep_def, parkStep_def, hfind_s]
  cases h : (List.finRange s).find? fun i ↦ decide (t i ∉ occ) with
  | some i => rfl
  | none =>
    dsimp only
    rw [hfind_m]
    cases hm : (List.finRange m).find? fun k ↦
        decide (t ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ + k ∉ occ) with
    | some k => exact add_right_comm _ _ _
    | none => rfl

/-- The set of occupied spots after cars `0, …, k - 1` (`k ≤ n`) have parked under preference
`A : Fin n → Fin s → Fin m`. -/
def occupiedAfter {m n s : ℕ} (hs : 1 ≤ s) (A : Fin n → Fin s → Fin m) :
    (k : ℕ) → k ≤ n → Finset (Fin m)
  | 0, _ => ∅
  | k + 1, hk =>
    let occ := occupiedAfter hs A k (Nat.le_of_succ_le hk)
    insert (parkStep hs occ (A ⟨k, hk⟩)) occ

/-- After `0` cars have parked, no spots are occupied. -/
@[simp, grind =]
theorem occupiedAfter_zero {m n s : ℕ} (hs : 1 ≤ s)
    (A : Fin n → Fin s → Fin m) (h0 : 0 ≤ n := Nat.zero_le n) :
    occupiedAfter hs A 0 h0 = ∅ := by
  rfl

/-- One-step recursion for `occupiedAfter`. -/
theorem occupiedAfter_succ {m n s : ℕ} (hs : 1 ≤ s)
    (A : Fin n → Fin s → Fin m) {k : ℕ} (hk : k + 1 ≤ n) :
    occupiedAfter hs A (k + 1) hk =
      insert (parkStep hs (occupiedAfter hs A k (Nat.le_of_succ_le hk)) (A ⟨k, hk⟩))
        (occupiedAfter hs A k (Nat.le_of_succ_le hk)) := by
  rfl

/-- After `k` cars park (`k ≤ m`), exactly `k` spots are occupied. -/
theorem card_occupiedAfter {m n s : ℕ} (hs : 1 ≤ s)
    (A : Fin n → Fin s → Fin m) {k : ℕ} (hk : k ≤ n) (hkm : k ≤ m) :
    (occupiedAfter hs A k hk).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    have hprev := ih hk' (Nat.le_of_succ_le hkm)
    have hlt : (occupiedAfter hs A k hk').card < m := by omega
    rw [occupiedAfter_succ, Finset.card_insert_of_notMem (parkStep_notMem hs hlt _), hprev]

/-- Equivariance of `occupiedAfter` under clockwise rotation `x ↦ x + 1`. -/
theorem occupiedAfter_rotate {m n s : ℕ} [NeZero m] (hs : 1 ≤ s)
    (A : Fin n → Fin s → Fin m) {k : ℕ} (hk : k ≤ n) :
    occupiedAfter hs (fun c i ↦ A c i + 1) k hk =
      (occupiedAfter hs A k hk).image (· + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    rw [occupiedAfter_succ, occupiedAfter_succ, ih hk', Finset.image_insert, parkStep_rotate]

/-- The final set of occupied spots after all `n` cars have parked under `A`. -/
def occupiedSet {m n s : ℕ} (hs : 1 ≤ s) (A : Fin n → Fin s → Fin m) :
    Finset (Fin m) :=
  occupiedAfter hs A n le_rfl

/-- Definitional unfolding of `occupiedSet`. -/
theorem occupiedSet_def {m n s : ℕ} (hs : 1 ≤ s) (A : Fin n → Fin s → Fin m) :
    occupiedSet hs A = occupiedAfter hs A n le_rfl := by
  rfl

/-- When `n ≤ m`, all `n` cars park in distinct spots so `(occupiedSet hs A).card = n`. -/
theorem card_occupiedSet {m n s : ℕ} (hs : 1 ≤ s)
    (A : Fin n → Fin s → Fin m) (hnm : n ≤ m) :
    (occupiedSet hs A).card = n :=
  card_occupiedAfter hs A le_rfl hnm

/-- Equivariance of `occupiedSet` under clockwise rotation `x ↦ x + 1`. -/
theorem occupiedSet_rotate {m n s : ℕ} [NeZero m] (hs : 1 ≤ s)
    (A : Fin n → Fin s → Fin m) :
    occupiedSet hs (fun c i ↦ A c i + 1) = (occupiedSet hs A).image (· + 1) :=
  occupiedAfter_rotate hs A le_rfl

/-- The empty spot $E(A) \in \mathbb{Z}_m$ left after all cars park.
For `n = m - 1`, `Finset.univ \ occupiedSet hs A` is a singleton `{emptySpot hs A}`. -/
def emptySpot {m n s : ℕ} [NeZero m] (hs : 1 ≤ s) (A : Fin n → Fin s → Fin m) : Fin m :=
  match (List.finRange m).find? fun x ↦ decide (x ∉ occupiedSet hs A) with
  | some x => x
  | none => 0

/-- Definitional unfolding of `emptySpot`. -/
theorem emptySpot_def {m n s : ℕ} [NeZero m] (hs : 1 ≤ s) (A : Fin n → Fin s → Fin m) :
    emptySpot hs A =
      match (List.finRange m).find? fun x ↦ decide (x ∉ occupiedSet hs A) with
      | some x => x
      | none => 0 := by
  rfl

/-- Whenever `n < m` (in particular when `n = m - 1`), `emptySpot hs A` is unoccupied. -/
theorem emptySpot_notMem_occupiedSet {m n s : ℕ} [NeZero m] (hs : 1 ≤ s)
    (A : Fin n → Fin s → Fin m) (hnm : n < m) :
    emptySpot hs A ∉ occupiedSet hs A := by
  have hcard : (occupiedSet hs A).card < m := by
    rw [card_occupiedSet hs A hnm.le]
    exact hnm
  have hne : occupiedSet hs A ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hcard
    exact lt_irrefl m hcard
  have hex : ∃ x : Fin m, x ∉ occupiedSet hs A := by
    by_contra h
    push Not at h
    apply hne
    ext x
    simp [h x]
  have hsome :
      ((List.finRange m).find? fun x ↦ decide (x ∉ occupiedSet hs A)).isSome := by
    rw [List.find?_isSome]
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, List.mem_finRange x, decide_eq_true hx⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  have hpred := (List.find?_eq_some_iff_getElem.mp hx).1
  rw [emptySpot_def, hx]
  exact decide_eq_true_eq.mp hpred

/-- When `n = m - 1`, `Finset.univ \ occupiedSet hs A` is the singleton `{emptySpot hs A}`. -/
theorem univ_sdiff_occupiedSet {m n s : ℕ} [NeZero m] (hs : 1 ≤ s)
    (A : Fin n → Fin s → Fin m) (hn : n = m - 1) :
    Finset.univ \ occupiedSet hs A = {emptySpot hs A} := by
  have hm_pos : 0 < m := NeZero.pos m
  have hnm : n < m := by omega
  have hcard_sdiff : (Finset.univ \ occupiedSet hs A).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_occupiedSet hs A hnm.le]
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hmem : emptySpot hs A ∈ Finset.univ \ occupiedSet hs A :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, emptySpot_notMem_occupiedSet hs A hnm⟩
  rw [he, Finset.mem_singleton] at hmem
  rw [he, hmem]

/-- When `n = m - 1`, a spot `x : Fin m` equals `emptySpot hs A` iff `x ∉ occupiedSet hs A`. -/
@[simp]
theorem emptySpot_eq_iff {m n s : ℕ} [NeZero m] (hs : 1 ≤ s)
    (A : Fin n → Fin s → Fin m) (hn : n = m - 1) (x : Fin m) :
    emptySpot hs A = x ↔ x ∉ occupiedSet hs A := by
  have hsdiff := univ_sdiff_occupiedSet hs A hn
  have hm_pos : 0 < m := NeZero.pos m
  constructor
  · rintro rfl
    exact emptySpot_notMem_occupiedSet hs A (by omega)
  · intro hnot
    have hmem : x ∈ Finset.univ \ occupiedSet hs A :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    rw [hsdiff, Finset.mem_singleton] at hmem
    exact hmem.symm

/-- Every spot distinct from `emptySpot hs A` lies in `occupiedSet hs A` when `n = m - 1`. -/
theorem mem_occupiedSet_of_ne_emptySpot {m n s : ℕ} [NeZero m] (hs : 1 ≤ s)
    (A : Fin n → Fin s → Fin m) (hn : n = m - 1) {x : Fin m}
    (hx : x ≠ emptySpot hs A) :
    x ∈ occupiedSet hs A := by
  by_contra hnot
  exact hx ((emptySpot_eq_iff hs A hn x).mpr hnot).symm

end ParkingRule

end Papers.arxiv_2609_23607
