module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, "Exact Dominion of the
   Prism Graph: Enumeration by Congruence Class via Cyclic Words", arXiv:2601.03488,
   https://arxiv.org/abs/2601.03488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03488.Defs
public import Papers.arxiv_2601_03488.DominationAndMod0

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Classification and Exact Dominion for Odd $n \ge 5$

Formalizes the size-2 gap structure, sharp cyclic classification, and exact dominion formula
$\zeta(G_n) = 2n$ for prism graphs $G_n = C_n \square P_2$ of odd order $n \ge 5$, together with
the counterexample family refuting the monochromatic-gap claim for $n \equiv 3 \pmod 4$.

## Main declarations

- **Size-2 gap predicates**: `IsSize2GapAt`, `IsMonoSize2GapAt`, `IsMixedSize2GapAt`,
  `isSize2GapAt_iff`, `isMonoSize2GapAt_iff`, `isMixedSize2GapAt_iff`.
- **Counterexamples for $n \equiv 3 \pmod 4$**: `class_odd_counterexample_mod3`.
- **Excess and gap characterization**: `sum_colExcess_odd_eq_two`, `colExcess_eq_zero_of_eq_C`,
  `colExcess_le_one_of_isMinDomWord_odd`, `isSize2GapAt_iff_colExcess_eq_one`,
  `existsUnique_isSize2GapAt`, `colSupply_eq_two_of_ne_gap`.
- **Repaired classification and bijections**: `classification_odd_mod_one`,
  `classification_odd_mod_three`, `classification_odd`, `wordToOddMod1Idx`,
  `wordToOddMod3Idx`, `minDomWordEquivOddMod1`, `minDomWordEquivOddMod3`.
- **Exact dominion for odd $n \ge 5$**: `dominion_prismGraph_odd_mod_one`,
  `dominion_prismGraph_odd_mod_three`, `dominion_prismGraph_odd`.

## Source correspondence

- `class_odd_counterexample_mod3`, `classification_odd_mod_one`, `classification_odd_mod_three`,
  `classification_odd`: Lemma `\label{lem:class-odd}` (Section `\ref{subsec:odd}`).
- `dominion_prismGraph_odd_mod_one`, `dominion_prismGraph_odd_mod_three`,
  `dominion_prismGraph_odd`: Corollary `\label{cor:count-odd}` (Section `\ref{subsec:odd}`).

## Formalization Notes

- Lemma `\label{lem:class-odd}` in `0_Main.tex` (lines 440–457)
  claims that for every odd $n = 2m + 1 \ge 5$, the unique size-2 gap of any minimum dominating
  word is monochromatic (`C A A C` or `C B B C`). That holds for $n = 4k + 1 \ge 5$
  (`classification_odd_mod_one`), where the $2k$ empty columns induce an even number of
  singleton flips, but fails for every $n = 4k + 3 \ge 7$ (`class_odd_counterexample_mod3`,
  `classification_odd_mod_three`), where the $2k + 1$ empty columns induce an odd number of
  singleton flips and force a mixed size-2 gap (`C A B C` or `C B A C`). Corollary
  `\label{cor:count-odd}` ($\zeta(G_n) = 2n$) remains valid in both residue classes.
-/

@[expose] public section

namespace Papers.arxiv_2601_03488

/-! ### 1. Size-2 Gap Predicates and Counterexample for $n \equiv 3 \pmod 4$ -/

section GapPredicates

/-- A size-2 gap `(C, x, y, C)` with singletons `x, y ∈ {A, B}` at `(s, colSucc s)`. -/
def IsSize2GapAt {n : ℕ} (w : Fin n → ColLetter) (s : Fin n) : Prop :=
  w (colPred s) = .C ∧ (w s = .A ∨ w s = .B) ∧
    (w (colSucc s) = .A ∨ w (colSucc s) = .B) ∧ w (colSucc (colSucc s)) = .C

lemma isSize2GapAt_iff {n : ℕ} (w : Fin n → ColLetter) (s : Fin n) :
    IsSize2GapAt w s ↔
      w (colPred s) = .C ∧ (w s = .A ∨ w s = .B) ∧
        (w (colSucc s) = .A ∨ w (colSucc s) = .B) ∧ w (colSucc (colSucc s)) = .C :=
  Iff.rfl

instance instDecidablePredIsSize2GapAt {n : ℕ} (w : Fin n → ColLetter) :
    DecidablePred (IsSize2GapAt w) :=
  fun s ↦ decidable_of_iff' _ (isSize2GapAt_iff w s)

/-- A monochromatic size-2 gap `(C, A, A, C)` or `(C, B, B, C)` at `(s, colSucc s)`. -/
def IsMonoSize2GapAt {n : ℕ} (w : Fin n → ColLetter) (s : Fin n) : Prop :=
  w (colPred s) = .C ∧ ((w s = .A ∧ w (colSucc s) = .A) ∨ (w s = .B ∧ w (colSucc s) = .B)) ∧
    w (colSucc (colSucc s)) = .C

lemma isMonoSize2GapAt_iff {n : ℕ} (w : Fin n → ColLetter) (s : Fin n) :
    IsMonoSize2GapAt w s ↔
      w (colPred s) = .C ∧
        ((w s = .A ∧ w (colSucc s) = .A) ∨ (w s = .B ∧ w (colSucc s) = .B)) ∧
        w (colSucc (colSucc s)) = .C :=
  Iff.rfl

/-- A mixed size-2 gap `(C, A, B, C)` or `(C, B, A, C)` at `(s, colSucc s)`. -/
def IsMixedSize2GapAt {n : ℕ} (w : Fin n → ColLetter) (s : Fin n) : Prop :=
  w (colPred s) = .C ∧ ((w s = .A ∧ w (colSucc s) = .B) ∨ (w s = .B ∧ w (colSucc s) = .A)) ∧
    w (colSucc (colSucc s)) = .C

lemma isMixedSize2GapAt_iff {n : ℕ} (w : Fin n → ColLetter) (s : Fin n) :
    IsMixedSize2GapAt w s ↔
      w (colPred s) = .C ∧
        ((w s = .A ∧ w (colSucc s) = .B) ∨ (w s = .B ∧ w (colSucc s) = .A)) ∧
        w (colSucc (colSucc s)) = .C :=
  Iff.rfl

lemma isMonoSize2GapAt_iff_eq {n : ℕ} (w : Fin n → ColLetter) (s : Fin n) :
    IsMonoSize2GapAt w s ↔ IsSize2GapAt w s ∧ w s = w (colSucc s) := by
  rw [isMonoSize2GapAt_iff, isSize2GapAt_iff]
  cases w (colPred s) <;> cases w s <;> cases w (colSucc s) <;>
    cases w (colSucc (colSucc s)) <;> decide

lemma isMixedSize2GapAt_iff_ne {n : ℕ} (w : Fin n → ColLetter) (s : Fin n) :
    IsMixedSize2GapAt w s ↔ IsSize2GapAt w s ∧ w s ≠ w (colSucc s) := by
  rw [isMixedSize2GapAt_iff, isSize2GapAt_iff]
  cases w (colPred s) <;> cases w s <;> cases w (colSucc s) <;>
    cases w (colSucc (colSucc s)) <;> decide

@[simp]
lemma isSize2GapAt_wordShift_iff {n : ℕ} (r : ℕ) (w : Fin n → ColLetter) (s : Fin n) :
    IsSize2GapAt (wordShift r w) s ↔ IsSize2GapAt w (colAddNat s r) := by
  simp only [isSize2GapAt_iff, wordShift_apply, colAddNat_colPred, colAddNat_colSucc]

@[simp]
lemma isMonoSize2GapAt_wordShift_iff {n : ℕ} (r : ℕ) (w : Fin n → ColLetter) (s : Fin n) :
    IsMonoSize2GapAt (wordShift r w) s ↔ IsMonoSize2GapAt w (colAddNat s r) := by
  simp only [isMonoSize2GapAt_iff, wordShift_apply, colAddNat_colPred, colAddNat_colSucc]

@[simp]
lemma isMixedSize2GapAt_wordShift_iff {n : ℕ} (r : ℕ) (w : Fin n → ColLetter) (s : Fin n) :
    IsMixedSize2GapAt (wordShift r w) s ↔ IsMixedSize2GapAt w (colAddNat s r) := by
  simp only [isMixedSize2GapAt_iff, wordShift_apply, colAddNat_colPred, colAddNat_colSucc]

@[simp]
lemma isSize2GapAt_wordRowSwap_iff {n : ℕ} (w : Fin n → ColLetter) (s : Fin n) :
    IsSize2GapAt (wordRowSwap w) s ↔ IsSize2GapAt w s := by
  simp only [isSize2GapAt_iff, wordRowSwap_apply]
  cases w (colPred s) <;> cases w s <;> cases w (colSucc s) <;>
    cases w (colSucc (colSucc s)) <;> decide

@[simp]
lemma isMonoSize2GapAt_wordRowSwap_iff {n : ℕ} (w : Fin n → ColLetter) (s : Fin n) :
    IsMonoSize2GapAt (wordRowSwap w) s ↔ IsMonoSize2GapAt w s := by
  simp only [isMonoSize2GapAt_iff, wordRowSwap_apply]
  cases w (colPred s) <;> cases w s <;> cases w (colSucc s) <;>
    cases w (colSucc (colSucc s)) <;> decide

@[simp]
lemma isMixedSize2GapAt_wordRowSwap_iff {n : ℕ} (w : Fin n → ColLetter) (s : Fin n) :
    IsMixedSize2GapAt (wordRowSwap w) s ↔ IsMixedSize2GapAt w s := by
  simp only [isMixedSize2GapAt_iff, wordRowSwap_apply]
  cases w (colPred s) <;> cases w s <;> cases w (colSucc s) <;>
    cases w (colSucc (colSucc s)) <;> decide

private lemma val_colSucc_of_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    (colSucc i).val = i.val + 1 := by
  rw [val_colSucc, Nat.mod_eq_of_lt hi]

private lemma colSucc_of_lt {n m : ℕ} (hm : m + 1 < n) :
    colSucc (⟨m, by omega⟩ : Fin n) = ⟨m + 1, hm⟩ :=
  Fin.ext (val_colSucc_of_lt (i := ⟨m, by omega⟩) hm)

private lemma colSucc_eq_zero {n m : ℕ} (hm : m + 1 = n) :
    colSucc (⟨m, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
  ext; rw [val_colSucc, hm, Nat.mod_self]

private lemma colPred_of_pos {n m : ℕ} (h0 : 0 < m) (hm : m < n) :
    colPred (⟨m, hm⟩ : Fin n) = ⟨m - 1, by omega⟩ := by
  ext; rw [val_colPred]; dsimp
  rw [show m + n - 1 = (m - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma colPred_zero_eq {n m : ℕ} (hm : m + 1 = n) :
    colPred (⟨0, by omega⟩ : Fin n) = ⟨m, by omega⟩ := by
  ext; rw [val_colPred, show 0 + n - 1 = m by omega, Nat.mod_eq_of_lt (by omega)]

private lemma isMonoSize2GapAt_oddMod1Word_zero {k : ℕ} (hk : 1 ≤ k) :
    IsMonoSize2GapAt (oddMod1Word k) ⟨0, by omega⟩ := by
  rw [isMonoSize2GapAt_iff, colPred_zero_eq (m := 4 * k) rfl,
    colSucc_of_lt (m := 0) (by omega), colSucc_of_lt (m := 1) (by omega)]
  have hm1 : (4 * k - 1) % 4 = 3 := by omega
  simp [oddMod1Word_apply, show 4 * k ≠ 0 by omega, hm1]

private lemma isSize2GapAt_oddMod1Word_zero {k : ℕ} (hk : 1 ≤ k) :
    IsSize2GapAt (oddMod1Word k) ⟨0, by omega⟩ :=
  ((isMonoSize2GapAt_iff_eq _ _).mp (isMonoSize2GapAt_oddMod1Word_zero hk)).1

private lemma isMixedSize2GapAt_oddMod3Word_zero {k : ℕ} (hk : 1 ≤ k) :
    IsMixedSize2GapAt (oddMod3Word k) ⟨0, by omega⟩ := by
  rw [isMixedSize2GapAt_iff, colPred_zero_eq (m := 4 * k + 2) rfl,
    colSucc_of_lt (m := 0) (by omega), colSucc_of_lt (m := 1) (by omega)]
  simp [oddMod3Word_apply]

private lemma isSize2GapAt_oddMod3Word_zero {k : ℕ} (hk : 1 ≤ k) :
    IsSize2GapAt (oddMod3Word k) ⟨0, by omega⟩ :=
  ((isMixedSize2GapAt_iff_ne _ _).mp (isMixedSize2GapAt_oddMod3Word_zero hk)).1

private lemma not_isMonoSize2GapAt_oddMod3Word {k : ℕ} (s : Fin (4 * k + 3)) :
    ¬ IsMonoSize2GapAt (oddMod3Word k) s := by
  rw [isMonoSize2GapAt_iff]; rintro ⟨_, hmid, _⟩
  have hslt := s.isLt
  rcases Nat.eq_zero_or_pos s.val with h0 | hpos
  · have hs0 : s = ⟨0, by omega⟩ := Fin.ext h0
    rw [hs0, colSucc_of_lt (m := 0) (by omega)] at hmid
    simp only [oddMod3Word_apply, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hmid
    rcases hmid with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
  · have hrem : (s.val - 1) % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases hmod : (s.val - 1) % 4
    · have h2 : oddMod3Word k (colSucc s) = .C := by
        simp [oddMod3Word_apply, val_colSucc_of_lt (by omega : s.val + 1 < 4 * k + 3),
          show s.val % 4 = 1 by omega]
      rw [h2] at hmid; rcases hmid with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · have h1 : oddMod3Word k s = .C := by simp [oddMod3Word_apply, Nat.ne_of_gt hpos, hmod]
      rw [h1] at hmid; rcases hmid with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · have h2 : oddMod3Word k (colSucc s) = .C := by
        simp [oddMod3Word_apply, val_colSucc_of_lt (by omega : s.val + 1 < 4 * k + 3),
          show s.val % 4 = 3 by omega]
      rw [h2] at hmid; rcases hmid with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · have h1 : oddMod3Word k s = .C := by simp [oddMod3Word_apply, Nat.ne_of_gt hpos, hmod]
      rw [h1] at hmid; rcases hmid with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

/-- **Counterexample to Lemma `lem:class-odd`**: for every $n = 4k + 3 \ge 7$ ($k \ge 1$),
`oddMod3Word k = B (A C B C)^k` is a minimum dominating word of $G_{4k+3}$ whose unique size-2 gap
is mixed (`C B A C`) and which contains no monochromatic size-2 gap. -/
theorem class_odd_counterexample_mod3 {k : ℕ} (hk : 1 ≤ k) :
    IsMinDomWord (oddMod3Word k) ∧
      (∃ s : Fin (4 * k + 3), IsMixedSize2GapAt (oddMod3Word k) s) ∧
      (∀ s : Fin (4 * k + 3), ¬ IsMonoSize2GapAt (oddMod3Word k) s) :=
  ⟨⟨isDomWord_oddMod3Word k,
      (wordWeight_oddMod3Word k).trans (dominationNumber_prismGraph_mod_three k).symm⟩,
    ⟨⟨0, by omega⟩, isMixedSize2GapAt_oddMod3Word_zero hk⟩,
    not_isMonoSize2GapAt_oddMod3Word⟩

end GapPredicates

/-! ### 2. Excess and Size-2 Gap Characterization for Odd $n \ge 5$ -/

section OddExcess

/-- Any minimum dominating word of $G_n$ for odd $n \ge 5$ has total excess supply equal to `2`. -/
theorem sum_colExcess_odd_eq_two {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {w : Fin n → ColLetter} (hw : IsMinDomWord w) :
    ∑ j : Fin n, colExcess w j = 2 := by
  have hsum := sum_colExcess_eq hw.1
  have hwt := hw.2
  rw [dominationNumber_prismGraph (by omega)] at hwt
  have hmod0 : n % 4 ≠ 0 := by omega
  have hmod2 : n % 4 ≠ 2 := by omega
  simp only [hmod0, hmod2, ↓reduceIte] at hwt
  omega

/-- In a `D`-free dominating word, every `C` column has zero excess supply. -/
theorem colExcess_eq_zero_of_eq_C {n : ℕ} {w : Fin n → ColLetter} (hw : IsDomWord w)
    (hnoD : ∀ j : Fin n, w j ≠ .D) {i : Fin n} (hi : w i = .C) :
    colExcess w i = 0 := by
  rcases c_forces_comp_of_isDomWord hw hi ⟨hnoD _, hnoD _⟩ with ⟨hp, hs⟩ | ⟨hp, hs⟩ <;>
    simp [colExcess_def, colSupply_def, hi, hp, hs]

private lemma colExcess_eq_of_ne_C {n : ℕ} {w : Fin n → ColLetter}
    (hnoD : ∀ j : Fin n, w j ≠ .D) {i : Fin n} (hi : w i ≠ .C) :
    colExcess w i = (w (colPred i)).weight + (w (colSucc i)).weight := by
  have h1 : (w i).weight = 1 := by have := hnoD i; cases h : w i <;> simp_all
  rw [colExcess_def, colSupply_def, h1]; omega

/-- Every column of a minimum dominating word of $G_n$ (odd $n \ge 5$) has excess at most `1`. -/
theorem colExcess_le_one_of_isMinDomWord_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {w : Fin n → ColLetter} (hw : IsMinDomWord w) (i : Fin n) :
    colExcess w i ≤ 1 := by
  have hnoD : ∀ j : Fin n, w j ≠ .D := no_D_of_isMinDomWord (by omega) (by omega) hw
  have hsum := sum_colExcess_odd_eq_two hn hodd hw
  have hwt_le : ∀ j, (w j).weight ≤ 1 := fun j ↦ by have := hnoD j; cases h : w j <;> simp_all
  by_contra hgt
  have hi_neC : w i ≠ .C := fun hC ↦ by
    rw [colExcess_eq_zero_of_eq_C hw.1 hnoD hC] at hgt; omega
  have hex_i := colExcess_eq_of_ne_C hnoD hi_neC
  have hp_le := hwt_le (colPred i)
  have hs_le := hwt_le (colSucc i)
  have hs_wt : (w (colSucc i)).weight = 1 := by omega
  have hs_neC : w (colSucc i) ≠ .C := fun hC ↦ by rw [hC, ColLetter.weight_C] at hs_wt; omega
  have hi_wt : (w i).weight = 1 := by have := hnoD i; cases h : w i <;> simp_all
  have hs_ge1 : 1 ≤ colExcess w (colSucc i) := by
    rw [colExcess_eq_of_ne_C hnoD hs_neC, colPred_colSucc, hi_wt]; omega
  have hpair : colExcess w i + colExcess w (colSucc i) ≤ ∑ j : Fin n, colExcess w j := by
    have hp := Finset.sum_le_sum_of_subset (f := colExcess w)
      (Finset.subset_univ ({colSucc i, i} : Finset (Fin n)))
    rwa [Finset.sum_pair (colSucc_ne_self (by omega) i), add_comm] at hp
  omega

/-- In a `D`-free dominating word, a size-2 gap at `s` is equivalent to `colExcess = 1` at both
`s` and `colSucc s`. -/
theorem isSize2GapAt_iff_colExcess_eq_one {n : ℕ} {w : Fin n → ColLetter}
    (hw : IsDomWord w) (hnoD : ∀ j : Fin n, w j ≠ .D) (s : Fin n) :
    IsSize2GapAt w s ↔ colExcess w s = 1 ∧ colExcess w (colSucc s) = 1 := by
  rw [isSize2GapAt_iff]
  constructor
  · rintro ⟨hp, hs, hss, hsss⟩
    refine ⟨?_, ?_⟩ <;> rcases hs with hs | hs <;> rcases hss with hss | hss <;>
      simp [colExcess_def, colSupply_def, colPred_colSucc, hp, hs, hss, hsss]
  · rintro ⟨hs1, hss1⟩
    have hs_neC : w s ≠ .C := fun hC ↦ by
      rw [colExcess_eq_zero_of_eq_C hw hnoD hC] at hs1; omega
    have hss_neC : w (colSucc s) ≠ .C := fun hC ↦ by
      rw [colExcess_eq_zero_of_eq_C hw hnoD hC] at hss1; omega
    have hs_ab : w s = .A ∨ w s = .B := by have := hnoD s; cases h : w s <;> simp_all
    have hss_ab : w (colSucc s) = .A ∨ w (colSucc s) = .B := by
      have := hnoD (colSucc s); cases h : w (colSucc s) <;> simp_all
    have hs_wt : (w s).weight = 1 := by rcases hs_ab with h | h <;> simp [h]
    have hss_wt : (w (colSucc s)).weight = 1 := by rcases hss_ab with h | h <;> simp [h]
    rw [colExcess_eq_of_ne_C hnoD hs_neC, hss_wt] at hs1
    rw [colExcess_eq_of_ne_C hnoD hss_neC, colPred_colSucc, hs_wt] at hss1
    exact ⟨(ColLetter.weight_eq_zero_iff _).mp (by omega), hs_ab, hss_ab,
      (ColLetter.weight_eq_zero_iff _).mp (by omega)⟩

private lemma card_excess_one_eq_two {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {w : Fin n → ColLetter} (hw : IsMinDomWord w) :
    (Finset.univ.filter fun j : Fin n ↦ colExcess w j = 1).card = 2 := by
  have hle1 := colExcess_le_one_of_isMinDomWord_odd hn hodd hw
  have hsum := sum_colExcess_odd_eq_two hn hodd hw
  rw [Finset.card_filter]
  have hsum_eq :
      ∑ j : Fin n, (if colExcess w j = 1 then 1 else 0) = ∑ j : Fin n, colExcess w j :=
    Finset.sum_congr rfl fun j _ ↦ by have := hle1 j; split_ifs with hj1 <;> omega
  omega

private lemma filter_excess_one_eq_pair {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {w : Fin n → ColLetter} (hw : IsMinDomWord w) {s : Fin n} (hs : IsSize2GapAt w s) :
    (Finset.univ.filter fun j : Fin n ↦ colExcess w j = 1) = {s, colSucc s} := by
  have hnoD : ∀ j : Fin n, w j ≠ .D := no_D_of_isMinDomWord (by omega) (by omega) hw
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by
    rw [Finset.card_pair (colSucc_ne_self (by omega) s).symm,
      card_excess_one_eq_two hn hodd hw])).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases ((isSize2GapAt_iff_colExcess_eq_one hw.1 hnoD s).mp hs) with ⟨hs1, hss1⟩
  rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩

/-- Every minimum dominating word of $G_n$ for odd $n \ge 5$ admits a unique size-2 gap. -/
theorem existsUnique_isSize2GapAt {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {w : Fin n → ColLetter} (hw : IsMinDomWord w) :
    ∃! s : Fin n, IsSize2GapAt w s := by
  have hnoD : ∀ j : Fin n, w j ≠ .D := no_D_of_isMinDomWord (by omega) (by omega) hw
  have hle1 := colExcess_le_one_of_isMinDomWord_odd hn hodd hw
  obtain ⟨a, b, _, hSab⟩ := Finset.card_eq_two.mp (card_excess_one_eq_two hn hodd hw)
  have haS : a ∈ Finset.univ.filter fun j : Fin n ↦ colExcess w j = 1 := by
    rw [hSab]; exact Finset.mem_insert_self a {b}
  have ha : colExcess w a = 1 := (Finset.mem_filter.mp haS).2
  have ha_neC : w a ≠ .C := fun hC ↦ by
    rw [colExcess_eq_zero_of_eq_C hw.1 hnoD hC] at ha; omega
  have ha_wt : (w a).weight = 1 := by have := hnoD a; cases h : w a <;> simp_all
  have ha_sum := colExcess_eq_of_ne_C hnoD ha_neC
  have hex : ∃ s : Fin n, IsSize2GapAt w s := by
    by_cases hsucc0 : (w (colSucc a)).weight = 0
    · have hp_wt : (w (colPred a)).weight = 1 := by omega
      have hp_neC : w (colPred a) ≠ .C := fun hC ↦ by
        rw [hC, ColLetter.weight_C] at hp_wt; omega
      have hp_ex : colExcess w (colPred a) = 1 := by
        have := colExcess_eq_of_ne_C hnoD hp_neC; have := hle1 (colPred a)
        rw [colSucc_colPred, ha_wt] at *; omega
      exact ⟨colPred a, (isSize2GapAt_iff_colExcess_eq_one hw.1 hnoD _).mpr
        (by rw [colSucc_colPred]; exact ⟨hp_ex, ha⟩)⟩
    · have hs_neC : w (colSucc a) ≠ .C := fun hC ↦ by
        rw [hC, ColLetter.weight_C] at hsucc0; exact hsucc0 rfl
      have hs_ex : colExcess w (colSucc a) = 1 := by
        have := colExcess_eq_of_ne_C hnoD hs_neC; have := hle1 (colSucc a)
        rw [colPred_colSucc, ha_wt] at *; omega
      exact ⟨a, (isSize2GapAt_iff_colExcess_eq_one hw.1 hnoD a).mpr ⟨ha, hs_ex⟩⟩
  obtain ⟨s, hs⟩ := hex
  refine ⟨s, hs, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ ({s, colSucc s} : Finset (Fin n)) := by
    rw [← filter_excess_one_eq_pair hn hodd hw hs]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((isSize2GapAt_iff_colExcess_eq_one hw.1 hnoD t).mp ht).1⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem
  rcases ht_mem with rfl | rfl
  · rfl
  · have hC : w (colSucc (colSucc s)) = .C := ((isSize2GapAt_iff w s).mp hs).2.2.2
    have hAB : w (colSucc (colSucc s)) = .A ∨ w (colSucc (colSucc s)) = .B :=
      ((isSize2GapAt_iff w (colSucc s)).mp ht).2.2.1
    rcases hAB with h | h <;> rw [hC] at h <;> cases h

/-- Outside the unique size-2 gap `{s, colSucc s}`, every column of a minimum dominating word
for odd $n \ge 5$ has tight local supply `2`. -/
theorem colSupply_eq_two_of_ne_gap {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {w : Fin n → ColLetter} (hw : IsMinDomWord w) {s j : Fin n}
    (hs : IsSize2GapAt w s) (hjs : j ≠ s) (hjs' : j ≠ colSucc s) :
    colSupply w j = 2 := by
  have hj_not : j ∉ Finset.univ.filter (fun i : Fin n ↦ colExcess w i = 1) := by
    rw [filter_excess_one_eq_pair hn hodd hw hs]; simp [hjs, hjs']
  have hj_ne1 : colExcess w j ≠ 1 := fun h1 ↦
    hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
  have hj_le1 := colExcess_le_one_of_isMinDomWord_odd hn hodd hw j
  exact (colExcess_eq_zero_iff hw.1 j).mp (by omega)

end OddExcess

/-! ### 3. Repaired Classification and Exact Dominion for Odd $n \ge 5$ -/

section OddClassification

private def altPat (m : ℕ) : ColLetter :=
  match (m - 1) % 4 with | 0 => .A | 1 => .C | 2 => .B | _ => .C

private lemma chain_trace_of_gap_zero {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {u : Fin n → ColLetter} (hu : IsMinDomWord u)
    (hu_gap : IsSize2GapAt u ⟨0, by omega⟩) (hu1 : u ⟨1, by omega⟩ = .A) :
    (∀ m : ℕ, 1 ≤ m → ∀ hm : m < n, u ⟨m, hm⟩ = altPat m) ∧
      ((u ⟨n - 2, by omega⟩ = .A ∧ u ⟨0, by omega⟩ = .B) ∨
        (u ⟨n - 2, by omega⟩ = .B ∧ u ⟨0, by omega⟩ = .A)) := by
  have hu_noD : ∀ i, u i ≠ .D := no_D_of_isMinDomWord (by omega) (by omega) hu
  have hu_sup : ∀ i : Fin n, 2 ≤ i.val → colSupply u i = 2 := by
    intro i hi
    have h0 : i ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have h1 : i ≠ colSucc ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h
      rw [val_colSucc] at this; dsimp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    exact colSupply_eq_two_of_ne_gap hn hodd hu hu_gap h0 h1
  have hchain : ∀ m : ℕ, 1 ≤ m → ∀ hm : m < n, u ⟨m, hm⟩ = altPat m := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 hmn
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · rw [hu1]; rfl
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm2) with rfl | hm3
        · have h2 := ((isSize2GapAt_iff u ⟨0, by omega⟩).mp hu_gap).2.2.2
          rw [colSucc_of_lt (m := 0) (by omega), colSucc_of_lt (m := 1) (by omega)] at h2
          rw [h2]; rfl
        · let j : Fin n := ⟨m - 1, by omega⟩
          have hcol := colSupply_eq_two_imp hu.1 (hu_sup j (by dsimp [j]; omega))
          have hp : colPred j = ⟨m - 2, by omega⟩ :=
            colPred_of_pos (n := n) (m := m - 1) (by omega) (by omega)
          have hs : colSucc j = ⟨m, hmn⟩ := by
            ext; rw [val_colSucc_of_lt (by dsimp [j]; omega)]; dsimp [j]; omega
          have ihm1 : u j = altPat (m - 1) := ih (m - 1) (by omega) (by omega) (by omega)
          have ihm2 : u (colPred j) = altPat (m - 2) := by
            rw [hp]; exact ih (m - 2) (by omega) (by omega) (by omega)
          have hrem : (m - 2) % 4 < 4 := Nat.mod_lt _ (by decide)
          interval_cases hmod : (m - 2) % 4
          · have hjA : u j = .A := by
              have hm' : (m - 1 - 1) % 4 = 0 := by omega
              simpa [altPat, hm'] using ihm1
            have hC : u (colSucc j) = .C := (hcol.2.1 (Or.inl hjA)).2
            rw [hs] at hC; have hm' : (m - 1) % 4 = 1 := by omega
            simp [hC, altPat, hm']
          · have hjC : u j = .C := by
              have hm' : (m - 1 - 1) % 4 = 1 := by omega
              simpa [altPat, hm'] using ihm1
            have hpA : u (colPred j) = .A := by
              have hm' : (m - 2 - 1) % 4 = 0 := by omega
              simpa [altPat, hm'] using ihm2
            rcases hcol.2.2 hjC with ⟨_, hB⟩ | ⟨hpB, _⟩ | ⟨_, hD⟩ | ⟨hD, _⟩
            · rw [hs] at hB; have hm' : (m - 1) % 4 = 2 := by omega
              simp [hB, altPat, hm']
            · rw [hpA] at hpB; cases hpB
            · exact absurd hD (hu_noD _)
            · exact absurd hD (hu_noD _)
          · have hjB : u j = .B := by
              have hm' : (m - 1 - 1) % 4 = 2 := by omega
              simpa [altPat, hm'] using ihm1
            have hC : u (colSucc j) = .C := (hcol.2.1 (Or.inr hjB)).2
            rw [hs] at hC; have hm' : (m - 1) % 4 = 3 := by omega
            simp [hC, altPat, hm']
          · have hjC : u j = .C := by
              have hm' : (m - 1 - 1) % 4 = 3 := by omega
              simpa [altPat, hm'] using ihm1
            have hpB : u (colPred j) = .B := by
              have hm' : (m - 2 - 1) % 4 = 2 := by omega
              simpa [altPat, hm'] using ihm2
            rcases hcol.2.2 hjC with ⟨hpA, _⟩ | ⟨_, hA⟩ | ⟨_, hD⟩ | ⟨hD, _⟩
            · rw [hpB] at hpA; cases hpA
            · rw [hs] at hA; have hm' : (m - 1) % 4 = 0 := by omega
              simp [hA, altPat, hm']
            · exact absurd hD (hu_noD _)
            · exact absurd hD (hu_noD _)
  refine ⟨hchain, ?_⟩
  let jlast : Fin n := ⟨n - 1, by omega⟩
  have hj_sup : colSupply u jlast = 2 := hu_sup jlast (by dsimp [jlast]; omega)
  have hjC : u jlast = .C := by
    have hp := ((isSize2GapAt_iff u ⟨0, by omega⟩).mp hu_gap).1
    rwa [colPred_zero_eq (m := n - 1) (by omega)] at hp
  have hj_pred : colPred jlast = ⟨n - 2, by omega⟩ :=
    colPred_of_pos (n := n) (m := n - 1) (by omega) (by omega)
  have hj_succ : colSucc jlast = ⟨0, by omega⟩ :=
    colSucc_eq_zero (n := n) (m := n - 1) (by omega)
  rcases (colSupply_eq_two_imp hu.1 hj_sup).2.2 hjC with
    ⟨hpA, hsB⟩ | ⟨hpB, hsA⟩ | ⟨_, hD⟩ | ⟨hD, _⟩
  · rw [hj_pred] at hpA; rw [hj_succ] at hsB; exact Or.inl ⟨hpA, hsB⟩
  · rw [hj_pred] at hpB; rw [hj_succ] at hsA; exact Or.inr ⟨hpB, hsA⟩
  · exact absurd hD (hu_noD _)
  · exact absurd hD (hu_noD _)

private lemma eq_oddMod1Word_of_gap_zero {k : ℕ} (hk : 1 ≤ k)
    {u : Fin (4 * k + 1) → ColLetter} (hu : IsMinDomWord u)
    (hu_gap : IsSize2GapAt u ⟨0, by omega⟩) (hu1 : u ⟨1, by omega⟩ = .A) :
    u = oddMod1Word k := by
  obtain ⟨hchain, hwrap⟩ := chain_trace_of_gap_zero (by omega) (by omega) hu hu_gap hu1
  have hpen : u ⟨4 * k + 1 - 2, by omega⟩ = .B := by
    rw [hchain (4 * k + 1 - 2) (by omega) (by omega), altPat,
      show (4 * k + 1 - 2 - 1) % 4 = 2 by omega]; rfl
  have hu0 : u ⟨0, by omega⟩ = .A := by
    rcases hwrap with ⟨hA, _⟩ | ⟨_, hA⟩
    · rw [hpen] at hA; cases hA
    · exact hA
  funext i
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi0, hu0]; simp
  · change u ⟨i.val, i.isLt⟩ = _
    rw [hchain i.val hpos i.isLt]
    simp only [altPat, oddMod1Word_apply, Nat.ne_of_gt hpos, ↓reduceIte]; rfl

private lemma eq_oddMod3Word_of_gap_zero {k : ℕ} (hk : 1 ≤ k)
    {u : Fin (4 * k + 3) → ColLetter} (hu : IsMinDomWord u)
    (hu_gap : IsSize2GapAt u ⟨0, by omega⟩) (hu1 : u ⟨1, by omega⟩ = .A) :
    u = oddMod3Word k := by
  obtain ⟨hchain, hwrap⟩ := chain_trace_of_gap_zero (by omega) (by omega) hu hu_gap hu1
  have hpen : u ⟨4 * k + 3 - 2, by omega⟩ = .A := by
    have hm : (4 * k + 3 - 2 - 1) % 4 = 0 := by omega
    simpa [altPat, hm] using hchain (4 * k + 3 - 2) (by omega) (by omega)
  have hu0 : u ⟨0, by omega⟩ = .B := by
    rcases hwrap with ⟨_, hB⟩ | ⟨hB, _⟩
    · exact hB
    · rw [hpen] at hB; cases hB
  funext i
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi0, hu0]; simp
  · change u ⟨i.val, i.isLt⟩ = _
    rw [hchain i.val hpos i.isLt]
    simp only [altPat, oddMod3Word_apply, Nat.ne_of_gt hpos, ↓reduceIte]; rfl

private def gapStart {n : ℕ} (hn : 0 < n) (w : Fin n → ColLetter) : Fin n :=
  ⟨(Finset.univ.filter fun s : Fin n ↦ IsSize2GapAt w s).sum Fin.val % n, Nat.mod_lt _ hn⟩

private lemma gapStart_eq_of_unique {n : ℕ} (hn : 0 < n) {w : Fin n → ColLetter} {s : Fin n}
    (hs : IsSize2GapAt w s) (huniq : ∀ t : Fin n, IsSize2GapAt w t → t = s) :
    gapStart hn w = s := by
  ext
  have hfilt : (Finset.univ.filter fun t : Fin n ↦ IsSize2GapAt w t) = {s} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq t, fun h ↦ h ▸ hs⟩
  simp [gapStart, hfilt, Nat.mod_eq_of_lt s.isLt]

private def negShift {n : ℕ} (hn : 0 < n) (s : Fin n) : Fin n :=
  if h : s.val = 0 then ⟨0, hn⟩ else ⟨n - s.val, by omega⟩

private lemma negShift_negShift {n : ℕ} (hn : 0 < n) (r : Fin n) :
    negShift hn (negShift hn r) = r := by
  ext; have := r.isLt; unfold negShift; split_ifs with h1 h2 h2
  · exact h1.symm
  · dsimp at h2; omega
  · dsimp at h2; omega
  · dsimp; omega

private lemma negShift_colAddNat {n : ℕ} (hn : 0 < n) (r : Fin n) :
    colAddNat (negShift hn r) r.val = ⟨0, hn⟩ := by
  ext; have := r.isLt; unfold negShift; split_ifs with h0
  · simp [h0]
  · simp only [val_colAddNat]
    rw [show (n - r.val) + r.val = n by omega, Nat.mod_self]

private lemma wordShift_negShift_cancel {n : ℕ} (hn : 0 < n) (s : Fin n)
    (w : Fin n → ColLetter) :
    wordShift (negShift hn s).val (wordShift s.val w) = w := by
  ext i; simp only [wordShift_apply, colAddNat_add]; congr 1; ext
  have hilt := i.isLt; have := s.isLt; unfold negShift; split_ifs with h0
  · simp [h0]
  · simp only [val_colAddNat]
    rw [show i.val + (n - s.val + s.val) = i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hilt]

/-- Recover the shift and row-swap parameters `(r, b)` from a word of length `4 * k + 1`. -/
def wordToOddMod1Idx (k : ℕ) (w : Fin (4 * k + 1) → ColLetter) : Fin (4 * k + 1) × Bool :=
  let s : Fin (4 * k + 1) :=
    ⟨(Finset.univ.filter fun t : Fin (4 * k + 1) ↦ IsSize2GapAt w t).sum Fin.val %
      (4 * k + 1), Nat.mod_lt _ (by omega)⟩
  (if h : s.val = 0 then ⟨0, by omega⟩
    else ⟨4 * k + 1 - s.val, Nat.sub_lt (by omega) (Nat.pos_of_ne_zero h)⟩,
    decide (w s = .B))

/-- Recover the shift and row-swap parameters `(r, b)` from a word of length `4 * k + 3`. -/
def wordToOddMod3Idx (k : ℕ) (w : Fin (4 * k + 3) → ColLetter) : Fin (4 * k + 3) × Bool :=
  let s : Fin (4 * k + 3) :=
    ⟨(Finset.univ.filter fun t : Fin (4 * k + 3) ↦ IsSize2GapAt w t).sum Fin.val %
      (4 * k + 3), Nat.mod_lt _ (by omega)⟩
  (if h : s.val = 0 then ⟨0, by omega⟩
    else ⟨4 * k + 3 - s.val, Nat.sub_lt (by omega) (Nat.pos_of_ne_zero h)⟩,
    decide (w s = .A))

private lemma idxOf_shift {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {w₀ : Fin n → ColLetter} (hw₀ : IsMinDomWord w₀) (hgap₀ : IsSize2GapAt w₀ ⟨0, by omega⟩)
    (hc₀ : w₀ ⟨0, by omega⟩ = .A ∨ w₀ ⟨0, by omega⟩ = .B) (p : Fin n × Bool) :
    (let s := gapStart (by omega) (wordShift p.1.val (if p.2 then wordRowSwap w₀ else w₀))
     (negShift (by omega) s,
       decide (wordShift p.1.val (if p.2 then wordRowSwap w₀ else w₀) s =
         (w₀ ⟨0, by omega⟩).rowSwap))) = p := by
  rcases p with ⟨r, b⟩
  let u := if b then wordRowSwap w₀ else w₀
  have hu_min : IsMinDomWord u := by dsimp [u]; cases b <;> simp [hw₀]
  have hu_gap : IsSize2GapAt u ⟨0, by omega⟩ := by dsimp [u]; cases b <;> simp [hgap₀]
  have hcol0 := negShift_colAddNat (by omega : 0 < n) r
  have hw_gap : IsSize2GapAt (wordShift r.val u) (negShift (by omega) r) := by
    rw [isSize2GapAt_wordShift_iff, hcol0]; exact hu_gap
  obtain ⟨_, _, huniq⟩ := existsUnique_isSize2GapAt hn hodd
    ((isMinDomWord_wordShift_iff _ _).mpr hu_min)
  have hgap := gapStart_eq_of_unique (by omega : 0 < n) hw_gap
    fun t ht ↦ (huniq t ht).trans (huniq _ hw_gap).symm
  have hval : wordShift r.val u (negShift (by omega) r) = u ⟨0, by omega⟩ := by
    rw [wordShift_apply, hcol0]
  have hdec : decide (u ⟨0, by omega⟩ = (w₀ ⟨0, by omega⟩).rowSwap) = b := by
    dsimp [u]; rcases hc₀ with h | h <;> cases b <;> simp [h]
  dsimp only; rw [hgap, negShift_negShift, hval, hdec]

private lemma isMinDomWord_oddMod1Word {k : ℕ} (hk : 1 ≤ k) :
    IsMinDomWord (oddMod1Word k) :=
  ⟨isDomWord_oddMod1Word k,
    (wordWeight_oddMod1Word k).trans (dominationNumber_prismGraph_mod_one hk).symm⟩

private lemma isMinDomWord_oddMod3Word (k : ℕ) :
    IsMinDomWord (oddMod3Word k) :=
  ⟨isDomWord_oddMod3Word k,
    (wordWeight_oddMod3Word k).trans (dominationNumber_prismGraph_mod_three k).symm⟩

@[simp]
lemma wordToOddMod1Idx_shift {k : ℕ} (hk : 1 ≤ k) (p : Fin (4 * k + 1) × Bool) :
    wordToOddMod1Idx k
      (wordShift p.1.val (if p.2 then wordRowSwap (oddMod1Word k) else oddMod1Word k)) = p := by
  have hc₀ : oddMod1Word k ⟨0, by omega⟩ = .A := by simp
  have h := idxOf_shift (by omega) (by omega) (isMinDomWord_oddMod1Word hk)
    (isSize2GapAt_oddMod1Word_zero hk) (Or.inl hc₀) p
  rwa [hc₀, ColLetter.rowSwap_A] at h

@[simp]
lemma wordToOddMod3Idx_shift {k : ℕ} (hk : 1 ≤ k) (p : Fin (4 * k + 3) × Bool) :
    wordToOddMod3Idx k
      (wordShift p.1.val (if p.2 then wordRowSwap (oddMod3Word k) else oddMod3Word k)) = p := by
  have hc₀ : oddMod3Word k ⟨0, by omega⟩ = .B := by simp
  have h := idxOf_shift (by omega) (by omega) (isMinDomWord_oddMod3Word k)
    (isSize2GapAt_oddMod3Word_zero hk) (Or.inr hc₀) p
  rwa [hc₀, ColLetter.rowSwap_B] at h

private lemma classification_of_aligned {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {w₀ : Fin n → ColLetter}
    (halign : ∀ u : Fin n → ColLetter, IsMinDomWord u → IsSize2GapAt u ⟨0, by omega⟩ →
      u ⟨1, by omega⟩ = .A → u = w₀)
    {w : Fin n → ColLetter} (hw : IsMinDomWord w) :
    ∃ p : Fin n × Bool, w = wordShift p.1.val (if p.2 then wordRowSwap w₀ else w₀) := by
  obtain ⟨s, hs, _⟩ := existsUnique_isSize2GapAt hn hodd hw
  let u := wordShift s.val w
  have hu_min : IsMinDomWord u := (isMinDomWord_wordShift_iff s.val w).mpr hw
  have hcol0 : colAddNat ⟨0, by omega⟩ s = s := by
    ext; simp [val_colAddNat, Nat.mod_eq_of_lt s.isLt]
  have hu_gap : IsSize2GapAt u ⟨0, by omega⟩ := by
    rw [isSize2GapAt_wordShift_iff, hcol0]; exact hs
  have hu1_ab : u ⟨1, by omega⟩ = .A ∨ u ⟨1, by omega⟩ = .B := by
    have h := ((isSize2GapAt_iff u ⟨0, by omega⟩).mp hu_gap).2.2.1
    rwa [colSucc_of_lt (by omega)] at h
  rcases hu1_ab with hu1 | hu1
  · refine ⟨(negShift (by omega) s, false), ?_⟩
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    rw [← halign u hu_min hu_gap hu1]
    exact (wordShift_negShift_cancel (by omega) s w).symm
  · have hu'1 : wordRowSwap u ⟨1, by omega⟩ = .A := by rw [wordRowSwap_apply, hu1]; rfl
    have hu_eq : u = wordRowSwap w₀ := by
      rw [← halign (wordRowSwap u) ((isMinDomWord_wordRowSwap_iff u).mpr hu_min)
        ((isSize2GapAt_wordRowSwap_iff u _).mpr hu_gap) hu'1, wordRowSwap_wordRowSwap]
    refine ⟨(negShift (by omega) s, true), ?_⟩
    dsimp only [↓reduceIte]
    rw [← hu_eq]
    exact (wordShift_negShift_cancel (by omega) s w).symm

/-- **Repaired classification for $n \equiv 1 \pmod 4$** (`lem:class-odd`): every minimum
dominating word of $G_{4k+1}$ ($k \ge 1$) is uniquely a cyclic shift of `oddMod1Word k` or its
row-swap. -/
theorem classification_odd_mod_one {k : ℕ} (hk : 1 ≤ k)
    {w : Fin (4 * k + 1) → ColLetter} (hw : IsMinDomWord w) :
    ∃! p : Fin (4 * k + 1) × Bool,
      w = wordShift p.1.val (if p.2 then wordRowSwap (oddMod1Word k) else oddMod1Word k) := by
  obtain ⟨p, hp⟩ := classification_of_aligned (by omega) (by omega)
    (fun _ hu hgap hu1 ↦ eq_oddMod1Word_of_gap_zero hk hu hgap hu1) hw
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  simpa [hp, wordToOddMod1Idx_shift hk] using (congrArg (wordToOddMod1Idx k) hq).symm

/-- **Repaired classification for $n \equiv 3 \pmod 4$** (`lem:class-odd`): every minimum
dominating word of $G_{4k+3}$ ($k \ge 1$) is uniquely a cyclic shift of `oddMod3Word k` or its
row-swap. -/
theorem classification_odd_mod_three {k : ℕ} (hk : 1 ≤ k)
    {w : Fin (4 * k + 3) → ColLetter} (hw : IsMinDomWord w) :
    ∃! p : Fin (4 * k + 3) × Bool,
      w = wordShift p.1.val (if p.2 then wordRowSwap (oddMod3Word k) else oddMod3Word k) := by
  obtain ⟨p, hp⟩ := classification_of_aligned (by omega) (by omega)
    (fun _ hu hgap hu1 ↦ eq_oddMod3Word_of_gap_zero hk hu hgap hu1) hw
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  simpa [hp, wordToOddMod3Idx_shift hk] using (congrArg (wordToOddMod3Idx k) hq).symm

private lemma gap_unique_at_zero_of_shifted {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {w₀ : Fin n → ColLetter} (hw₀ : IsMinDomWord w₀) (hgap₀ : IsSize2GapAt w₀ ⟨0, by omega⟩)
    {r s : Fin n} {b : Bool}
    (hs : IsSize2GapAt (wordShift r.val (if b then wordRowSwap w₀ else w₀)) s) :
    colAddNat s r.val = ⟨0, by omega⟩ := by
  let u := if b then wordRowSwap w₀ else w₀
  have hu_min : IsMinDomWord u := by dsimp [u]; cases b <;> simp [hw₀]
  have hu_gap : IsSize2GapAt u ⟨0, by omega⟩ := by dsimp [u]; cases b <;> simp [hgap₀]
  obtain ⟨_, _, huniq⟩ := existsUnique_isSize2GapAt hn hodd hu_min
  exact (huniq _ ((isSize2GapAt_wordShift_iff r.val u s).mp hs)).trans (huniq _ hu_gap).symm

/-- **Combined repaired classification for odd $n \ge 5$** (`lem:class-odd`): every minimum
dominating word has a unique size-2 gap, which is monochromatic for $n \equiv 1 \pmod 4$ and
mixed for $n \equiv 3 \pmod 4$. -/
theorem classification_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {w : Fin n → ColLetter} (hw : IsMinDomWord w) :
    (∃! s : Fin n, IsSize2GapAt w s) ∧
      (n % 4 = 1 → ∀ s : Fin n, IsSize2GapAt w s → IsMonoSize2GapAt w s) ∧
      (n % 4 = 3 → ∀ s : Fin n, IsSize2GapAt w s → IsMixedSize2GapAt w s) := by
  refine ⟨existsUnique_isSize2GapAt hn hodd hw, ?_, ?_⟩
  · intro hmod1 s hs
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    have hk : 1 ≤ k := by omega
    obtain ⟨⟨r, b⟩, rfl, _⟩ := classification_odd_mod_one hk hw
    rw [isMonoSize2GapAt_wordShift_iff, gap_unique_at_zero_of_shifted (by omega) (by omega)
      (isMinDomWord_oddMod1Word hk) (isSize2GapAt_oddMod1Word_zero hk) hs]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact isMonoSize2GapAt_oddMod1Word_zero hk
    · simp only [↓reduceIte, isMonoSize2GapAt_wordRowSwap_iff]
      exact isMonoSize2GapAt_oddMod1Word_zero hk
  · intro hmod3 s hs
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    have hk : 1 ≤ k := by omega
    obtain ⟨⟨r, b⟩, rfl, _⟩ := classification_odd_mod_three hk hw
    rw [isMixedSize2GapAt_wordShift_iff, gap_unique_at_zero_of_shifted (by omega) (by omega)
      (isMinDomWord_oddMod3Word k) (isSize2GapAt_oddMod3Word_zero hk) hs]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact isMixedSize2GapAt_oddMod3Word_zero hk
    · simp only [↓reduceIte, isMixedSize2GapAt_wordRowSwap_iff]
      exact isMixedSize2GapAt_oddMod3Word_zero hk

/-- Explicit bijection between minimum dominating words of $G_{4k+1}$ ($k \ge 1$) and
`Fin (4 * k + 1) × Bool`. -/
def minDomWordEquivOddMod1 {k : ℕ} (hk : 1 ≤ k) :
    {w : Fin (4 * k + 1) → ColLetter // IsMinDomWord w} ≃ Fin (4 * k + 1) × Bool where
  toFun w := wordToOddMod1Idx k w.1
  invFun p := ⟨wordShift p.1.val (if p.2 then wordRowSwap (oddMod1Word k) else oddMod1Word k),
    by
      have hw₀ : IsMinDomWord (oddMod1Word k) :=
        ⟨isDomWord_oddMod1Word k,
          (wordWeight_oddMod1Word k).trans (dominationNumber_prismGraph_mod_one hk).symm⟩
      rw [isMinDomWord_wordShift_iff]; cases p.2 <;> simp [hw₀]⟩
  left_inv w := by
    obtain ⟨p, hp, _⟩ := classification_odd_mod_one hk w.2
    apply Subtype.ext
    change wordShift (wordToOddMod1Idx k w.1).1.val
      (if (wordToOddMod1Idx k w.1).2 then wordRowSwap (oddMod1Word k) else oddMod1Word k) = w.1
    rw [hp, wordToOddMod1Idx_shift hk p]
  right_inv p := wordToOddMod1Idx_shift hk p

@[simp]
lemma coe_minDomWordEquivOddMod1_symm_apply {k : ℕ} (hk : 1 ≤ k)
    (p : Fin (4 * k + 1) × Bool) :
    ((minDomWordEquivOddMod1 hk).symm p).1 =
      wordShift p.1.val (if p.2 then wordRowSwap (oddMod1Word k) else oddMod1Word k) := rfl

/-- Explicit bijection between minimum dominating words of $G_{4k+3}$ ($k \ge 1$) and
`Fin (4 * k + 3) × Bool`. -/
def minDomWordEquivOddMod3 {k : ℕ} (hk : 1 ≤ k) :
    {w : Fin (4 * k + 3) → ColLetter // IsMinDomWord w} ≃ Fin (4 * k + 3) × Bool where
  toFun w := wordToOddMod3Idx k w.1
  invFun p := ⟨wordShift p.1.val (if p.2 then wordRowSwap (oddMod3Word k) else oddMod3Word k),
    by
      have hw₀ : IsMinDomWord (oddMod3Word k) :=
        ⟨isDomWord_oddMod3Word k,
          (wordWeight_oddMod3Word k).trans (dominationNumber_prismGraph_mod_three k).symm⟩
      rw [isMinDomWord_wordShift_iff]; cases p.2 <;> simp [hw₀]⟩
  left_inv w := by
    obtain ⟨p, hp, _⟩ := classification_odd_mod_three hk w.2
    apply Subtype.ext
    change wordShift (wordToOddMod3Idx k w.1).1.val
      (if (wordToOddMod3Idx k w.1).2 then wordRowSwap (oddMod3Word k) else oddMod3Word k) = w.1
    rw [hp, wordToOddMod3Idx_shift hk p]
  right_inv p := wordToOddMod3Idx_shift hk p

@[simp]
lemma coe_minDomWordEquivOddMod3_symm_apply {k : ℕ} (hk : 1 ≤ k)
    (p : Fin (4 * k + 3) × Bool) :
    ((minDomWordEquivOddMod3 hk).symm p).1 =
      wordShift p.1.val (if p.2 then wordRowSwap (oddMod3Word k) else oddMod3Word k) := rfl

/-- **Exact dominion for $n \equiv 1 \pmod 4$** (`cor:count-odd`):
$\zeta(G_{4k+1}) = 2(4k + 1)$ for $k \ge 1$. -/
theorem dominion_prismGraph_odd_mod_one {k : ℕ} (hk : 1 ≤ k) :
    dominion (prismGraph (4 * k + 1)) = 2 * (4 * k + 1) := by
  rw [dominion_prismGraph_eq_card_isMinDomWord (by omega),
    Fintype.card_congr (minDomWordEquivOddMod1 hk), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- **Exact dominion for $n \equiv 3 \pmod 4$** (`cor:count-odd`):
$\zeta(G_{4k+3}) = 2(4k + 3)$ for $k \ge 1$. -/
theorem dominion_prismGraph_odd_mod_three {k : ℕ} (hk : 1 ≤ k) :
    dominion (prismGraph (4 * k + 3)) = 2 * (4 * k + 3) := by
  rw [dominion_prismGraph_eq_card_isMinDomWord (by omega),
    Fintype.card_congr (minDomWordEquivOddMod3 hk), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- **Exact dominion for odd $n \ge 5$** (`cor:count-odd`): $\zeta(G_n) = 2n$. -/
theorem dominion_prismGraph_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    dominion (prismGraph n) = 2 * n := by
  have hcases : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hcases with hr | hr
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    exact dominion_prismGraph_odd_mod_one (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    exact dominion_prismGraph_odd_mod_three (by omega)

end OddClassification

end Papers.arxiv_2601_03488
