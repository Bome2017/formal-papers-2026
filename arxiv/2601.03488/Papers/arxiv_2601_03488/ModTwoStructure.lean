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
# Three-Family Decomposition and Normal Forms for $n = 4t + 2 \ge 10$

Formalizes excess column accounting, the at-most-one-`D` bound, the pairwise-disjoint
three-family decomposition (`IsMod2FamilyI`, `IsMod2FamilyII`, `IsMod2FamilyIII`), and unique
cyclic-shift normal forms for Families I and II on $G_{4t+2}$ ($t \ge 2$) from Section 3.4 of
Julian Allagan, *"Exact Dominion of the Prism Graph: Enumeration by Congruence Class via Cyclic
Words"* (`arXiv:2601.03488`). Family III and the Section 3.4 counterexamples are formalized in
`ModTwoFamilyIII`.

## Main declarations

- **Excess accounting & at-most-one-`D`**: `sum_colExcess_mod_two`, `two_le_colExcess_of_eq_D`,
  `colExcess_le_two_of_ne_D`, `at_most_one_D_of_mod_two`.
- **Shift helpers**: `wordShiftBack`, `colSupply_wordShift`, `colExcess_wordShift`.
- **Three-family decomposition**: `IsMod2FamilyI`, `IsMod2FamilyII`, `IsMod2FamilyIII`,
  `mod2_family_trichotomy`, `isMod2FamilyI_disjoint_II`, `isMod2FamilyI_disjoint_III`,
  `isMod2FamilyII_disjoint_III`.
- **Family I & II normal forms**: `mod2FamilyIWord`, `mod2FamilyIIWord`,
  `isMod2FamilyI_unique_wordShiftBack`, `isMod2FamilyI_iff_exists_wordShift`,
  `isMod2FamilyII_unique_wordShiftBack`, `isMod2FamilyII_iff_exists_wordShift`.

## Source correspondence

- Section 3.4: structural decomposition of minimum dominating words for
  $G_{4t+2}$ ($t \ge 2$) into Family I (one `D`), Family II (`D`-free with one excess-`2` column),
  and Family III (`D`-free with every column excess at most `1`).

## Formalization Notes

- Existence of Family I (`mod2FamilyIWord`) and Family II (`mod2FamilyIIWord`) already refutes
  Lemma `\label{lem:mod2-two-gap}`; explicit counterexample theorems for all six Section 3.4
  intermediate lemmas are proved in `ModTwoFamilyIII`.
-/

@[expose] public section

namespace Papers.arxiv_2601_03488

/-! ### 1. Excess Accounting and At-Most-One-`D` for $n = 4t + 2$ -/

section ExcessAccounting

/-- Total excess column supply of any minimum dominating word of $G_{4t+2}$ ($t \ge 1$) is `4`. -/
theorem sum_colExcess_mod_two {t : ℕ} (ht : 1 ≤ t) {w : Fin (4 * t + 2) → ColLetter}
    (hw : IsMinDomWord w) : ∑ i : Fin (4 * t + 2), colExcess w i = 4 := by
  rw [sum_colExcess_eq hw.1, hw.2, dominationNumber_prismGraph_mod_two ht]
  omega

/-- Any `D` column has excess supply at least `2`. -/
theorem two_le_colExcess_of_eq_D {n : ℕ} {w : Fin n → ColLetter} {i : Fin n} (hi : w i = .D) :
    2 ≤ colExcess w i := by
  rw [colExcess_def, colSupply_def, hi, ColLetter.weight_D]
  omega

/-- In a `D`-free word, every column has excess supply at most `2`. -/
theorem colExcess_le_two_of_ne_D {n : ℕ} {w : Fin n → ColLetter} (hnoD : ∀ j, w j ≠ .D)
    (i : Fin n) : colExcess w i ≤ 2 := by
  have hw0 : (w i).weight ≤ 1 := by
    cases h : w i <;> simp_all
  have hw1 : (w (colPred i)).weight ≤ 1 := by
    cases h : w (colPred i) <;> simp_all
  have hw2 : (w (colSucc i)).weight ≤ 1 := by
    cases h : w (colSucc i) <;> simp_all
  rw [colExcess_def, colSupply_def]
  omega

private lemma eq_zero_of_sum_subset_eq {α : Type*} [Fintype α]
    (S : Finset α) (f : α → ℕ) (hsum : ∑ x ∈ S, f x = ∑ x : α, f x) {x : α} (hx : x ∉ S) :
    f x = 0 := by
  classical
  have hsdiff := Finset.sum_sdiff (f := f) (Finset.subset_univ S)
  have hcompl : ∑ y ∈ Finset.univ \ S, f y = 0 := by omega
  exact Finset.sum_eq_zero_iff.mp hcompl x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)

private lemma colAddNat_ne_self {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) (i : Fin n) :
    colAddNat i k ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_colAddNat] at hv
  have hi := i.isLt
  rcases lt_or_ge (i.val + k) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hsub : i.val + k - n < n := by omega
    have heq : (i.val + k) % n = i.val + k - n := by
      conv_lhs => rw [show i.val + k = (i.val + k - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    rw [heq] at hv; omega

private lemma succ_three_eq_of_eq_D {t : ℕ} (ht : 2 ≤ t) {w : Fin (4 * t + 2) → ColLetter}
    (hw : IsDomWord w) {i j : Fin (4 * t + 2)}
    (hex_i : colExcess w i = 2) (hno_other : ∀ k, k ≠ i → k ≠ j → colExcess w k = 0)
    (hi : w i = .D) (hj : w j = .D) : colAddNat i 3 = j := by
  have hsup_i : colSupply w i = 4 := by
    have h2 := two_le_colSupply_of_isDomWord hw i; rw [colExcess_def] at hex_i; omega
  rw [colSupply_def, hi, ColLetter.weight_D] at hsup_i
  have hsC : w (colSucc i) = .C := (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hs_sup2 : colSupply w (colSucc i) = 2 :=
    (colExcess_eq_zero_iff hw (colSucc i)).mp
      (hno_other (colSucc i) (colSucc_ne_self (by omega) i)
        (fun h ↦ by cases hsC.symm.trans (h ▸ hj)))
  rw [colSupply_def, hsC, ColLetter.weight_C, colPred_colSucc, hi, ColLetter.weight_D] at hs_sup2
  have hssC : w (colSucc (colSucc i)) = .C := (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hsssD : w (colAddNat i 3) = .D := by
    have h3 : colSucc (colSucc (colSucc i)) = colAddNat i 3 := by
      simp only [← colAddNat_one, colAddNat_add]
    exact h3 ▸ (cc_forces_D_of_isDomWord hw hsC hssC).2
  have h3_ex : 2 ≤ colExcess w (colAddNat i 3) := two_le_colExcess_of_eq_D hsssD
  by_contra h3_ne_j
  have := hno_other (colAddNat i 3) (colAddNat_ne_self (by omega) (by omega) i) h3_ne_j
  omega

/-- For $n = 4t + 2 \ge 10$ ($t \ge 2$), any minimum dominating word contains at most one `D`. -/
theorem at_most_one_D_of_mod_two {t : ℕ} (ht : 2 ≤ t) {w : Fin (4 * t + 2) → ColLetter}
    (hw : IsMinDomWord w) {i j : Fin (4 * t + 2)} (hi : w i = .D) (hj : w j = .D) :
    i = j := by
  by_contra hij
  have hsum : ∑ k : Fin (4 * t + 2), colExcess w k = 4 := sum_colExcess_mod_two (by omega) hw
  have hei : 2 ≤ colExcess w i := two_le_colExcess_of_eq_D hi
  have hej : 2 ≤ colExcess w j := two_le_colExcess_of_eq_D hj
  have hpair_le : colExcess w i + colExcess w j ≤ ∑ k : Fin (4 * t + 2), colExcess w k := by
    have h := Finset.sum_le_sum_of_subset (f := colExcess w)
      (Finset.subset_univ ({i, j} : Finset (Fin (4 * t + 2))))
    rwa [Finset.sum_pair hij] at h
  have hno_other : ∀ k, k ≠ i → k ≠ j → colExcess w k = 0 := fun k hki hkj ↦
    eq_zero_of_sum_subset_eq {i, j} (colExcess w) (by rw [Finset.sum_pair hij]; omega)
      (by simp [hki, hkj])
  have h6 : colAddNat i 6 = i := by
    rw [show 6 = 3 + 3 by decide, ← colAddNat_add,
      succ_three_eq_of_eq_D ht hw.1 (by omega) hno_other hi hj,
      succ_three_eq_of_eq_D ht hw.1 (by omega) (fun k hkj hki ↦ hno_other k hki hkj) hj hi]
  exact colAddNat_ne_self (by omega) (by omega) i h6

end ExcessAccounting

/-! ### 2. Shift Helpers, Three-Family Trichotomy, and Tight-Segment Rigidity -/

section FamiliesAndShifts

/-- Backward cyclic shift placing index `0` of `u` at position `p`. -/
def wordShiftBack {n : ℕ} (p : Fin n) (u : Fin n → ColLetter) : Fin n → ColLetter :=
  wordShift (n - p.val) u

lemma wordShiftBack_def {n : ℕ} (p : Fin n) (u : Fin n → ColLetter) :
    wordShiftBack p u = wordShift (n - p.val) u := rfl

@[simp]
lemma wordShiftBack_apply {n : ℕ} (p : Fin n) (u : Fin n → ColLetter) (i : Fin n) :
    wordShiftBack p u i = u (colAddNat i (n - p.val)) := rfl

@[simp]
lemma isDomWord_wordShiftBack_iff {n : ℕ} (p : Fin n) (u : Fin n → ColLetter) :
    IsDomWord (wordShiftBack p u) ↔ IsDomWord u :=
  isDomWord_wordShift_iff _ _

@[simp]
lemma wordWeight_wordShiftBack {n : ℕ} (p : Fin n) (u : Fin n → ColLetter) :
    wordWeight (wordShiftBack p u) = wordWeight u :=
  wordWeight_wordShift _ _

@[simp]
lemma isMinDomWord_wordShiftBack_iff {n : ℕ} (p : Fin n) (u : Fin n → ColLetter) :
    IsMinDomWord (wordShiftBack p u) ↔ IsMinDomWord u :=
  isMinDomWord_wordShift_iff _ _

private lemma colAddNat_self_sub {n : ℕ} (i : Fin n) :
    colAddNat i (n - i.val) = ⟨0, i.pos⟩ := by
  ext
  rw [val_colAddNat]
  have hi := i.isLt
  rw [show i.val + (n - i.val) = n by omega, Nat.mod_self]

lemma wordShiftBack_at_add {n : ℕ} (p : Fin n) (u : Fin n → ColLetter) (k : ℕ) :
    wordShiftBack p u (colAddNat p k) = u (colAddNat ⟨0, p.pos⟩ k) := by
  rw [wordShiftBack_apply, colAddNat_add, add_comm k (n - p.val), ← colAddNat_add,
    colAddNat_self_sub]

lemma wordShiftBack_at_add_of_lt {n k : ℕ} (p : Fin n) (u : Fin n → ColLetter) (hk : k < n) :
    wordShiftBack p u (colAddNat p k) = u ⟨k, hk⟩ := by
  rw [wordShiftBack_at_add]
  congr 1
  ext
  simp [val_colAddNat, Nat.mod_eq_of_lt hk]

lemma wordShiftBack_self {n : ℕ} (p : Fin n) (u : Fin n → ColLetter) :
    wordShiftBack p u p = u ⟨0, p.pos⟩ := by
  simpa using wordShiftBack_at_add_of_lt p u p.pos

lemma wordShiftBack_eq_iff {n : ℕ} (p : Fin n) (u w : Fin n → ColLetter) :
    wordShiftBack p u = w ↔ u = wordShift p.val w := by
  have hp := p.isLt
  constructor
  · rintro rfl
    ext i
    rw [wordShift_apply, wordShiftBack_apply, colAddNat_add,
      show p.val + (n - p.val) = n by omega]
    congr 1
    ext
    simp [val_colAddNat, Nat.mod_eq_of_lt i.isLt]
  · rintro rfl
    ext i
    rw [wordShiftBack_apply, wordShift_apply, colAddNat_add,
      show n - p.val + p.val = n by omega]
    congr 1
    ext
    simp [val_colAddNat, Nat.mod_eq_of_lt i.isLt]

lemma colSupply_wordShift {n : ℕ} (k : ℕ) (w : Fin n → ColLetter) (i : Fin n) :
    colSupply (wordShift k w) i = colSupply w (colAddNat i k) := by
  simp only [colSupply_def, wordShift_apply, colAddNat_colPred, colAddNat_colSucc]

lemma colExcess_wordShift {n : ℕ} (k : ℕ) (w : Fin n → ColLetter) (i : Fin n) :
    colExcess (wordShift k w) i = colExcess w (colAddNat i k) := by
  simp only [colExcess_def, colSupply_wordShift]

private lemma val_colSucc_of_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    (colSucc i).val = i.val + 1 := by
  rw [val_colSucc, Nat.mod_eq_of_lt hi]

private lemma colSucc_of_lt {n m : ℕ} (hm : m + 1 < n) :
    colSucc (⟨m, by omega⟩ : Fin n) = ⟨m + 1, hm⟩ :=
  Fin.ext (val_colSucc_of_lt (i := ⟨m, by omega⟩) hm)

private lemma colSucc_eq_zero {n m : ℕ} (hm : m + 1 = n) :
    colSucc (⟨m, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
  ext; rw [val_colSucc]; dsimp only; rw [hm, Nat.mod_self]

private lemma val_colPred_of_pos {n : ℕ} {i : Fin n} (hi : 0 < i.val) :
    (colPred i).val = i.val - 1 := by
  rw [val_colPred, show i.val + n - 1 = (i.val - 1) + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma colPred_of_pos {n m : ℕ} (h0 : 0 < m) (hm : m < n) :
    colPred (⟨m, hm⟩ : Fin n) = ⟨m - 1, by omega⟩ :=
  Fin.ext (val_colPred_of_pos (i := ⟨m, hm⟩) h0)

private lemma colPred_zero_eq {n m : ℕ} (hm : m + 1 = n) :
    colPred (⟨0, by omega⟩ : Fin n) = ⟨m, by omega⟩ := by
  ext; rw [val_colPred]; dsimp only; rw [show 0 + n - 1 = m by omega, Nat.mod_eq_of_lt (by omega)]

private lemma val_colAddNat_of_lt {n : ℕ} {i : Fin n} {k : ℕ} (hk : i.val + k < n) :
    (colAddNat i k).val = i.val + k := by
  rw [val_colAddNat, Nat.mod_eq_of_lt hk]

private lemma colAddNat_of_lt {n m k : ℕ} (hk : m + k < n) :
    colAddNat (⟨m, by omega⟩ : Fin n) k = ⟨m + k, hk⟩ :=
  Fin.ext (val_colAddNat_of_lt (i := ⟨m, by omega⟩) hk)

private lemma colAddNat_eq_zero {n m k : ℕ} (hm : m < n) (hk : m + k = n) :
    colAddNat (⟨m, hm⟩ : Fin n) k = ⟨0, by omega⟩ := by
  ext; rw [val_colAddNat]; dsimp only; rw [hk, Nat.mod_self]

private def finNegEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun p := ⟨(n - p.val) % n, Nat.mod_lt _ p.pos⟩
  invFun p := ⟨(n - p.val) % n, Nat.mod_lt _ p.pos⟩
  left_inv p := by
    ext
    dsimp only
    have hp := p.isLt
    rcases Nat.eq_zero_or_pos p.val with h0 | hpos
    · simp [h0]
    · have h1 : n - p.val < n := by omega
      rw [Nat.mod_eq_of_lt h1, show n - (n - p.val) = p.val by omega, Nat.mod_eq_of_lt hp]
  right_inv p := by
    ext
    dsimp only
    have hp := p.isLt
    rcases Nat.eq_zero_or_pos p.val with h0 | hpos
    · simp [h0]
    · have h1 : n - p.val < n := by omega
      rw [Nat.mod_eq_of_lt h1, show n - (n - p.val) = p.val by omega, Nat.mod_eq_of_lt hp]

private lemma wordShift_finNegEquiv {n : ℕ} (p : Fin n) (u : Fin n → ColLetter) :
    wordShift (finNegEquiv n p).val u = wordShiftBack p u := by
  ext i
  simp only [wordShift_apply, wordShiftBack_apply, finNegEquiv, Equiv.coe_fn_mk]
  congr 1
  ext
  simp [val_colAddNat, Nat.add_mod_mod]

/-- Family I of minimum dominating words for $G_{4t+2}$: words containing `D`. -/
def IsMod2FamilyI {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) : Prop :=
  IsMinDomWord w ∧ ∃ i : Fin (4 * t + 2), w i = .D

/-- Family II of minimum dominating words for $G_{4t+2}$: `D`-free words with a column of
excess `2`. -/
def IsMod2FamilyII {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) : Prop :=
  IsMinDomWord w ∧ (∀ i, w i ≠ .D) ∧ ∃ c : Fin (4 * t + 2), colExcess w c = 2

/-- Family III of minimum dominating words for $G_{4t+2}$: `D`-free words where every column has
excess at most `1`. -/
def IsMod2FamilyIII {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) : Prop :=
  IsMinDomWord w ∧ (∀ i, w i ≠ .D) ∧ (∀ i, colExcess w i ≤ 1)

lemma isMod2FamilyI_iff {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) :
    IsMod2FamilyI w ↔ IsMinDomWord w ∧ ∃ i : Fin (4 * t + 2), w i = .D := Iff.rfl

lemma isMod2FamilyII_iff {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) :
    IsMod2FamilyII w ↔
      IsMinDomWord w ∧ (∀ i, w i ≠ .D) ∧ ∃ c : Fin (4 * t + 2), colExcess w c = 2 := Iff.rfl

lemma isMod2FamilyIII_iff {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) :
    IsMod2FamilyIII w ↔
      IsMinDomWord w ∧ (∀ i, w i ≠ .D) ∧ (∀ i, colExcess w i ≤ 1) := Iff.rfl

/-- Every minimum dominating word of $G_{4t+2}$ belongs to Family I, Family II, or Family III. -/
theorem mod2_family_trichotomy {t : ℕ} {w : Fin (4 * t + 2) → ColLetter} (hw : IsMinDomWord w) :
    IsMod2FamilyI w ∨ IsMod2FamilyII w ∨ IsMod2FamilyIII w := by
  by_cases hD : ∃ i : Fin (4 * t + 2), w i = .D
  · exact Or.inl ⟨hw, hD⟩
  · push Not at hD
    by_cases hex2 : ∃ c : Fin (4 * t + 2), colExcess w c = 2
    · exact Or.inr (Or.inl ⟨hw, hD, hex2⟩)
    · push Not at hex2
      refine Or.inr (Or.inr ⟨hw, hD, fun i ↦ ?_⟩)
      have hle := colExcess_le_two_of_ne_D hD i
      have hne := hex2 i
      omega

/-- Family I and Family II are disjoint. -/
theorem isMod2FamilyI_disjoint_II {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) :
    ¬ (IsMod2FamilyI w ∧ IsMod2FamilyII w) := by
  rintro ⟨⟨_, i, hi⟩, ⟨_, hnoD, _⟩⟩
  exact hnoD i hi

/-- Family I and Family III are disjoint. -/
theorem isMod2FamilyI_disjoint_III {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) :
    ¬ (IsMod2FamilyI w ∧ IsMod2FamilyIII w) := by
  rintro ⟨⟨_, i, hi⟩, ⟨_, hnoD, _⟩⟩
  exact hnoD i hi

/-- Family II and Family III are disjoint. -/
theorem isMod2FamilyII_disjoint_III {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) :
    ¬ (IsMod2FamilyII w ∧ IsMod2FamilyIII w) := by
  rintro ⟨⟨_, _, c, hc⟩, ⟨_, _, hle⟩⟩
  have := hle c
  omega

private def altStep (u : ColLetter) (k : ℕ) : ColLetter :=
  match k % 4 with
  | 0 => .C
  | 1 => u
  | 2 => .C
  | _ => u.rowSwap

private lemma altStep_zero (u : ColLetter) : altStep u 0 = .C := rfl
private lemma altStep_one (u : ColLetter) : altStep u 1 = u := rfl
private lemma altStep_two (u : ColLetter) : altStep u 2 = .C := rfl
private lemma altStep_three (u : ColLetter) : altStep u 3 = u.rowSwap := rfl

private lemma altStep_two_mul (u : ColLetter) (m : ℕ) : altStep u (2 * m) = .C := by
  have hm : (2 * m) % 4 = 0 ∨ (2 * m) % 4 = 2 := by omega
  rcases hm with h | h <;> simp [altStep, h]

private lemma altStep_two_mul_add_one (u : ColLetter) (m : ℕ) :
    altStep u (2 * m + 1) = if Even m then u else u.rowSwap := by
  by_cases hm : Even m
  · have hm' : m % 2 = 0 := Nat.even_iff.mp hm
    have hmod : (2 * m + 1) % 4 = 1 := by omega
    simp [altStep, hm, hmod]
  · have hm' : m % 2 ≠ 0 := fun h ↦ hm (Nat.even_iff.mpr h)
    have hmod : (2 * m + 1) % 4 = 3 := by omega
    simp [altStep, hm, hmod]

private lemma altStep_weight_pair {u : ColLetter} (hu : u = .A ∨ u = .B) (m : ℕ) :
    (altStep u (2 * m)).weight + (altStep u (2 * m + 1)).weight = 1 := by
  rw [altStep_two_mul, altStep_two_mul_add_one]
  rcases hu with rfl | rfl <;> by_cases h : Even m <;> simp [h]

private lemma altStep_dom_triple {u : ColLetter} (hu : u = .A ∨ u = .B) (k : ℕ) :
    let p := altStep u k
    let c := altStep u (k + 1)
    let s := altStep u (k + 2)
    ((c.topBit || c.botBit || p.topBit || s.topBit) = true ∧
      (c.botBit || c.topBit || p.botBit || s.botBit) = true) ∧
      2 * c.weight + p.weight + s.weight = 2 := by
  dsimp only
  have hr : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have h1 : (k + 1) % 4 = (k % 4 + 1) % 4 := Nat.add_mod _ _ _
  have h2 : (k + 2) % 4 = (k % 4 + 2) % 4 := Nat.add_mod _ _ _
  simp only [altStep, h1, h2]
  rcases hu with rfl | rfl <;> interval_cases k % 4 <;> decide

private lemma altStep_next_of_colSupply_eq_two {p c s : ColLetter}
    (hdom : (c = .A ∨ c = .B → p = .C ∧ s = .C) ∧
      (c = .C → (p = .A ∧ s = .B) ∨ (p = .B ∧ s = .A) ∨
        (p = .C ∧ s = .D) ∨ (p = .D ∧ s = .C)))
    (hsD : s ≠ .D) {u : ColLetter} (hu : u = .A ∨ u = .B) (k : ℕ)
    (hp : p = altStep u k) (hc : c = altStep u (k + 1)) :
    s = altStep u (k + 2) := by
  have hr : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have h1 : (k + 1) % 4 = (k % 4 + 1) % 4 := Nat.add_mod _ _ _
  have h2 : (k + 2) % 4 = (k % 4 + 2) % 4 := Nat.add_mod _ _ _
  simp only [altStep, h1, h2] at hp hc ⊢
  rcases hu with rfl | rfl <;> interval_cases hmod : k % 4 <;> cases s <;> simp_all

private lemma dom_of_eq_AB {n : ℕ} {w : Fin n → ColLetter} {i : Fin n}
    (h : w i = .A ∨ w i = .B) :
    ((w i).topBit || (w i).botBit || (w (colPred i)).topBit || (w (colSucc i)).topBit) = true ∧
      ((w i).botBit || (w i).topBit || (w (colPred i)).botBit || (w (colSucc i)).botBit) =
        true := by
  rcases h with h | h <;> rw [h] <;> simp

private lemma dom_of_comp_neighbors {n : ℕ} {w : Fin n → ColLetter} {i : Fin n}
    (h : (w (colPred i) = .A ∧ w (colSucc i) = .B) ∨
      (w (colPred i) = .B ∧ w (colSucc i) = .A)) :
    ((w i).topBit || (w i).botBit || (w (colPred i)).topBit || (w (colSucc i)).topBit) = true ∧
      ((w i).botBit || (w i).topBit || (w (colPred i)).botBit || (w (colSucc i)).botBit) =
        true := by
  rcases h with ⟨hp, hs⟩ | ⟨hp, hs⟩ <;> rw [hp, hs] <;> simp

private lemma tight_chain_eq_altStep {n K : ℕ} {w : Fin n → ColLetter}
    (hw : IsDomWord w) (s : Fin n)
    (hnoD : ∀ k : ℕ, 2 ≤ k → k ≤ K + 1 → w (colAddNat s k) ≠ .D)
    {u : ColLetter} (hu : u = .A ∨ u = .B)
    (hs0 : w s = .C) (hs1 : w (colSucc s) = u)
    (htight : ∀ k : ℕ, 1 ≤ k → k ≤ K → colSupply w (colAddNat s k) = 2) :
    ∀ k : ℕ, k ≤ K + 1 → w (colAddNat s k) = altStep u k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases k with _ | _ | k
    · rw [colAddNat_zero, altStep_zero]; exact hs0
    · rw [colAddNat_one, altStep_one]; exact hs1
    · have hsup : colSupply w (colAddNat s (k + 1)) = 2 :=
        htight (k + 1) (by omega) (by omega)
      have hpred : colPred (colAddNat s (k + 1)) = colAddNat s k := by
        rw [colAddNat_succ, colPred_colSucc]
      have hsucc : colSucc (colAddNat s (k + 1)) = colAddNat s (k + 2) :=
        (colAddNat_succ s (k + 1)).symm
      have ih0 : w (colPred (colAddNat s (k + 1))) = altStep u k := by
        rw [hpred]; exact ih k (by omega) (by omega)
      have ih1 : w (colAddNat s (k + 1)) = altStep u (k + 1) :=
        ih (k + 1) (by omega) (by omega)
      have hneD : w (colSucc (colAddNat s (k + 1))) ≠ .D := by
        rw [hsucc]; exact hnoD (k + 2) (by omega) hk
      rw [← hsucc]
      exact altStep_next_of_colSupply_eq_two (colSupply_eq_two_imp hw hsup).2
        hneD hu k ih0 ih1

private lemma sum_fin_eq_sum_range {n : ℕ} (f : Fin n → ℕ) :
    ∑ i : Fin n, f i = ∑ m ∈ Finset.range n, if h : m < n then f ⟨m, h⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ if h : m < n then f ⟨m, h⟩ else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

private lemma sum_pair_two {M : ℕ} (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (2 * M), f i = ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    omega

private lemma sum_Ico_altStep {L R M : ℕ} (hRM : R - L = 2 * M) (f : ℕ → ℕ)
    {u : ColLetter} (hu : u = .A ∨ u = .B)
    (hf : ∀ k < 2 * M, f (L + k) = (altStep u k).weight) :
    ∑ i ∈ Finset.Ico L R, f i = M := by
  rw [Finset.sum_Ico_eq_sum_range, hRM, sum_pair_two]
  have hterm : ∀ m ∈ Finset.range M, f (L + 2 * m) + f (L + (2 * m + 1)) = 1 := by
    intro m hm
    have hm' : m < M := Finset.mem_range.mp hm
    rw [hf (2 * m) (by omega), hf (2 * m + 1) (by omega), altStep_weight_pair hu m]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

end FamiliesAndShifts

/-! ### 3. Family I Normal Form and Classification -/

section FamilyI

/-- Canonical Family I minimum dominating word `D C (x C x' C)^t C` of length `4 * t + 2`,
where `x = if b then B else A` and `x' = x.rowSwap`. -/
def mod2FamilyIWord (t : ℕ) (b : Bool) (i : Fin (4 * t + 2)) : ColLetter :=
  let x := if b then .B else .A
  if i.val = 0 then .D
  else if i.val = 1 then .C
  else if i.val ≤ 4 * t then
    match (i.val - 2) % 4 with
    | 0 => x
    | 1 => .C
    | 2 => x.rowSwap
    | _ => .C
  else .C

@[simp]
lemma mod2FamilyIWord_apply (t : ℕ) (b : Bool) (i : Fin (4 * t + 2)) :
    mod2FamilyIWord t b i =
      let x := if b then .B else .A
      if i.val = 0 then .D
      else if i.val = 1 then .C
      else if i.val ≤ 4 * t then
        match (i.val - 2) % 4 with
        | 0 => x
        | 1 => .C
        | 2 => x.rowSwap
        | _ => .C
      else .C := rfl

private lemma fin_ne_of_val_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  fun heq ↦ h (congrArg Fin.val heq)

private lemma existsUnique_wordShift_of_wordShiftBack {n : ℕ} {α : Type*}
    {f : α → Fin n → ColLetter} {w : Fin n → ColLetter}
    (h : ∃! x : Fin n × α, w = wordShiftBack x.1 (f x.2)) :
    ∃! x : Fin n × α, w = wordShift x.1.val (f x.2) := by
  obtain ⟨⟨p, a⟩, hpa, huniq⟩ := h
  refine ⟨(finNegEquiv n p, a), ?_, ?_⟩
  · dsimp only; rwa [wordShift_finNegEquiv]
  · rintro ⟨q, a'⟩ hqa
    dsimp only at hqa
    have hq_back : w = wordShiftBack ((finNegEquiv n).symm q) (f a') := by
      rw [← wordShift_finNegEquiv, Equiv.apply_symm_apply]; exact hqa
    have heq := huniq ((finNegEquiv n).symm q, a') hq_back
    have ⟨hq1, ha1⟩ := Prod.mk.inj heq
    exact Prod.ext ((finNegEquiv n).symm_apply_eq.mp hq1) ha1

private lemma exists_wordShift_iff_wordShiftBack {n : ℕ} {α : Type*}
    (f : α → Fin n → ColLetter) (w : Fin n → ColLetter) :
    (∃ (p : Fin n) (a : α), w = wordShift p.val (f a)) ↔
      (∃ (p : Fin n) (a : α), w = wordShiftBack p (f a)) := by
  constructor
  · rintro ⟨q, a, rfl⟩
    exact ⟨(finNegEquiv n).symm q, a, by rw [← wordShift_finNegEquiv, Equiv.apply_symm_apply]⟩
  · rintro ⟨p, a, rfl⟩
    exact ⟨finNegEquiv n p, a, (wordShift_finNegEquiv p _).symm⟩

private lemma mod2FamilyIWord_of_pos (t : ℕ) (b : Bool) (i : Fin (4 * t + 2))
    (hpos : 0 < i.val) :
    mod2FamilyIWord t b i = altStep (if b then .B else .A) (i.val - 1) := by
  have hi := i.isLt
  rcases eq_or_ne i.val 1 with h1 | hne1
  · simp [mod2FamilyIWord_apply, h1, altStep]
  · rcases le_or_gt i.val (4 * t) with hle | hgt
    · have hr : (i.val - 2) % 4 < 4 := Nat.mod_lt _ (by decide)
      have hsub : (i.val - 1) % 4 = ((i.val - 2) % 4 + 1) % 4 := by omega
      simp only [mod2FamilyIWord_apply, Nat.ne_of_gt hpos, hne1, hle, ↓reduceIte,
        altStep, hsub]
      cases b <;> interval_cases hmod : (i.val - 2) % 4 <;> rfl
    · have hlast : i.val = 4 * t + 1 := by omega
      have hle' : ¬ (4 * t + 1 ≤ 4 * t) := by omega
      simp [mod2FamilyIWord_apply, hlast, hle', altStep]

/-- Shifting `mod2FamilyIWord t false` left by `2` positions yields `mod2DWord t`. -/
theorem wordShift_two_mod2FamilyIWord (t : ℕ) :
    wordShift 2 (mod2FamilyIWord t false) = mod2DWord t := by
  ext i
  have hi := i.isLt
  rw [wordShift_apply, mod2DWord_apply]
  rcases lt_or_ge i.val (4 * t) with hlt | hge
  · have hval : (colAddNat i 2).val = i.val + 2 := val_colAddNat_of_lt (by omega)
    rw [mod2FamilyIWord_of_pos t false _ (by omega), hval]
    simp only [hlt, ↓reduceIte, altStep, show i.val + 2 - 1 = i.val + 1 by omega]
    have hr : i.val % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [Nat.add_mod i.val 1 4]
    interval_cases hmod : i.val % 4 <;> rfl
  · rcases eq_or_lt_of_le hge with heq | hgt
    · have hval : colAddNat i 2 = ⟨0, by omega⟩ := by
        have hi' : i = ⟨4 * t, by omega⟩ := Fin.ext heq.symm
        rw [hi']; exact colAddNat_eq_zero (by omega) rfl
      rw [hval]; simp [heq.symm]
    · have hlast : i.val = 4 * t + 1 := by omega
      have hval : colAddNat i 2 = ⟨1, by omega⟩ := by
        ext; rw [val_colAddNat, hlast, show 4 * t + 1 + 2 = 1 + (4 * t + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hval]; simp [hlast]

/-- Every `mod2FamilyIWord t b` ($t \ge 1$) is a dominating word. -/
theorem isDomWord_mod2FamilyIWord {t : ℕ} (ht : 1 ≤ t) (b : Bool) :
    IsDomWord (mod2FamilyIWord t b) := by
  intro i
  have hi := i.isLt
  have hx : (if b then ColLetter.B else ColLetter.A) = .A ∨
      (if b then ColLetter.B else ColLetter.A) = .B := by cases b <;> simp
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; simp [mod2FamilyIWord_apply]
  · rcases eq_or_ne i.val 1 with h1 | hne1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, colPred_of_pos (by omega) (by omega)]
      simp [mod2FamilyIWord_apply]
    · rcases eq_or_ne i.val (4 * t + 1) with hlast | hnelast
      · rw [show i = ⟨4 * t + 1, by omega⟩ from Fin.ext hlast, colSucc_eq_zero rfl]
        simp [mod2FamilyIWord_apply]
      · have hp_val : (colPred i).val = i.val - 1 := val_colPred_of_pos hpos
        have hs_val : (colSucc i).val = i.val + 1 := val_colSucc_of_lt (by omega)
        rw [mod2FamilyIWord_of_pos t b i hpos,
          mod2FamilyIWord_of_pos t b (colPred i) (by omega),
          mod2FamilyIWord_of_pos t b (colSucc i) (by omega), hp_val, hs_val,
          show i.val - 1 = (i.val - 2) + 1 by omega,
          show i.val + 1 - 1 = (i.val - 2) + 2 by omega]
        exact (altStep_dom_triple hx (i.val - 2)).1

/-- Every `mod2FamilyIWord t b` has weight `2 * t + 2`. -/
theorem wordWeight_mod2FamilyIWord (t : ℕ) (b : Bool) :
    wordWeight (mod2FamilyIWord t b) = 2 * t + 2 := by
  let f : ℕ → ℕ := fun m ↦ if h : m < 4 * t + 2 then (mod2FamilyIWord t b ⟨m, h⟩).weight else 0
  have hsum : wordWeight (mod2FamilyIWord t b) = ∑ m ∈ Finset.range (4 * t + 2), f m := by
    rw [wordWeight_def, sum_fin_eq_sum_range]
  rw [hsum, Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico f (show 1 ≤ 4 * t + 1 by omega)]
  have h0 : ∑ m ∈ Finset.range 1, f m = 2 := by
    rw [Finset.sum_range_one]; simp [f, mod2FamilyIWord_apply]
  have hx : (if b then ColLetter.B else ColLetter.A) = .A ∨
      (if b then ColLetter.B else ColLetter.A) = .B := by cases b <;> simp
  have hmid : ∑ m ∈ Finset.Ico 1 (4 * t + 1), f m = 2 * t := by
    refine sum_Ico_altStep (M := 2 * t) (by omega) f hx fun k hk ↦ ?_
    have hklt : 1 + k < 4 * t + 2 := by omega
    simp only [f, hklt, ↓reduceDIte]
    rw [mod2FamilyIWord_of_pos t b ⟨1 + k, hklt⟩ (by dsimp only; omega)]
    simp only [Nat.add_sub_cancel_left]
  have hlast : f (4 * t + 1) = 0 := by
    simp [f, mod2FamilyIWord_apply, show ¬ (4 * t + 1 ≤ 4 * t) by omega]
  rw [h0, hmid, hlast]; omega

/-- Every `mod2FamilyIWord t b` ($t \ge 1$) is a minimum dominating word. -/
theorem isMinDomWord_mod2FamilyIWord {t : ℕ} (ht : 1 ≤ t) (b : Bool) :
    IsMinDomWord (mod2FamilyIWord t b) :=
  ⟨isDomWord_mod2FamilyIWord ht b,
    (wordWeight_mod2FamilyIWord t b).trans (dominationNumber_prismGraph_mod_two ht).symm⟩

/-- Every `mod2FamilyIWord t b` ($t \ge 1$) belongs to Family I. -/
theorem isMod2FamilyI_mod2FamilyIWord {t : ℕ} (ht : 1 ≤ t) (b : Bool) :
    IsMod2FamilyI (mod2FamilyIWord t b) :=
  ⟨isMinDomWord_mod2FamilyIWord ht b, ⟨0, by omega⟩, by simp⟩

/-- In `mod2FamilyIWord t b`, every column other than `0`, `1`, and `4 * t + 1` has zero excess. -/
theorem colExcess_mod2FamilyIWord_eq_zero {t : ℕ} (_ht : 1 ≤ t) (b : Bool)
    {i : Fin (4 * t + 2)} (h0 : i.val ≠ 0) (h1 : i.val ≠ 1) (hlast : i.val ≠ 4 * t + 1) :
    colExcess (mod2FamilyIWord t b) i = 0 := by
  have hi := i.isLt
  have hx : (if b then ColLetter.B else ColLetter.A) = .A ∨
      (if b then ColLetter.B else ColLetter.A) = .B := by cases b <;> simp
  have hp_val : (colPred i).val = i.val - 1 := val_colPred_of_pos (by omega)
  have hs_val : (colSucc i).val = i.val + 1 := val_colSucc_of_lt (by omega)
  rw [colExcess_def, colSupply_def, mod2FamilyIWord_of_pos t b i (by omega),
    mod2FamilyIWord_of_pos t b (colPred i) (by omega),
    mod2FamilyIWord_of_pos t b (colSucc i) (by omega), hp_val, hs_val,
    show i.val - 1 - 1 = i.val - 2 by omega,
    show i.val - 1 = (i.val - 2) + 1 by omega, show i.val + 1 - 1 = (i.val - 2) + 2 by omega]
  have h2 := (altStep_dom_triple hx (i.val - 2)).2
  omega

private lemma mod2FamilyIWord_inj {t : ℕ} (ht : 2 ≤ t) {p₁ p₂ : Fin (4 * t + 2)} {b₁ b₂ : Bool}
    (h : wordShiftBack p₁ (mod2FamilyIWord t b₁) = wordShiftBack p₂ (mod2FamilyIWord t b₂)) :
    p₁ = p₂ ∧ b₁ = b₂ := by
  have hp1_D : wordShiftBack p₁ (mod2FamilyIWord t b₁) p₁ = .D := by
    rw [wordShiftBack_self]; simp
  have hp2_D : wordShiftBack p₁ (mod2FamilyIWord t b₁) p₂ = .D := by
    rw [h, wordShiftBack_self]; simp
  have hmin : IsMinDomWord (wordShiftBack p₁ (mod2FamilyIWord t b₁)) :=
    (isMinDomWord_wordShiftBack_iff p₁ _).mpr (isMinDomWord_mod2FamilyIWord (by omega) b₁)
  have hp : p₁ = p₂ := at_most_one_D_of_mod_two ht hmin hp1_D hp2_D
  subst hp
  refine ⟨rfl, ?_⟩
  have h2 := congrFun h (colAddNat p₁ 2)
  rw [wordShiftBack_at_add_of_lt p₁ _ (by omega),
    wordShiftBack_at_add_of_lt p₁ _ (by omega)] at h2
  simp only [mod2FamilyIWord_apply, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
    show 2 ≤ 4 * t by omega, ↓reduceIte] at h2
  cases b₁ <;> cases b₂ <;> simp_all

/-- Unique backward-shift normal form for Family I ($t \ge 2$). -/
theorem isMod2FamilyI_unique_wordShiftBack {t : ℕ} (ht : 2 ≤ t)
    {w : Fin (4 * t + 2) → ColLetter} (hw : IsMod2FamilyI w) :
    ∃! x : Fin (4 * t + 2) × Bool, w = wordShiftBack x.1 (mod2FamilyIWord t x.2) := by
  obtain ⟨p, hp⟩ := hw.2
  let u := wordShift p.val w
  have hu_min : IsMinDomWord u := (isMinDomWord_wordShift_iff p.val w).mpr hw.1
  let i0 : Fin (4 * t + 2) := ⟨0, by omega⟩
  let i1 : Fin (4 * t + 2) := ⟨1, by omega⟩
  let i2 : Fin (4 * t + 2) := ⟨2, by omega⟩
  let il : Fin (4 * t + 2) := ⟨4 * t + 1, by omega⟩
  have hu0 : u i0 = .D := by
    dsimp only [u]; rw [wordShift_apply]; convert hp
    ext; simp [i0, val_colAddNat, Nat.mod_eq_of_lt p.isLt]
  have hu_ne_D : ∀ q : Fin (4 * t + 2), q ≠ i0 → u q ≠ .D := fun q hq hqD ↦
    hq (colAddNat_injective p.val ((at_most_one_D_of_mod_two ht hw.1 hqD hp).trans
      (Fin.ext (by simp [i0, val_colAddNat, Nat.mod_eq_of_lt p.isLt])).symm))
  have hp0 : colPred i0 = il := colPred_zero_eq rfl
  have hs0 : colSucc i0 = i1 := colSucc_of_lt (by omega)
  have hp1 : colPred i1 = i0 := colPred_of_pos (by omega) (by omega)
  have hs1 : colSucc i1 = i2 := colSucc_of_lt (by omega)
  have hpl : colPred il = ⟨4 * t, by omega⟩ := colPred_of_pos (by omega) (by omega)
  have hsl : colSucc il = i0 := colSucc_eq_zero rfl
  have hex0 : colExcess u i0 = 2 + (u il).weight + (u i1).weight := by
    rw [colExcess_def, colSupply_def, hp0, hs0, hu0, ColLetter.weight_D]; omega
  have hex1_ge : 2 * (u i1).weight ≤ colExcess u i1 := by
    have h2 := two_le_colSupply_of_isDomWord hu_min.1 i1
    rw [colExcess_def, colSupply_def, hp1, hu0, ColLetter.weight_D]; omega
  have hexl_ge : 2 * (u il).weight ≤ colExcess u il := by
    have h2 := two_le_colSupply_of_isDomWord hu_min.1 il
    rw [colExcess_def, colSupply_def, hsl, hu0, ColLetter.weight_D]; omega
  have hne01 : i0 ≠ i1 := fin_ne_of_val_ne (by omega) (by omega) (by omega)
  have hne0l : i0 ≠ il := fin_ne_of_val_ne (by omega) (by omega) (by omega)
  have hne1l : i1 ≠ il := fin_ne_of_val_ne (by omega) (by omega) (by omega)
  have hsum : ∑ j : Fin (4 * t + 2), colExcess u j = 4 := sum_colExcess_mod_two (by omega) hu_min
  have hsub_le : colExcess u i0 + colExcess u i1 + colExcess u il ≤ 4 := by
    have h := Finset.sum_le_sum_of_subset (f := colExcess u)
      (Finset.subset_univ ({i0, i1, il} : Finset (Fin (4 * t + 2))))
    rw [Finset.sum_insert (by simp [hne01, hne0l]), Finset.sum_pair hne1l, ← add_assoc, hsum] at h
    exact h
  have hu1 : u i1 = .C := (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hul : u il = .C := (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hu2_ne_C : u i2 ≠ .C := fun hC ↦
    hu_ne_D _ (by
      rw [hs1, colSucc_of_lt (m := 2) (by omega)]
      exact fin_ne_of_val_ne (by omega) (by omega) (by omega))
      (cc_forces_D_of_isDomWord hu_min.1 hu1 (hs1 ▸ hC)).2
  have hu2_AB : u i2 = .A ∨ u i2 = .B := by
    have hD := hu_ne_D i2 (fin_ne_of_val_ne (by omega) (by omega) (by omega))
    cases h : u i2 <;> simp_all
  have h4t_ne_C : u ⟨4 * t, by omega⟩ ≠ .C := fun hC ↦
    hu_ne_D _ (by
      rw [colPred_of_pos (m := 4 * t) (by omega) (by omega)]
      exact fin_ne_of_val_ne (by omega) (by omega) (by omega))
      (cc_forces_D_of_isDomWord hu_min.1 (i := ⟨4 * t, by omega⟩) hC
        (by rw [colSucc_of_lt (m := 4 * t) (by omega)]; exact hul)).1
  have h4t_AB : u ⟨4 * t, by omega⟩ = .A ∨ u ⟨4 * t, by omega⟩ = .B := by
    have hD := hu_ne_D ⟨4 * t, by omega⟩ (fin_ne_of_val_ne (by omega) (by omega) (by omega))
    cases h : u ⟨4 * t, by omega⟩ <;> simp_all
  have hex1 : colExcess u i1 = 1 := by
    rw [colExcess_def, colSupply_def, hu1, hp1, hu0, hs1]
    rcases hu2_AB with h | h <;> rw [h] <;> rfl
  have hexl : colExcess u il = 1 := by
    rw [colExcess_def, colSupply_def, hul, hpl, hsl, hu0]
    rcases h4t_AB with h | h <;> rw [h] <;> rfl
  have hS : ∑ j ∈ ({i0, i1, il} : Finset (Fin (4 * t + 2))), colExcess u j =
      ∑ j : Fin (4 * t + 2), colExcess u j := by
    rw [Finset.sum_insert (by simp [hne01, hne0l]), Finset.sum_pair hne1l, hsum]; omega
  have hchain := tight_chain_eq_altStep (K := 4 * t - 1) hu_min.1 i1
    (fun k hk2 hkK ↦ hu_ne_D _ (by
      rw [colAddNat_of_lt (m := 1) (by omega)]
      exact fin_ne_of_val_ne (by omega) (by omega) (by omega)))
    hu2_AB hu1 (by rw [hs1])
    (fun k hk1 hkK ↦ by
      rw [← colExcess_eq_zero_iff hu_min.1]
      refine eq_zero_of_sum_subset_eq {i0, i1, il} (colExcess u) hS ?_
      rw [colAddNat_of_lt (m := 1) (by omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fin_ne_of_val_ne (by omega) (by omega) (by omega),
        fin_ne_of_val_ne (by omega) (by omega) (by omega),
        fin_ne_of_val_ne (by omega) (by omega) (by omega)⟩)
  let b : Bool := decide (u i2 = .B)
  have hxb : (if b then ColLetter.B else ColLetter.A) = u i2 := by
    rcases hu2_AB with h | h <;> simp [b, h]
  have hu_eq : u = mod2FamilyIWord t b := by
    ext j
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · rw [show j = i0 from Fin.ext hj0, hu0]; simp [i0]
    · rw [mod2FamilyIWord_of_pos t b j hjpos, hxb]
      have hk := hchain (j.val - 1) (by omega)
      have hidx : colAddNat i1 (j.val - 1) = j := by
        rw [colAddNat_of_lt (m := 1) (by omega)]; ext; dsimp only; omega
      rwa [hidx] at hk
  have hw_eq : w = wordShiftBack p (mod2FamilyIWord t b) :=
    ((wordShiftBack_eq_iff p _ w).mpr hu_eq.symm).symm
  refine ⟨(p, b), hw_eq, ?_⟩
  rintro ⟨p', b'⟩ hp'
  have hinj := mod2FamilyIWord_inj ht (hw_eq.symm.trans hp')
  exact Prod.ext hinj.1.symm hinj.2.symm

/-- Family I characterization via backward cyclic shifts ($t \ge 2$). -/
theorem isMod2FamilyI_iff_exists_wordShiftBack {t : ℕ} (ht : 2 ≤ t)
    (w : Fin (4 * t + 2) → ColLetter) :
    IsMod2FamilyI w ↔ ∃ (p : Fin (4 * t + 2)) (b : Bool),
      w = wordShiftBack p (mod2FamilyIWord t b) := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨⟨p, b⟩, h, _⟩ := isMod2FamilyI_unique_wordShiftBack ht hw; exact ⟨p, b, h⟩
  · rintro ⟨p, b, rfl⟩
    exact ⟨(isMinDomWord_wordShiftBack_iff p _).mpr (isMinDomWord_mod2FamilyIWord (by omega) b),
      p, by rw [wordShiftBack_self]; simp⟩

/-- Unique cyclic-shift normal form for Family I ($t \ge 2$). -/
theorem isMod2FamilyI_unique_wordShift {t : ℕ} (ht : 2 ≤ t)
    {w : Fin (4 * t + 2) → ColLetter} (hw : IsMod2FamilyI w) :
    ∃! x : Fin (4 * t + 2) × Bool, w = wordShift x.1.val (mod2FamilyIWord t x.2) :=
  existsUnique_wordShift_of_wordShiftBack (isMod2FamilyI_unique_wordShiftBack ht hw)

/-- Family I characterization via cyclic shifts ($t \ge 2$). -/
theorem isMod2FamilyI_iff_exists_wordShift {t : ℕ} (ht : 2 ≤ t)
    (w : Fin (4 * t + 2) → ColLetter) :
    IsMod2FamilyI w ↔ ∃ (p : Fin (4 * t + 2)) (b : Bool),
      w = wordShift p.val (mod2FamilyIWord t b) := by
  rw [exists_wordShift_iff_wordShiftBack, isMod2FamilyI_iff_exists_wordShiftBack ht w]

end FamilyI

/-! ### 4. Family II Normal Form and Classification -/

section FamilyII

/-- Canonical Family II minimum dominating word `C x y x C (x' C x C)^{t-1} x'` of length
`4 * t + 2`, where `x = if b₁ then B else A`, `y = if b₂ then B else A`, and `x' = x.rowSwap`. -/
def mod2FamilyIIWord (t : ℕ) (b₁ b₂ : Bool) (i : Fin (4 * t + 2)) : ColLetter :=
  let x := if b₁ then .B else .A
  let y := if b₂ then .B else .A
  if i.val = 0 then .C
  else if i.val = 1 then x
  else if i.val = 2 then y
  else if i.val = 3 then x
  else if i.val = 4 then .C
  else
    match (i.val - 5) % 4 with
    | 0 => x.rowSwap
    | 1 => .C
    | 2 => x
    | _ => .C

@[simp]
lemma mod2FamilyIIWord_apply (t : ℕ) (b₁ b₂ : Bool) (i : Fin (4 * t + 2)) :
    mod2FamilyIIWord t b₁ b₂ i =
      let x := if b₁ then .B else .A
      let y := if b₂ then .B else .A
      if i.val = 0 then .C
      else if i.val = 1 then x
      else if i.val = 2 then y
      else if i.val = 3 then x
      else if i.val = 4 then .C
      else
        match (i.val - 5) % 4 with
        | 0 => x.rowSwap
        | 1 => .C
        | 2 => x
        | _ => .C := rfl

private lemma mod2FamilyIIWord_of_ge_four (t : ℕ) (b₁ b₂ : Bool) (i : Fin (4 * t + 2))
    (h4 : 4 ≤ i.val) :
    mod2FamilyIIWord t b₁ b₂ i =
      altStep (if b₁ then ColLetter.B else ColLetter.A).rowSwap (i.val - 4) := by
  rcases eq_or_lt_of_le h4 with h4eq | h5
  · simp [mod2FamilyIIWord_apply, ← h4eq, altStep]
  · have hr : (i.val - 5) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hsub : (i.val - 4) % 4 = ((i.val - 5) % 4 + 1) % 4 := by omega
    simp only [mod2FamilyIIWord_apply, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
      show i.val ≠ 2 by omega, show i.val ≠ 3 by omega, show i.val ≠ 4 by omega, ↓reduceIte,
      altStep, hsub]
    cases b₁ <;> interval_cases hmod : (i.val - 5) % 4 <;> rfl

/-- Every `mod2FamilyIIWord t b₁ b₂` is `D`-free. -/
theorem mod2FamilyIIWord_ne_D (t : ℕ) (b₁ b₂ : Bool) (i : Fin (4 * t + 2)) :
    mod2FamilyIIWord t b₁ b₂ i ≠ .D := by
  rcases lt_or_ge i.val 4 with hlt | hge
  · interval_cases hv : i.val <;>
      (simp only [mod2FamilyIIWord_apply, hv]; cases b₁ <;> cases b₂ <;> simp)
  · rw [mod2FamilyIIWord_of_ge_four t b₁ b₂ i hge]
    have hr : (i.val - 4) % 4 < 4 := Nat.mod_lt _ (by decide)
    simp only [altStep]
    cases b₁ <;> interval_cases hmod : (i.val - 4) % 4 <;> decide

/-- Every `mod2FamilyIIWord t b₁ b₂` ($t \ge 2$) is a dominating word. -/
theorem isDomWord_mod2FamilyIIWord {t : ℕ} (ht : 2 ≤ t) (b₁ b₂ : Bool) :
    IsDomWord (mod2FamilyIIWord t b₁ b₂) := by
  intro i
  have hi := i.isLt
  have hx' : (if b₁ then ColLetter.B else ColLetter.A).rowSwap = .A ∨
      (if b₁ then ColLetter.B else ColLetter.A).rowSwap = .B := by cases b₁ <;> simp
  rcases lt_or_ge i.val 5 with hlt | hge
  · interval_cases hv : i.val
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hv]
      refine dom_of_comp_neighbors ?_
      rw [colPred_zero_eq rfl, colSucc_of_lt (m := 0) (by omega),
        mod2FamilyIIWord_of_ge_four t b₁ b₂ ⟨4 * t + 1, by omega⟩ (by dsimp only; omega)]
      simp only [mod2FamilyIIWord_apply, altStep, show (4 * t + 1 - 4) % 4 = 1 by omega]
      cases b₁ <;> simp
    · refine dom_of_eq_AB ?_
      rw [show i = ⟨1, by omega⟩ from Fin.ext hv]
      simp only [mod2FamilyIIWord_apply]; cases b₁ <;> simp
    · refine dom_of_eq_AB ?_
      rw [show i = ⟨2, by omega⟩ from Fin.ext hv]
      simp only [mod2FamilyIIWord_apply]; cases b₂ <;> simp
    · refine dom_of_eq_AB ?_
      rw [show i = ⟨3, by omega⟩ from Fin.ext hv]
      simp only [mod2FamilyIIWord_apply]; cases b₁ <;> simp
    · rw [show i = ⟨4, by omega⟩ from Fin.ext hv]
      refine dom_of_comp_neighbors ?_
      rw [colPred_of_pos (m := 4) (by omega) (by omega), colSucc_of_lt (m := 4) (by omega)]
      simp only [mod2FamilyIIWord_apply]; cases b₁ <;> simp
  · rcases eq_or_ne i.val (4 * t + 1) with hlast | hnelast
    · refine dom_of_eq_AB ?_
      rw [mod2FamilyIIWord_of_ge_four t b₁ b₂ i (by omega), hlast]
      simp only [altStep, show (4 * t + 1 - 4) % 4 = 1 by omega]
      cases b₁ <;> simp
    · have hp_val : (colPred i).val = i.val - 1 := val_colPred_of_pos (by omega)
      have hs_val : (colSucc i).val = i.val + 1 := val_colSucc_of_lt (by omega)
      rw [mod2FamilyIIWord_of_ge_four t b₁ b₂ i (by omega),
        mod2FamilyIIWord_of_ge_four t b₁ b₂ (colPred i) (by omega),
        mod2FamilyIIWord_of_ge_four t b₁ b₂ (colSucc i) (by omega), hp_val, hs_val,
        show i.val - 1 - 4 = i.val - 5 by omega, show i.val - 4 = (i.val - 5) + 1 by omega,
        show i.val + 1 - 4 = (i.val - 5) + 2 by omega]
      exact (altStep_dom_triple hx' (i.val - 5)).1

/-- Every `mod2FamilyIIWord t b₁ b₂` ($t \ge 2$) has weight `2 * t + 2`. -/
theorem wordWeight_mod2FamilyIIWord {t : ℕ} (ht : 2 ≤ t) (b₁ b₂ : Bool) :
    wordWeight (mod2FamilyIIWord t b₁ b₂) = 2 * t + 2 := by
  let f : ℕ → ℕ := fun m ↦ if h : m < 4 * t + 2 then (mod2FamilyIIWord t b₁ b₂ ⟨m, h⟩).weight else 0
  have hsum : wordWeight (mod2FamilyIIWord t b₁ b₂) = ∑ m ∈ Finset.range (4 * t + 2), f m := by
    rw [wordWeight_def, sum_fin_eq_sum_range]
  rw [hsum, ← Finset.sum_range_add_sum_Ico f (show 4 ≤ 4 * t + 2 by omega)]
  have hhead : ∑ m ∈ Finset.range 4, f m = 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [f, show 0 < 4 * t + 2 by omega, show 1 < 4 * t + 2 by omega,
      show 2 < 4 * t + 2 by omega, show 3 < 4 * t + 2 by omega, ↓reduceDIte,
      mod2FamilyIIWord_apply]
    cases b₁ <;> cases b₂ <;> rfl
  have hx' : (if b₁ then ColLetter.B else ColLetter.A).rowSwap = .A ∨
      (if b₁ then ColLetter.B else ColLetter.A).rowSwap = .B := by cases b₁ <;> simp
  have htail : ∑ m ∈ Finset.Ico 4 (4 * t + 2), f m = 2 * t - 1 := by
    refine sum_Ico_altStep (M := 2 * t - 1) (by omega) f hx' fun k hk ↦ ?_
    have hklt : 4 + k < 4 * t + 2 := by omega
    simp only [f, hklt, ↓reduceDIte]
    rw [mod2FamilyIIWord_of_ge_four t b₁ b₂ ⟨4 + k, hklt⟩ (Nat.le_add_right 4 k)]
    simp only [Nat.add_sub_cancel_left]
  rw [hhead, htail]; omega

/-- Every `mod2FamilyIIWord t b₁ b₂` ($t \ge 2$) is a minimum dominating word. -/
theorem isMinDomWord_mod2FamilyIIWord {t : ℕ} (ht : 2 ≤ t) (b₁ b₂ : Bool) :
    IsMinDomWord (mod2FamilyIIWord t b₁ b₂) :=
  ⟨isDomWord_mod2FamilyIIWord ht b₁ b₂,
    (wordWeight_mod2FamilyIIWord ht b₁ b₂).trans
      (dominationNumber_prismGraph_mod_two (by omega)).symm⟩

/-- Column `2` of `mod2FamilyIIWord t b₁ b₂` has excess supply `2`. -/
theorem colExcess_mod2FamilyIIWord_two {t : ℕ} (ht : 2 ≤ t) (b₁ b₂ : Bool) :
    colExcess (mod2FamilyIIWord t b₁ b₂) ⟨2, by omega⟩ = 2 := by
  rw [colExcess_def, colSupply_def, colPred_of_pos (by omega) (by omega), colSucc_of_lt (by omega)]
  simp only [mod2FamilyIIWord_apply]
  cases b₁ <;> cases b₂ <;> rfl

/-- Every `mod2FamilyIIWord t b₁ b₂` ($t \ge 2$) belongs to Family II. -/
theorem isMod2FamilyII_mod2FamilyIIWord {t : ℕ} (ht : 2 ≤ t) (b₁ b₂ : Bool) :
    IsMod2FamilyII (mod2FamilyIIWord t b₁ b₂) :=
  ⟨isMinDomWord_mod2FamilyIIWord ht b₁ b₂, mod2FamilyIIWord_ne_D t b₁ b₂,
    ⟨2, by omega⟩, colExcess_mod2FamilyIIWord_two ht b₁ b₂⟩

/-- In `mod2FamilyIIWord t b₁ b₂`, column `2` is the unique column of excess `2`, and columns
`1` and `3` have excess `1` while all others have excess `0`. -/
theorem colExcess_mod2FamilyIIWord_eq_zero {t : ℕ} (ht : 2 ≤ t) (b₁ b₂ : Bool)
    {i : Fin (4 * t + 2)} (h1 : i.val ≠ 1) (h2 : i.val ≠ 2) (h3 : i.val ≠ 3) :
    colExcess (mod2FamilyIIWord t b₁ b₂) i = 0 := by
  let w := mod2FamilyIIWord t b₁ b₂
  let i1 : Fin (4 * t + 2) := ⟨1, by omega⟩
  let i2 : Fin (4 * t + 2) := ⟨2, by omega⟩
  let i3 : Fin (4 * t + 2) := ⟨3, by omega⟩
  have he1 : colExcess w i1 = 1 := by
    rw [colExcess_def, colSupply_def, colPred_of_pos (m := 1) (by omega) (by omega),
      colSucc_of_lt (m := 1) (by omega)]
    dsimp only [w, i1]; simp only [mod2FamilyIIWord_apply]; cases b₁ <;> cases b₂ <;> simp
  have he2 : colExcess w i2 = 2 := colExcess_mod2FamilyIIWord_two ht b₁ b₂
  have he3 : colExcess w i3 = 1 := by
    rw [colExcess_def, colSupply_def, colPred_of_pos (m := 3) (by omega) (by omega),
      colSucc_of_lt (m := 3) (by omega)]
    dsimp only [w, i3]; simp only [mod2FamilyIIWord_apply]; cases b₁ <;> cases b₂ <;> simp
  have h12 : i1 ≠ i2 := fin_ne_of_val_ne (by omega) (by omega) (by omega)
  have h13 : i1 ≠ i3 := fin_ne_of_val_ne (by omega) (by omega) (by omega)
  have h23 : i2 ≠ i3 := fin_ne_of_val_ne (by omega) (by omega) (by omega)
  have hS : ∑ j ∈ ({i1, i2, i3} : Finset (Fin (4 * t + 2))), colExcess w j =
      ∑ j : Fin (4 * t + 2), colExcess w j := by
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, he1, he2, he3,
      sum_colExcess_mod_two (by omega) (isMinDomWord_mod2FamilyIIWord ht b₁ b₂)]
    omega
  refine eq_zero_of_sum_subset_eq {i1, i2, i3} (colExcess w) hS ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h ↦ h1 (congrArg Fin.val h), fun h ↦ h2 (congrArg Fin.val h),
    fun h ↦ h3 (congrArg Fin.val h)⟩

private lemma mod2FamilyIIWord_inj {t : ℕ} (ht : 2 ≤ t)
    {p₁ p₂ : Fin (4 * t + 2)} {b₁ b₂ b₁' b₂' : Bool}
    (h : wordShiftBack p₁ (mod2FamilyIIWord t b₁ b₂) =
      wordShiftBack p₂ (mod2FamilyIIWord t b₁' b₂')) :
    p₁ = p₂ ∧ b₁ = b₁' ∧ b₂ = b₂' := by
  have hc2 : colExcess (wordShiftBack p₁ (mod2FamilyIIWord t b₁ b₂)) (colAddNat p₂ 2) = 2 := by
    rw [h, wordShiftBack_def, colExcess_wordShift, colAddNat_add, add_comm 2, ← colAddNat_add,
      colAddNat_self_sub, colAddNat_of_lt (m := 0) (by omega)]
    exact colExcess_mod2FamilyIIWord_two ht b₁' b₂'
  rw [wordShiftBack_def, colExcess_wordShift] at hc2
  have hidx2 : colAddNat (colAddNat p₂ 2) (4 * t + 2 - p₁.val) = ⟨2, by omega⟩ := by
    by_contra hne
    rcases eq_or_ne (colAddNat (colAddNat p₂ 2) (4 * t + 2 - p₁.val)).val 1 with h1 | hne1
    · have h1eq : colAddNat (colAddNat p₂ 2) (4 * t + 2 - p₁.val) = ⟨1, by omega⟩ := Fin.ext h1
      rw [h1eq, colExcess_def, colSupply_def, colPred_of_pos (by omega) (by omega),
        colSucc_of_lt (by omega)] at hc2
      simp only [mod2FamilyIIWord_apply] at hc2
      cases b₁ <;> cases b₂ <;> simp at hc2
    · rcases eq_or_ne (colAddNat (colAddNat p₂ 2) (4 * t + 2 - p₁.val)).val 3 with h3 | hne3
      · have h3eq : colAddNat (colAddNat p₂ 2) (4 * t + 2 - p₁.val) = ⟨3, by omega⟩ := Fin.ext h3
        rw [h3eq, colExcess_def, colSupply_def, colPred_of_pos (by omega) (by omega),
          colSucc_of_lt (by omega)] at hc2
        simp only [mod2FamilyIIWord_apply] at hc2
        cases b₁ <;> cases b₂ <;> simp at hc2
      · have h0 := colExcess_mod2FamilyIIWord_eq_zero ht b₁ b₂ hne1
          (fun h2 ↦ hne (Fin.ext h2)) hne3
        omega
  have hp1_eq : colAddNat (colAddNat p₁ 2) (4 * t + 2 - p₁.val) = ⟨2, by omega⟩ := by
    rw [colAddNat_add, add_comm 2, ← colAddNat_add, colAddNat_self_sub,
      colAddNat_of_lt (m := 0) (by omega)]
  have hp : p₁ = p₂ :=
    colAddNat_injective 2 (colAddNat_injective (4 * t + 2 - p₁.val) (hp1_eq.trans hidx2.symm))
  subst hp
  have h1 := congrFun h (colAddNat p₁ 1)
  have h2 := congrFun h (colAddNat p₁ 2)
  rw [wordShiftBack_at_add_of_lt p₁ _ (by omega),
    wordShiftBack_at_add_of_lt p₁ _ (by omega)] at h1 h2
  simp only [mod2FamilyIIWord_apply] at h1 h2
  refine ⟨rfl, ?_, ?_⟩
  · cases b₁ <;> cases b₁' <;> simp_all
  · cases b₂ <;> cases b₂' <;> simp_all

/-- Unique backward-shift normal form for Family II ($t \ge 2$). -/
theorem isMod2FamilyII_unique_wordShiftBack {t : ℕ} (ht : 2 ≤ t)
    {w : Fin (4 * t + 2) → ColLetter} (hw : IsMod2FamilyII w) :
    ∃! x : Fin (4 * t + 2) × Bool × Bool,
      w = wordShiftBack x.1 (mod2FamilyIIWord t x.2.1 x.2.2) := by
  obtain ⟨hw_min, hnoD, c, hc⟩ := hw
  let p : Fin (4 * t + 2) := colPred (colPred c)
  let u := wordShift p.val w
  have hu_min : IsMinDomWord u := (isMinDomWord_wordShift_iff p.val w).mpr hw_min
  have hu_noD : ∀ j, u j ≠ .D := fun j ↦ hnoD (colAddNat j p.val)
  let i0 : Fin (4 * t + 2) := ⟨0, by omega⟩
  let i1 : Fin (4 * t + 2) := ⟨1, by omega⟩
  let i2 : Fin (4 * t + 2) := ⟨2, by omega⟩
  let i3 : Fin (4 * t + 2) := ⟨3, by omega⟩
  let i4 : Fin (4 * t + 2) := ⟨4, by omega⟩
  have hcp : colAddNat i2 p.val = c := by
    have h2 : colAddNat p 2 = c := by
      change colAddNat p (1 + 1) = c
      rw [← colAddNat_add, colAddNat_one, colAddNat_one]
      simp [p, colSucc_colPred]
    rw [← h2]; ext; simp [i2, val_colAddNat, Nat.add_comm]
  have hex2 : colExcess u i2 = 2 := by rw [colExcess_wordShift, hcp]; exact hc
  have hsup2 : colSupply u i2 = 4 := by
    have h2 := colExcess_add_two_of_isDomWord hu_min.1 i2; omega
  have hp1 : colPred i1 = i0 := colPred_of_pos (by omega) (by omega)
  have hs1 : colSucc i1 = i2 := colSucc_of_lt (by omega)
  have hp2 : colPred i2 = i1 := colPred_of_pos (by omega) (by omega)
  have hs2 : colSucc i2 = i3 := colSucc_of_lt (by omega)
  have hp3 : colPred i3 = i2 := colPred_of_pos (by omega) (by omega)
  have hs3 : colSucc i3 = i4 := colSucc_of_lt (by omega)
  have hwt_le : ∀ j, (u j).weight ≤ 1 := fun j ↦ by
    have hD := hu_noD j; cases h : u j <;> simp_all
  have hwt1 : (u i1).weight = 1 := by
    have h1 := hwt_le i1; have h2 := hwt_le i2; have h3 := hwt_le i3
    rw [colSupply_def, hp2, hs2] at hsup2; omega
  have hwt2 : (u i2).weight = 1 := by
    have h1 := hwt_le i1; have h2 := hwt_le i2; have h3 := hwt_le i3
    rw [colSupply_def, hp2, hs2] at hsup2; omega
  have hwt3 : (u i3).weight = 1 := by
    have h1 := hwt_le i1; have h2 := hwt_le i2; have h3 := hwt_le i3
    rw [colSupply_def, hp2, hs2] at hsup2; omega
  have hex1_eq : colExcess u i1 = 1 + (u i0).weight := by
    rw [colExcess_def, colSupply_def, hp1, hs1, hwt1, hwt2]; omega
  have hex3_eq : colExcess u i3 = 1 + (u i4).weight := by
    rw [colExcess_def, colSupply_def, hp3, hs3, hwt3, hwt2]; omega
  have h12 : i1 ≠ i2 := fin_ne_of_val_ne (by omega) (by omega) (by omega)
  have h13 : i1 ≠ i3 := fin_ne_of_val_ne (by omega) (by omega) (by omega)
  have h23 : i2 ≠ i3 := fin_ne_of_val_ne (by omega) (by omega) (by omega)
  have hsum : ∑ j : Fin (4 * t + 2), colExcess u j = 4 := sum_colExcess_mod_two (by omega) hu_min
  have hsub_le : colExcess u i1 + colExcess u i2 + colExcess u i3 ≤ 4 := by
    have h := Finset.sum_le_sum_of_subset (f := colExcess u)
      (Finset.subset_univ ({i1, i2, i3} : Finset (Fin (4 * t + 2))))
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, ← add_assoc, hsum] at h
    exact h
  have hu0 : u i0 = .C := (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hu4 : u i4 = .C := (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hS : ∑ j ∈ ({i1, i2, i3} : Finset (Fin (4 * t + 2))), colExcess u j =
      ∑ j : Fin (4 * t + 2), colExcess u j := by
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, hsum]; omega
  have hu3_AB : u i3 = .A ∨ u i3 = .B := (ColLetter.weight_eq_one_iff _).mp hwt3
  have hu2_AB : u i2 = .A ∨ u i2 = .B := (ColLetter.weight_eq_one_iff _).mp hwt2
  have hu5 : u (colSucc i4) = (u i3).rowSwap := by
    have hcomp := c_forces_comp_of_isDomWord hu_min.1 hu4 ⟨hu_noD _, hu_noD _⟩
    have hp4 : colPred i4 = i3 := colPred_of_pos (by omega) (by omega)
    rw [hp4] at hcomp
    rcases hu3_AB with h | h <;> rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have hu3'_AB : (u i3).rowSwap = .A ∨ (u i3).rowSwap = .B := by
    rcases hu3_AB with h | h <;> simp [h]
  have hchain := tight_chain_eq_altStep (K := 4 * t - 2) hu_min.1 i4
    (fun k _ _ ↦ hu_noD _) hu3'_AB hu4 hu5
    (fun k hk1 hkK ↦ by
      rw [← colExcess_eq_zero_iff hu_min.1]
      refine eq_zero_of_sum_subset_eq {i1, i2, i3} (colExcess u) hS ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases lt_or_eq_of_le hkK with hlt | rfl
      · rw [colAddNat_of_lt (m := 4) (by omega)]
        exact ⟨fin_ne_of_val_ne (by omega) (by omega) (by omega),
          fin_ne_of_val_ne (by omega) (by omega) (by omega),
          fin_ne_of_val_ne (by omega) (by omega) (by omega)⟩
      · rw [colAddNat_eq_zero (m := 4) (by omega) (by omega)]
        exact ⟨fin_ne_of_val_ne (by omega) (by omega) (by omega),
          fin_ne_of_val_ne (by omega) (by omega) (by omega),
          fin_ne_of_val_ne (by omega) (by omega) (by omega)⟩)
  have hu1_eq_u3 : u i1 = u i3 := by
    have hk := hchain (4 * t - 1) (by omega)
    have hidx : colAddNat i4 (4 * t - 1) = i1 := by
      ext; rw [val_colAddNat]; dsimp only [i4, i1]
      rw [show 4 + (4 * t - 1) = 1 + (4 * t + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hidx] at hk
    have hmod : (4 * t - 1) % 4 = 3 := by omega
    rw [hk]; simp only [altStep, hmod]; rcases hu3_AB with h | h <;> simp [h]
  let b₁ : Bool := decide (u i3 = .B)
  let b₂ : Bool := decide (u i2 = .B)
  have hxb₁ : (if b₁ then ColLetter.B else ColLetter.A) = u i3 := by
    rcases hu3_AB with h | h <;> simp [b₁, h]
  have hxb₂ : (if b₂ then ColLetter.B else ColLetter.A) = u i2 := by
    rcases hu2_AB with h | h <;> simp [b₂, h]
  have hu_eq : u = mod2FamilyIIWord t b₁ b₂ := by
    ext j
    rcases lt_or_ge j.val 4 with hlt | hge
    · interval_cases hv : j.val
      · rw [show j = i0 from Fin.ext hv, hu0]; simp [i0]
      · rw [show j = i1 from Fin.ext hv, hu1_eq_u3]; simp [i1, hxb₁]
      · rw [show j = i2 from Fin.ext hv]; simp [i2, hxb₂]
      · rw [show j = i3 from Fin.ext hv]; simp [i3, hxb₁]
    · rw [mod2FamilyIIWord_of_ge_four t b₁ b₂ j hge, hxb₁]
      have hk := hchain (j.val - 4) (by omega)
      have hidx : colAddNat i4 (j.val - 4) = j := by
        rw [colAddNat_of_lt (m := 4) (by omega)]; ext; dsimp only; omega
      rwa [hidx] at hk
  have hw_eq : w = wordShiftBack p (mod2FamilyIIWord t b₁ b₂) :=
    ((wordShiftBack_eq_iff p _ w).mpr hu_eq.symm).symm
  refine ⟨(p, b₁, b₂), hw_eq, ?_⟩
  rintro ⟨p', b₁', b₂'⟩ hp'
  have ⟨hp, hb1, hb2⟩ := mod2FamilyIIWord_inj ht (hw_eq.symm.trans hp')
  exact Prod.ext hp.symm (Prod.ext hb1.symm hb2.symm)

/-- Family II characterization via backward cyclic shifts ($t \ge 2$). -/
theorem isMod2FamilyII_iff_exists_wordShiftBack {t : ℕ} (ht : 2 ≤ t)
    (w : Fin (4 * t + 2) → ColLetter) :
    IsMod2FamilyII w ↔ ∃ (p : Fin (4 * t + 2)) (b₁ b₂ : Bool),
      w = wordShiftBack p (mod2FamilyIIWord t b₁ b₂) := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨⟨p, b₁, b₂⟩, h, _⟩ := isMod2FamilyII_unique_wordShiftBack ht hw; exact ⟨p, b₁, b₂, h⟩
  · rintro ⟨p, b₁, b₂, rfl⟩
    refine ⟨(isMinDomWord_wordShiftBack_iff p _).mpr (isMinDomWord_mod2FamilyIIWord ht b₁ b₂),
      fun j ↦ mod2FamilyIIWord_ne_D t b₁ b₂ _, colAddNat p 2, ?_⟩
    rw [wordShiftBack_def, colExcess_wordShift, colAddNat_add, add_comm 2, ← colAddNat_add,
      colAddNat_self_sub, colAddNat_of_lt (m := 0) (by omega)]
    exact colExcess_mod2FamilyIIWord_two ht b₁ b₂

/-- Unique cyclic-shift normal form for Family II ($t \ge 2$). -/
theorem isMod2FamilyII_unique_wordShift {t : ℕ} (ht : 2 ≤ t)
    {w : Fin (4 * t + 2) → ColLetter} (hw : IsMod2FamilyII w) :
    ∃! x : Fin (4 * t + 2) × Bool × Bool,
      w = wordShift x.1.val (mod2FamilyIIWord t x.2.1 x.2.2) :=
  existsUnique_wordShift_of_wordShiftBack
    (f := fun y : Bool × Bool ↦ mod2FamilyIIWord t y.1 y.2)
    (isMod2FamilyII_unique_wordShiftBack ht hw)

/-- Family II characterization via cyclic shifts ($t \ge 2$). -/
theorem isMod2FamilyII_iff_exists_wordShift {t : ℕ} (ht : 2 ≤ t)
    (w : Fin (4 * t + 2) → ColLetter) :
    IsMod2FamilyII w ↔ ∃ (p : Fin (4 * t + 2)) (b₁ b₂ : Bool),
      w = wordShift p.val (mod2FamilyIIWord t b₁ b₂) := by
  rw [isMod2FamilyII_iff_exists_wordShiftBack ht w]
  constructor
  · rintro ⟨p, b₁, b₂, rfl⟩
    exact ⟨finNegEquiv (4 * t + 2) p, b₁, b₂, (wordShift_finNegEquiv p _).symm⟩
  · rintro ⟨q, b₁, b₂, rfl⟩
    exact ⟨(finNegEquiv (4 * t + 2)).symm q, b₁, b₂,
      by rw [← wordShift_finNegEquiv, Equiv.apply_symm_apply]⟩

end FamilyII

end Papers.arxiv_2601_03488


