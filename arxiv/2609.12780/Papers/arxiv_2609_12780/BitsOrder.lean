module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho,
"A 4AP-free permutation of the positive integers", arXiv:2609.12780 (v1),
https://arxiv.org/abs/2609.12780v1. Original paper copyright (c) 2026 Boon Suan Ho,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2609_12780/README.md.
-/

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Sort

/-!
# The Binary Least-Significant-Bit Order and Reverse-Sorted Finite Words

This file formalizes the strict linear order `Nat.bitsLt` (`◁` in `arXiv:2609.12780v1`) on `ℕ`,
its structural parity and self-similarity laws, its arithmetic-progression avoidance and four-term
endpoint comparison identity, and the reverse `◁`-sorted word `Finset.reverseBitsWord` associated
to a finite set of natural numbers.

Given distinct `m, n : ℕ`, if `k` is the least binary bit index at which `m` and `n` differ, then
`Nat.bitsLt m n` holds precisely when bit `k` of `m` is `1` and bit `k` of `n` is `0`. Under this
order, every odd natural number precedes every even natural number, both parity classes are order
isomorphic to `(ℕ, Nat.bitsLt)` via `x ↦ 2 * x + 1` and `x ↦ 2 * x`, and `0` is the greatest
element. Neither `Nat.bitsLt` nor its dual admits a monotone three-term arithmetic progression,
and any four-term arithmetic progression `a, b, c, d` satisfies `Nat.bitsLt a b ↔ Nat.bitsLt c d`.

## Main declarations

* `Nat.bitsLt`: strict linear order comparing natural numbers at their least differing binary bit,
  with `1` preceding `0`.
* `Nat.bitsLtBool`, `Nat.instDecidableRelBitsLt`: logarithmic-time decision procedure for
  `Nat.bitsLt`.
* `Nat.bitsLt_irrefl`, `Nat.bitsLt_asymm`, `Nat.bitsLt_trans`, `Nat.bitsLt_trichotomous`,
  `Nat.instIsStrictTotalOrderBitsLt`: strict total order structure of `Nat.bitsLt`.
* `Nat.not_bitsLt_zero_left`, `Nat.bitsLt_zero_right_iff`, `Nat.bitsLt_of_odd_of_even`,
  `Nat.bitsLt_two_mul_iff`, `Nat.bitsLt_two_mul_add_one_iff`,
  `Nat.pairwise_bitsLt_seven_to_zero`: greatest element `0`, parity precedence, self-similarity,
  and the `{0, ..., 7}` benchmark chain `7 ◁ 3 ◁ 5 ◁ 1 ◁ 6 ◁ 2 ◁ 4 ◁ 0`.
* `Nat.testBit_eq_and_bnot_of_step_two_pow_mul_odd`: bit preservation below `k` and bit flip at
  `k` along an integer step `2 ^ k * q` with `Odd q`.
* `Nat.not_bitsLt_threeAP`, `Nat.not_flip_bitsLt_threeAP`: three-term arithmetic progression
  avoidance for `Nat.bitsLt` and its dual.
* `Nat.bitsLt_iff_of_fourAP`: endpoint comparison equivalence `Nat.bitsLt a b ↔ Nat.bitsLt c d`
  for four-term arithmetic progressions.
* `Nat.bitsGe`, `Finset.reverseBitsWord`: reflexive dual `¬ Nat.bitsLt m n` and the reverse
  `Nat.bitsLt`-sorted word of a `Finset ℕ`, together with membership, cardinality, `Nodup`,
  `Pairwise`, and `[0]`-prefix APIs.

## Source correspondence

* Definition of `◁`, `{0, ..., 7}` example, parity precedence, self-similarity, and greatest
  element `0` (`4ap.tex`, lines 86–101): `Nat.bitsLt`, `Nat.pairwise_bitsLt_seven_to_zero`,
  `Nat.bitsLt_of_odd_of_even`, `Nat.bitsLt_two_mul_iff`, `Nat.bitsLt_two_mul_add_one_iff`,
  `Nat.not_bitsLt_zero_left`, `Nat.bitsLt_zero_right_iff`.
* Elementary 3AP-freeness proof and equation `\eqref{eq:pairs}` (`4ap.tex`, lines 109–121):
  `Nat.testBit_eq_and_bnot_of_step_two_pow_mul_odd`, `Nat.not_bitsLt_threeAP`,
  `Nat.not_flip_bitsLt_threeAP`, `Nat.bitsLt_iff_of_fourAP`.
* Reverse `◁`-sorted finite sets for `\ref{lem:base}` and `\ref{alg:extend}` (`4ap.tex`,
  lines 134–140, 172–175, 203–205): `Nat.bitsGe`, `Finset.reverseBitsWord`,
  `Finset.pairwise_reverseBitsWord`, `Finset.zero_singleton_prefix_reverseBitsWord`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12780

namespace Nat

/-! ### Binary least-significant-bit strict order `Nat.bitsLt` -/

/-- Strict linear order on `ℕ` comparing two numbers at the smallest binary bit index `k` where
they differ, placing bit `1` before bit `0`. -/
def bitsLt (m n : ℕ) : Prop :=
  ∃ k : ℕ, (∀ i < k, m.testBit i = n.testBit i) ∧ m.testBit k = true ∧ n.testBit k = false

/-- Explicit unfolding equation for `Nat.bitsLt`. -/
theorem bitsLt_def (m n : ℕ) :
    bitsLt m n =
      ∃ k : ℕ, (∀ i < k, m.testBit i = n.testBit i) ∧ m.testBit k = true ∧ n.testBit k = false :=
  rfl

/-- Characterization of `Nat.bitsLt` in terms of the least differing binary bit. -/
@[grind =]
theorem bitsLt_iff {m n : ℕ} :
    bitsLt m n ↔
      ∃ k : ℕ, (∀ i < k, m.testBit i = n.testBit i) ∧ m.testBit k = true ∧ n.testBit k = false :=
  Iff.rfl

private theorem testBit_zero_eq_true_iff {n : ℕ} : n.testBit 0 = true ↔ n % 2 = 1 := by
  simp [Nat.testBit_zero]

private theorem testBit_zero_eq_false_iff {n : ℕ} : n.testBit 0 = false ↔ n % 2 = 0 := by
  simp [Nat.testBit_zero]

private theorem bitsLt_step_iff (m n : ℕ) :
    bitsLt m n ↔
      (m.testBit 0 = true ∧ n.testBit 0 = false) ∨
        (m.testBit 0 = n.testBit 0 ∧ bitsLt (m / 2) (n / 2)) := by
  rw [bitsLt_iff, bitsLt_iff]
  constructor
  · rintro ⟨(_ | k), hlow, hm, hn⟩
    · exact Or.inl ⟨hm, hn⟩
    · refine Or.inr ⟨hlow 0 (Nat.zero_lt_succ k), k, fun i hi ↦ ?_, ?_, ?_⟩
      · simpa only [Nat.testBit_add_one] using hlow (i + 1) (Nat.succ_lt_succ hi)
      · simpa only [Nat.testBit_add_one] using hm
      · simpa only [Nat.testBit_add_one] using hn
  · rintro (⟨hm, hn⟩ | ⟨h0, k, hlow, hm, hn⟩)
    · exact ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), hm, hn⟩
    · refine ⟨k + 1, fun i hi ↦ ?_, ?_, ?_⟩
      · cases i with
        | zero => exact h0
        | succ j =>
          simpa only [Nat.testBit_add_one] using hlow j (Nat.lt_of_succ_lt_succ hi)
      · simpa only [Nat.testBit_add_one] using hm
      · simpa only [Nat.testBit_add_one] using hn

/-- `Nat.bitsLt` is irreflexive. -/
theorem bitsLt_irrefl (n : ℕ) : ¬ bitsLt n n := by
  rintro ⟨k, _, ht, hf⟩
  rw [ht] at hf
  exact Bool.noConfusion hf

/-- Simp normal form for irreflexivity of `Nat.bitsLt`. -/
@[simp]
theorem bitsLt_self (n : ℕ) : ¬ bitsLt n n :=
  bitsLt_irrefl n

/-- `Nat.bitsLt` is asymmetric. -/
theorem bitsLt_asymm {m n : ℕ} (hmn : bitsLt m n) : ¬ bitsLt n m := by
  rcases hmn with ⟨k₁, hlow₁, hm₁, hn₁⟩
  rintro ⟨k₂, hlow₂, hn₂, hm₂⟩
  rcases lt_trichotomy k₁ k₂ with hk | rfl | hk
  · have heq := hlow₂ k₁ hk
    rw [hn₁, hm₁] at heq
    exact Bool.noConfusion heq
  · rw [hm₁] at hm₂
    exact Bool.noConfusion hm₂
  · have heq := hlow₁ k₂ hk
    rw [hm₂, hn₂] at heq
    exact Bool.noConfusion heq

/-- `Nat.bitsLt` is transitive. -/
theorem bitsLt_trans {a b c : ℕ} (hab : bitsLt a b) (hbc : bitsLt b c) : bitsLt a c := by
  rcases hab with ⟨k₁, hlow₁, ha₁, hb₁⟩
  rcases hbc with ⟨k₂, hlow₂, hb₂, hc₂⟩
  rcases lt_trichotomy k₁ k₂ with hk | rfl | hk
  · refine ⟨k₁, fun i hi ↦ (hlow₁ i hi).trans (hlow₂ i (hi.trans hk)), ha₁, ?_⟩
    rw [← hlow₂ k₁ hk, hb₁]
  · rw [hb₁] at hb₂
    exact Bool.noConfusion hb₂
  · refine ⟨k₂, fun i hi ↦ (hlow₁ i (hi.trans hk)).trans (hlow₂ i hi), ?_, hc₂⟩
    rw [hlow₁ k₂ hk, hb₂]

/-- Distinctness of elements related by `Nat.bitsLt`. -/
theorem bitsLt_ne {m n : ℕ} (h : bitsLt m n) : m ≠ n := by
  rintro rfl
  exact bitsLt_irrefl m h

/-! ### Greatest element `0`, parity, self-similarity, and fast decidability -/

/-- `0` is the greatest element under `Nat.bitsLt`: nothing follows `0`. -/
@[simp]
theorem not_bitsLt_zero_left (n : ℕ) : ¬ bitsLt 0 n := by
  rintro ⟨k, _, h, _⟩
  simp at h

/-- Every nonzero natural number precedes `0` under `Nat.bitsLt`. -/
@[simp, grind =]
theorem bitsLt_zero_right_iff {m : ℕ} : bitsLt m 0 ↔ m ≠ 0 := by
  constructor
  · exact bitsLt_ne
  · intro hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rw [bitsLt_step_iff]
      rcases hbit : m.testBit 0 with _ | _
      · right
        have hmeven : m % 2 = 0 := testBit_zero_eq_false_iff.mp hbit
        exact ⟨by simp, ih (m / 2) (by omega) (by omega)⟩
      · exact Or.inl ⟨rfl, by simp⟩

/-- Bounded structural-recursion helper for `Nat.bitsLtBool`, enabling direct kernel reduction. -/
def bitsLtBoolAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | _ + 1, 0, _ => false
  | _ + 1, _ + 1, 0 => true
  | f + 1, m + 1, n + 1 =>
    if (m + 1).testBit 0 != (n + 1).testBit 0 then (m + 1).testBit 0
    else bitsLtBoolAux f ((m + 1) / 2) ((n + 1) / 2)

private theorem bitsLtBoolAux_eq_true_iff :
    ∀ f m n : ℕ, m ≤ f → (bitsLtBoolAux f m n = true ↔ bitsLt m n)
  | 0, m, n, hmf => by
    obtain rfl : m = 0 := Nat.le_zero.mp hmf
    simp [bitsLtBoolAux]
  | f + 1, 0, n, _ => by
    simp [bitsLtBoolAux]
  | f + 1, m + 1, 0, _ => by
    simp [bitsLtBoolAux]
  | f + 1, m + 1, n + 1, hmf => by
    simp only [bitsLtBoolAux]
    by_cases h0 : (m + 1).testBit 0 = (n + 1).testBit 0
    · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [bitsLtBoolAux_eq_true_iff f ((m + 1) / 2) ((n + 1) / 2) (by omega),
        bitsLt_step_iff (m + 1) (n + 1)]
      rcases hn0 : (n + 1).testBit 0 with _ | _ <;> simp [h0, hn0]
    · have hbne : ((m + 1).testBit 0 != (n + 1).testBit 0) = true := bne_iff_ne.mpr h0
      simp only [hbne, ↓reduceIte]
      rw [bitsLt_step_iff (m + 1) (n + 1)]
      rcases hm0 : (m + 1).testBit 0 with _ | _ <;>
        rcases hn0 : (n + 1).testBit 0 with _ | _ <;> simp_all

/-- Fast logarithmic-time Boolean decision procedure for `Nat.bitsLt`, structurally recursive
for direct kernel evaluation. -/
def bitsLtBool (m n : ℕ) : Bool :=
  bitsLtBoolAux m m n

/-- Correctness of `Nat.bitsLtBool` with respect to `Nat.bitsLt`. -/
@[simp, grind =]
theorem bitsLtBool_eq_true_iff {m n : ℕ} : bitsLtBool m n = true ↔ bitsLt m n :=
  bitsLtBoolAux_eq_true_iff m m n le_rfl

/-- Negative evaluation of `Nat.bitsLtBool`. -/
@[simp, grind =]
theorem bitsLtBool_eq_false_iff {m n : ℕ} : bitsLtBool m n = false ↔ ¬ bitsLt m n := by
  rw [← Bool.not_eq_true, bitsLtBool_eq_true_iff]

/-- Computable `O(log(m + 1))` decidability instance for `Nat.bitsLt`. -/
instance instDecidableRelBitsLt : DecidableRel bitsLt :=
  fun m n ↦ decidable_of_iff (bitsLtBool m n = true) bitsLtBool_eq_true_iff

/-- Any two natural numbers are comparable under `Nat.bitsLt` or equal. -/
theorem bitsLt_trichotomous (m n : ℕ) : bitsLt m n ∨ m = n ∨ bitsLt n m := by
  induction hsum : m + n using Nat.strong_induction_on generalizing m n with
  | ind s ih =>
    subst hsum
    by_cases hm : m = 0
    · subst hm
      by_cases hn : n = 0
      · exact Or.inr (Or.inl hn.symm)
      · exact Or.inr (Or.inr (bitsLt_zero_right_iff.mpr hn))
    · by_cases hn : n = 0
      · subst hn
        exact Or.inl (bitsLt_zero_right_iff.mpr hm)
      · rcases hm0 : m.testBit 0 with _ | _ <;> rcases hn0 : n.testBit 0 with _ | _
        · have hm_even : m % 2 = 0 := testBit_zero_eq_false_iff.mp hm0
          have hn_even : n % 2 = 0 := testBit_zero_eq_false_iff.mp hn0
          rcases ih (m / 2 + n / 2) (by omega) (m / 2) (n / 2) rfl with hlt | heq | hgt
          · exact Or.inl ((bitsLt_step_iff m n).mpr (Or.inr ⟨hm0.trans hn0.symm, hlt⟩))
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr ((bitsLt_step_iff n m).mpr (Or.inr ⟨hn0.trans hm0.symm, hgt⟩)))
        · exact Or.inr (Or.inr ((bitsLt_step_iff n m).mpr (Or.inl ⟨hn0, hm0⟩)))
        · exact Or.inl ((bitsLt_step_iff m n).mpr (Or.inl ⟨hm0, hn0⟩))
        · have hm_odd : m % 2 = 1 := testBit_zero_eq_true_iff.mp hm0
          have hn_odd : n % 2 = 1 := testBit_zero_eq_true_iff.mp hn0
          rcases ih (m / 2 + n / 2) (by omega) (m / 2) (n / 2) rfl with hlt | heq | hgt
          · exact Or.inl ((bitsLt_step_iff m n).mpr (Or.inr ⟨hm0.trans hn0.symm, hlt⟩))
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr ((bitsLt_step_iff n m).mpr (Or.inr ⟨hn0.trans hm0.symm, hgt⟩)))

/-- Irreflexivity typeclass instance for `Nat.bitsLt`. -/
instance instIrreflBitsLt : Std.Irrefl bitsLt :=
  ⟨bitsLt_irrefl⟩

/-- Asymmetry typeclass instance for `Nat.bitsLt`. -/
instance instAsymmBitsLt : Std.Asymm bitsLt :=
  ⟨fun _ _ ↦ bitsLt_asymm⟩

/-- Transitivity typeclass instance for `Nat.bitsLt`. -/
instance instIsTransBitsLt : IsTrans ℕ bitsLt :=
  ⟨fun _ _ _ ↦ bitsLt_trans⟩

/-- Trichotomy typeclass instance for `Nat.bitsLt`. -/
instance instTrichotomousBitsLt : Std.Trichotomous bitsLt :=
  ⟨fun m n hmn hnm ↦ (bitsLt_trichotomous m n).elim (fun h ↦ absurd h hmn)
    (fun h ↦ h.elim id (fun h' ↦ absurd h' hnm))⟩

/-- Strict total order instance for `Nat.bitsLt` on `ℕ`. -/
instance instIsStrictTotalOrderBitsLt : IsStrictTotalOrder ℕ bitsLt where

/-- Every odd natural number precedes every even natural number under `Nat.bitsLt`. -/
theorem bitsLt_of_odd_of_even {m n : ℕ} (hm : Odd m) (hn : Even n) : bitsLt m n := by
  rw [bitsLt_step_iff]
  rcases hm with ⟨x, rfl⟩
  rcases hn with ⟨y, rfl⟩
  exact Or.inl ⟨testBit_zero_eq_true_iff.mpr (by omega), testBit_zero_eq_false_iff.mpr (by omega)⟩

/-- No even natural number precedes an odd natural number under `Nat.bitsLt`. -/
theorem not_bitsLt_of_even_of_odd {m n : ℕ} (hm : Even m) (hn : Odd n) : ¬ bitsLt m n :=
  bitsLt_asymm (bitsLt_of_odd_of_even hn hm)

/-- Self-similarity of `Nat.bitsLt` on even natural numbers. -/
@[simp, grind =]
theorem bitsLt_two_mul_iff {x y : ℕ} : bitsLt (2 * x) (2 * y) ↔ bitsLt x y := by
  rw [bitsLt_step_iff]
  have hx : (2 * x).testBit 0 = false := testBit_zero_eq_false_iff.mpr (by omega)
  have hy : (2 * y).testBit 0 = false := testBit_zero_eq_false_iff.mpr (by omega)
  simp [hx, hy]

/-- Self-similarity of `Nat.bitsLt` on odd natural numbers. -/
@[simp, grind =]
theorem bitsLt_two_mul_add_one_iff {x y : ℕ} : bitsLt (2 * x + 1) (2 * y + 1) ↔ bitsLt x y := by
  rw [bitsLt_step_iff]
  have hx : (2 * x + 1).testBit 0 = true := testBit_zero_eq_true_iff.mpr (by omega)
  have hy : (2 * y + 1).testBit 0 = true := testBit_zero_eq_true_iff.mpr (by omega)
  have hdx : (2 * x + 1) / 2 = x := by omega
  have hdy : (2 * y + 1) / 2 = y := by omega
  simp [hx, hy, hdx, hdy]

/-- Restricted to `{0, ..., 7}`, `Nat.bitsLt` yields `7 ◁ 3 ◁ 5 ◁ 1 ◁ 6 ◁ 2 ◁ 4 ◁ 0`. -/
theorem pairwise_bitsLt_seven_to_zero : [7, 3, 5, 1, 6, 2, 4, 0].Pairwise bitsLt := by
  decide

/-! ### Arithmetic progressions under `Nat.bitsLt` -/

/-- Adding an integer step `2 ^ k * q` with `Odd q` between natural numbers `a` and `b` preserves
all binary bits strictly below `k` and flips bit `k`. -/
theorem testBit_eq_and_bnot_of_step_two_pow_mul_odd {a b k : ℕ} {q : ℤ}
    (hq : Odd q) (hab : (b : ℤ) = a + (2 : ℤ) ^ k * q) :
    (∀ i < k, a.testBit i = b.testBit i) ∧ b.testBit k = !a.testBit k := by
  induction k generalizing a b with
  | zero =>
    refine ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), ?_⟩
    rcases hq with ⟨m, rfl⟩
    have hpow : (2 : ℤ) ^ 0 * (2 * m + 1) = 2 * m + 1 := by simp
    rw [hpow] at hab
    rcases ha : a.testBit 0 with _ | _
    · have ha0 : a % 2 = 0 := testBit_zero_eq_false_iff.mp ha
      exact testBit_zero_eq_true_iff.mpr (by omega)
    · have ha1 : a % 2 = 1 := testBit_zero_eq_true_iff.mp ha
      exact testBit_zero_eq_false_iff.mpr (by omega)
  | succ k ih =>
    have hpow : (2 : ℤ) ^ (k + 1) * q = 2 * ((2 : ℤ) ^ k * q) := by
      rw [Int.pow_succ, Int.mul_comm ((2 : ℤ) ^ k) 2, Int.mul_assoc]
    let t : ℤ := (2 : ℤ) ^ k * q
    have hbt : (b : ℤ) = a + 2 * t := by
      rw [hab, hpow]
    have hrem : a % 2 = b % 2 := by omega
    have hdiv : ((b / 2 : ℕ) : ℤ) = (a / 2 : ℕ) + (2 : ℤ) ^ k * q := by
      change ((b / 2 : ℕ) : ℤ) = (a / 2 : ℕ) + t
      omega
    obtain ⟨hlow, hflip⟩ := ih hdiv
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · cases i with
      | zero => simp [Nat.testBit_zero, hrem]
      | succ j =>
        simpa only [Nat.testBit_add_one] using hlow j (Nat.lt_of_succ_lt_succ hi)
    · simpa only [Nat.testBit_add_one] using hflip

/-- `Nat.bitsLt` contains no nonconstant three-term arithmetic progression. -/
theorem not_bitsLt_threeAP {a b c : ℕ} {r : ℤ} (hr : r ≠ 0)
    (hb : (b : ℤ) = a + r) (hc : (c : ℤ) = a + 2 * r) :
    ¬ (bitsLt a b ∧ bitsLt b c) := by
  induction hn : r.natAbs using Nat.strong_induction_on generalizing a b c r with
  | ind n ih =>
    subst hn
    by_cases hpar : r % 2 = 0
    · let r' : ℤ := r / 2
      have hr2 : r = 2 * r' := by omega
      have hr'0 : r' ≠ 0 := by omega
      have hlt : r'.natAbs < r.natAbs := by omega
      have hrem_ab : a % 2 = b % 2 := by omega
      have hrem_bc : b % 2 = c % 2 := by omega
      have h0_ab : a.testBit 0 = b.testBit 0 := by simp [Nat.testBit_zero, hrem_ab]
      have h0_bc : b.testBit 0 = c.testBit 0 := by simp [Nat.testBit_zero, hrem_bc]
      have hb' : ((b / 2 : ℕ) : ℤ) = (a / 2 : ℕ) + r' := by omega
      have hc' : ((c / 2 : ℕ) : ℤ) = (a / 2 : ℕ) + 2 * r' := by omega
      rintro ⟨hab, hbc⟩
      have hab' : bitsLt (a / 2) (b / 2) := by
        rcases (bitsLt_step_iff a b).mp hab with ⟨ha, hb0⟩ | ⟨_, h⟩
        · rw [h0_ab, hb0] at ha
          exact Bool.noConfusion ha
        · exact h
      have hbc' : bitsLt (b / 2) (c / 2) := by
        rcases (bitsLt_step_iff b c).mp hbc with ⟨hb0, hc0⟩ | ⟨_, h⟩
        · rw [h0_bc, hc0] at hb0
          exact Bool.noConfusion hb0
        · exact h
      exact ih r'.natAbs hlt hr'0 hb' hc' rfl ⟨hab', hbc'⟩
    · rintro ⟨hab, hbc⟩
      by_cases ha : a % 2 = 0
      · have hba : bitsLt b a :=
          bitsLt_of_odd_of_even ⟨b / 2, by omega⟩ ⟨a / 2, by omega⟩
        exact bitsLt_asymm hba hab
      · have hcb : bitsLt c b :=
          bitsLt_of_odd_of_even ⟨c / 2, by omega⟩ ⟨b / 2, by omega⟩
        exact bitsLt_asymm hcb hbc

/-- The dual of `Nat.bitsLt` contains no nonconstant three-term arithmetic progression. -/
theorem not_flip_bitsLt_threeAP {a b c : ℕ} {r : ℤ} (hr : r ≠ 0)
    (hb : (b : ℤ) = a + r) (hc : (c : ℤ) = a + 2 * r) :
    ¬ (bitsLt b a ∧ bitsLt c b) := by
  rintro ⟨hba, hcb⟩
  exact not_bitsLt_threeAP (a := c) (b := b) (c := a) (r := -r) (by omega) (by omega) (by omega)
    ⟨hcb, hba⟩

/-- In any four-term arithmetic progression `a, b, c, d` in `ℕ`, the first pair and last pair are
ordered identically under `Nat.bitsLt`. -/
theorem bitsLt_iff_of_fourAP {a b c d : ℕ} {r : ℤ}
    (hb : (b : ℤ) = a + r) (hc : (c : ℤ) = a + 2 * r) (hd : (d : ℤ) = a + 3 * r) :
    bitsLt a b ↔ bitsLt c d := by
  induction hn : r.natAbs using Nat.strong_induction_on generalizing a b c d r with
  | ind n ih =>
    subst hn
    by_cases hr : r = 0
    · have hab_eq : a = b := by omega
      have hcd_eq : c = d := by omega
      simp [hab_eq, hcd_eq]
    · by_cases hpar : r % 2 = 0
      · let r' : ℤ := r / 2
        have hr2 : r = 2 * r' := by omega
        have hlt : r'.natAbs < r.natAbs := by omega
        have hrem_ab : a % 2 = b % 2 := by omega
        have hrem_cd : c % 2 = d % 2 := by omega
        have h0_ab : a.testBit 0 = b.testBit 0 := by simp [Nat.testBit_zero, hrem_ab]
        have h0_cd : c.testBit 0 = d.testBit 0 := by simp [Nat.testBit_zero, hrem_cd]
        have hab_iff : bitsLt a b ↔ bitsLt (a / 2) (b / 2) := by
          rw [bitsLt_step_iff]
          rcases h : b.testBit 0 with _ | _ <;> simp [h0_ab, h]
        have hcd_iff : bitsLt c d ↔ bitsLt (c / 2) (d / 2) := by
          rw [bitsLt_step_iff]
          rcases h : d.testBit 0 with _ | _ <;> simp [h0_cd, h]
        rw [hab_iff, hcd_iff]
        exact ih r'.natAbs hlt (by omega) (by omega) (by omega) rfl
      · by_cases ha : a % 2 = 0
        · have hba : bitsLt b a :=
            bitsLt_of_odd_of_even ⟨b / 2, by omega⟩ ⟨a / 2, by omega⟩
          have hdc : bitsLt d c :=
            bitsLt_of_odd_of_even ⟨d / 2, by omega⟩ ⟨c / 2, by omega⟩
          exact iff_of_false (bitsLt_asymm hba) (bitsLt_asymm hdc)
        · have hab : bitsLt a b :=
            bitsLt_of_odd_of_even ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩
          have hcd : bitsLt c d :=
            bitsLt_of_odd_of_even ⟨c / 2, by omega⟩ ⟨d / 2, by omega⟩
          exact iff_of_true hab hcd

/-! ### Reflexive dual `Nat.bitsGe` -/

/-- Reflexive dual of `Nat.bitsLt`, defined by `¬ bitsLt m n` (equivalently `m = n ∨ bitsLt n m`),
used to sort finite sets in reverse `Nat.bitsLt` order. -/
def bitsGe (m n : ℕ) : Prop := ¬ bitsLt m n

/-- Explicit unfolding equation for `Nat.bitsGe`. -/
theorem bitsGe_def (m n : ℕ) : bitsGe m n = ¬ bitsLt m n := rfl

/-- Characterization of `Nat.bitsGe` as the negation of `Nat.bitsLt`. -/
@[grind =]
theorem bitsGe_iff_not_bitsLt {m n : ℕ} : bitsGe m n ↔ ¬ bitsLt m n := Iff.rfl

/-- `Nat.bitsGe m n` holds if and only if `m = n` or `Nat.bitsLt n m`. -/
theorem bitsGe_iff_eq_or_bitsLt {m n : ℕ} : bitsGe m n ↔ m = n ∨ bitsLt n m := by
  rw [bitsGe_iff_not_bitsLt]
  constructor
  · intro h
    rcases bitsLt_trichotomous m n with hlt | heq | hgt
    · exact absurd hlt h
    · exact Or.inl heq
    · exact Or.inr hgt
  · rintro (rfl | hgt)
    · exact bitsLt_irrefl m
    · exact bitsLt_asymm hgt

/-- On distinct elements, `Nat.bitsGe m n` is equivalent to `Nat.bitsLt n m`. -/
theorem bitsGe_iff_bitsLt_of_ne {m n : ℕ} (h : m ≠ n) : bitsGe m n ↔ bitsLt n m := by
  rw [bitsGe_iff_eq_or_bitsLt]
  exact or_iff_right h

/-- Reflexivity of `Nat.bitsGe`. -/
@[simp]
theorem bitsGe_self (n : ℕ) : bitsGe n n :=
  bitsLt_irrefl n

/-- `0` precedes every natural number in the reverse order `Nat.bitsGe`. -/
@[simp]
theorem bitsGe_zero_left (n : ℕ) : bitsGe 0 n :=
  not_bitsLt_zero_left n

/-- Computable decidability instance for `Nat.bitsGe`. -/
instance instDecidableRelBitsGe : DecidableRel bitsGe :=
  fun m n ↦ decidable_of_iff (bitsLtBool m n = false) bitsLtBool_eq_false_iff

/-- Reflexivity typeclass instance for `Nat.bitsGe`. -/
instance instReflBitsGe : Std.Refl bitsGe :=
  ⟨bitsGe_self⟩

/-- Transitivity typeclass instance for `Nat.bitsGe`. -/
instance instIsTransBitsGe : IsTrans ℕ bitsGe where
  trans a b c hab hbc hac := by
    rcases bitsGe_iff_eq_or_bitsLt.mp hab with rfl | hba
    · exact hbc hac
    · rcases bitsGe_iff_eq_or_bitsLt.mp hbc with rfl | hcb
      · exact bitsLt_asymm hba hac
      · exact bitsLt_asymm (bitsLt_trans hcb hba) hac

/-- Antisymmetry typeclass instance for `Nat.bitsGe`. -/
instance instAntisymmBitsGe : Std.Antisymm bitsGe where
  antisymm a b hab hba := by
    rcases bitsLt_trichotomous a b with hlt | heq | hgt
    · exact absurd hlt hab
    · exact heq
    · exact absurd hgt hba

/-- Totality typeclass instance for `Nat.bitsGe`. -/
instance instTotalBitsGe : Std.Total bitsGe where
  total a b := by
    by_cases h : bitsLt a b
    · exact Or.inr (bitsLt_asymm h)
    · exact Or.inl h

/-- Unbundled linear order instance for `Nat.bitsGe` on `ℕ`. -/
instance instIsLinearOrderBitsGe : IsLinearOrder ℕ bitsGe where

end Nat

namespace Finset

/-! ### Reverse `Nat.bitsLt`-sorted finite sets (`Finset.reverseBitsWord`) -/

/-- List the elements of `S : Finset ℕ` without repetition in reverse `Nat.bitsLt` order
(so `Nat.bitsLt b a` holds whenever `a` precedes `b` in the list). -/
def reverseBitsWord (S : Finset ℕ) : List ℕ :=
  S.sort Nat.bitsGe

/-- Explicit unfolding equation for `Finset.reverseBitsWord`. -/
theorem reverseBitsWord_def (S : Finset ℕ) : reverseBitsWord S = S.sort Nat.bitsGe :=
  rfl

/-- The reverse `Nat.bitsLt` word of the empty set is empty. -/
@[simp, grind =]
theorem reverseBitsWord_empty : reverseBitsWord (∅ : Finset ℕ) = [] :=
  Finset.sort_empty Nat.bitsGe

/-- The reverse `Nat.bitsLt` word of a singleton `{a}` is `[a]`. -/
@[simp, grind =]
theorem reverseBitsWord_singleton (a : ℕ) : reverseBitsWord ({a} : Finset ℕ) = [a] :=
  Finset.sort_singleton Nat.bitsGe a

/-- Membership in `reverseBitsWord S` coincides with membership in `S`. -/
@[simp, grind =]
theorem mem_reverseBitsWord {S : Finset ℕ} {x : ℕ} : x ∈ reverseBitsWord S ↔ x ∈ S :=
  Finset.mem_sort Nat.bitsGe

/-- The length of `reverseBitsWord S` equals `S.card`. -/
@[simp, grind =]
theorem length_reverseBitsWord (S : Finset ℕ) : (reverseBitsWord S).length = S.card :=
  Finset.length_sort Nat.bitsGe

/-- `reverseBitsWord S` contains no duplicate entries. -/
@[simp]
theorem nodup_reverseBitsWord (S : Finset ℕ) : (reverseBitsWord S).Nodup :=
  S.sort_nodup Nat.bitsGe

/-- Converting `reverseBitsWord S` back to a `Finset` recovers `S`. -/
@[simp, grind =]
theorem toFinset_reverseBitsWord (S : Finset ℕ) : (reverseBitsWord S).toFinset = S :=
  S.sort_toFinset Nat.bitsGe

private theorem pairwise_of_pairwise_of_nodup {α : Type*} {r s : α → α → Prop} {l : List α}
    (hr : l.Pairwise r) (hn : l.Nodup) (himp : ∀ a b, r a b → a ≠ b → s a b) :
    l.Pairwise s := by
  induction hr with
  | nil => exact .nil
  | @cons a l ha _ ih =>
    rw [List.nodup_cons] at hn
    exact .cons (fun b hb ↦ himp a b (ha b hb) (fun h ↦ hn.1 (h ▸ hb))) (ih hn.2)

/-- Entries of `reverseBitsWord S` are strictly ordered in reverse `Nat.bitsLt` order:
whenever `a` precedes `b` in `reverseBitsWord S`, `Nat.bitsLt b a` holds. -/
theorem pairwise_reverseBitsWord (S : Finset ℕ) :
    (reverseBitsWord S).Pairwise (fun a b ↦ Nat.bitsLt b a) :=
  pairwise_of_pairwise_of_nodup (S.pairwise_sort Nat.bitsGe) (nodup_reverseBitsWord S)
    fun _ _ hge hne ↦ (Nat.bitsGe_iff_bitsLt_of_ne hne).mp hge

/-- When `0 ∈ S`, `reverseBitsWord S` splits as `0` followed by `reverseBitsWord (S.erase 0)`. -/
theorem reverseBitsWord_eq_zero_cons_erase {S : Finset ℕ} (h0 : 0 ∈ S) :
    reverseBitsWord S = 0 :: reverseBitsWord (S.erase 0) := by
  conv_lhs => rw [← Finset.insert_erase h0]
  exact Finset.sort_insert Nat.bitsGe (fun b _ ↦ Nat.bitsGe_zero_left b) (Finset.notMem_erase 0 S)

/-- Because `0` is greatest under `Nat.bitsLt`, if `0 ∈ S` then `reverseBitsWord S` begins with
`0`. -/
theorem zero_singleton_prefix_reverseBitsWord {S : Finset ℕ} (h0 : 0 ∈ S) :
    [0] <+: reverseBitsWord S :=
  ⟨reverseBitsWord (S.erase 0), (reverseBitsWord_eq_zero_cons_erase h0).symm⟩

end Finset

end Papers.arxiv_2609_12780

end
