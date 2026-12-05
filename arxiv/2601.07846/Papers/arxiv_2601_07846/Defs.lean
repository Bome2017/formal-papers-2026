module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John TM Campbell, "Patterned Numbers: A
   Novel Number Classification with Structural and Quantum Algebraic Perspectives",
   arXiv:2601.07846 (v1), https://arxiv.org/abs/2601.07846. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.Divisors

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Patterned Numbers: Definitions, Criteria, and Sequence Structure

This module formalizes the foundational definitions and structural arithmetic criteria for base-10
patterned numbers from Sections 2–4 and 8.1.1 of Campbell (2026), *Patterned Numbers: A Novel
Number Classification with Structural and Quantum Algebraic Perspectives* (`arXiv:2601.07846v1`).

## Main declarations

* `Papers.arxiv_2601_07846.IsPatterned`: positive integer having a divisor in `{1, ..., 9}`
  appearing among its decimal digits.
* `Papers.arxiv_2601_07846.isPatterned_iff_inter_nonempty`: generation criterion
  $D(n) \cap \Delta(n) \cap \{1, \dots, 9\} \neq \varnothing$.
* `Papers.arxiv_2601_07846.isPatterned_twoDigit_summary_iff`: two-digit criterion
  `IsPatterned (10 * a + b) ↔ a ∣ b ∨ b ∣ 10 * a + b` for `1 ≤ a ≤ 9` and `b ≤ 9`.
* `Papers.arxiv_2601_07846.patternedCount`, `Papers.arxiv_2601_07846.patternedDensity`:
  counting function $P(N)$ and density $P(N) / N$.
* `Papers.arxiv_2601_07846.infinite_isPatterned`, `Papers.arxiv_2601_07846.patternedSeq`:
  infinitude and strictly increasing enumeration of patterned numbers.
* `Papers.arxiv_2601_07846.Turn`, `Papers.arxiv_2601_07846.turnOp`: left/right turn operator
  $\tau(n)$ determined by the parity of $|D(n) \cap \Delta(n)|$.

## Source correspondence

* `main.tex:35-46` (Section 2, Definition): `IsPatterned`, `isPatterned_def`, `isPatterned_iff`.
* `main.tex:47-56` (Section 3, Generation Criterion): `isPatterned_iff_inter_nonempty`,
  `isPatterned_iff_divisors_inter_digits_nonempty`.
* `main.tex:62-114, 136-144` (Section 4, Steps 1–3, 5): `isPatterned_iff_exists_digit_dvd`,
  `isPatterned_of_le_nine`, `isPatterned_of_one_mem_digits`, `isPatterned_of_Icc_10_19`,
  `isPatterned_of_mod_ten_eq_one`, `isPatterned_twoDigit_iff`, `ten_mul_add_modEq`,
  `dvd_ten_mul_add_iff`, `dvd_ten_mul_of_dvd_add`, `dvd_ten_mul_add_of_dvd`,
  `isPatterned_twoDigit_summary_iff`.
* `main.tex:146-154` (Section 5, Frequency and Density): `patternedCount`, `patternedDensity`.
* `main.tex:232-256` (Section 8.1.1, Turn Operators): `patternedSeq`, `turnMatchFinset`,
  `Turn`, `turnOp`.

-/

@[expose] public section

namespace Papers.arxiv_2601_07846

open Finset

/-- A positive integer `n` is *patterned* (base 10) if there exists a divisor `d ∈ {1, ..., 9}`
of `n` that appears in the decimal digits `Nat.digits 10 n`. -/
def IsPatterned (n : ℕ) : Prop :=
  0 < n ∧ ∃ d ∈ Finset.Icc 1 9, d ∣ n ∧ d ∈ Nat.digits 10 n

/-- Definitional unfolding of `IsPatterned`. -/
theorem isPatterned_def (n : ℕ) :
    IsPatterned n = (0 < n ∧ ∃ d ∈ Finset.Icc 1 9, d ∣ n ∧ d ∈ Nat.digits 10 n) := rfl

/-- Equational characterization of `IsPatterned`. -/
@[grind =]
theorem isPatterned_iff {n : ℕ} :
    IsPatterned n ↔ 0 < n ∧ ∃ d ∈ Finset.Icc 1 9, d ∣ n ∧ d ∈ Nat.digits 10 n := Iff.rfl

/-- Fast boolean decision procedure for `IsPatterned`. -/
def isPatternedBool (n : ℕ) : Bool :=
  decide (0 < n) && (Nat.digits 10 n).any (fun d ↦ decide (1 ≤ d) && decide (d ≤ 9) &&
    decide (n % d = 0))

/-- Equivalence between `isPatternedBool n = true` and `IsPatterned n`. -/
@[simp]
theorem isPatternedBool_eq_true_iff {n : ℕ} : isPatternedBool n = true ↔ IsPatterned n := by
  simp only [isPatternedBool, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Nat.dvd_iff_mod_eq_zero, isPatterned_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨hn, d, hd_mem, ⟨⟨hd1, hd9⟩, hdvd⟩⟩
    exact ⟨hn, d, ⟨hd1, hd9⟩, hdvd, hd_mem⟩
  · rintro ⟨hn, d, ⟨hd1, hd9⟩, hdvd, hd_mem⟩
    exact ⟨hn, d, hd_mem, ⟨⟨hd1, hd9⟩, hdvd⟩⟩

/-- Decidability instance for `IsPatterned` backed by `isPatternedBool`. -/
instance instDecidablePredIsPatterned : DecidablePred IsPatterned :=
  fun n ↦ decidable_of_bool (isPatternedBool n) isPatternedBool_eq_true_iff

/-- Zero is not patterned. -/
@[simp]
theorem not_isPatterned_zero : ¬ IsPatterned 0 := by
  simp [isPatterned_iff]

/-- Every patterned number is strictly positive. -/
theorem pos_of_isPatterned {n : ℕ} (hn : IsPatterned n) : 0 < n :=
  hn.1

/-- Every patterned number is nonzero. -/
theorem ne_zero_of_isPatterned {n : ℕ} (hn : IsPatterned n) : n ≠ 0 :=
  hn.1.ne'

/-- Generation criterion: `n` is patterned iff $D(n) \cap \Delta(n) \cap \{1, \dots, 9\}$
is nonempty, where $D(n) = n.\mathrm{divisors}$ and $\Delta(n)$ is the set of base-10 digits. -/
theorem isPatterned_iff_inter_nonempty {n : ℕ} :
    IsPatterned n ↔
      (n.divisors ∩ (Nat.digits 10 n).toFinset ∩ Finset.Icc 1 9).Nonempty := by
  constructor
  · rintro ⟨hn, d, hd_icc, hdvd, hdig⟩
    refine ⟨d, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ?_, hd_icc⟩⟩
    exact ⟨Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩, List.mem_toFinset.mpr hdig⟩
  · rintro ⟨d, hd⟩
    rw [Finset.mem_inter, Finset.mem_inter] at hd
    rcases hd with ⟨⟨hdiv, hdig⟩, hd_icc⟩
    obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hdiv
    exact ⟨Nat.pos_of_ne_zero hn0, d, hd_icc, hdvd, List.mem_toFinset.mp hdig⟩

/-- Simplified generation criterion: $D(n) \cap \Delta(n)$ is nonempty iff `n` is patterned,
because every positive divisor is at least `1` and every decimal digit is at most `9`. -/
theorem isPatterned_iff_divisors_inter_digits_nonempty {n : ℕ} :
    IsPatterned n ↔ (n.divisors ∩ (Nat.digits 10 n).toFinset).Nonempty := by
  rw [isPatterned_iff_inter_nonempty]
  constructor
  · rintro ⟨d, hd⟩
    rw [Finset.mem_inter] at hd
    exact ⟨d, hd.1⟩
  · rintro ⟨d, hd⟩
    rw [Finset.mem_inter] at hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd.1
    have hd9 : d ≤ 9 := Nat.lt_succ_iff.mp <|
      Nat.digits_lt_base (by decide) (List.mem_toFinset.mp hd.2)
    exact ⟨d, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr hd, Finset.mem_Icc.mpr ⟨hd1, hd9⟩⟩⟩

/-- Digit-divisibility criterion: a positive integer `n` is patterned iff some decimal digit of
`n` divides `n` (since `0` cannot divide a positive integer). -/
theorem isPatterned_iff_exists_digit_dvd {n : ℕ} (hn : 0 < n) :
    IsPatterned n ↔ ∃ d ∈ Nat.digits 10 n, d ∣ n := by
  constructor
  · rintro ⟨-, d, -, hdvd, hdig⟩
    exact ⟨d, hdig, hdvd⟩
  · rintro ⟨d, hdig, hdvd⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hn.ne' (zero_dvd_iff.mp hdvd)
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hd9 : d ≤ 9 := Nat.lt_succ_iff.mp <| Nat.digits_lt_base (by decide) hdig
    exact ⟨hn, d, Finset.mem_Icc.mpr ⟨hd1, hd9⟩, hdvd, hdig⟩

/-- Every single-digit positive integer `1 ≤ n ≤ 9` is patterned. -/
theorem isPatterned_of_le_nine {n : ℕ} (h1 : 1 ≤ n) (h9 : n ≤ 9) : IsPatterned n := by
  refine ⟨h1, n, Finset.mem_Icc.mpr ⟨h1, h9⟩, dvd_refl n, ?_⟩
  rw [Nat.digits_of_lt 10 n (by omega) (by omega)]
  simp

/-- Any positive integer containing the digit `1` in base 10 is patterned. -/
theorem isPatterned_of_one_mem_digits {n : ℕ} (hn : 0 < n) (h1 : 1 ∈ Nat.digits 10 n) :
    IsPatterned n :=
  ⟨hn, 1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, one_dvd n, h1⟩

/-- Every integer in `10..19` is patterned (since its tens digit is `1`). -/
theorem isPatterned_of_Icc_10_19 {n : ℕ} (h10 : 10 ≤ n) (h19 : n ≤ 19) : IsPatterned n := by
  refine isPatterned_of_one_mem_digits (by omega) ?_
  have hlt : n % 10 < 10 := Nat.mod_lt n (by decide)
  have hdiv : n / 10 = 1 := by omega
  have hsplit : n = n % 10 + 10 * (n / 10) := (Nat.mod_add_div n 10).symm
  rw [hsplit, Nat.digits_add 10 (by decide) (n % 10) (n / 10) hlt (Or.inr (by omega)), hdiv,
    Nat.digits_of_lt 10 1 (by decide) (by decide)]
  simp

/-- Every positive integer ending in decimal digit `1` is patterned. -/
theorem isPatterned_of_mod_ten_eq_one {n : ℕ} (hmod : n % 10 = 1) : IsPatterned n := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hmod
  refine isPatterned_of_one_mem_digits hn ?_
  rw [Nat.digits_def' (by decide) hn, hmod]
  simp

/-- The decimal digits of a two-digit number `10 * a + b` with `1 ≤ a ≤ 9` and `b ≤ 9`. -/
theorem digits_ten_mul_add {a b : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hb : b ≤ 9) :
    Nat.digits 10 (10 * a + b) = [b, a] := by
  have hsum : 10 * a + b = b + 10 * a := add_comm _ _
  rw [hsum, Nat.digits_add 10 (by decide) b a (by omega) (Or.inr (by omega)),
    Nat.digits_of_lt 10 a (by omega) (by omega)]

/-- A two-digit number `10 * a + b` (`1 ≤ a ≤ 9`, `b ≤ 9`) is patterned iff
`a ∣ (10 * a + b)` or `b ∣ (10 * a + b)`. -/
theorem isPatterned_twoDigit_iff {a b : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hb : b ≤ 9) :
    IsPatterned (10 * a + b) ↔ a ∣ (10 * a + b) ∨ b ∣ (10 * a + b) := by
  rw [isPatterned_iff_exists_digit_dvd (by omega), digits_ten_mul_add ha1 ha9 hb]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  exact or_comm

/-- Congruence `10 * a + b ≡ b [MOD a]`. -/
theorem ten_mul_add_modEq (a b : ℕ) : 10 * a + b ≡ b [MOD a] := by
  rw [Nat.ModEq, Nat.mul_add_mod_self_right]

/-- Tens-digit divisibility equivalence: `a ∣ (10 * a + b) ↔ a ∣ b`. -/
theorem dvd_ten_mul_add_iff (a b : ℕ) : a ∣ (10 * a + b) ↔ a ∣ b :=
  Nat.dvd_add_right (dvd_mul_left a 10)

/-- Necessary condition for units-digit divisibility: if `b ∣ (10 * a + b)` then `b ∣ 10 * a`. -/
theorem dvd_ten_mul_of_dvd_add {a b : ℕ} (hdvd : b ∣ (10 * a + b)) : b ∣ 10 * a :=
  (Nat.dvd_add_left (dvd_refl b)).mp hdvd

/-- Sufficient condition for units-digit divisibility: if `b ∣ a`, then `b ∣ 10 * a + b`. -/
theorem dvd_ten_mul_add_of_dvd {a b : ℕ} (hdvd : b ∣ a) : b ∣ 10 * a + b :=
  dvd_add (hdvd.mul_left 10) (dvd_refl b)

/-- Two-digit summary criterion: for any two-digit number `10 * a + b` (`1 ≤ a ≤ 9`, `b ≤ 9`),
`IsPatterned (10 * a + b) ↔ a ∣ b ∨ b ∣ (10 * a + b)`. -/
theorem isPatterned_twoDigit_summary_iff {a b : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hb : b ≤ 9) :
    IsPatterned (10 * a + b) ↔ a ∣ b ∨ b ∣ 10 * a + b := by
  rw [isPatterned_twoDigit_iff ha1 ha9 hb, dvd_ten_mul_add_iff]

/-- Counting function $P(N)$: number of patterned integers in `{1, ..., N}`. -/
def patternedCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter IsPatterned).card

/-- Definitional unfolding of `patternedCount`. -/
theorem patternedCount_def (N : ℕ) :
    patternedCount N = ((Finset.Icc 1 N).filter IsPatterned).card := rfl

/-- Evaluative rewrite for `patternedCount`. -/
theorem patternedCount_eq_card (N : ℕ) :
    patternedCount N = ((Finset.Icc 1 N).filter IsPatterned).card := rfl

/-- `patternedCount 0 = 0`. -/
@[simp]
theorem patternedCount_zero : patternedCount 0 = 0 := by
  simp [patternedCount]

/-- `patternedCount` is monotone in `N`. -/
theorem monotone_patternedCount : Monotone patternedCount := by
  intro m n hmn
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn))

/-- `patternedCount N ≤ N` for all `N`. -/
theorem patternedCount_le (N : ℕ) : patternedCount N ≤ N := by
  calc
    patternedCount N ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp

/-- Empirical density $P(N) / N$ of patterned integers up to `N` (guarded by `N > 0` in theorems).
-/
noncomputable def patternedDensity (N : ℕ) : ℝ :=
  (patternedCount N : ℝ) / (N : ℝ)

/-- Definitional unfolding of `patternedDensity`. -/
theorem patternedDensity_def (N : ℕ) :
    patternedDensity N = (patternedCount N : ℝ) / (N : ℝ) := rfl

/-- For `0 < N`, `0 < patternedDensity N` and `patternedDensity N ≤ 1`. -/
theorem patternedDensity_bounds {N : ℕ} (hN : 0 < N) :
    0 < patternedDensity N ∧ patternedDensity N ≤ 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : IsPatterned 1 := isPatterned_of_le_nine le_rfl (by decide)
  have hcount_pos : 0 < patternedCount N := Finset.card_pos.mpr
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, h1⟩⟩
  rw [patternedDensity_def]
  refine ⟨div_pos (Nat.cast_pos.mpr hcount_pos) hN_pos, (div_le_one hN_pos).mpr ?_⟩
  exact Nat.cast_le.mpr (patternedCount_le N)

/-- There are infinitely many patterned numbers (e.g., all `10 * k + 1`). -/
theorem infinite_isPatterned : {n : ℕ | IsPatterned n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 10 * k + 1) ?_ ?_
  · intro a b hab
    dsimp only at hab
    omega
  · intro k
    exact isPatterned_of_mod_ten_eq_one (by omega)

/-- Zero-indexed ordered sequence of patterned numbers `patternedSeq 0 = 1`, `patternedSeq 1 = 2`,
and so on (corresponding to $p_{k+1}$ in 1-based notation). -/
noncomputable def patternedSeq (k : ℕ) : ℕ :=
  Nat.nth IsPatterned k

/-- Definitional unfolding of `patternedSeq`. -/
theorem patternedSeq_def (k : ℕ) : patternedSeq k = Nat.nth IsPatterned k := rfl

/-- Every term of `patternedSeq` is patterned. -/
@[simp]
theorem isPatterned_patternedSeq (k : ℕ) : IsPatterned (patternedSeq k) :=
  Nat.nth_mem_of_infinite infinite_isPatterned k

/-- `patternedSeq` is strictly monotone. -/
theorem patternedSeq_strictMono : StrictMono patternedSeq :=
  Nat.nth_strictMono infinite_isPatterned

/-- `patternedSeq` is injective. -/
theorem patternedSeq_injective : Function.Injective patternedSeq :=
  patternedSeq_strictMono.injective

/-- Every patterned number appears in the range of `patternedSeq`. -/
theorem mem_range_patternedSeq_iff {n : ℕ} : n ∈ Set.range patternedSeq ↔ IsPatterned n := by
  constructor
  · rintro ⟨k, rfl⟩
    exact isPatterned_patternedSeq k
  · intro hn
    exact ⟨Nat.count IsPatterned n, Nat.nth_count hn⟩

/-- Evaluation of `patternedSeq` on index `0`: `patternedSeq 0 = 1`. -/
theorem patternedSeq_zero : patternedSeq 0 = 1 := by
  rw [patternedSeq_def, Nat.nth_zero]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ ?_ ?_
  · exact ⟨1, isPatterned_of_le_nine le_rfl (by decide)⟩
  · intro n hn
    exact pos_of_isPatterned hn
  · intro y hy
    exact ⟨1, isPatterned_of_le_nine le_rfl (by decide), hy⟩

/-- Helper lemma: if `n = patternedSeq k` and `n < m` and `∀ x, n < x → x < m → ¬ IsPatterned x`
and `IsPatterned m`, then `patternedSeq (k + 1) = m`. -/
theorem patternedSeq_succ_of_gap {k m : ℕ} (hgt : patternedSeq k < m) (hm : IsPatterned m)
    (hgap : ∀ x, patternedSeq k < x → x < m → ¬ IsPatterned x) :
    patternedSeq (k + 1) = m := by
  have hk_lt : patternedSeq k < patternedSeq (k + 1) := patternedSeq_strictMono (Nat.lt_succ_self k)
  have hnext_mem : IsPatterned (patternedSeq (k + 1)) := isPatterned_patternedSeq (k + 1)
  have hle1 : patternedSeq (k + 1) ≤ m := by
    obtain ⟨j, hj⟩ := mem_range_patternedSeq_iff.mpr hm
    rw [← hj] at hgt ⊢
    have hkj : k < j := patternedSeq_strictMono.lt_iff_lt.mp hgt
    exact patternedSeq_strictMono.monotone (Nat.succ_le_of_lt hkj)
  by_contra hne
  have hlt1 : patternedSeq (k + 1) < m := lt_of_le_of_ne hle1 hne
  exact hgap (patternedSeq (k + 1)) hk_lt hlt1 hnext_mem

/-- All integers in `{1, ..., 22}` are patterned, so `patternedSeq k = k + 1` for `k ≤ 21`. -/
theorem patternedSeq_eq_add_one_of_le {k : ℕ} (hk : k ≤ 21) : patternedSeq k = k + 1 := by
  induction k with
  | zero => exact patternedSeq_zero
  | succ k ih =>
    have hk_eq : patternedSeq k = k + 1 := ih (Nat.le_of_succ_le hk)
    have hm : IsPatterned (k + 2) := by
      rcases (by omega : k + 2 ≤ 9 ∨ (10 ≤ k + 2 ∧ k + 2 ≤ 19) ∨
          k + 2 = 20 ∨ k + 2 = 21 ∨ k + 2 = 22) with h | ⟨h1, h2⟩ | h | h | h
      · exact isPatterned_of_le_nine (by omega) h
      · exact isPatterned_of_Icc_10_19 h1 h2
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
    refine patternedSeq_succ_of_gap ?_ hm ?_
    · rw [hk_eq]; omega
    · intro x hx1 hx2
      rw [hk_eq] at hx1
      omega

/-- Exact divisor--digit intersection finset $D(n) \cap \Delta(n)$ for a natural number `n`. -/
def turnMatchFinset (n : ℕ) : Finset ℕ :=
  n.divisors ∩ (Nat.digits 10 n).toFinset

/-- Definitional unfolding of `turnMatchFinset`. -/
theorem turnMatchFinset_def (n : ℕ) :
    turnMatchFinset n = n.divisors ∩ (Nat.digits 10 n).toFinset := rfl

/-- Membership in `turnMatchFinset n`. -/
@[simp, grind =]
theorem mem_turnMatchFinset {n d : ℕ} :
    d ∈ turnMatchFinset n ↔ d ∣ n ∧ n ≠ 0 ∧ d ∈ Nat.digits 10 n := by
  simp only [turnMatchFinset_def, Finset.mem_inter, Nat.mem_divisors, List.mem_toFinset,
    and_assoc]

/-- `IsPatterned n` holds iff `turnMatchFinset n` is nonempty. -/
theorem isPatterned_iff_turnMatchFinset_nonempty {n : ℕ} :
    IsPatterned n ↔ (turnMatchFinset n).Nonempty :=
  isPatterned_iff_divisors_inter_digits_nonempty

/-- Discrete turn direction (`L` = counter-clockwise $\pi/2$, `R` = clockwise $\pi/2$). -/
inductive Turn : Type
  | L : Turn
  | R : Turn
  deriving DecidableEq, Repr

/-- Turn operator $\tau(n)$: returns `Turn.L` if $|D(n) \cap \Delta(n)|$ is odd,
and `Turn.R` if $|D(n) \cap \Delta(n)|$ is even. -/
def turnOp (n : ℕ) : Turn :=
  if Odd (turnMatchFinset n).card then Turn.L else Turn.R

/-- Definitional unfolding of `turnOp`. -/
theorem turnOp_def (n : ℕ) :
    turnOp n = if Odd (turnMatchFinset n).card then Turn.L else Turn.R := rfl

/-- `turnOp n = Turn.L` iff `(turnMatchFinset n).card` is odd. -/
@[simp]
theorem turnOp_eq_L_iff {n : ℕ} : turnOp n = Turn.L ↔ Odd (turnMatchFinset n).card := by
  rw [turnOp_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- `turnOp n = Turn.R` iff `(turnMatchFinset n).card` is even. -/
@[simp]
theorem turnOp_eq_R_iff {n : ℕ} : turnOp n = Turn.R ↔ Even (turnMatchFinset n).card := by
  rw [turnOp_def, ← Nat.not_odd_iff_even]
  split_ifs with h
  · exact iff_of_false (by decide) (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Fast computable version of `turnMatchFinset n` avoiding `Ico 1 (n + 1)` enumeration by
filtering `(Nat.digits 10 n).dedup` directly. -/
def turnMatchList (n : ℕ) : List ℕ :=
  if n = 0 then []
  else (Nat.digits 10 n).dedup.filter (fun d ↦ decide (d ≠ 0) && decide (n % d = 0))

/-- `turnMatchList n` has no duplicates and the same elements as `turnMatchFinset n`. -/
theorem mem_turnMatchList_iff {n d : ℕ} : d ∈ turnMatchList n ↔ d ∈ turnMatchFinset n := by
  rw [turnMatchList]
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right (fun h ↦ hn h)]
    simp only [List.mem_filter, List.mem_dedup, Bool.and_eq_true, decide_eq_true_eq, ne_eq,
      mem_turnMatchFinset]
    constructor
    · rintro ⟨hdig, -, hmod⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hmod, hn, hdig⟩
    · rintro ⟨hdvd, -, hdig⟩
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact hn (zero_dvd_iff.mp hdvd)
      exact ⟨hdig, hd0, Nat.mod_eq_zero_of_dvd hdvd⟩

/-- `(turnMatchFinset n).card = (turnMatchList n).length`. -/
theorem card_turnMatchFinset_eq_length (n : ℕ) :
    (turnMatchFinset n).card = (turnMatchList n).length := by
  have hnd : (turnMatchList n).Nodup := by
    rw [turnMatchList]
    split_ifs
    · exact List.nodup_nil
    · exact (List.nodup_dedup _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext d
  simp [mem_turnMatchList_iff]

/-- Fast computable `Bool`-backed turn evaluator matching `turnOp n`. -/
def turnOpFast (n : ℕ) : Turn :=
  if (turnMatchList n).length % 2 = 1 then Turn.L else Turn.R

/-- `turnOp n = turnOpFast n`. -/
theorem turnOp_eq_turnOpFast (n : ℕ) : turnOp n = turnOpFast n := by
  simp only [turnOp_def, turnOpFast, card_turnMatchFinset_eq_length, Nat.odd_iff]

end Papers.arxiv_2601_07846
