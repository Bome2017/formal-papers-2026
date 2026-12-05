module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Brik's sequence: a strange
recursion", arXiv:2605.07542 (v1), https://arxiv.org/abs/2605.07542. Original paper copyright (c)
2026 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2605_07542/README.md.
-/

public import Papers.arxiv_2605_07542.Defs

/-!
# Density of `1`'s in Brik's Sequence

This module formalizes Section 3 ("Density of $1$'s in $\mathbf{b}$") of Jeffrey Shallit,
*Brik's sequence: a strange recursion* (`arXiv:2605.07542v1`), proving that the limiting frequency
of `1`'s in Brik's infinite binary word `InfiniteWord.brikWord` exists and equals
`2 - 2 * ∑' k : ℕ, ((brikWord k : ℕ) : ℝ) / 2 ^ (k + 1)`, together with a rigorous `10⁻¹⁴`
numerical enclosure of this density.

Writing `a(n)` (`InfiniteWord.brikOnesCount`) for the number of `1`'s in the length-`n` prefix of
`brikWord` and `s(n) = a(ℓₙ)` (`InfiniteWord.brikBlockOnes`) for the number of `1`'s in
`brikBlock n`, the rule `Bₙ₊₁ = Bₙ ++ (Bₙ).drop n` yields `s(n + 1) = 2 * s(n) - a(n)` for `n ≥ 1`,
hence `s(n) / 2 ^ (n - 1) = 2 - ∑ j ∈ Ico 1 n, a(j) / 2 ^ j`. Summing by parts identifies
`∑' j, a(j) / 2 ^ j` with `2 * β` (`β = ∑' k, bₖ / 2 ^ (k + 1)`, `InfiniteWord.brikDyadicReal`), so
`s(n) / 2 ^ (n - 1)` and `s(n) / ℓₙ` converge to `α = 2 - 2 * β` (`InfiniteWord.brikDensity`). For
arbitrary `N`, the discrepancy `E(N) = a(N) - α * N` (`InfiniteWord.brikDiscrepancy`) satisfies
`E(ℓₙ) = O(n)` and `E(ℓₙ + t) = E(ℓₙ) + E(n + t) - E(n)` (`0 ≤ t ≤ ℓₙ - n`), forcing
`limsup_{N → ∞} |E(N)| / N = 0`, `E(N) / N → 0`, and `a(N) / N → α`.

## Main declarations

- `InfiniteWord.brikOnesCount`, `InfiniteWord.brikOnesCount_eq_sum`,
  `InfiniteWord.brikOnesCount_eq_wordOccurrenceCount`, `InfiniteWord.brikOnesCount_le`:
  prefix `1`-counts `a(n)` on `List.infPrefix brikWord n`, coordinate-sum formula, identification
  with `wordOccurrenceCount [1]`, monotonicity, and upper bound `a(n) ≤ n`.
- `InfiniteWord.brikBlockOnes`, `InfiniteWord.brikBlockOnes_eq_count_brikBlock`,
  `InfiniteWord.brikBlockOnes_succ_add`, `InfiniteWord.brikBlockOnes_succ`,
  `InfiniteWord.brikBlockOnes_div_two_pow`:
  block `1`-counts `s(n) = a(ℓₙ)`, recurrence `s(n + 1) = 2 * s(n) - a(n)`, and dyadic telescoping
  identity `s(n) / 2 ^ (n - 1) = 2 - ∑ j ∈ Finset.Ico 1 n, a(j) / 2 ^ j`.
- `InfiniteWord.summable_brikWord_div_two_pow`, `InfiniteWord.summable_brikOnesCount_div_two_pow`,
  `InfiniteWord.brikDyadicReal`, `InfiniteWord.tsum_subtype_one_le_brikWord`,
  `InfiniteWord.brikDensity`, `InfiniteWord.tsum_brikOnesCount_div_two_pow`,
  `InfiniteWord.brikDensity_eq_two_sub_tsum_brikOnesCount`,
  `InfiniteWord.tendsto_brikBlockOnes_div_two_pow`,
  `InfiniteWord.tendsto_brikBlockOnes_div_brikLen`:
  dyadic series `β`, density `α = 2 - 2 * β`, `∑' j, a(j) / 2 ^ j = 2 * β`, and block-prefix limits.
- `InfiniteWord.brikDiscrepancy`, `InfiniteWord.abs_brikDiscrepancy_brikLen_le`,
  `InfiniteWord.exists_eq_brikLen_add`, `InfiniteWord.brikOnesCount_brikLen_add`,
  `InfiniteWord.brikDiscrepancy_brikLen_add`, `InfiniteWord.limsup_abs_brikDiscrepancy_div_atTop`,
  `InfiniteWord.tendsto_brikDiscrepancy_div_atTop`, `InfiniteWord.tendsto_brikOnesCount_div`,
  `InfiniteWord.tendsto_brikOnesCount_div_eq_two_sub`,
  `InfiniteWord.tendsto_wordFrequency_one_brikWord`, `InfiniteWord.abs_brikDensity_sub_approx_lt`:
  discrepancy recursion, `E(N) / N → 0`, limiting `1`-density of `brikWord`, and `10⁻¹⁴` enclosure.

## Source correspondence

Corresponds to `brik.tex` (`arXiv:2605.07542v1`), Section 3
(`lines 271–387`):
- Prefix/block `1`-counts `a(n)`, `s(n)` and recurrence (`lines 273–291`):
  `InfiniteWord.brikOnesCount`, `InfiniteWord.brikBlockOnes`, `InfiniteWord.brikBlockOnes_succ_add`,
  `InfiniteWord.brikBlockOnes_succ`.
- Equation (1) (`\label{sn}`, `lines 292–295`): `InfiniteWord.brikBlockOnes_div_two_pow`.
- Definition of `β`, `α`, block limits, and Equation (2) (`\label{alphabeta}`, `lines 297–321`):
  `InfiniteWord.brikDyadicReal`, `InfiniteWord.tsum_subtype_one_le_brikWord`,
  `InfiniteWord.brikDensity`, `InfiniteWord.tsum_brikOnesCount_div_two_pow`,
  `InfiniteWord.brikDensity_eq_two_sub_tsum_brikOnesCount`,
  `InfiniteWord.tendsto_brikBlockOnes_div_two_pow`,
  `InfiniteWord.tendsto_brikBlockOnes_div_brikLen`.
- Discrepancy `E(N)`, Equation (3) (`\label{ee}`), Equation (4) (`\label{ineq}`), and `E(N) / N → 0`
  (`lines 323–382`): `InfiniteWord.brikDiscrepancy`, `InfiniteWord.abs_brikDiscrepancy_brikLen_le`,
  `InfiniteWord.exists_eq_brikLen_add`, `InfiniteWord.brikOnesCount_brikLen_add`,
  `InfiniteWord.brikDiscrepancy_brikLen_add`, `InfiniteWord.limsup_abs_brikDiscrepancy_div_atTop`,
  `InfiniteWord.tendsto_brikDiscrepancy_div_atTop`.
- Theorem 10 (`lines 277–280`): `InfiniteWord.tendsto_brikOnesCount_div`,
  `InfiniteWord.tendsto_brikOnesCount_div_eq_two_sub`,
  `InfiniteWord.tendsto_wordFrequency_one_brikWord`.
- Remark 11 (`lines 384–386`, `α ≈ 0.64505878493452`):
  `InfiniteWord.abs_brikDensity_sub_approx_lt`.

-/

@[expose] public section

namespace Papers.arxiv_2605_07542

open InfiniteWord

/-! ### 1. Prefix `1`-Counts `a(n)` and Block `1`-Counts `s(n)` -/

section Counts

private lemma fin2_eq_zero_or_one (d : Fin 2) : d = 0 ∨ d = 1 := by omega
private lemma count_one_singleton_fin2 (d : Fin 2) : ([d]).count 1 = d.val := by
  rcases fin2_eq_zero_or_one d with rfl | rfl <;> rfl
private lemma wordOccurrenceCount_singleton_append {α : Type*} [DecidableEq α]
    (a : α) (w₀ w₁ : List α) :
    wordOccurrenceCount [a] (w₀ ++ w₁) =
      wordOccurrenceCount [a] w₀ + wordOccurrenceCount [a] w₁ :=
  le_antisymm (by simpa using wordOccurrenceCount_append_le [a] w₀ w₁)
    (wordOccurrenceCount_append_ge [a] w₀ w₁)
private lemma count_one_eq_wordOccurrenceCount (w : List (Fin 2)) :
    w.count 1 = wordOccurrenceCount [1] w := by
  induction w with
  | nil => simp
  | cons d ws ih =>
    have hcons : d :: ws = [d] ++ ws := rfl
    rw [hcons, List.count_append, wordOccurrenceCount_singleton_append, ih]
    refine congrArg (· + wordOccurrenceCount [1] ws) ?_
    rcases fin2_eq_zero_or_one d with rfl | rfl <;> (rw [wordOccurrenceCount_def]; decide)

/-- The number `a(n)` of `1`'s appearing in the length-`n` prefix `List.infPrefix brikWord n`
of Brik's infinite binary word `brikWord`. -/
def brikOnesCount (n : ℕ) : ℕ := (List.infPrefix brikWord n).count 1
theorem brikOnesCount_def (n : ℕ) : brikOnesCount n = (List.infPrefix brikWord n).count 1 := rfl
@[simp, grind =] theorem brikOnesCount_zero : brikOnesCount 0 = 0 := by simp [brikOnesCount_def]

/-- Step relation `a(n + 1) = a(n) + bₙ` for the prefix `1`-counts of `brikWord`. -/
theorem brikOnesCount_succ (n : ℕ) :
    brikOnesCount (n + 1) = brikOnesCount n + (brikWord n).val := by
  rw [brikOnesCount_def, List.infPrefix_succ, List.count_append, ← brikOnesCount_def,
    count_one_singleton_fin2]

/-- Coordinate-sum representation `a(n) = ∑ k ∈ Finset.range n, (brikWord k).val`. -/
theorem brikOnesCount_eq_sum (n : ℕ) :
    brikOnesCount n = ∑ k ∈ Finset.range n, (brikWord k).val := by
  induction n with
  | zero => simp
  | succ k ih => rw [brikOnesCount_succ, ih, Finset.sum_range_succ]

/-- Identification of `brikOnesCount n` with the factor occurrence count of `[1]` inside
`List.infPrefix brikWord n`. -/
theorem brikOnesCount_eq_wordOccurrenceCount (n : ℕ) :
    brikOnesCount n = wordOccurrenceCount [1] (List.infPrefix brikWord n) := by
  rw [brikOnesCount_def, count_one_eq_wordOccurrenceCount]

/-- The number of `1`'s in the length-`n` prefix of `brikWord` is at most `n`. -/
theorem brikOnesCount_le (n : ℕ) : brikOnesCount n ≤ n := by
  rw [brikOnesCount_def]; exact List.count_le_length.trans_eq (List.length_infPrefix brikWord n)

/-- `brikOnesCount` is monotone on `ℕ`. -/
theorem brikOnesCount_mono : Monotone brikOnesCount :=
  monotone_nat_of_le_succ fun n ↦ by rw [brikOnesCount_succ]; exact Nat.le_add_right _ _

/-- The number `s(n) = a(ℓₙ)` of `1`'s in the length-`brikLen n` prefix of `brikWord`. -/
def brikBlockOnes (n : ℕ) : ℕ := brikOnesCount (brikLen n)

theorem brikBlockOnes_def (n : ℕ) : brikBlockOnes n = brikOnesCount (brikLen n) := rfl
@[simp, grind =] theorem brikBlockOnes_zero : brikBlockOnes 0 = 0 := by simp [brikBlockOnes_def]

/-- For every `n ≥ 1`, `brikBlockOnes n` equals the number of `1`'s in `brikBlock n`. -/
theorem brikBlockOnes_eq_count_brikBlock {n : ℕ} (hn : 1 ≤ n) :
    brikBlockOnes n = (brikBlock n).count 1 := by
  rw [brikBlockOnes_def, brikOnesCount_def, infPrefix_brikWord_brikLen hn]

/-- Base value `s(1) = 2` (`B₁ = [1, 0, 1]` contains two `1`'s). -/
@[simp, grind =] theorem brikBlockOnes_one : brikBlockOnes 1 = 2 := by
  rw [brikBlockOnes_eq_count_brikBlock le_rfl, brikBlock_one]; rfl

/-- Decomposition `s(n) = a(n) + (brikSuffix n).count 1` for `n ≥ 1`. -/
theorem brikBlockOnes_eq_add_count_brikSuffix {n : ℕ} (hn : 1 ≤ n) :
    brikBlockOnes n = brikOnesCount n + (brikSuffix n).count 1 := by
  have htake : (brikBlock n).take n = List.infPrefix brikWord n := by
    rw [← infPrefix_brikWord_brikLen hn, List.infPrefix_take, Nat.min_eq_left (lt_brikLen hn).le]
  rw [brikBlockOnes_eq_count_brikBlock hn, ← List.take_append_drop n (brikBlock n),
    List.count_append, htake, ← brikOnesCount_def, ← brikSuffix_def]

/-- For every `n ≥ 1`, `brikOnesCount n ≤ brikBlockOnes n`. -/
theorem brikOnesCount_le_brikBlockOnes {n : ℕ} (hn : 1 ≤ n) :
    brikOnesCount n ≤ brikBlockOnes n := brikOnesCount_mono (lt_brikLen hn).le

/-- Guarded bound `brikOnesCount n ≤ 2 * brikBlockOnes n` for `n ≥ 1`. -/
theorem brikOnesCount_le_two_mul_brikBlockOnes {n : ℕ} (hn : 1 ≤ n) :
    brikOnesCount n ≤ 2 * brikBlockOnes n := by have h := brikOnesCount_le_brikBlockOnes hn; omega

/-- Additive form of the block `1`-count recurrence: `s(n + 1) + a(n) = 2 * s(n)` for `n ≥ 1`. -/
theorem brikBlockOnes_succ_add {n : ℕ} (hn : 1 ≤ n) :
    brikBlockOnes (n + 1) + brikOnesCount n = 2 * brikBlockOnes n := by
  rw [brikBlockOnes_eq_count_brikBlock (by omega), brikBlock_succ_of_one_le hn, List.count_append,
    ← brikBlockOnes_eq_count_brikBlock hn]
  have hdec := brikBlockOnes_eq_add_count_brikSuffix hn; omega

/-- Recurrence `s(n + 1) = 2 * s(n) - a(n)` for `n ≥ 1`. -/
@[simp] theorem brikBlockOnes_succ {n : ℕ} (hn : 1 ≤ n) :
    brikBlockOnes (n + 1) = 2 * brikBlockOnes n - brikOnesCount n := by
  have h := brikBlockOnes_succ_add hn; omega

/-- Scaled telescoping formula `s(n) / 2 ^ (n - 1) = 2 - ∑ j ∈ Finset.Ico 1 n, a(j) / 2 ^ j`
for every `n ≥ 1`. -/
theorem brikBlockOnes_div_two_pow {n : ℕ} (hn : 1 ≤ n) :
    (brikBlockOnes n : ℝ) / (2 : ℝ) ^ (n - 1) =
      2 - ∑ j ∈ Finset.Ico 1 n, (brikOnesCount j : ℝ) / (2 : ℝ) ^ j := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hrec :
        (brikBlockOnes (k + 1) : ℝ) = 2 * (brikBlockOnes k : ℝ) - (brikOnesCount k : ℝ) := by
      linarith [show (brikBlockOnes (k + 1) : ℝ) + (brikOnesCount k : ℝ) =
        2 * (brikBlockOnes k : ℝ) by exact_mod_cast brikBlockOnes_succ_add hk]
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    rw [Nat.add_sub_cancel, show (brikBlockOnes (k + 1) : ℝ) / (2 : ℝ) ^ k =
      (brikBlockOnes k : ℝ) / (2 : ℝ) ^ (k - 1) - (brikOnesCount k : ℝ) / (2 : ℝ) ^ k by
        rw [hrec, sub_div, hpow, mul_div_mul_left _ _ two_ne_zero],
      ih, Finset.sum_Ico_succ_top hk]; ring

end Counts

/-! ### 2. Dyadic Series `β`, Limiting Density `α`, and Block-Prefix Convergence -/

section SeriesAndDensity

private lemma brikWord_val_le_one (k : ℕ) : ((brikWord k : ℕ) : ℝ) ≤ 1 := by
  have hlt : (brikWord k : ℕ) < 2 := (brikWord k).isLt
  exact_mod_cast (by omega : (brikWord k : ℕ) ≤ 1)

private lemma sum_range_nat_div_two_pow (n m : ℕ) :
    (∑ k ∈ Finset.range m, ((k + n : ℕ) : ℝ) / (2 : ℝ) ^ (k + n)) =
      2 * ((n : ℝ) + 1) / (2 : ℝ) ^ n - 2 * (((m + n : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (m + n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (2 : ℝ) ^ (m + 1 + n) = 2 * (2 : ℝ) ^ (m + n) := by
      rw [show m + 1 + n = (m + n) + 1 by omega, pow_succ, mul_comm]
    push_cast; rw [hpow]
    have hne : (2 : ℝ) ^ (m + n) ≠ 0 := by positivity
    field_simp [hne]; ring
private lemma summable_nat_div_two_pow : Summable (fun j : ℕ ↦ (j : ℝ) / (2 : ℝ) ^ j) := by
  refine summable_of_sum_range_le (c := 2) (fun _ ↦ by positivity) fun m ↦ ?_
  have h := sum_range_nat_div_two_pow 0 m
  simp only [Nat.add_zero, Nat.cast_zero, zero_add, pow_zero, mul_one, div_one] at h
  linarith [show 0 ≤ 2 * ((m : ℝ) + 1) / (2 : ℝ) ^ m by positivity]
private lemma tsum_nat_add_div_two_pow_le (n : ℕ) :
    (∑' k : ℕ, ((k + n : ℕ) : ℝ) / (2 : ℝ) ^ (k + n)) ≤ 2 * ((n : ℝ) + 1) / (2 : ℝ) ^ n := by
  refine ((summable_nat_add_iff n).mpr summable_nat_div_two_pow).tsum_le_of_sum_range_le fun m ↦ ?_
  rw [sum_range_nat_div_two_pow n m]
  linarith [show 0 ≤ 2 * (((m + n : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (m + n) by positivity]
private lemma sum_range_one_div_two_pow_succ (n m : ℕ) :
    (∑ k ∈ Finset.range m, (1 : ℝ) / (2 : ℝ) ^ (k + n + 1)) =
      1 / (2 : ℝ) ^ n - 1 / (2 : ℝ) ^ (m + n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (2 : ℝ) ^ (m + 1 + n) = 2 * (2 : ℝ) ^ (m + n) := by
      rw [show m + 1 + n = (m + n) + 1 by omega, pow_succ, mul_comm]
    rw [hpow, show (2 : ℝ) ^ (m + n + 1) = 2 * (2 : ℝ) ^ (m + n) by rw [pow_succ, mul_comm]]
    have hne : (2 : ℝ) ^ (m + n) ≠ 0 := by positivity
    field_simp [hne]; ring
private lemma sum_range_brikWord_le_one (m : ℕ) :
    (∑ k ∈ Finset.range m, ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) ≤ 1 := by
  have hle : (∑ k ∈ Finset.range m, ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) ≤
      ∑ k ∈ Finset.range m, (1 : ℝ) / (2 : ℝ) ^ (k + 1) :=
    Finset.sum_le_sum fun k _ ↦
      div_le_div_of_nonneg_right (brikWord_val_le_one k) (by positivity)
  have hgeom := sum_range_one_div_two_pow_succ 0 m
  simp only [Nat.add_zero, pow_zero, div_one] at hgeom
  linarith [show 0 ≤ (1 : ℝ) / (2 : ℝ) ^ m by positivity]

/-- The dyadic series `∑ k, brikWord k / 2 ^ (k + 1)` is summable in `ℝ`. -/
theorem summable_brikWord_div_two_pow :
    Summable (fun k : ℕ ↦ ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) sum_range_brikWord_le_one

/-- The weighted prefix-count series `∑ j, brikOnesCount j / 2 ^ j` is summable in `ℝ`. -/
theorem summable_brikOnesCount_div_two_pow :
    Summable (fun j : ℕ ↦ (brikOnesCount j : ℝ) / (2 : ℝ) ^ j) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun j ↦ div_le_div_of_nonneg_right (by exact_mod_cast brikOnesCount_le j) (by positivity))
    summable_nat_div_two_pow

/-- The dyadic real number `β = ∑' k : ℕ, ((brikWord k : ℕ) : ℝ) / 2 ^ (k + 1)` whose binary
expansion after the binary point is `brikWord`. -/
noncomputable def brikDyadicReal : ℝ := ∑' k : ℕ, ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)
theorem brikDyadicReal_def :
    brikDyadicReal = ∑' k : ℕ, ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := rfl

private def natSuccEquivSubtypeOneLe : ℕ ≃ {i : ℕ // 1 ≤ i} where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun i := i.1 - 1
  left_inv k := Nat.add_sub_cancel k 1
  right_inv i := Subtype.ext (Nat.sub_add_cancel i.2)
private lemma subtype_term_comp_natSuccEquiv (k : ℕ) :
    ((brikWord ((natSuccEquivSubtypeOneLe k).1 - 1) : ℕ) : ℝ) *
        (2 : ℝ) ^ (-((natSuccEquivSubtypeOneLe k).1 : ℤ)) =
      ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
  change ((brikWord ((k + 1) - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) =
    ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)
  rw [Nat.add_sub_cancel, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- Summability of the `1`-indexed dyadic series `∑_{i ≥ 1} bᵢ 2⁻ⁱ` on `{i : ℕ // 1 ≤ i}`. -/
theorem summable_subtype_one_le_brikWord :
    Summable (fun i : {i : ℕ // 1 ≤ i} ↦
      ((brikWord (i.1 - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(i.1 : ℤ))) := by
  rw [← natSuccEquivSubtypeOneLe.summable_iff]
  exact summable_brikWord_div_two_pow.congr fun k ↦ (subtype_term_comp_natSuccEquiv k).symm

/-- Reindexing identity equating the `1`-indexed dyadic series `∑_{i ≥ 1} bᵢ 2⁻ⁱ` on
`{i : ℕ // 1 ≤ i}` with `brikDyadicReal`. -/
theorem tsum_subtype_one_le_brikWord :
    (∑' i : {i : ℕ // 1 ≤ i}, ((brikWord (i.1 - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(i.1 : ℤ))) =
      brikDyadicReal := by
  rw [← natSuccEquivSubtypeOneLe.tsum_eq, brikDyadicReal_def]
  exact tsum_congr subtype_term_comp_natSuccEquiv

/-- The limiting density `α = 2 - 2 * brikDyadicReal` of `1`'s in `brikWord`. -/
noncomputable def brikDensity : ℝ := 2 - 2 * brikDyadicReal
theorem brikDensity_def : brikDensity = 2 - 2 * brikDyadicReal := rfl
private lemma two_mul_sum_range_brikWord (N : ℕ) :
    2 * (∑ k ∈ Finset.range N, ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) =
      (∑ j ∈ Finset.range N, (brikOnesCount j : ℝ) / (2 : ℝ) ^ j) +
        2 * ((brikOnesCount N : ℝ) / (2 : ℝ) ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, brikOnesCount_succ]
    push_cast; rw [pow_succ]
    have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
    field_simp [hne]; ring

/-- Double-sum Fubini identity `∑' j : ℕ, brikOnesCount j / 2 ^ j = 2 * brikDyadicReal`. -/
theorem tsum_brikOnesCount_div_two_pow :
    (∑' j : ℕ, (brikOnesCount j : ℝ) / (2 : ℝ) ^ j) = 2 * brikDyadicReal := by
  have h1 : Filter.Tendsto
      (fun N : ℕ ↦ 2 * ∑ k ∈ Finset.range N, ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1))
      Filter.atTop (nhds (2 * brikDyadicReal)) := by
    rw [brikDyadicReal_def]
    exact tendsto_const_nhds.mul summable_brikWord_div_two_pow.hasSum.tendsto_sum_nat
  have h2 : Filter.Tendsto
      (fun N : ℕ ↦ (∑ j ∈ Finset.range N, (brikOnesCount j : ℝ) / (2 : ℝ) ^ j) +
        2 * ((brikOnesCount N : ℝ) / (2 : ℝ) ^ N))
      Filter.atTop (nhds (∑' j : ℕ, (brikOnesCount j : ℝ) / (2 : ℝ) ^ j)) := by
    have hzero : Filter.Tendsto (fun N : ℕ ↦ 2 * ((brikOnesCount N : ℝ) / (2 : ℝ) ^ N))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul summable_brikOnesCount_div_two_pow.tendsto_atTop_zero
    simpa using summable_brikOnesCount_div_two_pow.hasSum.tendsto_sum_nat.add hzero
  rw [funext fun N ↦ (two_mul_sum_range_brikWord N).symm] at h2
  exact tendsto_nhds_unique h2 h1

/-- Series representation `brikDensity = 2 - ∑' j : ℕ, brikOnesCount j / 2 ^ j`. -/
theorem brikDensity_eq_two_sub_tsum_brikOnesCount :
    brikDensity = 2 - ∑' j : ℕ, (brikOnesCount j : ℝ) / (2 : ℝ) ^ j := by
  rw [brikDensity_def, tsum_brikOnesCount_div_two_pow]

/-- `brikDyadicReal` is nonnegative. -/
theorem brikDyadicReal_nonneg : 0 ≤ brikDyadicReal := by
  rw [brikDyadicReal_def]; exact tsum_nonneg fun _ ↦ by positivity

/-- `brikDyadicReal` is at most `1`. -/
theorem brikDyadicReal_le_one : brikDyadicReal ≤ 1 := by
  rw [brikDyadicReal_def]
  exact summable_brikWord_div_two_pow.tsum_le_of_sum_range_le sum_range_brikWord_le_one

/-- Lower bound `1 / 2 ≤ brikDyadicReal` coming from `brikWord 0 = 1`. -/
theorem one_half_le_brikDyadicReal : (1 / 2 : ℝ) ≤ brikDyadicReal := by
  rw [brikDyadicReal_def, show (1 / 2 : ℝ) = ((brikWord 0 : ℕ) : ℝ) / (2 : ℝ) ^ (0 + 1) by
    rw [brikWord_zero]; norm_num]
  exact summable_brikWord_div_two_pow.le_tsum 0 fun _ _ ↦ by positivity

/-- `brikDensity` is nonnegative. -/
theorem brikDensity_nonneg : 0 ≤ brikDensity := by
  rw [brikDensity_def]; linarith [brikDyadicReal_le_one]

/-- `brikDensity` is at most `1`. -/
theorem brikDensity_le_one : brikDensity ≤ 1 := by
  rw [brikDensity_def]; linarith [one_half_le_brikDyadicReal]
private lemma sum_Ico_one_eq_sum_range_brikOnesCount {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Ico 1 n, (brikOnesCount j : ℝ) / (2 : ℝ) ^ j) =
      ∑ j ∈ Finset.range n, (brikOnesCount j : ℝ) / (2 : ℝ) ^ j := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, Finset.sum_range_succ, ih]

/-- The scaled block `1`-counts `s(n) / 2 ^ (n - 1)` converge to `brikDensity` as `n → ∞`. -/
theorem tendsto_brikBlockOnes_div_two_pow :
    Filter.Tendsto (fun n : ℕ ↦ (brikBlockOnes n : ℝ) / (2 : ℝ) ^ (n - 1))
      Filter.atTop (nhds brikDensity) := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ 2 - ∑ j ∈ Finset.range n, (brikOnesCount j : ℝ) / (2 : ℝ) ^ j)
      Filter.atTop (nhds brikDensity) := by
    rw [brikDensity_eq_two_sub_tsum_brikOnesCount]
    exact tendsto_const_nhds.sub summable_brikOnesCount_div_two_pow.hasSum.tendsto_sum_nat
  refine hlim.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with n hn
  rw [brikBlockOnes_div_two_pow hn, sum_Ico_one_eq_sum_range_brikOnesCount hn]
private lemma tendsto_add_one_div_two_pow_pred :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (2 : ℝ) ^ (n - 1)) Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun n : ℕ ↦ 4 * (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (summable_nat_div_two_pow.tendsto_atTop_zero.comp (Filter.tendsto_add_atTop_nat 1))
  refine hmul.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with n (hn : 1 ≤ n)
  have hpow : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega]
    rw [pow_add]; ring
  push_cast; rw [hpow]
  have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  field_simp [hne]

/-- Along the block lengths `brikLen n`, the `1`-density `s(n) / brikLen n` converges to
`brikDensity` as `n → ∞`. -/
theorem tendsto_brikBlockOnes_div_brikLen :
    Filter.Tendsto (fun n : ℕ ↦ (brikBlockOnes n : ℝ) / (brikLen n : ℝ))
      Filter.atTop (nhds brikDensity) := by
  have hden : Filter.Tendsto (fun n : ℕ ↦ (brikLen n : ℝ) / (2 : ℝ) ^ (n - 1))
      Filter.atTop (nhds 1) := by
    refine (show Filter.Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1) / (2 : ℝ) ^ (n - 1))
        Filter.atTop (nhds 1) by
      simpa using tendsto_const_nhds.add tendsto_add_one_div_two_pow_pred).congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 1] with n (hn : 1 ≤ n)
    rw [brikLen_eq hn]; push_cast
    have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [hne]; ring
  refine (show Filter.Tendsto (fun n : ℕ ↦ ((brikBlockOnes n : ℝ) / (2 : ℝ) ^ (n - 1)) *
      ((brikLen n : ℝ) / (2 : ℝ) ^ (n - 1))⁻¹) Filter.atTop (nhds brikDensity) by
    simpa using tendsto_brikBlockOnes_div_two_pow.mul (hden.inv₀ one_ne_zero)).congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with n _
  rw [← div_eq_mul_inv]; exact div_div_div_cancel_right₀ (by positivity) _ _

end SeriesAndDensity

/-! ### 3. Discrepancy `E(N)` and Convergence of Arbitrary Prefix Frequencies -/

section Discrepancy

/-- The prefix discrepancy `E(N) = brikOnesCount N - brikDensity * N` measuring the deviation of
the `1`-count on the length-`N` prefix from its linear main term. -/
noncomputable def brikDiscrepancy (N : ℕ) : ℝ := (brikOnesCount N : ℝ) - brikDensity * (N : ℝ)
theorem brikDiscrepancy_def (N : ℕ) :
    brikDiscrepancy N = (brikOnesCount N : ℝ) - brikDensity * (N : ℝ) := rfl
@[simp, grind =] theorem brikDiscrepancy_zero : brikDiscrepancy 0 = 0 := by
  simp [brikDiscrepancy_def]

/-- Uniform linear bound `|brikDiscrepancy N| ≤ N` for all `N : ℕ`. -/
theorem abs_brikDiscrepancy_le (N : ℕ) : |brikDiscrepancy N| ≤ (N : ℝ) := by
  rw [brikDiscrepancy_def, abs_le]
  have haN : (brikOnesCount N : ℝ) ≤ (N : ℝ) := by exact_mod_cast brikOnesCount_le N
  have hd0 : 0 ≤ brikDensity * (N : ℝ) := mul_nonneg brikDensity_nonneg (Nat.cast_nonneg N)
  have hdN : brikDensity * (N : ℝ) ≤ (N : ℝ) := by
    nlinarith [brikDensity_le_one, Nat.cast_nonneg (α := ℝ) N]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (brikOnesCount N)]

/-- Normalized discrepancy bound `|brikDiscrepancy N| / N ≤ 1` for all `N : ℕ`. -/
theorem abs_brikDiscrepancy_div_le_one (N : ℕ) : |brikDiscrepancy N| / (N : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (abs_brikDiscrepancy_le N)

/-- Sharp affine bound `|brikDiscrepancy (brikLen n)| ≤ n + 1` on the discrepancy at block lengths
for all `n : ℕ`. -/
theorem abs_brikDiscrepancy_brikLen_le_add_one (n : ℕ) :
    |brikDiscrepancy (brikLen n)| ≤ (n : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsplit := summable_brikOnesCount_div_two_pow.sum_add_tsum_nat_add n
    have hdiff : (brikBlockOnes n : ℝ) / (2 : ℝ) ^ (n - 1) - brikDensity =
        ∑' k : ℕ, (brikOnesCount (k + n) : ℝ) / (2 : ℝ) ^ (k + n) := by
      rw [brikBlockOnes_div_two_pow hn, sum_Ico_one_eq_sum_range_brikOnesCount hn,
        brikDensity_eq_two_sub_tsum_brikOnesCount, ← hsplit]; ring
    have htail_nonneg : 0 ≤ ∑' k : ℕ, (brikOnesCount (k + n) : ℝ) / (2 : ℝ) ^ (k + n) :=
      tsum_nonneg fun _ ↦ by positivity
    have htail_le : (∑' k : ℕ, (brikOnesCount (k + n) : ℝ) / (2 : ℝ) ^ (k + n)) ≤
        2 * ((n : ℝ) + 1) / (2 : ℝ) ^ n :=
      (((summable_nat_add_iff n).mpr summable_brikOnesCount_div_two_pow).tsum_le_tsum
          (fun k ↦ div_le_div_of_nonneg_right
            (by exact_mod_cast brikOnesCount_le (k + n)) (by positivity))
          ((summable_nat_add_iff n).mpr summable_nat_div_two_pow)).trans
        (tsum_nat_add_div_two_pow_le n)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have hpow_n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have hX_nonneg : 0 ≤ (brikBlockOnes n : ℝ) - brikDensity * (2 : ℝ) ^ (n - 1) := by
      have h0 := mul_nonneg (htail_nonneg.trans_eq hdiff.symm) hpow_pos.le
      rwa [sub_mul, div_mul_cancel₀ _ hpow_pos.ne'] at h0
    have hX_le : (brikBlockOnes n : ℝ) - brikDensity * (2 : ℝ) ^ (n - 1) ≤ (n : ℝ) + 1 := by
      have h1 := mul_le_mul_of_nonneg_right (hdiff.trans_le htail_le) hpow_pos.le
      rw [sub_mul, div_mul_cancel₀ _ hpow_pos.ne', hpow_n] at h1
      have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := hpow_pos.ne'
      linarith [show (2 * ((n : ℝ) + 1) / (2 * (2 : ℝ) ^ (n - 1))) * (2 : ℝ) ^ (n - 1) =
        (n : ℝ) + 1 by field_simp [hne]]
    have hY0 : 0 ≤ brikDensity * ((n : ℝ) + 1) := mul_nonneg brikDensity_nonneg (by positivity)
    have hY1 : brikDensity * ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      nlinarith [brikDensity_le_one, Nat.cast_nonneg (α := ℝ) n]
    rw [show brikDiscrepancy (brikLen n) =
      ((brikBlockOnes n : ℝ) - brikDensity * (2 : ℝ) ^ (n - 1)) - brikDensity * ((n : ℝ) + 1) by
        rw [brikDiscrepancy_def, ← brikBlockOnes_def, brikLen_eq hn]; push_cast; ring, abs_le]
    constructor <;> linarith

/-- Explicit `O(n)` bound `|brikDiscrepancy (brikLen n)| ≤ 2 * n` at block lengths `brikLen n`
for every `n ≥ 1`. -/
theorem abs_brikDiscrepancy_brikLen_le {n : ℕ} (hn : 1 ≤ n) :
    |brikDiscrepancy (brikLen n)| ≤ 2 * (n : ℝ) := by
  linarith [abs_brikDiscrepancy_brikLen_le_add_one n, (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))]

/-- Every integer `N ≥ 3` decomposes as `N = brikLen n + t` for some `n ≥ 1` and
`t < brikLen n - n`. -/
theorem exists_eq_brikLen_add {N : ℕ} (hN : 3 ≤ N) :
    ∃ n t : ℕ, 1 ≤ n ∧ t < brikLen n - n ∧ N = brikLen n + t := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨1, 0, le_rfl, by simp, by simp⟩
  | succ k _ ih =>
    rcases ih with ⟨n, t, hn, ht, rfl⟩
    by_cases ht1 : t + 1 < brikLen n - n
    · exact ⟨n, t + 1, hn, ht1, Nat.add_assoc _ _ _⟩
    · have hteq : t + 1 = brikLen n - n := by omega
      refine ⟨n + 1, 0, by omega, by have := lt_brikLen (by omega : 1 ≤ n + 1); omega, ?_⟩
      rw [Nat.add_zero, brikLen_succ_eq_add_sub hn, ← hteq, ← Nat.add_assoc]

/-- Additive self-similarity of `brikOnesCount` across block `n` (`n ≥ 1`): for
`t ≤ brikLen n - n`, `a(ℓₙ + t) + a(n) = s(n) + a(n + t)`. -/
theorem brikOnesCount_brikLen_add_eq {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ brikLen n - n) :
    brikOnesCount (brikLen n + t) + brikOnesCount n =
      brikBlockOnes n + brikOnesCount (n + t) := by
  have hslice_eq : List.infSlice brikWord n t = infSlice brikWord n t :=
    (List.infSlice_eq_ofFn brikWord n t).trans (infSlice_def brikWord n t).symm
  have h1 : brikOnesCount (brikLen n + t) = brikBlockOnes n + (infSlice brikWord n t).count 1 := by
    rw [brikOnesCount_def, infPrefix_brikWord_brikLen_add hn ht, List.count_append,
      ← brikBlockOnes_eq_count_brikBlock hn]
  have h2 : brikOnesCount (n + t) = brikOnesCount n + (infSlice brikWord n t).count 1 := by
    rw [brikOnesCount_def (n + t), List.infPrefix_add, hslice_eq, List.count_append,
      ← brikOnesCount_def]
  omega

/-- Self-similarity of `brikOnesCount` across block `n` (`n ≥ 1`): for `t ≤ brikLen n - n`,
`a(ℓₙ + t) = s(n) + a(n + t) - a(n)`. -/
theorem brikOnesCount_brikLen_add {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ brikLen n - n) :
    brikOnesCount (brikLen n + t) =
      brikBlockOnes n + brikOnesCount (n + t) - brikOnesCount n := by
  have h := brikOnesCount_brikLen_add_eq hn ht; omega

/-- Discrepancy self-similarity `E(ℓₙ + t) = E(ℓₙ) + E(n + t) - E(n)` across block `n` (`n ≥ 1`)
for `t ≤ brikLen n - n`. -/
theorem brikDiscrepancy_brikLen_add {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ brikLen n - n) :
    brikDiscrepancy (brikLen n + t) =
      brikDiscrepancy (brikLen n) + brikDiscrepancy (n + t) - brikDiscrepancy n := by
  have hnat : (brikOnesCount (brikLen n + t) : ℝ) + (brikOnesCount n : ℝ) =
      (brikBlockOnes n : ℝ) + (brikOnesCount (n + t) : ℝ) := by
    exact_mod_cast brikOnesCount_brikLen_add_eq hn ht
  simp only [brikDiscrepancy_def, ← brikBlockOnes_def]; push_cast; linarith

/-- The normalized absolute discrepancy `|brikDiscrepancy N| / N` is bounded above along
`Filter.atTop`. -/
theorem isBoundedUnder_le_abs_brikDiscrepancy_div :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦ |brikDiscrepancy N| / (N : ℝ)) :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall abs_brikDiscrepancy_div_le_one)⟩

/-- The normalized absolute discrepancy `|brikDiscrepancy N| / N` is cobounded under `(· ≤ ·)`
along `Filter.atTop`. -/
theorem isCoboundedUnder_le_abs_brikDiscrepancy_div :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦ |brikDiscrepancy N| / (N : ℝ)) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall fun N ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg N))

private lemma ratio_brikLen_step_le {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ brikLen n - n) :
    ((n : ℝ) + (t : ℝ)) / ((brikLen n : ℝ) + (t : ℝ)) ≤
      1 / 2 + (n : ℝ) / (2 * (brikLen n : ℝ)) := by
  have hlt : n < brikLen n := lt_brikLen hn
  have hL_pos : (0 : ℝ) < (brikLen n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_L : (n : ℝ) < (brikLen n : ℝ) := by exact_mod_cast hlt
  have h2Ln_pos : (0 : ℝ) < 2 * (brikLen n : ℝ) - (n : ℝ) := by linarith
  have hle_t : (t : ℝ) ≤ (brikLen n : ℝ) - (n : ℝ) := by
    linarith [show (t : ℝ) + (n : ℝ) ≤ (brikLen n : ℝ) by
      exact_mod_cast (show t + n ≤ brikLen n by omega)]
  have hstep1 : ((n : ℝ) + (t : ℝ)) / ((brikLen n : ℝ) + (t : ℝ)) ≤
      (brikLen n : ℝ) / (2 * (brikLen n : ℝ) - (n : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) h2Ln_pos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hle_L.le) (sub_nonneg.mpr hle_t)]
  have hstep2 : (brikLen n : ℝ) / (2 * (brikLen n : ℝ) - (n : ℝ)) ≤
      ((brikLen n : ℝ) + (n : ℝ)) / (2 * (brikLen n : ℝ)) := by
    rw [div_le_div_iff₀ h2Ln_pos (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hle_L.le)]
  have hne : (brikLen n : ℝ) ≠ 0 := hL_pos.ne'
  exact hstep1.trans (hstep2.trans_eq (by field_simp [hne]))
private lemma abs_brikDiscrepancy_div_brikLen_add_le {n t : ℕ}
    (hn : 1 ≤ n) (ht : t ≤ brikLen n - n) :
    |brikDiscrepancy (brikLen n + t)| / ((brikLen n + t : ℕ) : ℝ) ≤
      (1 / 2) * (|brikDiscrepancy (n + t)| / ((n + t : ℕ) : ℝ)) +
        4 * ((n : ℝ) / (brikLen n : ℝ)) := by
  have hlt : n < brikLen n := lt_brikLen hn
  have hL_pos : (0 : ℝ) < (brikLen n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < ((brikLen n + t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_le_N : (brikLen n : ℝ) ≤ ((brikLen n + t : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right (brikLen n) t
  have htri : |brikDiscrepancy (brikLen n + t)| ≤
      |brikDiscrepancy (brikLen n)| + |brikDiscrepancy (n + t)| + |brikDiscrepancy n| := by
    rw [brikDiscrepancy_brikLen_add hn ht]
    linarith [abs_sub (brikDiscrepancy (brikLen n) + brikDiscrepancy (n + t)) (brikDiscrepancy n),
      abs_add_le (brikDiscrepancy (brikLen n)) (brikDiscrepancy (n + t))]
  have hdiv_tri : |brikDiscrepancy (brikLen n + t)| / ((brikLen n + t : ℕ) : ℝ) ≤
      |brikDiscrepancy (brikLen n)| / ((brikLen n + t : ℕ) : ℝ) +
        |brikDiscrepancy (n + t)| / ((brikLen n + t : ℕ) : ℝ) +
        |brikDiscrepancy n| / ((brikLen n + t : ℕ) : ℝ) := by
    simpa only [add_div] using div_le_div_of_nonneg_right htri hN_pos.le
  have hterm1 : |brikDiscrepancy (brikLen n)| / ((brikLen n + t : ℕ) : ℝ) ≤
      2 * ((n : ℝ) / (brikLen n : ℝ)) :=
    (div_le_div_of_nonneg_left (abs_nonneg _) hL_pos hL_le_N).trans
      ((div_le_div_of_nonneg_right (abs_brikDiscrepancy_brikLen_le hn) hL_pos.le).trans_eq
        (mul_div_assoc _ _ _))
  have hterm3 : |brikDiscrepancy n| / ((brikLen n + t : ℕ) : ℝ) ≤
      (n : ℝ) / (brikLen n : ℝ) :=
    (div_le_div_of_nonneg_left (abs_nonneg _) hL_pos hL_le_N).trans
      (div_le_div_of_nonneg_right (abs_brikDiscrepancy_le n) hL_pos.le)
  have hnt_ne : ((n + t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm2 : |brikDiscrepancy (n + t)| / ((brikLen n + t : ℕ) : ℝ) ≤
      (1 / 2) * (|brikDiscrepancy (n + t)| / ((n + t : ℕ) : ℝ)) +
        (1 / 2) * ((n : ℝ) / (brikLen n : ℝ)) := by
    have hrew : |brikDiscrepancy (n + t)| / ((brikLen n + t : ℕ) : ℝ) =
        (|brikDiscrepancy (n + t)| / ((n + t : ℕ) : ℝ)) *
          (((n : ℝ) + (t : ℝ)) / ((brikLen n : ℝ) + (t : ℝ))) := by
      push_cast; field_simp [hnt_ne, hN_pos.ne']
    have hf0 : 0 ≤ |brikDiscrepancy (n + t)| / ((n + t : ℕ) : ℝ) :=
      div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (ratio_brikLen_step_le hn ht) hf0
    have hhalf : (n : ℝ) / (2 * (brikLen n : ℝ)) = (1 / 2) * ((n : ℝ) / (brikLen n : ℝ)) := by
      ring
    rw [hrew]; nlinarith [abs_brikDiscrepancy_div_le_one (n + t),
      div_nonneg (Nat.cast_nonneg (α := ℝ) n) hL_pos.le]
  linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) n) hL_pos.le]
private lemma tendsto_nat_div_brikLen :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (brikLen n : ℝ)) Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ tendsto_add_one_div_two_pow_pred
  filter_upwards [Filter.Ici_mem_atTop 1] with n (hn : 1 ≤ n)
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 : (2 : ℝ) ^ (n - 1) ≤ (brikLen n : ℝ) := by
    rw [brikLen_eq hn]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h2)

/-- The upper limit `limsup_{N → ∞} |brikDiscrepancy N| / N` equals `0`. -/
theorem limsup_abs_brikDiscrepancy_div_atTop :
    Filter.limsup (fun N : ℕ ↦ |brikDiscrepancy N| / (N : ℝ)) Filter.atTop = 0 := by
  set f : ℕ → ℝ := fun N ↦ |brikDiscrepancy N| / (N : ℝ)
  set ρ : ℝ := Filter.limsup f Filter.atTop
  have hρ_nonneg : 0 ≤ ρ := by
    refine Filter.le_limsup_of_le isBoundedUnder_le_abs_brikDiscrepancy_div fun b hb ↦ ?_
    rcases Filter.eventually_atTop.mp hb with ⟨N, hN⟩
    exact (div_nonneg (abs_nonneg _) (Nat.cast_nonneg N)).trans (hN N le_rfl)
  have hρ_contract : ∀ δ : ℝ, 0 < δ → ρ ≤ ρ / 2 + (9 / 2) * δ := by
    intro δ hδ
    rcases Filter.eventually_atTop.mp (Filter.eventually_lt_add_pos_of_limsup_le
        isBoundedUnder_le_abs_brikDiscrepancy_div le_rfl hδ) with ⟨M₁, hM₁⟩
    rcases Filter.eventually_atTop.mp
        ((tendsto_order.mp tendsto_nat_div_brikLen).2 δ hδ) with ⟨M₂, hM₂⟩
    let n₀ : ℕ := max (max M₁ M₂) 1
    refine Filter.limsup_le_of_le isCoboundedUnder_le_abs_brikDiscrepancy_div ?_
    rw [Filter.eventually_atTop]
    refine ⟨max 3 (brikLen n₀), fun N hN ↦ ?_⟩
    obtain ⟨n, t, hn, ht, rfl⟩ := exists_eq_brikLen_add ((le_max_left 3 _).trans hN)
    have hlt_succ : brikLen n₀ < brikLen (n + 1) :=
      ((le_max_right 3 _).trans hN).trans_lt (by rw [brikLen_succ_eq_add_sub hn]; omega)
    have hn₀_le_n : n₀ ≤ n := by
      by_contra hlt_n
      have hmono := brikLen_mono_of_one_le (by omega : 1 ≤ n + 1) (by omega : n + 1 ≤ n₀)
      omega
    have hM₁_le : M₁ ≤ n + t :=
      ((le_max_left M₁ M₂).trans (le_max_left _ 1)).trans (hn₀_le_n.trans (Nat.le_add_right n t))
    have hM₂_le : M₂ ≤ n := ((le_max_right M₁ M₂).trans (le_max_left _ 1)).trans hn₀_le_n
    linarith [abs_brikDiscrepancy_div_brikLen_add_le hn ht.le, hM₁ (n + t) hM₁_le, hM₂ n hM₂_le]
  have hρ_le_zero : ρ ≤ 0 := by
    by_contra hpos; linarith [hρ_contract (ρ / 18) (by linarith)]
  exact le_antisymm hρ_le_zero hρ_nonneg

/-- Normalized discrepancy `brikDiscrepancy N / N` converges to `0` as `N → ∞`. -/
theorem tendsto_brikDiscrepancy_div_atTop :
    Filter.Tendsto (fun N : ℕ ↦ brikDiscrepancy N / (N : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ N : ℕ in Filter.atTop, |brikDiscrepancy N| / (N : ℝ) < ε := by
    simpa using Filter.eventually_lt_add_pos_of_limsup_le
      isBoundedUnder_le_abs_brikDiscrepancy_div limsup_abs_brikDiscrepancy_div_atTop.le hε
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  refine ⟨M, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast]; exact hM N hN

/-- The prefix `1`-density `brikOnesCount n / n` converges to `brikDensity` as `n → ∞`. -/
theorem tendsto_brikOnesCount_div :
    Filter.Tendsto (fun n : ℕ ↦ (brikOnesCount n : ℝ) / (n : ℝ))
      Filter.atTop (nhds brikDensity) := by
  have hadd : Filter.Tendsto (fun n : ℕ ↦ brikDensity + brikDiscrepancy n / (n : ℝ))
      Filter.atTop (nhds brikDensity) := by
    simpa using tendsto_const_nhds.add tendsto_brikDiscrepancy_div_atTop
  refine hadd.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with n (hn : 1 ≤ n)
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [brikDiscrepancy_def]; field_simp [hne]; ring

/-- The prefix `1`-density `brikOnesCount n / n` converges to
`2 - 2 * ∑' k : ℕ, ((brikWord k : ℕ) : ℝ) / 2 ^ (k + 1)` as `n → ∞`. -/
theorem tendsto_brikOnesCount_div_eq_two_sub :
    Filter.Tendsto (fun n : ℕ ↦ (brikOnesCount n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (2 - 2 * ∑' k : ℕ, ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1))) := by
  rw [← brikDyadicReal_def, ← brikDensity_def]; exact tendsto_brikOnesCount_div

/-- The empirical occurrence frequency `wordFrequency [1] (List.infPrefix brikWord n)` of `[1]`
in prefixes of `brikWord` converges to `brikDensity` as `n → ∞`. -/
theorem tendsto_wordFrequency_one_brikWord :
    Filter.Tendsto (fun n : ℕ ↦ wordFrequency [1] (List.infPrefix brikWord n))
      Filter.atTop (nhds brikDensity) := by
  simpa only [wordFrequency_def, ← brikOnesCount_eq_wordOccurrenceCount,
    List.length_infPrefix] using tendsto_brikOnesCount_div

end Discrepancy

/-! ### 4. Numerical Enclosure of `brikDensity` (`α ≈ 0.64505878493452`) -/

section NumericalEnclosure

private def brikBinVal (w : List (Fin 2)) : ℕ := w.foldl (fun acc d ↦ 2 * acc + d.val) 0
private lemma foldl_brikBin_init (w : List (Fin 2)) (a : ℕ) :
    w.foldl (fun acc d ↦ 2 * acc + d.val) a = a * 2 ^ w.length + brikBinVal w := by
  induction w generalizing a with
  | nil => simp [brikBinVal]
  | cons d ws ih =>
    simp only [brikBinVal, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih (2 * a + d.val), ih (2 * 0 + d.val)]; ring
private lemma brikBinVal_append (u v : List (Fin 2)) :
    brikBinVal (u ++ v) = brikBinVal u * 2 ^ v.length + brikBinVal v := by
  rw [brikBinVal, List.foldl_append, foldl_brikBin_init]; rfl
private lemma sum_range_brikWord_eq_brikBinVal (n : ℕ) :
    (∑ k ∈ Finset.range n, ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) =
      (brikBinVal (List.infPrefix brikWord n) : ℝ) / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [brikBinVal]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.infPrefix_succ, brikBinVal_append]
    have hsing : brikBinVal [brikWord n] = (brikWord n).val := by simp [brikBinVal]
    rw [hsing, List.length_singleton, pow_one, pow_succ]; push_cast
    have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hne]
private lemma brikLen_seven : brikLen 7 = 72 := by rw [brikLen_eq (by decide : 1 ≤ 7)]; norm_num
private lemma brikBinVal_brikBlock_seven :
    brikBinVal (brikBlock 7) = 3199264490141936999341 := by
  have hb5 : brikBinVal (brikBlock 5) = 2841517 := by rw [brikBlock_five]; norm_num [brikBinVal]
  have hc5 : brikBinVal (brikSuffix 5) = 89005 := by rw [brikSuffix_five]; norm_num [brikBinVal]
  have hd6 : brikBinVal ((brikBlock 5).drop 6) = 23469 := by
    rw [brikBlock_five]; norm_num [brikBinVal]
  have hlen_c5 : (brikSuffix 5).length = 17 := by
    rw [length_brikSuffix (by decide : 1 ≤ 5)]; norm_num
  have hlen_c6 : (brikSuffix 6).length = 33 := by
    rw [length_brikSuffix (by decide : 1 ≤ 6)]; norm_num
  have hb6 : brikBinVal (brikBlock 6) = 372443405229 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, brikBlock_succ_of_one_le (by decide : 1 ≤ 5),
      brikBinVal_append, hb5, hc5, hlen_c5]; norm_num
  have hc6 : brikBinVal (brikSuffix 6) = 3076217773 := by
    have hlen5 : 6 ≤ (brikBlock 5).length := by
      rw [length_brikBlock, brikLen_eq (by decide : 1 ≤ 5)]; norm_num
    rw [show brikSuffix 6 = (brikBlock 5).drop 6 ++ brikSuffix 5 by
        rw [brikSuffix_def, show (6 : ℕ) = 5 + 1 from rfl,
          brikBlock_succ_of_one_le (by decide : 1 ≤ 5), List.drop_append_of_le_length hlen5],
      brikBinVal_append, hd6, hc5, hlen_c5]; norm_num
  rw [show (7 : ℕ) = 6 + 1 from rfl, brikBlock_succ_of_one_le (by decide : 1 ≤ 6),
    brikBinVal_append, hb6, hc6, hlen_c6]; norm_num

/-- Rigorous `10⁻¹⁴` enclosure `|brikDensity - 0.64505878493452| < 10⁻¹⁴` for the limiting density
of `1`'s in `brikWord`. -/
theorem abs_brikDensity_sub_approx_lt :
    |brikDensity - 64505878493452 / 10 ^ 14| < 1 / 10 ^ 14 := by
  have hsplit := (summable_brikWord_div_two_pow.sum_add_tsum_nat_add 72).symm
  rw [← brikDyadicReal_def] at hsplit
  have hpref : (∑ k ∈ Finset.range 72, ((brikWord k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) =
      (3199264490141936999341 : ℝ) / (2 : ℝ) ^ 72 := by
    rw [sum_range_brikWord_eq_brikBinVal 72, ← brikLen_seven,
      infPrefix_brikWord_brikLen (by decide : 1 ≤ 7), brikLen_seven, brikBinVal_brikBlock_seven]
    norm_num
  have htail_sum :
      Summable (fun k : ℕ ↦ ((brikWord (k + 72) : ℕ) : ℝ) / (2 : ℝ) ^ (k + 72 + 1)) :=
    (summable_nat_add_iff 72).mpr summable_brikWord_div_two_pow
  have htail_nonneg : 0 ≤ ∑' k : ℕ, ((brikWord (k + 72) : ℕ) : ℝ) / (2 : ℝ) ^ (k + 72 + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  have htail_le :
      (∑' k : ℕ, ((brikWord (k + 72) : ℕ) : ℝ) / (2 : ℝ) ^ (k + 72 + 1)) ≤ 1 / (2 : ℝ) ^ 72 := by
    refine htail_sum.tsum_le_of_sum_range_le fun m ↦ ?_
    have hle : (∑ k ∈ Finset.range m, ((brikWord (k + 72) : ℕ) : ℝ) / (2 : ℝ) ^ (k + 72 + 1)) ≤
        ∑ k ∈ Finset.range m, (1 : ℝ) / (2 : ℝ) ^ (k + 72 + 1) :=
      Finset.sum_le_sum fun k _ ↦
        div_le_div_of_nonneg_right (brikWord_val_le_one (k + 72)) (by positivity)
    have hgeom := sum_range_one_div_two_pow_succ 72 m
    linarith [show 0 ≤ (1 : ℝ) / (2 : ℝ) ^ (m + 72) by positivity]
  have hbeta_lo : (3199264490141936999341 : ℝ) / (2 : ℝ) ^ 72 ≤ brikDyadicReal := by
    linarith [hsplit, hpref, htail_nonneg]
  have hbeta_hi : brikDyadicReal ≤ (3199264490141936999342 : ℝ) / (2 : ℝ) ^ 72 := by
    have h1 : (3199264490141936999341 : ℝ) / (2 : ℝ) ^ 72 + 1 / (2 : ℝ) ^ 72 =
        (3199264490141936999342 : ℝ) / (2 : ℝ) ^ 72 := by ring
    linarith [hsplit, hpref, htail_le, h1]
  rw [brikDensity_def, abs_lt]
  constructor <;> norm_num at hbeta_lo hbeta_hi ⊢ <;> linarith

end NumericalEnclosure

end Papers.arxiv_2605_07542
