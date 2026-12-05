module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Wenxiang Zhu, "A Snail Race
   Problem", arXiv:2607.02085, https://arxiv.org/abs/2607.02085. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02085/README.md.
-/

public import Papers.arxiv_2607_02085.ClosedForm
public import PaperLib.Combinatorics.Enumerative.Twelvefold

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special Cases $m = 1, 2$ and Numerical Examples (Section 5)

Formalization of Section 5: Case 1 ($m = 1$, `\eqref{special-case1}`,
Stirling and surjection identifications from Section 1 `lines 75–77`), Case 2 ($m = 2$,
`\eqref{Delta_nk}`, `\eqref{c_n}`, `\eqref{special-case2}`), Example 11 (`\label{example6}`,
`\eqref{rn1}`), and Example 12 (`\eqref{rn2}`) of Yu Chen and Wenxiang Zhu, *A Snail Race Problem*
(`arXiv:2607.02085`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_02085.aSeq_one`, `Papers.arxiv_2607_02085.snailRaceCount_one_zero`,
  `Papers.arxiv_2607_02085.snailRaceCount_one_eq_sum_multinomial`,
  `Papers.arxiv_2607_02085.snailRaceCount_one_eq_sum_rat`: Case $m = 1$ multinomial formulas.
- `Papers.arxiv_2607_02085.specialCase1_repaired_range`,
  `Papers.arxiv_2607_02085.snailRaceCount_one_eq_factorial_mul_stirlingSecond`,
  `Papers.arxiv_2607_02085.snailRaceCount_one_eq_natCard_surjective`,
  `Papers.arxiv_2607_02085.orderedBell_eq_sum_Icc_snailRaceCount_one`,
  `Papers.arxiv_2607_02085.specialCase1_repaired_upper_k`,
  `Papers.arxiv_2607_02085.specialCase1_repaired_ge`,
  `Papers.arxiv_2607_02085.specialCase1_counterexample`: Stirling/surjection bridges and
  `\eqref{special-case1}` counterexample/repair.
- `Papers.arxiv_2607_02085.aSeq_two`, `Papers.arxiv_2607_02085.deltaSet`,
  `Papers.arxiv_2607_02085.cSeq`, `Papers.arxiv_2607_02085.snailRaceCount_two_eq_closedForm`,
  `Papers.arxiv_2607_02085.snailRaceCount_two_eq_closedForm_rat`: Case $m = 2$ closed form.
- `Papers.arxiv_2607_02085.example6_rn1_chain`, `Papers.arxiv_2607_02085.example6_rn1`,
  `Papers.arxiv_2607_02085.example10_delta2_counterexample`,
  `Papers.arxiv_2607_02085.example10_delta2_repaired`,
  `Papers.arxiv_2607_02085.example10_values`: Examples 11–12 and $\Delta_n^2$
  counterexample/repair.

## Source correspondence

- `SnailRaceProblem_with_author_details.tex` (`arXiv:2607.02085`):
  - Section 1 (`lines 75–77`): `snailRaceCount_one_eq_natCard_surjective`,
    `orderedBell_eq_sum_Icc_snailRaceCount_one`.
  - Section 5, Case 1 ($m = 1$, `\eqref{special-case1}`, `lines 426–438`): `aSeq_one`,
    `snailRaceCount_one_zero`, `snailRaceCount_one_eq_sum_multinomial`,
    `snailRaceCount_one_eq_sum_rat`, `snailRaceCount_one_eq_factorial_mul_stirlingSecond`,
    `snailRaceCount_one_eq_natCard_surjective`, `specialCase1_counterexample`,
    `specialCase1_repaired_upper_k`, `specialCase1_repaired_range`, `specialCase1_repaired_ge`.
  - Section 5, Case 2 ($m = 2$, `\eqref{Delta_nk}`, `\eqref{c_n}`, `\eqref{special-case2}`,
    `lines 440–466`): `aSeq_two`, `deltaSet`, `cSeq`, `cSeq_eq_rat`,
    `snailRaceCount_two_eq_closedForm`, `snailRaceCount_two_eq_closedForm_rat`.
  - Example 11 (`\label{example6}`, `\eqref{rn1}`, `lines 468–477`): `example6_rn1_chain`,
    `example6_rn1`.
  - Example 12 (`\eqref{rn2}`, `lines 479–508`): `example10_delta2_counterexample`,
    `example10_delta2_repaired`, `example10_values`.

## Formalization notes

- Section 5, Case 1 (`\eqref{special-case1}`, `lines 431–436`): upper summation limit $n$ fails at
  $n = 1, k = 2$ (`specialCase1_counterexample`), repaired with upper limit $k$ in
  `specialCase1_repaired_upper_k` / `specialCase1_repaired_range` and confirmed for $1 \le k \le n$
  in `specialCase1_repaired_ge`.
- Example 12 (`line 492`): even-step listing `\{(2t, n - 2t) | t \ge 1\}` omits odd-coordinate
  pairs in $\Delta_n^2$ (`example10_delta2_counterexample`, `example10_delta2_repaired`).
-/

public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2607_02085

/-! ### Special Case $m = 1$ (`\eqref{special-case1}`) -/

/-- When $m = 1$, $a_0 = 1$ and $a_n = 0$ for $n \ge 1$. -/
theorem aSeq_one (n : ℕ) : aSeq 1 n = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), aSeq_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n))]
    refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
    rw [show boundedCompositions 1 (n + 1) j = ∅ from Finset.eq_empty_iff_forall_notMem.mpr
      fun v hv ↦ by rw [mem_boundedCompositions_iff] at hv; have := hv.1 ⟨0, hj.1⟩; omega,
      Finset.sum_empty]

/-- When $m = 1$ and $k = 0$, $r_1(0, 0) = 1$ and $r_1(n, 0) = 0$ for $n \ge 1$. -/
theorem snailRaceCount_one_zero (n : ℕ) : snailRaceCount 1 n 0 = if n = 0 then 1 else 0 := by
  rw [snailRaceCount_zero_eq_aSeq le_rfl n, aSeq_one]

private lemma aBarSeq_one (l : ℕ) : aBarSeq 1 l = if 1 ≤ l then 1 else 0 := by
  by_cases hl : 1 ≤ l
  · rw [ite_eq_left_iff.mpr (absurd hl), aBarSeq_def,
      Finset.sum_eq_single_of_mem l (Finset.mem_Icc.mpr ⟨hl, le_rfl⟩)]
    · simp [Nat.choose_self]
    · intro i hi hne; rw [Finset.mem_Icc] at hi
      rw [aSeq_one, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  · rw [ite_eq_right_iff.mpr (absurd · hl)]; exact aBarSeq_eq_zero_of_lt (by omega)

/-- Multinomial-sum representation of $r_1(n, k)$ in $\mathbb{N}$ for all $k, n \ge 0$:
$r_1(n, k) = \sum_{l_1 + \cdots + l_k = n,\, l_i \ge 1} \binom{n}{l_1,\ldots,l_k}$. -/
theorem snailRaceCount_one_eq_sum_multinomial (k n : ℕ) :
    snailRaceCount 1 n k = ∑ v ∈ geCompositions 1 n k, Nat.multinomial Finset.univ v := by
  rw [snailRaceCount_eq_sum_bSeq le_rfl k n]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single_of_mem n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    · simp only [Nat.choose_self, Nat.sub_self, aSeq_one, ↓reduceIte, mul_one, one_mul, bSeq_def]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.prod_eq_one fun i _ ↦ by
        simp [aBarSeq_one, ((mem_geCompositions_iff 1 n k v).mp hv).1 i], mul_one]
    · intro l hl hne; rw [Finset.mem_Icc] at hl
      rw [aSeq_one, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero, zero_mul]
  · rw [Finset.Icc_eq_empty_of_lt (by omega : n < k * 1), Finset.sum_empty,
      geCompositions_eq_empty_of_lt (by omega), Finset.sum_empty]

/-- Rational factorial-quotient sum for $r_1(n, k)$ in `ℚ` for all $k, n \ge 0$. -/
theorem snailRaceCount_one_eq_sum_rat (k n : ℕ) :
    (snailRaceCount 1 n k : ℚ) =
      ∑ v ∈ geCompositions 1 n k, (n.factorial : ℚ) / ∏ i : Fin k, ((v i).factorial : ℚ) := by
  rw [snailRaceCount_one_eq_sum_multinomial k n]; push_cast
  exact Finset.sum_congr rfl fun v hv ↦
    rat_multinomial_eq ((mem_geCompositions_iff 1 n k v).mp hv).2

private lemma exp_pow_eq_rescale (i : ℕ) :
    (PowerSeries.exp ℚ) ^ i = PowerSeries.rescale (i : ℚ) (PowerSeries.exp ℚ) := by
  induction i with
  | zero => simp [PowerSeries.rescale_zero]
  | succ i ih =>
    rw [pow_succ, ih, Nat.cast_add_one, ← PowerSeries.exp_mul_exp_eq_exp_add,
      PowerSeries.rescale_one, RingHom.id_apply]

private lemma coeff_exp_pow (i n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℚ) ^ i) = (i : ℚ) ^ n / (n.factorial : ℚ) := by
  rw [exp_pow_eq_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, one_div, ← div_eq_mul_inv]

/-- Alternating binomial formula for $r_1(n, k)$ over $0 \le i \le k$ for all $k, n \ge 0$:
$$r_1(n, k) = \sum_{i=0}^k (-1)^{k - i} \binom{k}{i} i^n.$$ -/
theorem specialCase1_repaired_range (k n : ℕ) :
    (snailRaceCount 1 n k : ℤ) =
      ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i : ℤ) ^ n := by
  have hT0 : expTaylorSeries ℚ 0 = 1 := by
    ext j; rw [coeff_expTaylorSeries, PowerSeries.coeff_one]; rcases j with _ | j <;> simp
  have hinv1 : PowerSeries.invOfUnit (1 : PowerSeries ℚ) 1 = 1 := by
    simpa using PowerSeries.invOfUnit_mul (1 : PowerSeries ℚ) 1 (by simp)
  have hcoeff := congrArg (PowerSeries.coeff n) (by
    rw [snailRaceEGF_eq_invOfUnit ℚ le_rfl k]
    simp [hT0, show (2 - 1 : PowerSeries ℚ) = 1 by ring, hinv1] :
    snailRaceEGF ℚ 1 k = (PowerSeries.exp ℚ - 1) ^ k)
  rw [coeff_snailRaceEGF, Algebra.algebraMap_self, RingHom.id_apply, sub_pow, map_sum] at hcoeff
  have hcongr : (∑ i ∈ Finset.range (k + 1), PowerSeries.coeff n ((-1 : PowerSeries ℚ) ^ (i + k) *
          (PowerSeries.exp ℚ) ^ i * 1 ^ (k - i) * (k.choose i : PowerSeries ℚ))) =
        (∑ i ∈ Finset.range (k + 1),
            (((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i : ℤ) ^ n : ℤ) : ℚ)) /
          (n.factorial : ℚ) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hneg : (-1 : ℤ) ^ (i + k) = (-1 : ℤ) ^ (k - i) := by
      rw [show i + k = (k - i) + 2 * i by omega, pow_add, pow_mul]; norm_num
    have hcast : (-1 : PowerSeries ℚ) ^ (i + k) * (PowerSeries.exp ℚ) ^ i * 1 ^ (k - i) *
          (k.choose i : PowerSeries ℚ) = PowerSeries.C (((-1 : ℤ) ^ (i + k) *
          (k.choose i : ℤ) : ℤ) : ℚ) * (PowerSeries.exp ℚ) ^ i := by
      simp only [one_pow, mul_one, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, map_mul, map_pow, map_neg, map_one, map_natCast]; ring
    rw [hcast, PowerSeries.coeff_C_mul, coeff_exp_pow, hneg]; push_cast; ring
  rw [hcongr] at hcoeff
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)] at hcoeff
  exact_mod_cast (by rw [hcoeff]; push_cast; rfl : (snailRaceCount 1 n k : ℚ) =
    ((∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i : ℤ) ^ n : ℤ) : ℚ))

/-- Stirling number evaluation $r_1(n, k) = k!\, S(n, k)$ for all $k, n \ge 0$. -/
theorem snailRaceCount_one_eq_factorial_mul_stirlingSecond (k n : ℕ) :
    snailRaceCount 1 n k = k.factorial * Nat.stirlingSecond n k :=
  Int.ofNat.inj ((specialCase1_repaired_range k n).trans
    (Nat.factorial_mul_stirlingSecond_eq_alternating_sum n k).symm)

/-- Identification of $r_1(n, k)$ with the number of surjective functions `Fin n → Fin k` for
all $k, n \ge 0$. -/
theorem snailRaceCount_one_eq_natCard_surjective (k n : ℕ) :
    snailRaceCount 1 n k = Nat.card {f : Fin n → Fin k // Function.Surjective f} := by
  rw [snailRaceCount_one_eq_factorial_mul_stirlingSecond k n, Nat.card_surjective, Nat.card_fin,
    Nat.card_fin]

/-- For $n \ge 1$, the ordered Bell number satisfies $J_n = \sum_{k=1}^n r_1(n, k)$. -/
theorem orderedBell_eq_sum_Icc_snailRaceCount_one {n : ℕ} (hn : 1 ≤ n) :
    Nat.orderedBell n = ∑ k ∈ Finset.Icc 1 n, snailRaceCount 1 n k := by
  rw [← sum_snailRaceCount_eq_orderedBell (m := 1) le_rfl n, Nat.div_one,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), snailRaceCount_one_zero,
    ite_eq_right_iff.mpr (by omega), zero_add]
  rfl

/-- Repaired alternating binomial identity for $r_1(n, k)$ with upper summation limit $k$, valid
for all $n \ge 1$ and $k \ge 0$:
$$r_1(n, k) = \sum_{i=1}^k (-1)^{k - i} \binom{k}{i} i^n.$$ -/
theorem specialCase1_repaired_upper_k {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (snailRaceCount 1 n k : ℤ) =
      ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i : ℤ) ^ n := by
  rw [specialCase1_repaired_range k n, show Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]; simp [zero_pow (by omega : n ≠ 0)]

/-- Alternating binomial identity for $r_1(n, k)$ with upper summation limit $n$ when
$1 \le k \le n$:
$$r_1(n, k) = \sum_{i=1}^n (-1)^{k - i} \binom{k}{i} i^n.$$ -/
theorem specialCase1_repaired_ge {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (snailRaceCount 1 n k : ℤ) =
      ∑ i ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i : ℤ) ^ n := by
  rw [specialCase1_repaired_upper_k (by omega) k]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hkn) fun i hi1 hi2 ↦ ?_
  rw [Finset.mem_Icc] at hi1 hi2
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]

/-- Counterexample refuting the identity $r_1(n, k) = \sum_{i=1}^n (-1)^{k - i} \binom{k}{i} i^n$
at $n = 1, k = 2$: $r_1(1, 2) = 0$ whereas $\sum_{i=1}^1 (-1)^{2 - i} \binom{2}{i} i^1 = -2$. -/
theorem specialCase1_counterexample :
    (snailRaceCount 1 1 2 : ℤ) = 0 ∧
      (∑ i ∈ Finset.Icc 1 1, (-1 : ℤ) ^ (2 - i) * ((2 : ℕ).choose i : ℤ) * (i : ℤ) ^ 1 = -2) ∧
      (snailRaceCount 1 1 2 : ℤ) ≠
        ∑ i ∈ Finset.Icc 1 1, (-1 : ℤ) ^ (2 - i) * ((2 : ℕ).choose i : ℤ) * (i : ℤ) ^ 1 := by
  rw [snailRaceCount_eq_zero_of_mul_lt (by omega : 1 < 2 * 1), Nat.cast_zero,
    Finset.Icc_self, Finset.sum_singleton]; norm_num

/-! ### Special Case $m = 2$ (`\eqref{special-case2}`, Examples 11–12) -/

/-- When $m = 2$, $a_n = n!$ for all $n \ge 0$. -/
theorem aSeq_two (n : ℕ) : aSeq 2 n = n.factorial := by
  rcases n with _ | n
  · simp
  · rw [aSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
      Finset.sum_eq_single_of_mem (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    · rw [show boundedCompositions 2 (n + 1) (n + 1) = {fun _ ↦ 1} from Finset.ext fun v ↦ by
        simp only [mem_boundedCompositions_iff, Finset.mem_singleton]
        exact ⟨fun ⟨hv, _⟩ ↦ by ext r; have := hv r; omega, by rintro rfl; simp⟩,
        Finset.sum_singleton]
      simpa using Nat.multinomial_spec (s := (Finset.univ : Finset (Fin (n + 1)))) (f := fun _ ↦ 1)
    · intro j hj hne; rw [Finset.mem_Icc] at hj
      rw [show boundedCompositions 2 (n + 1) j = ∅ from Finset.eq_empty_iff_forall_notMem.mpr
        fun v hv ↦ by
          rw [mem_boundedCompositions_iff] at hv
          have hall : ∀ r : Fin j, v r = 1 := fun r ↦ by have := hv.1 r; omega
          have hsum : ∑ r : Fin j, v r = j := by simp [hall]
          omega, Finset.sum_empty]

/-- The set $\Delta_n^k$ of tuples $(l_1, \ldots, l_k) \in \mathbb{N}^k$ satisfying
$l_1 + \cdots + l_k = n$ and $l_i \ge 2$ for all $i$. -/
def deltaSet (n k : ℕ) : Finset (Fin k → ℕ) := geCompositions 2 n k

/-- Unfolding lemma for `deltaSet`. -/
theorem deltaSet_def (n k : ℕ) : deltaSet n k = geCompositions 2 n k := by rw [deltaSet]

/-- Membership characterization for `deltaSet`. -/
@[simp]
theorem mem_deltaSet_iff (n k : ℕ) (v : Fin k → ℕ) :
    v ∈ deltaSet n k ↔ (∀ i : Fin k, 2 ≤ v i) ∧ ∑ i, v i = n := by
  rw [deltaSet_def, mem_geCompositions_iff]

/-- The sequence $c_n = \sum_{i=2}^n n! / i!$. -/
def cSeq (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 2 n, n.factorial / i.factorial

/-- Unfolding lemma for `cSeq`. -/
theorem cSeq_def (n : ℕ) : cSeq n = ∑ i ∈ Finset.Icc 2 n, n.factorial / i.factorial := by rw [cSeq]

/-- Rational form $(c_n : \mathbb{Q}) = \sum_{i=2}^n n! / i!$ in `ℚ`. -/
theorem cSeq_eq_rat (n : ℕ) :
    (cSeq n : ℚ) = ∑ i ∈ Finset.Icc 2 n, (n.factorial : ℚ) / (i.factorial : ℚ) := by
  rw [cSeq_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi ↦
    rat_div_of_dvd (Nat.factorial_dvd_factorial (Finset.mem_Icc.mp hi).2) (Nat.factorial_ne_zero i)

private lemma aBarSeq_two (n : ℕ) : aBarSeq 2 n = cSeq n := by
  rw [aBarSeq_def, cSeq_def]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi; rw [aSeq_two]
  have h1 : n.choose i * (n - i).factorial * i.factorial = n.factorial := by
    linarith [Nat.choose_mul_factorial_mul_factorial hi.2]
  rw [← h1, Nat.mul_div_cancel _ (Nat.factorial_pos i)]

/-- Closed-form formula for $r_2(n, k)$ in $\mathbb{N}$ for all $k, n \ge 0$:
$$r_2(n, k) = \sum_{l=2k}^n \frac{n!}{l!} \sum_{v \in \Delta_l^k}
\binom{l}{v_1,\ldots,v_k} \prod_{i=1}^k c_{v_i}.$$ -/
theorem snailRaceCount_two_eq_closedForm (k n : ℕ) :
    snailRaceCount 2 n k =
      ∑ l ∈ Finset.Icc (2 * k) n, (n.factorial / l.factorial) *
          ∑ v ∈ deltaSet l k, Nat.multinomial Finset.univ v * ∏ i : Fin k, cSeq (v i) := by
  rw [snailRaceCount_eq_sum_bSeq (by omega : 1 ≤ 2) k n, mul_comm k 2]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl; rw [aSeq_two, bSeq_def, deltaSet_def]
  have h1 : n.choose l * (n - l).factorial * l.factorial = n.factorial := by
    linarith [Nat.choose_mul_factorial_mul_factorial hl.2]
  rw [← h1, Nat.mul_div_cancel _ (Nat.factorial_pos l)]
  simp only [aBarSeq_two]

/-- Rational factorial-quotient closed-form formula for $r_2(n, k)$ in `ℚ` for all $k, n \ge 0$.
-/
theorem snailRaceCount_two_eq_closedForm_rat (k n : ℕ) :
    (snailRaceCount 2 n k : ℚ) =
      ∑ l ∈ Finset.Icc (2 * k) n, ((n.factorial : ℚ) / (l.factorial : ℚ)) *
          ∑ v ∈ deltaSet l k, ((l.factorial : ℚ) / ∏ i : Fin k, ((v i).factorial : ℚ)) *
              ∏ i : Fin k, (cSeq (v i) : ℚ) := by
  rw [snailRaceCount_two_eq_closedForm k n]; push_cast
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [rat_div_of_dvd (Nat.factorial_dvd_factorial (Finset.mem_Icc.mp hl).2)
    (Nat.factorial_ne_zero l)]
  congr 1; exact Finset.sum_congr rfl fun v hv ↦ by
    rw [rat_multinomial_eq ((mem_deltaSet_iff l k v).mp hv).2]

private lemma deltaSet_one {l : ℕ} (hl : 2 ≤ l) : deltaSet l 1 = {fun _ ↦ l} := by
  ext v; simp only [mem_deltaSet_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hsum⟩ ↦ ?_, by rintro rfl; exact ⟨fun _ ↦ hl, by simp⟩⟩
  ext i; rw [Fin.sum_univ_one] at hsum; simpa [Fin.eq_zero i] using hsum

/-- Full equality chain in `ℚ` simplifying $r_2(n, 1)$ to $\sum_{i=2}^n n!(n + 1 - i)/i!$. -/
theorem example6_rn1_chain (n : ℕ) :
    ((snailRaceCount 2 n 1 : ℚ) =
        ∑ l ∈ Finset.Icc 2 n, ((n.factorial : ℚ) / (l.factorial : ℚ)) *
            ∑ i ∈ Finset.Icc 2 l, (l.factorial : ℚ) / (i.factorial : ℚ)) ∧
      ((∑ l ∈ Finset.Icc 2 n, ((n.factorial : ℚ) / (l.factorial : ℚ)) *
            ∑ i ∈ Finset.Icc 2 l, (l.factorial : ℚ) / (i.factorial : ℚ)) =
        ∑ l ∈ Finset.Icc 2 n, ∑ i ∈ Finset.Icc 2 l, (n.factorial : ℚ) / (i.factorial : ℚ)) ∧
      ((∑ l ∈ Finset.Icc 2 n, ∑ i ∈ Finset.Icc 2 l, (n.factorial : ℚ) / (i.factorial : ℚ)) =
        ∑ i ∈ Finset.Icc 2 n, ∑ _l ∈ Finset.Icc i n, (n.factorial : ℚ) / (i.factorial : ℚ)) ∧
      ((∑ i ∈ Finset.Icc 2 n, ∑ _l ∈ Finset.Icc i n, (n.factorial : ℚ) / (i.factorial : ℚ)) =
        ∑ i ∈ Finset.Icc 2 n, (n.factorial : ℚ) * ((n + 1 - i : ℕ) : ℚ) / (i.factorial : ℚ)) := by
  let f : ℕ → ℚ := fun i ↦ (n.factorial : ℚ) / (i.factorial : ℚ)
  have h1 : (snailRaceCount 2 n 1 : ℚ) = ∑ l ∈ Finset.Icc 2 n, ((n.factorial : ℚ) /
      (l.factorial : ℚ)) * ∑ i ∈ Finset.Icc 2 l, (l.factorial : ℚ) / (i.factorial : ℚ) := by
    rw [snailRaceCount_two_eq_closedForm_rat 1 n, mul_one]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [deltaSet_one (Finset.mem_Icc.mp hl).1, Finset.sum_singleton, Fin.prod_univ_one,
        Fin.prod_univ_one, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)), one_mul,
        cSeq_eq_rat]
  have h2 : (∑ l ∈ Finset.Icc 2 n, ((n.factorial : ℚ) / (l.factorial : ℚ)) *
          ∑ i ∈ Finset.Icc 2 l, (l.factorial : ℚ) / (i.factorial : ℚ)) =
        ∑ l ∈ Finset.Icc 2 n, ∑ i ∈ Finset.Icc 2 l, f i :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))
  have h3 : (∑ l ∈ Finset.Icc 2 n, ∑ i ∈ Finset.Icc 2 l, f i) =
        ∑ i ∈ Finset.Icc 2 n, ∑ _l ∈ Finset.Icc i n, f i := by
    calc (∑ l ∈ Finset.Icc 2 n, ∑ i ∈ Finset.Icc 2 l, f i)
        = ∑ l ∈ Finset.Icc 2 n, ∑ i ∈ Finset.Icc 2 n, if i ≤ l then f i else 0 :=
          Finset.sum_congr rfl fun l hl ↦ by
            rw [Finset.mem_Icc] at hl; rw [← Finset.sum_filter]; congr 1
            ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      _ = ∑ i ∈ Finset.Icc 2 n, ∑ l ∈ Finset.Icc 2 n, if i ≤ l then f i else 0 := Finset.sum_comm
      _ = ∑ i ∈ Finset.Icc 2 n, ∑ _l ∈ Finset.Icc i n, f i :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.mem_Icc] at hi; rw [← Finset.sum_filter]; congr 1
            ext l; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have h4 : (∑ i ∈ Finset.Icc 2 n, ∑ _l ∈ Finset.Icc i n, f i) =
        ∑ i ∈ Finset.Icc 2 n, (n.factorial : ℚ) * ((n + 1 - i : ℕ) : ℚ) / (i.factorial : ℚ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
  exact ⟨h1, h2, h3, h4⟩

/-- Natural-number simplified closed form:
$r_2(n, 1) = \sum_{i=2}^n \frac{n!(n + 1 - i)}{i!}$. -/
theorem example6_rn1 (n : ℕ) :
    snailRaceCount 2 n 1 = ∑ i ∈ Finset.Icc 2 n, (n.factorial * (n + 1 - i)) / i.factorial := by
  have hc := example6_rn1_chain n
  have hrat : (snailRaceCount 2 n 1 : ℚ) =
      ((∑ i ∈ Finset.Icc 2 n, (n.factorial * (n + 1 - i)) / i.factorial : ℕ) : ℚ) := by
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hdvd := dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial (Finset.mem_Icc.mp hi).2)
      (n + 1 - i)
    rw [rat_div_of_dvd hdvd (Nat.factorial_ne_zero i), Nat.cast_mul]
  exact_mod_cast hrat

/-- Counterexample showing that $\Delta_n^2 = \{(l_1, l_2) \mid l_1 + l_2 = n,\ l_1, l_2 \ge 2\}$
contains odd-coordinate pairs not of the even-step form $(2t, n - 2t)$ ($t \ge 1$):
$(3, 2) \in \Delta_5^2$ and $(3, 3) \in \Delta_6^2$. -/
theorem example10_delta2_counterexample :
    (fun j : Fin 2 ↦ if j = 0 then 3 else 2) ∈ deltaSet 5 2 ∧
      (fun j : Fin 2 ↦ if j = 0 then 3 else 3) ∈ deltaSet 6 2 ∧
      (¬ ∃ t : ℕ, 1 ≤ t ∧ (fun j : Fin 2 ↦ if j = 0 then 3 else 2) =
        fun j : Fin 2 ↦ if j = 0 then 2 * t else 5 - 2 * t) ∧
      (¬ ∃ t : ℕ, 1 ≤ t ∧ (fun j : Fin 2 ↦ if j = 0 then 3 else 3) =
        fun j : Fin 2 ↦ if j = 0 then 2 * t else 6 - 2 * t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_deltaSet_iff]; exact ⟨fun j ↦ by fin_cases j <;> decide, by decide⟩
  · rw [mem_deltaSet_iff]; exact ⟨fun j ↦ by fin_cases j <;> decide, by decide⟩
  · rintro ⟨t, -, ht⟩; have h0 := congrFun ht 0; simp at h0; omega
  · rintro ⟨t, -, ht⟩; have h0 := congrFun ht 0; simp at h0; omega

/-- Explicit characterization $\Delta_n^2 = \{(i, n - i) \mid 2 \le i \le n - 2\}$ for all
$n \ge 0$. -/
theorem example10_delta2_repaired (n : ℕ) :
    deltaSet n 2 = (Finset.Icc 2 (n - 2)).image (fun i j ↦ if j = 0 then i else n - i) := by
  ext v; simp only [mem_deltaSet_iff, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨hv, hsum⟩; rw [Fin.sum_univ_two] at hsum; have hv0 := hv 0; have hv1 := hv 1
    refine ⟨v 0, ⟨hv0, by omega⟩, ?_⟩; ext j; fin_cases j <;> simp; omega
  · rintro ⟨i, hi, rfl⟩
    exact ⟨fun j ↦ by fin_cases j <;> simp <;> omega, by rw [Fin.sum_univ_two]; simp; omega⟩

/-- Explicit evaluations at $m = 2, n = 6$: $r_2(6, 1) = 2383$, $c_2 = 1, c_3 = 4, c_4 = 17$,
$\Delta_6^3 = \{(2, 2, 2)\}$, $r_2(6, 2) = 1490$, and $r_2(6, 3) = 90$. -/
theorem example10_values :
    snailRaceCount 2 6 1 = 2383 ∧ cSeq 2 = 1 ∧ cSeq 3 = 4 ∧ cSeq 4 = 17 ∧
      deltaSet 6 3 = {fun _ ↦ 2} ∧
      snailRaceCount 2 6 2 = ∑ l ∈ Finset.Icc 4 6, (Nat.factorial 6 / l.factorial) *
          ∑ i ∈ Finset.Icc 2 (l - 2),
            (l.factorial / (i.factorial * (l - i).factorial)) * cSeq i * cSeq (l - i) ∧
      snailRaceCount 2 6 2 = 1490 ∧
      snailRaceCount 2 6 3 = (Nat.factorial 6 / Nat.factorial 6) *
          (Nat.factorial 6 / (Nat.factorial 2 * Nat.factorial 2 * Nat.factorial 2)) *
          cSeq 2 ^ 3 ∧
      snailRaceCount 2 6 3 = 90 := by
  have hc2 : cSeq 2 = 1 := by rw [cSeq_def, Finset.Icc_self, Finset.sum_singleton]; decide
  have hc3 : cSeq 3 = 4 := by
    rw [cSeq_def, show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide)]; decide
  have hc4 : cSeq 4 = 17 := by
    rw [cSeq_def, show Finset.Icc 2 4 = {2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; decide
  have h61 : snailRaceCount 2 6 1 = 2383 := by
    rw [example6_rn1, show Finset.Icc 2 6 = {2, 3, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; decide
  have hDelta63 : deltaSet 6 3 = {fun _ ↦ 2} := by
    ext v; simp only [mem_deltaSet_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hv, hsum⟩ ↦ ?_, by rintro rfl; exact ⟨fun _ ↦ le_rfl, by decide⟩⟩
    rw [Fin.sum_univ_three] at hsum; have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
    ext j; fin_cases j <;> dsimp <;> omega
  have h62_formula : snailRaceCount 2 6 2 =
      ∑ l ∈ Finset.Icc 4 6, (Nat.factorial 6 / l.factorial) * ∑ i ∈ Finset.Icc 2 (l - 2),
          (l.factorial / (i.factorial * (l - i).factorial)) * cSeq i * cSeq (l - i) := by
    rw [snailRaceCount_two_eq_closedForm 2 6]
    refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_Icc] at hl; congr 1
    let g : ℕ → Fin 2 → ℕ := fun i j ↦ if j = 0 then i else l - i
    rw [example10_delta2_repaired l,
      Finset.sum_image (fun a _ b _ hab ↦ by simpa [g] using congrFun hab 0)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
    have hspec := Nat.multinomial_spec (s := (Finset.univ : Finset (Fin 2))) (f := g i)
    rw [Fin.sum_univ_two, Fin.prod_univ_two] at hspec
    rw [show (g i 0 : ℕ) = i from rfl, show (g i 1 : ℕ) = l - i from rfl,
      show i + (l - i) = l by omega] at hspec
    have hmult : Nat.multinomial Finset.univ (g i) =
        l.factorial / (i.factorial * (l - i).factorial) := by
      rw [← hspec, Nat.mul_div_cancel_left _ (by positivity)]
    change Nat.multinomial Finset.univ (g i) * ∏ j : Fin 2, cSeq (g i j) = _
    rw [hmult, Fin.prod_univ_two, show (g i 0 : ℕ) = i from rfl,
      show (g i 1 : ℕ) = l - i from rfl, mul_assoc]
  have h62 : snailRaceCount 2 6 2 = 1490 := by
    rw [h62_formula, show Finset.Icc 4 6 = {4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show Finset.Icc 2 (4 - 2) = {2} by decide, show Finset.Icc 2 (5 - 2) = {2, 3} by decide,
      show Finset.Icc 2 (6 - 2) = {2, 3, 4} by decide, Finset.sum_singleton,
      Finset.sum_pair (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hc2, hc3, hc4]; decide
  have h63_formula : snailRaceCount 2 6 3 = (Nat.factorial 6 / Nat.factorial 6) *
      (Nat.factorial 6 / (Nat.factorial 2 * Nat.factorial 2 * Nat.factorial 2)) * cSeq 2 ^ 3 := by
    rw [snailRaceCount_two_eq_closedForm 3 6,
      show Finset.Icc (2 * 3) 6 = {6} by decide, Finset.sum_singleton, hDelta63,
      Finset.sum_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hspec := Nat.multinomial_spec (s := (Finset.univ : Finset (Fin 3))) (f := fun _ ↦ 2)
    rw [Fin.sum_univ_three, Fin.prod_univ_three] at hspec
    rw [← hspec, Nat.mul_div_cancel_left _ (by positivity)]; ring
  have h63 : snailRaceCount 2 6 3 = 90 := by rw [h63_formula, hc2]; decide
  exact ⟨h61, hc2, hc3, hc4, hDelta63, h62_formula, h62, h63_formula, h63⟩

end Papers.arxiv_2607_02085
