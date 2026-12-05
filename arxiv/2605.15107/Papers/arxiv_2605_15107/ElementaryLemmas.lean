module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews and Mohamed El Bachraoui, "Solutions for Hecke Sum Questions of Banerjee and
Bringmann", arXiv:2605.15107 (source preprint Solution_Bnrj-Brng_conjectture.tex, May 2026),
https://arxiv.org/abs/2605.15107. Original paper copyright (c) 2026 George E. Andrews and
Mohamed El Bachraoui, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import PaperLib.Analysis.QCalculus.QBinomial

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QGauss

/-!
# Elementary Lemmas: Finite Pentagonal Identity and Conjugate Bailey Tail

Formalization of Lemma 1 (the finite form of Euler's pentagonal number theorem) and Lemma 2 (the
tail evaluation for the conjugate Bailey pair) from Section 2 of George E. Andrews and Mohamed El
Bachraoui, *Solutions for Hecke Sum Questions of Banerjee and Bringmann* (`arXiv:2605.15107`,
`Solution_Bnrj-Brng_conjectture.tex`).

## Main declarations

* `Papers.arxiv_2605_15107.finitePentagonalSum`,
  `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum`: the finite pentagonal sum $D_N(q)$ over a
  field and its denominator-cleared polynomial form $q^{N(N+1)/2} D_N(q)$ over any commutative
  ring, together with `_def` unfolding lemmas and base cases for $N = 0, 1, 2$.
* `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum_rec`,
  `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum_eq`: the 3-step recurrence and modulo-3
  closed form for `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum` over any commutative ring.
* `Papers.arxiv_2605_15107.finitePentagonalSum_eq_zpow_mul_shifted`,
  `Papers.arxiv_2605_15107.finitePentagonalSum_rec`,
  `Papers.arxiv_2605_15107.finitePentagonalSum_eq`: bridge to
  `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum`, 3-step recurrence, and modulo-3 evaluation
  of $D_N(q)$ for $q \ne 0$ in any field.
* `Papers.arxiv_2605_15107.hasSum_euler_tail_qPochhammerInf`: specialized Euler expansion for
  $(-z q^{k + 1}; q)_\infty$.
* `Papers.arxiv_2605_15107.summable_norm_tail_lhs`,
  `Papers.arxiv_2605_15107.summable_norm_tail_rhs`: absolute summability of both sides of the
  tail evaluation identity for $\lVert q \rVert < 1$.
* `Papers.arxiv_2605_15107.tsum_tail_eq_tsum_shiftedFinitePentagonalSum`,
  `Papers.arxiv_2605_15107.tsum_tail_eq`, `Papers.arxiv_2605_15107.hasSum_tail`,
  `Papers.arxiv_2605_15107.hasSum_tail_rhs`: series expansion in powers of $z$ with coefficients
  $q^{N(N+1)/2} D_N(q)$ and the resulting tail evaluation identity.

## Source correspondence

* `Solution_Bnrj-Brng_conjectture.tex` (Section 2):
  - Eq. (12): `Papers.arxiv_2605_15107.hasSum_euler_tail_qPochhammerInf`.
  - Lemma 1, Eqs. (13)–(15): `Papers.arxiv_2605_15107.finitePentagonalSum`,
    `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum`,
    `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum_rec`,
    `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum_eq`,
    `Papers.arxiv_2605_15107.finitePentagonalSum_eq_zpow_mul_shifted`,
    `Papers.arxiv_2605_15107.finitePentagonalSum_rec`,
    `Papers.arxiv_2605_15107.finitePentagonalSum_eq`.
  - Lemma 2, Eqs. (16)–(17): `Papers.arxiv_2605_15107.summable_norm_tail_lhs`,
    `Papers.arxiv_2605_15107.summable_norm_tail_rhs`,
    `Papers.arxiv_2605_15107.tsum_tail_eq_tsum_shiftedFinitePentagonalSum`,
    `Papers.arxiv_2605_15107.tsum_tail_eq`, `Papers.arxiv_2605_15107.hasSum_tail`,
    `Papers.arxiv_2605_15107.hasSum_tail_rhs`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15107

/-! ### Finite form of Euler's pentagonal theorem -/

section FinitePentagonal

private def shiftedExp (N j : ℕ) : ℕ :=
  (N * (N + 1) + 3 * j ^ 2 + j - 2 * N * j) / 2

private lemma shiftedExp_le (N j : ℕ) :
    2 * N * j ≤ N * (N + 1) + 3 * j ^ 2 + j := by
  rw [← Int.ofNat_le]
  push_cast
  nlinarith [sq_nonneg ((N : ℤ) - j)]

private lemma three_sq_add_even (j : ℕ) : ∃ b : ℕ, 3 * j ^ 2 + j = 2 * b := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨6 * m ^ 2 + m, by ring⟩
  · exact ⟨6 * m ^ 2 + 7 * m + 2, by ring⟩

private lemma shiftedExp_mul_two (N j : ℕ) :
    2 * shiftedExp N j = N * (N + 1) + 3 * j ^ 2 + j - 2 * N * j := by
  obtain ⟨a, ha⟩ := (Nat.even_mul_succ_self N).two_dvd
  obtain ⟨b, hb⟩ := three_sq_add_even j
  have hle : 2 * N * j ≤ N * (N + 1) + 3 * j ^ 2 + j := shiftedExp_le N j
  have hdiv : N * (N + 1) + 3 * j ^ 2 + j - 2 * N * j = 2 * (a + b - N * j) := by
    rw [ha, add_assoc, hb, mul_assoc 2 N j]
    omega
  rw [shiftedExp, hdiv, Nat.mul_div_right _ (by omega)]

private lemma shiftedExp_succ_step1 {N j : ℕ} (h : 2 * (j + 1) ≤ N) :
    shiftedExp N (j + 1) + (N - 2 * (j + 1)) = shiftedExp N j + j := by
  refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) ?_
  rw [mul_add 2 (shiftedExp N (j + 1)), mul_add 2 (shiftedExp N j),
    shiftedExp_mul_two, shiftedExp_mul_two]
  have hle1 := shiftedExp_le N (j + 1)
  have hle0 := shiftedExp_le N j
  zify [hle1, hle0, h]
  ring

private lemma shiftedExp_step_rec {N : ℕ} (hN : 3 ≤ N) (k : ℕ) :
    shiftedExp N (k + 1) = (2 * N - 1) + shiftedExp (N - 3) k := by
  refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) ?_
  rw [mul_add 2 (2 * N - 1), shiftedExp_mul_two, shiftedExp_mul_two]
  have hle1 := shiftedExp_le N (k + 1)
  have hle0 := shiftedExp_le (N - 3) k
  zify [hle1, hle0, hN, show 1 ≤ 2 * N by omega]
  ring

private lemma one_sub_pow_mul_qBinom {R : Type*} [CommRing R] (q : R) (d k : ℕ) :
    (1 - q ^ (k + 1)) * QAnalogue.qBinom q (d + 1) (k + 1) =
      (1 - q ^ (d + 1 - k)) * QAnalogue.qBinom q (d + 1) k := by
  have h1 := congrArg ((1 - q) * ·) (QAnalogue.qBinom_succ_mul_qInt q d k)
  have h2 := congrArg ((1 - q) * ·) (QAnalogue.qBinom_mul_qInt_sub q d k)
  have hL : (1 - q) * (QAnalogue.qBinom q (d + 1) (k + 1) * QAnalogue.qInt q (k + 1)) =
      (1 - q ^ (k + 1)) * QAnalogue.qBinom q (d + 1) (k + 1) := by
    rw [← mul_assoc, mul_comm (1 - q), mul_assoc, QAnalogue.one_sub_mul_qInt, mul_comm]
  have hR : (1 - q) * (QAnalogue.qBinom q (d + 1) k * QAnalogue.qInt q (d + 1 - k)) =
      (1 - q ^ (d + 1 - k)) * QAnalogue.qBinom q (d + 1) k := by
    rw [← mul_assoc, mul_comm (1 - q), mul_assoc, QAnalogue.one_sub_mul_qInt, mul_comm]
  rw [← hL, ← hR]
  exact h1.trans h2.symm

private lemma one_sub_pow_mul_qBinom_sub {R : Type*} [CommRing R] (q : R) {N : ℕ}
    (hN : 3 ≤ N) (k : ℕ) :
    (1 - q ^ (k + 1)) * QAnalogue.qBinom q (N - 2 - (k + 1)) (k + 1) =
      (1 - q ^ (N - 1 - 2 * (k + 1))) * QAnalogue.qBinom q (N - 2 - (k + 1)) k := by
  by_cases hle : k + 1 ≤ N - 3
  · have hM : N - 2 - (k + 1) = (N - 3 - (k + 1)) + 1 := by omega
    rw [hM]
    by_cases hk : k ≤ N - 3 - (k + 1) + 1
    · rw [one_sub_pow_mul_qBinom, show N - 3 - (k + 1) + 1 - k = N - 1 - 2 * (k + 1) by omega]
    · have hk1 : N - 3 - (k + 1) + 1 < k := by omega
      have hk2 : N - 3 - (k + 1) + 1 < k + 1 := by omega
      rw [QAnalogue.qBinom_eq_zero_of_lt q hk2, QAnalogue.qBinom_eq_zero_of_lt q hk1,
        mul_zero, mul_zero]
  · have h0 : N - 2 - (k + 1) = 0 := by omega
    rw [h0, QAnalogue.qBinom_zero_left_succ, mul_zero]
    cases k with
    | zero =>
      have hN3 : N = 3 := by omega
      subst hN3
      simp
    | succ k =>
      rw [QAnalogue.qBinom_zero_left_succ, mul_zero]

/-- The finite pentagonal sum $D_N(q) = \sum_{j = 0}^{\lfloor N / 2 \rfloor}
(-1)^j q^{j (3 j + 1 - 2 N) / 2} \binom{N - j}{j}_q$ over a field `K`. -/
def finitePentagonalSum {K : Type*} [Field K] (N : ℕ) (q : K) : K :=
  ∑ j ∈ Finset.range (N / 2 + 1),
    (-1 : K) ^ j * q ^ ((j : ℤ) * (3 * j + 1 - 2 * N) / 2) * QAnalogue.qBinom q (N - j) j

/-- Explicit finite-sum unfolding of `Papers.arxiv_2605_15107.finitePentagonalSum`. -/
theorem finitePentagonalSum_def {K : Type*} [Field K] (N : ℕ) (q : K) :
    finitePentagonalSum N q =
      ∑ j ∈ Finset.range (N / 2 + 1),
        (-1 : K) ^ j * q ^ ((j : ℤ) * (3 * j + 1 - 2 * N) / 2) * QAnalogue.qBinom q (N - j) j :=
  rfl

/-- Base case $N = 0$ of `Papers.arxiv_2605_15107.finitePentagonalSum` over any field `K`. -/
@[simp, grind =]
theorem finitePentagonalSum_zero {K : Type*} [Field K] (q : K) :
    finitePentagonalSum 0 q = 1 := by
  simp [finitePentagonalSum_def]

/-- Base case $N = 1$ of `Papers.arxiv_2605_15107.finitePentagonalSum` over any field `K`. -/
@[simp, grind =]
theorem finitePentagonalSum_one {K : Type*} [Field K] (q : K) :
    finitePentagonalSum 1 q = 1 := by
  simp [finitePentagonalSum_def]

/-- Base case $N = 2$ of `Papers.arxiv_2605_15107.finitePentagonalSum` over any field `K`. -/
@[simp, grind =]
theorem finitePentagonalSum_two {K : Type*} [Field K] (q : K) :
    finitePentagonalSum 2 q = 0 := by
  rw [finitePentagonalSum_def]
  simp [Finset.sum_range_succ]

/-- The denominator-cleared finite pentagonal sum $q^{N (N + 1) / 2} D_N(q) =
\sum_{j = 0}^{\lfloor N / 2 \rfloor} (-1)^j q^{(N(N + 1) + 3 j^2 + j - 2 N j) / 2}
\binom{N - j}{j}_q$ over any commutative ring `R`. -/
def shiftedFinitePentagonalSum {R : Type*} [CommRing R] (N : ℕ) (q : R) : R :=
  ∑ j ∈ Finset.range (N / 2 + 1),
    (-1 : R) ^ j * q ^ ((N * (N + 1) + 3 * j ^ 2 + j - 2 * N * j) / 2) *
      QAnalogue.qBinom q (N - j) j

/-- Explicit finite-sum unfolding of `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum`. -/
theorem shiftedFinitePentagonalSum_def {R : Type*} [CommRing R] (N : ℕ) (q : R) :
    shiftedFinitePentagonalSum N q =
      ∑ j ∈ Finset.range (N / 2 + 1),
        (-1 : R) ^ j * q ^ ((N * (N + 1) + 3 * j ^ 2 + j - 2 * N * j) / 2) *
          QAnalogue.qBinom q (N - j) j :=
  rfl

/-- Base case $N = 0$ of `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum` over any commutative
ring `R`. -/
@[simp, grind =]
theorem shiftedFinitePentagonalSum_zero {R : Type*} [CommRing R] (q : R) :
    shiftedFinitePentagonalSum 0 q = 1 := by
  simp [shiftedFinitePentagonalSum_def]

/-- Base case $N = 1$ of `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum` over any commutative
ring `R`. -/
@[simp, grind =]
theorem shiftedFinitePentagonalSum_one {R : Type*} [CommRing R] (q : R) :
    shiftedFinitePentagonalSum 1 q = q := by
  simp [shiftedFinitePentagonalSum_def]

/-- Base case $N = 2$ of `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum` over any commutative
ring `R`. -/
@[simp, grind =]
theorem shiftedFinitePentagonalSum_two {R : Type*} [CommRing R] (q : R) :
    shiftedFinitePentagonalSum 2 q = 0 := by
  rw [shiftedFinitePentagonalSum_def]
  simp [Finset.sum_range_succ]

private lemma shiftedFinitePentagonalSum_eq_sum_range {R : Type*} [CommRing R] (N M : ℕ)
    (hM : N / 2 + 1 ≤ M) (q : R) :
    shiftedFinitePentagonalSum N q =
      ∑ j ∈ Finset.range M, (-1 : R) ^ j * q ^ shiftedExp N j * QAnalogue.qBinom q (N - j) j := by
  rw [shiftedFinitePentagonalSum_def]
  refine Finset.sum_subset (Finset.range_mono hM) fun j _ hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  have hlt : N - j < j := by omega
  rw [QAnalogue.qBinom_eq_zero_of_lt q hlt, mul_zero]

private lemma qBinom_sub_split_sum {R : Type*} [CommRing R] (q : R) {N M : ℕ} (hM : 2 ≤ M)
    (e : ℕ → ℕ) :
    (∑ j ∈ Finset.range (N + 1), (-1 : R) ^ j * q ^ e j * QAnalogue.qBinom q (M - j) j) =
      (∑ j ∈ Finset.range (N + 1), (-1 : R) ^ j * q ^ e j * QAnalogue.qBinom q (M - 1 - j) j) +
      (∑ j ∈ Finset.range (N + 1),
        if j = 0 then (0 : R)
        else (-1 : R) ^ j * q ^ (e j + (M - 2 * j)) * QAnalogue.qBinom q (M - 1 - j) (j - 1)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases j with
  | zero => simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hk : 2 * (k + 1) ≤ M
    · have hsub : M - (k + 1) = (M - 1 - (k + 1)) + 1 := by omega
      have hexp : M - 1 - (k + 1) - k = M - 2 * (k + 1) := by omega
      rw [hsub, QAnalogue.qBinom_succ_succ', hexp, pow_add]
      ring
    · have h1 : M - (k + 1) < k + 1 := by omega
      have h2 : M - 1 - (k + 1) < k + 1 := by omega
      have h3 : M - 1 - (k + 1) < k := by omega
      rw [QAnalogue.qBinom_eq_zero_of_lt q h1, QAnalogue.qBinom_eq_zero_of_lt q h2,
        QAnalogue.qBinom_eq_zero_of_lt q h3]
      simp only [mul_zero, add_zero]

private lemma shiftedFinitePentagonalSum_step1 {R : Type*} [CommRing R] {N : ℕ} (hN : 3 ≤ N)
    (q : R) :
    shiftedFinitePentagonalSum N q =
      (∑ j ∈ Finset.range (N + 1),
        (-1 : R) ^ j * q ^ shiftedExp N j * QAnalogue.qBinom q (N - 1 - j) j) -
      (∑ j ∈ Finset.range (N + 1),
        (-1 : R) ^ j * q ^ (shiftedExp N j + j) * QAnalogue.qBinom q (N - 2 - j) j) := by
  rw [shiftedFinitePentagonalSum_eq_sum_range N (N + 1) (by omega) q,
    qBinom_sub_split_sum q (by omega : 2 ≤ N) (shiftedExp N), sub_eq_add_neg]
  congr 1
  rw [Finset.sum_range_succ' _ N]
  simp only [↓reduceIte, add_zero]
  rw [← Finset.sum_neg_distrib, Finset.sum_range_succ _ N]
  have hzero :
      (-1 : R) ^ N * q ^ (shiftedExp N N + N) * QAnalogue.qBinom q (N - 2 - N) N = 0 := by
    rw [show N - 2 - N = 0 by omega, QAnalogue.qBinom_eq_zero_of_lt q (by omega : 0 < N), mul_zero]
  rw [hzero, neg_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [show N - 1 - (k + 1) = N - 2 - k by omega]
  by_cases hk : 2 * (k + 1) ≤ N
  · rw [shiftedExp_succ_step1 hk, pow_succ (-1 : R) k]; ring
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega : N - 2 - k < k), mul_zero, mul_zero, neg_zero]

/-- Three-step recurrence for `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum` over any
commutative ring `R`: for $N \ge 3$, `shiftedFinitePentagonalSum N q = -q ^ (2 * N - 1) *
shiftedFinitePentagonalSum (N - 3) q`. -/
theorem shiftedFinitePentagonalSum_rec {R : Type*} [CommRing R] {N : ℕ} (hN : 3 ≤ N) (q : R) :
    shiftedFinitePentagonalSum N q = -q ^ (2 * N - 1) * shiftedFinitePentagonalSum (N - 3) q := by
  rw [shiftedFinitePentagonalSum_step1 hN q,
    qBinom_sub_split_sum q (by omega : 2 ≤ N - 1) (shiftedExp N),
    show N - 1 - 1 = N - 2 by omega, add_sub_right_comm]
  have hcomb :
      (∑ j ∈ Finset.range (N + 1),
          (-1 : R) ^ j * q ^ shiftedExp N j * QAnalogue.qBinom q (N - 2 - j) j) -
        (∑ j ∈ Finset.range (N + 1),
          (-1 : R) ^ j * q ^ (shiftedExp N j + j) * QAnalogue.qBinom q (N - 2 - j) j) =
      ∑ k ∈ Finset.range N,
        (-1 : R) ^ (k + 1) * q ^ shiftedExp N (k + 1) *
          ((1 - q ^ (N - 1 - 2 * (k + 1))) * QAnalogue.qBinom q (N - 2 - (k + 1)) k) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ' _ N]
    simp only [pow_zero, add_zero, sub_self]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← one_sub_pow_mul_qBinom_sub q hN k, pow_add]
    ring
  have htail :
      (∑ j ∈ Finset.range (N + 1),
        if j = 0 then (0 : R)
        else (-1 : R) ^ j * q ^ (shiftedExp N j + (N - 1 - 2 * j)) *
          QAnalogue.qBinom q (N - 2 - j) (j - 1)) =
      ∑ k ∈ Finset.range N,
        (-1 : R) ^ (k + 1) * q ^ (shiftedExp N (k + 1) + (N - 1 - 2 * (k + 1))) *
          QAnalogue.qBinom q (N - 2 - (k + 1)) k := by
    rw [Finset.sum_range_succ' _ N]
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [hcomb, htail, ← Finset.sum_add_distrib]
  have hcollapse :
      (∑ k ∈ Finset.range N,
          ((-1 : R) ^ (k + 1) * q ^ shiftedExp N (k + 1) *
              ((1 - q ^ (N - 1 - 2 * (k + 1))) * QAnalogue.qBinom q (N - 2 - (k + 1)) k) +
            (-1 : R) ^ (k + 1) * q ^ (shiftedExp N (k + 1) + (N - 1 - 2 * (k + 1))) *
              QAnalogue.qBinom q (N - 2 - (k + 1)) k)) =
      -q ^ (2 * N - 1) *
        ∑ k ∈ Finset.range N,
          (-1 : R) ^ k * q ^ shiftedExp (N - 3) k * QAnalogue.qBinom q (N - 3 - k) k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [shiftedExp_step_rec hN k, pow_add q (2 * N - 1 + shiftedExp (N - 3) k) _,
      pow_add q (2 * N - 1) _, pow_succ (-1 : R) k, show N - 2 - (k + 1) = N - 3 - k by omega]
    ring
  rw [hcollapse, shiftedFinitePentagonalSum_eq_sum_range (N - 3) N (by omega) q]

/-- Closed-form evaluation of `Papers.arxiv_2605_15107.shiftedFinitePentagonalSum` modulo $3$ over
any commutative ring `R`. -/
theorem shiftedFinitePentagonalSum_eq {R : Type*} [CommRing R] (N : ℕ) (q : R) :
    shiftedFinitePentagonalSum N q =
      if N % 3 = 0 then (-1 : R) ^ (N / 3) * q ^ (3 * (N / 3) ^ 2 + 2 * (N / 3))
      else if N % 3 = 1 then (-1 : R) ^ (N / 3) * q ^ (3 * (N / 3) ^ 2 + 4 * (N / 3) + 1)
      else 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | m + 3 =>
      have hrec := shiftedFinitePentagonalSum_rec (by omega : 3 ≤ m + 3) q
      rw [Nat.add_sub_cancel] at hrec
      rw [hrec, ih m (by omega)]
      have hmod : (m + 3) % 3 = m % 3 := by omega
      have hdiv : (m + 3) / 3 = m / 3 + 1 := by omega
      rw [hmod, hdiv]
      set s := m / 3
      split_ifs with h0 h1
      · have hexp1 : 2 * (m + 3) - 1 + (3 * s ^ 2 + 2 * s) = 3 * (s + 1) ^ 2 + 2 * (s + 1) := by
          have hm : 2 * (m + 3) - 1 = 6 * s + 5 := by omega
          rw [hm]
          ring
        calc
          -q ^ (2 * (m + 3) - 1) * ((-1 : R) ^ s * q ^ (3 * s ^ 2 + 2 * s))
              = ((-1 : R) ^ s * (-1 : R)) * (q ^ (2 * (m + 3) - 1) * q ^ (3 * s ^ 2 + 2 * s)) := by
                ring
          _ = (-1 : R) ^ (s + 1) * q ^ (3 * (s + 1) ^ 2 + 2 * (s + 1)) := by
                rw [← pow_succ, ← pow_add, hexp1]
      · have hexp2 : 2 * (m + 3) - 1 + (3 * s ^ 2 + 4 * s + 1) =
            3 * (s + 1) ^ 2 + 4 * (s + 1) + 1 := by
          have hm : 2 * (m + 3) - 1 = 6 * s + 7 := by omega
          rw [hm]
          ring
        calc
          -q ^ (2 * (m + 3) - 1) * ((-1 : R) ^ s * q ^ (3 * s ^ 2 + 4 * s + 1))
              = ((-1 : R) ^ s * (-1 : R)) *
                  (q ^ (2 * (m + 3) - 1) * q ^ (3 * s ^ 2 + 4 * s + 1)) := by ring
          _ = (-1 : R) ^ (s + 1) * q ^ (3 * (s + 1) ^ 2 + 4 * (s + 1) + 1) := by
                rw [← pow_succ, ← pow_add, hexp2]
      · simp

/-- Bridge identity expressing `Papers.arxiv_2605_15107.finitePentagonalSum` in terms of
`Papers.arxiv_2605_15107.shiftedFinitePentagonalSum` over a field `K` when `q ≠ 0`. -/
theorem finitePentagonalSum_eq_zpow_mul_shifted {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (N : ℕ) :
    finitePentagonalSum N q =
      q ^ (-(N * (N + 1) / 2 : ℤ)) * shiftedFinitePentagonalSum N q := by
  rw [finitePentagonalSum_def, shiftedFinitePentagonalSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast :
      q ^ (-(N * (N + 1) / 2 : ℤ)) *
          ((-1 : K) ^ j * q ^ ((N * (N + 1) + 3 * j ^ 2 + j - 2 * N * j) / 2) *
            QAnalogue.qBinom q (N - j) j) =
        (-1 : K) ^ j *
          (q ^ (-(N * (N + 1) / 2 : ℤ)) * q ^ ((shiftedExp N j : ℕ) : ℤ)) *
          QAnalogue.qBinom q (N - j) j := by
    rw [zpow_natCast]
    dsimp only [shiftedExp]
    ring
  rw [hcast, ← zpow_add₀ hq]
  obtain ⟨a, ha⟩ := (Nat.even_mul_succ_self N).two_dvd
  obtain ⟨b, hb⟩ := three_sq_add_even j
  have hse := shiftedExp_mul_two N j
  have hle := shiftedExp_le N j
  have ha' : (N : ℤ) * (N + 1) = 2 * (a : ℤ) := by exact_mod_cast ha
  have hb' : 3 * (j : ℤ) ^ 2 + j = 2 * (b : ℤ) := by exact_mod_cast hb
  have h2N : (N : ℤ) * (N + 1) / 2 = (a : ℤ) := by
    rw [ha', Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2j : (j : ℤ) * (3 * j + 1 - 2 * N) / 2 = (b : ℤ) - (N : ℤ) * j := by
    rw [show (j : ℤ) * (3 * j + 1 - 2 * N) = 2 * ((b : ℤ) - (N : ℤ) * j) by linarith,
      Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2s : (shiftedExp N j : ℤ) = (a : ℤ) + b - (N : ℤ) * j := by
    have hse' : 2 * (shiftedExp N j : ℤ) =
        (N : ℤ) * (N + 1) + 3 * j ^ 2 + j - 2 * N * j := by zify [hle] at hse; exact hse
    linarith
  have hexp :
      -(N * (N + 1) / 2 : ℤ) + ((shiftedExp N j : ℕ) : ℤ) =
        (j : ℤ) * (3 * j + 1 - 2 * N) / 2 := by
    rw [h2N, h2j, h2s]; ring
  rw [hexp]

/-- Three-step recurrence $D_N(q) = -q^{2 - N} D_{N - 3}(q)$ for
`Papers.arxiv_2605_15107.finitePentagonalSum` over a field `K` when $N \ge 3$ and $q \ne 0$. -/
theorem finitePentagonalSum_rec {K : Type*} [Field K] {N : ℕ} (hN : 3 ≤ N) {q : K} (hq : q ≠ 0) :
    finitePentagonalSum N q = -q ^ (2 - (N : ℤ)) * finitePentagonalSum (N - 3) q := by
  rw [finitePentagonalSum_eq_zpow_mul_shifted hq N, shiftedFinitePentagonalSum_rec hN q,
    finitePentagonalSum_eq_zpow_mul_shifted hq (N - 3)]
  obtain ⟨a, ha⟩ := (Nat.even_mul_succ_self N).two_dvd
  obtain ⟨b, hb⟩ := (Nat.even_mul_succ_self (N - 3)).two_dvd
  have ha' : (N : ℤ) * (N + 1) = 2 * (a : ℤ) := by exact_mod_cast ha
  have hb' : ((N - 3 : ℕ) : ℤ) * (((N - 3 : ℕ) : ℤ) + 1) = 2 * (b : ℤ) := by exact_mod_cast hb
  have hdiva : (N : ℤ) * (N + 1) / 2 = (a : ℤ) := by
    rw [ha', Int.mul_ediv_cancel_left _ (by norm_num)]
  have hdivb : ((N - 3 : ℕ) : ℤ) * (((N - 3 : ℕ) : ℤ) + 1) / 2 = (b : ℤ) := by
    rw [hb', Int.mul_ediv_cancel_left _ (by norm_num)]
  have hexp :
      -(N * (N + 1) / 2 : ℤ) + ((2 * N - 1 : ℕ) : ℤ) =
        (2 - (N : ℤ)) + (-((N - 3 : ℕ) * ((N - 3 : ℕ) + 1) / 2 : ℤ)) := by
    rw [hdiva, hdivb]
    rw [show ((N - 3 : ℕ) : ℤ) = (N : ℤ) - 3 by omega] at hb'
    zify [show 1 ≤ 2 * N by omega]
    linarith
  calc
    q ^ (-(N * (N + 1) / 2 : ℤ)) * (-q ^ (2 * N - 1) * shiftedFinitePentagonalSum (N - 3) q)
        = -(q ^ (-(N * (N + 1) / 2 : ℤ)) * q ^ (((2 * N - 1 : ℕ) : ℤ))) *
            shiftedFinitePentagonalSum (N - 3) q := by rw [zpow_natCast]; ring
    _ = -q ^ (-(N * (N + 1) / 2 : ℤ) + ((2 * N - 1 : ℕ) : ℤ)) *
          shiftedFinitePentagonalSum (N - 3) q := by rw [← zpow_add₀ hq]
    _ = -q ^ ((2 - (N : ℤ)) + (-((N - 3 : ℕ) * ((N - 3 : ℕ) + 1) / 2 : ℤ))) *
          shiftedFinitePentagonalSum (N - 3) q := by rw [hexp]
    _ = -q ^ (2 - (N : ℤ)) *
          (q ^ (-((N - 3 : ℕ) * ((N - 3 : ℕ) + 1) / 2 : ℤ)) *
            shiftedFinitePentagonalSum (N - 3) q) := by rw [zpow_add₀ hq]; ring

/-- Closed-form modulo-3 evaluation of `Papers.arxiv_2605_15107.finitePentagonalSum` over a field
`K` for $q \ne 0$. -/
theorem finitePentagonalSum_eq {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (N : ℕ) :
    finitePentagonalSum N q =
      if N % 3 = 0 then (-1 : K) ^ (N / 3) * q ^ (-(((N / 3 : ℤ) * (3 * (N / 3) - 1)) / 2))
      else if N % 3 = 1 then (-1 : K) ^ (N / 3) * q ^ (-(((N / 3 : ℤ) * (3 * (N / 3) + 1)) / 2))
      else 0 := by
  rw [finitePentagonalSum_eq_zpow_mul_shifted hq N, shiftedFinitePentagonalSum_eq N q]
  set s := N / 3
  have hN3 : (N : ℤ) / 3 = (s : ℤ) := by dsimp only [s]; omega
  obtain ⟨a, ha⟩ := (Nat.even_mul_succ_self N).two_dvd
  have hdivN : (N : ℤ) * (N + 1) / 2 = (a : ℤ) := by
    have ha' : (N : ℤ) * (N + 1) = 2 * (a : ℤ) := by exact_mod_cast ha
    rw [ha', Int.mul_ediv_cancel_left _ (by norm_num)]
  split_ifs with h0 h1
  · have hN : (N : ℤ) = 3 * (s : ℤ) := by exact_mod_cast show N = 3 * s by omega
    have hmul :
        q ^ (-(N * (N + 1) / 2 : ℤ)) * ((-1 : K) ^ s * q ^ (3 * s ^ 2 + 2 * s)) =
          (-1 : K) ^ s * (q ^ (-(N * (N + 1) / 2 : ℤ)) * q ^ ((3 * s ^ 2 + 2 * s : ℕ) : ℤ)) := by
      rw [zpow_natCast]; ring
    rw [hmul, ← zpow_add₀ hq]
    congr 2
    have h2 : ∃ b : ℤ, (s : ℤ) * (3 * (s : ℤ) - 1) = 2 * b := by
      rcases Int.even_or_odd (s : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (3 * s - 1), by rw [hm]; ring⟩
      · exact ⟨s * (3 * m + 1), by rw [hm]; ring⟩
    obtain ⟨b, hb⟩ := h2
    have ha' : (N : ℤ) * (N + 1) = 2 * (a : ℤ) := by exact_mod_cast ha
    have hN_mul : (N : ℤ) * (N + 1) = 3 * (s : ℤ) * (3 * (s : ℤ) + 1) := by rw [hN]
    rw [hdivN, hN3, hb, Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast; linarith
  · have hN : (N : ℤ) = 3 * (s : ℤ) + 1 := by exact_mod_cast show N = 3 * s + 1 by omega
    have hmul :
        q ^ (-(N * (N + 1) / 2 : ℤ)) * ((-1 : K) ^ s * q ^ (3 * s ^ 2 + 4 * s + 1)) =
          (-1 : K) ^ s *
            (q ^ (-(N * (N + 1) / 2 : ℤ)) * q ^ ((3 * s ^ 2 + 4 * s + 1 : ℕ) : ℤ)) := by
      rw [zpow_natCast]; ring
    rw [hmul, ← zpow_add₀ hq]
    congr 2
    have h2 : ∃ b : ℤ, (s : ℤ) * (3 * (s : ℤ) + 1) = 2 * b := by
      rcases Int.even_or_odd (s : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (3 * s + 1), by rw [hm]; ring⟩
      · exact ⟨s * (3 * m + 2), by rw [hm]; ring⟩
    obtain ⟨b, hb⟩ := h2
    have ha' : (N : ℤ) * (N + 1) = 2 * (a : ℤ) := by exact_mod_cast ha
    have hN_mul : (N : ℤ) * (N + 1) = (3 * (s : ℤ) + 1) * (3 * (s : ℤ) + 2) := by rw [hN]; ring
    rw [hdivN, hN3, hb, Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast; linarith
  · simp

end FinitePentagonal

/-! ### Tail evaluation for the conjugate Bailey pair -/

section TailNormed

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma summable_norm_choose_two_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    Summable fun k : ℕ ↦ ‖q‖ ^ (k.choose 2) * ‖w‖ ^ k := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖q‖ ^ k * ‖w‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖w‖
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
  have hnn : 0 ≤ ‖q‖ ^ (k.choose 2) * ‖w‖ ^ k := by positivity
  have hnn1 : 0 ≤ ‖q‖ ^ ((k + 1).choose 2) * ‖w‖ ^ (k + 1) := by positivity
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, hch, pow_add, pow_succ]
  calc
    ‖q‖ ^ (k.choose 2) * ‖q‖ ^ k * (‖w‖ ^ k * ‖w‖)
        = (‖q‖ ^ k * ‖w‖) * (‖q‖ ^ (k.choose 2) * ‖w‖ ^ k) := by ring
    _ ≤ (1 / 2) * (‖q‖ ^ (k.choose 2) * ‖w‖ ^ k) := mul_le_mul_of_nonneg_right hk.le hnn

/-- Absolute summability of the right-hand side of the tail evaluation identity for
$\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem summable_norm_tail_rhs {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun s : ℕ ↦
      ‖(-1 : 𝕜) ^ s * z ^ (3 * s) * q ^ (3 * s ^ 2 + 2 * s) * (1 + z * q ^ (2 * s + 1))‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
    ((summable_norm_choose_two_mul_pow hq (z ^ 3)).mul_left (1 + ‖z‖))
  have hfac : ‖1 + z * q ^ (2 * s + 1)‖ ≤ 1 + ‖z‖ := by
    refine (norm_add_le (1 : 𝕜) (z * q ^ (2 * s + 1))).trans ?_
    rw [norm_one, norm_mul, norm_pow]
    have hqpow : ‖q‖ ^ (2 * s + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    linarith [mul_le_of_le_one_right (norm_nonneg z) hqpow]
  have hqpow : ‖q‖ ^ (3 * s ^ 2 + 2 * s) ≤ ‖q‖ ^ s.choose 2 := by
    refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
    rw [Nat.choose_two_right]
    have hs_le : s * (s - 1) ≤ s ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left s (Nat.sub_le s 1)
    exact (Nat.div_le_self _ 2).trans (by nlinarith)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    norm_pow]
  calc
    ‖z‖ ^ (3 * s) * ‖q‖ ^ (3 * s ^ 2 + 2 * s) * ‖1 + z * q ^ (2 * s + 1)‖
        ≤ ‖z ^ 3‖ ^ s * ‖q‖ ^ s.choose 2 * (1 + ‖z‖) := by
          rw [norm_pow, ← pow_mul, mul_comm 3 s]
          gcongr
    _ = (1 + ‖z‖) * (‖q‖ ^ s.choose 2 * ‖z ^ 3‖ ^ s) := by ring

private lemma norm_pow_tailExp_le {q : 𝕜} (hq : ‖q‖ < 1) (j v : ℕ) :
    ‖q‖ ^ ((3 * j ^ 2 + 3 * j + v ^ 2 + 2 * j * v + v) / 2) ≤
      ‖q‖ ^ j.choose 2 * ‖q‖ ^ v.choose 2 := by
  rw [← pow_add]
  refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
  obtain ⟨a, ha⟩ := (Nat.even_mul_pred_self j).two_dvd
  obtain ⟨b, hb⟩ := (Nat.even_mul_pred_self v).two_dvd
  rw [Nat.choose_two_right, Nat.choose_two_right, ha, hb,
    Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
  have hj_le : j * (j - 1) ≤ j ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left j (Nat.sub_le j 1)
  have hv_le : v * (v - 1) ≤ v ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left v (Nat.sub_le v 1)
  have h2 : 2 * (a + b) ≤ 3 * j ^ 2 + 3 * j + v ^ 2 + 2 * j * v + v := by nlinarith
  omega

end TailNormed

section TailCompleteNormed

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Specialized Euler expansion $(-z q^{k + 1}; q)_\infty =
\sum_{v = 0}^\infty \frac{z^v q^{v (k + 1) + v (v - 1) / 2}}{(q; q)_v}$ for $\lVert q \rVert < 1$
over any complete normed field `𝕜`. -/
theorem hasSum_euler_tail_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) (k : ℕ) :
    HasSum (fun v : ℕ ↦ z ^ v * q ^ (v * (k + 1) + v * (v - 1) / 2) / TauCeti.qPochhammer q q v)
      (TauCeti.qPochhammerInf (-z * q ^ (k + 1)) q) := by
  refine (QCalculus.hasSum_euler_qPochhammerInf hq (-z * q ^ (k + 1))).congr_fun fun v ↦ ?_
  have hsign : (-1 : 𝕜) ^ v * (-1 : 𝕜) ^ v = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [Nat.choose_two_right]
  refine Eq.symm ?_
  calc
    (-1 : 𝕜) ^ v * q ^ (v * (v - 1) / 2) * (-z * q ^ (k + 1)) ^ v / TauCeti.qPochhammer q q v
        = (-1 : 𝕜) ^ v * q ^ (v * (v - 1) / 2) * ((-1 : 𝕜) * (z * q ^ (k + 1))) ^ v /
            TauCeti.qPochhammer q q v := by
          rw [show -z * q ^ (k + 1) = (-1 : 𝕜) * (z * q ^ (k + 1)) by ring]
    _ = ((-1 : 𝕜) ^ v * (-1 : 𝕜) ^ v) * z ^ v *
          (q ^ ((k + 1) * v) * q ^ (v * (v - 1) / 2)) / TauCeti.qPochhammer q q v := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
    _ = z ^ v * q ^ (v * (k + 1) + v * (v - 1) / 2) / TauCeti.qPochhammer q q v := by
          rw [hsign, one_mul, ← pow_add, mul_comm (k + 1) v]

/-- Absolute summability of the left-hand side of the tail evaluation identity for
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem summable_norm_tail_lhs {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦
      ‖q ^ k * TauCeti.qPochhammer (z ^ 2 * q ^ (k + 1)) q k *
        TauCeti.qPochhammerInf (-z * q ^ (k + 1)) q / TauCeti.qPochhammer q q k‖ := by
  have hqinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let C : ℝ := Real.exp (‖z ^ 2‖ / (1 - ‖q‖)) * ((1 + ‖z‖) * Real.exp (‖z‖ / (1 - ‖q‖))) *
    ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
  have hq1 : ‖q ^ (k + 1)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have h1 : ‖TauCeti.qPochhammer (z ^ 2 * q ^ (k + 1)) q k‖ ≤ Real.exp (‖z ^ 2‖ / (1 - ‖q‖)) := by
    refine (QCalculus.norm_qPochhammer_le_exp (z ^ 2 * q ^ (k + 1)) hq k).trans ?_
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq).le)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hq1
  have h2 : ‖TauCeti.qPochhammerInf (-z * q ^ (k + 1)) q‖ ≤
      (1 + ‖z‖) * Real.exp (‖z‖ / (1 - ‖q‖)) := by
    refine (TauCeti.norm_qPochhammerInf_le hq (-z * q ^ (k + 1))).trans ?_
    have hzpow : ‖-z * q ^ (k + 1)‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_neg]
      exact mul_le_of_le_one_right (norm_nonneg z) hq1
    have hsub : ‖1 - (-z * q ^ (k + 1))‖ ≤ 1 + ‖z‖ := by
      refine (norm_sub_le (1 : 𝕜) (-z * q ^ (k + 1))).trans ?_
      rw [norm_one]
      linarith
    have hexp : ‖q‖ * ‖-z * q ^ (k + 1)‖ / (1 - ‖q‖) ≤ ‖z‖ / (1 - ‖q‖) := by
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq).le
      exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans hzpow
    exact mul_le_mul hsub (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by positivity)
  have h3 : ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤
      (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ :=
    QCalculus.norm_inv_qPochhammer_le hq hqinf k
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
  calc
    ‖q‖ ^ k * ‖TauCeti.qPochhammer (z ^ 2 * q ^ (k + 1)) q k‖ *
        ‖TauCeti.qPochhammerInf (-z * q ^ (k + 1)) q‖ * ‖(TauCeti.qPochhammer q q k)⁻¹‖
        ≤ ‖q‖ ^ k * Real.exp (‖z ^ 2‖ / (1 - ‖q‖)) *
            ((1 + ‖z‖) * Real.exp (‖z‖ / (1 - ‖q‖))) *
            ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) := by
          gcongr
    _ = C * ‖q‖ ^ k := by dsimp only [C]; ring

private noncomputable def tailTripleTerm (q z : 𝕜) (j ℓ v : ℕ) : 𝕜 :=
  (-1 : 𝕜) ^ j * z ^ (2 * j + v) *
    q ^ (ℓ * (j + v + 1) + (3 * j ^ 2 + 3 * j + v ^ 2 + 2 * j * v + v) / 2) /
      (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q ℓ * TauCeti.qPochhammer q q v)

private lemma tailTripleExp_even (j v : ℕ) :
    ∃ c : ℕ, 3 * j ^ 2 + 3 * j + v ^ 2 + 2 * j * v + v = 2 * c := by
  have h1 : ∃ a : ℕ, 3 * j ^ 2 + 3 * j = 2 * a := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨6 * m ^ 2 + 3 * m, by ring⟩
    · exact ⟨6 * m ^ 2 + 9 * m + 3, by ring⟩
  have h2 : ∃ b : ℕ, v ^ 2 + v = 2 * b := by
    obtain ⟨b, hb⟩ := (Nat.even_mul_succ_self v).two_dvd
    exact ⟨b, by linarith⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a + b + j * v, by linarith⟩

private lemma tailTripleExp_eq {k j v : ℕ} (hjk : j ≤ k) :
    k + j.choose 2 + (k + 1) * j + (v * (k + 1) + v * (v - 1) / 2) =
      (k - j) * (j + v + 1) + (3 * j ^ 2 + 3 * j + v ^ 2 + 2 * j * v + v) / 2 := by
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [Nat.add_sub_cancel_left]
  obtain ⟨a, ha⟩ := (Nat.even_mul_pred_self j).two_dvd
  obtain ⟨b, hb⟩ := (Nat.even_mul_pred_self v).two_dvd
  obtain ⟨c, hc⟩ := tailTripleExp_even j v
  rw [Nat.choose_two_right, ha, hb, hc, Nat.mul_div_right _ (by omega),
    Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
  refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) ?_
  have ha' : j ^ 2 = 2 * a + j := by
    cases j with
    | zero => simp at ha; simp [ha]
    | succ m =>
      simp only [Nat.add_sub_cancel] at ha
      nlinarith
  have hb' : v ^ 2 = 2 * b + v := by
    cases v with
    | zero => simp at hb; simp [hb]
    | succ m =>
      simp only [Nat.add_sub_cancel] at hb
      nlinarith
  have hc' : 2 * c = 3 * (2 * a + j) + 3 * j + (2 * b + v) + 2 * j * v + v := by
    rw [← ha', ← hb', ← hc]
  nlinarith

private lemma tailTripleTerm_summable {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun p : (ℕ × ℕ) × ℕ ↦ tailTripleTerm q z p.1.1 p.1.2 p.2 := by
  have hqinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let B : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hB : 0 ≤ B := by positivity
  have hf12 : Summable fun p : ℕ × ℕ ↦
      (‖q‖ ^ p.1.choose 2 * ‖z ^ 2‖ ^ p.1) * ‖q‖ ^ p.2 :=
    (summable_norm_choose_two_mul_pow hq (z ^ 2)).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hf123 : Summable fun p : (ℕ × ℕ) × ℕ ↦
      ((‖q‖ ^ p.1.1.choose 2 * ‖z ^ 2‖ ^ p.1.1) * ‖q‖ ^ p.1.2) *
        (‖q‖ ^ p.2.choose 2 * ‖z‖ ^ p.2) :=
    hf12.mul_of_nonneg (summable_norm_choose_two_mul_pow hq z)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_norm_bounded (hf123.mul_left (B ^ 3)) fun p ↦ ?_
  obtain ⟨⟨j, ℓ⟩, v⟩ := p
  dsimp only
  have hj_inv := QCalculus.norm_inv_qPochhammer_le hq hqinf j
  have hl_inv := QCalculus.norm_inv_qPochhammer_le hq hqinf ℓ
  have hv_inv := QCalculus.norm_inv_qPochhammer_le hq hqinf v
  have hql : ‖q‖ ^ (ℓ * (j + v + 1)) ≤ ‖q‖ ^ ℓ :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right ℓ (by omega))
  have hqjv := norm_pow_tailExp_le hq j v
  rw [tailTripleTerm, div_eq_mul_inv, mul_inv, mul_inv, pow_add q (ℓ * (j + v + 1)) _,
    pow_add z (2 * j) v, pow_mul z 2 j]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [← norm_pow z 2]
  calc
    ‖z ^ 2‖ ^ j * ‖z‖ ^ v *
        (‖q‖ ^ (ℓ * (j + v + 1)) * ‖q‖ ^ ((3 * j ^ 2 + 3 * j + v ^ 2 + 2 * j * v + v) / 2)) *
        (‖(TauCeti.qPochhammer q q j)⁻¹‖ * ‖(TauCeti.qPochhammer q q ℓ)⁻¹‖ *
          ‖(TauCeti.qPochhammer q q v)⁻¹‖)
        ≤ ‖z ^ 2‖ ^ j * ‖z‖ ^ v *
            (‖q‖ ^ ℓ * (‖q‖ ^ j.choose 2 * ‖q‖ ^ v.choose 2)) * (B * B * B) := by
          gcongr
    _ = B ^ 3 * (((‖q‖ ^ j.choose 2 * ‖z ^ 2‖ ^ j) * ‖q‖ ^ ℓ) *
          (‖q‖ ^ v.choose 2 * ‖z‖ ^ v)) := by ring

private lemma tail_lhs_term_eq {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) (k : ℕ) :
    q ^ k * TauCeti.qPochhammer (z ^ 2 * q ^ (k + 1)) q k *
        TauCeti.qPochhammerInf (-z * q ^ (k + 1)) q / TauCeti.qPochhammer q q k =
      ∑ j ∈ Finset.range (k + 1), ∑' v : ℕ, tailTripleTerm q z j (k - j) v := by
  rw [QCalculus.qPochhammer_eq_sum_qBinom (z ^ 2 * q ^ (k + 1)) q k,
    ← (hasSum_euler_tail_qPochhammerInf hq z k).tsum_eq,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [← tsum_mul_left, ← tsum_div_const]
  refine tsum_congr fun v ↦ ?_
  have hqbin : QAnalogue.qBinom q k j / TauCeti.qPochhammer q q k =
      1 / (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (k - j)) := by
    have hqk : TauCeti.qPochhammer q q k ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hjk]
    field_simp [hqk]
  calc
    q ^ k * ((-1 : 𝕜) ^ j * q ^ j.choose 2 * QAnalogue.qBinom q k j *
        (z ^ 2 * q ^ (k + 1)) ^ j) *
        (z ^ v * q ^ (v * (k + 1) + v * (v - 1) / 2) / TauCeti.qPochhammer q q v) /
        TauCeti.qPochhammer q q k
        = (-1 : 𝕜) ^ j * (z ^ (2 * j) * z ^ v) *
            (q ^ k * q ^ j.choose 2 * q ^ ((k + 1) * j) * q ^ (v * (k + 1) + v * (v - 1) / 2)) *
            (QAnalogue.qBinom q k j / TauCeti.qPochhammer q q k) / TauCeti.qPochhammer q q v := by
          rw [mul_pow, ← pow_mul z 2 j, ← pow_mul q (k + 1) j]; ring
    _ = tailTripleTerm q z j (k - j) v := by
          rw [hqbin, ← pow_add, ← pow_add, ← pow_add, ← pow_add, tailTripleExp_eq hjk,
            tailTripleTerm]
          ring

private lemma tailDoubleTerm_summable {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun p : ℕ × ℕ ↦
      (-1 : 𝕜) ^ p.1 * z ^ (2 * p.1 + p.2) *
        q ^ ((3 * p.1 ^ 2 + 3 * p.1 + p.2 ^ 2 + 2 * p.1 * p.2 + p.2) / 2) *
        QAnalogue.qBinom q (p.1 + p.2) p.1 := by
  have hqinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let B : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let C : ℝ := Real.exp (‖q‖ / (1 - ‖q‖)) * B ^ 2
  have hB : 0 ≤ B := by positivity
  have hf12 : Summable fun p : ℕ × ℕ ↦
      (‖q‖ ^ p.1.choose 2 * ‖z ^ 2‖ ^ p.1) * (‖q‖ ^ p.2.choose 2 * ‖z‖ ^ p.2) :=
    (summable_norm_choose_two_mul_pow hq (z ^ 2)).mul_of_nonneg
      (summable_norm_choose_two_mul_pow hq z) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_norm_bounded (hf12.mul_left C) fun p ↦ ?_
  obtain ⟨j, v⟩ := p
  dsimp only
  have hqbin : ‖QAnalogue.qBinom q (j + v) j‖ ≤ C := by
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Nat.le_add_right j v),
      Nat.add_sub_cancel_left, div_eq_mul_inv, mul_inv, norm_mul, norm_mul]
    have hnum := QCalculus.norm_qPochhammer_le_exp q hq (j + v)
    have hj_inv := QCalculus.norm_inv_qPochhammer_le hq hqinf j
    have hv_inv := QCalculus.norm_inv_qPochhammer_le hq hqinf v
    calc
      ‖TauCeti.qPochhammer q q (j + v)‖ *
          (‖(TauCeti.qPochhammer q q j)⁻¹‖ * ‖(TauCeti.qPochhammer q q v)⁻¹‖)
          ≤ Real.exp (‖q‖ / (1 - ‖q‖)) * (B * B) := by gcongr
      _ = C := by dsimp only [C]; ring
  have hqjv := norm_pow_tailExp_le hq j v
  rw [pow_add z (2 * j) v, pow_mul z 2 j]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [← norm_pow z 2]
  calc
    ‖z ^ 2‖ ^ j * ‖z‖ ^ v * ‖q‖ ^ ((3 * j ^ 2 + 3 * j + v ^ 2 + 2 * j * v + v) / 2) *
        ‖QAnalogue.qBinom q (j + v) j‖
        ≤ ‖z ^ 2‖ ^ j * ‖z‖ ^ v * (‖q‖ ^ j.choose 2 * ‖q‖ ^ v.choose 2) * C := by gcongr
    _ = C * ((‖q‖ ^ j.choose 2 * ‖z ^ 2‖ ^ j) * (‖q‖ ^ v.choose 2 * ‖z‖ ^ v)) := by ring

private lemma summable_tail_shifted_and_eq {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable (fun N : ℕ ↦ z ^ N * shiftedFinitePentagonalSum N q) ∧
      (∑' j : ℕ, ∑' v : ℕ,
        (-1 : 𝕜) ^ j * z ^ (2 * j + v) *
          q ^ ((3 * j ^ 2 + 3 * j + v ^ 2 + 2 * j * v + v) / 2) *
          QAnalogue.qBinom q (j + v) j) =
        ∑' N : ℕ, z ^ N * shiftedFinitePentagonalSum N q := by
  let K : ℕ → ℕ → 𝕜 := fun j v ↦
    (-1 : 𝕜) ^ j * z ^ (2 * j + v) *
      q ^ ((3 * j ^ 2 + 3 * j + v ^ 2 + 2 * j * v + v) / 2) *
      QAnalogue.qBinom q (j + v) j
  have hK : Summable fun p : ℕ × ℕ ↦ K p.1 p.2 := tailDoubleTerm_summable hq z
  let M : ℕ × ℕ → 𝕜 := fun p ↦ if 2 * p.2 ≤ p.1 then K p.2 (p.1 - 2 * p.2) else 0
  let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (2 * p.1 + p.2, p.1)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨j₁, v₁⟩ ⟨j₂, v₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext h.2 (by omega)
  have hM_φ : ∀ p : ℕ × ℕ, M (φ p) = K p.1 p.2 := fun ⟨j, v⟩ ↦ by
    dsimp only [M, φ]
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  have hM_supp : ∀ q, q ∉ Set.range φ → M q = 0 := by
    rintro ⟨N, j⟩ hne
    by_cases h : 2 * j ≤ N
    · exact (hne ⟨(j, N - 2 * j), Prod.ext (by dsimp only [φ]; omega) rfl⟩).elim
    · exact ite_eq_right_iff.mpr fun h' ↦ (h h').elim
  have hM : Summable M := (hφ_inj.summable_iff hM_supp).mp (hK.congr fun p ↦ (hM_φ p).symm)
  have hrow : ∀ N : ℕ, (∑' j : ℕ, M (N, j)) = z ^ N * shiftedFinitePentagonalSum N q := by
    intro N
    rw [tsum_eq_sum (s := Finset.range (N / 2 + 1))]
    · rw [shiftedFinitePentagonalSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : 2 * j ≤ N := by
        have := Finset.mem_range.mp hj
        omega
      dsimp only [M, K]
      simp only [hjN, ↓reduceIte]
      rw [show 2 * j + (N - 2 * j) = N by omega, show j + (N - 2 * j) = N - j by omega]
      have hexp :
          (3 * j ^ 2 + 3 * j + (N - 2 * j) ^ 2 + 2 * j * (N - 2 * j) + (N - 2 * j)) / 2 =
            (N * (N + 1) + 3 * j ^ 2 + j - 2 * N * j) / 2 := by
        congr 1
        have hle := shiftedExp_le N j
        zify [hjN, hle]
        ring
      rw [hexp]
      ring
    · intro j hj
      rw [Finset.mem_range, not_lt] at hj
      exact ite_eq_right_iff.mpr fun h ↦ by omega
  refine ⟨(hM.hasSum.prod_fiberwise fun N ↦ (hM.prod_factor N).hasSum).summable.congr hrow, ?_⟩
  rw [← hK.tsum_prod, ← (hφ_inj.tsum_eq (fun p hp ↦ by_contra fun h ↦ hp (hM_supp p h))).symm.trans
    (tsum_congr hM_φ), hM.tsum_prod]
  exact tsum_congr hrow

/-- Series expansion of the conjugate Bailey tail in powers of $z$ with coefficients
$q^{N(N + 1)/2} D_N(q)$ for $\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem tsum_tail_eq_tsum_shiftedFinitePentagonalSum {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    TauCeti.qPochhammerInf q q *
        ∑' k : ℕ, q ^ k * TauCeti.qPochhammer (z ^ 2 * q ^ (k + 1)) q k *
          TauCeti.qPochhammerInf (-z * q ^ (k + 1)) q / TauCeti.qPochhammer q q k =
      ∑' N : ℕ, z ^ N * shiftedFinitePentagonalSum N q := by
  have hF : Summable fun p : (ℕ × ℕ) × ℕ ↦ tailTripleTerm q z p.1.1 p.1.2 p.2 :=
    tailTripleTerm_summable hq z
  have hF_assoc : Summable fun p : ℕ × (ℕ × ℕ) ↦ tailTripleTerm q z p.1 p.2.1 p.2.2 :=
    (Equiv.prodAssoc ℕ ℕ ℕ).summable_iff.mp hF
  have hF_tri : Summable fun p : ℕ × ℕ ↦ ∑' v : ℕ, tailTripleTerm q z p.1 p.2 v :=
    (hF.hasSum.prod_fiberwise fun p ↦ (hF.prod_factor p).hasSum).summable
  have htri :
      (∑' k : ℕ, q ^ k * TauCeti.qPochhammer (z ^ 2 * q ^ (k + 1)) q k *
          TauCeti.qPochhammerInf (-z * q ^ (k + 1)) q / TauCeti.qPochhammer q q k) =
        ∑' j : ℕ, ∑' ℓ : ℕ, ∑' v : ℕ, tailTripleTerm q z j ℓ v := by
    let H : ℕ → ℕ → 𝕜 := fun k j ↦ ∑' v : ℕ, if j ≤ k then tailTripleTerm q z j (k - j) v else 0
    have hH_sum : Summable fun p : ℕ × ℕ ↦ H (p.1 + p.2) p.1 :=
      hF_tri.congr fun p ↦ by
        dsimp only [H]
        exact tsum_congr fun v ↦ by
          simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    have hLHS :
        (∑' k : ℕ, q ^ k * TauCeti.qPochhammer (z ^ 2 * q ^ (k + 1)) q k *
            TauCeti.qPochhammerInf (-z * q ^ (k + 1)) q / TauCeti.qPochhammer q q k) =
          ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), H k j := by
      refine tsum_congr fun k ↦ (tail_lhs_term_eq hq z k).trans (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      dsimp only [H]
      exact tsum_congr fun v ↦ by simp only [hjk, ↓reduceIte]
    rw [hLHS, QCalculus.tsum_range_triangular hH_sum]
    refine tsum_congr fun j ↦ tsum_congr fun ℓ ↦ ?_
    dsimp only [H]
    exact tsum_congr fun v ↦ by
      simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  have hswap :
      TauCeti.qPochhammerInf q q *
          (∑' j : ℕ, ∑' ℓ : ℕ, ∑' v : ℕ, tailTripleTerm q z j ℓ v) =
        ∑' j : ℕ, ∑' v : ℕ,
          (-1 : 𝕜) ^ j * z ^ (2 * j + v) *
            q ^ ((3 * j ^ 2 + 3 * j + v ^ 2 + 2 * j * v + v) / 2) *
            QAnalogue.qBinom q (j + v) j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hFj : Summable fun p : ℕ × ℕ ↦ tailTripleTerm q z j p.1 p.2 := hF_assoc.prod_factor j
    rw [← Summable.tsum_comm (f := fun ℓ v ↦ tailTripleTerm q z j ℓ v) hFj, ← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    have hql_lt : ‖q ^ (j + v + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    have hl_sum :
        (∑' ℓ : ℕ, tailTripleTerm q z j ℓ v) =
          ((-1 : 𝕜) ^ j * z ^ (2 * j + v) *
              q ^ ((3 * j ^ 2 + 3 * j + v ^ 2 + 2 * j * v + v) / 2) /
                (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q v)) *
            (1 / TauCeti.qPochhammerInf (q ^ (j + v + 1)) q) := by
      rw [← QCalculus.tsum_inv_qPochhammer_mul_pow hq hql_lt, ← tsum_mul_left]
      refine tsum_congr fun ℓ ↦ ?_
      rw [tailTripleTerm, ← pow_mul, mul_comm (j + v + 1) ℓ, pow_add q]
      ring
    rw [hl_sum]
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (j + v)
    rw [← pow_succ' q (j + v)] at hfac
    have hinf_ne : TauCeti.qPochhammerInf (q ^ (j + v + 1)) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hql_lt
    have hj_ne : TauCeti.qPochhammer q q j ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
    have hv_ne : TauCeti.qPochhammer q q v ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq v
    rw [hfac, QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Nat.le_add_right j v),
      Nat.add_sub_cancel_left]
    field_simp [hinf_ne, hj_ne, hv_ne]
  rw [htri, hswap]
  exact (summable_tail_shifted_and_eq hq z).2

private def modThreeEquiv : ℕ × Fin 3 ≃ ℕ where
  toFun p := 3 * p.1 + p.2
  invFun n := (n / 3, ⟨n % 3, Nat.mod_lt n (by omega)⟩)
  left_inv := fun ⟨s, i⟩ ↦
    Prod.ext (by dsimp only; have hi := i.isLt; omega)
      (Fin.ext (by dsimp only; have hi := i.isLt; omega))
  right_inv n := by dsimp only; omega

/-- Tail evaluation for the conjugate Bailey pair: for $\lVert q \rVert < 1$ over
any complete normed field `𝕜`,
$(q; q)_\infty \sum_{k = 0}^\infty \frac{q^k (z^2 q^{k + 1}; q)_k (-z q^{k + 1}; q)_\infty}
{(q; q)_k} = \sum_{s = 0}^\infty (-1)^s z^{3 s} q^{3 s^2 + 2 s} (1 + z q^{2 s + 1})$. -/
theorem tsum_tail_eq {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    TauCeti.qPochhammerInf q q *
        ∑' k : ℕ, q ^ k * TauCeti.qPochhammer (z ^ 2 * q ^ (k + 1)) q k *
          TauCeti.qPochhammerInf (-z * q ^ (k + 1)) q / TauCeti.qPochhammer q q k =
      ∑' s : ℕ,
        (-1 : 𝕜) ^ s * z ^ (3 * s) * q ^ (3 * s ^ 2 + 2 * s) * (1 + z * q ^ (2 * s + 1)) := by
  rw [tsum_tail_eq_tsum_shiftedFinitePentagonalSum hq z]
  let T : ℕ → 𝕜 := fun N ↦ z ^ N * shiftedFinitePentagonalSum N q
  have hT : Summable T := (summable_tail_shifted_and_eq hq z).1
  have hT' : Summable fun p : ℕ × Fin 3 ↦ T (modThreeEquiv p) :=
    modThreeEquiv.summable_iff.mpr hT
  rw [← modThreeEquiv.tsum_eq T, hT'.tsum_prod]
  refine tsum_congr fun s ↦ ?_
  rw [tsum_fintype, Fin.sum_univ_three]
  dsimp only [T, modThreeEquiv, Equiv.coe_fn_mk]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
  rw [shiftedFinitePentagonalSum_eq (3 * s) q, shiftedFinitePentagonalSum_eq (3 * s + 1) q,
    shiftedFinitePentagonalSum_eq (3 * s + 2) q]
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 3),
    show (3 * s + 1) % 3 = 1 by omega, show (3 * s + 1) / 3 = s by omega,
    show (3 * s + 2) % 3 = 2 by omega, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    mul_zero, add_zero]
  rw [pow_succ z (3 * s), show 3 * s ^ 2 + 4 * s + 1 = (3 * s ^ 2 + 2 * s) + (2 * s + 1) by omega,
    pow_add q]
  ring

/-- `HasSum` formulation of `Papers.arxiv_2605_15107.tsum_tail_eq` for the conjugate Bailey pair
over any complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem hasSum_tail {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    HasSum
      (fun k : ℕ ↦
        TauCeti.qPochhammerInf q q *
          (q ^ k * TauCeti.qPochhammer (z ^ 2 * q ^ (k + 1)) q k *
            TauCeti.qPochhammerInf (-z * q ^ (k + 1)) q / TauCeti.qPochhammer q q k))
      (∑' s : ℕ,
        (-1 : 𝕜) ^ s * z ^ (3 * s) * q ^ (3 * s ^ 2 + 2 * s) * (1 + z * q ^ (2 * s + 1))) := by
  rw [← tsum_tail_eq hq z]
  exact (summable_norm_tail_lhs hq z).of_norm.hasSum.mul_left (TauCeti.qPochhammerInf q q)

/-- `HasSum` formulation for the right-hand side of `Papers.arxiv_2605_15107.tsum_tail_eq` over
any complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem hasSum_tail_rhs {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    HasSum
      (fun s : ℕ ↦
        (-1 : 𝕜) ^ s * z ^ (3 * s) * q ^ (3 * s ^ 2 + 2 * s) * (1 + z * q ^ (2 * s + 1)))
      (TauCeti.qPochhammerInf q q *
        ∑' k : ℕ, q ^ k * TauCeti.qPochhammer (z ^ 2 * q ^ (k + 1)) q k *
          TauCeti.qPochhammerInf (-z * q ^ (k + 1)) q / TauCeti.qPochhammer q q k) := by
  rw [tsum_tail_eq hq z]
  exact (summable_norm_tail_rhs hq z).of_norm.hasSum

end TailCompleteNormed

end Papers.arxiv_2605_15107
