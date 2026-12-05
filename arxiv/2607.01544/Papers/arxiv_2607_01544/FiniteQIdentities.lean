module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Seewoo Lee, Ken Ono, "Formalized
   $q$-series: The Rogers-Ramanujan Identities and Beyond", arXiv:2607.01544,
   https://arxiv.org/abs/2607.01544. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.GroupWithZero.Units.Basic

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Finite $q$-Identities, Denominator-Cleared $q$-Pfaff--Saalschütz, and Algebraic Bailey Pairs

Purely algebraic finite $q$-series identities and Bailey-pair machinery over arbitrary commutative
rings (and semirings where applicable), built on `QAnalogue.{qInt,qFactorial,qBinom,qPochhammer}`
and `Ring.inverse`.

## Main declarations

- `map_qInt`, `map_qFactorial`, `map_qBinom`, `map_qPochhammer`: `RingHomClass` functoriality.
- `qBinomPrintedTypo`, `qBinomPrintedTypo_fails_qBinomial_theorem`: display-typo witness.
- `qPochhammer_eq_sum_qBinom`, `qPochhammer_mul_eq_sum_qBinom`, `qBinom_mul`,
  `qBinom_mul_qPochhammer_mul_qPochhammer`, `qPochhammer_mul_qPochhammer_eq_qPochhammer_mul_qBinom`,
  `sum_qBinom_mul_qPochhammer_eq_qPochhammer_mul`, `qPfaffSaalschutz_denom_cleared`.
- `IsBaileyPair`, `isBaileyPair_def`, `isBaileyPair_iff`, `isBaileyPair_iff_div`,
  `qBinom_qPochhammer_sum`, `qBaileyLemma`, `qBaileyLemma_limit`.
- `rrAlpha₁`, `rrAlpha₂`, `rrBeta`, `rrAlphaT₁`, `rrAlphaT₂`, `rrBetaT` (`rrAlpha₂_def`,
  `rrAlphaT₁_def`, `rrAlphaT₂_def`, `rrBetaT_def`), `isBaileyPair_rrAlpha₁_rrBeta`,
  `isBaileyPair_rrAlpha₂_rrBeta`, `isBaileyPair_rrAlphaT₁_rrBetaT`,
  `isBaileyPair_rrAlphaT₂_rrBetaT`.

## Source correspondence

- `main.tex` (`arXiv:2607.01544`):
  - §3.2 (L631–699): functoriality, `qBinomPrintedTypo_fails_qBinomial_theorem`.
  - §3.4 (L805–920): `lem:binom-thm`, `lem:binomial_cauchy`, `lem:binomial_mul`,
    `lem:binomial_cauchy_2`.
  - §3.5 (L1226–1254): `thm:qPS-cleared` (`qPfaffSaalschutz_denom_cleared`), L1251.
  - §3.6 (L1260–1304, 1360–1383, 1407–1426): `IsBaileyPair`, `lem:q-bailey`, `lem:bailey-limit-1`,
    `lem:binomial-aux-1`.
  - §5.1–§5.2 (L1676–1765, 1797–1814): `thm:RR1-bailey-pair`, `thm:RR2-bailey-pair`, shifted pairs.

## Formalization Notes

- In `main.tex` (L643, `arXiv:2607.01544`), the displayed recursion
  for $q$-binomial coefficients prints $\binom{0}{k+1}_q := 1$, whereas L668 uses `0`.
  `qBinomPrintedTypo_fails_qBinomial_theorem` shows the printed base case `1` fails the
  $q$-binomial theorem over $\mathbb{Z}$ at $a = 1$, $q = 1$, $n = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2607_01544

open Finset (range)
open QAnalogue (qInt qFactorial qBinom qPochhammer polyQFactorial polyQBinom polyQPochhammer)
open scoped Polynomial

/-! ### Part A: Functoriality of Finite $q$-Objects and Display-Typo Witness -/

/-- Every ring homomorphism between semirings preserves $q$-integers $[n]_q$. -/
theorem map_qInt {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (q : R) (n : ℕ) : f (qInt q n) = qInt (f q) n :=
  QAnalogue.map_qInt (RingHomClass.toRingHom f) q n

/-- Every ring homomorphism between semirings preserves $q$-factorials $[n]_q!$. -/
theorem map_qFactorial {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (q : R) (n : ℕ) : f (qFactorial q n) = qFactorial (f q) n :=
  QAnalogue.map_qFactorial (RingHomClass.toRingHom f) q n

/-- Every ring homomorphism between semirings preserves Gaussian $q$-binomial coefficients. -/
theorem map_qBinom {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (q : R) (n k : ℕ) : f (qBinom q n k) = qBinom (f q) n k :=
  QAnalogue.map_qBinom (RingHomClass.toRingHom f) q n k

/-- Every ring homomorphism between commutative rings preserves finite $q$-Pochhammer symbols. -/
theorem map_qPochhammer {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a q : R) (n : ℕ) :
    f (qPochhammer a q n) = qPochhammer (f a) (f q) n :=
  QAnalogue.map_qPochhammer (RingHomClass.toRingHom f) a q n

/-- Literal transcription of the displayed recursion in `arXiv:2607.01544` §3.2 (`main.tex` L643),
where the base case for $n = 0, k + 1$ is printed as $1$ instead of $0$. -/
def qBinomPrintedTypo {R : Type*} [Semiring R] (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 1
  | n + 1, k + 1 => qBinomPrintedTypo q n k + q ^ (k + 1) * qBinomPrintedTypo q n (k + 1)

/-- The literal printed base case $\binom{0}{k+1}_q := 1$ fails the $q$-binomial theorem over
$\mathbb{Z}$ at $a = 1$, $q = 1$, $n = 1$ (LHS is $0$, RHS is $-1$). -/
theorem qBinomPrintedTypo_fails_qBinomial_theorem :
    qPochhammer (1 : ℤ) 1 1 ≠
      ∑ k ∈ range 2, qBinomPrintedTypo (1 : ℤ) 1 k * (-1 : ℤ) ^ k * (1 : ℤ) ^ (k.choose 2) := by
  simp [QAnalogue.qPochhammer_one, Finset.sum_range_succ, qBinomPrintedTypo]

/-! ### Part B: Finite $q$-Identities -/

private lemma sum_range_shift_of_zero {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M)
    (hf : f (n + 1) = 0) :
    ∑ k ∈ range (n + 1), f k = (∑ k ∈ range (n + 1), f (k + 1)) + f 0 := by
  conv_rhs => rw [Finset.sum_range_succ, hf, add_zero]
  exact Finset.sum_range_succ' f n

private lemma sum_range_sub_eq_sum_range_diag {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → ℕ → M) :
    ∑ k ∈ range (n + 1), ∑ r ∈ range (n - k + 1), f k r =
      ∑ m ∈ range (n + 1), ∑ r ∈ range (m + 1), f (m - r) r := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.2⟩)
    (fun ⟨k, r⟩ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
    (fun ⟨k₁, r₁⟩ _ ⟨k₂, r₂⟩ _ h ↦ by
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rcases h with ⟨h1, rfl⟩; congr 1; omega)
    (fun ⟨m, r⟩ hp ↦ ⟨⟨m - r, r⟩, by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega,
      Sigma.ext (by simp only [Finset.mem_sigma, Finset.mem_range] at hp; dsimp; omega)
        (heq_of_eq rfl)⟩)
    (fun _ _ ↦ by simp)

private lemma sum_range_le_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ j ∈ range (n + 1), ∑ r ∈ range (j + 1), f j r =
      ∑ r ∈ range (n + 1), ∑ k ∈ range (n - r + 1), f (r + k) r := by
  rw [sum_range_sub_eq_sum_range_diag n (fun r k ↦ f (r + k) r)]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), Nat.add_sub_cancel]

section FiniteIdentities

private lemma polyQBinom_mul_int {n k s : ℕ} (hsk : s ≤ k) :
    polyQBinom ℤ n k * polyQBinom ℤ k s = polyQBinom ℤ n s * polyQBinom ℤ (n - s) (k - s) := by
  by_cases hkn : k ≤ n
  · set X : ℤ[X] := Polynomial.X
    apply (((QAnalogue.isRegular_polyQFactorial ℤ s).mul
      (QAnalogue.isRegular_polyQFactorial ℤ (k - s))).mul
      (QAnalogue.isRegular_polyQFactorial ℤ (n - k))).right
    simp only [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def]
    have h4 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial X (Nat.sub_le_sub_right hkn s)
    rw [show n - s - (k - s) = n - k by omega] at h4
    linear_combination qBinom X n k * qFactorial X (n - k) *
      QAnalogue.qBinom_mul_qFactorial_mul_qFactorial X hsk +
      QAnalogue.qBinom_mul_qFactorial_mul_qFactorial X hkn -
      QAnalogue.qBinom_mul_qFactorial_mul_qFactorial X (le_trans hsk hkn) -
      qBinom X n s * qFactorial X s * h4
  · rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ (by omega), zero_mul]
    by_cases hsn : s ≤ n
    · rw [QAnalogue.polyQBinom_def ℤ (n - s), QAnalogue.qBinom_eq_zero_of_lt _ (by omega), mul_zero]
    · rw [QAnalogue.polyQBinom_def ℤ n s, QAnalogue.qBinom_eq_zero_of_lt _ (by omega), zero_mul]

/-- $q$-binomial multiplication identity over any commutative semiring `R`: for $s \le k$,
$\binom{n}{k}_q \binom{k}{s}_q = \binom{n}{s}_q \binom{n - s}{k - s}_q$. -/
theorem qBinom_mul {R : Type*} [CommSemiring R] (q : R) {n k s : ℕ} (hsk : s ≤ k) :
    qBinom q n k * qBinom q k s = qBinom q n s * qBinom q (n - s) (k - s) := by
  have hnat :
      polyQBinom ℕ n k * polyQBinom ℕ k s = polyQBinom ℕ n s * polyQBinom ℕ (n - s) (k - s) := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    simpa [Polynomial.map_mul, QAnalogue.map_polyQBinom] using polyQBinom_mul_int (n := n) hsk
  simpa [map_mul, QAnalogue.aeval_polyQBinom] using congrArg (Polynomial.aeval q) hnat

variable {R : Type*} [CommRing R]

private lemma mul_inverse_cancel₂ {a b : R} (ha : IsUnit a) (hb : IsUnit b) (x c : R) :
    x * Ring.inverse a * Ring.inverse b * (c * a * b) = x * c := by
  linear_combination x * c * (Ring.inverse b * b) * Ring.inverse_mul_cancel a ha +
    x * c * Ring.inverse_mul_cancel b hb

/-- Finite $q$-binomial theorem over any commutative ring `R`:
$(a; q)_n = \sum_{k = 0}^n \binom{n}{k}_q (-a)^k q^{\binom{k}{2}}$. -/
theorem qPochhammer_eq_sum_qBinom (a q : R) (n : ℕ) :
    qPochhammer a q n = ∑ k ∈ range (n + 1), qBinom q n k * (-a) ^ k * q ^ (k.choose 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qPochhammer_succ_right, ih, mul_sub, mul_one, Finset.sum_mul,
      Finset.sum_range_succ' _ (n + 1)]
    have hsplit :
        ∑ k ∈ range (n + 1), qBinom q (n + 1) (k + 1) * (-a) ^ (k + 1) * q ^ ((k + 1).choose 2) =
        (∑ k ∈ range (n + 1), qBinom q n (k + 1) * (-a) ^ (k + 1) * q ^ ((k + 1).choose 2)) -
        ∑ k ∈ range (n + 1), qBinom q n k * (-a) ^ k * q ^ (k.choose 2) * (a * q ^ n) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : q ^ (n - k) * q ^ (k.choose 2 + k) = q ^ (k.choose 2) * q ^ n := by
        rw [← pow_add, show n - k + (k.choose 2 + k) = k.choose 2 + n by omega, pow_add]
      rw [QAnalogue.qBinom_succ_succ', show (k + 1).choose 2 = k.choose 2 + k by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm], pow_succ]
      linear_combination -(qBinom q n k * (-a) ^ k * a) * hpow
    rw [hsplit, sum_range_shift_of_zero n (fun k ↦ qBinom q n k * (-a) ^ k * q ^ (k.choose 2))
      (by simp)]
    simp only [QAnalogue.qBinom_zero_right, pow_zero, Nat.choose_zero_succ, mul_one]; ring

/-- Finite $q$-Cauchy identity over any commutative ring `R`:
$(u v; q)_n = \sum_{k = 0}^n \binom{n}{k}_q (u; q)_k v^k (v; q)_{n - k}$. -/
theorem qPochhammer_mul_eq_sum_qBinom (u v q : R) (n : ℕ) :
    qPochhammer (u * v) q n =
      ∑ k ∈ range (n + 1), qBinom q n k * qPochhammer u q k * v ^ k * qPochhammer v q (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qPochhammer_succ_right, ih, Finset.sum_mul]
    have hsplit :
        ∑ k ∈ range (n + 1),
          qBinom q n k * qPochhammer u q k * v ^ k * qPochhammer v q (n - k) * (1 - u * v * q ^ n) =
        (∑ k ∈ range (n + 1),
          qBinom q n k * qPochhammer u q k * v ^ k * qPochhammer v q (n + 1 - k)) +
        ∑ k ∈ range (n + 1), q ^ (n - k) * qBinom q n k * qPochhammer u q (k + 1) * v ^ (k + 1) *
            qPochhammer v q (n - k) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : q ^ (n - k) * q ^ k = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [show n + 1 - k = n - k + 1 by omega, QAnalogue.qPochhammer_succ_right v q (n - k),
        QAnalogue.qPochhammer_succ_right u q k, pow_succ]
      linear_combination
        (qBinom q n k * qPochhammer u q k * v ^ k * qPochhammer v q (n - k) * u * v) * hpow
    rw [hsplit, sum_range_shift_of_zero n
      (fun k ↦ qBinom q n k * qPochhammer u q k * v ^ k * qPochhammer v q (n + 1 - k)) (by simp),
      add_right_comm, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1)]
    simp only [QAnalogue.qBinom_zero_right, QAnalogue.qPochhammer_zero, pow_zero, mul_one, one_mul,
      Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [QAnalogue.qBinom_succ_succ']; ring

/-- Denominator-cleared $q$-Pochhammer factorization: for $k \le n$,
$\binom{n}{k}_q (q; q)_k (q; q)_{n - k} = (q; q)_n$. -/
theorem qBinom_mul_qPochhammer_mul_qPochhammer (q : R) {n k : ℕ} (hkn : k ≤ n) :
    qBinom q n k * qPochhammer q q k * qPochhammer q q (n - k) = qPochhammer q q n := by
  rw [QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q k,
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q (n - k),
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q n]
  have h1 : (1 - q) ^ k * (1 - q) ^ (n - k) = (1 - q) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  linear_combination (1 - q) ^ k * (1 - q) ^ (n - k) *
    QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn + qFactorial q n * h1

private lemma qPochhammer_self_split (q : R) {n k : ℕ} (hkn : k ≤ n) :
    qPochhammer q q n = qPochhammer q q k * qPochhammer (q ^ (k + 1)) q (n - k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hkn]
  rw [QAnalogue.qPochhammer_add, pow_succ']

/-- Shifted $q$-Pochhammer product identity over any commutative ring `R`: for $k \le n$,
$(q^{n + 1 - k}; q)_k (q^{k + 1}; q)_{n - k} = (q; q)_n \binom{n}{k}_q$. -/
theorem qPochhammer_mul_qPochhammer_eq_qPochhammer_mul_qBinom (q : R) {n k : ℕ} (hkn : k ≤ n) :
    qPochhammer (q ^ (n + 1 - k)) q k * qPochhammer (q ^ (k + 1)) q (n - k) =
      qPochhammer q q n * qBinom q n k := by
  set X : ℤ[X] := Polynomial.X
  have hpoly : qPochhammer (X ^ (n + 1 - k)) X k * qPochhammer (X ^ (k + 1)) X (n - k) =
      polyQPochhammer ℤ n * polyQBinom ℤ n k := by
    have h2 := qPochhammer_self_split X (Nat.sub_le n k)
    rw [show n - k + 1 = n + 1 - k by omega, show n - (n - k) = k by omega] at h2
    apply ((QAnalogue.isRegular_polyQPochhammer ℤ k).mul
      (QAnalogue.isRegular_polyQPochhammer ℤ (n - k))).right
    simp only [QAnalogue.polyQPochhammer_def, QAnalogue.polyQBinom_def]
    linear_combination -(qPochhammer X X n * qBinom_mul_qPochhammer_mul_qPochhammer X hkn) -
      qPochhammer X X k * qPochhammer (X ^ (k + 1)) X (n - k) * h2 -
      qPochhammer X X n * qPochhammer_self_split X hkn
  simpa [X, map_mul, map_pow, QAnalogue.aeval_polyQPochhammer, QAnalogue.aeval_polyQBinom,
    map_qPochhammer] using congrArg (Polynomial.aeval q) hpoly

/-- Double-Cauchy finite $q$-identity over any commutative ring `R`, the algebraic core of
`qPfaffSaalschutz_denom_cleared`:
$\sum_{k = 0}^n \binom{n}{k}_q (a)_k (b)_k c^k (c)_{n - k} (a b c q^k)_{n - k}
= (a c)_n (b c)_n$. -/
theorem sum_qBinom_mul_qPochhammer_eq_qPochhammer_mul (a b c q : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        qBinom q n k * qPochhammer a q k * qPochhammer b q k * c ^ k *
          qPochhammer c q (n - k) * qPochhammer (a * b * c * q ^ k) q (n - k) =
      qPochhammer (a * c) q n * qPochhammer (b * c) q n := by
  set A := qPochhammer a q; set B := qPochhammer b q
  set C := qPochhammer c q; set AC := qPochhammer (a * c) q
  trans ∑ m ∈ range (n + 1), AC n * (qBinom q n m * B m * c ^ m * C (n - m))
  · have hstep : ∑ k ∈ range (n + 1), qBinom q n k * A k * B k * c ^ k * C (n - k) *
        qPochhammer (a * b * c * q ^ k) q (n - k) =
      ∑ k ∈ range (n + 1), ∑ r ∈ range (n - k + 1), qBinom q n k * qBinom q (n - k) r * A k *
        B k * qPochhammer (b * q ^ k) q r * c ^ k * (a * c) ^ r * C (n - k) * AC (n - k - r) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show a * b * c * q ^ k = (b * q ^ k) * (a * c) by ring,
          qPochhammer_mul_eq_sum_qBinom (b * q ^ k) (a * c) q (n - k), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hstep, sum_range_sub_eq_sum_range_diag]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    trans qBinom q n m * B m * c ^ m * C (n - m) * AC (n - m) *
        ∑ r ∈ range (m + 1), qBinom q m r * qPochhammer (c * q ^ (n - m)) q r * a ^ r * A (m - r)
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hbmul : qBinom q n (m - r) * qBinom q (n - (m - r)) r = qBinom q n m * qBinom q m r := by
        have h1 := qBinom_mul q (n := n) (k := m) (s := m - r) (Nat.sub_le m r)
        rw [show m - (m - r) = r by omega] at h1; rw [← h1, QAnalogue.qBinom_sub_self q hrm]
      have hb : B (m - r) * qPochhammer (b * q ^ (m - r)) q r = B m := by
        dsimp only [B]; rw [← QAnalogue.qPochhammer_add, Nat.sub_add_cancel hrm]
      have hc : C (n - (m - r)) = C (n - m) * qPochhammer (c * q ^ (n - m)) q r := by
        dsimp only [C]; rw [show n - (m - r) = (n - m) + r by omega, QAnalogue.qPochhammer_add]
      have hcpow : c ^ (m - r) * (a * c) ^ r = c ^ m * a ^ r := by
        rw [mul_pow, ← mul_assoc, mul_comm (c ^ (m - r)) (a ^ r), mul_assoc, ← pow_add,
          Nat.sub_add_cancel hrm, mul_comm]
      rw [show n - (m - r) - r = n - m by omega, hc]
      trans (qBinom q n (m - r) * qBinom q (n - (m - r)) r) *
        (B (m - r) * qPochhammer (b * q ^ (m - r)) q r) * (c ^ (m - r) * (a * c) ^ r) *
        C (n - m) * qPochhammer (c * q ^ (n - m)) q r * AC (n - m) * A (m - r)
      · ring
      · rw [hbmul, hb, hcpow]; ring
    · rw [← qPochhammer_mul_eq_sum_qBinom (c * q ^ (n - m)) a q m]
      have hac : AC (n - m) * qPochhammer (c * q ^ (n - m) * a) q m = AC n := by
        dsimp only [AC]
        rw [show c * q ^ (n - m) * a = a * c * q ^ (n - m) by ring,
          ← QAnalogue.qPochhammer_add, Nat.sub_add_cancel hmn]
      linear_combination qBinom q n m * B m * c ^ m * C (n - m) * hac
  · rw [← Finset.mul_sum, ← qPochhammer_mul_eq_sum_qBinom b c q n]

/-! ### Part C: Denominator-Cleared $q$-Pfaff--Saalschütz -/

/-- Denominator-cleared finite $q$-Pfaff--Saalschütz identity over any commutative ring `R`,
requiring only that $x$ and $y$ be units (with no topology or denominator unit assumptions). -/
theorem qPfaffSaalschutz_denom_cleared {q : R} (x y z : R) (n : ℕ)
    (hx : IsUnit x) (hy : IsUnit y) :
    let c := z * Ring.inverse x * Ring.inverse y
    ∑ k ∈ range (n + 1),
        qPochhammer x q k * qPochhammer y q k * qPochhammer (q ^ (n + 1 - k)) q k * c ^ k *
          qPochhammer (q ^ (k + 1)) q (n - k) * qPochhammer (z * q ^ k) q (n - k) *
          qPochhammer c q (n - k) =
      qPochhammer q q n * qPochhammer (z * Ring.inverse x) q n *
        qPochhammer (z * Ring.inverse y) q n := by
  intro c
  have hxc : x * c = z * Ring.inverse y := by
    linear_combination (z * Ring.inverse y) * Ring.mul_inverse_cancel x hx
  have hyc : y * c = z * Ring.inverse x := by
    linear_combination (z * Ring.inverse x) * Ring.mul_inverse_cancel y hy
  have hxyc : x * y * c = z := by
    linear_combination y * (z * Ring.inverse y) * Ring.mul_inverse_cancel x hx +
      z * Ring.mul_inverse_cancel y hy
  have hmul := congrArg (qPochhammer q q n * ·)
    (by simpa only [hxc, hyc, hxyc] using sum_qBinom_mul_qPochhammer_eq_qPochhammer_mul x y c q n)
  rw [Finset.mul_sum] at hmul
  rw [show qPochhammer q q n * qPochhammer (z * Ring.inverse x) q n *
      qPochhammer (z * Ring.inverse y) q n = qPochhammer q q n *
      (qPochhammer (z * Ring.inverse y) q n * qPochhammer (z * Ring.inverse x) q n) by ring,
    ← hmul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  linear_combination (qPochhammer x q k * qPochhammer y q k * c ^ k *
    qPochhammer c q (n - k) * qPochhammer (z * q ^ k) q (n - k)) *
    qPochhammer_mul_qPochhammer_eq_qPochhammer_mul_qBinom q
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-! ### Part D: Commutative-Ring Bailey Pairs, Finite Bailey's Lemma, and Rogers--Ramanujan Pairs -/

/-- A pair `(α, β)` over a commutative ring `R` forms a Bailey pair relative to `(a, q)` if
$\beta_n = \sum_{r = 0}^n \alpha_r (q; q)_{n - r}^{-1} (a q; q)_{n + r}^{-1}$ for all $n$. -/
def IsBaileyPair (a q : R) (α β : ℕ → R) : Prop :=
  ∀ n : ℕ, β n = ∑ r ∈ range (n + 1),
    α r * Ring.inverse (qPochhammer q q (n - r)) * Ring.inverse (qPochhammer (a * q) q (n + r))

/-- Explicit defining characterization of `IsBaileyPair`. -/
theorem isBaileyPair_def (a q : R) (α β : ℕ → R) :
    IsBaileyPair a q α β ↔ ∀ n : ℕ, β n = ∑ r ∈ range (n + 1),
      α r * Ring.inverse (qPochhammer q q (n - r)) * Ring.inverse (qPochhammer (a * q) q (n + r)) :=
  Iff.rfl

/-- Simplification characterization of `IsBaileyPair`. -/
@[simp, grind =] theorem isBaileyPair_iff (a q : R) (α β : ℕ → R) :
    IsBaileyPair a q α β ↔ ∀ n : ℕ, β n = ∑ r ∈ range (n + 1),
      α r * Ring.inverse (qPochhammer q q (n - r)) * Ring.inverse (qPochhammer (a * q) q (n + r)) :=
  Iff.rfl

private lemma inverse_qPochhammer_mul_add (a q : R) {m k : ℕ} (hm : IsUnit (qPochhammer a q m)) :
    Ring.inverse (qPochhammer a q m) * qPochhammer a q (m + k) = qPochhammer (a * q ^ m) q k := by
  rw [QAnalogue.qPochhammer_add a q m k, ← mul_assoc, Ring.inverse_mul_cancel _ hm, one_mul]

private lemma inverse_qPochhammer_self_mul (q : R) {m k : ℕ} (hkm : k ≤ m)
    (hk : IsUnit (qPochhammer q q k)) :
    Ring.inverse (qPochhammer q q k) * qPochhammer q q m = qPochhammer (q ^ (k + 1)) q (m - k) := by
  rw [qPochhammer_self_split q hkm, ← mul_assoc, Ring.inverse_mul_cancel _ hk, one_mul]

/-- Auxiliary finite $q$-binomial/$q$-Pochhammer summation identity over any commutative ring `R`:
$\sum_{k = 0}^n z^k q^{k(k - 1)} \binom{n}{k}_q (z q^k; q)_{n - k} = 1$. -/
theorem qBinom_qPochhammer_sum {q : R} (n : ℕ) (z : R) :
    ∑ k ∈ range (n + 1),
      z ^ k * q ^ (k * (k - 1)) * qBinom q n k * qPochhammer (z * q ^ k) q (n - k) = 1 := by
  let S (w : R) (m : ℕ) : R := ∑ k ∈ range (m + 1),
    w ^ k * q ^ (k * (k - 1)) * qBinom q m k * qPochhammer (w * q ^ k) q (m - k)
  change S z n = 1
  induction n generalizing z with
  | zero => simp [S]
  | succ n ih =>
    have h1 : (1 - z * q ^ n) * S z n = (∑ k ∈ range (n + 1), z ^ (k + 1) * q ^ ((k + 1) * k) *
        qBinom q n (k + 1) * qPochhammer (z * q ^ (k + 1)) q (n - k)) +
        qPochhammer z q (n + 1) := by
      dsimp only [S]
      rw [Finset.mul_sum, sum_range_shift_of_zero n (fun k ↦ (1 - z * q ^ n) *
        (z ^ k * q ^ (k * (k - 1)) * qBinom q n k * qPochhammer (z * q ^ k) q (n - k))) (by simp)]
      simp only [pow_zero, Nat.zero_mul, mul_one, one_mul, QAnalogue.qBinom_zero_right,
        Nat.sub_zero, QAnalogue.qPochhammer_succ_right z q n, mul_comm (1 - z * q ^ n)]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with rfl | hlt
      · simp
      · have hm : qPochhammer (z * q ^ (k + 1)) q (n - (k + 1)) * (1 - z * q ^ n) =
            qPochhammer (z * q ^ (k + 1)) q (n - k) := by
          rw [show n - k = n - (k + 1) + 1 by omega, QAnalogue.qPochhammer_succ_right, mul_assoc,
            ← pow_add, show k + 1 + (n - (k + 1)) = n by omega]
        rw [Nat.add_sub_cancel, ← hm]; ring
    have h2 : z * q ^ n * S (z * q) n = ∑ k ∈ range (n + 1), z ^ (k + 1) * q ^ ((k + 1) * k) *
        (q ^ (n - k) * qBinom q n k) * qPochhammer (z * q ^ (k + 1)) q (n - k) := by
      dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : q ^ n * q ^ k * q ^ (k * (k - 1)) = q ^ ((k + 1) * k) * q ^ (n - k) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1; cases k with | zero => simp | succ m => rw [Nat.add_sub_cancel]; zify [hkn]; ring
      rw [mul_pow, pow_succ' q k, ← mul_assoc z q (q ^ k), pow_succ' z k]
      linear_combination z * z ^ k * qBinom q n k * qPochhammer (z * q * q ^ k) q (n - k) * hpow
    have hrec : S z (n + 1) = (1 - z * q ^ n) * S z n + z * q ^ n * S (z * q) n := by
      rw [h1, h2, add_right_comm, ← Finset.sum_add_distrib]
      dsimp only [S]; rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [pow_zero, Nat.zero_mul, mul_one, one_mul, QAnalogue.qBinom_zero_right,
        Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [QAnalogue.qBinom_succ_succ']; ring
    rw [hrec, ih z, ih (z * q)]; ring

private lemma mul_pow_two_mul_inverse_mul_pow (a q ρ : R) (r : ℕ)
    (hρ : IsUnit ρ) (hq : IsUnit q) :
    a * q * q ^ (2 * r) * Ring.inverse (ρ * q ^ r) = a * q * Ring.inverse ρ * q ^ r := by
  rw [Ring.inverse_mul (Or.inl hρ), two_mul, pow_add]
  linear_combination (a * q * Ring.inverse ρ * q ^ r) * Ring.mul_inverse_cancel _ (hq.pow r)

/-- Finite Bailey's lemma over an arbitrary commutative ring `R`, proved algebraically from
`qPfaffSaalschutz_denom_cleared`. -/
theorem qBaileyLemma (a q : R) (α β α' β' : ℕ → R) (h : IsBaileyPair a q α β)
    (ρ₁ ρ₂ : R) (hρ₁ : IsUnit ρ₁) (hρ₂ : IsUnit ρ₂) (hq : IsUnit q)
    (hqpoc : ∀ k, IsUnit (qPochhammer q q k))
    (haqpoc : ∀ k, IsUnit (qPochhammer (a * q) q k))
    (haqρ₁ : ∀ k, IsUnit (qPochhammer (a * q * Ring.inverse ρ₁) q k))
    (haqρ₂ : ∀ k, IsUnit (qPochhammer (a * q * Ring.inverse ρ₂) q k))
    (hα' : ∀ n, α' n = qPochhammer ρ₁ q n * qPochhammer ρ₂ q n *
      (a * q * Ring.inverse (ρ₁ * ρ₂)) ^ n *
      Ring.inverse (qPochhammer (a * q * Ring.inverse ρ₁) q n) *
      Ring.inverse (qPochhammer (a * q * Ring.inverse ρ₂) q n) * α n)
    (hβ' : ∀ n, β' n = ∑ j ∈ range (n + 1),
      qPochhammer ρ₁ q j * qPochhammer ρ₂ q j *
      qPochhammer (a * q * Ring.inverse (ρ₁ * ρ₂)) q (n - j) *
      (a * q * Ring.inverse (ρ₁ * ρ₂)) ^ j *
      Ring.inverse (qPochhammer (a * q * Ring.inverse ρ₁) q n) *
      Ring.inverse (qPochhammer (a * q * Ring.inverse ρ₂) q n) *
      Ring.inverse (qPochhammer q q (n - j)) * β j) :
    IsBaileyPair a q α' β' := by
  intro n; rw [hβ' n]; rw [isBaileyPair_iff] at h; simp_rw [h, Finset.mul_sum]
  rw [sum_range_le_swap]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  set m := n - r; set c := a * q * Ring.inverse (ρ₁ * ρ₂)
  set P₁ := qPochhammer (a * q * Ring.inverse ρ₁) q
  set P₂ := qPochhammer (a * q * Ring.inverse ρ₂) q
  set Q := qPochhammer q q; set A := qPochhammer (a * q) q
  apply (((((haqρ₁ n).mul (haqρ₂ n)).mul (hqpoc m)).mul (hqpoc m)).mul
    (haqpoc (n + r))).mul_right_cancel
  set x := ρ₁ * q ^ r; set y := ρ₂ * q ^ r; set z := a * q * q ^ (2 * r)
  have hzx := mul_pow_two_mul_inverse_mul_pow a q ρ₁ r hρ₁ hq
  have hzy := mul_pow_two_mul_inverse_mul_pow a q ρ₂ r hρ₂ hq
  have hc : z * Ring.inverse x * Ring.inverse y = c := by
    rw [hzx, show y = ρ₂ * q ^ r from rfl, Ring.inverse_mul (Or.inl hρ₂),
      show c = a * q * (Ring.inverse ρ₂ * Ring.inverse ρ₁) by
        dsimp only [c]; rw [Ring.inverse_mul (Or.inl hρ₁)]]
    linear_combination (a * q * Ring.inverse ρ₁ * Ring.inverse ρ₂) *
      Ring.mul_inverse_cancel _ (hq.pow r)
  have hps := qPfaffSaalschutz_denom_cleared (q := q) x y z m (hρ₁.mul (hq.pow r))
    (hρ₂.mul (hq.pow r))
  dsimp only at hps; rw [hc] at hps
  have hsp₁ : Ring.inverse (P₁ r) * P₁ n = qPochhammer (z * Ring.inverse x) q m := by
    rw [← Nat.add_sub_of_le hrn]
    exact (inverse_qPochhammer_mul_add _ q (haqρ₁ r)).trans (by rw [hzx])
  have hsp₂ : Ring.inverse (P₂ r) * P₂ n = qPochhammer (z * Ring.inverse y) q m := by
    rw [← Nat.add_sub_of_le hrn]
    exact (inverse_qPochhammer_mul_add _ q (haqρ₂ r)).trans (by rw [hzy])
  have hrhs : α' r * Ring.inverse (Q m) * Ring.inverse (A (n + r)) *
      (P₁ n * P₂ n * Q m * Q m * A (n + r)) =
      α r * qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * c ^ r *
        (Q m * qPochhammer (z * Ring.inverse x) q m * qPochhammer (z * Ring.inverse y) q m) := by
    rw [hα' r]; trans α r * qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * c ^ r *
      (Q m * (Ring.inverse (P₁ r) * P₁ n) * (Ring.inverse (P₂ r) * P₂ n)) *
      (Ring.inverse (Q m) * Q m) * (Ring.inverse (A (n + r)) * A (n + r))
    · ring
    · rw [hsp₁, hsp₂, Ring.inverse_mul_cancel _ (hqpoc m),
        Ring.inverse_mul_cancel _ (haqpoc (n + r)), mul_one, mul_one]
  rw [hrhs, ← hps, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hq1 : Ring.inverse (Q (m - k)) * Q m = qPochhammer (q ^ (m + 1 - k)) q k := by
    simpa [show m - k + 1 = m + 1 - k by omega, show m - (m - k) = k by omega] using
      inverse_qPochhammer_self_mul q (Nat.sub_le m k) (hqpoc (m - k))
  have hq2 := inverse_qPochhammer_self_mul q hkm (hqpoc k)
  have haq_sp : Ring.inverse (A (2 * r + k)) * A (n + r) = qPochhammer (z * q ^ k) q (m - k) := by
    rw [show n + r = (2 * r + k) + (m - k) by omega,
      inverse_qPochhammer_mul_add (a * q) q (haqpoc (2 * r + k)), pow_add, ← mul_assoc]
  rw [show n - (r + k) = m - k by omega, Nat.add_sub_cancel_left, show r + k + r = 2 * r + k by
    omega, QAnalogue.qPochhammer_add ρ₁ q r k, QAnalogue.qPochhammer_add ρ₂ q r k, pow_add]
  trans α r * qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * c ^ r *
    (qPochhammer x q k * qPochhammer y q k * (Ring.inverse (Q (m - k)) * Q m) * c ^ k *
      (Ring.inverse (Q k) * Q m) * (Ring.inverse (A (2 * r + k)) * A (n + r)) *
      qPochhammer c q (m - k)) * (Ring.inverse (P₁ n) * P₁ n) * (Ring.inverse (P₂ n) * P₂ n)
  · ring
  · rw [hq1, hq2, haq_sp, Ring.inverse_mul_cancel _ (haqρ₁ n),
      Ring.inverse_mul_cancel _ (haqρ₂ n), mul_one, mul_one]

/-- Limiting ($\rho_1, \rho_2 \to \infty$) finite Bailey's lemma over any commutative ring `R`,
proved algebraically from `qBinom_qPochhammer_sum`. -/
theorem qBaileyLemma_limit (a q : R) (α β α' β' : ℕ → R) (h : IsBaileyPair a q α β)
    (hqpoc : ∀ k, IsUnit (qPochhammer q q k))
    (haqpoc : ∀ k, IsUnit (qPochhammer (a * q) q k))
    (hα' : ∀ n, α' n = a ^ n * q ^ (n ^ 2) * α n)
    (hβ' : ∀ n, β' n = ∑ j ∈ range (n + 1),
      a ^ j * q ^ (j ^ 2) * Ring.inverse (qPochhammer q q (n - j)) * β j) :
    IsBaileyPair a q α' β' := by
  intro n; rw [hβ' n]; rw [isBaileyPair_iff] at h; simp_rw [h, Finset.mul_sum]
  rw [sum_range_le_swap]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  set m := n - r; set Q := qPochhammer q q; set A := qPochhammer (a * q) q
  apply ((hqpoc m).mul (haqpoc (n + r))).mul_right_cancel
  have hrhs : α' r * Ring.inverse (Q m) * Ring.inverse (A (n + r)) * (Q m * A (n + r)) =
      α r * a ^ r * q ^ (r ^ 2) := by
    have h1 := mul_inverse_cancel₂ (hqpoc m) (haqpoc (n + r)) (α' r) 1
    rw [one_mul, mul_one] at h1; rw [h1, hα' r]; ring
  rw [hrhs, Finset.sum_mul, ← mul_one (α r * a ^ r * q ^ (r ^ 2)),
    ← qBinom_qPochhammer_sum (q := q) m (a * q ^ (2 * r + 1)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqbin : Ring.inverse (Q (m - k)) * Ring.inverse (Q k) * Q m = qBinom q m k := by
    have h1 := mul_inverse_cancel₂ (hqpoc k) (hqpoc (m - k)) 1 (qBinom q m k)
    rw [one_mul, one_mul, qBinom_mul_qPochhammer_mul_qPochhammer q hkm] at h1
    linear_combination h1
  have haq_sp : Ring.inverse (A (2 * r + k)) * A (n + r) =
      qPochhammer (a * q ^ (2 * r + 1) * q ^ k) q (m - k) := by
    rw [show n + r = (2 * r + k) + (m - k) by omega,
      inverse_qPochhammer_mul_add (a * q) q (haqpoc (2 * r + k)), mul_assoc a q, ← pow_succ',
      show 2 * r + k + 1 = (2 * r + 1) + k by omega, pow_add, mul_assoc]
  have hexp : (r + k) ^ 2 = r ^ 2 + (2 * r + 1) * k + k * (k - 1) := by
    cases k with | zero => simp | succ j => rw [Nat.add_sub_cancel]; ring
  rw [show n - (r + k) = m - k by omega, Nat.add_sub_cancel_left, show r + k + r = 2 * r + k by
    omega, pow_add, hexp, pow_add, pow_add, mul_pow, ← pow_mul]
  trans α r * a ^ r * q ^ (r ^ 2) * (a ^ k * q ^ ((2 * r + 1) * k) * q ^ (k * (k - 1)) *
    (Ring.inverse (Q (m - k)) * Ring.inverse (Q k) * Q m) *
    (Ring.inverse (A (2 * r + k)) * A (n + r)))
  · ring
  · rw [hqbin, haq_sp]

end FiniteIdentities

/-- Over any field `F`, `IsBaileyPair` coincides with the standard field-division formula
$\beta_n = \sum_{r = 0}^n \alpha_r / ((q; q)_{n - r} (a q; q)_{n + r})$. -/
theorem isBaileyPair_iff_div {F : Type*} [Field F] (a q : F) (α β : ℕ → F) :
    IsBaileyPair a q α β ↔ ∀ n : ℕ, β n = ∑ r ∈ range (n + 1),
      α r / (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) := by
  simp only [isBaileyPair_iff, Ring.inverse_eq_inv, div_eq_mul_inv, mul_inv_rev, mul_assoc,
    mul_comm (qPochhammer (a * q) q _)⁻¹]

/-! #### Rogers--Ramanujan Initial and Shifted Bailey Pairs -/

/-- Initial Bailey $\alpha$-sequence ($a = 1$) for the first Rogers--Ramanujan identity. -/
def rrAlpha₁ {R : Type*} [Ring R] (q : R) (n : ℕ) : R :=
  if n = 0 then 1 else (-1) ^ n * q ^ (n.choose 2) * (1 + q ^ n)
/-- Base value `rrAlpha₁ q 0 = 1`. -/
@[simp, grind =] lemma rrAlpha₁_zero {R : Type*} [Ring R] (q : R) : rrAlpha₁ q 0 = 1 := rfl
/-- Positive-index value `rrAlpha₁ q (n + 1)`. -/
@[simp, grind =] lemma rrAlpha₁_succ {R : Type*} [Ring R] (q : R) (n : ℕ) :
    rrAlpha₁ q (n + 1) = (-1) ^ (n + 1) * q ^ ((n + 1).choose 2) * (1 + q ^ (n + 1)) := rfl

/-- Shared Kronecker-delta $\beta$-sequence $\beta_n = \delta_{n, 0}$. -/
def rrBeta {R : Type*} [Zero R] [One R] (n : ℕ) : R := if n = 0 then 1 else 0
/-- Base value `rrBeta 0 = 1`. -/
@[simp, grind =] lemma rrBeta_zero {R : Type*} [Zero R] [One R] : (rrBeta 0 : R) = 1 := rfl
/-- Positive-index value `rrBeta (n + 1) = 0`. -/
@[simp, grind =] lemma rrBeta_succ {R : Type*} [Zero R] [One R] (n : ℕ) :
    (rrBeta (n + 1) : R) = 0 := rfl

/-- Initial Bailey $\alpha$-sequence ($a = q$) for the second Rogers--Ramanujan identity. -/
def rrAlpha₂ {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  (-1) ^ n * q ^ (n.choose 2) * qInt q (2 * n + 1)
/-- Explicit unfolding of `rrAlpha₂`. -/
lemma rrAlpha₂_def {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    rrAlpha₂ q n = (-1) ^ n * q ^ (n.choose 2) * qInt q (2 * n + 1) := rfl

/-- Once-transformed $\alpha$-sequence $\alpha'_{1, n} = q^{n^2} \alpha_{1, n}$. -/
def rrAlphaT₁ {R : Type*} [Ring R] (q : R) (n : ℕ) : R := q ^ (n ^ 2) * rrAlpha₁ q n
/-- Explicit unfolding of `rrAlphaT₁`. -/
lemma rrAlphaT₁_def {R : Type*} [Ring R] (q : R) (n : ℕ) :
    rrAlphaT₁ q n = q ^ (n ^ 2) * rrAlpha₁ q n := rfl

/-- Once-transformed $\alpha$-sequence $\alpha'_{2, n} = (-1)^n q^{n^2 + n + \binom{n}{2}}
[2n + 1]_q$. -/
def rrAlphaT₂ {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  (-1) ^ n * q ^ (n ^ 2 + n + n.choose 2) * qInt q (2 * n + 1)
/-- Explicit unfolding of `rrAlphaT₂`. -/
lemma rrAlphaT₂_def {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    rrAlphaT₂ q n = (-1) ^ n * q ^ (n ^ 2 + n + n.choose 2) * qInt q (2 * n + 1) := rfl

/-- Once-transformed $\beta$-sequence $\beta'_n = (q; q)_n^{-1}$. -/
noncomputable def rrBetaT {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  Ring.inverse (qPochhammer q q n)
/-- Explicit unfolding of `rrBetaT`. -/
lemma rrBetaT_def {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    rrBetaT q n = Ring.inverse (qPochhammer q q n) := rfl

section RRPolynomialIdentities

open LaurentPolynomial (T T_pow T_add T_zero)

private lemma map_rrAlpha₁ {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (q : R) (n : ℕ) :
    f (rrAlpha₁ q n) = rrAlpha₁ (f q) n := by cases n <;> simp

private lemma map_rrAlpha₂ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (n : ℕ) :
    f (rrAlpha₂ q n) = rrAlpha₂ (f q) n := by simp [rrAlpha₂_def, QAnalogue.map_qInt]

private lemma two_mul_choose_two_int (k : ℕ) :
    (2 : ℤ) * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1).choose 2 = k.choose 2 + k by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]]
    push_cast; linarith

private lemma neg_one_pow_two_mul_add {R : Type*} [Ring R] (m r : ℕ) :
    (-1 : R) ^ (2 * m + r) = (-1 : R) ^ r := by
  rw [pow_add, pow_mul, show (-1 : R) ^ 2 = 1 by norm_num, one_pow, one_mul]

private lemma qPochhammer_T_neg_eq_zero {m k : ℕ} (hk : k < m) :
    qPochhammer (T (-(k : ℤ)) : LaurentPolynomial ℤ) (T 1) m = 0 := by
  rw [QAnalogue.qPochhammer_def]
  refine Finset.prod_eq_zero (i := k) (Finset.mem_range.mpr hk) ?_
  rw [T_pow, mul_one, ← T_add, neg_add_cancel, T_zero, sub_self]

private lemma laurent_scaled_term (s k m : ℕ) (a c e : ℤ)
    (he : c + (k : ℤ) * a + (k.choose 2 : ℤ) = e) :
    (-1 : LaurentPolynomial ℤ) ^ s * T c *
        (qBinom (T 1) m k * (-T a) ^ k * (T 1) ^ (k.choose 2)) =
      (-1 : LaurentPolynomial ℤ) ^ (s + k) * T e * qBinom (T 1) m k := by
  rw [neg_eq_neg_one_mul (T a : LaurentPolynomial ℤ), mul_pow, T_pow, T_pow, mul_one]
  trans ((-1 : LaurentPolynomial ℤ) ^ s * (-1) ^ k) *
    (T c * T ((k : ℤ) * a) * T (k.choose 2 : ℤ)) * qBinom (T 1) m k
  · ring
  · rw [← pow_add, ← T_add, ← T_add, he]

private lemma rrAlpha₁_poly_sum_eq_zero {n : ℕ} (hn : 0 < n) :
    ∑ r ∈ range (n + 1), rrAlpha₁ (Polynomial.X : ℤ[X]) r * polyQBinom ℤ (2 * n) (n - r) = 0 := by
  apply Polynomial.toLaurent_injective; rw [map_zero, map_sum]
  have hsum := qPochhammer_eq_sum_qBinom (T (-(n : ℤ)) : LaurentPolynomial ℤ) (T 1) (2 * n)
  rw [qPochhammer_T_neg_eq_zero (by omega)] at hsum
  have hsc := congrArg
    ((-1 : LaurentPolynomial ℤ) ^ n * T ((n.choose 2 + n : ℕ) : ℤ) * ·) hsum.symm
  rw [mul_zero, Finset.mul_sum] at hsc; rw [← hsc]
  conv_rhs =>
    rw [show 2 * n + 1 = n + (n + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ' _ n,
      ← Finset.sum_range_reflect, ← add_assoc, ← Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' _ n]
  simp only [Nat.sub_zero, map_mul, map_rrAlpha₁, Polynomial.toLaurent_X, QAnalogue.polyQBinom_def,
    QAnalogue.map_qBinom, rrAlpha₁_zero, one_mul]
  have h1 := two_mul_choose_two_int n
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    set r := j + 1; have hrn : r ≤ n := Finset.mem_range.mp hj
    have hqsym : qBinom (T 1 : LaurentPolynomial ℤ) (2 * n) (n + r) =
        qBinom (T 1) (2 * n) (n - r) := by
      simpa [show 2 * n - (n - r) = n + r by omega] using
        QAnalogue.qBinom_sub_self (T 1 : LaurentPolynomial ℤ) (n := 2 * n) (k := n - r) (by omega)
    have h3 := two_mul_choose_two_int r
    have hm : ((n.choose 2 + n : ℕ) : ℤ) + ((n - r : ℕ) : ℤ) * (-(n : ℤ)) +
        (((n - r).choose 2 : ℕ) : ℤ) = ((r.choose 2 + r : ℕ) : ℤ) := by
      have := two_mul_choose_two_int (n - r); push_cast [Nat.cast_sub hrn] at *; linarith
    have hp : ((n.choose 2 + n : ℕ) : ℤ) + ((n + r : ℕ) : ℤ) * (-(n : ℤ)) +
        (((n + r).choose 2 : ℕ) : ℤ) = ((r.choose 2 : ℕ) : ℤ) := by
      have := two_mul_choose_two_int (n + r); push_cast at *; linarith
    rw [show n - 1 - j = n - r by omega, laurent_scaled_term n (n - r) (2 * n) (-(n : ℤ)) _ _ hm,
      laurent_scaled_term n (n + r) (2 * n) (-(n : ℤ)) _ _ hp, hqsym,
      show n + (n - r) = 2 * (n - r) + r by omega, show n + (n + r) = 2 * n + r by omega,
      neg_one_pow_two_mul_add, neg_one_pow_two_mul_add, Nat.cast_add, T_add, rrAlpha₁_succ,
      T_pow, T_pow, mul_one, mul_one]; ring
  · rw [Nat.add_zero, laurent_scaled_term n n (2 * n) (-(n : ℤ)) _ 0 (by push_cast; linarith),
      show n + n = 2 * n + 0 by omega, neg_one_pow_two_mul_add, pow_zero, T_zero, one_mul, one_mul]

private lemma rrAlpha₂_poly_sum_eq_zero {n : ℕ} (hn : 0 < n) :
    ∑ r ∈ range (n + 1), rrAlpha₂ (Polynomial.X : ℤ[X]) r * polyQBinom ℤ (2 * n + 1) (n - r) =
      0 := by
  have hreg : IsRegular (1 - (Polynomial.X : ℤ[X])) := by
    simpa [QAnalogue.polyQPochhammer_one] using QAnalogue.isRegular_polyQPochhammer ℤ 1
  apply hreg.left; dsimp only; rw [mul_zero]; apply Polynomial.toLaurent_injective
  rw [map_zero, map_mul, map_sub, Polynomial.toLaurent_one, Polynomial.toLaurent_X, map_sum,
    Finset.mul_sum]
  have hsum := qPochhammer_eq_sum_qBinom
    (T (-((n + 1 : ℕ) : ℤ)) : LaurentPolynomial ℤ) (T 1) (2 * n + 1)
  rw [qPochhammer_T_neg_eq_zero (by omega)] at hsum
  have hsc := congrArg
    ((-1 : LaurentPolynomial ℤ) ^ (n + 1) * T (((n + 2).choose 2 : ℕ) : ℤ) * ·) hsum.symm
  rw [mul_zero, Finset.mul_sum] at hsc; rw [← hsc]
  conv_rhs =>
    rw [show 2 * n + 1 + 1 = (n + 1) + (n + 1) by omega, Finset.sum_range_add,
      ← Finset.sum_range_reflect, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hqsym : qBinom (T 1 : LaurentPolynomial ℤ) (2 * n + 1) (n + 1 + r) =
      qBinom (T 1) (2 * n + 1) (n - r) := by
    simpa [show 2 * n + 1 - (n - r) = n + 1 + r by omega] using
      QAnalogue.qBinom_sub_self (T 1 : LaurentPolynomial ℤ) (n := 2 * n + 1) (k := n - r) (by omega)
  have h1 := two_mul_choose_two_int (n + 2); have h3 := two_mul_choose_two_int r
  have hm : (((n + 2).choose 2 : ℕ) : ℤ) + ((n - r : ℕ) : ℤ) * (-((n + 1 : ℕ) : ℤ)) +
      (((n - r).choose 2 : ℕ) : ℤ) = ((r.choose 2 + (2 * r + 1) : ℕ) : ℤ) := by
    have := two_mul_choose_two_int (n - r); push_cast [Nat.cast_sub hrn] at *; linarith
  have hp : (((n + 2).choose 2 : ℕ) : ℤ) + ((n + 1 + r : ℕ) : ℤ) * (-((n + 1 : ℕ) : ℤ)) +
      (((n + 1 + r).choose 2 : ℕ) : ℤ) = ((r.choose 2 : ℕ) : ℤ) := by
    have := two_mul_choose_two_int (n + 1 + r); push_cast at *; linarith
  have htel := QAnalogue.one_sub_mul_qInt (T 1 : LaurentPolynomial ℤ) (2 * r + 1)
  rw [T_pow, mul_one] at htel
  rw [show n + 1 - 1 - r = n - r by omega,
    laurent_scaled_term (n + 1) (n - r) (2 * n + 1) (-((n + 1 : ℕ) : ℤ)) _ _ hm,
    laurent_scaled_term (n + 1) (n + 1 + r) (2 * n + 1) (-((n + 1 : ℕ) : ℤ)) _ _ hp, hqsym,
    show n + 1 + (n - r) = 2 * (n - r) + (r + 1) by omega,
    show n + 1 + (n + 1 + r) = 2 * (n + 1) + r by omega, neg_one_pow_two_mul_add,
    neg_one_pow_two_mul_add, pow_succ, Nat.cast_add, T_add, map_mul, map_rrAlpha₂,
    QAnalogue.polyQBinom_def, QAnalogue.map_qBinom, Polynomial.toLaurent_X, rrAlpha₂_def,
    T_pow, mul_one]
  linear_combination
    ((-1 : LaurentPolynomial ℤ) ^ r * T (r.choose 2 : ℤ) * qBinom (T 1) (2 * n + 1) (n - r)) * htel

end RRPolynomialIdentities

variable {R : Type*} [CommRing R]

private lemma sum_mul_rrBeta (n : ℕ) (f : ℕ → R) : ∑ j ∈ range (n + 1), f j * rrBeta j = f 0 := by
  rw [Finset.sum_eq_single 0] <;> simp +contextual [rrBeta]

/-- The initial Rogers--Ramanujan Bailey pair `(rrAlpha₁ q, rrBeta)` relative to `(1, q)` over
any commutative ring `R` in which every $(q; q)_k$ is a unit. -/
theorem isBaileyPair_rrAlpha₁_rrBeta {q : R} (hpu : ∀ k, IsUnit (qPochhammer q q k)) :
    IsBaileyPair 1 q (rrAlpha₁ q) rrBeta := by
  intro n; cases n with
  | zero => simp
  | succ n =>
    rw [rrBeta_succ]; apply (hpu (2 * (n + 1))).mul_right_cancel
    rw [zero_mul, Finset.sum_mul]
    have hpoly := congrArg (Polynomial.aeval q) (rrAlpha₁_poly_sum_eq_zero (Nat.succ_pos n))
    rw [map_zero, map_sum] at hpoly; rw [← hpoly]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hfac := qBinom_mul_qPochhammer_mul_qPochhammer q (n := 2 * (n + 1)) (k := n + 1 - r)
      (by omega)
    rw [show 2 * (n + 1) - (n + 1 - r) = n + 1 + r by omega] at hfac
    have hae := map_rrAlpha₁ (Polynomial.aeval q).toRingHom (Polynomial.X : ℤ[X]) r
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X] at hae
    rw [one_mul, ← hfac, map_mul, QAnalogue.aeval_polyQBinom, hae,
      mul_inverse_cancel₂ (hpu (n + 1 - r)) (hpu (n + 1 + r))]

/-- The initial Rogers--Ramanujan Bailey pair `(rrAlpha₂ q, rrBeta)` relative to `(q, q)` over
any commutative ring `R` in which every $(q; q)_k$ is a unit. -/
theorem isBaileyPair_rrAlpha₂_rrBeta {q : R} (hpu : ∀ k, IsUnit (qPochhammer q q k)) :
    IsBaileyPair q q (rrAlpha₂ q) rrBeta := by
  intro n; cases n with
  | zero => simp [rrAlpha₂_def]
  | succ n =>
    rw [rrBeta_succ]; apply (hpu (2 * (n + 1) + 1)).mul_right_cancel
    rw [zero_mul, Finset.sum_mul]
    have hpoly := congrArg ((1 - q) * Polynomial.aeval q ·)
      (rrAlpha₂_poly_sum_eq_zero (Nat.succ_pos n))
    rw [map_zero, mul_zero, map_sum, Finset.mul_sum] at hpoly; rw [← hpoly]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hq2 : IsUnit (qPochhammer (q * q) q (n + 1 + r)) := isUnit_of_mul_isUnit_right
      (by simpa [QAnalogue.qPochhammer_succ_left] using hpu (n + 1 + r + 1))
    have hfac := qBinom_mul_qPochhammer_mul_qPochhammer q (n := 2 * (n + 1) + 1) (k := n + 1 - r)
      (by omega)
    rw [show 2 * (n + 1) + 1 - (n + 1 - r) = n + 1 + r + 1 by omega,
      QAnalogue.qPochhammer_succ_left q q (n + 1 + r)] at hfac
    have hae := map_rrAlpha₂ (Polynomial.aeval q).toRingHom (Polynomial.X : ℤ[X]) r
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X] at hae
    have h1 := mul_inverse_cancel₂ (hpu (n + 1 - r)) hq2 (rrAlpha₂ q r)
      ((1 - q) * qBinom q (2 * (n + 1) + 1) (n + 1 - r))
    rw [show (1 - q) * qBinom q (2 * (n + 1) + 1) (n + 1 - r) * qPochhammer q q (n + 1 - r) *
        qPochhammer (q * q) q (n + 1 + r) = qBinom q (2 * (n + 1) + 1) (n + 1 - r) *
        qPochhammer q q (n + 1 - r) * ((1 - q) * qPochhammer (q * q) q (n + 1 + r)) by ring,
      hfac] at h1
    rw [map_mul, QAnalogue.aeval_polyQBinom, hae, h1]; ring

/-- Once-transformed Bailey pair `(rrAlphaT₁ q, rrBetaT q)` relative to `(1, q)`. -/
theorem isBaileyPair_rrAlphaT₁_rrBetaT {q : R} (hpu : ∀ k, IsUnit (qPochhammer q q k)) :
    IsBaileyPair 1 q (rrAlphaT₁ q) (rrBetaT q) :=
  qBaileyLemma_limit 1 q (rrAlpha₁ q) rrBeta (rrAlphaT₁ q) (rrBetaT q)
    (isBaileyPair_rrAlpha₁_rrBeta hpu) hpu (by simpa using hpu)
    (fun n ↦ by simp [rrAlphaT₁_def]) (fun n ↦ by rw [sum_mul_rrBeta]; simp [rrBetaT_def])

/-- Once-transformed Bailey pair `(rrAlphaT₂ q, rrBetaT q)` relative to `(q, q)`. -/
theorem isBaileyPair_rrAlphaT₂_rrBetaT {q : R} (hpu : ∀ k, IsUnit (qPochhammer q q k)) :
    IsBaileyPair q q (rrAlphaT₂ q) (rrBetaT q) :=
  qBaileyLemma_limit q q (rrAlpha₂ q) rrBeta (rrAlphaT₂ q) (rrBetaT q)
    (isBaileyPair_rrAlpha₂_rrBeta hpu) hpu
    (fun k ↦ isUnit_of_mul_isUnit_right
      (by simpa [QAnalogue.qPochhammer_succ_left] using hpu (k + 1)))
    (fun n ↦ by simp only [rrAlphaT₂_def, rrAlpha₂_def, pow_add]; ring)
    (fun n ↦ by rw [sum_mul_rrBeta]; simp [rrBetaT_def])

end Papers.arxiv_2607_01544
