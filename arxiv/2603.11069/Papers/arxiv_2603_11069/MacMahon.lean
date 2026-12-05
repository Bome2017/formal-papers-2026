module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, "On the 3-adic Valuation
   of a Cubic Binomial Sum", arXiv:2603.11069, https://arxiv.org/abs/2603.11069. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# MacMahon's Cubic Binomial Identity and Transformed Summands

This module formalizes MacMahon's cubic binomial identity and the algebraic transformation of the
cubic binomial sum $S_n = \sum_{r = 0}^n \binom{n}{r}^3 2^r$ into the sum of nonnegative integer
terms $A_r = \binom{n + r}{3r} \binom{2r}{r} \binom{3r}{r} 2^r 3^{n - 2r}$ in Lean with standard
axioms.

All binomial identities are proved combinatorially at the `ℕ` level without factorial division or
characteristic assumptions, using Vandermonde's convolution (`Nat.add_choose_eq`) and absorption /
subset rearrangement (`Nat.choose_mul`, `Nat.choose_symm`). From the Foata–Strehl squared-binomial
expansion and a four-factor binomial rearrangement, we deduce the coefficient-level cubic binomial
identity and lift it via the binomial theorem to any commutative semiring `R`.

## Main declarations

* `Papers.arxiv_2603_11069.add_choose_sq`: the Foata–Strehl squared-binomial identity
  `(a + b).choose a ^ 2 = ∑ k ∈ Finset.range (a + 1), a.choose k * b.choose k *
  (a + b + k).choose k`.
* `Papers.arxiv_2603_11069.choose_two_mul_mul_choose_mul_choose_sub`: four-factor binomial
  rearrangement `n.choose (2 * k) * (2 * k).choose k * (n - 2 * k).choose (r - k) =
  n.choose r * r.choose k * (n - r).choose k` for `k ≤ r`.
* `Papers.arxiv_2603_11069.choose_pow_three`: coefficient-form MacMahon expansion of
  `n.choose r ^ 3` over `Finset.range (min r (n / 2) + 1)`.
* `Papers.arxiv_2603_11069.choose_mul_choose_two_mul_mul_choose_add`: triple-binomial
  rearrangement `n.choose (2 * r) * (2 * r).choose r * (n + r).choose r =
  (n + r).choose (3 * r) * (2 * r).choose r * (3 * r).choose r`.
* `Papers.arxiv_2603_11069.macMahon_identity`,
  `Papers.arxiv_2603_11069.macMahon_identity_of_pos`,
  `Papers.arxiv_2603_11069.macMahon_identity_nat`: MacMahon's homogeneous cubic binomial
  identity over any `CommSemiring` (for all `n : ℕ` and for `1 ≤ n`) and over `ℕ`.
* `Papers.arxiv_2603_11069.sum_range_choose_pow_three`: Franel–MacMahon specialization at
  `x = 1`, `y = 1` expressing `∑ k ∈ Finset.range (n + 1), n.choose k ^ 3`.
* `Papers.arxiv_2603_11069.cubicBinomialSum`: the cubic binomial sum
  $S_n = \sum_{r = 0}^n \binom{n}{r}^3 2^r$, together with small-index evaluations and positivity.
* `Papers.arxiv_2603_11069.macMahonSummand`: the transformed summand
  $A_r = \binom{n + r}{3r} \binom{2r}{r} \binom{3r}{r} 2^r 3^{n - 2r}$, together with positivity
  for `r ≤ n / 2`, vanishing for `n / 2 < r`, and top-index specializations.
* `Papers.arxiv_2603_11069.cubicBinomialSum_eq_sum_choose_two_mul` and
  `Papers.arxiv_2603_11069.cubicBinomialSum_eq_sum_macMahonSummand`: specialization of
  MacMahon's identity at `x = 2`, `y = 1` rewriting $S_n$ in terms of $A_r$.

## Source correspondence

* `3-adic-valuation.tex` (`arXiv:2603.11069`), Section 2:
  - Definition of $S_n$ and base evaluation $S_1 = 3$ (lines 80–82):
    `cubicBinomialSum`, `cubicBinomialSum_one`.
  - Theorem 2, MacMahon's Identity (lines 84–87):
    `macMahon_identity_of_pos`, `macMahon_identity`, `macMahon_identity_nat`.
  - Substitution $x = 2$, $y = 1$ and binomial rearrangement of $S_n$ (lines 88–95):
    `choose_mul_choose_two_mul_mul_choose_add`, `cubicBinomialSum_eq_sum_choose_two_mul`,
    `cubicBinomialSum_eq_sum_macMahonSummand`.
  - Definition of the transformed summands $A_r$ (lines 96–97) and parity decompositions /
    top-index evaluations (lines 110–113, 129–131):
    `macMahonSummand`, `cubicBinomialSum_two_mul`, `cubicBinomialSum_two_mul_add_one`,
    `macMahonSummand_two_mul_self`, `macMahonSummand_two_mul_add_one_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_11069

/-! ### Division-free binomial coefficient identities -/

/-- Vandermonde convolution in symmetric form: `(m + n).choose m` equals the inner product of row
`m` and row `n` of Pascal's triangle over `Finset.range (m + 1)`. -/
private lemma add_choose_left_eq_sum (m n : ℕ) :
    (m + n).choose m = ∑ u ∈ Finset.range (m + 1), m.choose u * n.choose u := by
  rw [Nat.add_comm m n, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hum : u ≤ m := Finset.mem_range_succ_iff.mp hu
  rw [Nat.choose_symm hum, Nat.mul_comm]

/-- Truncated Vandermonde expansion of `(a + b + k).choose k` when `k ≤ a`: terms above `a` vanish
because `k.choose u = 0` for `k < u`. -/
private lemma add_add_choose_eq_sum_range_of_le {a b k : ℕ} (hka : k ≤ a) :
    (a + b + k).choose k = ∑ u ∈ Finset.range (a + 1), (a + b).choose u * k.choose u := by
  rw [← Nat.choose_symm_add, add_choose_left_eq_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono (by lia)) fun u _ hu ↦ ?_
  have hau : a < u := by
    rw [Finset.mem_range] at hu
    lia
  rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hka hau), Nat.mul_zero]

/-- Shifted Vandermonde convolution: for `u ≤ a`, summing `(a - u).choose m * b.choose (u + m)`
over `m ∈ Finset.range (a - u + 1)` yields `(a + b - u).choose a`. -/
private lemma sum_choose_sub_mul_choose_add {a u : ℕ} (hua : u ≤ a) (b : ℕ) :
    ∑ m ∈ Finset.range (a - u + 1), (a - u).choose m * b.choose (u + m) =
      (a + b - u).choose a := by
  have hsplit : a.succ = u + (a - u + 1) := by lia
  have hsub : a + b - u = b + (a - u) := by lia
  symm
  rw [hsub, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hsplit]
  dsimp only
  rw [Finset.sum_range_add]
  have hzero : ∑ j ∈ Finset.range u, b.choose j * (a - u).choose (a - j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by lia : a - u < a - j), Nat.mul_zero]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmu : m ≤ a - u := Finset.mem_range_succ_iff.mp hm
  have hidx : a - (u + m) = a - u - m := by lia
  rw [hidx, Nat.choose_symm hmu, Nat.mul_comm]

/-- Inner sum in the Foata–Strehl calculation: for `u ≤ a`, summing
`a.choose k * b.choose k * k.choose u` over `k ∈ Finset.range (a + 1)` evaluates to
`a.choose u * (a + b - u).choose a`. -/
private lemma sum_choose_mul_choose_mul_choose {a u : ℕ} (hua : u ≤ a) (b : ℕ) :
    ∑ k ∈ Finset.range (a + 1), a.choose k * b.choose k * k.choose u =
      a.choose u * (a + b - u).choose a := by
  have hsplit : a + 1 = u + (a - u + 1) := by lia
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ k ∈ Finset.range u, a.choose k * b.choose k * k.choose u = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt hk, Nat.mul_zero]
  rw [hzero, zero_add, ← sum_choose_sub_mul_choose_add hua b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmul := Nat.choose_mul (n := a) (k := u + m) (s := u) (Nat.le_add_right u m)
  rw [Nat.add_sub_cancel_left] at hmul
  calc
    a.choose (u + m) * b.choose (u + m) * (u + m).choose u
      = a.choose (u + m) * (u + m).choose u * b.choose (u + m) := by ring
    _ = a.choose u * (a - u).choose m * b.choose (u + m) := by rw [hmul]
    _ = a.choose u * ((a - u).choose m * b.choose (u + m)) := by ring

/-- Absorption identity relating `(a + b).choose u * (a + b - u).choose a` and
`(a + b).choose a * b.choose u` whenever `u ≤ a`. -/
private lemma add_choose_mul_sub_choose {a b u : ℕ} (hua : u ≤ a) :
    (a + b).choose u * (a + b - u).choose a = (a + b).choose a * b.choose u := by
  rcases le_or_gt u b with hub | hbu
  · have huab : u ≤ a + b := by lia
    have ha : a ≤ a + b - u := by lia
    rw [← Nat.choose_symm huab, Nat.choose_mul ha]
    have h1 : a + b - a = b := Nat.add_sub_cancel_left a b
    have h2 : a + b - u - a = b - u := by lia
    rw [h1, h2, Nat.choose_symm hub]
  · rw [Nat.choose_eq_zero_of_lt (by lia : a + b - u < a), Nat.mul_zero,
      Nat.choose_eq_zero_of_lt hbu, Nat.mul_zero]

/-- The Foata–Strehl squared-binomial identity: for all natural numbers `a` and `b`,
`(a + b).choose a ^ 2` equals
`∑ k ∈ Finset.range (a + 1), a.choose k * b.choose k * (a + b + k).choose k`. -/
theorem add_choose_sq (a b : ℕ) :
    (a + b).choose a ^ 2 =
      ∑ k ∈ Finset.range (a + 1), a.choose k * b.choose k * (a + b + k).choose k := by
  have hexpand :
      ∑ k ∈ Finset.range (a + 1), a.choose k * b.choose k * (a + b + k).choose k =
        ∑ k ∈ Finset.range (a + 1),
          ∑ u ∈ Finset.range (a + 1),
            (a + b).choose u * (a.choose k * b.choose k * k.choose u) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hka : k ≤ a := Finset.mem_range_succ_iff.mp hk
    rw [add_add_choose_eq_sum_range_of_le hka, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  rw [hexpand, Finset.sum_comm]
  have hinner :
      ∑ u ∈ Finset.range (a + 1),
          ∑ k ∈ Finset.range (a + 1),
            (a + b).choose u * (a.choose k * b.choose k * k.choose u) =
        ∑ u ∈ Finset.range (a + 1), (a + b).choose a * (a.choose u * b.choose u) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hua : u ≤ a := Finset.mem_range_succ_iff.mp hu
    rw [← Finset.mul_sum, sum_choose_mul_choose_mul_choose hua b]
    calc
      (a + b).choose u * (a.choose u * (a + b - u).choose a)
        = (a + b).choose u * (a + b - u).choose a * a.choose u := by ring
      _ = (a + b).choose a * b.choose u * a.choose u := by rw [add_choose_mul_sub_choose hua]
      _ = (a + b).choose a * (a.choose u * b.choose u) := by ring
  rw [hinner, ← Finset.mul_sum, ← add_choose_left_eq_sum a b, sq]

/-- Four-factor binomial rearrangement: for `k ≤ r`,
`n.choose (2 * k) * (2 * k).choose k * (n - 2 * k).choose (r - k)` equals
`n.choose r * r.choose k * (n - r).choose k`. -/
theorem choose_two_mul_mul_choose_mul_choose_sub {n r k : ℕ} (hkr : k ≤ r) :
    n.choose (2 * k) * (2 * k).choose k * (n - 2 * k).choose (r - k) =
      n.choose r * r.choose k * (n - r).choose k := by
  have h1 : n.choose (2 * k) * (2 * k).choose k = n.choose k * (n - k).choose k := by
    have h := Nat.choose_mul (n := n) (k := 2 * k) (s := k) (by lia)
    have hsub : 2 * k - k = k := by lia
    rwa [hsub] at h
  have h2 : n.choose r * r.choose k = n.choose k * (n - k).choose (r - k) :=
    Nat.choose_mul hkr
  have h3 : (n - k).choose k * (n - 2 * k).choose (r - k) =
      (n - k).choose (r - k) * (n - r).choose k := by
    have ha := Nat.choose_mul (n := n - k) (k := r) (s := k) hkr
    have hb := Nat.choose_mul (n := n - k) (k := r) (s := r - k) (Nat.sub_le r k)
    have hsub1 : n - k - k = n - 2 * k := by lia
    have hsub2 : n - k - (r - k) = n - r := by lia
    have hsub3 : r - (r - k) = k := by lia
    rw [hsub1] at ha
    rw [hsub2, hsub3, Nat.choose_symm hkr] at hb
    rw [← ha, hb]
  calc
    n.choose (2 * k) * (2 * k).choose k * (n - 2 * k).choose (r - k)
      = n.choose k * ((n - k).choose k * (n - 2 * k).choose (r - k)) := by rw [h1, Nat.mul_assoc]
    _ = n.choose k * ((n - k).choose (r - k) * (n - r).choose k) := by rw [h3]
    _ = n.choose r * r.choose k * (n - r).choose k := by rw [← Nat.mul_assoc, ← h2]

/-- Coefficient-form MacMahon expansion over `Finset.range (min r (n - r) + 1)`, matching the exact
support of the shifted binomial convolution. -/
private lemma choose_pow_three_eq_sum_min_sub (n r : ℕ) :
    n.choose r ^ 3 =
      ∑ k ∈ Finset.range (min r (n - r) + 1),
        n.choose (2 * k) * (2 * k).choose k * (n + k).choose k * (n - 2 * k).choose (r - k) := by
  rcases lt_or_ge n r with hnr | hrn
  · have hsub : n - r = 0 := by lia
    simp only [hsub, Nat.min_zero, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero,
      Nat.choose_zero_right, add_zero, Nat.sub_zero, one_mul, Nat.choose_eq_zero_of_lt hnr,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  · have hsq := add_choose_sq r (n - r)
    have hadd : r + (n - r) = n := Nat.add_sub_of_le hrn
    rw [hadd] at hsq
    have hcube :
        n.choose r ^ 3 =
          ∑ k ∈ Finset.range (r + 1),
            n.choose r * r.choose k * (n - r).choose k * (n + k).choose k := by
      calc
        n.choose r ^ 3 = n.choose r * n.choose r ^ 2 := by ring
        _ = n.choose r *
              ∑ k ∈ Finset.range (r + 1),
                r.choose k * (n - r).choose k * (n + k).choose k := by rw [hsq]
        _ = ∑ k ∈ Finset.range (r + 1),
              n.choose r * r.choose k * (n - r).choose k * (n + k).choose k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
    rw [hcube]
    have htrunc :
        ∑ k ∈ Finset.range (r + 1),
            n.choose r * r.choose k * (n - r).choose k * (n + k).choose k =
          ∑ k ∈ Finset.range (min r (n - r) + 1),
            n.choose r * r.choose k * (n - r).choose k * (n + k).choose k := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by lia)) fun k hk1 hk2 ↦ ?_
      rw [Finset.mem_range] at hk1 hk2
      have hgt : n - r < k := by lia
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.mul_zero, Nat.zero_mul]
    rw [htrunc]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hkr : k ≤ r := by lia
    rw [← choose_two_mul_mul_choose_mul_choose_sub hkr]
    ring

/-- Coefficient-form MacMahon identity: for all `n r : ℕ`, `n.choose r ^ 3` expands over
`k ∈ Finset.range (min r (n / 2) + 1)` as a sum of products of four binomial coefficients. -/
theorem choose_pow_three (n r : ℕ) :
    n.choose r ^ 3 =
      ∑ k ∈ Finset.range (min r (n / 2) + 1),
        n.choose (2 * k) * (2 * k).choose k * (n + k).choose k * (n - 2 * k).choose (r - k) := by
  rw [choose_pow_three_eq_sum_min_sub n r]
  refine Finset.sum_subset (Finset.range_mono (by lia)) fun k hk1 hk2 ↦ ?_
  rw [Finset.mem_range] at hk1 hk2
  have hkr : k ≤ r := by lia
  have hgt : n - r < k := by lia
  have hrearr := choose_two_mul_mul_choose_mul_choose_sub (n := n) hkr
  calc
    n.choose (2 * k) * (2 * k).choose k * (n + k).choose k * (n - 2 * k).choose (r - k)
      = n.choose (2 * k) * (2 * k).choose k * (n - 2 * k).choose (r - k) *
          (n + k).choose k := by ring
    _ = n.choose r * r.choose k * (n - r).choose k * (n + k).choose k := by rw [hrearr]
    _ = 0 := by rw [Nat.choose_eq_zero_of_lt hgt, Nat.mul_zero, Nat.zero_mul]

/-- Triple-binomial rearrangement transforming `n.choose (2 * r) * (2 * r).choose r *
(n + r).choose r` into `(n + r).choose (3 * r) * (2 * r).choose r * (3 * r).choose r`. -/
theorem choose_mul_choose_two_mul_mul_choose_add (n r : ℕ) :
    n.choose (2 * r) * (2 * r).choose r * (n + r).choose r =
      (n + r).choose (3 * r) * (2 * r).choose r * (3 * r).choose r := by
  have h := Nat.choose_mul (n := n + r) (k := 3 * r) (s := r) (by lia)
  have h1 : n + r - r = n := Nat.add_sub_cancel n r
  have h2 : 3 * r - r = 2 * r := by lia
  rw [h1, h2] at h
  calc
    n.choose (2 * r) * (2 * r).choose r * (n + r).choose r
      = (n + r).choose r * n.choose (2 * r) * (2 * r).choose r := by ring
    _ = (n + r).choose (3 * r) * (3 * r).choose r * (2 * r).choose r := by rw [← h]
    _ = (n + r).choose (3 * r) * (2 * r).choose r * (3 * r).choose r := by ring

/-! ### MacMahon's cubic binomial identity -/

/-- MacMahon's cubic binomial identity over any commutative semiring `R`: for all `n : ℕ` and
`x y : R`, the homogeneous cubic binomial sum
`∑ k ∈ Finset.range (n + 1), (n.choose k : R) ^ 3 * x ^ k * y ^ (n - k)` equals
`∑ k ∈ Finset.range (n / 2 + 1), (n.choose (2 * k) : R) * ((2 * k).choose k : R) *
((n + k).choose k : R) * x ^ k * y ^ k * (x + y) ^ (n - 2 * k)`. -/
theorem macMahon_identity {R : Type*} [CommSemiring R] (n : ℕ) (x y : R) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : R) ^ 3 * x ^ k * y ^ (n - k) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (n.choose (2 * k) : R) * ((2 * k).choose k : R) * ((n + k).choose k : R) *
          x ^ k * y ^ k * (x + y) ^ (n - 2 * k) := by
  have hlhs :
      ∑ r ∈ Finset.range (n + 1), (n.choose r : R) ^ 3 * x ^ r * y ^ (n - r) =
        ∑ r ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (min r (n - r) + 1),
            (n.choose (2 * k) : R) * ((2 * k).choose k : R) * ((n + k).choose k : R) *
              ((n - 2 * k).choose (r - k) : R) * x ^ r * y ^ (n - r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Nat.cast_pow, choose_pow_three_eq_sum_min_sub n r, Nat.cast_sum, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have hrhs :
      ∑ k ∈ Finset.range (n / 2 + 1),
          (n.choose (2 * k) : R) * ((2 * k).choose k : R) * ((n + k).choose k : R) *
            x ^ k * y ^ k * (x + y) ^ (n - 2 * k) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          ∑ j ∈ Finset.range (n - 2 * k + 1),
            (n.choose (2 * k) : R) * ((2 * k).choose k : R) * ((n + k).choose k : R) *
              ((n - 2 * k).choose j : R) * x ^ (k + j) * y ^ (n - (k + j)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [add_pow x y (n - 2 * k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : k + (n - 2 * k - j) = n - (k + j) := by lia
    calc
      (n.choose (2 * k) : R) * ((2 * k).choose k : R) * ((n + k).choose k : R) *
          x ^ k * y ^ k * (x ^ j * y ^ (n - 2 * k - j) * ((n - 2 * k).choose j : R))
        = (n.choose (2 * k) : R) * ((2 * k).choose k : R) * ((n + k).choose k : R) *
            ((n - 2 * k).choose j : R) * (x ^ k * x ^ j) *
              (y ^ k * y ^ (n - 2 * k - j)) := by ring
      _ = (n.choose (2 * k) : R) * ((2 * k).choose k : R) * ((n + k).choose k : R) *
            ((n - 2 * k).choose j : R) * x ^ (k + j) * y ^ (n - (k + j)) := by
          rw [← pow_add, ← pow_add, hexp]
  rw [hlhs, hrhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    lia
  · rintro ⟨k, j⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    lia
  · rintro ⟨r, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hadd : k + (r - k) = r := by lia
    simp only [hadd]
  · rintro ⟨k, j⟩ _
    have hsub : k + j - k = j := by lia
    simp only [hsub]
  · rintro ⟨r, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hadd : k + (r - k) = r := by lia
    dsimp only
    rw [hadd]

/-- MacMahon's cubic binomial identity stated for positive integers `1 ≤ n` over any commutative
semiring `R`. -/
theorem macMahon_identity_of_pos {R : Type*} [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) (x y : R) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : R) ^ 3 * x ^ k * y ^ (n - k) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (n.choose (2 * k) : R) * ((2 * k).choose k : R) * ((n + k).choose k : R) *
          x ^ k * y ^ k * (x + y) ^ (n - 2 * k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact macMahon_identity (1 + m) x y

/-- Cast-free MacMahon cubic binomial identity over `ℕ`. -/
theorem macMahon_identity_nat (n x y : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k ^ 3 * x ^ k * y ^ (n - k) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        n.choose (2 * k) * (2 * k).choose k * (n + k).choose k *
          x ^ k * y ^ k * (x + y) ^ (n - 2 * k) := by
  simpa using macMahon_identity (R := ℕ) n x y

/-- Franel–MacMahon unweighted cubic binomial sum identity obtained by specializing `x = 1` and
`y = 1`: `∑ k ∈ Finset.range (n + 1), n.choose k ^ 3` equals
`∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * (2 * k).choose k * (n + k).choose k *
2 ^ (n - 2 * k)`. -/
theorem sum_range_choose_pow_three (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k ^ 3 =
      ∑ k ∈ Finset.range (n / 2 + 1),
        n.choose (2 * k) * (2 * k).choose k * (n + k).choose k * 2 ^ (n - 2 * k) := by
  simpa only [one_pow, mul_one, Nat.reduceAdd] using macMahon_identity_nat n 1 1

/-! ### The cubic binomial sum $S_n$ and transformed summands $A_r$ -/

/-- The cubic binomial sum $S_n = \sum_{r = 0}^n \binom{n}{r}^3 2^r$. -/
def cubicBinomialSum (n : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (n + 1), n.choose r ^ 3 * 2 ^ r

/-- Explicit unfolding of `cubicBinomialSum`. -/
theorem cubicBinomialSum_def (n : ℕ) :
    cubicBinomialSum n = ∑ r ∈ Finset.range (n + 1), n.choose r ^ 3 * 2 ^ r := by
  rfl

@[simp, grind =]
theorem cubicBinomialSum_zero : cubicBinomialSum 0 = 1 := by
  rfl

@[simp, grind =]
theorem cubicBinomialSum_one : cubicBinomialSum 1 = 3 := by
  rfl

/-- Evaluation of `cubicBinomialSum` at `n = 2`: $S_2 = 1 + 8 \cdot 2 + 4 = 21$. -/
theorem cubicBinomialSum_two : cubicBinomialSum 2 = 21 := by
  rfl

/-- Evaluation of `cubicBinomialSum` at `n = 3`:
$S_3 = 1 + 27 \cdot 2 + 27 \cdot 4 + 8 = 171$. -/
theorem cubicBinomialSum_three : cubicBinomialSum 3 = 171 := by
  rfl

/-- Evaluation of `cubicBinomialSum` at `n = 4`:
$S_4 = 1 + 64 \cdot 2 + 216 \cdot 4 + 64 \cdot 8 + 16 = 1521$. -/
theorem cubicBinomialSum_four : cubicBinomialSum 4 = 1521 := by
  rfl

/-- For every natural number `n`, `cubicBinomialSum n` is strictly positive. -/
theorem cubicBinomialSum_pos (n : ℕ) : 0 < cubicBinomialSum n := by
  rw [cubicBinomialSum_def, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_pow, pow_zero, mul_one]
  lia

/-- For every natural number `n`, `cubicBinomialSum n` is nonzero. -/
theorem cubicBinomialSum_ne_zero (n : ℕ) : cubicBinomialSum n ≠ 0 :=
  (cubicBinomialSum_pos n).ne'

/-- The transformed MacMahon summand
$A_r = \binom{n + r}{3r} \binom{2r}{r} \binom{3r}{r} 2^r 3^{n - 2r}$. -/
def macMahonSummand (n r : ℕ) : ℕ :=
  (n + r).choose (3 * r) * (2 * r).choose r * (3 * r).choose r * 2 ^ r * 3 ^ (n - 2 * r)

/-- Explicit unfolding of `macMahonSummand`. -/
theorem macMahonSummand_def (n r : ℕ) :
    macMahonSummand n r =
      (n + r).choose (3 * r) * (2 * r).choose r * (3 * r).choose r * 2 ^ r * 3 ^ (n - 2 * r) := by
  rfl

@[simp, grind =]
theorem macMahonSummand_zero_right (n : ℕ) : macMahonSummand n 0 = 3 ^ n := by
  simp [macMahonSummand_def]

/-- Alternative representation of `macMahonSummand n r` before applying the triple-binomial
rearrangement: `n.choose (2 * r) * (2 * r).choose r * (n + r).choose r * 2 ^ r * 3 ^ (n - 2 * r)`.
-/
theorem macMahonSummand_eq_choose_two_mul (n r : ℕ) :
    macMahonSummand n r =
      n.choose (2 * r) * (2 * r).choose r * (n + r).choose r * 2 ^ r * 3 ^ (n - 2 * r) := by
  rw [macMahonSummand_def, ← choose_mul_choose_two_mul_mul_choose_add]

/-- Every summand `macMahonSummand n r` in the active range `r ≤ n / 2` is strictly positive. -/
theorem macMahonSummand_pos {n r : ℕ} (hr : r ≤ n / 2) : 0 < macMahonSummand n r := by
  rw [macMahonSummand_def]
  have h1 : 0 < (n + r).choose (3 * r) := Nat.choose_pos (by lia)
  have h2 : 0 < (2 * r).choose r := Nat.choose_pos (by lia)
  have h3 : 0 < (3 * r).choose r := Nat.choose_pos (by lia)
  positivity

/-- Every summand `macMahonSummand n r` in the active range `r ≤ n / 2` is nonzero. -/
theorem macMahonSummand_ne_zero {n r : ℕ} (hr : r ≤ n / 2) : macMahonSummand n r ≠ 0 :=
  (macMahonSummand_pos hr).ne'

/-- Outside the active range (`n / 2 < r`), `macMahonSummand n r` vanishes because
`n + r < 3 * r`. -/
theorem macMahonSummand_eq_zero_of_lt {n r : ℕ} (hr : n / 2 < r) : macMahonSummand n r = 0 := by
  rw [macMahonSummand_def, Nat.choose_eq_zero_of_lt (by lia : n + r < 3 * r)]
  simp only [zero_mul]

/-- Top-index summand for even `n = 2 * m`:
$A_m = \binom{2m}{m} \binom{3m}{m} 2^m$. -/
theorem macMahonSummand_two_mul_self (m : ℕ) :
    macMahonSummand (2 * m) m = (2 * m).choose m * (3 * m).choose m * 2 ^ m := by
  rw [macMahonSummand_def]
  have hadd : 2 * m + m = 3 * m := by lia
  rw [hadd, Nat.choose_self, Nat.sub_self, pow_zero, one_mul, mul_one]

/-- Top-index summand for odd `n = 2 * m + 1`:
$A_m = (3m + 1) \binom{2m}{m} \binom{3m}{m} 2^m \cdot 3$. -/
theorem macMahonSummand_two_mul_add_one_self (m : ℕ) :
    macMahonSummand (2 * m + 1) m =
      (3 * m + 1) * (2 * m).choose m * (3 * m).choose m * 2 ^ m * 3 := by
  rw [macMahonSummand_def]
  have hadd : 2 * m + 1 + m = 3 * m + 1 := by lia
  have hsub : 2 * m + 1 - 2 * m = 1 := by lia
  rw [hadd, hsub, Nat.choose_succ_self_right, pow_one]

/-- Specialization of MacMahon's identity at `x = 2`, `y = 1`:
$S_n = \sum_{r = 0}^{\lfloor n / 2 \rfloor} \binom{n}{2r} \binom{2r}{r} \binom{n + r}{r}
2^r 3^{n - 2r}$. -/
theorem cubicBinomialSum_eq_sum_choose_two_mul (n : ℕ) :
    cubicBinomialSum n =
      ∑ r ∈ Finset.range (n / 2 + 1),
        n.choose (2 * r) * (2 * r).choose r * (n + r).choose r * 2 ^ r * 3 ^ (n - 2 * r) := by
  rw [cubicBinomialSum_def]
  simpa only [one_pow, mul_one, Nat.reduceAdd] using macMahon_identity_nat n 2 1

/-- Transformed MacMahon representation of $S_n$:
$S_n = \sum_{r = 0}^{\lfloor n / 2 \rfloor} A_r$. -/
theorem cubicBinomialSum_eq_sum_macMahonSummand (n : ℕ) :
    cubicBinomialSum n = ∑ r ∈ Finset.range (n / 2 + 1), macMahonSummand n r := by
  rw [cubicBinomialSum_eq_sum_choose_two_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [macMahonSummand_eq_choose_two_mul]

/-- Parity specialization of `cubicBinomialSum_eq_sum_macMahonSummand` for even `n = 2 * m`. -/
theorem cubicBinomialSum_two_mul (m : ℕ) :
    cubicBinomialSum (2 * m) = ∑ r ∈ Finset.range (m + 1), macMahonSummand (2 * m) r := by
  have hdiv : 2 * m / 2 = m := by lia
  rw [cubicBinomialSum_eq_sum_macMahonSummand, hdiv]

/-- Parity specialization of `cubicBinomialSum_eq_sum_macMahonSummand` for odd `n = 2 * m + 1`. -/
theorem cubicBinomialSum_two_mul_add_one (m : ℕ) :
    cubicBinomialSum (2 * m + 1) =
      ∑ r ∈ Finset.range (m + 1), macMahonSummand (2 * m + 1) r := by
  have hdiv : (2 * m + 1) / 2 = m := by lia
  rw [cubicBinomialSum_eq_sum_macMahonSummand, hdiv]

end Papers.arxiv_2603_11069
