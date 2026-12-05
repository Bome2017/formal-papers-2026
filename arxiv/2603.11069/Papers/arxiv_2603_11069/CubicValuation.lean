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

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2603_11069.MacMahon

import PaperLib.Data.Nat.RadixCarry
import TauCeti.Data.Nat.Digits

/-!
# 3-adic Valuation of the Cubic Binomial Sum

This module formalizes the exact 3-adic valuation formula for the cubic binomial sum
$S_n = \sum_{r = 0}^n \binom{n}{r}^3 2^r$ under standard Lean axioms, proving Iverson's
affirmative resolution of the conjecture of Alekseyev, Amdeberhan, Shallit, and Vukusic.

Starting from the transformed MacMahon representation
$S_n = \sum_{r = 0}^{\lfloor n / 2 \rfloor} A_r$ proven in
`Papers.arxiv_2603_11069.MacMahon`, we apply Legendre's formula in base $3$ to evaluate
$\nu_3(\binom{2k}{k}\binom{3k}{k}) = s_3(k)$, split $n$ by parity to isolate the unique
minimum-valuation summand $A_{\lfloor n/2 \rfloor}$ via ternary digit-sum subadditivity, and
conclude via an elementary ultrametric unique-minimum sum lemma over `ℕ`.

## Main declarations

* `Papers.arxiv_2603_11069.sum_digits_three_mul`: invariance of the base-3 digit sum under
  multiplication by `3`.
* `Papers.arxiv_2603_11069.two_mul_padicValNat_three_factorial` and
  `Papers.arxiv_2603_11069.two_mul_multiplicity_three_factorial`: Legendre's formula at `p = 3`.
* `Papers.arxiv_2603_11069.padicValNat_three_choose_two_mul_mul_choose_three_mul` and
  `Papers.arxiv_2603_11069.multiplicity_three_choose_two_mul_mul_choose_three_mul`: exact
  3-adic valuation `s_3(k)` of `(2 * k).choose k * (3 * k).choose k`.
* `Papers.arxiv_2603_11069.padicValNat_sum_range_succ_eq_last_of_lt` and
  `Papers.arxiv_2603_11069.multiplicity_sum_range_succ_eq_last_of_lt`: ultrametric
  unique-minimum valuation lemma for finite sums in `ℕ`.
* `Papers.arxiv_2603_11069.padicValNat_three_cubicBinomialSum_two_mul` and
  `Papers.arxiv_2603_11069.padicValNat_three_cubicBinomialSum_two_mul_add_one`: parity-split
  3-adic valuations of `cubicBinomialSum (2 * m)` and `cubicBinomialSum (2 * m + 1)`.
* `Papers.arxiv_2603_11069.padicValNat_three_sum_choose_pow_three_mul_two_pow`,
  `Papers.arxiv_2603_11069.multiplicity_three_sum_choose_pow_three_mul_two_pow`,
  `Papers.arxiv_2603_11069.padicValInt_three_sum_choose_pow_three_mul_two_pow`, and
  `Papers.arxiv_2603_11069.padicValNat_three_cubicBinomialSum`: main valuation theorem in
  `padicValNat`, `multiplicity`, `padicValInt`, and unconditional forms.
* Concrete valuations for `n = 2, 3, 4, 5, 6`, exhibiting the strict drop
  `padicValNat 3 (cubicBinomialSum 6) < padicValNat 3 (cubicBinomialSum 5)`.

## Source correspondence

* `3-adic-valuation.tex` (`arXiv:2603.11069`):
  - Section 1, Theorem 1 (lines 67–77) and Section 2 conclusion (lines 147–149):
    `padicValNat_three_sum_choose_pow_three_mul_two_pow`,
    `multiplicity_three_sum_choose_pow_three_mul_two_pow`,
    `padicValInt_three_sum_choose_pow_three_mul_two_pow`, `padicValNat_three_cubicBinomialSum`,
    `multiplicity_three_cubicBinomialSum`, `padicValNat_three_cubicBinomialSum_of_odd`,
    `padicValNat_three_cubicBinomialSum_of_even`.
  - Section 2, base case `n = 1` (line 82):
    `padicValNat_three_cubicBinomialSum_one`, `multiplicity_three_cubicBinomialSum_one`.
  - Section 2, Legendre computation and Equation `\label{eq:valuation}` (lines 98–106):
    `sum_digits_three_mul`, `choose_two_mul_mul_choose_three_mul_mul_factorial_cube`,
    `two_mul_padicValNat_three_factorial`, `two_mul_multiplicity_three_factorial`,
    `padicValNat_three_choose_two_mul_mul_choose_three_mul`,
    `multiplicity_three_choose_two_mul_mul_choose_three_mul`,
    `padicValNat_three_choose_two_mul_mul_choose_three_mul_of_pos`.
  - Section 2, Case 1: even `n = 2 * m` (lines 109–127):
    `padicValNat_three_macMahonSummand_two_mul_self`,
    `padicValNat_three_macMahonSummand_two_mul_ge`,
    `padicValNat_three_cubicBinomialSum_two_mul` (and `multiplicity` counterparts).
  - Section 2, Case 2: odd `n = 2 * m + 1` (lines 128–145):
    `padicValNat_three_macMahonSummand_two_mul_add_one_self`,
    `padicValNat_three_macMahonSummand_two_mul_add_one_ge`,
    `padicValNat_three_cubicBinomialSum_two_mul_add_one` (and `multiplicity` counterparts).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_11069

/-! ### Ternary digit-sum identities and Legendre's valuation formula -/

/-- Multiplying a natural number by `3` prepends a trailing zero digit in base `3`, leaving its
ternary digit sum unchanged. -/
theorem sum_digits_three_mul (k : ℕ) : (Nat.digits 3 (3 * k)).sum = (Nat.digits 3 k).sum := by
  simpa only [zero_add] using Nat.sum_digits_add_mul (b := 3) (j := 0) (by decide) k

/-- Factorial identity expressing `(2 * k).choose k * (3 * k).choose k * k! ^ 3` as `(3 * k)!`.
-/
theorem choose_two_mul_mul_choose_three_mul_mul_factorial_cube (k : ℕ) :
    (2 * k).choose k * (3 * k).choose k * k.factorial ^ 3 = (3 * k).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by lia : k ≤ 2 * k)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by lia : k ≤ 3 * k)
  rw [show 2 * k - k = k by lia] at h1
  rw [show 3 * k - k = 2 * k by lia] at h2
  rw [← h2, ← h1]
  ring

/-- Legendre's formula specialized to base `3` in terms of `multiplicity`:
`2 * multiplicity 3 k! = k - (Nat.digits 3 k).sum`. -/
theorem two_mul_multiplicity_three_factorial (k : ℕ) :
    2 * multiplicity 3 k.factorial = k - (Nat.digits 3 k).sum := by
  simpa using Nat.Prime.sub_one_mul_multiplicity_factorial (n := k) Nat.prime_three

/-- Legendre's formula specialized to base `3` in terms of `padicValNat`:
`2 * padicValNat 3 k! = k - (Nat.digits 3 k).sum`. -/
theorem two_mul_padicValNat_three_factorial (k : ℕ) :
    2 * padicValNat 3 k.factorial = k - (Nat.digits 3 k).sum := by
  rw [Nat.padicValNat_def]
  exact two_mul_multiplicity_three_factorial k

/-- For every `k : ℕ`, the `3`-adic multiplicity of `(2 * k).choose k * (3 * k).choose k` equals
the base-`3` digit sum of `k`. -/
theorem multiplicity_three_choose_two_mul_mul_choose_three_mul (k : ℕ) :
    multiplicity 3 ((2 * k).choose k * (3 * k).choose k) = (Nat.digits 3 k).sum := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hne1 : (2 * k).choose k * (3 * k).choose k ≠ 0 :=
    Nat.mul_ne_zero (Nat.choose_pos (by lia)).ne' (Nat.choose_pos (by lia)).ne'
  have hne2 : k.factorial ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.factorial_ne_zero k)
  have hmul := congrArg (multiplicity 3) (choose_two_mul_mul_choose_three_mul_mul_factorial_cube k)
  rw [Nat.multiplicity_mul hne1 hne2, Nat.multiplicity_pow] at hmul
  have h2 := congrArg (2 * ·) hmul
  rw [Nat.mul_add, ← Nat.mul_assoc 2 3 _, Nat.mul_comm 2 3, Nat.mul_assoc 3 2 _,
    two_mul_multiplicity_three_factorial, two_mul_multiplicity_three_factorial,
    sum_digits_three_mul] at h2
  have hle_k : (Nat.digits 3 k).sum ≤ k := Nat.digit_sum_le 3 k
  have hle_3k : (Nat.digits 3 k).sum ≤ 3 * k := hle_k.trans (by lia)
  lia

/-- For every `k : ℕ`, `padicValNat 3 ((2 * k).choose k * (3 * k).choose k)` equals the base-`3`
digit sum of `k`. -/
theorem padicValNat_three_choose_two_mul_mul_choose_three_mul (k : ℕ) :
    padicValNat 3 ((2 * k).choose k * (3 * k).choose k) = (Nat.digits 3 k).sum := by
  rw [Nat.padicValNat_def]
  exact multiplicity_three_choose_two_mul_mul_choose_three_mul k

/-- Positive-integer specialization (`1 ≤ k`) of
`multiplicity_three_choose_two_mul_mul_choose_three_mul`. -/
theorem multiplicity_three_choose_two_mul_mul_choose_three_mul_of_pos {k : ℕ} (hk : 1 ≤ k) :
    multiplicity 3 ((2 * k).choose k * (3 * k).choose k) = (Nat.digits 3 k).sum := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact multiplicity_three_choose_two_mul_mul_choose_three_mul (1 + m)

/-- Positive-integer specialization (`1 ≤ k`) of
`padicValNat_three_choose_two_mul_mul_choose_three_mul`. -/
theorem padicValNat_three_choose_two_mul_mul_choose_three_mul_of_pos {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 3 ((2 * k).choose k * (3 * k).choose k) = (Nat.digits 3 k).sum := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact padicValNat_three_choose_two_mul_mul_choose_three_mul (1 + m)

/-! ### Ultrametric unique-minimum valuation for finite sums -/

/-- If `f m ≠ 0` and `p ^ (multiplicity p (f m) + 1)` divides `f r` for every `r < m`, then the
`p`-adic multiplicity of `∑ r ∈ Finset.range (m + 1), f r` equals `multiplicity p (f m)`. -/
theorem multiplicity_sum_range_succ_eq_last_of_pow_dvd {p m : ℕ} (hp : p.Prime) {f : ℕ → ℕ}
    (hm : f m ≠ 0) (hr : ∀ r < m, p ^ (multiplicity p (f m) + 1) ∣ f r) :
    multiplicity p (∑ r ∈ Finset.range (m + 1), f r) = multiplicity p (f m) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := multiplicity p (f m)
  set R := ∑ r ∈ Finset.range m, f r
  have hdvdR1 : p ^ (v + 1) ∣ R :=
    Finset.dvd_sum fun r hr' ↦ hr r (Finset.mem_range.mp hr')
  have hdvdR : p ^ v ∣ R := (pow_dvd_pow p (Nat.le_succ v)).trans hdvdR1
  have hdvdfm : p ^ v ∣ f m := pow_multiplicity_dvd p (f m)
  have hdvdS : p ^ v ∣ R + f m := dvd_add hdvdR hdvdfm
  have hndvdS : ¬ p ^ (v + 1) ∣ R + f m := by
    intro hsum
    exact pow_succ_multiplicity_not_dvd hm ((Nat.dvd_add_right hdvdR1).mp hsum)
  rw [Finset.sum_range_succ]
  exact multiplicity_eq_of_dvd_of_not_dvd hdvdS hndvdS

/-- If `f m ≠ 0` and `multiplicity p (f m) < multiplicity p (f r)` for every `r < m`, then the
`p`-adic multiplicity of `∑ r ∈ Finset.range (m + 1), f r` equals `multiplicity p (f m)`. -/
theorem multiplicity_sum_range_succ_eq_last_of_lt {p m : ℕ} (hp : p.Prime) {f : ℕ → ℕ}
    (hm : f m ≠ 0) (hr : ∀ r < m, multiplicity p (f m) < multiplicity p (f r)) :
    multiplicity p (∑ r ∈ Finset.range (m + 1), f r) = multiplicity p (f m) :=
  multiplicity_sum_range_succ_eq_last_of_pow_dvd hp hm fun r hrm ↦
    (pow_dvd_pow p (hr r hrm)).trans (pow_multiplicity_dvd p (f r))

/-- Divisibility form of the ultrametric unique-minimum valuation lemma for `padicValNat`. -/
theorem padicValNat_sum_range_succ_eq_last_of_pow_dvd {p m : ℕ} (hp : p.Prime) {f : ℕ → ℕ}
    (hm : f m ≠ 0) (hr : ∀ r < m, p ^ (padicValNat p (f m) + 1) ∣ f r) :
    padicValNat p (∑ r ∈ Finset.range (m + 1), f r) = padicValNat p (f m) := by
  simp only [Nat.padicValNat_def] at hr ⊢
  exact multiplicity_sum_range_succ_eq_last_of_pow_dvd hp hm hr

/-- If `f m ≠ 0` and `padicValNat p (f m) < padicValNat p (f r)` for every `r < m`, then
`padicValNat p (∑ r ∈ Finset.range (m + 1), f r) = padicValNat p (f m)`. -/
theorem padicValNat_sum_range_succ_eq_last_of_lt {p m : ℕ} (hp : p.Prime) {f : ℕ → ℕ}
    (hm : f m ≠ 0) (hr : ∀ r < m, padicValNat p (f m) < padicValNat p (f r)) :
    padicValNat p (∑ r ∈ Finset.range (m + 1), f r) = padicValNat p (f m) := by
  simp only [Nat.padicValNat_def] at hr ⊢
  exact multiplicity_sum_range_succ_eq_last_of_lt hp hm hr

/-! ### Even parity case: $n = 2m$ -/

/-- Exact `3`-adic multiplicity of the top transformed summand `macMahonSummand (2 * m) m`. -/
theorem multiplicity_three_macMahonSummand_two_mul_self (m : ℕ) :
    multiplicity 3 (macMahonSummand (2 * m) m) = (Nat.digits 3 m).sum := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : (2 * m).choose m * (3 * m).choose m ≠ 0 :=
    Nat.mul_ne_zero (Nat.choose_pos (by lia)).ne' (Nat.choose_pos (by lia)).ne'
  have h2 : (2 : ℕ) ^ m ≠ 0 := pow_ne_zero m (by decide)
  have h32 : multiplicity 3 2 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  rw [macMahonSummand_two_mul_self, Nat.multiplicity_mul h1 h2, Nat.multiplicity_pow, h32,
    mul_zero, add_zero, multiplicity_three_choose_two_mul_mul_choose_three_mul]

/-- Exact `3`-adic valuation of the top transformed summand `macMahonSummand (2 * m) m`. -/
theorem padicValNat_three_macMahonSummand_two_mul_self (m : ℕ) :
    padicValNat 3 (macMahonSummand (2 * m) m) = (Nat.digits 3 m).sum := by
  rw [Nat.padicValNat_def]
  exact multiplicity_three_macMahonSummand_two_mul_self m

/-- Lower bound on the `3`-adic multiplicity of `macMahonSummand (2 * m) r` for `r < m`:
`(Nat.digits 3 m).sum + 1 ≤ multiplicity 3 (macMahonSummand (2 * m) r)`. -/
theorem multiplicity_three_macMahonSummand_two_mul_ge {m r : ℕ} (hr : r < m) :
    (Nat.digits 3 m).sum + 1 ≤ multiplicity 3 (macMahonSummand (2 * m) r) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdecomp :
      macMahonSummand (2 * m) r =
        ((2 * r).choose r * (3 * r).choose r) * 3 ^ (2 * m - 2 * r) *
          ((2 * m + r).choose (3 * r) * 2 ^ r) := by
    rw [macMahonSummand_def]
    ring
  have hA : (2 * r).choose r * (3 * r).choose r ≠ 0 :=
    Nat.mul_ne_zero (Nat.choose_pos (by lia)).ne' (Nat.choose_pos (by lia)).ne'
  have hB : (3 : ℕ) ^ (2 * m - 2 * r) ≠ 0 := pow_ne_zero _ (by decide)
  have hC : (2 * m + r).choose (3 * r) * 2 ^ r ≠ 0 :=
    Nat.mul_ne_zero (Nat.choose_pos (by lia)).ne' (pow_ne_zero _ (by decide))
  have hval :
      multiplicity 3 (macMahonSummand (2 * m) r) =
        (Nat.digits 3 r).sum + (2 * m - 2 * r) +
          multiplicity 3 ((2 * m + r).choose (3 * r) * 2 ^ r) := by
    rw [hdecomp, Nat.multiplicity_mul (Nat.mul_ne_zero hA hB) hC, Nat.multiplicity_mul hA hB,
      multiplicity_three_choose_two_mul_mul_choose_three_mul, Nat.multiplicity_prime_pow]
  have hsubadd : (Nat.digits 3 m).sum ≤ (Nat.digits 3 (m - r)).sum + (Nat.digits 3 r).sum := by
    conv_lhs => rw [← Nat.sub_add_cancel hr.le]
    exact Nat.sum_digits_add_le 3 (m - r) r
  have hdig : (Nat.digits 3 (m - r)).sum ≤ m - r := Nat.digit_sum_le 3 (m - r)
  lia

/-- Lower bound on `padicValNat 3 (macMahonSummand (2 * m) r)` for `r < m`:
`(Nat.digits 3 m).sum + 1 ≤ padicValNat 3 (macMahonSummand (2 * m) r)`. -/
theorem padicValNat_three_macMahonSummand_two_mul_ge {m r : ℕ} (hr : r < m) :
    (Nat.digits 3 m).sum + 1 ≤ padicValNat 3 (macMahonSummand (2 * m) r) := by
  rw [Nat.padicValNat_def]
  exact multiplicity_three_macMahonSummand_two_mul_ge hr

/-- Exact `3`-adic multiplicity of `cubicBinomialSum (2 * m)` for every `m : ℕ`. -/
theorem multiplicity_three_cubicBinomialSum_two_mul (m : ℕ) :
    multiplicity 3 (cubicBinomialSum (2 * m)) = (Nat.digits 3 m).sum := by
  rw [cubicBinomialSum_two_mul, ← multiplicity_three_macMahonSummand_two_mul_self m]
  refine multiplicity_sum_range_succ_eq_last_of_lt Nat.prime_three
    (macMahonSummand_ne_zero (by lia : m ≤ 2 * m / 2)) fun r hr ↦ ?_
  rw [multiplicity_three_macMahonSummand_two_mul_self]
  exact Nat.lt_of_succ_le (multiplicity_three_macMahonSummand_two_mul_ge hr)

/-- Exact `3`-adic valuation of `cubicBinomialSum (2 * m)` for every `m : ℕ`. -/
theorem padicValNat_three_cubicBinomialSum_two_mul (m : ℕ) :
    padicValNat 3 (cubicBinomialSum (2 * m)) = (Nat.digits 3 m).sum := by
  rw [Nat.padicValNat_def]
  exact multiplicity_three_cubicBinomialSum_two_mul m

/-! ### Odd parity case: $n = 2m + 1$ -/

/-- Base case `n = 1`: `multiplicity 3 (cubicBinomialSum 1) = (Nat.digits 3 0).sum + 1`. -/
theorem multiplicity_three_cubicBinomialSum_one :
    multiplicity 3 (cubicBinomialSum 1) = (Nat.digits 3 0).sum + 1 := by
  rw [cubicBinomialSum_one, Nat.multiplicity_self (by decide), Nat.digits_zero, List.sum_nil,
    zero_add]

/-- Base case `n = 1`: `padicValNat 3 (cubicBinomialSum 1) = (Nat.digits 3 0).sum + 1`. -/
theorem padicValNat_three_cubicBinomialSum_one :
    padicValNat 3 (cubicBinomialSum 1) = (Nat.digits 3 0).sum + 1 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_three_cubicBinomialSum_one

/-- Exact `3`-adic multiplicity of the top transformed summand `macMahonSummand (2 * m + 1) m`. -/
theorem multiplicity_three_macMahonSummand_two_mul_add_one_self (m : ℕ) :
    multiplicity 3 (macMahonSummand (2 * m + 1) m) = (Nat.digits 3 m).sum + 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdecomp :
      macMahonSummand (2 * m + 1) m =
        ((2 * m).choose m * (3 * m).choose m) * ((3 * m + 1) * 2 ^ m) * 3 := by
    rw [macMahonSummand_two_mul_add_one_self]
    ring
  have h1 : (2 * m).choose m * (3 * m).choose m ≠ 0 :=
    Nat.mul_ne_zero (Nat.choose_pos (by lia)).ne' (Nat.choose_pos (by lia)).ne'
  have h2 : (3 * m + 1) * 2 ^ m ≠ 0 :=
    Nat.mul_ne_zero (by lia) (pow_ne_zero m (by decide))
  have h3m1 : multiplicity 3 (3 * m + 1) = 0 := multiplicity_eq_zero_of_not_dvd (by lia)
  have h32 : multiplicity 3 2 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  rw [hdecomp, Nat.multiplicity_mul (Nat.mul_ne_zero h1 h2) (by decide),
    Nat.multiplicity_mul h1 h2, Nat.multiplicity_mul (by lia) (pow_ne_zero m (by decide)),
    Nat.multiplicity_pow, h3m1, h32, mul_zero, zero_add, add_zero,
    multiplicity_three_choose_two_mul_mul_choose_three_mul, Nat.multiplicity_self (by decide)]

/-- Exact `3`-adic valuation of the top transformed summand `macMahonSummand (2 * m + 1) m`. -/
theorem padicValNat_three_macMahonSummand_two_mul_add_one_self (m : ℕ) :
    padicValNat 3 (macMahonSummand (2 * m + 1) m) = (Nat.digits 3 m).sum + 1 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_three_macMahonSummand_two_mul_add_one_self m

/-- Lower bound on the `3`-adic multiplicity of `macMahonSummand (2 * m + 1) r` for `r < m`:
`(Nat.digits 3 m).sum + 2 ≤ multiplicity 3 (macMahonSummand (2 * m + 1) r)`. -/
theorem multiplicity_three_macMahonSummand_two_mul_add_one_ge {m r : ℕ} (hr : r < m) :
    (Nat.digits 3 m).sum + 2 ≤ multiplicity 3 (macMahonSummand (2 * m + 1) r) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdecomp :
      macMahonSummand (2 * m + 1) r =
        ((2 * r).choose r * (3 * r).choose r) * 3 ^ (2 * m + 1 - 2 * r) *
          ((2 * m + 1 + r).choose (3 * r) * 2 ^ r) := by
    rw [macMahonSummand_def]
    ring
  have hA : (2 * r).choose r * (3 * r).choose r ≠ 0 :=
    Nat.mul_ne_zero (Nat.choose_pos (by lia)).ne' (Nat.choose_pos (by lia)).ne'
  have hB : (3 : ℕ) ^ (2 * m + 1 - 2 * r) ≠ 0 := pow_ne_zero _ (by decide)
  have hC : (2 * m + 1 + r).choose (3 * r) * 2 ^ r ≠ 0 :=
    Nat.mul_ne_zero (Nat.choose_pos (by lia)).ne' (pow_ne_zero _ (by decide))
  have hval :
      multiplicity 3 (macMahonSummand (2 * m + 1) r) =
        (Nat.digits 3 r).sum + (2 * m + 1 - 2 * r) +
          multiplicity 3 ((2 * m + 1 + r).choose (3 * r) * 2 ^ r) := by
    rw [hdecomp, Nat.multiplicity_mul (Nat.mul_ne_zero hA hB) hC, Nat.multiplicity_mul hA hB,
      multiplicity_three_choose_two_mul_mul_choose_three_mul, Nat.multiplicity_prime_pow]
  have hsubadd : (Nat.digits 3 m).sum ≤ (Nat.digits 3 (m - r)).sum + (Nat.digits 3 r).sum := by
    conv_lhs => rw [← Nat.sub_add_cancel hr.le]
    exact Nat.sum_digits_add_le 3 (m - r) r
  have hdig : (Nat.digits 3 (m - r)).sum ≤ m - r := Nat.digit_sum_le 3 (m - r)
  lia

/-- Lower bound on `padicValNat 3 (macMahonSummand (2 * m + 1) r)` for `r < m`:
`(Nat.digits 3 m).sum + 2 ≤ padicValNat 3 (macMahonSummand (2 * m + 1) r)`. -/
theorem padicValNat_three_macMahonSummand_two_mul_add_one_ge {m r : ℕ} (hr : r < m) :
    (Nat.digits 3 m).sum + 2 ≤ padicValNat 3 (macMahonSummand (2 * m + 1) r) := by
  rw [Nat.padicValNat_def]
  exact multiplicity_three_macMahonSummand_two_mul_add_one_ge hr

/-- Exact `3`-adic multiplicity of `cubicBinomialSum (2 * m + 1)` for every `m : ℕ`. -/
theorem multiplicity_three_cubicBinomialSum_two_mul_add_one (m : ℕ) :
    multiplicity 3 (cubicBinomialSum (2 * m + 1)) = (Nat.digits 3 m).sum + 1 := by
  rw [cubicBinomialSum_two_mul_add_one, ← multiplicity_three_macMahonSummand_two_mul_add_one_self m]
  refine multiplicity_sum_range_succ_eq_last_of_lt Nat.prime_three
    (macMahonSummand_ne_zero (by lia : m ≤ (2 * m + 1) / 2)) fun r hr ↦ ?_
  rw [multiplicity_three_macMahonSummand_two_mul_add_one_self]
  exact Nat.lt_of_succ_le (multiplicity_three_macMahonSummand_two_mul_add_one_ge hr)

/-- Exact `3`-adic valuation of `cubicBinomialSum (2 * m + 1)` for every `m : ℕ`. -/
theorem padicValNat_three_cubicBinomialSum_two_mul_add_one (m : ℕ) :
    padicValNat 3 (cubicBinomialSum (2 * m + 1)) = (Nat.digits 3 m).sum + 1 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_three_cubicBinomialSum_two_mul_add_one m

/-! ### Main theorem: the `3`-adic valuation of $S_n$ -/

/-- Exact `3`-adic multiplicity of `cubicBinomialSum n` for all `n : ℕ`:
`(Nat.digits 3 ((n - 1) / 2)).sum + 1` if `n` is odd, and `(Nat.digits 3 (n / 2)).sum` if `n` is
even. -/
theorem multiplicity_three_cubicBinomialSum (n : ℕ) :
    multiplicity 3 (cubicBinomialSum n) =
      if Odd n then (Nat.digits 3 ((n - 1) / 2)).sum + 1
      else (Nat.digits 3 (n / 2)).sum := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hnot : ¬ Odd (2 * m) := Nat.not_odd_iff_even.mpr ⟨m, by lia⟩
    have hdiv : 2 * m / 2 = m := by lia
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hdiv]
    exact multiplicity_three_cubicBinomialSum_two_mul m
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hdiv : (2 * m + 1 - 1) / 2 = m := by lia
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h, hdiv]
    exact multiplicity_three_cubicBinomialSum_two_mul_add_one m

/-- Exact `3`-adic valuation of `cubicBinomialSum n` for all `n : ℕ`:
`(Nat.digits 3 ((n - 1) / 2)).sum + 1` if `n` is odd, and `(Nat.digits 3 (n / 2)).sum` if `n` is
even. -/
theorem padicValNat_three_cubicBinomialSum (n : ℕ) :
    padicValNat 3 (cubicBinomialSum n) =
      if Odd n then (Nat.digits 3 ((n - 1) / 2)).sum + 1
      else (Nat.digits 3 (n / 2)).sum := by
  rw [Nat.padicValNat_def]
  exact multiplicity_three_cubicBinomialSum n

/-- Odd-parity specialization of `multiplicity_three_cubicBinomialSum`. -/
theorem multiplicity_three_cubicBinomialSum_of_odd {n : ℕ} (hn : Odd n) :
    multiplicity 3 (cubicBinomialSum n) = (Nat.digits 3 ((n - 1) / 2)).sum + 1 := by
  rw [multiplicity_three_cubicBinomialSum, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Odd-parity specialization of `padicValNat_three_cubicBinomialSum`. -/
theorem padicValNat_three_cubicBinomialSum_of_odd {n : ℕ} (hn : Odd n) :
    padicValNat 3 (cubicBinomialSum n) = (Nat.digits 3 ((n - 1) / 2)).sum + 1 := by
  rw [padicValNat_three_cubicBinomialSum, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Even-parity specialization of `multiplicity_three_cubicBinomialSum`. -/
theorem multiplicity_three_cubicBinomialSum_of_even {n : ℕ} (hn : Even n) :
    multiplicity 3 (cubicBinomialSum n) = (Nat.digits 3 (n / 2)).sum := by
  rw [multiplicity_three_cubicBinomialSum,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hn)]

/-- Even-parity specialization of `padicValNat_three_cubicBinomialSum`. -/
theorem padicValNat_three_cubicBinomialSum_of_even {n : ℕ} (hn : Even n) :
    padicValNat 3 (cubicBinomialSum n) = (Nat.digits 3 (n / 2)).sum := by
  rw [padicValNat_three_cubicBinomialSum,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hn)]

/-- For every integer `n ≥ 1`,
`multiplicity 3 (∑ r ∈ Finset.range (n + 1), n.choose r ^ 3 * 2 ^ r)` equals
`(Nat.digits 3 ((n - 1) / 2)).sum + 1` when `n` is odd and `(Nat.digits 3 (n / 2)).sum` when `n` is
even. -/
theorem multiplicity_three_sum_choose_pow_three_mul_two_pow {n : ℕ} (hn : 1 ≤ n) :
    multiplicity 3 (∑ r ∈ Finset.range (n + 1), n.choose r ^ 3 * 2 ^ r) =
      if Odd n then (Nat.digits 3 ((n - 1) / 2)).sum + 1
      else (Nat.digits 3 (n / 2)).sum := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← cubicBinomialSum_def]
  exact multiplicity_three_cubicBinomialSum (1 + m)

/-- For every integer `n ≥ 1`,
`padicValNat 3 (∑ r ∈ Finset.range (n + 1), n.choose r ^ 3 * 2 ^ r)` equals
`(Nat.digits 3 ((n - 1) / 2)).sum + 1` when `n` is odd and `(Nat.digits 3 (n / 2)).sum` when `n` is
even. -/
theorem padicValNat_three_sum_choose_pow_three_mul_two_pow {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 3 (∑ r ∈ Finset.range (n + 1), n.choose r ^ 3 * 2 ^ r) =
      if Odd n then (Nat.digits 3 ((n - 1) / 2)).sum + 1
      else (Nat.digits 3 (n / 2)).sum := by
  rw [Nat.padicValNat_def]
  exact multiplicity_three_sum_choose_pow_three_mul_two_pow hn

/-- Integer-valued (`padicValInt`) form of the `3`-adic valuation formula for every `n ≥ 1`:
`padicValInt 3 (∑ r ∈ Finset.range (n + 1), (n.choose r : ℤ) ^ 3 * 2 ^ r)` equals
`(Nat.digits 3 ((n - 1) / 2)).sum + 1` when `n` is odd and `(Nat.digits 3 (n / 2)).sum` when `n` is
even. -/
theorem padicValInt_three_sum_choose_pow_three_mul_two_pow {n : ℕ} (hn : 1 ≤ n) :
    padicValInt 3 (∑ r ∈ Finset.range (n + 1), (n.choose r : ℤ) ^ 3 * 2 ^ r) =
      if Odd n then (Nat.digits 3 ((n - 1) / 2)).sum + 1
      else (Nat.digits 3 (n / 2)).sum := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hcast :
      (∑ r ∈ Finset.range (1 + m + 1), ((1 + m).choose r : ℤ) ^ 3 * 2 ^ r) =
        ((cubicBinomialSum (1 + m) : ℕ) : ℤ) := by
    rw [cubicBinomialSum_def]
    push_cast
    rfl
  rw [hcast, padicValInt.of_nat]
  exact multiplicity_three_cubicBinomialSum (1 + m)

/-! ### Concrete benchmark evaluations and non-monotonicity witnesses -/

/-- Evaluation of `cubicBinomialSum` at `n = 5`: $S_5 = 14283 = 3^3 \cdot 23^2$. -/
theorem cubicBinomialSum_five : cubicBinomialSum 5 = 14283 := by
  rw [cubicBinomialSum_def]
  decide

/-- Evaluation of `cubicBinomialSum` at `n = 6`: $S_6 = 138909 = 3 \cdot 46303$. -/
theorem cubicBinomialSum_six : cubicBinomialSum 6 = 138909 := by
  rw [cubicBinomialSum_def]
  decide

/-- Concrete valuation witness at `n = 2`: `padicValNat 3 (cubicBinomialSum 2) = 1`. -/
theorem padicValNat_three_cubicBinomialSum_two :
    padicValNat 3 (cubicBinomialSum 2) = 1 := by
  rw [cubicBinomialSum_two, Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)

/-- Concrete valuation witness at `n = 3`: `padicValNat 3 (cubicBinomialSum 3) = 2`. -/
theorem padicValNat_three_cubicBinomialSum_three :
    padicValNat 3 (cubicBinomialSum 3) = 2 := by
  rw [cubicBinomialSum_three, Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)

/-- Concrete valuation witness at `n = 4`: `padicValNat 3 (cubicBinomialSum 4) = 2`. -/
theorem padicValNat_three_cubicBinomialSum_four :
    padicValNat 3 (cubicBinomialSum 4) = 2 := by
  rw [cubicBinomialSum_four, Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)

/-- Concrete valuation witness at `n = 5`: `padicValNat 3 (cubicBinomialSum 5) = 3`. -/
theorem padicValNat_three_cubicBinomialSum_five :
    padicValNat 3 (cubicBinomialSum 5) = 3 := by
  rw [cubicBinomialSum_five, Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)

/-- Concrete valuation witness at `n = 6`: `padicValNat 3 (cubicBinomialSum 6) = 1`. -/
theorem padicValNat_three_cubicBinomialSum_six :
    padicValNat 3 (cubicBinomialSum 6) = 1 := by
  rw [cubicBinomialSum_six, Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)

/-- Concrete non-monotonicity witness exhibiting base-3 carry reset (`s_3(3) = 1 < 2 = s_3(2)`):
`padicValNat 3 (cubicBinomialSum 6) < padicValNat 3 (cubicBinomialSum 5)`. -/
theorem padicValNat_three_cubicBinomialSum_six_lt_five :
    padicValNat 3 (cubicBinomialSum 6) < padicValNat 3 (cubicBinomialSum 5) := by
  rw [padicValNat_three_cubicBinomialSum_six, padicValNat_three_cubicBinomialSum_five]
  decide

end Papers.arxiv_2603_11069
