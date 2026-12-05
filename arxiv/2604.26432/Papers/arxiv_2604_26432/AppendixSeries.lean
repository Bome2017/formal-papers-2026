module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Exact formula for the
   2-marginal second moment function of the multidimensional symmetric Markov random flight",
   arXiv:2604.26432 (v1), https://arxiv.org/abs/2604.26432. Original paper copyright (c) 2026
   Alexander D. Kolesnik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Shifted Exponential Series Identities for Marginal Second Moment Functions

Closed-form evaluations under standard Lean axioms for the polynomial-weighted shifted
exponential power series over `ℝ` that govern the $1$-marginal and $2$-marginal second moment
functions of the multidimensional symmetric Markov random flight in Alexander D. Kolesnik,
*Exact formula for the 2-marginal second moment function of the multidimensional symmetric
Markov random flight* (`arXiv:2604.26432v1`).

Each series identity is provided both in subtype-indexed form over `{k : ℕ // m ≤ k}` matching the
summation lower bounds $\sum_{k=m}^{\infty}$ in the source paper and in shifted `ℕ`-indexed form
`k = n + m` for direct termwise manipulation of Taylor series tails.

## Main declarations

- **First-order shifted exponential series** ($\sum_{k=2}^{\infty} \frac{x^k}{k!}(k - 1)$):
  - `Papers.arxiv_2604_26432.hasSum_pow_div_factorial_mul_sub_one`,
    `Papers.arxiv_2604_26432.summable_pow_div_factorial_mul_sub_one`,
    `Papers.arxiv_2604_26432.tsum_pow_div_factorial_mul_sub_one`: subtype-indexed `HasSum`,
    `Summable`, and `tsum` identities on `{k : ℕ // 2 ≤ k}` evaluating to
    `(x - 1) * Real.exp x + 1`.
  - `Papers.arxiv_2604_26432.hasSum_pow_add_two_div_factorial_mul_sub_one`,
    `Papers.arxiv_2604_26432.summable_pow_add_two_div_factorial_mul_sub_one`,
    `Papers.arxiv_2604_26432.tsum_pow_add_two_div_factorial_mul_sub_one`: shifted `ℕ`-indexed
    `HasSum`, `Summable`, and `tsum` identities for `k = n + 2`.
- **Second-order shifted exponential series with factor $(k - 3)(k + 2)$**:
  - `Papers.arxiv_2604_26432.hasSum_pow_div_factorial_mul_sub_three_mul_add_two`,
    `Papers.arxiv_2604_26432.summable_pow_div_factorial_mul_sub_three_mul_add_two`,
    `Papers.arxiv_2604_26432.tsum_pow_div_factorial_mul_sub_three_mul_add_two`:
    subtype-indexed `HasSum`, `Summable`, and `tsum` identities on `{k : ℕ // 4 ≤ k}` evaluating
    to `(x ^ 2 - 6) * Real.exp x + 2 * x ^ 2 + 6 * x + 6`.
  - `Papers.arxiv_2604_26432.hasSum_pow_add_four_div_factorial_mul_sub_three_mul_add_two`,
    `Papers.arxiv_2604_26432.summable_pow_add_four_div_factorial_mul_sub_three_mul_add_two`,
    `Papers.arxiv_2604_26432.tsum_pow_add_four_div_factorial_mul_sub_three_mul_add_two`: shifted
    `ℕ`-indexed `HasSum`, `Summable`, and `tsum` identities for `k = n + 4`.
- **Second-order shifted exponential series with factor $(k - 3)(k - 4)$**:
  - `Papers.arxiv_2604_26432.hasSum_pow_div_factorial_mul_sub_three_mul_sub_four`,
    `Papers.arxiv_2604_26432.summable_pow_div_factorial_mul_sub_three_mul_sub_four`,
    `Papers.arxiv_2604_26432.tsum_pow_div_factorial_mul_sub_three_mul_sub_four`: subtype-indexed
    `HasSum`, `Summable`, and `tsum` identities on `{k : ℕ // 4 ≤ k}` evaluating to
    `(x ^ 2 + 12) * (Real.exp x - 1) - 6 * x * (Real.exp x + 1)`.
  - `Papers.arxiv_2604_26432.hasSum_pow_add_four_div_factorial_mul_sub_three_mul_sub_four`,
    `Papers.arxiv_2604_26432.summable_pow_add_four_div_factorial_mul_sub_three_mul_sub_four`,
    `Papers.arxiv_2604_26432.tsum_pow_add_four_div_factorial_mul_sub_three_mul_sub_four`: shifted
    `ℕ`-indexed `HasSum`, `Summable`, and `tsum` identities for `k = n + 4`.

## Source correspondence

Coverage in `MarginalMomentFunction.tex`:
- Shifted exponential series identity underlying the $1$-marginal second moment formula
  (Eq. (1)):
  `Papers.arxiv_2604_26432.hasSum_pow_div_factorial_mul_sub_one`,
  `Papers.arxiv_2604_26432.summable_pow_div_factorial_mul_sub_one`,
  `Papers.arxiv_2604_26432.tsum_pow_div_factorial_mul_sub_one`,
  `Papers.arxiv_2604_26432.hasSum_pow_add_two_div_factorial_mul_sub_one`,
  `Papers.arxiv_2604_26432.summable_pow_add_two_div_factorial_mul_sub_one`,
  `Papers.arxiv_2604_26432.tsum_pow_add_two_div_factorial_mul_sub_one`.
- Appendix Lemma A1 (Eq. (42)):
  `Papers.arxiv_2604_26432.hasSum_pow_div_factorial_mul_sub_three_mul_add_two`,
  `Papers.arxiv_2604_26432.summable_pow_div_factorial_mul_sub_three_mul_add_two`,
  `Papers.arxiv_2604_26432.tsum_pow_div_factorial_mul_sub_three_mul_add_two`,
  `Papers.arxiv_2604_26432.hasSum_pow_add_four_div_factorial_mul_sub_three_mul_add_two`,
  `Papers.arxiv_2604_26432.summable_pow_add_four_div_factorial_mul_sub_three_mul_add_two`,
  `Papers.arxiv_2604_26432.tsum_pow_add_four_div_factorial_mul_sub_three_mul_add_two`.
- Appendix Lemma A2 (Eq. (43)):
  `Papers.arxiv_2604_26432.hasSum_pow_div_factorial_mul_sub_three_mul_sub_four`,
  `Papers.arxiv_2604_26432.summable_pow_div_factorial_mul_sub_three_mul_sub_four`,
  `Papers.arxiv_2604_26432.tsum_pow_div_factorial_mul_sub_three_mul_sub_four`,
  `Papers.arxiv_2604_26432.hasSum_pow_add_four_div_factorial_mul_sub_three_mul_sub_four`,
  `Papers.arxiv_2604_26432.summable_pow_add_four_div_factorial_mul_sub_three_mul_sub_four`,
  `Papers.arxiv_2604_26432.tsum_pow_add_four_div_factorial_mul_sub_three_mul_sub_four`.
-/

@[expose] public section

namespace Papers.arxiv_2604_26432

/-! ### Private index-shift and factorial-tail helpers -/

private def natAddEquivSubtypeGe (m : ℕ) : ℕ ≃ {k : ℕ // m ≤ k} where
  toFun n := ⟨n + m, Nat.le_add_left m n⟩
  invFun k := (k : ℕ) - m
  left_inv n := Nat.add_sub_cancel n m
  right_inv k := Subtype.ext (Nat.sub_add_cancel k.2)

private lemma hasSum_subtype_ge_of_hasSum_add (m : ℕ) (f : ℕ → ℝ) {s : ℝ}
    (h : HasSum (fun n : ℕ ↦ f (n + m)) s) :
    HasSum (fun k : {k : ℕ // m ≤ k} ↦ f (k : ℕ)) s :=
  (natAddEquivSubtypeGe m).hasSum_iff.mp (h.congr_fun fun _ ↦ rfl)

private lemma hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_pow_add_div_factorial (x : ℝ) (m : ℕ) :
    HasSum (fun n : ℕ ↦ x ^ (n + m) / ((n + m).factorial : ℝ))
      (Real.exp x - ∑ i ∈ Finset.range m, x ^ i / (i.factorial : ℝ)) :=
  (hasSum_nat_add_iff' (f := fun i : ℕ ↦ x ^ i / (i.factorial : ℝ)) m).mpr
    (hasSum_pow_div_factorial_exp x)

private lemma hasSum_pow_add_one_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp x - 1) := by
  convert hasSum_pow_add_div_factorial x 1 using 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]

private lemma hasSum_pow_add_two_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + 2) / ((n + 2).factorial : ℝ)) (Real.exp x - 1 - x) := by
  convert hasSum_pow_add_div_factorial x 2 using 1
  simp only [Finset.sum_range_succ, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, div_one]
  ring

private lemma hasSum_pow_add_three_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + 3) / ((n + 3).factorial : ℝ))
      (Real.exp x - 1 - x - x ^ 2 / 2) := by
  convert hasSum_pow_add_div_factorial x 3 using 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, div_one]
  ring

private lemma hasSum_pow_add_four_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + 4) / ((n + 4).factorial : ℝ))
      (Real.exp x - 1 - x - x ^ 2 / 2 - x ^ 3 / 6) := by
  convert hasSum_pow_add_div_factorial x 4 using 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h3 : (3 : ℕ).factorial = 6 := rfl
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, h3,
    Nat.cast_one, Nat.cast_ofNat, div_one]
  ring

private lemma pow_succ_div_factorial_succ (x : ℝ) (k : ℕ) :
    x ^ (k + 1) / ((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ) =
      x * (x ^ k / (k.factorial : ℝ)) := by
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
  field_simp [hk]

private lemma pow_add_two_div_factorial_add_two (x : ℝ) (k : ℕ) :
    x ^ (k + 2) / ((k + 2).factorial : ℝ) *
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      x ^ 2 * (x ^ k / (k.factorial : ℝ)) := by
  have h1 := pow_succ_div_factorial_succ x (k + 1)
  have h2 := pow_succ_div_factorial_succ x k
  calc
    x ^ (k + 2) / ((k + 2).factorial : ℝ) *
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
      = x * (x ^ (k + 1) / ((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          rw [h1]; ring
    _ = x ^ 2 * (x ^ k / (k.factorial : ℝ)) := by
          rw [h2]; ring

/-! ### First-order shifted exponential series ($\sum_{k=2}^{\infty} \frac{x^k}{k!}(k - 1)$) -/

/-- For every `x : ℝ`, the shifted exponential series
`∑_{n=0}^∞ x^(n + 2) / (n + 2)! * ((n + 2) - 1)` converges to `(x - 1) * Real.exp x + 1`. -/
theorem hasSum_pow_add_two_div_factorial_mul_sub_one (x : ℝ) :
    HasSum
      (fun n : ℕ ↦
        x ^ (n + 2) / ((n + 2).factorial : ℝ) * (((n + 2 : ℕ) : ℝ) - 1))
      ((x - 1) * Real.exp x + 1) := by
  have hsum :
      HasSum
        (fun n : ℕ ↦
          x * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) -
            x ^ (n + 2) / ((n + 2).factorial : ℝ))
        (x * (Real.exp x - 1) - (Real.exp x - 1 - x)) :=
    ((hasSum_pow_add_one_div_factorial x).mul_left x).sub (hasSum_pow_add_two_div_factorial x)
  have hval : x * (Real.exp x - 1) - (Real.exp x - 1 - x) = (x - 1) * Real.exp x + 1 := by ring
  rw [hval] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [← pow_succ_div_factorial_succ x (n + 1)]
  ring

/-- For every `x : ℝ`, the shifted exponential series
`fun n : ℕ ↦ x^(n + 2) / (n + 2)! * ((n + 2) - 1)` is summable. -/
theorem summable_pow_add_two_div_factorial_mul_sub_one (x : ℝ) :
    Summable fun n : ℕ ↦
      x ^ (n + 2) / ((n + 2).factorial : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) :=
  (hasSum_pow_add_two_div_factorial_mul_sub_one x).summable

/-- For every `x : ℝ`, `∑' n : ℕ, x^(n + 2) / (n + 2)! * ((n + 2) - 1) = (x - 1) * Real.exp x + 1`.
-/
theorem tsum_pow_add_two_div_factorial_mul_sub_one (x : ℝ) :
    (∑' n : ℕ,
        x ^ (n + 2) / ((n + 2).factorial : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) =
      (x - 1) * Real.exp x + 1 :=
  (hasSum_pow_add_two_div_factorial_mul_sub_one x).tsum_eq

/-- For every `x : ℝ`, the series `∑_{k ≥ 2} x^k / k! * (k - 1)` indexed by `{k : ℕ // 2 ≤ k}`
converges to `(x - 1) * Real.exp x + 1`. -/
theorem hasSum_pow_div_factorial_mul_sub_one (x : ℝ) :
    HasSum
      (fun k : {k : ℕ // 2 ≤ k} ↦
        x ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) * (((k : ℕ) : ℝ) - 1))
      ((x - 1) * Real.exp x + 1) :=
  hasSum_subtype_ge_of_hasSum_add 2
    (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ) * ((k : ℝ) - 1))
    (hasSum_pow_add_two_div_factorial_mul_sub_one x)

/-- For every `x : ℝ`, the series `fun k : {k : ℕ // 2 ≤ k} ↦ x^k / k! * (k - 1)` is summable. -/
theorem summable_pow_div_factorial_mul_sub_one (x : ℝ) :
    Summable fun k : {k : ℕ // 2 ≤ k} ↦
      x ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) * (((k : ℕ) : ℝ) - 1) :=
  (hasSum_pow_div_factorial_mul_sub_one x).summable

/-- For every `x : ℝ`,
`∑' k : {k : ℕ // 2 ≤ k}, x^k / k! * (k - 1) = (x - 1) * Real.exp x + 1`. -/
theorem tsum_pow_div_factorial_mul_sub_one (x : ℝ) :
    (∑' k : {k : ℕ // 2 ≤ k},
        x ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) * (((k : ℕ) : ℝ) - 1)) =
      (x - 1) * Real.exp x + 1 :=
  (hasSum_pow_div_factorial_mul_sub_one x).tsum_eq

/-! ### Second-order shifted exponential series with factor $(k - 3)(k + 2)$ -/

/-- For every `x : ℝ`, the shifted exponential series
`∑_{n=0}^∞ x^(n + 4) / (n + 4)! * ((n + 4) - 3) * ((n + 4) + 2)` converges to
`(x^2 - 6) * Real.exp x + 2 * x^2 + 6 * x + 6`. -/
theorem hasSum_pow_add_four_div_factorial_mul_sub_three_mul_add_two (x : ℝ) :
    HasSum
      (fun n : ℕ ↦
        x ^ (n + 4) / ((n + 4).factorial : ℝ) *
          (((n + 4 : ℕ) : ℝ) - 3) * (((n + 4 : ℕ) : ℝ) + 2))
      ((x ^ 2 - 6) * Real.exp x + 2 * x ^ 2 + 6 * x + 6) := by
  have hsum :
      HasSum
        (fun n : ℕ ↦
          x ^ 2 * (x ^ (n + 2) / ((n + 2).factorial : ℝ)) -
            6 * (x ^ (n + 4) / ((n + 4).factorial : ℝ)))
        (x ^ 2 * (Real.exp x - 1 - x) -
          6 * (Real.exp x - 1 - x - x ^ 2 / 2 - x ^ 3 / 6)) :=
    ((hasSum_pow_add_two_div_factorial x).mul_left (x ^ 2)).sub
      ((hasSum_pow_add_four_div_factorial x).mul_left 6)
  have hval :
      x ^ 2 * (Real.exp x - 1 - x) -
          6 * (Real.exp x - 1 - x - x ^ 2 / 2 - x ^ 3 / 6) =
        (x ^ 2 - 6) * Real.exp x + 2 * x ^ 2 + 6 * x + 6 := by ring
  rw [hval] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hfac := pow_add_two_div_factorial_add_two x (n + 2)
  have hpoly :
      (((n + 4 : ℕ) : ℝ) - 3) * (((n + 4 : ℕ) : ℝ) + 2) =
        ((n + 4 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ) - 6 := by
    push_cast
    ring
  calc
    x ^ (n + 4) / ((n + 4).factorial : ℝ) *
        (((n + 4 : ℕ) : ℝ) - 3) * (((n + 4 : ℕ) : ℝ) + 2)
      = x ^ (n + 4) / ((n + 4).factorial : ℝ) *
          (((n + 4 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ) - 6) := by
            rw [mul_assoc, hpoly]
    _ = x ^ (n + 4) / ((n + 4).factorial : ℝ) *
          ((n + 4 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ) -
          6 * (x ^ (n + 4) / ((n + 4).factorial : ℝ)) := by ring
    _ = x ^ 2 * (x ^ (n + 2) / ((n + 2).factorial : ℝ)) -
          6 * (x ^ (n + 4) / ((n + 4).factorial : ℝ)) := by rw [hfac]

/-- For every `x : ℝ`, the shifted exponential series
`fun n : ℕ ↦ x^(n + 4) / (n + 4)! * ((n + 4) - 3) * ((n + 4) + 2)` is summable. -/
theorem summable_pow_add_four_div_factorial_mul_sub_three_mul_add_two (x : ℝ) :
    Summable fun n : ℕ ↦
      x ^ (n + 4) / ((n + 4).factorial : ℝ) *
        (((n + 4 : ℕ) : ℝ) - 3) * (((n + 4 : ℕ) : ℝ) + 2) :=
  (hasSum_pow_add_four_div_factorial_mul_sub_three_mul_add_two x).summable

/-- For every `x : ℝ`,
`∑' n : ℕ, x^(n + 4) / (n + 4)! * ((n + 4) - 3) * ((n + 4) + 2)` equals
`(x^2 - 6) * Real.exp x + 2 * x^2 + 6 * x + 6`. -/
theorem tsum_pow_add_four_div_factorial_mul_sub_three_mul_add_two (x : ℝ) :
    (∑' n : ℕ,
        x ^ (n + 4) / ((n + 4).factorial : ℝ) *
          (((n + 4 : ℕ) : ℝ) - 3) * (((n + 4 : ℕ) : ℝ) + 2)) =
      (x ^ 2 - 6) * Real.exp x + 2 * x ^ 2 + 6 * x + 6 :=
  (hasSum_pow_add_four_div_factorial_mul_sub_three_mul_add_two x).tsum_eq

/-- For every `x : ℝ`, the series `∑_{k ≥ 4} x^k / k! * (k - 3) * (k + 2)` indexed by
`{k : ℕ // 4 ≤ k}` converges to `(x^2 - 6) * Real.exp x + 2 * x^2 + 6 * x + 6`. -/
theorem hasSum_pow_div_factorial_mul_sub_three_mul_add_two (x : ℝ) :
    HasSum
      (fun k : {k : ℕ // 4 ≤ k} ↦
        x ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) *
          (((k : ℕ) : ℝ) - 3) * (((k : ℕ) : ℝ) + 2))
      ((x ^ 2 - 6) * Real.exp x + 2 * x ^ 2 + 6 * x + 6) :=
  hasSum_subtype_ge_of_hasSum_add 4
    (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ) * ((k : ℝ) - 3) * ((k : ℝ) + 2))
    (hasSum_pow_add_four_div_factorial_mul_sub_three_mul_add_two x)

/-- For every `x : ℝ`, the series
`fun k : {k : ℕ // 4 ≤ k} ↦ x^k / k! * (k - 3) * (k + 2)` is summable. -/
theorem summable_pow_div_factorial_mul_sub_three_mul_add_two (x : ℝ) :
    Summable fun k : {k : ℕ // 4 ≤ k} ↦
      x ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) *
        (((k : ℕ) : ℝ) - 3) * (((k : ℕ) : ℝ) + 2) :=
  (hasSum_pow_div_factorial_mul_sub_three_mul_add_two x).summable

/-- For every `x : ℝ`,
`∑' k : {k : ℕ // 4 ≤ k}, x^k / k! * (k - 3) * (k + 2)` equals
`(x^2 - 6) * Real.exp x + 2 * x^2 + 6 * x + 6`. -/
theorem tsum_pow_div_factorial_mul_sub_three_mul_add_two (x : ℝ) :
    (∑' k : {k : ℕ // 4 ≤ k},
        x ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) *
          (((k : ℕ) : ℝ) - 3) * (((k : ℕ) : ℝ) + 2)) =
      (x ^ 2 - 6) * Real.exp x + 2 * x ^ 2 + 6 * x + 6 :=
  (hasSum_pow_div_factorial_mul_sub_three_mul_add_two x).tsum_eq

/-! ### Second-order shifted exponential series with factor $(k - 3)(k - 4)$ -/

/-- For every `x : ℝ`, the shifted exponential series
`∑_{n=0}^∞ x^(n + 4) / (n + 4)! * ((n + 4) - 3) * ((n + 4) - 4)` converges to
`(x^2 + 12) * (Real.exp x - 1) - 6 * x * (Real.exp x + 1)`. -/
theorem hasSum_pow_add_four_div_factorial_mul_sub_three_mul_sub_four (x : ℝ) :
    HasSum
      (fun n : ℕ ↦
        x ^ (n + 4) / ((n + 4).factorial : ℝ) *
          (((n + 4 : ℕ) : ℝ) - 3) * (((n + 4 : ℕ) : ℝ) - 4))
      ((x ^ 2 + 12) * (Real.exp x - 1) - 6 * x * (Real.exp x + 1)) := by
  have hsum :
      HasSum
        (fun n : ℕ ↦
          x ^ 2 * (x ^ (n + 2) / ((n + 2).factorial : ℝ)) -
            6 * x * (x ^ (n + 3) / ((n + 3).factorial : ℝ)) +
            12 * (x ^ (n + 4) / ((n + 4).factorial : ℝ)))
        (x ^ 2 * (Real.exp x - 1 - x) -
          6 * x * (Real.exp x - 1 - x - x ^ 2 / 2) +
          12 * (Real.exp x - 1 - x - x ^ 2 / 2 - x ^ 3 / 6)) :=
    (((hasSum_pow_add_two_div_factorial x).mul_left (x ^ 2)).sub
      ((hasSum_pow_add_three_div_factorial x).mul_left (6 * x))).add
      ((hasSum_pow_add_four_div_factorial x).mul_left 12)
  have hval :
      x ^ 2 * (Real.exp x - 1 - x) -
          6 * x * (Real.exp x - 1 - x - x ^ 2 / 2) +
          12 * (Real.exp x - 1 - x - x ^ 2 / 2 - x ^ 3 / 6) =
        (x ^ 2 + 12) * (Real.exp x - 1) - 6 * x * (Real.exp x + 1) := by ring
  rw [hval] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hfac2 := pow_add_two_div_factorial_add_two x (n + 2)
  have hfac1 := pow_succ_div_factorial_succ x (n + 3)
  have hpoly :
      (((n + 4 : ℕ) : ℝ) - 3) * (((n + 4 : ℕ) : ℝ) - 4) =
        ((n + 4 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ) - 6 * ((n + 4 : ℕ) : ℝ) + 12 := by
    push_cast
    ring
  calc
    x ^ (n + 4) / ((n + 4).factorial : ℝ) *
        (((n + 4 : ℕ) : ℝ) - 3) * (((n + 4 : ℕ) : ℝ) - 4)
      = x ^ (n + 4) / ((n + 4).factorial : ℝ) *
          (((n + 4 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ) - 6 * ((n + 4 : ℕ) : ℝ) + 12) := by
            rw [mul_assoc, hpoly]
    _ = x ^ (n + 4) / ((n + 4).factorial : ℝ) *
          ((n + 4 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ) -
          6 * (x ^ (n + 4) / ((n + 4).factorial : ℝ) * ((n + 4 : ℕ) : ℝ)) +
          12 * (x ^ (n + 4) / ((n + 4).factorial : ℝ)) := by ring
    _ = x ^ 2 * (x ^ (n + 2) / ((n + 2).factorial : ℝ)) -
          6 * x * (x ^ (n + 3) / ((n + 3).factorial : ℝ)) +
          12 * (x ^ (n + 4) / ((n + 4).factorial : ℝ)) := by
          rw [hfac2, hfac1]; ring

/-- For every `x : ℝ`, the shifted exponential series
`fun n : ℕ ↦ x^(n + 4) / (n + 4)! * ((n + 4) - 3) * ((n + 4) - 4)` is summable. -/
theorem summable_pow_add_four_div_factorial_mul_sub_three_mul_sub_four (x : ℝ) :
    Summable fun n : ℕ ↦
      x ^ (n + 4) / ((n + 4).factorial : ℝ) *
        (((n + 4 : ℕ) : ℝ) - 3) * (((n + 4 : ℕ) : ℝ) - 4) :=
  (hasSum_pow_add_four_div_factorial_mul_sub_three_mul_sub_four x).summable

/-- For every `x : ℝ`,
`∑' n : ℕ, x^(n + 4) / (n + 4)! * ((n + 4) - 3) * ((n + 4) - 4)` equals
`(x^2 + 12) * (Real.exp x - 1) - 6 * x * (Real.exp x + 1)`. -/
theorem tsum_pow_add_four_div_factorial_mul_sub_three_mul_sub_four (x : ℝ) :
    (∑' n : ℕ,
        x ^ (n + 4) / ((n + 4).factorial : ℝ) *
          (((n + 4 : ℕ) : ℝ) - 3) * (((n + 4 : ℕ) : ℝ) - 4)) =
      (x ^ 2 + 12) * (Real.exp x - 1) - 6 * x * (Real.exp x + 1) :=
  (hasSum_pow_add_four_div_factorial_mul_sub_three_mul_sub_four x).tsum_eq

/-- For every `x : ℝ`, the series `∑_{k ≥ 4} x^k / k! * (k - 3) * (k - 4)` indexed by
`{k : ℕ // 4 ≤ k}` converges to `(x^2 + 12) * (Real.exp x - 1) - 6 * x * (Real.exp x + 1)`. -/
theorem hasSum_pow_div_factorial_mul_sub_three_mul_sub_four (x : ℝ) :
    HasSum
      (fun k : {k : ℕ // 4 ≤ k} ↦
        x ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) *
          (((k : ℕ) : ℝ) - 3) * (((k : ℕ) : ℝ) - 4))
      ((x ^ 2 + 12) * (Real.exp x - 1) - 6 * x * (Real.exp x + 1)) :=
  hasSum_subtype_ge_of_hasSum_add 4
    (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ) * ((k : ℝ) - 3) * ((k : ℝ) - 4))
    (hasSum_pow_add_four_div_factorial_mul_sub_three_mul_sub_four x)

/-- For every `x : ℝ`, the series
`fun k : {k : ℕ // 4 ≤ k} ↦ x^k / k! * (k - 3) * (k - 4)` is summable. -/
theorem summable_pow_div_factorial_mul_sub_three_mul_sub_four (x : ℝ) :
    Summable fun k : {k : ℕ // 4 ≤ k} ↦
      x ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) *
        (((k : ℕ) : ℝ) - 3) * (((k : ℕ) : ℝ) - 4) :=
  (hasSum_pow_div_factorial_mul_sub_three_mul_sub_four x).summable

/-- For every `x : ℝ`,
`∑' k : {k : ℕ // 4 ≤ k}, x^k / k! * (k - 3) * (k - 4)` equals
`(x^2 + 12) * (Real.exp x - 1) - 6 * x * (Real.exp x + 1)`. -/
theorem tsum_pow_div_factorial_mul_sub_three_mul_sub_four (x : ℝ) :
    (∑' k : {k : ℕ // 4 ≤ k},
        x ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) *
          (((k : ℕ) : ℝ) - 3) * (((k : ℕ) : ℝ) - 4)) =
      (x ^ 2 + 12) * (Real.exp x - 1) - 6 * x * (Real.exp x + 1) :=
  (hasSum_pow_div_factorial_mul_sub_three_mul_sub_four x).tsum_eq

end Papers.arxiv_2604_26432
