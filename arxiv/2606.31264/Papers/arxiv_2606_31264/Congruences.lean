module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Some new
   congruences and identities for $SOME(n)$, $DSOME(n)$, $\overline{SOME}(n)$ functions and
   analogues", arXiv:2606.31264, https://arxiv.org/abs/2606.31264. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2606_31264.Defs

/-!
# Identities and Congruences for `SOME(n)`, `DSOME(n)`, and `\overline{SOME}(n)`

Under standard Lean axioms, this module formalizes the generating-function identities, divisor-sum
and theta-series recurrences, and congruences modulo powers of `2` for `some`, `dsome`, and
`overpartitionSome` from Section 3 (lines 222–613) of Gaurab Bardhan and Nipen Saikia,
*"Some new congruences and identities for $SOME(n)$, $DSOME(n)$, $\overline{SOME}(n)$ functions and
analogues"* (`arXiv:2606.31264v1`).

## Main declarations

- **Formal logarithmic-derivative and Ramanujan theta bridges**:
  `X_mul_derivative_partitionSeries`, `X_mul_derivative_pentagonalSeries`,
  `ramanujanPhi_eq_overpartitionSeries_mul`, and
  `expand_two_rescale_neg_one_ramanujanPhi_sq_mul_overpartitionSomeSeries`.
- **Divisor-sum convolution identity for `SOME(n)`**:
  `someSeries_add_four_mul_partitionSeries_mul_expand_two_sigmaSeries` and
  `some_add_four_mul_sum_partition_mul_sigma`.
- **Sum-of-squares recurrences and congruences modulo `4`, `8`, and `2^(α + 2)` for
  `\overline{SOME}(n)`**:
  `overpartitionSome_add_sum_sumOfSquaresCount_two`, `overpartitionSome_modEq_four`,
  `sum_sumOfSquaresCount_four_mul_overpartitionSome`, `overpartitionSome_modEq_eight`,
  `overpartitionSome_modEq_two_mul_sum_sumOfSquaresCount`, and
  `overpartitionSome_modEq_zero_two_pow_iff`.
- **`2`-adic valuation divisor-sum and pentagonal/triangular identities for `DSOME(n)`**:
  `coeff_dsomeInnerSeries_of_odd`, `coeff_dsomeInnerSeries_of_even`,
  `dsome_eq_sum_odd_sub_three_mul_sum_even`,
  `dsomeSeries_eq_expand_two_pentagonalSeries_mul_sub`,
  `dsome_eq_sum_Icc_some_sub_two_mul_sum`, and `dsome_eq_finsum_some_sub_two_mul_sum`.
- **Pentagonal recurrence relating `\overline{SOME}(n)`, `SOME(n)`, and `DSOME(n)`**:
  `pentagonalSeries_mul_overpartitionSomeSeries`, the `n = 3` counterexample
  `overpartitionSome_three_ne_pos_pentagonal_sum` to the one-sided summation range, and the sharp
  bilateral identities `overpartitionSome_eq_some_add_dsome_add_sum_Icc` and
  `overpartitionSome_eq_some_add_dsome_add_finsum`.

## Source correspondence

Source file: `Nsome.tex` (`arXiv:2606.31264v1`, Section 3,
lines 222–613):
- Theorem 3.1 (lines 223–303):
  `X_mul_derivative_partitionSeries`,
  `someSeries_add_four_mul_partitionSeries_mul_expand_two_sigmaSeries`,
  `some_add_four_mul_sum_partition_mul_sigma`.
- Theorem 3.2 (lines 304–348):
  `ramanujanPhi_eq_overpartitionSeries_mul`,
  `expand_two_rescale_neg_one_ramanujanPhi_sq_mul_overpartitionSomeSeries`,
  `overpartitionSome_add_sum_sumOfSquaresCount_two`, `overpartitionSome_modEq_four`.
- Theorem 3.3 (lines 350–385):
  `sum_sumOfSquaresCount_four_mul_overpartitionSome`, `overpartitionSome_modEq_eight`.
- Theorem 3.4 (lines 386–430):
  `overpartitionSome_modEq_two_mul_sum_sumOfSquaresCount`,
  `overpartitionSome_modEq_zero_two_pow_iff`.
- Theorem 3.5 (lines 437–479):
  `coeff_dsomeInnerSeries_of_odd`, `coeff_dsomeInnerSeries_of_even`,
  `dsome_eq_sum_odd_sub_three_mul_sum_even`.
- Theorem 3.6 (lines 481–557):
  `dsomeSeries_eq_expand_two_pentagonalSeries_mul_sub`,
  `dsome_eq_sum_Icc_some_sub_two_mul_sum`, `dsome_eq_finsum_some_sub_two_mul_sum`.
- Theorem 3.7 (lines 559–612):
  `pentagonalSeries_mul_overpartitionSomeSeries`, `overpartitionSome_three_ne_pos_pentagonal_sum`,
  `overpartitionSome_eq_some_add_dsome_add_sum_Icc`,
  `overpartitionSome_eq_some_add_dsome_add_finsum`.

## Formalization Notes

- **Theorem 3.7 (`Nsome.tex`, lines 559–572, `arXiv:2606.31264v1`)**:
  In the displayed identity of Theorem 3.7, both pentagonal sums are written with lower limit
  `\sum_{r=1, r \neq 0}^\infty` instead of the bilateral Euler pentagonal range
  `r \in \mathbb{Z} \setminus \{0\}` (`\sum_{r=-\infty, r \neq 0}^\infty`) used in `\eqref{f}`
  (line 199). Because generalized pentagonal numbers `r(3r - 1) / 2` achieve distinct positive
  values at negative integers (`r = -1` gives `2`), restricting to `r \ge 1` omits the negative-`r`
  summands: at `n = 3`, `\overline{SOME}(3) = 8`, whereas the printed `r \ge 1` right-hand side
  evaluates to `5 + 2 + 0 + (-1) = 6` (`overpartitionSome_three_ne_pos_pentagonal_sum`). Restoring
  the bilateral summation over `r \in \mathbb{Z} \setminus \{0\}` includes the `r = -1` contribution
  `-(-1)^{-1} \overline{SOME}(1) = 2` and yields an identity valid for all `n`
  (`overpartitionSome_eq_some_add_dsome_add_finsum`).
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2606_31264

/-! ### Part 1: Formal Logarithmic-Derivative Operator and Ramanujan Theta Bridge -/

private theorem coeff_X_mul_derivative (f : ℤ⟦X⟧) (n : ℕ) :
    (PowerSeries.X * d⁄dX f).coeff n = (n : ℤ) * f.coeff n := by
  rw [← pow_one (PowerSeries.X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul']
  rcases n with _ | m
  · simp
  · rw [ite_eq_left (by omega : 1 ≤ m + 1), Nat.add_sub_cancel, PowerSeries.coeff_derivative]
    push_cast; ring

private theorem X_mul_derivative_one : PowerSeries.X * d⁄dX (1 : ℤ⟦X⟧) = 0 := by
  ext n; rw [coeff_X_mul_derivative, PowerSeries.coeff_one, map_zero]
  rcases n with _ | m <;> simp

private theorem X_mul_derivative_mul (f g : ℤ⟦X⟧) :
    PowerSeries.X * d⁄dX (f * g) =
      (PowerSeries.X * d⁄dX f) * g + f * (PowerSeries.X * d⁄dX g) := by
  ext n
  rw [coeff_X_mul_derivative, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  rw [coeff_X_mul_derivative, coeff_X_mul_derivative, ← hsum, Nat.cast_add]; ring

private theorem X_mul_derivative_sq (f : ℤ⟦X⟧) :
    PowerSeries.X * d⁄dX (f ^ 2) = 2 * f * (PowerSeries.X * d⁄dX f) := by
  rw [sq, X_mul_derivative_mul]; ring

private theorem X_mul_derivative_expand {m : ℕ} (hm : m ≠ 0) (f : ℤ⟦X⟧) :
    PowerSeries.X * d⁄dX (PowerSeries.expand m hm f) =
      PowerSeries.C (m : ℤ) * PowerSeries.expand m hm (PowerSeries.X * d⁄dX f) := by
  ext n; rw [coeff_X_mul_derivative, PowerSeries.coeff_C_mul]
  by_cases hd : m ∣ n
  · obtain ⟨q, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, coeff_X_mul_derivative]
    push_cast; ring
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm _ hd,
      PowerSeries.coeff_expand_of_not_dvd m hm _ hd, mul_zero, mul_zero]

private theorem expand_two_expand_two (f : ℤ⟦X⟧) :
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.expand 2 (NeZero.ne 2) f) =
      PowerSeries.expand 4 (NeZero.ne 4) f := by
  rw [← PowerSeries.expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2)]

/-- Formal logarithmic-derivative identity $X \frac{d}{dX} P(X) = P(X) \sum_{j \ge 1} \sigma(j) X^j$
in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem X_mul_derivative_partitionSeries :
    PowerSeries.X * d⁄dX (Nat.Partition.partitionSeries ℤ) =
      Nat.Partition.partitionSeries ℤ * sigmaSeries := by
  have hcard : ∀ m : ℕ,
      Combinatorics.weightedPartitionCount (fun _ ↦ 1) m = Fintype.card (Nat.Partition m) := by
    intro m
    have hc := congrArg (PowerSeries.coeff m) (PowerSeries.weightedPartitionSeries_const_one ℤ)
    rw [PowerSeries.coeff_weightedPartitionSeries, Nat.Partition.coeff_partitionSeries] at hc
    exact Nat.cast_injective hc
  rw [mul_comm (Nat.Partition.partitionSeries ℤ)]; ext n
  rw [coeff_X_mul_derivative, Nat.Partition.coeff_partitionSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ sigmaSeries.coeff a * (Nat.Partition.partitionSeries ℤ).coeff b)]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← Finset.sum_subset (s₁ := Finset.Icc 1 n)
      (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
      (fun k hk hnot ↦ by
        have hk0 : k = 0 := by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnot; omega
        subst hk0; simp)]
    have hrec := congrArg (Nat.cast (R := ℤ))
      (Combinatorics.mul_weightedPartitionCount_pow_pred_eq_sum_Icc (d := 1) le_rfl n)
    simp only [Nat.sub_self, pow_zero, hcard, Nat.cast_mul, Nat.cast_sum] at hrec
    rw [hrec]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [coeff_sigmaSeries, ite_eq_right hk0, Nat.Partition.coeff_partitionSeries]

/-- Formal logarithmic-derivative identity
$X \frac{d}{dX} (X; X)_\infty = -(X; X)_\infty \sum_{j \ge 1} \sigma(j) X^j$ in
$\mathbb{Z}\llbracket X \rrbracket$. -/
theorem X_mul_derivative_pentagonalSeries :
    PowerSeries.X * d⁄dX (PowerSeries.pentagonalSeries ℤ) =
      -PowerSeries.pentagonalSeries ℤ * sigmaSeries := by
  have h0 := congrArg (fun f : ℤ⟦X⟧ ↦ PowerSeries.X * d⁄dX f)
    (Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ)
  rw [X_mul_derivative_mul, X_mul_derivative_partitionSeries, X_mul_derivative_one] at h0
  calc PowerSeries.X * d⁄dX (PowerSeries.pentagonalSeries ℤ)
      = (PowerSeries.pentagonalSeries ℤ * Nat.Partition.partitionSeries ℤ) *
          (PowerSeries.X * d⁄dX (PowerSeries.pentagonalSeries ℤ)) := by
        rw [Nat.Partition.pentagonalSeries_mul_partitionSeries, one_mul]
    _ = PowerSeries.pentagonalSeries ℤ *
          (Nat.Partition.partitionSeries ℤ * sigmaSeries * PowerSeries.pentagonalSeries ℤ +
            Nat.Partition.partitionSeries ℤ *
              (PowerSeries.X * d⁄dX (PowerSeries.pentagonalSeries ℤ))) -
          (PowerSeries.pentagonalSeries ℤ * Nat.Partition.partitionSeries ℤ) *
            (PowerSeries.pentagonalSeries ℤ * sigmaSeries) := by ring
    _ = -PowerSeries.pentagonalSeries ℤ * sigmaSeries := by
        rw [h0, Nat.Partition.pentagonalSeries_mul_partitionSeries]; ring

private theorem rescale_neg_one_ramanujanPhi_mul_expand_two :
    PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) *
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries ℤ ^ 2 := by
  let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
  calc PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)
      = ((∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)) ^ 2 := by
        rw [PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod]; ring
    _ = PowerSeries.pentagonalSeries ℤ ^ 2 := by rw [PowerSeries.tprod_one_sub_odd_mul_expand_two]

private theorem expand_two_rescale_neg_one_ramanujanPhi_mul_expand_four :
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
      PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 2 := by
  have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2))
    rescale_neg_one_ramanujanPhi_mul_expand_two
  rwa [map_mul, map_pow, expand_two_expand_two] at h

/-- Product factorization $\varphi(X) = \overline{P}(X)\,\varphi(-X^2)^2$ in
$\mathbb{Z}\llbracket X \rrbracket$. -/
theorem ramanujanPhi_eq_overpartitionSeries_mul :
    PowerSeries.ramanujanPhi ℤ =
      Nat.Partition.overpartitionSeries ℤ *
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) ^ 2 := by
  set E2 := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)
  set E4 := PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries ℤ)
  set Φ := PowerSeries.expand 2 (NeZero.ne 2)
    (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))
  have hu : IsUnit (PowerSeries.pentagonalSeries ℤ ^ 2 * E4 ^ 2) :=
    ((PowerSeries.isUnit_pentagonalSeries ℤ).pow 2).mul
      ((PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 4)).pow 2)
  refine hu.mul_right_cancel ?_
  have hsq : Φ ^ 2 * E4 ^ 2 = E2 ^ 4 := by
    calc Φ ^ 2 * E4 ^ 2 = (Φ * E4) ^ 2 := by ring
      _ = E2 ^ 4 := by rw [expand_two_rescale_neg_one_ramanujanPhi_mul_expand_four]; ring
  calc PowerSeries.ramanujanPhi ℤ * (PowerSeries.pentagonalSeries ℤ ^ 2 * E4 ^ 2)
      = PowerSeries.ramanujanPhi ℤ * PowerSeries.pentagonalSeries ℤ ^ 2 * E4 ^ 2 := by ring
    _ = E2 ^ 5 := PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq
    _ = (Nat.Partition.overpartitionSeries ℤ * PowerSeries.pentagonalSeries ℤ ^ 2) *
          (Φ ^ 2 * E4 ^ 2) := by
        rw [Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq, hsq]; ring
    _ = Nat.Partition.overpartitionSeries ℤ * Φ ^ 2 *
          (PowerSeries.pentagonalSeries ℤ ^ 2 * E4 ^ 2) := by ring

private theorem X_mul_derivative_ramanujanPhi :
    PowerSeries.X * d⁄dX (PowerSeries.ramanujanPhi ℤ) = 2 * posSqWeightedSeries := by
  ext n
  rw [coeff_X_mul_derivative, PowerSeries.coeff_ramanujanPhi,
    show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, coeff_posSqWeightedSeries]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · by_cases hsq : Nat.sqrt n ^ 2 = n <;> simp [hn, hsq, mul_comm]

private theorem X_mul_derivative_overpartitionSeries :
    PowerSeries.X * d⁄dX (Nat.Partition.overpartitionSeries ℤ) =
      2 * Nat.Partition.overpartitionSeries ℤ *
        (sigmaSeries - PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries) := by
  refine ((PowerSeries.isUnit_pentagonalSeries ℤ).pow 2).mul_right_cancel ?_
  have h := congrArg (fun f : ℤ⟦X⟧ ↦ PowerSeries.X * d⁄dX f)
    (Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq ℤ)
  rw [X_mul_derivative_mul, X_mul_derivative_sq, X_mul_derivative_expand,
    X_mul_derivative_pentagonalSeries, Nat.cast_ofNat, map_ofNat, map_mul, map_neg,
    ← Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq] at h
  linear_combination h

private theorem X_mul_derivative_expand_two_rescale_neg_one_ramanujanPhi :
    PowerSeries.X * d⁄dX
        (PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) =
      4 * PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
        (PowerSeries.expand 4 (NeZero.ne 4) sigmaSeries -
          PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries) := by
  refine (PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 4)).mul_right_cancel ?_
  have h := congrArg (fun f : ℤ⟦X⟧ ↦ PowerSeries.X * d⁄dX f)
    expand_two_rescale_neg_one_ramanujanPhi_mul_expand_four
  rw [X_mul_derivative_mul, X_mul_derivative_sq,
    X_mul_derivative_expand (NeZero.ne 4) (PowerSeries.pentagonalSeries ℤ),
    X_mul_derivative_expand (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ),
    X_mul_derivative_pentagonalSeries] at h
  simp only [Nat.cast_ofNat, map_ofNat, map_mul, map_neg] at h
  have hsub :
      4 * (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 2) *
          PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries =
        4 * (PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
          PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries ℤ)) *
          PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries := by
    rw [expand_two_rescale_neg_one_ramanujanPhi_mul_expand_four]
  linear_combination h - hsub

private theorem two_mul_oddSomeInnerSeries_eq_sigma :
    2 * oddSomeInnerSeries =
      2 * (sigmaSeries - 5 * PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries +
        4 * PowerSeries.expand 4 (NeZero.ne 4) sigmaSeries) := by
  rw [two_mul_oddSomeInnerSeries_eq, dsomeInnerSeries_eq_someInnerSeries_sub,
    someInnerSeries_eq_sigmaSeries_sub, map_sub, map_mul, map_ofNat, expand_two_expand_two]
  ring

/-- Denominator-cleared Gireesh–Hemanthkumar theta identity
$\varphi(-X^2)^2 \sum_{n \ge 0} \overline{\mathrm{SOME}}(n) X^n = 2 \sum_{k \ge 1} k^2 X^{k^2}$ in
$\mathbb{Z}\llbracket X \rrbracket$. -/
theorem expand_two_rescale_neg_one_ramanujanPhi_sq_mul_overpartitionSomeSeries :
    PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) ^ 2 *
      overpartitionSomeSeries =
      2 * posSqWeightedSeries := by
  have hd := congrArg (fun f : ℤ⟦X⟧ ↦ PowerSeries.X * d⁄dX f)
    ramanujanPhi_eq_overpartitionSeries_mul
  rw [X_mul_derivative_ramanujanPhi, X_mul_derivative_mul, X_mul_derivative_overpartitionSeries,
    X_mul_derivative_sq, X_mul_derivative_expand_two_rescale_neg_one_ramanujanPhi] at hd
  rw [overpartitionSomeSeries_eq_two_mul_overpartitionSeries_mul_oddSomeInnerSeries]
  set Φ := PowerSeries.expand 2 (NeZero.ne 2)
    (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))
  calc Φ ^ 2 * (2 * Nat.Partition.overpartitionSeries ℤ * oddSomeInnerSeries)
      = Φ ^ 2 * Nat.Partition.overpartitionSeries ℤ * (2 * oddSomeInnerSeries) := by ring
    _ = 2 * Nat.Partition.overpartitionSeries ℤ *
          (sigmaSeries - PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries) * Φ ^ 2 +
        Nat.Partition.overpartitionSeries ℤ *
          (2 * Φ * (4 * Φ * (PowerSeries.expand 4 (NeZero.ne 4) sigmaSeries -
            PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries))) := by
        rw [two_mul_oddSomeInnerSeries_eq_sigma]; ring
    _ = 2 * posSqWeightedSeries := hd.symm

/-! ### Part 2: Divisor-Sum Convolution Identity for `SOME(n)` -/

private theorem coeff_expand_two_mul_eq_sum_range (f g : ℤ⟦X⟧) (n : ℕ) :
    (PowerSeries.expand 2 (NeZero.ne 2) f * g).coeff n =
      ∑ j ∈ Finset.range (n / 2 + 1), f.coeff j * g.coeff (n - 2 * j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; symm
  refine Finset.sum_of_injOn (fun j : ℕ ↦ 2 * j)
    (fun a _ b _ h ↦ by dsimp at h; omega) ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj ⊢; omega
  · intro k hk hnot; simp only [Finset.mem_range] at hk
    by_cases h2 : 2 ∣ k
    · obtain ⟨j, rfl⟩ := h2
      exact absurd ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩ hnot
    · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) f h2, zero_mul]
  · intro j _; rw [PowerSeries.coeff_expand_mul]

private theorem sum_range_div_two_succ_eq_add_sum_Icc {M : Type*} [AddCommMonoid M]
    (n : ℕ) (h : ℕ → M) :
    ∑ j ∈ Finset.range (n / 2 + 1), h j = h 0 + ∑ j ∈ Finset.Icc 1 (n / 2), h j := by
  have hset : Finset.range (n / 2 + 1) = insert 0 (Finset.Icc 1 (n / 2)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

/-- Formal generating-function identity
$\sum_{n \ge 0} \mathrm{SOME}(n) X^n + 4 P(X) \sum_{i \ge 1} \sigma(i) X^{2i} = X \frac{d}{dX} P(X)$
in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem someSeries_add_four_mul_partitionSeries_mul_expand_two_sigmaSeries :
    someSeries +
        4 * Nat.Partition.partitionSeries ℤ * PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries =
      PowerSeries.X * d⁄dX (Nat.Partition.partitionSeries ℤ) := by
  rw [someSeries_eq_partitionSeries_mul_someInnerSeries, someInnerSeries_eq_sigmaSeries_sub,
    X_mul_derivative_partitionSeries]
  ring

/-- Divisor-sum convolution identity for $\mathrm{SOME}(n)$: for every $n \in \mathbb{N}$,
$\mathrm{SOME}(n) + 4 \sum_{i=1}^{\lfloor n/2 \rfloor} p(n - 2i)\,\sigma(i) = n\,p(n)$. -/
theorem some_add_four_mul_sum_partition_mul_sigma (n : ℕ) :
    some n +
        4 * ∑ i ∈ Finset.Icc 1 (n / 2),
          (Fintype.card (Nat.Partition (n - 2 * i)) : ℤ) * (ArithmeticFunction.sigma 1 i : ℤ) =
      (n : ℤ) * (Fintype.card (Nat.Partition n) : ℤ) := by
  have hc := congrArg (PowerSeries.coeff n)
    someSeries_add_four_mul_partitionSeries_mul_expand_two_sigmaSeries
  rw [map_add, coeff_someSeries, coeff_X_mul_derivative, Nat.Partition.coeff_partitionSeries,
    show 4 * Nat.Partition.partitionSeries ℤ * PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries =
      PowerSeries.C 4 *
        (PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries * Nat.Partition.partitionSeries ℤ) by
      change 4 * _ * _ = 4 * _; ring,
    PowerSeries.coeff_C_mul, coeff_expand_two_mul_eq_sum_range,
    sum_range_div_two_succ_eq_add_sum_Icc] at hc
  simp only [coeff_sigmaSeries, ↓reduceIte, zero_mul, zero_add] at hc
  rw [← hc]; congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
  rw [ite_eq_right hi0, Nat.Partition.coeff_partitionSeries, mul_comm]

/-! ### Part 3: Sum-of-Squares Recurrences and Modulo `4` and `8` Congruences for
`\overline{SOME}(n)` -/

private theorem isSquare_nat_iff_sqrt_sq_eq (n : ℕ) : IsSquare n ↔ Nat.sqrt n ^ 2 = n :=
  ⟨fun ⟨m, hm⟩ ↦ by rw [hm, Nat.sqrt_eq, sq], fun h ↦ ⟨Nat.sqrt n, by rw [← sq]; exact h.symm⟩⟩

/-- Two-squares recurrence for $\overline{\mathrm{SOME}}(n)$:
$\overline{\mathrm{SOME}}(n) + \sum_{j=1}^{\lfloor n/2 \rfloor} (-1)^j r_2(j)\,
\overline{\mathrm{SOME}}(n - 2j)$ equals $2n$ when $n$ is a square and $0$ otherwise. -/
theorem overpartitionSome_add_sum_sumOfSquaresCount_two (n : ℕ) :
    overpartitionSome n +
        ∑ j ∈ Finset.Icc 1 (n / 2),
          (-1 : ℤ) ^ j * (sumOfSquaresCount 2 j : ℤ) * overpartitionSome (n - 2 * j) =
      if IsSquare n then 2 * (n : ℤ) else 0 := by
  have hc := congrArg (PowerSeries.coeff n)
    expand_two_rescale_neg_one_ramanujanPhi_sq_mul_overpartitionSomeSeries
  rw [← map_pow, coeff_expand_two_mul_eq_sum_range, sum_range_div_two_succ_eq_add_sum_Icc,
    show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
    coeff_posSqWeightedSeries] at hc
  simp only [coeff_rescale_neg_one_ramanujanPhi_pow, coeff_overpartitionSomeSeries, pow_zero,
    sumOfSquaresCount_at_zero, Nat.cast_one, one_mul, mul_zero, Nat.sub_zero] at hc
  rw [hc]
  rcases eq_or_ne n 0 with rfl | hn <;> simp [*, isSquare_nat_iff_sqrt_sq_eq]

/-- Congruence modulo $4$ for $\overline{\mathrm{SOME}}(n)$:
$\overline{\mathrm{SOME}}(n) \equiv 2 \pmod{4}$ if $n$ is an odd square, and
$\overline{\mathrm{SOME}}(n) \equiv 0 \pmod{4}$ otherwise. -/
theorem overpartitionSome_modEq_four (n : ℕ) :
    overpartitionSome n ≡ (if Odd n ∧ IsSquare n then 2 else 0) [ZMOD 4] := by
  have hrec := overpartitionSome_add_sum_sumOfSquaresCount_two n
  have hdvd : (4 : ℤ) ∣ ∑ j ∈ Finset.Icc 1 (n / 2),
      (-1 : ℤ) ^ j * (sumOfSquaresCount 2 j : ℤ) * overpartitionSome (n - 2 * j) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    rw [sumOfSquaresCount_two_of_pos (Finset.mem_Icc.mp hj).1]
    exact ⟨(-1 : ℤ) ^ j * (∑ d ∈ j.divisors.filter Odd, (-1 : ℤ) ^ ((d - 1) / 2)) *
      overpartitionSome (n - 2 * j), by ring⟩
  obtain ⟨q, hq⟩ := hdvd
  have hmod1 : overpartitionSome n ≡ (if IsSquare n then 2 * (n : ℤ) else 0) [ZMOD 4] :=
    Int.modEq_iff_dvd.mpr ⟨q, by linarith⟩
  refine hmod1.trans ?_
  by_cases hsq : IsSquare n
  · by_cases hodd : Odd n
    · simp only [hsq, hodd, and_self, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hodd
      exact Int.modEq_iff_dvd.mpr ⟨-(k : ℤ), by push_cast; ring⟩
    · simp only [hsq, hodd, false_and, ↓reduceIte]
      obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd
      exact Int.modEq_iff_dvd.mpr ⟨-(k : ℤ), by push_cast; ring⟩
  · simp [hsq]

/-- Four-squares and two-squares convolution identity for $\overline{\mathrm{SOME}}(n)$:
$\sum_{j=0}^{\lfloor n/2 \rfloor} (-1)^j r_4(j)\,\overline{\mathrm{SOME}}(n - 2j) =
2 \sum_{k \ge 1,\, k^2 \le n,\, k^2 \equiv n \pmod 2} k^2 (-1)^{(n - k^2)/2} r_2((n - k^2)/2)$. -/
theorem sum_sumOfSquaresCount_four_mul_overpartitionSome (n : ℕ) :
    ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℤ) ^ j * (sumOfSquaresCount 4 j : ℤ) * overpartitionSome (n - 2 * j) =
      2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k ^ 2 ≤ n ∧ n % 2 = k ^ 2 % 2),
        ((k ^ 2 : ℕ) : ℤ) * (-1 : ℤ) ^ ((n - k ^ 2) / 2) *
          (sumOfSquaresCount 2 ((n - k ^ 2) / 2) : ℤ) := by
  set Φ := PowerSeries.expand 2 (NeZero.ne 2)
    (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))
  have hser : Φ ^ 4 * overpartitionSomeSeries =
      PowerSeries.C 2 * (posSqWeightedSeries * Φ ^ 2) := by
    calc Φ ^ 4 * overpartitionSomeSeries
        = Φ ^ 2 * (Φ ^ 2 * overpartitionSomeSeries) := by ring
      _ = Φ ^ 2 * (2 * posSqWeightedSeries) := by
          rw [expand_two_rescale_neg_one_ramanujanPhi_sq_mul_overpartitionSomeSeries]
      _ = PowerSeries.C 2 * (posSqWeightedSeries * Φ ^ 2) := by change _ = 2 * _; ring
  have hc := congrArg (PowerSeries.coeff n) hser
  have hPhi4 : Φ ^ 4 = PowerSeries.expand 2 (NeZero.ne 2)
      ((PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) ^ 4) := (map_pow _ _ 4).symm
  have hPhi2 : Φ ^ 2 = PowerSeries.expand 2 (NeZero.ne 2)
      ((PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) ^ 2) := (map_pow _ _ 2).symm
  rw [hPhi4, hPhi2, coeff_expand_two_mul_eq_sum_range, PowerSeries.coeff_C_mul] at hc
  simp only [coeff_rescale_neg_one_ramanujanPhi_pow, coeff_overpartitionSomeSeries] at hc
  rw [hc]; congr 1
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; symm
  refine Finset.sum_of_injOn (fun k : ℕ ↦ k ^ 2)
    (fun a _ b _ h ↦ Nat.pow_left_injective two_ne_zero h) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro m hm hnot
    simp only [Finset.mem_range] at hm; rw [coeff_posSqWeightedSeries]
    split_ifs with hsq
    · obtain ⟨hm0, hsqrt⟩ := hsq
      set k := Nat.sqrt m
      have hk1 : 1 ≤ k := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hkn : k ≤ n := (Nat.sqrt_le_self m).trans (by omega)
      have hnd : ¬ 2 ∣ n - m := fun hdvd ↦ hnot
        ⟨k, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, by omega, by omega⟩), hsqrt⟩
      rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hnd, mul_zero]
    · rw [zero_mul]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    have hdvd : 2 ∣ n - k ^ 2 := by omega
    rw [coeff_posSqWeightedSeries_sq hk.1.1, PowerSeries.coeff_expand, ite_eq_left hdvd,
      coeff_rescale_neg_one_ramanujanPhi_pow]
    ring

/-- Strengthened congruence modulo $8$ for $\overline{\mathrm{SOME}}(n)$:
$\overline{\mathrm{SOME}}(n) \equiv 2 \pmod{8}$ if $n$ is an odd square, and
$\overline{\mathrm{SOME}}(n) \equiv 0 \pmod{8}$ otherwise. -/
theorem overpartitionSome_modEq_eight (n : ℕ) :
    overpartitionSome n ≡ (if Odd n ∧ IsSquare n then 2 else 0) [ZMOD 8] := by
  have hrec := sum_sumOfSquaresCount_four_mul_overpartitionSome n
  rw [sum_range_div_two_succ_eq_add_sum_Icc] at hrec
  simp only [pow_zero, sumOfSquaresCount_at_zero, Nat.cast_one, one_mul, mul_zero, Nat.sub_zero]
    at hrec
  have hdvd_lhs : (8 : ℤ) ∣ ∑ j ∈ Finset.Icc 1 (n / 2),
      (-1 : ℤ) ^ j * (sumOfSquaresCount 4 j : ℤ) * overpartitionSome (n - 2 * j) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    rw [sumOfSquaresCount_four_of_pos (Finset.mem_Icc.mp hj).1, Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨(-1 : ℤ) ^ j * ((∑ d ∈ j.divisors.filter (fun d ↦ ¬ 4 ∣ d), d : ℕ) : ℤ) *
      overpartitionSome (n - 2 * j), by ring⟩
  set S := (Finset.Icc 1 n).filter (fun k ↦ k ^ 2 ≤ n ∧ n % 2 = k ^ 2 % 2)
  set term : ℕ → ℤ := fun k ↦
    ((k ^ 2 : ℕ) : ℤ) * (-1 : ℤ) ^ ((n - k ^ 2) / 2) *
      (sumOfSquaresCount 2 ((n - k ^ 2) / 2) : ℤ)
  obtain ⟨q₁, hq₁⟩ := hdvd_lhs
  have hmod_rhs : overpartitionSome n ≡ 2 * ∑ k ∈ S, term k [ZMOD 8] :=
    Int.modEq_iff_dvd.mpr ⟨q₁, by linarith⟩
  refine hmod_rhs.trans ?_
  have hlt_dvd : ∀ k ∈ S, k ^ 2 < n → (8 : ℤ) ∣ 2 * term k := by
    intro k hk hlt
    have hkS := Finset.mem_filter.mp hk
    dsimp only [term]; rw [sumOfSquaresCount_two_of_pos (by omega)]
    exact ⟨((k ^ 2 : ℕ) : ℤ) * (-1 : ℤ) ^ ((n - k ^ 2) / 2) *
      ∑ d ∈ ((n - k ^ 2) / 2).divisors.filter Odd, (-1 : ℤ) ^ ((d - 1) / 2), by ring⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · have hS0 : S = ∅ := by ext k; simp [S]
    simp [hS0]
  · by_cases hsq : IsSquare n
    · have hsqrt_sq : Nat.sqrt n ^ 2 = n := (isSquare_nat_iff_sqrt_sq_eq n).mp hsq
      set k₀ := Nat.sqrt n
      have hk₀_mem : k₀ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hn0), Nat.sqrt_le_self n⟩,
          hsqrt_sq.le, by rw [hsqrt_sq]⟩
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hk₀_mem]
      have herase_dvd : (8 : ℤ) ∣ ∑ k ∈ S.erase k₀, 2 * term k := by
        refine Finset.dvd_sum fun k hk ↦ ?_
        obtain ⟨hkne, hkmem⟩ := Finset.mem_erase.mp hk
        exact hlt_dvd k hkmem (lt_of_le_of_ne (Finset.mem_filter.mp hkmem).2.1 fun heq ↦
          hkne (Nat.pow_left_injective two_ne_zero (heq.trans hsqrt_sq.symm)))
      obtain ⟨q₂, hq₂⟩ := herase_dvd
      have hterm0 : 2 * term k₀ = 2 * ((k₀ ^ 2 : ℕ) : ℤ) := by
        dsimp only [term]
        rw [hsqrt_sq, Nat.sub_self, Nat.zero_div, pow_zero, sumOfSquaresCount_at_zero]; norm_num
      have hred : 2 * term k₀ + ∑ k ∈ S.erase k₀, 2 * term k ≡ 2 * ((k₀ ^ 2 : ℕ) : ℤ) [ZMOD 8] := by
        rw [hterm0, Int.modEq_iff_dvd]; exact ⟨-q₂, by linarith⟩
      refine hred.trans ?_
      rcases Nat.even_or_odd k₀ with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hevn : ¬ Odd n := by
          rw [Nat.not_odd_iff_even, ← hsqrt_sq, hm]; exact ⟨2 * m ^ 2, by ring⟩
        simp only [hevn, hsq, false_and, ↓reduceIte]
        rw [hm, Int.modEq_iff_dvd]; exact ⟨-((m : ℤ) ^ 2), by push_cast; ring⟩
      · have hoddn : Odd n := by rw [← hsqrt_sq, hm]; exact ⟨2 * m ^ 2 + 2 * m, by ring⟩
        simp only [hoddn, hsq, and_self, ↓reduceIte]
        rw [hm, Int.modEq_iff_dvd]; exact ⟨-((m : ℤ) ^ 2 + (m : ℤ)), by push_cast; ring⟩
    · simp only [hsq, and_false, ↓reduceIte]; rw [Finset.mul_sum]
      obtain ⟨q₂, hq₂⟩ := Finset.dvd_sum fun k hk ↦
        hlt_dvd k hk (lt_of_le_of_ne (Finset.mem_filter.mp hk).2.1 fun heq ↦
          hsq ⟨k, by rw [← sq]; exact heq.symm⟩)
      exact Int.modEq_iff_dvd.mpr ⟨-q₂, by linarith⟩

/-! ### Part 4: Modulo `2^(α + 2)` Congruence Criterion for `\overline{SOME}(n)` -/

private theorem ramanujanPhi_eq_one_add_two_mul_posSqSeries :
    PowerSeries.ramanujanPhi ℤ = 1 + 2 * PaperLib.PowerSeries.posSqSeries ℤ := by
  ext n
  rw [PowerSeries.coeff_ramanujanPhi, map_add, PowerSeries.coeff_one,
    show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
    PaperLib.PowerSeries.coeff_posSqSeries]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    by_cases hsq : Nat.sqrt n ^ 2 = n <;> simp [hn, h1, hsq]

private theorem one_add_two_mul_pow_two_pow (B : ℤ⟦X⟧) (α : ℕ) :
    ∃ C : ℤ⟦X⟧, (1 + 2 * B) ^ (2 ^ (α + 1)) = 1 + PowerSeries.C (2 ^ (α + 2) : ℤ) * C := by
  induction α with
  | zero =>
    exact ⟨B + B ^ 2, by change (1 + 2 * B) ^ 2 = 1 + (4 : ℤ⟦X⟧) * (B + B ^ 2); ring⟩
  | succ α ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C + PowerSeries.C (2 ^ (α + 1) : ℤ) * C ^ 2, ?_⟩
    rw [show 2 ^ (α + 1 + 1) = 2 ^ (α + 1) * 2 by rw [pow_succ], pow_mul, hC]
    have h2 : PowerSeries.C (2 ^ (α + 1 + 2) : ℤ) =
        (2 : ℤ⟦X⟧) * PowerSeries.C (2 ^ (α + 2) : ℤ) := by
      rw [show α + 1 + 2 = (α + 2) + 1 by omega, pow_succ', map_mul]; rfl
    have hsq2 : PowerSeries.C (2 ^ (α + 2) : ℤ) ^ 2 =
        PowerSeries.C (2 ^ (α + 1 + 2) : ℤ) * PowerSeries.C (2 ^ (α + 1) : ℤ) := by
      rw [← map_pow, ← map_mul]; congr 1; ring
    calc (1 + PowerSeries.C (2 ^ (α + 2) : ℤ) * C) ^ 2
        = 1 + (2 * PowerSeries.C (2 ^ (α + 2) : ℤ)) * C +
            PowerSeries.C (2 ^ (α + 2) : ℤ) ^ 2 * C ^ 2 := by ring
      _ = 1 + PowerSeries.C (2 ^ (α + 1 + 2) : ℤ) *
            (C + PowerSeries.C (2 ^ (α + 1) : ℤ) * C ^ 2) := by rw [← h2, hsq2]; ring

/-- Congruence modulo $2^{\alpha + 2}$ expressing $\overline{\mathrm{SOME}}(n)$ in terms of
$r_{2^{\alpha + 1} - 2}$:
$\overline{\mathrm{SOME}}(n) \equiv 2 \sum_{k \ge 1,\, m \ge 0,\, k^2 + 2m = n}
(-1)^m k^2 r_{2^{\alpha + 1} - 2}(m) \pmod{2^{\alpha + 2}}$. -/
theorem overpartitionSome_modEq_two_mul_sum_sumOfSquaresCount (α n : ℕ) :
    overpartitionSome n ≡
      2 * ∑ x ∈ (Finset.Icc 1 n ×ˢ Finset.range (n + 1)).filter
          (fun x ↦ x.1 ^ 2 + 2 * x.2 = n),
        (-1 : ℤ) ^ x.2 * ((x.1 ^ 2 : ℕ) : ℤ) *
          (sumOfSquaresCount (2 ^ (α + 1) - 2) x.2 : ℤ) [ZMOD (2 ^ (α + 2) : ℤ)] := by
  set Φ := PowerSeries.expand 2 (NeZero.ne 2)
    (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))
  have hPhi_form : Φ = 1 + 2 * PowerSeries.expand 2 (NeZero.ne 2)
      (PowerSeries.rescale (-1 : ℤ) (PaperLib.PowerSeries.posSqSeries ℤ)) := by
    dsimp only [Φ]
    rw [ramanujanPhi_eq_one_add_two_mul_posSqSeries, map_add, map_one, map_mul, map_ofNat,
      map_add, map_one, map_mul, map_ofNat]
  obtain ⟨C, hC⟩ := one_add_two_mul_pow_two_pow
    (PowerSeries.expand 2 (NeZero.ne 2)
      (PowerSeries.rescale (-1 : ℤ) (PaperLib.PowerSeries.posSqSeries ℤ))) α
  rw [← hPhi_form] at hC
  have hge2 : 2 ≤ 2 ^ (α + 1) := by
    simpa using Nat.pow_le_pow_right two_pos (by omega : 1 ≤ α + 1)
  set t := 2 ^ (α + 1) - 2
  have hser : Φ ^ (2 ^ (α + 1)) * overpartitionSomeSeries =
      PowerSeries.C 2 * (posSqWeightedSeries * Φ ^ t) := by
    calc Φ ^ (2 ^ (α + 1)) * overpartitionSomeSeries
        = Φ ^ t * (Φ ^ 2 * overpartitionSomeSeries) := by
          rw [← Nat.sub_add_cancel hge2, pow_add]; ring
      _ = PowerSeries.C 2 * (posSqWeightedSeries * Φ ^ t) := by
          rw [expand_two_rescale_neg_one_ramanujanPhi_sq_mul_overpartitionSomeSeries]
          change _ = 2 * _; ring
  have hc := congrArg (PowerSeries.coeff n) hser
  rw [hC, add_mul, one_mul, map_add, coeff_overpartitionSomeSeries, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hc
  have hPhit : Φ ^ t = PowerSeries.expand 2 (NeZero.ne 2)
      ((PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) ^ t) := (map_pow _ _ t).symm
  have hrhs : (posSqWeightedSeries * Φ ^ t).coeff n =
      ∑ x ∈ (Finset.Icc 1 n ×ˢ Finset.range (n + 1)).filter (fun x ↦ x.1 ^ 2 + 2 * x.2 = n),
        (-1 : ℤ) ^ x.2 * ((x.1 ^ 2 : ℕ) : ℤ) * (sumOfSquaresCount t x.2 : ℤ) := by
    rw [hPhit, PowerSeries.coeff_mul]; symm
    refine Finset.sum_of_injOn (fun x : ℕ × ℕ ↦ (x.1 ^ 2, 2 * x.2))
      (fun a _ b _ h ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (Nat.pow_left_injective two_ne_zero h1) (by omega)) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr hx.2)
    · rintro ⟨a, b⟩ hab hnot
      rw [Finset.mem_antidiagonal] at hab; rw [coeff_posSqWeightedSeries]
      split_ifs with hsq
      · obtain ⟨ha0, hsqrt⟩ := hsq
        by_cases hb2 : 2 ∣ b
        · obtain ⟨m, rfl⟩ := hb2
          exfalso; apply hnot
          set k := Nat.sqrt a
          have hk_sq : k ^ 2 = a := hsqrt
          have hk1 : 1 ≤ k := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero ha0)
          have hkn : k ≤ n := (Nat.sqrt_le_self a).trans (by omega)
          refine ⟨(k, m), Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩,
              Finset.mem_range.mpr (by omega)⟩, ?_⟩), Prod.ext hk_sq rfl⟩
          dsimp only; omega
        · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hb2, mul_zero]
      · rw [zero_mul]
    · rintro ⟨k, m⟩ hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      dsimp only
      rw [coeff_posSqWeightedSeries_sq hx.1.1.1, PowerSeries.coeff_expand_mul,
        coeff_rescale_neg_one_ramanujanPhi_pow]
      ring
  rw [hrhs] at hc
  exact Int.modEq_iff_dvd.mpr ⟨(C * overpartitionSomeSeries).coeff n, by linarith⟩

/-- Divisibility criterion modulo $2^{\alpha + 2}$ for $\overline{\mathrm{SOME}}(n)$: for all
$\alpha, n \in \mathbb{N}$, $\overline{\mathrm{SOME}}(n) \equiv 0 \pmod{2^{\alpha + 2}}$ if and only
if $\sum_{k \ge 1,\, m \ge 0,\, k^2 + 2m = n} (-1)^m k^2 r_{2^{\alpha + 1} - 2}(m) \equiv 0
\pmod{2^{\alpha + 1}}$. -/
theorem overpartitionSome_modEq_zero_two_pow_iff (α n : ℕ) :
    overpartitionSome n ≡ 0 [ZMOD (2 ^ (α + 2) : ℤ)] ↔
      (∑ x ∈ (Finset.Icc 1 n ×ˢ Finset.range (n + 1)).filter (fun x ↦ x.1 ^ 2 + 2 * x.2 = n),
        (-1 : ℤ) ^ x.2 * ((x.1 ^ 2 : ℕ) : ℤ) *
          (sumOfSquaresCount (2 ^ (α + 1) - 2) x.2 : ℤ)) ≡ 0 [ZMOD (2 ^ (α + 1) : ℤ)] := by
  set S := ∑ x ∈ (Finset.Icc 1 n ×ˢ Finset.range (n + 1)).filter (fun x ↦ x.1 ^ 2 + 2 * x.2 = n),
    (-1 : ℤ) ^ x.2 * ((x.1 ^ 2 : ℕ) : ℤ) * (sumOfSquaresCount (2 ^ (α + 1) - 2) x.2 : ℤ)
  have hmod := overpartitionSome_modEq_two_mul_sum_sumOfSquaresCount α n
  have hiff1 : overpartitionSome n ≡ 0 [ZMOD (2 ^ (α + 2) : ℤ)] ↔
      2 * S ≡ 0 [ZMOD (2 ^ (α + 2) : ℤ)] := ⟨fun h ↦ hmod.symm.trans h, fun h ↦ hmod.trans h⟩
  rw [hiff1, Int.modEq_zero_iff_dvd, Int.modEq_zero_iff_dvd,
    show (2 ^ (α + 2) : ℤ) = 2 * (2 ^ (α + 1) : ℤ) by rw [pow_succ']]
  exact mul_dvd_mul_iff_left (by norm_num)

/-! ### Part 5: `2`-Adic Divisor-Sum Formula for `DSOME(n)` -/

private theorem dsomeInnerSeries_eq_sigma_linear_comb :
    dsomeInnerSeries =
      sigmaSeries - 6 * PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries +
        8 * PowerSeries.expand 4 (NeZero.ne 4) sigmaSeries := by
  rw [dsomeInnerSeries_eq_someInnerSeries_sub, someInnerSeries_eq_sigmaSeries_sub,
    map_sub, map_mul, map_ofNat, expand_two_expand_two]
  ring

private theorem sigma_one_two_pow (k : ℕ) :
    (ArithmeticFunction.sigma 1 (2 ^ k) : ℤ) = 2 ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pow_one, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private theorem sigma_one_two_pow_mul_odd (k : ℕ) {u : ℕ} (hu : ¬ 2 ∣ u) :
    (ArithmeticFunction.sigma 1 (2 ^ k * u) : ℤ) =
      (2 ^ (k + 1) - 1 : ℤ) * (ArithmeticFunction.sigma 1 u : ℤ) := by
  have hcop : Nat.Coprime (2 ^ k) u :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hu).pow_left k
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.cast_mul,
    sigma_one_two_pow]

/-- At every odd positive index $j$, the $j$-th coefficient of `dsomeInnerSeries` equals
$\sigma(j)$. -/
theorem coeff_dsomeInnerSeries_of_odd {j : ℕ} (hj : Odd j) :
    dsomeInnerSeries.coeff j = (ArithmeticFunction.sigma 1 j : ℤ) := by
  have hj0 : j ≠ 0 := by obtain ⟨k, rfl⟩ := hj; omega
  have h2 : ¬ 2 ∣ j := fun hd ↦ (Nat.not_even_iff_odd.mpr hj) (even_iff_two_dvd.mpr hd)
  have h4 : ¬ 4 ∣ j := fun hd ↦ h2 (dvd_trans (by decide : 2 ∣ 4) hd)
  rw [dsomeInnerSeries_eq_sigma_linear_comb, map_add, map_sub, coeff_sigmaSeries,
    ite_eq_right hj0, show (6 : ℤ⟦X⟧) = PowerSeries.C 6 from rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2,
    show (8 : ℤ⟦X⟧) = PowerSeries.C 8 from rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ h4]
  ring

/-- At every even positive index $j \ge 1$, the $j$-th coefficient of `dsomeInnerSeries` equals
$-3 \sigma(j / 2^{\nu_2(j)})$. -/
theorem coeff_dsomeInnerSeries_of_even {j : ℕ} (hj1 : 1 ≤ j) (hj : Even j) :
    dsomeInnerSeries.coeff j =
      -3 * (ArithmeticFunction.sigma 1 (j / 2 ^ padicValNat 2 j) : ℤ) := by
  have hj0 : j ≠ 0 := by omega
  rw [Nat.padicValNat_def]
  set v := multiplicity 2 j
  set u := j / 2 ^ v
  have hdvd_v : 2 ^ v ∣ j := pow_multiplicity_dvd 2 j
  have hju : j = 2 ^ v * u := (Nat.mul_div_cancel' hdvd_v).symm
  have hu0 : u ≠ 0 := fun h0 ↦ hj0 (by rw [hju, h0, mul_zero])
  have hv1 : 1 ≤ v :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide) hj0).mp (by simpa using even_iff_two_dvd.mp hj)
  have hu_odd : ¬ 2 ∣ u := fun h2u ↦ by
    have hdvd_succ : 2 ^ (v + 1) ∣ j := by
      rw [hju, pow_succ]; exact mul_dvd_mul_left (2 ^ v) h2u
    have hle : v + 1 ≤ v := (Nat.pow_dvd_iff_le_multiplicity (by decide) hj0).mp hdvd_succ
    omega
  rw [dsomeInnerSeries_eq_sigma_linear_comb, map_add, map_sub,
    show (6 : ℤ⟦X⟧) = PowerSeries.C 6 from rfl, PowerSeries.coeff_C_mul,
    show (8 : ℤ⟦X⟧) = PowerSeries.C 8 from rfl, PowerSeries.coeff_C_mul]
  rcases eq_or_lt_of_le hv1 with hv_eq | hv_gt
  · have hj2 : j = 2 * u := by rw [hju, ← hv_eq, pow_one]
    have h4 : ¬ 4 ∣ j := by rw [hj2]; exact fun ⟨m, hm⟩ ↦ hu_odd ⟨m, by omega⟩
    rw [PowerSeries.coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ h4, hj2,
      PowerSeries.coeff_expand_mul, coeff_sigmaSeries,
      ite_eq_right (mul_ne_zero two_ne_zero hu0), coeff_sigmaSeries, ite_eq_right hu0,
      show 2 * u = 2 ^ 1 * u by ring, sigma_one_two_pow_mul_odd 1 hu_odd]
    ring
  · set w := v - 2
    have hvw : v = w + 2 := by omega
    have hj4 : j = 4 * (2 ^ w * u) := by rw [hju, hvw, pow_add]; ring
    have hj2 : j = 2 * (2 ^ (w + 1) * u) := by rw [hju, hvw, pow_succ', mul_assoc]
    have hw0 : 2 ^ w * u ≠ 0 := mul_ne_zero (pow_ne_zero w two_ne_zero) hu0
    have hw1 : 2 ^ (w + 1) * u ≠ 0 := mul_ne_zero (pow_ne_zero (w + 1) two_ne_zero) hu0
    have hc2 : (PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries).coeff j =
        (ArithmeticFunction.sigma 1 (2 ^ (w + 1) * u) : ℤ) := by
      rw [hj2, PowerSeries.coeff_expand_mul, coeff_sigmaSeries, ite_eq_right hw1]
    have hc4 : (PowerSeries.expand 4 (NeZero.ne 4) sigmaSeries).coeff j =
        (ArithmeticFunction.sigma 1 (2 ^ w * u) : ℤ) := by
      rw [hj4, PowerSeries.coeff_expand_mul, coeff_sigmaSeries, ite_eq_right hw0]
    rw [hc2, hc4, coeff_sigmaSeries, ite_eq_right hj0, hju, hvw,
      sigma_one_two_pow_mul_odd (w + 2) hu_odd, sigma_one_two_pow_mul_odd (w + 1) hu_odd,
      sigma_one_two_pow_mul_odd w hu_odd,
      show (2 : ℤ) ^ (w + 1 + 1) = 2 * (2 : ℤ) ^ (w + 1) by rw [pow_succ'],
      show (2 : ℤ) ^ (w + 2 + 1) = 4 * (2 : ℤ) ^ (w + 1) by
        rw [show w + 2 + 1 = (w + 1) + 2 by omega, pow_add]; ring]
    ring

/-- Divisor-sum convolution formula for $\mathrm{DSOME}(n)$ separating odd and even indices via the
$2$-adic valuation $\nu_2(j)$. -/
theorem dsome_eq_sum_odd_sub_three_mul_sum_even (n : ℕ) :
    dsome n =
      (∑ j ∈ (Finset.Icc 1 n).filter Odd,
        ((Nat.Partition.distincts (n - j)).card : ℤ) * (ArithmeticFunction.sigma 1 j : ℤ)) -
      3 * ∑ j ∈ (Finset.Icc 1 n).filter Even,
        ((Nat.Partition.distincts (n - j)).card : ℤ) *
          (ArithmeticFunction.sigma 1 (j / 2 ^ padicValNat 2 j) : ℤ) := by
  have hc := congrArg (PowerSeries.coeff n) dsomeSeries_eq_distinctsSeries_mul_dsomeInnerSeries
  rw [coeff_dsomeSeries, mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ dsomeInnerSeries.coeff a * (Nat.Partition.distinctsSeries ℤ).coeff b),
    ← Finset.sum_subset (s₁ := Finset.Icc 1 n)
      (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega))
      (fun j hj hnot ↦ by
        have hj0 : j = 0 := by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hnot; omega
        subst hj0; simp)] at hc
  rw [hc, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Odd,
    Finset.filter_congr (fun _ _ ↦ Nat.not_odd_iff_even)]
  have hodd_sum : ∑ j ∈ (Finset.Icc 1 n).filter Odd,
      dsomeInnerSeries.coeff j * (Nat.Partition.distinctsSeries ℤ).coeff (n - j) =
      ∑ j ∈ (Finset.Icc 1 n).filter Odd,
        ((Nat.Partition.distincts (n - j)).card : ℤ) * (ArithmeticFunction.sigma 1 j : ℤ) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [coeff_dsomeInnerSeries_of_odd (Finset.mem_filter.mp hj).2,
        Nat.Partition.coeff_distinctsSeries, mul_comm]
  have heven_sum : ∑ j ∈ (Finset.Icc 1 n).filter Even,
      dsomeInnerSeries.coeff j * (Nat.Partition.distinctsSeries ℤ).coeff (n - j) =
      -3 * ∑ j ∈ (Finset.Icc 1 n).filter Even,
        ((Nat.Partition.distincts (n - j)).card : ℤ) *
          (ArithmeticFunction.sigma 1 (j / 2 ^ padicValNat 2 j) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hjI, hjev⟩ := Finset.mem_filter.mp hj
    rw [coeff_dsomeInnerSeries_of_even (Finset.mem_Icc.mp hjI).1 hjev,
      Nat.Partition.coeff_distinctsSeries]; ring
  rw [hodd_sum, heven_sum]; ring

/-! ### Part 6: Pentagonal and Ramanujan $\psi$ Recurrence for `DSOME(n)` -/

/-- Formal generating-function identity
$\sum_{n \ge 0} \mathrm{DSOME}(n) X^n = (X^2; X^2)_\infty \sum_{n \ge 0} \mathrm{SOME}(n) X^n -
2 \psi(X) \sum_{n \ge 0} \mathrm{SOME}(n) X^{2n}$ in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem dsomeSeries_eq_expand_two_pentagonalSeries_mul_sub :
    dsomeSeries =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) * someSeries -
        2 * PowerSeries.ramanujanPsi ℤ * PowerSeries.expand 2 (NeZero.ne 2) someSeries := by
  have hinner : someInnerSeries = PowerSeries.pentagonalSeries ℤ * someSeries := by
    rw [someSeries_eq_partitionSeries_mul_someInnerSeries, ← mul_assoc,
      Nat.Partition.pentagonalSeries_mul_partitionSeries, one_mul]
  have hpsi : Nat.Partition.distinctsSeries ℤ *
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.ramanujanPsi ℤ := by
    refine (PowerSeries.isUnit_pentagonalSeries ℤ).mul_left_cancel ?_
    calc PowerSeries.pentagonalSeries ℤ *
            (Nat.Partition.distinctsSeries ℤ *
              PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ))
        = (Nat.Partition.distinctsSeries ℤ * PowerSeries.pentagonalSeries ℤ) *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) := by ring
      _ = PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 2 := by
            rw [Nat.Partition.distinctsSeries_mul_pentagonalSeries, sq]
      _ = PowerSeries.pentagonalSeries ℤ * PowerSeries.ramanujanPsi ℤ :=
            PowerSeries.pentagonalSeries_mul_ramanujanPsi.symm
  rw [dsomeSeries_eq_distinctsSeries_mul_dsomeInnerSeries, dsomeInnerSeries_eq_someInnerSeries_sub,
    hinner, map_mul]
  calc Nat.Partition.distinctsSeries ℤ *
          (PowerSeries.pentagonalSeries ℤ * someSeries -
            2 * (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) *
              PowerSeries.expand 2 (NeZero.ne 2) someSeries))
      = (Nat.Partition.distinctsSeries ℤ * PowerSeries.pentagonalSeries ℤ) * someSeries -
          2 * (Nat.Partition.distinctsSeries ℤ *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)) *
            PowerSeries.expand 2 (NeZero.ne 2) someSeries := by ring
    _ = PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) * someSeries -
          2 * PowerSeries.ramanujanPsi ℤ * PowerSeries.expand 2 (NeZero.ne 2) someSeries := by
          rw [Nat.Partition.distinctsSeries_mul_pentagonalSeries, hpsi]

private theorem doubled_pentagonal_toNat (j : ℤ) :
    (j * (3 * j - 1)).toNat = 2 * pentagonal j := by
  have hcast : j * (3 * j - 1) = ((2 * pentagonal j : ℕ) : ℤ) := by
    push_cast; exact (two_mul_natCast_pentagonal j).symm
  rw [hcast, Int.toNat_natCast]

private theorem doubled_pentagonal_le_iff (j : ℤ) (n : ℕ) :
    j * (3 * j - 1) ≤ (n : ℤ) ↔ 2 * pentagonal j ≤ n := by
  rw [← two_mul_natCast_pentagonal j]; exact_mod_cast Iff.rfl

private theorem mem_Icc_of_doubled_pentagonal_le {j : ℤ} {n : ℕ}
    (h : j * (3 * j - 1) ≤ (n : ℤ)) : j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  have := (doubled_pentagonal_le_iff j n).mp h
  exact Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le (by omega))

private theorem coeff_expand_two_pentagonalSeries_mul (g : ℤ⟦X⟧) (n : ℕ) :
    (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) * g).coeff n =
      ∑ j ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun j ↦ j * (3 * j - 1) ≤ (n : ℤ)),
        (j.negOnePow : ℤ) * g.coeff (n - (j * (3 * j - 1)).toNat) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; symm
  refine Finset.sum_of_injOn (fun j : ℤ ↦ 2 * pentagonal j)
    (fun a _ b _ h ↦ pentagonal_injective (by dsimp at h; omega)) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
    have := (doubled_pentagonal_le_iff j n).mp hj.2; omega
  · intro k hk hnot; simp only [Finset.mem_range] at hk
    by_cases h2 : 2 ∣ k
    · obtain ⟨m, rfl⟩ := h2; rw [PowerSeries.coeff_expand_mul]
      by_cases hm : m ∈ Set.range pentagonal
      · obtain ⟨j, rfl⟩ := hm
        have hjle : j * (3 * j - 1) ≤ (n : ℤ) := (doubled_pentagonal_le_iff j n).mpr (by omega)
        exact absurd ⟨j, Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨mem_Icc_of_doubled_pentagonal_le hjle, hjle⟩), rfl⟩ hnot
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm, zero_mul]
    · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2, zero_mul]
  · intro j _
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id,
      doubled_pentagonal_toNat]

private theorem two_mul_tri_aux (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private theorem tri_injective_aux : Function.Injective (fun j : ℕ ↦ j * (j + 1) / 2) :=
  (strictMono_nat_of_lt_succ fun j ↦ by
    have h1 := two_mul_tri_aux j; have h2 := two_mul_tri_aux (j + 1); nlinarith).injective

private theorem le_tri_aux (j : ℕ) : j ≤ j * (j + 1) / 2 := by
  have := two_mul_tri_aux j; rcases j with _ | m <;> [simp; nlinarith]

/-- Finite-interval identity expressing $\mathrm{DSOME}(n)$ in terms of $\mathrm{SOME}$ at doubled
pentagonal and halved triangular shifts. -/
theorem dsome_eq_sum_Icc_some_sub_two_mul_sum (n : ℕ) :
    dsome n =
      (∑ j ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun j ↦ j * (3 * j - 1) ≤ (n : ℤ)),
        (j.negOnePow : ℤ) * some (n - (j * (3 * j - 1)).toNat)) -
      2 * ∑ j ∈ (Finset.range (n + 1)).filter
          (fun j ↦ j * (j + 1) / 2 ≤ n ∧ n % 2 = (j * (j + 1) / 2) % 2),
        some ((n - j * (j + 1) / 2) / 2) := by
  have hc := congrArg (PowerSeries.coeff n) dsomeSeries_eq_expand_two_pentagonalSeries_mul_sub
  rw [coeff_dsomeSeries, map_sub, coeff_expand_two_pentagonalSeries_mul,
    show 2 * PowerSeries.ramanujanPsi ℤ * PowerSeries.expand 2 (NeZero.ne 2) someSeries =
      PowerSeries.C 2 *
        (PowerSeries.ramanujanPsi ℤ * PowerSeries.expand 2 (NeZero.ne 2) someSeries) by
      change 2 * _ * _ = 2 * _; ring,
    PowerSeries.coeff_C_mul] at hc
  simp only [coeff_someSeries] at hc
  rw [hc]; congr 2
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; symm
  refine Finset.sum_of_injOn (fun j : ℕ ↦ j * (j + 1) / 2)
    (fun a _ b _ h ↦ tri_injective_aux h) ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
  · intro k hk hnot; simp only [Finset.mem_range] at hk
    by_cases htri : ∃ j : ℕ, j * (j + 1) / 2 = k
    · obtain ⟨j, rfl⟩ := htri
      have hjle : j ≤ n := (le_tri_aux j).trans (by omega)
      have hnd : ¬ 2 ∣ n - j * (j + 1) / 2 := fun hdvd ↦ hnot
        ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩), rfl⟩
      rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hnd, mul_zero]
    · push Not at htri; rw [PowerSeries.coeff_ramanujanPsi_eq_zero ℤ htri, zero_mul]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rw [PowerSeries.coeff_ramanujanPsi_tri, one_mul, PowerSeries.coeff_expand,
      ite_eq_left (by omega), coeff_someSeries]

/-- Bilateral `finsum` identity expressing $\mathrm{DSOME}(n)$ in terms of $\mathrm{SOME}$ over
$j \in \mathbb{Z}$ with $j(3j - 1) \le n$ and $j \in \mathbb{N}$ with $j(j + 1)/2 \le n$ of
matching parity. -/
theorem dsome_eq_finsum_some_sub_two_mul_sum (n : ℕ) :
    dsome n =
      (∑ᶠ j : ℤ,
        if j * (3 * j - 1) ≤ (n : ℤ) then
          (j.negOnePow : ℤ) * some (n - (j * (3 * j - 1)).toNat)
        else 0) -
      2 * ∑ j ∈ (Finset.range (n + 1)).filter
          (fun j ↦ j * (j + 1) / 2 ≤ n ∧ n % 2 = (j * (j + 1) / 2) % 2),
        some ((n - j * (j + 1) / 2) / 2) := by
  rw [dsome_eq_sum_Icc_some_sub_two_mul_sum n]; congr 1; symm
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-(n : ℤ)) (n : ℤ)), Finset.sum_filter]
  intro j hj; rw [Function.mem_support] at hj
  by_cases hle : j * (3 * j - 1) ≤ (n : ℤ)
  · exact Finset.mem_coe.mpr (mem_Icc_of_doubled_pentagonal_le hle)
  · exact absurd (ite_eq_right hle) hj

/-! ### Part 7: Pentagonal Recurrence for `\overline{SOME}(n)`, Erratum Counterexample, and
Bilateral Repair -/

/-- Formal generating-function identity
$(X; X)_\infty \sum_{n \ge 0} \overline{\mathrm{SOME}}(n) X^n =
(X^2; X^2)_\infty \sum_{n \ge 0} \mathrm{SOME}(n) X^n + \sum_{n \ge 0} \mathrm{DSOME}(n) X^n$ in
$\mathbb{Z}\llbracket X \rrbracket$. -/
theorem pentagonalSeries_mul_overpartitionSomeSeries :
    PowerSeries.pentagonalSeries ℤ * overpartitionSomeSeries =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) * someSeries +
        dsomeSeries := by
  rw [overpartitionSomeSeries_eq_add]
  calc PowerSeries.pentagonalSeries ℤ *
          (Nat.Partition.distinctsSeries ℤ * someSeries +
            Nat.Partition.partitionSeries ℤ * dsomeSeries)
      = (Nat.Partition.distinctsSeries ℤ * PowerSeries.pentagonalSeries ℤ) * someSeries +
          (PowerSeries.pentagonalSeries ℤ * Nat.Partition.partitionSeries ℤ) * dsomeSeries := by
        ring
    _ = PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) * someSeries +
          dsomeSeries := by
        rw [Nat.Partition.distinctsSeries_mul_pentagonalSeries,
          Nat.Partition.pentagonalSeries_mul_partitionSeries, one_mul]

private theorem pentagonal_ediv_two_eq_natCast (r : ℤ) :
    r * (3 * r - 1) / 2 = (pentagonal r : ℤ) := by
  have h2 : r * (3 * r - 1) = (pentagonal r : ℤ) * 2 := by linarith [two_mul_natCast_pentagonal r]
  rw [h2, Int.mul_ediv_cancel _ (by decide)]

private theorem pentagonal_ediv_two_toNat (r : ℤ) :
    (r * (3 * r - 1) / 2).toNat = pentagonal r := by
  rw [pentagonal_ediv_two_eq_natCast, Int.toNat_natCast]

private theorem pentagonal_ediv_two_le_iff (r : ℤ) (n : ℕ) :
    r * (3 * r - 1) / 2 ≤ (n : ℤ) ↔ pentagonal r ≤ n := by
  rw [pentagonal_ediv_two_eq_natCast]; exact_mod_cast Iff.rfl

private theorem coeff_pentagonalSeries_mul (g : ℤ⟦X⟧) (n : ℕ) :
    (PowerSeries.pentagonalSeries ℤ * g).coeff n =
      ∑ r ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
          (fun r ↦ r * (3 * r - 1) / 2 ≤ (n : ℤ)),
        (r.negOnePow : ℤ) * g.coeff (n - (r * (3 * r - 1) / 2).toNat) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; symm
  refine Finset.sum_of_injOn pentagonal pentagonal_injective.injOn ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    have := (pentagonal_ediv_two_le_iff r n).mp hr.2; omega
  · intro k hk hnot; simp only [Finset.mem_range] at hk
    by_cases hm : k ∈ Set.range pentagonal
    · obtain ⟨r, rfl⟩ := hm
      have hrle : r * (3 * r - 1) / 2 ≤ (n : ℤ) := (pentagonal_ediv_two_le_iff r n).mpr (by omega)
      exact absurd ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le (by omega)), hrle⟩), rfl⟩ hnot
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm, zero_mul]
  · intro r _
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id, pentagonal_ediv_two_toNat]

/-- Finite-interval bilateral pentagonal recurrence expressing $\overline{\mathrm{SOME}}(n)$ in
terms of $\mathrm{SOME}$, $\mathrm{DSOME}$, and nonzero integer indices $r \in [-n, n] \setminus
\{0\}$. -/
theorem overpartitionSome_eq_some_add_dsome_add_sum_Icc (n : ℕ) :
    overpartitionSome n =
      some n + dsome n +
        (∑ r ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
            (fun r ↦ r ≠ 0 ∧ r * (3 * r - 1) / 2 ≤ (n : ℤ)),
          -((r.negOnePow : ℤ)) * overpartitionSome (n - (r * (3 * r - 1) / 2).toNat)) +
        (∑ r ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
            (fun r ↦ r ≠ 0 ∧ r * (3 * r - 1) ≤ (n : ℤ)),
          (r.negOnePow : ℤ) * some (n - (r * (3 * r - 1)).toNat)) := by
  have hc := congrArg (PowerSeries.coeff n) pentagonalSeries_mul_overpartitionSomeSeries
  rw [map_add, coeff_pentagonalSeries_mul, coeff_expand_two_pentagonalSeries_mul,
    coeff_dsomeSeries] at hc
  simp only [coeff_overpartitionSomeSeries, coeff_someSeries] at hc
  set S₁ := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun r ↦ r * (3 * r - 1) / 2 ≤ (n : ℤ))
  set S₂ := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun r ↦ r * (3 * r - 1) ≤ (n : ℤ))
  rw [← Finset.add_sum_erase S₁ _ (by simp [S₁] : (0 : ℤ) ∈ S₁),
    ← Finset.add_sum_erase S₂ _ (by simp [S₂] : (0 : ℤ) ∈ S₂)] at hc
  simp only [Int.negOnePow_zero, Units.val_one, one_mul, zero_mul, Int.zero_ediv, Int.toNat_zero,
    Nat.sub_zero] at hc
  have her₁ : S₁.erase 0 =
      (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun r ↦ r ≠ 0 ∧ r * (3 * r - 1) / 2 ≤ (n : ℤ)) := by
    ext r; simp only [S₁, Finset.mem_erase, ne_eq, Finset.mem_filter]; tauto
  have her₂ : S₂.erase 0 =
      (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun r ↦ r ≠ 0 ∧ r * (3 * r - 1) ≤ (n : ℤ)) := by
    ext r; simp only [S₂, Finset.mem_erase, ne_eq, Finset.mem_filter]; tauto
  rw [her₁, her₂] at hc
  have hneg :
      (∑ r ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
          (fun r ↦ r ≠ 0 ∧ r * (3 * r - 1) / 2 ≤ (n : ℤ)),
        -((r.negOnePow : ℤ)) * overpartitionSome (n - (r * (3 * r - 1) / 2).toNat)) =
      -(∑ r ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
          (fun r ↦ r ≠ 0 ∧ r * (3 * r - 1) / 2 ≤ (n : ℤ)),
        (r.negOnePow : ℤ) * overpartitionSome (n - (r * (3 * r - 1) / 2).toNat)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg]; linarith

/-- Bilateral `finsum` pentagonal recurrence expressing $\overline{\mathrm{SOME}}(n)$ in terms of
$\mathrm{SOME}(n)$, $\mathrm{DSOME}(n)$, and sums over all nonzero integers $r \in \mathbb{Z}
\setminus \{0\}$. -/
theorem overpartitionSome_eq_some_add_dsome_add_finsum (n : ℕ) :
    overpartitionSome n =
      some n + dsome n +
        (∑ᶠ r : ℤ,
          if r ≠ 0 ∧ r * (3 * r - 1) / 2 ≤ (n : ℤ) then
            -((r.negOnePow : ℤ)) * overpartitionSome (n - (r * (3 * r - 1) / 2).toNat)
          else 0) +
        (∑ᶠ r : ℤ,
          if r ≠ 0 ∧ r * (3 * r - 1) ≤ (n : ℤ) then
            (r.negOnePow : ℤ) * some (n - (r * (3 * r - 1)).toNat)
          else 0) := by
  rw [overpartitionSome_eq_some_add_dsome_add_sum_Icc n]
  have hf1 :
      (∑ᶠ r : ℤ,
        if r ≠ 0 ∧ r * (3 * r - 1) / 2 ≤ (n : ℤ) then
          -((r.negOnePow : ℤ)) * overpartitionSome (n - (r * (3 * r - 1) / 2).toNat)
        else 0) =
      ∑ r ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
          (fun r ↦ r ≠ 0 ∧ r * (3 * r - 1) / 2 ≤ (n : ℤ)),
        -((r.negOnePow : ℤ)) * overpartitionSome (n - (r * (3 * r - 1) / 2).toNat) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-(n : ℤ)) (n : ℤ)), Finset.sum_filter]
    intro r hr; rw [Function.mem_support] at hr
    by_cases hcond : r ≠ 0 ∧ r * (3 * r - 1) / 2 ≤ (n : ℤ)
    · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        (neg_le_and_le_of_pentagonal_le ((pentagonal_ediv_two_le_iff r n).mp hcond.2)))
    · exact absurd (ite_eq_right hcond) hr
  have hf2 :
      (∑ᶠ r : ℤ,
        if r ≠ 0 ∧ r * (3 * r - 1) ≤ (n : ℤ) then
          (r.negOnePow : ℤ) * some (n - (r * (3 * r - 1)).toNat)
        else 0) =
      ∑ r ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun r ↦ r ≠ 0 ∧ r * (3 * r - 1) ≤ (n : ℤ)),
        (r.negOnePow : ℤ) * some (n - (r * (3 * r - 1)).toNat) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-(n : ℤ)) (n : ℤ)), Finset.sum_filter]
    intro r hr; rw [Function.mem_support] at hr
    by_cases hcond : r ≠ 0 ∧ r * (3 * r - 1) ≤ (n : ℤ)
    · exact Finset.mem_coe.mpr (mem_Icc_of_doubled_pentagonal_le hcond.2)
    · exact absurd (ite_eq_right hcond) hr
  rw [hf1, hf2]

private theorem card_partition_small_aux :
    Fintype.card (Nat.Partition 1) = 1 ∧
      Fintype.card (Nat.Partition 2) = 2 ∧
      Fintype.card (Nat.Partition 3) = 3 := by
  have heq : ∀ m : ℕ, Fintype.card (Nat.Partition m) =
      Combinatorics.weightedPartitionCompute (fun _ ↦ 1) m := fun m ↦ by
    rw [Combinatorics.weightedPartitionCompute_eq]
    have hc := congrArg (PowerSeries.coeff m) (PowerSeries.weightedPartitionSeries_const_one ℤ)
    rw [PowerSeries.coeff_weightedPartitionSeries, Nat.Partition.coeff_partitionSeries] at hc
    exact Nat.cast_injective hc.symm
  rw [heq 1, heq 2, heq 3]; decide

private theorem some_three_aux : some 3 = 5 := by
  have h := some_add_four_mul_sum_partition_mul_sigma 3
  rw [show (3 : ℕ) / 2 = 1 by decide, Finset.Icc_self, Finset.sum_singleton,
    show 3 - 2 * 1 = 1 by decide, card_partition_small_aux.1, card_partition_small_aux.2.2,
    ArithmeticFunction.sigma_one_apply] at h
  norm_num [Nat.divisors_one] at h; linarith

private theorem dsome_three_aux : dsome 3 = 2 := by
  have h := dsome_eq_sum_Icc_some_sub_two_mul_sum 3
  simp only [Nat.cast_ofNat] at h
  have hS1 : (Finset.Icc (-(3 : ℤ)) (3 : ℤ)).filter (fun j ↦ j * (3 * j - 1) ≤ (3 : ℤ)) =
      {0, 1} := by decide
  have hS2 : (Finset.range (3 + 1)).filter
      (fun j ↦ j * (j + 1) / 2 ≤ 3 ∧ 3 % 2 = (j * (j + 1) / 2) % 2) = {1, 2} := by decide
  rw [hS1, hS2, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at h
  norm_num [some_three_aux, some_one, some_zero] at h; exact h

private theorem sumOfSquaresCount_two_one_aux : sumOfSquaresCount 2 1 = 4 := by
  have h := sumOfSquaresCount_two_of_pos (n := 1) le_rfl
  norm_num [Nat.divisors_one, Finset.filter_singleton, odd_one] at h
  exact_mod_cast h

private theorem overpartitionSome_two_aux : overpartitionSome 2 = 0 := by
  have h := overpartitionSome_add_sum_sumOfSquaresCount_two 2
  have hnsq : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩; have : k ≤ 2 := by nlinarith
    interval_cases k <;> omega
  rw [show (2 : ℕ) / 2 = 1 by decide, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, overpartitionSome_zero, mul_zero, add_zero, ite_eq_right hnsq] at h
  exact h

private theorem overpartitionSome_three_aux : overpartitionSome 3 = 8 := by
  have h := overpartitionSome_add_sum_sumOfSquaresCount_two 3
  have hnsq : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨k, hk⟩; have : k ≤ 2 := by nlinarith
    interval_cases k <;> omega
  rw [show (3 : ℕ) / 2 = 1 by decide, Finset.Icc_self, Finset.sum_singleton,
    show 3 - 2 * 1 = 1 by decide, sumOfSquaresCount_two_one_aux, overpartitionSome_one,
    ite_eq_right hnsq] at h
  norm_num at h; linarith

/-- Counterexample at $n = 3$ showing that restricting the Euler pentagonal sums to positive
integers $r \ge 1$ (omitting $r = -1$) gives $6$ instead of $\overline{\mathrm{SOME}}(3) = 8$. -/
theorem overpartitionSome_three_ne_pos_pentagonal_sum :
    1 ≤ (3 : ℕ) ∧
      overpartitionSome 3 ≠
        some 3 + dsome 3 +
          (∑ᶠ r : ℕ,
            if 1 ≤ r ∧ r * (3 * r - 1) / 2 ≤ 3 then
              (-1 : ℤ) ^ (r + 1) * overpartitionSome (3 - r * (3 * r - 1) / 2)
            else 0) +
          (∑ᶠ r : ℕ,
            if 1 ≤ r ∧ r * (3 * r - 1) ≤ 3 then
              (-1 : ℤ) ^ r * some (3 - r * (3 * r - 1))
            else 0) := by
  refine ⟨by decide, ?_⟩
  have hf1 :
      (∑ᶠ r : ℕ,
        if 1 ≤ r ∧ r * (3 * r - 1) / 2 ≤ 3 then
          (-1 : ℤ) ^ (r + 1) * overpartitionSome (3 - r * (3 * r - 1) / 2)
        else 0) = 0 := by
    rw [finsum_eq_sum_of_support_subset _ (s := {1})]
    · rw [Finset.sum_singleton, ite_eq_left (by decide)]
      norm_num [overpartitionSome_two_aux]
    · intro r hr; rw [Function.mem_support] at hr
      by_cases hc : 1 ≤ r ∧ r * (3 * r - 1) / 2 ≤ 3
      · have hr_lt2 : r < 2 := by
          by_contra! hge2; have : 5 ≤ 3 * r - 1 := by omega
          have : 10 ≤ r * (3 * r - 1) := by nlinarith
          omega
        exact Finset.mem_coe.mpr (Finset.mem_singleton.mpr (by omega))
      · exact absurd (ite_eq_right hc) hr
  have hf2 :
      (∑ᶠ r : ℕ,
        if 1 ≤ r ∧ r * (3 * r - 1) ≤ 3 then
          (-1 : ℤ) ^ r * some (3 - r * (3 * r - 1))
        else 0) = -1 := by
    rw [finsum_eq_sum_of_support_subset _ (s := {1})]
    · rw [Finset.sum_singleton, ite_eq_left (by decide)]; norm_num [some_one]
    · intro r hr; rw [Function.mem_support] at hr
      by_cases hc : 1 ≤ r ∧ r * (3 * r - 1) ≤ 3
      · have hr_lt2 : r < 2 := by
          by_contra! hge2; have : 5 ≤ 3 * r - 1 := by omega
          nlinarith
        exact Finset.mem_coe.mpr (Finset.mem_singleton.mpr (by omega))
      · exact absurd (ite_eq_right hc) hr
  rw [overpartitionSome_three_aux, some_three_aux, dsome_three_aux, hf1, hf2]
  decide

end Papers.arxiv_2606_31264
