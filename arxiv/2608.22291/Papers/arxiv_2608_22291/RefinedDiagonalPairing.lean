module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Papers.arxiv_2608_22291.DiagonalPathExcursions
public import Papers.arxiv_2608_22291.RankParity

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Refined Diagonal Pairing, Missing-Part Enumeration, and Block Distribution

Formalizes the refined diagonal-block moment generating function, missing-part combinatorial
interpretation, and bivariate diagonal-block distribution generating functions from Section
"Diagonal pairings" of `main.tex` under standard Lean axioms:

1. **Refined diagonal pairing theorem (`thm:refined-diagonal-pairing`)**:
   - `blockMomentCount` and `blockMomentGF`, recording `∑_{λ ⊢ n, λ ∈ P^+} \binom{κ(λ)}{m}` and its
     generating series in `R⟦X⟧`.
   - `refined_diagonal_pairing_coeff_int` and `refined_diagonal_pairing_coeff`
     (`eq:block-moment-coeff`), expressing the `m`-th binomial moment as
     `p(n - 2m^2) - p(n - 2(m + 1)^2)` with zero-extension for negative arguments.
   - `refined_diagonal_pairing_gf`, `refined_diagonal_pairing_mul_pentagonal`, and
     `refined_diagonal_pairing_eq_mul_inv_pentagonal` (`eq:block-moment-gf`).
2. **Missing-part interpretation (`cor:blocks-missing-part`)**:
   - `card_filter_notMem_parts`, `blockMomentCount_eq_card_notMem_parts_of_le`, and
     `blockMomentCount_eq_card_notMem_parts` equating `blockMomentCount n m` with partitions of
     `n - 2m^2` having no part equal to `4m + 2`.
   - Specializations at `m = 0` (`card_inPPlus_eq_sub`, `card_inPPlus_eq_card_two_notMem_parts` —
     classical Andrews–Bressoud) and `m = 1` (`sum_inPPlus_kappa_eq_sub`,
     `sum_inPPlus_kappa_eq_card_six_notMem_parts`).
3. **Bivariate block-distribution series (`cor:block-distribution`) and extreme cases**:
   - `inPPlusBlockBivariateGF` and `allPartitionsBlockBivariateGF`, related via Boolean classes by
     `allPartitionsBlockBivariateGF R z = inPPlusBlockBivariateGF R (2 * z)`.
   - Coefficientwise finite-cutoff identities over any `[CommRing R]` and full `tsum` identities in
     `PowerSeries.WithPiTopology` over `[CommRing R] [TopologicalSpace R] [T2Space R]`
     (`eq:block-distribution-positive`, `eq:block-distribution-all`), in both pentagonal-reciprocal
     and `partitionSeries` forms, with `1`-indexed (`m : ℕ+`) and `0`-indexed series.
   - Extreme specializations `allPartitionsBlockBivariateGF_zero = selfConjugateSeries R` and
     `allPartitionsBlockBivariateGF_one = Nat.Partition.partitionSeries R`, plus concrete
     verifications on `n = 8` (`blockMomentCount 8 2 = 1`).

## Main declarations

- `blockMomentCount`, `blockMomentGF`, `refined_diagonal_pairing_coeff_int`,
  `refined_diagonal_pairing_coeff`, `refined_diagonal_pairing_gf`,
  `refined_diagonal_pairing_mul_pentagonal`, `refined_diagonal_pairing_eq_mul_inv_pentagonal`.
- `card_filter_notMem_parts`, `blockMomentCount_eq_card_notMem_parts_of_le`,
  `blockMomentCount_eq_card_notMem_parts`, `card_inPPlus_eq_sub`,
  `card_inPPlus_eq_card_two_notMem_parts`, `sum_inPPlus_kappa_eq_sub`,
  `sum_inPPlus_kappa_eq_card_six_notMem_parts`.
- `inPPlusBlockBivariateGF`, `allPartitionsBlockBivariateGF`,
  `allPartitionsBlockBivariateGF_eq_inPPlus`, `coeff_inPPlusBlockBivariateGF_mul_pentagonal`,
  `coeff_allPartitionsBlockBivariateGF_mul_pentagonal`,
  `inPPlusBlockBivariateGF_mul_pentagonal`, `inPPlusBlockBivariateGF_mul_pentagonal_pnat`,
  `inPPlusBlockBivariateGF_eq_tsum`, `inPPlusBlockBivariateGF_eq_tsum_pnat`,
  `allPartitionsBlockBivariateGF_mul_pentagonal`,
  `allPartitionsBlockBivariateGF_mul_pentagonal_pnat`,
  `allPartitionsBlockBivariateGF_eq_tsum`, `allPartitionsBlockBivariateGF_eq_tsum_pnat`.
- `allPartitionsBlockBivariateGF_zero`, `allPartitionsBlockBivariateGF_one`,
  `inPPlusBlockBivariateGF_zero`, `inPPlusBlockBivariateGF_two`, `blockMomentCount_eight_two`.

## Source correspondence

Formalizes `thm:refined-diagonal-pairing` (`eq:block-moment-gf`, `eq:block-moment-coeff`),
`cor:blocks-missing-part`, `cor:block-distribution` (`eq:block-distribution-positive`,
`eq:block-distribution-all`), and the `m = 0, 1` and `z = 0, 1` specializations in Section
"Diagonal pairings" of `main.tex` (lines 858–995).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2608_22291

/-! ### Theorem `thm:refined-diagonal-pairing`: Binomial Moments of Diagonal Blocks -/

/-- The `m`-th binomial moment of the diagonal-block count `kappa` over `InPPlus` partitions of
`n`: `∑_{p ⊢ n, p ∈ P^+} \binom{κ(p)}{m}`. -/
@[expose] def blockMomentCount (n m : ℕ) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, (kappa p).choose m

/-- Definitional unfolding of `blockMomentCount`. -/
theorem blockMomentCount_def (n m : ℕ) :
    blockMomentCount n m =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, (kappa p).choose m := rfl

private theorem inPPlus_default_zero : InPPlus (default : Nat.Partition 0) := by
  obtain ⟨q, ⟨_, hq⟩, _⟩ := existsUnique_inPPlus_booleanClass (default : Nat.Partition 0)
  rwa [Subsingleton.elim q default] at hq

/-- At `n = 0`, `blockMomentCount 0 m` equals `1` if `m = 0` and `0` otherwise. -/
@[simp]
theorem blockMomentCount_zero_left (m : ℕ) :
    blockMomentCount 0 m = if m = 0 then 1 else 0 := by
  have huniv : (Finset.univ : Finset (Nat.Partition 0)) = {default} := by
    ext p; simp [Subsingleton.elim p default]
  have hk0 : kappa (default : Nat.Partition 0) = 0 :=
    kappa_eq_zero_iff_isSelfConjugate.mpr (Subsingleton.elim _ _)
  rw [blockMomentCount_def, huniv, Finset.filter_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd inPPlus_default_zero h), Finset.sum_singleton, hk0]
  cases m <;> simp

/-- Generating series `∑_{n ≥ 0} blockMomentCount n m * X^n ∈ R⟦X⟧` of the `m`-th diagonal-block
binomial moment over `P^+`. -/
@[expose] noncomputable def blockMomentGF (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (blockMomentCount n m : R)

/-- Definitional unfolding of `blockMomentGF`. -/
theorem blockMomentGF_def (R : Type*) [CommRing R] (m : ℕ) :
    blockMomentGF R m = PowerSeries.mk fun n ↦ (blockMomentCount n m : R) := rfl

/-- Coefficient extraction for `blockMomentGF`. -/
@[simp, grind =]
theorem coeff_blockMomentGF (R : Type*) [CommRing R] (m n : ℕ) :
    (blockMomentGF R m).coeff n = (blockMomentCount n m : R) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `blockMomentGF R m` is `1` when `m = 0` and `0` when `m ≠ 0`. -/
@[simp]
theorem constantCoeff_blockMomentGF (R : Type*) [CommRing R] (m : ℕ) :
    (blockMomentGF R m).constantCoeff = if m = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_blockMomentGF, blockMomentCount_zero_left]
  split_ifs <;> simp

/-- Ring homomorphisms commute coefficientwise with `blockMomentGF`. -/
@[simp]
theorem map_blockMomentGF {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ) :
    PowerSeries.map φ (blockMomentGF R m) = blockMomentGF S m := by
  ext n; simp

private theorem extendZero_partitionCard_sub (n k : ℕ) :
    Int.extendZero (fun r ↦ (Fintype.card (Nat.Partition r) : ℤ)) ((n : ℤ) - (k : ℤ)) =
      if k ≤ n then (Fintype.card (Nat.Partition (n - k)) : ℤ) else 0 := by
  by_cases h : k ≤ n
  · have hsub : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
    rw [hsub, Int.extendZero_natCast, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  · rw [Int.extendZero_of_neg _ (by omega), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

/-- **Refined diagonal pairing theorem, integer coefficient form (`eq:block-moment-coeff`)**:
for all `n, m ≥ 0`,
`∑_{λ ⊢ n, λ ∈ P^+} \binom{κ(λ)}{m} = p(n - 2m^2) - p(n - 2(m + 1)^2)`,
with `p(N) = 0` for `N < 0` expressed via `Int.extendZero`. -/
theorem refined_diagonal_pairing_coeff_int (n m : ℕ) :
    (blockMomentCount n m : ℤ) =
      Int.extendZero (fun k ↦ (Fintype.card (Nat.Partition k) : ℤ))
          ((n : ℤ) - 2 * (m : ℤ) ^ 2) -
        Int.extendZero (fun k ↦ (Fintype.card (Nat.Partition k) : ℤ))
          ((n : ℤ) - 2 * ((m : ℤ) + 1) ^ 2) := by
  have h1 : (n : ℤ) - 2 * (m : ℤ) ^ 2 = (n : ℤ) - ((2 * m ^ 2 : ℕ) : ℤ) := by push_cast; ring
  have h2 : (n : ℤ) - 2 * ((m : ℤ) + 1) ^ 2 = (n : ℤ) - ((2 * (m + 1) ^ 2 : ℕ) : ℤ) := by
    push_cast; ring
  rw [h1, h2, extendZero_partitionCard_sub, extendZero_partitionCard_sub, blockMomentCount_def,
    Nat.cast_sum, sum_inPPlus_choose_kappa_eq_sub_int]

/-- **Refined diagonal pairing theorem, natural-number conditional form (`eq:block-moment-coeff`)**.
-/
theorem refined_diagonal_pairing_coeff (n m : ℕ) :
    blockMomentCount n m =
      (if 2 * m ^ 2 ≤ n then Fintype.card (Nat.Partition (n - 2 * m ^ 2)) else 0) -
        (if 2 * (m + 1) ^ 2 ≤ n then Fintype.card (Nat.Partition (n - 2 * (m + 1) ^ 2)) else 0) :=
  sum_inPPlus_choose_kappa_eq_sub n m

/-- **Refined diagonal pairing theorem, generating-series form (`eq:block-moment-gf`)**:
`∑_{λ ∈ P^+} \binom{κ(λ)}{m} X^{|λ|} = (X^{2m^2} - X^{2(m + 1)^2}) * partitionSeries R`. -/
theorem refined_diagonal_pairing_gf (R : Type*) [CommRing R] (m : ℕ) :
    blockMomentGF R m =
      ((PowerSeries.X : R⟦X⟧) ^ (2 * m ^ 2) - (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2)) *
        Nat.Partition.partitionSeries R := by
  ext n
  rw [coeff_blockMomentGF, sub_mul, map_sub, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul']
  have hz := congrArg (Int.cast : ℤ → R) (sum_inPPlus_choose_kappa_eq_sub_int n m)
  rw [← Nat.cast_sum, ← blockMomentCount_def, Int.cast_natCast, Int.cast_sub] at hz
  rw [hz]
  congr 1 <;> split_ifs <;> simp [Nat.Partition.coeff_partitionSeries]

/-- Reciprocal form of `thm:refined-diagonal-pairing` against Euler's pentagonal series
`(q; q)_∞ = pentagonalSeries R`:
`blockMomentGF R m * pentagonalSeries R = X^{2m^2} - X^{2(m + 1)^2}`. -/
theorem refined_diagonal_pairing_mul_pentagonal (R : Type*) [CommRing R] (m : ℕ) :
    blockMomentGF R m * PowerSeries.pentagonalSeries R =
      (PowerSeries.X : R⟦X⟧) ^ (2 * m ^ 2) - (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2) := by
  rw [refined_diagonal_pairing_gf, mul_assoc, Nat.Partition.partitionSeries_mul_pentagonalSeries,
    mul_one]

/-- Quotient / `Ring.inverse` form of `eq:block-moment-gf` dividing directly by the unit
`PowerSeries.pentagonalSeries R`. -/
theorem refined_diagonal_pairing_eq_mul_inv_pentagonal (R : Type*) [CommRing R] (m : ℕ) :
    blockMomentGF R m =
      ((PowerSeries.X : R⟦X⟧) ^ (2 * m ^ 2) - (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2)) *
        Ring.inverse (PowerSeries.pentagonalSeries R) := by
  have hu : IsUnit (PowerSeries.pentagonalSeries R) :=
    IsUnit.of_mul_eq_one (Nat.Partition.partitionSeries R)
      (Nat.Partition.pentagonalSeries_mul_partitionSeries R)
  have hinv : Ring.inverse (PowerSeries.pentagonalSeries R) = Nat.Partition.partitionSeries R := by
    simpa using (Ring.inverse_mul_eq_iff_eq_mul (PowerSeries.pentagonalSeries R) 1
      (Nat.Partition.partitionSeries R) hu).mpr
        (Nat.Partition.pentagonalSeries_mul_partitionSeries R).symm
  rw [hinv, refined_diagonal_pairing_gf]

/-! ### Corollary `cor:blocks-missing-part`: Partitions Missing Part `4m + 2` -/

/-- For `r ≥ 1`, the number of partitions of `N` not containing `r` as a part equals
`p(N) - p(N - r)` (with `p(N - r)` understood as `0` when `N < r`). -/
theorem card_filter_notMem_parts (N r : ℕ) (hr : 1 ≤ r) :
    #{μ : Nat.Partition N | r ∉ μ.parts} =
      Fintype.card (Nat.Partition N) -
        if r ≤ N then Fintype.card (Nat.Partition (N - r)) else 0 := by
  have hpart := Finset.card_filter_add_card_filter_not (fun μ : Nat.Partition N ↦ r ∈ μ.parts)
    (s := Finset.univ)
  rw [Finset.card_univ] at hpart
  by_cases hle : r ≤ N
  · have hmem : #{μ : Nat.Partition N | r ∈ μ.parts} = Fintype.card (Nat.Partition (N - r)) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Nat.Partition.partitionWithPartEquiv hr hle)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]; omega
  · have hmem : #{μ : Nat.Partition N | r ∈ μ.parts} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro μ _ hrm
      exact hle (Nat.Partition.le_of_mem_parts hrm)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]; omega

/-- **Missing-part interpretation (`cor:blocks-missing-part`)** when `2 * m ^ 2 ≤ n`:
the number of ways to choose `m` diagonal blocks from a partition of `n` in `P^+` equals the number
of partitions of `n - 2m^2` with no part equal to `4m + 2`. -/
theorem blockMomentCount_eq_card_notMem_parts_of_le {n m : ℕ} (h : 2 * m ^ 2 ≤ n) :
    blockMomentCount n m = #{μ : Nat.Partition (n - 2 * m ^ 2) | 4 * m + 2 ∉ μ.parts} := by
  have hstep : 2 * (m + 1) ^ 2 = 2 * m ^ 2 + (4 * m + 2) := by ring
  rw [refined_diagonal_pairing_coeff, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
    card_filter_notMem_parts (n - 2 * m ^ 2) (4 * m + 2) (by omega)]
  by_cases h2 : 2 * (m + 1) ^ 2 ≤ n
  · have hle : 4 * m + 2 ≤ n - 2 * m ^ 2 := by omega
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hle hn),
      show n - 2 * m ^ 2 - (4 * m + 2) = n - 2 * (m + 1) ^ 2 by omega]
  · have hle : ¬ (4 * m + 2 ≤ n - 2 * m ^ 2) := by omega
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp hle)]

/-- Guarded unconditional form of `cor:blocks-missing-part` valid for all `n, m : ℕ` (guarding
truncated subtraction when `n < 2 * m ^ 2`). -/
theorem blockMomentCount_eq_card_notMem_parts (n m : ℕ) :
    blockMomentCount n m =
      if 2 * m ^ 2 ≤ n then #{μ : Nat.Partition (n - 2 * m ^ 2) | 4 * m + 2 ∉ μ.parts} else 0 := by
  by_cases h : 2 * m ^ 2 ≤ n
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), blockMomentCount_eq_card_notMem_parts_of_le h]
  · have hstep : 2 * (m + 1) ^ 2 = 2 * m ^ 2 + (4 * m + 2) := by ring
    have h2 : ¬ (2 * (m + 1) ^ 2 ≤ n) := fun hle ↦ h (by omega)
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), refined_diagonal_pairing_coeff,
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]

/-- Specialization `m = 0` (`#\{\lambda \vdash n : \lambda \in \mathcal{P}^+\} = p(n) - p(n - 2)`).
-/
theorem card_inPPlus_eq_sub (n : ℕ) :
    #{p : Nat.Partition n | InPPlus p} =
      Fintype.card (Nat.Partition n) -
        if 2 ≤ n then Fintype.card (Nat.Partition (n - 2)) else 0 := by
  have h0 : blockMomentCount n 0 = #{p : Nat.Partition n | InPPlus p} := by
    simp [blockMomentCount_def]
  simpa [h0] using refined_diagonal_pairing_coeff n 0

/-- **Andrews–Bressoud specialization (`m = 0` of `cor:blocks-missing-part`)**: the number of
partitions of `n` in `P^+` equals the number of partitions of `n` with no part equal to `2`. -/
theorem card_inPPlus_eq_card_two_notMem_parts (n : ℕ) :
    #{p : Nat.Partition n | InPPlus p} = #{μ : Nat.Partition n | 2 ∉ μ.parts} := by
  have h0 : blockMomentCount n 0 = #{p : Nat.Partition n | InPPlus p} := by
    simp [blockMomentCount_def]
  simpa [h0] using blockMomentCount_eq_card_notMem_parts_of_le (n := n) (m := 0) (by simp)

/-- Specialization `m = 1`:
`∑_{λ ⊢ n, λ ∈ P^+} κ(λ) = p(n - 2) - p(n - 8)` (with zero-extension below `0`). -/
theorem sum_inPPlus_kappa_eq_sub (n : ℕ) :
    ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, kappa p =
      (if 2 ≤ n then Fintype.card (Nat.Partition (n - 2)) else 0) -
        (if 8 ≤ n then Fintype.card (Nat.Partition (n - 8)) else 0) := by
  have h1 : blockMomentCount n 1 =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, kappa p := by
    simp [blockMomentCount_def]
  simpa [h1] using refined_diagonal_pairing_coeff n 1

/-- Specialization `m = 1` of `cor:blocks-missing-part`: total diagonal blocks across `P^+`
partitions of `n` equals the number of partitions of `n - 2` with no part equal to `6` (for
`2 ≤ n`, and `0` otherwise). -/
theorem sum_inPPlus_kappa_eq_card_six_notMem_parts (n : ℕ) :
    ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, kappa p =
      if 2 ≤ n then #{μ : Nat.Partition (n - 2) | 6 ∉ μ.parts} else 0 := by
  have h1 : blockMomentCount n 1 =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, kappa p := by
    simp [blockMomentCount_def]
  simpa [h1] using blockMomentCount_eq_card_notMem_parts n 1

/-! ### Corollary `cor:block-distribution`: Bivariate Generating Series of Diagonal Blocks -/

/-- Bivariate generating series `∑_{λ ∈ P^+} t^{κ(λ)} X^{|λ|} ∈ R⟦X⟧` over `P^+`. -/
@[expose] noncomputable def inPPlusBlockBivariateGF (R : Type*) [CommRing R] (t : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus,
    t ^ kappa p

/-- Definitional unfolding of `inPPlusBlockBivariateGF`. -/
theorem inPPlusBlockBivariateGF_def (R : Type*) [CommRing R] (t : R) :
    inPPlusBlockBivariateGF R t =
      PowerSeries.mk fun n ↦ ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus,
        t ^ kappa p := rfl

/-- Coefficient extraction for `inPPlusBlockBivariateGF`. -/
@[simp, grind =]
theorem coeff_inPPlusBlockBivariateGF (R : Type*) [CommRing R] (t : R) (n : ℕ) :
    (inPPlusBlockBivariateGF R t).coeff n =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, t ^ kappa p :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `inPPlusBlockBivariateGF R t` is `1`. -/
@[simp]
theorem constantCoeff_inPPlusBlockBivariateGF (R : Type*) [CommRing R] (t : R) :
    (inPPlusBlockBivariateGF R t).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_inPPlusBlockBivariateGF]
  have huniv : (Finset.univ : Finset (Nat.Partition 0)) = {default} := by
    ext p; simp [Subsingleton.elim p default]
  have hk0 : kappa (default : Nat.Partition 0) = 0 :=
    kappa_eq_zero_iff_isSelfConjugate.mpr (Subsingleton.elim _ _)
  rw [huniv, Finset.filter_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd inPPlus_default_zero h),
    Finset.sum_singleton, hk0, pow_zero]

/-- Ring homomorphisms commute with `inPPlusBlockBivariateGF`. -/
@[simp]
theorem map_inPPlusBlockBivariateGF {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : R) :
    PowerSeries.map φ (inPPlusBlockBivariateGF R t) = inPPlusBlockBivariateGF S (φ t) := by
  ext n; simp

/-- Bivariate generating series `∑_{λ} z^{κ(λ)} X^{|λ|} ∈ R⟦X⟧` over all integer partitions. -/
@[expose] noncomputable def allPartitionsBlockBivariateGF (R : Type*) [CommRing R] (z : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p : Nat.Partition n, z ^ kappa p

/-- Definitional unfolding of `allPartitionsBlockBivariateGF`. -/
theorem allPartitionsBlockBivariateGF_def (R : Type*) [CommRing R] (z : R) :
    allPartitionsBlockBivariateGF R z =
      PowerSeries.mk fun n ↦ ∑ p : Nat.Partition n, z ^ kappa p := rfl

/-- Coefficient extraction for `allPartitionsBlockBivariateGF`. -/
@[simp, grind =]
theorem coeff_allPartitionsBlockBivariateGF (R : Type*) [CommRing R] (z : R) (n : ℕ) :
    (allPartitionsBlockBivariateGF R z).coeff n = ∑ p : Nat.Partition n, z ^ kappa p :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `allPartitionsBlockBivariateGF R z` is `1`. -/
@[simp]
theorem constantCoeff_allPartitionsBlockBivariateGF (R : Type*) [CommRing R] (z : R) :
    (allPartitionsBlockBivariateGF R z).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_allPartitionsBlockBivariateGF]
  have huniv : (Finset.univ : Finset (Nat.Partition 0)) = {default} := by
    ext p; simp [Subsingleton.elim p default]
  have hk0 : kappa (default : Nat.Partition 0) = 0 :=
    kappa_eq_zero_iff_isSelfConjugate.mpr (Subsingleton.elim _ _)
  rw [huniv, Finset.sum_singleton, hk0, pow_zero]

/-- Ring homomorphisms commute with `allPartitionsBlockBivariateGF`. -/
@[simp]
theorem map_allPartitionsBlockBivariateGF {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (z : R) :
    PowerSeries.map φ (allPartitionsBlockBivariateGF R z) =
      allPartitionsBlockBivariateGF S (φ z) := by
  ext n; simp

/-- Summing `z^{κ(q)}` over all partitions of `n` equals summing `(2z)^{κ(p)}` over `p ∈ P^+`,
since each Boolean class indexed by `p ∈ P^+` has `2^{κ(p)}` elements sharing the same `κ`. -/
theorem sum_all_pow_kappa_eq_sum_inPPlus {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (∑ q : Nat.Partition n, z ^ kappa q) =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, (2 * z) ^ kappa p := by
  calc (∑ q : Nat.Partition n, z ^ kappa q)
      = ∑ q ∈ (booleanClasses n).biUnion id, z ^ kappa q := by rw [biUnion_booleanClasses]
    _ = ∑ C ∈ booleanClasses n, ∑ q ∈ C, z ^ kappa q :=
        Finset.sum_biUnion fun C₁ hC₁ C₂ hC₂ hne ↦ pairwiseDisjoint_booleanClasses n hC₁ hC₂ hne
    _ = ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus,
          ∑ q ∈ booleanClass p, z ^ kappa q := by
        refine (Finset.sum_bij (fun p _ ↦ booleanClass p) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
        · intro p _; exact mem_booleanClasses_iff.mpr ⟨p, rfl⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨q, _, huniq⟩ := existsUnique_inPPlus_booleanClass p₁
          have h1 := huniq p₁ ⟨mem_booleanClass_self p₁, (Finset.mem_filter.mp hp₁).2⟩
          have h2 := huniq p₂ ⟨heq ▸ mem_booleanClass_self p₂, (Finset.mem_filter.mp hp₂).2⟩
          exact h1.trans h2.symm
        · intro C hC; obtain ⟨q, rfl⟩ := mem_booleanClasses_iff.mp hC
          obtain ⟨p, ⟨hp_mem, hp_plus⟩, _⟩ := existsUnique_inPPlus_booleanClass q
          refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_plus⟩, ?_⟩
          exact booleanClass_eq_iff.mpr
            ((equivalence_booleanRel n).symm (mem_booleanClass_iff.mp hp_mem))
    _ = ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, (2 * z) ^ kappa p := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hconst : ∀ q ∈ booleanClass p, z ^ kappa q = z ^ kappa p := fun q hq ↦ by
          rw [kappa_eq_of_mem_booleanClass hq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_booleanClass, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, mul_pow]

/-- Boolean-class substitution identity `∑_λ z^{κ(λ)} X^{|λ|} = ∑_{μ ∈ P^+} (2z)^{κ(μ)} X^{|μ|}`.
-/
theorem allPartitionsBlockBivariateGF_eq_inPPlus (R : Type*) [CommRing R] (z : R) :
    allPartitionsBlockBivariateGF R z = inPPlusBlockBivariateGF R (2 * z) := by
  ext n; simp [sum_all_pow_kappa_eq_sum_inPPlus]

private theorem kappa_le_size_of_inPPlus {n : ℕ} {p : Nat.Partition n} (hp : InPPlus p) :
    kappa p ≤ n := by
  rw [kappa_eq_card_excursionEnds hp]
  set μ := YoungDiagram.ofPartition p
  have hsub : excursionEnds μ.frobeniusTop μ.frobeniusBot ⊆ μ.frobeniusBot :=
    fun j hj ↦ (mem_sdiff_of_mem_excursionEnds hj).1
  have h1 : (excursionEnds μ.frobeniusTop μ.frobeniusBot).card ≤ μ.durfee :=
    (Finset.card_le_card hsub).trans_eq (YoungDiagram.card_frobeniusBot μ)
  have h2 : μ.durfee ≤ μ.card := by
    have h := μ.card_eq_durfee_add_sum_top_bot
    omega
  exact h1.trans (h2.trans_eq (YoungDiagram.card_ofPartition p))

private theorem pow_eq_sum_choose_sub_one {R : Type*} [CommRing R] (t : R) :
    ∀ k : ℕ, t ^ k = ∑ m ∈ Finset.range (k + 1), ((k.choose m : ℕ) : R) * (t - 1) ^ m
  | 0 => by simp
  | k + 1 => by
    have h := add_pow (t - 1) (1 : R) (k + 1)
    rw [show t - 1 + 1 = t by ring] at h
    rw [h]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]

private theorem coeff_inPPlusBlockBivariateGF_eq_sum_moments (R : Type*) [CommRing R] (t : R)
    (n : ℕ) :
    (inPPlusBlockBivariateGF R t).coeff n =
      ∑ m ∈ Finset.range (n + 1), (blockMomentCount n m : R) * (t - 1) ^ m := by
  rw [coeff_inPPlusBlockBivariateGF]
  have hexp : ∀ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus,
      t ^ kappa p = ∑ m ∈ Finset.range (n + 1), ((kappa p).choose m : R) * (t - 1) ^ m := by
    intro p hp
    rw [pow_eq_sum_choose_sub_one t (kappa p)]
    have hsub : Finset.range (kappa p + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_succ (kappa_le_size_of_inPPlus (Finset.mem_filter.mp hp).2))
    refine Finset.sum_subset hsub fun m _ hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, zero_mul]
  calc ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, t ^ kappa p
      = ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus,
          ∑ m ∈ Finset.range (n + 1), ((kappa p).choose m : R) * (t - 1) ^ m :=
        Finset.sum_congr rfl hexp
    _ = ∑ m ∈ Finset.range (n + 1),
          (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus,
            ((kappa p).choose m : R)) * (t - 1) ^ m := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ m ∈ Finset.range (n + 1), (blockMomentCount n m : R) * (t - 1) ^ m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [blockMomentCount_def, Nat.cast_sum]

private theorem sum_telescope_moment_poly (R : Type*) [CommRing R] (t : R) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        PowerSeries.C ((t - 1) ^ m) *
          ((PowerSeries.X : R⟦X⟧) ^ (2 * m ^ 2) - (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2)) =
      1 + PowerSeries.C (t - 2) *
          (∑ m ∈ Finset.range N,
            PowerSeries.C ((t - 1) ^ m) * (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2)) -
        PowerSeries.C ((t - 1) ^ N) * (PowerSeries.X : R⟦X⟧) ^ (2 * (N + 1) ^ 2) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty]
    have h0 : 2 * 0 ^ 2 = 0 := by norm_num
    rw [h0, pow_zero, pow_zero, map_one, mul_zero, add_zero]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, mul_add]
    have hcoef : PowerSeries.C (t - 2) * PowerSeries.C ((t - 1) ^ N) +
        PowerSeries.C ((t - 1) ^ N) - PowerSeries.C ((t - 1) ^ (N + 1)) = 0 := by
      rw [← map_mul, ← map_add, ← map_sub,
        show (t - 2) * (t - 1) ^ N + (t - 1) ^ N - (t - 1) ^ (N + 1) = 0 by ring, map_zero]
    set S := ∑ m ∈ Finset.range N,
      PowerSeries.C ((t - 1) ^ m) * (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2)
    set X1 := (PowerSeries.X : R⟦X⟧) ^ (2 * (N + 1) ^ 2)
    set X2 := (PowerSeries.X : R⟦X⟧) ^ (2 * (N + 1 + 1) ^ 2)
    calc 1 + PowerSeries.C (t - 2) * S - PowerSeries.C ((t - 1) ^ N) * X1 +
            PowerSeries.C ((t - 1) ^ (N + 1)) * (X1 - X2)
        = 1 + (PowerSeries.C (t - 2) * S +
            PowerSeries.C (t - 2) * (PowerSeries.C ((t - 1) ^ N) * X1)) -
            PowerSeries.C ((t - 1) ^ (N + 1)) * X2 -
            (PowerSeries.C (t - 2) * PowerSeries.C ((t - 1) ^ N) +
              PowerSeries.C ((t - 1) ^ N) - PowerSeries.C ((t - 1) ^ (N + 1))) * X1 := by ring
      _ = 1 + (PowerSeries.C (t - 2) * S +
            PowerSeries.C (t - 2) * (PowerSeries.C ((t - 1) ^ N) * X1)) -
            PowerSeries.C ((t - 1) ^ (N + 1)) * X2 := by rw [hcoef, zero_mul, sub_zero]

private noncomputable def blockTailSeries (R : Type*) [CommRing R] (u : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ m ∈ Finset.range n, if 2 * (m + 1) ^ 2 = n then u ^ m else 0

private theorem coeff_blockTailSeries (R : Type*) [CommRing R] (u : R) (n : ℕ) :
    (blockTailSeries R u).coeff n =
      (∑ m ∈ Finset.range n,
        PowerSeries.C (u ^ m) * (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2)).coeff n := by
  rw [blockTailSeries, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h : 2 * (m + 1) ^ 2 = n
  · simp [h]
  · have h' : n ≠ 2 * (m + 1) ^ 2 := Ne.symm h
    simp [h, h']

private theorem hasSum_blockTailSeries (R : Type*) [CommRing R] [TopologicalSpace R] (u : R) :
    HasSum (fun m : ℕ ↦ PowerSeries.C u ^ m * (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2))
      (blockTailSeries R u) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hvan : ∀ m ∉ Finset.range n,
      (PowerSeries.C u ^ m * (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2)).coeff n = 0 := by
    intro m hm
    rw [Finset.mem_range, not_lt] at hm
    have hgt : n < 2 * (m + 1) ^ 2 := by nlinarith
    rw [← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  rw [coeff_blockTailSeries, map_sum]
  simpa only [map_pow] using hasSum_sum_of_ne_finset_zero hvan

private theorem hasSum_blockTailSeries_pnat (R : Type*) [CommRing R] [TopologicalSpace R] (u : R) :
    HasSum (fun m : ℕ+ ↦
        PowerSeries.C u ^ ((m : ℕ) - 1) * (PowerSeries.X : R⟦X⟧) ^ (2 * (m : ℕ) ^ 2))
      (blockTailSeries R u) := by
  let e : ℕ+ ≃ ℕ :=
    { toFun := fun m ↦ (m : ℕ) - 1
      invFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      left_inv := fun m ↦ Subtype.ext (Nat.sub_add_cancel m.2)
      right_inv := fun k ↦ rfl }
  have hcomp :
      (fun m : ℕ+ ↦
        PowerSeries.C u ^ ((m : ℕ) - 1) * (PowerSeries.X : R⟦X⟧) ^ (2 * (m : ℕ) ^ 2)) =
        (fun k : ℕ ↦ PowerSeries.C u ^ k * (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1) ^ 2)) ∘ e := by
    funext m
    have hm : (m : ℕ) - 1 + 1 = (m : ℕ) := Nat.sub_add_cancel m.2
    change PowerSeries.C u ^ ((m : ℕ) - 1) * (PowerSeries.X : R⟦X⟧) ^ (2 * (m : ℕ) ^ 2) =
      PowerSeries.C u ^ ((m : ℕ) - 1) * (PowerSeries.X : R⟦X⟧) ^ (2 * ((m : ℕ) - 1 + 1) ^ 2)
    rw [hm]
  rw [hcomp]
  exact e.hasSum_iff.mpr (hasSum_blockTailSeries R u)

private theorem inPPlusBlockBivariateGF_mul_pentagonal_eq_aux (R : Type*) [CommRing R] (t : R) :
    inPPlusBlockBivariateGF R t * PowerSeries.pentagonalSeries R =
      1 + PowerSeries.C (t - 2) * blockTailSeries R (t - 1) := by
  ext n
  have hmul :
      (inPPlusBlockBivariateGF R t * PowerSeries.pentagonalSeries R).coeff n =
        ((∑ m ∈ Finset.range (n + 1),
            PowerSeries.C ((t - 1) ^ m) * blockMomentGF R m) *
          PowerSeries.pentagonalSeries R).coeff n := by
    simp only [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    congr 1
    rw [coeff_inPPlusBlockBivariateGF_eq_sum_moments, map_sum]
    have hsub : Finset.range (ij.1 + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PowerSeries.coeff_C_mul, coeff_blockMomentGF, mul_comm]
    · intro m _ hm
      rw [Finset.mem_range, not_lt] at hm
      rw [PowerSeries.coeff_C_mul, coeff_blockMomentGF, refined_diagonal_pairing_coeff]
      have h1 : ¬ (2 * m ^ 2 ≤ ij.1) := by nlinarith
      have h2 : ¬ (2 * (m + 1) ^ 2 ≤ ij.1) := by nlinarith
      simp [h1, h2]
  rw [hmul, Finset.sum_mul]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      PowerSeries.C ((t - 1) ^ m) * blockMomentGF R m * PowerSeries.pentagonalSeries R =
        PowerSeries.C ((t - 1) ^ m) *
          ((PowerSeries.X : R⟦X⟧) ^ (2 * m ^ 2) - (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2)) := by
    intro m _
    rw [mul_assoc, refined_diagonal_pairing_mul_pentagonal]
  rw [Finset.sum_congr rfl hterm, sum_telescope_moment_poly, map_sub]
  have htop : (PowerSeries.C ((t - 1) ^ n) *
      (PowerSeries.X : R⟦X⟧) ^ (2 * (n + 1) ^ 2)).coeff n = 0 := by
    have hgt : n < 2 * (n + 1) ^ 2 := by nlinarith
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  rw [htop, sub_zero, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_blockTailSeries]

/-- Coefficientwise finite-cutoff form of `eq:block-distribution-positive` over any commutative ring
`R` (requiring no topology on `R`). -/
theorem coeff_inPPlusBlockBivariateGF_mul_pentagonal (R : Type*) [CommRing R] (t : R) (n : ℕ) :
    (inPPlusBlockBivariateGF R t * PowerSeries.pentagonalSeries R).coeff n =
      (1 + PowerSeries.C (t - 2) *
        ∑ m ∈ Finset.Icc 1 n,
          PowerSeries.C ((t - 1) ^ (m - 1)) * (PowerSeries.X : R⟦X⟧) ^ (2 * m ^ 2)).coeff n := by
  rw [inPPlusBlockBivariateGF_mul_pentagonal_eq_aux, map_add, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_blockTailSeries]
  congr 2
  have hbij : (∑ m ∈ Finset.range n,
        PowerSeries.C ((t - 1) ^ m) * (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2)) =
      ∑ m ∈ Finset.Icc 1 n,
        PowerSeries.C ((t - 1) ^ (m - 1)) * (PowerSeries.X : R⟦X⟧) ^ (2 * m ^ 2) := by
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m₁ _ m₂ _ h; omega
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _; simp
  rw [hbij]

/-- Coefficientwise finite-cutoff form of `eq:block-distribution-all` over any commutative ring `R`
(requiring no topology on `R`). -/
theorem coeff_allPartitionsBlockBivariateGF_mul_pentagonal (R : Type*) [CommRing R] (z : R)
    (n : ℕ) :
    (allPartitionsBlockBivariateGF R z * PowerSeries.pentagonalSeries R).coeff n =
      (1 + PowerSeries.C (2 * (z - 1)) *
        ∑ m ∈ Finset.Icc 1 n,
          PowerSeries.C ((2 * z - 1) ^ (m - 1)) *
            (PowerSeries.X : R⟦X⟧) ^ (2 * m ^ 2)).coeff n := by
  rw [allPartitionsBlockBivariateGF_eq_inPPlus, coeff_inPPlusBlockBivariateGF_mul_pentagonal,
    show (2 * z - 2 : R) = 2 * (z - 1) by ring]

/-- **Block-distribution identity on `P^+`, pentagonal-reciprocal `0`-indexed `tsum` form
(`eq:block-distribution-positive`)**. -/
theorem inPPlusBlockBivariateGF_mul_pentagonal (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (t : R) :
    inPPlusBlockBivariateGF R t * PowerSeries.pentagonalSeries R =
      1 + PowerSeries.C (t - 2) *
        ∑' m : ℕ, PowerSeries.C (t - 1) ^ m * (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2) := by
  rw [(hasSum_blockTailSeries R (t - 1)).tsum_eq, inPPlusBlockBivariateGF_mul_pentagonal_eq_aux]

/-- **Block-distribution identity on `P^+`, `1`-indexed (`m : ℕ+`) pentagonal-reciprocal form
(`eq:block-distribution-positive`)**:
`(∑_{λ ∈ P^+} t^{κ(λ)} X^{|λ|}) * (q; q)_∞ = 1 + (t - 2) ∑_{m ≥ 1} (t - 1)^{m - 1} X^{2m^2}`. -/
theorem inPPlusBlockBivariateGF_mul_pentagonal_pnat (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (t : R) :
    inPPlusBlockBivariateGF R t * PowerSeries.pentagonalSeries R =
      1 + PowerSeries.C (t - 2) *
        ∑' m : ℕ+,
          PowerSeries.C (t - 1) ^ ((m : ℕ) - 1) * (PowerSeries.X : R⟦X⟧) ^ (2 * (m : ℕ) ^ 2) := by
  rw [(hasSum_blockTailSeries_pnat R (t - 1)).tsum_eq,
    inPPlusBlockBivariateGF_mul_pentagonal_eq_aux]

/-- **Block-distribution generating series on `P^+` (`eq:block-distribution-positive`)**:
`∑_{λ ∈ P^+} t^{κ(λ)} X^{|λ|} = (1 + (t - 2) ∑_{m ≥ 0} (t - 1)^m X^{2(m + 1)^2}) * partitionSeries`.
-/
theorem inPPlusBlockBivariateGF_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (t : R) :
    inPPlusBlockBivariateGF R t =
      (1 + PowerSeries.C (t - 2) *
          ∑' m : ℕ, PowerSeries.C (t - 1) ^ m * (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2)) *
        Nat.Partition.partitionSeries R := by
  rw [← inPPlusBlockBivariateGF_mul_pentagonal, mul_assoc,
    Nat.Partition.pentagonalSeries_mul_partitionSeries, mul_one]

/-- **`1`-indexed (`m : ℕ+`) block-distribution generating series on `P^+`
(`eq:block-distribution-positive`)**. -/
theorem inPPlusBlockBivariateGF_eq_tsum_pnat (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (t : R) :
    inPPlusBlockBivariateGF R t =
      (1 + PowerSeries.C (t - 2) *
          ∑' m : ℕ+,
            PowerSeries.C (t - 1) ^ ((m : ℕ) - 1) * (PowerSeries.X : R⟦X⟧) ^ (2 * (m : ℕ) ^ 2)) *
        Nat.Partition.partitionSeries R := by
  rw [← inPPlusBlockBivariateGF_mul_pentagonal_pnat, mul_assoc,
    Nat.Partition.pentagonalSeries_mul_partitionSeries, mul_one]

/-- **Block-distribution identity over all partitions, pentagonal-reciprocal `0`-indexed `tsum` form
(`eq:block-distribution-all`)**. -/
theorem allPartitionsBlockBivariateGF_mul_pentagonal (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (z : R) :
    allPartitionsBlockBivariateGF R z * PowerSeries.pentagonalSeries R =
      1 + PowerSeries.C (2 * (z - 1)) *
        ∑' m : ℕ,
          PowerSeries.C (2 * z - 1) ^ m * (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2) := by
  rw [allPartitionsBlockBivariateGF_eq_inPPlus, inPPlusBlockBivariateGF_mul_pentagonal,
    show (2 * z - 2 : R) = 2 * (z - 1) by ring]

/-- **Block-distribution identity over all partitions, `1`-indexed (`m : ℕ+`) pentagonal-reciprocal
form (`eq:block-distribution-all`)**:
`(∑_λ z^{κ(λ)} X^{|λ|}) * (q; q)_∞ = 1 + 2(z - 1) ∑_{m ≥ 1} (2z - 1)^{m - 1} X^{2m^2}`. -/
theorem allPartitionsBlockBivariateGF_mul_pentagonal_pnat (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (z : R) :
    allPartitionsBlockBivariateGF R z * PowerSeries.pentagonalSeries R =
      1 + PowerSeries.C (2 * (z - 1)) *
        ∑' m : ℕ+,
          PowerSeries.C (2 * z - 1) ^ ((m : ℕ) - 1) *
            (PowerSeries.X : R⟦X⟧) ^ (2 * (m : ℕ) ^ 2) := by
  rw [allPartitionsBlockBivariateGF_eq_inPPlus, inPPlusBlockBivariateGF_mul_pentagonal_pnat,
    show (2 * z - 2 : R) = 2 * (z - 1) by ring]

/-- **Block-distribution generating series over all partitions (`eq:block-distribution-all`)**. -/
theorem allPartitionsBlockBivariateGF_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (z : R) :
    allPartitionsBlockBivariateGF R z =
      (1 + PowerSeries.C (2 * (z - 1)) *
          ∑' m : ℕ, PowerSeries.C (2 * z - 1) ^ m * (PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) ^ 2)) *
        Nat.Partition.partitionSeries R := by
  rw [← allPartitionsBlockBivariateGF_mul_pentagonal, mul_assoc,
    Nat.Partition.pentagonalSeries_mul_partitionSeries, mul_one]

/-- **`1`-indexed (`m : ℕ+`) block-distribution generating series over all partitions
(`eq:block-distribution-all`)**. -/
theorem allPartitionsBlockBivariateGF_eq_tsum_pnat (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (z : R) :
    allPartitionsBlockBivariateGF R z =
      (1 + PowerSeries.C (2 * (z - 1)) *
          ∑' m : ℕ+,
            PowerSeries.C (2 * z - 1) ^ ((m : ℕ) - 1) *
              (PowerSeries.X : R⟦X⟧) ^ (2 * (m : ℕ) ^ 2)) *
        Nat.Partition.partitionSeries R := by
  rw [← allPartitionsBlockBivariateGF_mul_pentagonal_pnat, mul_assoc,
    Nat.Partition.pentagonalSeries_mul_partitionSeries, mul_one]

/-! ### Extreme Specializations (`z = 0`, `z = 1`) and Concrete Verifications -/

/-- **Extreme case `z = 0`**: only partitions with `κ(λ) = 0` survive, recovering the
self-conjugate generating series `selfConjugateSeries R`. -/
@[simp]
theorem allPartitionsBlockBivariateGF_zero (R : Type*) [CommRing R] :
    allPartitionsBlockBivariateGF R 0 = selfConjugateSeries R := by
  ext n
  rw [coeff_allPartitionsBlockBivariateGF, coeff_selfConjugateSeries,
    ← card_filter_kappa_eq_zero, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases eq_or_ne (kappa p) 0 with h0 | hne
  · simp [h0]
  · simp [hne, zero_pow hne]

/-- **Extreme case `t = 0` on `P^+`**: every self-conjugate partition lies in `P^+`, so setting
`t = 0` in `inPPlusBlockBivariateGF` also recovers `selfConjugateSeries R`. -/
@[simp]
theorem inPPlusBlockBivariateGF_zero (R : Type*) [CommRing R] :
    inPPlusBlockBivariateGF R 0 = selfConjugateSeries R := by
  have h := allPartitionsBlockBivariateGF_eq_inPPlus R 0
  rw [mul_zero, allPartitionsBlockBivariateGF_zero] at h
  exact h.symm

/-- **Extreme case `z = 1`**: all Boolean classes reassemble to give Euler's ordinary partition
generating series `Nat.Partition.partitionSeries R`. -/
@[simp]
theorem allPartitionsBlockBivariateGF_one (R : Type*) [CommRing R] :
    allPartitionsBlockBivariateGF R 1 = Nat.Partition.partitionSeries R := by
  ext n
  simp [Nat.Partition.coeff_partitionSeries]

/-- **Specialization `t = 2` on `P^+`**: `inPPlusBlockBivariateGF R 2` equals Euler's partition
generating series `Nat.Partition.partitionSeries R`. -/
@[simp]
theorem inPPlusBlockBivariateGF_two (R : Type*) [CommRing R] :
    inPPlusBlockBivariateGF R 2 = Nat.Partition.partitionSeries R := by
  have h := allPartitionsBlockBivariateGF_eq_inPPlus R 1
  rw [mul_one, allPartitionsBlockBivariateGF_one] at h
  exact h.symm

/-- Concrete non-vacuity check on `n = 8, m = 2`: `blockMomentCount 8 2 = 1` (witnessed by the
unique `2`-block `P^+` partition `(4, 3, 1)` of `8`, matching `p(8 - 8) - p(8 - 18) = p(0) = 1`).
-/
theorem blockMomentCount_eight_two : blockMomentCount 8 2 = 1 := by
  rw [refined_diagonal_pairing_coeff]
  simp

end Papers.arxiv_2608_22291
