module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine and Roberto Tauraso,
"Franklin's identity for n-color partitions and companion Beck-type identities",
arXiv:2607.27753 (v1), https://arxiv.org/abs/2607.27753. Original paper copyright (c) 2026
Cristina Ballantine and Roberto Tauraso, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2607_27753/README.md.
-/

public import Papers.arxiv_2607_27753.AnalyticFranklin

/-!
# Trivariate Generating Series $\widetilde{\mathcal{O}}_r, \widetilde{\mathcal{D}}_r, \mathcal{T}_r$
and Analytic Proof of the Second Beck Identity

Trivariate generating series $\widetilde{\mathcal{O}}_r(z, w, q)$,
$\widetilde{\mathcal{D}}_r(z, w, q)$, and $\mathcal{T}_r(z, w, q)$, their Euler product
expansions, bivariate specialization at $z = 1$, logarithmic differentiation at $z = 1$, and the
standalone generating-function proof of the second $n$-color Beck-type identity
$$T_{j+1,r}(m) - T_{j,r}(m) =
  \sum_{\lambda \in \mathcal{D}_{j,r}(m)} \bar{\ell}(\lambda) -
  \sum_{\lambda \in \mathcal{O}_{j,r}(m)} \bar{\ell}(\lambda)$$
under standard Lean axioms, formalizing Section 4 (Analytic Proof) of Cristina Ballantine and
Roberto Tauraso, *Franklin's identity for $n$-color partitions and companion Beck-type identities*
(`arXiv:2607.27753v1`).

## Main declarations

- **Trivariate generating series** (`Papers.arxiv_2607_27753`):
  `nColorDivisibleDistinctTrivSeries`, `nColorRepeatedDistinctTrivSeries`,
  `nColorMidMultTrivSeries`, `nColorDivisibleDistinctTrivSeries_eq_tsum`,
  `nColorRepeatedDistinctTrivSeries_eq_tsum`, `nColorMidMultTrivSeries_eq_tsum`,
  `coeff_coeff_coeff_nColorDivisibleDistinctTrivSeries`,
  `coeff_coeff_coeff_nColorRepeatedDistinctTrivSeries`,
  `coeff_coeff_coeff_nColorMidMultTrivSeries`.
- **Euler product expansions** (`Papers.arxiv_2607_27753`):
  `coeff_nColorDivisibleDistinctTrivSeries_eq_coeff_prod`,
  `hasProd_nColorDivisibleDistinctTrivSeries`, `nColorDivisibleDistinctTrivSeries_eq_tprod`,
  `nColorDivisibleDistinctTrivSeries_eq_tprod_mul_tprod`,
  `coeff_nColorRepeatedDistinctTrivSeries_eq_coeff_prod`,
  `hasProd_nColorRepeatedDistinctTrivSeries`, `nColorRepeatedDistinctTrivSeries_eq_tprod`,
  `coeff_nColorMidMultTrivSeries_eq_coeff_prod`,
  `hasProd_nColorMidMultTrivSeries`, `nColorMidMultTrivSeries_eq_tprod`.
- **Specialization at $z = 1$** (`Papers.arxiv_2607_27753`):
  `nColorDivisibleDistinctTrivSeries_one_left`, `nColorRepeatedDistinctTrivSeries_one_left`,
  `nColorMidMultTrivSeries_one_left`, `nColorDivisibleDistinctTrivSeries_one_left_eq_divisible`,
  `nColorRepeatedDistinctTrivSeries_one_left_eq`, `nColorMidMultTrivSeries_one_left_eq`,
  `nColorDivisibleDistinctTrivSeries_one_left_eq_tprod`,
  `nColorRepeatedDistinctTrivSeries_one_left_eq_tprod`,
  `nColorMidMultTrivSeries_one_left_eq_tprod`.
- **Logarithmic differentiation at $z = 1$ and bivariate difference identities**
  (`Papers.arxiv_2607_27753`):
  `evalDerivSeriesAt_one_repeated_sub_divisible`, `evalDerivSeriesAt_one_nColorMidMultTrivSeries`,
  `deriv_real_coeff_repeated_sub_divisible_at_one`, `deriv_real_coeff_midMult_at_one`,
  `evalDerivSeriesAt_one_divisibleDistinct_eq_formalSeriesSum`,
  `evalDerivSeriesAt_one_divisibleDistinct_eq_tsum`,
  `evalDerivSeriesAt_one_repeatedDistinct_eq_formalSeriesSum`,
  `evalDerivSeriesAt_one_repeatedDistinct_eq_tsum`,
  `distinctDiff_series_eq_mul_formalSeriesSum`, `distinctDiff_tsum_eq_mul_tsum`,
  `evalDerivSeriesAt_one_midMult_eq_formalSeriesSum`, `evalDerivSeriesAt_one_midMult_eq_tsum`,
  `mul_sum_midMultiplicityDiff_eq_one_sub_mul_sum`,
  `midMultiplicityDiff_series_eq_mul_formalSeriesSum`, `midMultiplicityDiff_tsum_eq_mul_tsum`.
- **Analytic proof of the second $n$-color Beck identity** (`Papers.arxiv_2607_27753`):
  `midMultiplicityDiff_series_eq_distinctDiff_series`, `second_beck_identity_analytic`.

## Source correspondence

Source file: `n_color_Ballantine_Tauraso.tex`
(`arXiv:2607.27753v1`):
- Section 4, Theorem 4.1 and Equation (10) (lines 294--300, 376):
  `Papers.arxiv_2607_27753.second_beck_identity_analytic`,
  `Papers.arxiv_2607_27753.midMultiplicityDiff_series_eq_distinctDiff_series`.
- Section 4, Analytic proof, trivariate generating series $\widetilde{\mathcal{O}}_r$,
  $\widetilde{\mathcal{D}}_r$, $\mathcal{T}_r$ (lines 302--307, 325--328):
  `Papers.arxiv_2607_27753.nColorDivisibleDistinctTrivSeries`,
  `Papers.arxiv_2607_27753.nColorRepeatedDistinctTrivSeries`,
  `Papers.arxiv_2607_27753.nColorMidMultTrivSeries`,
  `Papers.arxiv_2607_27753.nColorDivisibleDistinctTrivSeries_eq_tsum`,
  `Papers.arxiv_2607_27753.nColorRepeatedDistinctTrivSeries_eq_tsum`,
  `Papers.arxiv_2607_27753.nColorMidMultTrivSeries_eq_tsum`.
- Section 4, Analytic proof, Euler product expansions (lines 308--332):
  `Papers.arxiv_2607_27753.coeff_nColorDivisibleDistinctTrivSeries_eq_coeff_prod`,
  `Papers.arxiv_2607_27753.nColorDivisibleDistinctTrivSeries_eq_tprod`,
  `Papers.arxiv_2607_27753.nColorDivisibleDistinctTrivSeries_eq_tprod_mul_tprod`,
  `Papers.arxiv_2607_27753.coeff_nColorRepeatedDistinctTrivSeries_eq_coeff_prod`,
  `Papers.arxiv_2607_27753.nColorRepeatedDistinctTrivSeries_eq_tprod`,
  `Papers.arxiv_2607_27753.coeff_nColorMidMultTrivSeries_eq_coeff_prod`,
  `Papers.arxiv_2607_27753.nColorMidMultTrivSeries_eq_tprod`.
- Section 4, Analytic proof, specialization at $z = 1$, Equation (11) (lines 333--339):
  `Papers.arxiv_2607_27753.nColorDivisibleDistinctTrivSeries_one_left_eq_divisible`,
  `Papers.arxiv_2607_27753.nColorRepeatedDistinctTrivSeries_one_left_eq`,
  `Papers.arxiv_2607_27753.nColorMidMultTrivSeries_one_left_eq`,
  `Papers.arxiv_2607_27753.nColorDivisibleDistinctTrivSeries_one_left_eq_tprod`,
  `Papers.arxiv_2607_27753.nColorRepeatedDistinctTrivSeries_one_left_eq_tprod`,
  `Papers.arxiv_2607_27753.nColorMidMultTrivSeries_one_left_eq_tprod`.
- Section 4, Analytic proof, logarithmic differentiation at $z = 1$, Equations (12) and (13)
  (lines 340--375):
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_divisibleDistinct_eq_formalSeriesSum`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_repeatedDistinct_eq_formalSeriesSum`,
  `Papers.arxiv_2607_27753.distinctDiff_series_eq_mul_formalSeriesSum`,
  `Papers.arxiv_2607_27753.distinctDiff_tsum_eq_mul_tsum`,
  `Papers.arxiv_2607_27753.evalDerivSeriesAt_one_midMult_eq_formalSeriesSum`,
  `Papers.arxiv_2607_27753.midMultiplicityDiff_series_eq_mul_formalSeriesSum`,
  `Papers.arxiv_2607_27753.midMultiplicityDiff_tsum_eq_mul_tsum`.
-/

public section

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology Topology

namespace Papers.arxiv_2607_27753

open Combinatorics ColoredPartition

/-! ### Trivariate generating series $\widetilde{\mathcal{O}}_r, \widetilde{\mathcal{D}}_r,
\mathcal{T}_r$ -/

/-- The trivariate generating series $\widetilde{\mathcal{O}}_r(z, w, q) \in R\llbracket X
\rrbracket$ (with formal indeterminate `X` representing $q$) of
`nColorDivisibleByDistinct j r k m`:
$\sum_{m=0}^\infty (\sum_{k=0}^m \sum_{j=0}^m |\widetilde{\mathcal{O}}_{j,r}(k, m)| z^k w^j) q^m$.
-/
noncomputable def nColorDivisibleDistinctTrivSeries {R : Type*} [CommRing R] (r : ℕ) (z w : R) :
    R⟦X⟧ :=
  PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
    ((nColorDivisibleByDistinct j r k m).card : R) * z ^ k * w ^ j
/-- Definitional unfolding of `nColorDivisibleDistinctTrivSeries`. -/
theorem nColorDivisibleDistinctTrivSeries_def {R : Type*} [CommRing R] (r : ℕ) (z w : R) :
    nColorDivisibleDistinctTrivSeries r z w =
      PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        ((nColorDivisibleByDistinct j r k m).card : R) * z ^ k * w ^ j := by rfl
@[simp, grind =] theorem coeff_nColorDivisibleDistinctTrivSeries {R : Type*} [CommRing R] (r : ℕ)
    (z w : R) (m : ℕ) :
    PowerSeries.coeff m (nColorDivisibleDistinctTrivSeries r z w) =
      ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        ((nColorDivisibleByDistinct j r k m).card : R) * z ^ k * w ^ j := by
  rw [nColorDivisibleDistinctTrivSeries_def, PowerSeries.coeff_mk]
@[simp] theorem map_nColorDivisibleDistinctTrivSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : ℕ) (z w : R) :
    PowerSeries.map φ (nColorDivisibleDistinctTrivSeries r z w) =
      nColorDivisibleDistinctTrivSeries r (φ z) (φ w) := by ext m; simp

/-- Partition-sum expression for `coeff m (nColorDivisibleDistinctTrivSeries r z w)`. -/
theorem coeff_nColorDivisibleDistinctTrivSeries_eq_sum_univ {R : Type*} [CommRing R] (r : ℕ)
    (z w : R) (m : ℕ) :
    PowerSeries.coeff m (nColorDivisibleDistinctTrivSeries r z w) =
      ∑ Λ : ColoredPartition id m, z ^ numDistinctParts Λ * w ^ numDivisibleParts r Λ := by
  rw [coeff_nColorDivisibleDistinctTrivSeries]
  have hfilt : ∀ k j, nColorDivisibleByDistinct j r k m =
      (Finset.univ : Finset (ColoredPartition id m)).filter
        fun Λ ↦ numDivisibleParts r Λ = j ∧ numDistinctParts Λ = k := fun k j ↦ by ext Λ; simp
  simp_rw [hfilt]
  exact sum_range_double_weight m Finset.univ numDistinctParts (numDivisibleParts r)
    (fun Λ _ ↦ numDistinctParts_le Λ) (fun Λ _ ↦ numDivisibleParts_le r Λ) z w

/-- Exact `[z^k w^j q^m]` monomial extraction from `nColorDivisibleDistinctTrivSeries`. -/
theorem coeff_coeff_coeff_nColorDivisibleDistinctTrivSeries {R : Type*} [CommRing R]
    (r m k j : ℕ) :
    ((PowerSeries.coeff m
        (nColorDivisibleDistinctTrivSeries r (Polynomial.X : Polynomial (Polynomial R))
          (Polynomial.C Polynomial.X))).coeff k).coeff j =
      ((nColorDivisibleByDistinct j r k m).card : R) := by
  rw [coeff_nColorDivisibleDistinctTrivSeries]
  simpa only [Polynomial.C_eq_natCast] using coeff_coeff_double_sum_poly m k j
    (fun k' j' ↦ ((nColorDivisibleByDistinct j' r k' m).card : R)) fun hkj ↦ by
      rw [nColorDivisibleByDistinct_eq_empty_of_lt (by omega), Finset.card_empty, Nat.cast_zero]

/-- Triple `tsum` representation of $\widetilde{\mathcal{O}}_r(z, w, q)$ over Hausdorff `R`. -/
theorem nColorDivisibleDistinctTrivSeries_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (r : ℕ) (z w : R) :
    nColorDivisibleDistinctTrivSeries r z w =
      ∑' m : ℕ, PowerSeries.monomial m (∑' k : ℕ, ∑' j : ℕ,
        ((nColorDivisibleByDistinct j r k m).card : R) * z ^ k * w ^ j) := by
  exact trivSeries_eq_tsum (fun j k m ↦ (nColorDivisibleByDistinct j r k m).card)
    (fun _ _ hk _ ↦ by rw [nColorDivisibleByDistinct_eq_empty_of_lt_right hk, Finset.card_empty])
    (fun _ _ hj _ ↦ by rw [nColorDivisibleByDistinct_eq_empty_of_lt_left hj, Finset.card_empty])
    z w

/-- The trivariate generating series $\widetilde{\mathcal{D}}_r(z, w, q) \in R\llbracket X
\rrbracket$ (with formal indeterminate `X` representing $q$) of
`nColorRepeatedByDistinct j r k m`:
$\sum_{m=0}^\infty (\sum_{k=0}^m \sum_{j=0}^m |\widetilde{\mathcal{D}}_{j,r}(k, m)| z^k w^j) q^m$.
-/
noncomputable def nColorRepeatedDistinctTrivSeries {R : Type*} [CommRing R] (r : ℕ) (z w : R) :
    R⟦X⟧ :=
  PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
    ((nColorRepeatedByDistinct j r k m).card : R) * z ^ k * w ^ j
/-- Definitional unfolding of `nColorRepeatedDistinctTrivSeries`. -/
theorem nColorRepeatedDistinctTrivSeries_def {R : Type*} [CommRing R] (r : ℕ) (z w : R) :
    nColorRepeatedDistinctTrivSeries r z w =
      PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        ((nColorRepeatedByDistinct j r k m).card : R) * z ^ k * w ^ j := by rfl
@[simp, grind =] theorem coeff_nColorRepeatedDistinctTrivSeries {R : Type*} [CommRing R] (r : ℕ)
    (z w : R) (m : ℕ) :
    PowerSeries.coeff m (nColorRepeatedDistinctTrivSeries r z w) =
      ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        ((nColorRepeatedByDistinct j r k m).card : R) * z ^ k * w ^ j := by
  rw [nColorRepeatedDistinctTrivSeries_def, PowerSeries.coeff_mk]
@[simp] theorem map_nColorRepeatedDistinctTrivSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : ℕ) (z w : R) :
    PowerSeries.map φ (nColorRepeatedDistinctTrivSeries r z w) =
      nColorRepeatedDistinctTrivSeries r (φ z) (φ w) := by ext m; simp

/-- Partition-sum expression for `coeff m (nColorRepeatedDistinctTrivSeries r z w)`. -/
theorem coeff_nColorRepeatedDistinctTrivSeries_eq_sum_univ {R : Type*} [CommRing R] (r : ℕ)
    (z w : R) (m : ℕ) :
    PowerSeries.coeff m (nColorRepeatedDistinctTrivSeries r z w) =
      ∑ Λ : ColoredPartition id m, z ^ numDistinctParts Λ * w ^ numRepeatedParts r Λ := by
  rw [coeff_nColorRepeatedDistinctTrivSeries]
  have hfilt : ∀ k j, nColorRepeatedByDistinct j r k m =
      (Finset.univ : Finset (ColoredPartition id m)).filter
        fun Λ ↦ numRepeatedParts r Λ = j ∧ numDistinctParts Λ = k := fun k j ↦ by ext Λ; simp
  simp_rw [hfilt]
  exact sum_range_double_weight m Finset.univ numDistinctParts (numRepeatedParts r)
    (fun Λ _ ↦ numDistinctParts_le Λ) (fun Λ _ ↦ numRepeatedParts_le r Λ) z w

/-- Exact `[z^k w^j q^m]` monomial extraction from `nColorRepeatedDistinctTrivSeries`. -/
theorem coeff_coeff_coeff_nColorRepeatedDistinctTrivSeries {R : Type*} [CommRing R]
    (r m k j : ℕ) :
    ((PowerSeries.coeff m
        (nColorRepeatedDistinctTrivSeries r (Polynomial.X : Polynomial (Polynomial R))
          (Polynomial.C Polynomial.X))).coeff k).coeff j =
      ((nColorRepeatedByDistinct j r k m).card : R) := by
  rw [coeff_nColorRepeatedDistinctTrivSeries]
  simpa only [Polynomial.C_eq_natCast] using coeff_coeff_double_sum_poly m k j
    (fun k' j' ↦ ((nColorRepeatedByDistinct j' r k' m).card : R)) fun hkj ↦ by
      rw [nColorRepeatedByDistinct_eq_empty_of_lt (by omega), Finset.card_empty, Nat.cast_zero]

/-- Triple `tsum` representation of $\widetilde{\mathcal{D}}_r(z, w, q)$ over Hausdorff `R`. -/
theorem nColorRepeatedDistinctTrivSeries_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (r : ℕ) (z w : R) :
    nColorRepeatedDistinctTrivSeries r z w =
      ∑' m : ℕ, PowerSeries.monomial m (∑' k : ℕ, ∑' j : ℕ,
        ((nColorRepeatedByDistinct j r k m).card : R) * z ^ k * w ^ j) := by
  exact trivSeries_eq_tsum (fun j k m ↦ (nColorRepeatedByDistinct j r k m).card)
    (fun _ _ hk _ ↦ by rw [nColorRepeatedByDistinct_eq_empty_of_lt_right hk, Finset.card_empty])
    (fun _ _ hj _ ↦ by rw [nColorRepeatedByDistinct_eq_empty_of_lt_left hj, Finset.card_empty])
    z w

/-- The trivariate generating series $\mathcal{T}_r(z, w, q) \in R\llbracket X \rrbracket$ (with
formal indeterminate `X` representing $q$) of `nColorMidMultiplicityByCount j r k m`:
$\sum_{m=0}^\infty (\sum_{k=0}^m \sum_{j=0}^m |\mathcal{T}_{j,r}(k, m)| z^k w^j) q^m$. -/
noncomputable def nColorMidMultTrivSeries {R : Type*} [CommRing R] (r : ℕ) (z w : R) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
    ((nColorMidMultiplicityByCount j r k m).card : R) * z ^ k * w ^ j
/-- Definitional unfolding of `nColorMidMultTrivSeries`. -/
theorem nColorMidMultTrivSeries_def {R : Type*} [CommRing R] (r : ℕ) (z w : R) :
    nColorMidMultTrivSeries r z w =
      PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        ((nColorMidMultiplicityByCount j r k m).card : R) * z ^ k * w ^ j := by rfl
@[simp, grind =] theorem coeff_nColorMidMultTrivSeries {R : Type*} [CommRing R] (r : ℕ)
    (z w : R) (m : ℕ) :
    PowerSeries.coeff m (nColorMidMultTrivSeries r z w) =
      ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        ((nColorMidMultiplicityByCount j r k m).card : R) * z ^ k * w ^ j := by
  rw [nColorMidMultTrivSeries_def, PowerSeries.coeff_mk]
@[simp] theorem map_nColorMidMultTrivSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : ℕ) (z w : R) :
    PowerSeries.map φ (nColorMidMultTrivSeries r z w) =
      nColorMidMultTrivSeries r (φ z) (φ w) := by ext m; simp

/-- Partition-sum expression for `coeff m (nColorMidMultTrivSeries r z w)`. -/
theorem coeff_nColorMidMultTrivSeries_eq_sum_univ {R : Type*} [CommRing R] (r : ℕ)
    (z w : R) (m : ℕ) :
    PowerSeries.coeff m (nColorMidMultTrivSeries r z w) =
      ∑ Λ : ColoredPartition id m,
        z ^ numMidMultiplicityParts r Λ * w ^ numRepeatedParts r Λ := by
  rw [coeff_nColorMidMultTrivSeries]
  have hfilt : ∀ k j, nColorMidMultiplicityByCount j r k m =
      (Finset.univ : Finset (ColoredPartition id m)).filter
        fun Λ ↦ numRepeatedParts r Λ = j ∧ numMidMultiplicityParts r Λ = k :=
    fun k j ↦ by ext Λ; simp
  simp_rw [hfilt]
  exact sum_range_double_weight m Finset.univ (numMidMultiplicityParts r) (numRepeatedParts r)
    (fun Λ _ ↦ numMidMultiplicityParts_le r Λ) (fun Λ _ ↦ numRepeatedParts_le r Λ) z w

/-- Exact `[z^k w^j q^m]` monomial extraction from `nColorMidMultTrivSeries`. -/
theorem coeff_coeff_coeff_nColorMidMultTrivSeries {R : Type*} [CommRing R] (r m k j : ℕ) :
    ((PowerSeries.coeff m
        (nColorMidMultTrivSeries r (Polynomial.X : Polynomial (Polynomial R))
          (Polynomial.C Polynomial.X))).coeff k).coeff j =
      ((nColorMidMultiplicityByCount j r k m).card : R) := by
  rw [coeff_nColorMidMultTrivSeries]
  simpa only [Polynomial.C_eq_natCast] using coeff_coeff_double_sum_poly m k j
    (fun k' j' ↦ ((nColorMidMultiplicityByCount j' r k' m).card : R)) fun hkj ↦ by
      rw [nColorMidMultiplicityByCount_eq_empty_of_lt (by omega), Finset.card_empty, Nat.cast_zero]

/-- Triple `tsum` representation of $\mathcal{T}_r(z, w, q)$ over Hausdorff `R`. -/
theorem nColorMidMultTrivSeries_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (r : ℕ) (z w : R) :
    nColorMidMultTrivSeries r z w =
      ∑' m : ℕ, PowerSeries.monomial m (∑' k : ℕ, ∑' j : ℕ,
        ((nColorMidMultiplicityByCount j r k m).card : R) * z ^ k * w ^ j) := by
  exact trivSeries_eq_tsum (fun j k m ↦ (nColorMidMultiplicityByCount j r k m).card)
    (fun _ _ hk _ ↦ by rw [nColorMidMultiplicityByCount_eq_empty_of_lt_right hk, Finset.card_empty])
    (fun _ _ hj _ ↦ by rw [nColorMidMultiplicityByCount_eq_empty_of_lt_left hj, Finset.card_empty])
    z w

/-! ### Euler product expansions for $\widetilde{\mathcal{O}}_r, \widetilde{\mathcal{D}}_r,
\mathcal{T}_r$ -/

private lemma tprod_mul_tprod_of_pow_sub_one_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {f g : ℕ → R⟦X⟧} (hf : ∀ k, PowerSeries.X ^ (k + 1) ∣ f k - 1)
    (hg : ∀ k, PowerSeries.X ^ (k + 1) ∣ g k - 1) :
    (∏' k : ℕ, f k * g k) = (∏' k : ℕ, f k) * (∏' k : ℕ, g k) := by
  let Af : R⟦X⟧ := PowerSeries.mk fun m ↦ PowerSeries.coeff m (∏ k ∈ Finset.range m, f k)
  let Ag : R⟦X⟧ := PowerSeries.mk fun m ↦ PowerSeries.coeff m (∏ k ∈ Finset.range m, g k)
  have hcut : ∀ (h : ℕ → R⟦X⟧) (_ : ∀ k, PowerSeries.X ^ (k + 1) ∣ h k - 1) {i m : ℕ},
      i ≤ m → PowerSeries.coeff i (∏ k ∈ Finset.range i, h k) =
        PowerSeries.coeff i (∏ k ∈ Finset.range m, h k) := fun h hh {i m} him ↦
    (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono him) fun k hk ↦ by
      have hnot : k ∉ Finset.range i := (Finset.mem_sdiff.mp hk).2
      rw [Finset.mem_range] at hnot
      exact (pow_dvd_pow PowerSeries.X (by omega : i + 1 ≤ k + 1)).trans (hh k)).symm
  have hAf : HasProd f Af := hasProd_of_pow_sub_one_dvd hf fun m ↦ PowerSeries.coeff_mk m _
  have hAg : HasProd g Ag := hasProd_of_pow_sub_one_dvd hg fun m ↦ PowerSeries.coeff_mk m _
  have hAfg : HasProd (fun k ↦ f k * g k) (Af * Ag) :=
    hasProd_of_pow_sub_one_dvd (fun k ↦ X_pow_dvd_sub_one_mul (hf k) (hg k)) fun m ↦ by
      rw [Finset.prod_mul_distrib, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hsum : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        hcut f hf (by omega : ij.1 ≤ m), hcut g hg (by omega : ij.2 ≤ m)]
  rw [hAfg.tprod_eq, hAf.tprod_eq, hAg.tprod_eq]

/-- **Finite-cutoff Euler product for $\widetilde{\mathcal{O}}_r(z, w, q)$** for `1 ≤ r` and
`m ≤ N`. -/
theorem coeff_nColorDivisibleDistinctTrivSeries_eq_coeff_prod {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (z w : R) {m N : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (nColorDivisibleDistinctTrivSeries r z w) =
      PowerSeries.coeff m (∏ k ∈ Finset.range N,
        (((1 - PowerSeries.C (1 - w * z) * PowerSeries.X ^ (r * (k + 1))) *
            (((oneSubTermUnit (1 - z) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
          ((1 - PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1)) *
            (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) ^ (k + 1)) := by
  let G_div : R⟦X⟧ := (1 - PowerSeries.C (1 - w * z) * PowerSeries.X) *
    (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  let G_nondiv : R⟦X⟧ˣ := oneSubTermUnit (1 - z) le_rfl * (oneSubTermUnit (1 : R) le_rfl)⁻¹
  have hval_nondiv : (G_nondiv : R⟦X⟧) = (1 - PowerSeries.C (1 - z) * PowerSeries.X) *
      (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    simp only [G_nondiv, Units.val_mul, val_oneSubTermUnit, pow_one]
  have hcoeff_one_sub : ∀ (c : R) (i : ℕ), 1 ≤ i → PowerSeries.coeff i
      ((1 - PowerSeries.C (1 - c) * PowerSeries.X) *
        (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = c := fun c i hi ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hmul : (1 - PowerSeries.C (1 - c) * PowerSeries.X) *
          (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
        (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) - PowerSeries.C (1 - c) *
          (PowerSeries.X * (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by ring
    rw [hmul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_val_inv_oneSubTermUnit, coeff_val_inv_oneSubTermUnit]
    simp only [one_dvd, ite_true, one_pow]; ring
  have hquot : G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      (1 - PowerSeries.C (1 - w * z) * PowerSeries.X) *
        (((oneSubTermUnit (1 - z) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    have hinv : ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = (oneSubTermUnit (1 : R) le_rfl : R⟦X⟧) *
        (((oneSubTermUnit (1 - z) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
      simp only [G_nondiv, mul_inv_rev, inv_inv, Units.val_mul]
    have hm1 : (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
        (oneSubTermUnit (1 : R) le_rfl : R⟦X⟧) = 1 := (oneSubTermUnit (1 : R) le_rfl).inv_mul
    rw [hinv]; dsimp only [G_div]; linear_combination
      (1 - PowerSeries.C (1 - w * z) * PowerSeries.X) *
        (((oneSubTermUnit (1 - z) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * hm1
  rw [coeff_nColorDivisibleDistinctTrivSeries_eq_sum_univ]
  have hpart : ∀ Λ : ColoredPartition id m,
      z ^ numDistinctParts Λ * w ^ numDivisibleParts r Λ =
        ∏ p ∈ Λ.parts.toFinset,
          if IsBothDivisibleBy r p then PowerSeries.coeff (Λ.parts.count p) G_div
          else PowerSeries.coeff (Λ.parts.count p) (G_nondiv : R⟦X⟧) := fun Λ ↦ by
    rw [numDistinctParts_def, ← Finset.prod_const, numDivisibleParts_def, ← Finset.prod_const,
      Finset.prod_filter (p := IsBothDivisibleBy r) (f := fun _ ↦ w), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpos : 1 ≤ Λ.parts.count p := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
    by_cases hrp : IsBothDivisibleBy r p
    · rw [ite_eq_left hrp, ite_eq_left hrp]; dsimp only [G_div]
      rw [hcoeff_one_sub (w * z) _ hpos, mul_comm]
    · rw [ite_eq_right hrp, ite_eq_right hrp, mul_one, hval_nondiv, hcoeff_one_sub z _ hpos]
  simp_rw [hpart]
  rw [sum_coloredPartition_divSplit_eq_coeff_prod hr G_div G_nondiv (by simp [G_div])
    (by simp [G_nondiv]) hm]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 1
  rw [hquot, hval_nondiv]
  simp only [map_mul, map_sub, map_one, PowerSeries.expand_C, PowerSeries.expand_X,
    expand_one_val_inv_oneSubTermUnit]

private lemma dvd_divisibleDistinct_factor1 {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (z w : R) (k : ℕ) :
    PowerSeries.X ^ (k + 1) ∣
      ((1 - PowerSeries.C (1 - w * z) * PowerSeries.X ^ (r * (k + 1))) *
        (((oneSubTermUnit (1 - z) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) -
        1 := by
  have hle : k + 1 ≤ r * (k + 1) := Nat.le_mul_of_pos_left (k + 1) hr
  exact X_pow_dvd_sub_one_pow (X_pow_dvd_sub_one_mul
    (X_pow_dvd_one_sub_C_mul_X_pow_sub_one (1 - w * z) hle)
    ((pow_dvd_pow PowerSeries.X hle).trans
      (X_pow_dvd_val_inv_oneSubTermUnit_sub_one (1 - z) (Nat.mul_pos hr k.succ_pos)))) (k + 1)

private lemma dvd_divisibleDistinct_factor2 {R : Type*} [CommRing R] (z : R) (k : ℕ) :
    PowerSeries.X ^ (k + 1) ∣
      ((1 - PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1)) *
        (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) - 1 :=
  X_pow_dvd_sub_one_pow (X_pow_dvd_sub_one_mul
    (X_pow_dvd_one_sub_C_mul_X_pow_sub_one (1 - z) le_rfl)
    (X_pow_dvd_val_inv_oneSubTermUnit_sub_one (1 : R) (Nat.succ_pos k))) (k + 1)

/-- **Infinite Euler product for $\widetilde{\mathcal{O}}_r(z, w, q)$ (`HasProd` form)** for
`1 ≤ r`. -/
theorem hasProd_nColorDivisibleDistinctTrivSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    {r : ℕ} (hr : 1 ≤ r) (z w : R) :
    HasProd
      (fun k : ℕ ↦
        (((1 - PowerSeries.C (1 - w * z) * PowerSeries.X ^ (r * (k + 1))) *
            (((oneSubTermUnit (1 - z) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
          ((1 - PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1)) *
            (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) ^ (k + 1))
      (nColorDivisibleDistinctTrivSeries r z w) := by
  refine hasProd_of_pow_sub_one_dvd (fun k ↦ ?_)
    (fun _ ↦ coeff_nColorDivisibleDistinctTrivSeries_eq_coeff_prod hr z w le_rfl)
  rw [mul_pow]
  exact X_pow_dvd_sub_one_mul (dvd_divisibleDistinct_factor1 hr z w k)
    (dvd_divisibleDistinct_factor2 z k)

/-- **Infinite Euler product for $\widetilde{\mathcal{O}}_r(z, w, q)$ (`tprod` form)** over
Hausdorff `R` for `1 ≤ r`. -/
theorem nColorDivisibleDistinctTrivSeries_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {r : ℕ} (hr : 1 ≤ r) (z w : R) :
    nColorDivisibleDistinctTrivSeries r z w =
      ∏' k : ℕ,
        (((1 - PowerSeries.C (1 - w * z) * PowerSeries.X ^ (r * (k + 1))) *
            (((oneSubTermUnit (1 - z) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
          ((1 - PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1)) *
            (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) ^ (k + 1) := by
  exact (hasProd_nColorDivisibleDistinctTrivSeries hr z w).tprod_eq.symm

/-- **Split two-product identity for $\widetilde{\mathcal{O}}_r(z, w, q)$** over Hausdorff `R` for
`1 ≤ r`. -/
theorem nColorDivisibleDistinctTrivSeries_eq_tprod_mul_tprod {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {r : ℕ} (hr : 1 ≤ r) (z w : R) :
    nColorDivisibleDistinctTrivSeries r z w =
      (∏' k : ℕ,
          ((1 - PowerSeries.C (1 - w * z) * PowerSeries.X ^ (r * (k + 1))) *
            (((oneSubTermUnit (1 - z) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^
            (k + 1)) *
        ∏' k : ℕ,
          ((1 - PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1)) *
            (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) := by
  rw [nColorDivisibleDistinctTrivSeries_eq_tprod hr z w]
  have hsplit : ∀ k : ℕ,
      (((1 - PowerSeries.C (1 - w * z) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit (1 - z) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
        ((1 - PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1)) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) ^ (k + 1) =
      ((1 - PowerSeries.C (1 - w * z) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit (1 - z) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) *
        ((1 - PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1)) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) :=
    fun k ↦ mul_pow _ _ (k + 1)
  simp_rw [hsplit]
  exact tprod_mul_tprod_of_pow_sub_one_dvd (dvd_divisibleDistinct_factor1 hr z w)
    (dvd_divisibleDistinct_factor2 z)

/-- **Finite-cutoff Euler product for $\widetilde{\mathcal{D}}_r(z, w, q)$** for `1 ≤ r` and
`m ≤ N`. -/
theorem coeff_nColorRepeatedDistinctTrivSeries_eq_coeff_prod {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (z w : R) {m N : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (nColorRepeatedDistinctTrivSeries r z w) =
      PowerSeries.coeff m (∏ k ∈ Finset.range N,
        ((1 - PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1) -
            PowerSeries.C ((1 - w) * z) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1)) := by
  let G : R⟦X⟧ := (1 - PowerSeries.C (1 - z) * PowerSeries.X -
      PowerSeries.C ((1 - w) * z) * PowerSeries.X ^ r) *
    (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hG_coeff : ∀ i : ℕ, PowerSeries.coeff i G =
      if i = 0 then 1 else if r ≤ i then w * z else z := fun i ↦ by
    have hmul : G = (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) -
        PowerSeries.C (1 - z) *
          (PowerSeries.X ^ 1 * (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) -
        PowerSeries.C ((1 - w) * z) *
          (PowerSeries.X ^ r * (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
      dsimp only [G]; ring
    rw [hmul, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    simp only [coeff_val_inv_oneSubTermUnit, one_dvd, ite_true, one_pow]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [Nat.not_le_of_gt hr]
    · rw [ite_eq_right hi0, ite_eq_left (by omega : 1 ≤ i)]
      by_cases hri : r ≤ i <;> simp [hri]; ring
  have hcc : PowerSeries.constantCoeff G = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG_coeff 0, ite_eq_left rfl]
  rw [coeff_nColorRepeatedDistinctTrivSeries_eq_sum_univ]
  have hpart : ∀ Λ : ColoredPartition id m,
      z ^ numDistinctParts Λ * w ^ numRepeatedParts r Λ =
        ∏ p ∈ Λ.parts.toFinset, PowerSeries.coeff (Λ.parts.count p) G := fun Λ ↦ by
    rw [numDistinctParts_def, ← Finset.prod_const, numRepeatedParts_def, ← Finset.prod_const,
      Finset.prod_filter (p := fun p ↦ r ≤ Λ.parts.count p) (f := fun _ ↦ w),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hne : Λ.parts.count p ≠ 0 := (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)).ne'
    rw [hG_coeff, ite_eq_right hne]
    by_cases hrp : r ≤ Λ.parts.count p <;> simp [hrp, mul_comm]
  simp_rw [hpart]
  rw [sum_coloredPartition_colorIndep_eq_coeff_prod id G hcc hm]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; simp only [id_eq]; congr 1
  simp only [G, map_mul, map_sub, map_one, map_pow, PowerSeries.expand_C, PowerSeries.expand_X,
    ← pow_mul, mul_comm (k + 1) r, expand_one_val_inv_oneSubTermUnit]

private lemma dvd_repeatedDistinct_num_sub_one {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (z w : R) (k : ℕ) :
    PowerSeries.X ^ (k + 1) ∣
      (1 - PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1) -
        PowerSeries.C ((1 - w) * z) * PowerSeries.X ^ (r * (k + 1))) - 1 := by
  have heq : (1 - PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1) -
        PowerSeries.C ((1 - w) * z) * PowerSeries.X ^ (r * (k + 1))) - 1 =
      -(PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1) +
        PowerSeries.C ((1 - w) * z) * PowerSeries.X ^ (r * (k + 1))) := by ring
  rw [heq, dvd_neg]
  exact dvd_add (dvd_mul_of_dvd_right dvd_rfl _)
    (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (Nat.le_mul_of_pos_left (k + 1) hr)) _)

/-- **Infinite Euler product for $\widetilde{\mathcal{D}}_r(z, w, q)$ (`HasProd` form)** for
`1 ≤ r`. -/
theorem hasProd_nColorRepeatedDistinctTrivSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    {r : ℕ} (hr : 1 ≤ r) (z w : R) :
    HasProd
      (fun k : ℕ ↦
        ((1 - PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1) -
            PowerSeries.C ((1 - w) * z) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1))
      (nColorRepeatedDistinctTrivSeries r z w) := by
  exact hasProd_of_pow_sub_one_dvd
    (fun k ↦ X_pow_dvd_sub_one_pow
      (X_pow_dvd_sub_one_mul (dvd_repeatedDistinct_num_sub_one hr z w k)
        (X_pow_dvd_val_inv_oneSubTermUnit_sub_one (1 : R) (Nat.succ_pos k))) (k + 1))
    (fun _ ↦ coeff_nColorRepeatedDistinctTrivSeries_eq_coeff_prod hr z w le_rfl)

/-- **Infinite Euler product for $\widetilde{\mathcal{D}}_r(z, w, q)$ (`tprod` form)** over
Hausdorff `R` for `1 ≤ r`. -/
theorem nColorRepeatedDistinctTrivSeries_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {r : ℕ} (hr : 1 ≤ r) (z w : R) :
    nColorRepeatedDistinctTrivSeries r z w =
      ∏' k : ℕ,
        ((1 - PowerSeries.C (1 - z) * PowerSeries.X ^ (k + 1) -
            PowerSeries.C ((1 - w) * z) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) := by
  exact (hasProd_nColorRepeatedDistinctTrivSeries hr z w).tprod_eq.symm

/-- **Finite-cutoff Euler product for $\mathcal{T}_r(z, w, q)$** for `1 ≤ r` and `m ≤ N`. -/
theorem coeff_nColorMidMultTrivSeries_eq_coeff_prod {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (z w : R) {m N : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (nColorMidMultTrivSeries r z w) =
      PowerSeries.coeff m (∏ k ∈ Finset.range N,
        ((1 - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1)) -
            PowerSeries.C (w * (1 - z)) *
              (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1)))) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1)) := by
  let G : R⟦X⟧ := (1 - PowerSeries.C (1 - w) * PowerSeries.X ^ r -
      PowerSeries.C (w * (1 - z)) * (PowerSeries.X ^ (r + 1) - PowerSeries.X ^ (2 * r))) *
    (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hG_coeff : ∀ i : ℕ, PowerSeries.coeff i G =
      (if r < i ∧ i < 2 * r then z else 1) * (if r ≤ i then w else 1) := fun i ↦ by
    have hmul : G = (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) -
        PowerSeries.C (1 - w) *
          (PowerSeries.X ^ r * (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) -
        PowerSeries.C (w * (1 - z)) *
          (PowerSeries.X ^ (r + 1) * (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) +
        PowerSeries.C (w * (1 - z)) *
          (PowerSeries.X ^ (2 * r) * (((oneSubTermUnit (1 : R) le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
      dsimp only [G]; ring
    rw [hmul, map_add, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow_mul']
    simp only [coeff_val_inv_oneSubTermUnit, one_dvd, ite_true, one_pow]
    by_cases hri : r ≤ i
    · rw [ite_eq_left hri, ite_eq_left hri]
      by_cases hri1 : r + 1 ≤ i
      · rw [ite_eq_left hri1]
        by_cases h2r : 2 * r ≤ i
        · rw [ite_eq_left h2r, ite_eq_right (by omega : ¬ (r < i ∧ i < 2 * r))]; ring
        · rw [ite_eq_right h2r, ite_eq_left (by omega : r < i ∧ i < 2 * r)]; ring
      · rw [ite_eq_right hri1, ite_eq_right (by omega : ¬ (2 * r ≤ i)),
          ite_eq_right (by omega : ¬ (r < i ∧ i < 2 * r))]; ring
    · rw [ite_eq_right hri, ite_eq_right hri, ite_eq_right (by omega : ¬ (r + 1 ≤ i)),
        ite_eq_right (by omega : ¬ (2 * r ≤ i)),
        ite_eq_right (by omega : ¬ (r < i ∧ i < 2 * r))]; ring
  have hcc : PowerSeries.constantCoeff G = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG_coeff 0]; simp [Nat.not_le_of_gt hr]
  rw [coeff_nColorMidMultTrivSeries_eq_sum_univ]
  have hpart : ∀ Λ : ColoredPartition id m,
      z ^ numMidMultiplicityParts r Λ * w ^ numRepeatedParts r Λ =
        ∏ p ∈ Λ.parts.toFinset, PowerSeries.coeff (Λ.parts.count p) G := fun Λ ↦ by
    rw [numMidMultiplicityParts_def, ← Finset.prod_const,
      Finset.prod_filter (p := fun p ↦ r < Λ.parts.count p ∧ Λ.parts.count p < 2 * r)
        (f := fun _ ↦ z),
      numRepeatedParts_def, ← Finset.prod_const,
      Finset.prod_filter (p := fun p ↦ r ≤ Λ.parts.count p) (f := fun _ ↦ w),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ (hG_coeff (Λ.parts.count p)).symm
  simp_rw [hpart]
  rw [sum_coloredPartition_colorIndep_eq_coeff_prod id G hcc hm]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; simp only [id_eq]; congr 1
  simp only [G, map_mul, map_sub, map_one, map_pow, PowerSeries.expand_C, PowerSeries.expand_X,
    ← pow_mul, mul_comm (k + 1) r, mul_comm (k + 1) (r + 1), mul_comm (k + 1) (2 * r),
    expand_one_val_inv_oneSubTermUnit]

private lemma dvd_midMult_num_sub_one {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (z w : R) (k : ℕ) :
    PowerSeries.X ^ (k + 1) ∣
      (1 - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1)) -
        PowerSeries.C (w * (1 - z)) *
          (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1)))) - 1 := by
  have heq : (1 - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1)) -
        PowerSeries.C (w * (1 - z)) *
          (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1)))) - 1 =
      -(PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1)) +
        PowerSeries.C (w * (1 - z)) * PowerSeries.X ^ ((r + 1) * (k + 1)) -
        PowerSeries.C (w * (1 - z)) * PowerSeries.X ^ (2 * r * (k + 1))) := by ring
  rw [heq, dvd_neg]
  exact dvd_sub
    (dvd_add
      (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (Nat.le_mul_of_pos_left (k + 1) hr)) _)
      (dvd_mul_of_dvd_right
        (pow_dvd_pow PowerSeries.X (Nat.le_mul_of_pos_left (k + 1) (Nat.succ_pos r))) _))
    (dvd_mul_of_dvd_right
      (pow_dvd_pow PowerSeries.X (Nat.le_mul_of_pos_left (k + 1) (by omega))) _)

/-- **Infinite Euler product for $\mathcal{T}_r(z, w, q)$ (`HasProd` form)** for `1 ≤ r`. -/
theorem hasProd_nColorMidMultTrivSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    {r : ℕ} (hr : 1 ≤ r) (z w : R) :
    HasProd
      (fun k : ℕ ↦
        ((1 - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1)) -
            PowerSeries.C (w * (1 - z)) *
              (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1)))) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1))
      (nColorMidMultTrivSeries r z w) := by
  exact hasProd_of_pow_sub_one_dvd
    (fun k ↦ X_pow_dvd_sub_one_pow
      (X_pow_dvd_sub_one_mul (dvd_midMult_num_sub_one hr z w k)
        (X_pow_dvd_val_inv_oneSubTermUnit_sub_one (1 : R) (Nat.succ_pos k))) (k + 1))
    (fun _ ↦ coeff_nColorMidMultTrivSeries_eq_coeff_prod hr z w le_rfl)

/-- **Infinite Euler product for $\mathcal{T}_r(z, w, q)$ (`tprod` form)** over Hausdorff `R` for
`1 ≤ r`. -/
theorem nColorMidMultTrivSeries_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {r : ℕ} (hr : 1 ≤ r) (z w : R) :
    nColorMidMultTrivSeries r z w =
      ∏' k : ℕ,
        ((1 - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1)) -
            PowerSeries.C (w * (1 - z)) *
              (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1)))) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) := by
  exact (hasProd_nColorMidMultTrivSeries hr z w).tprod_eq.symm

/-! ### Specialization at $z = 1$ -/

/-- Specializing $z = 1$ in $\widetilde{\mathcal{O}}_r(z, w, q)$ yields
$\sum_{m=0}^\infty (\sum_{j=0}^m |\mathcal{O}_{j,r}(m)| w^j) q^m$. -/
theorem nColorDivisibleDistinctTrivSeries_one_left {R : Type*} [CommRing R] (r : ℕ) (w : R) :
    nColorDivisibleDistinctTrivSeries r 1 w =
      PowerSeries.mk fun m ↦
        ∑ j ∈ Finset.range (m + 1), ((nColorDivisibleSet j r m).card : R) * w ^ j := by
  ext m; rw [coeff_nColorDivisibleDistinctTrivSeries, PowerSeries.coeff_mk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_pow, mul_one, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_card_nColorDivisibleByDistinct_eq]

/-- Specializing $z = 1$ in $\widetilde{\mathcal{D}}_r(z, w, q)$ yields
$\sum_{m=0}^\infty (\sum_{j=0}^m |\mathcal{D}_{j,r}(m)| w^j) q^m$. -/
theorem nColorRepeatedDistinctTrivSeries_one_left {R : Type*} [CommRing R] (r : ℕ) (w : R) :
    nColorRepeatedDistinctTrivSeries r 1 w =
      PowerSeries.mk fun m ↦
        ∑ j ∈ Finset.range (m + 1), ((nColorRepeatedSet j r m).card : R) * w ^ j := by
  ext m; rw [coeff_nColorRepeatedDistinctTrivSeries, PowerSeries.coeff_mk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_pow, mul_one, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_card_nColorRepeatedByDistinct_eq]

/-- Specializing $z = 1$ in $\mathcal{T}_r(z, w, q)$ yields
$\sum_{m=0}^\infty (\sum_{j=0}^m |\mathcal{D}_{j,r}(m)| w^j) q^m$. -/
theorem nColorMidMultTrivSeries_one_left {R : Type*} [CommRing R] (r : ℕ) (w : R) :
    nColorMidMultTrivSeries r 1 w =
      PowerSeries.mk fun m ↦
        ∑ j ∈ Finset.range (m + 1), ((nColorRepeatedSet j r m).card : R) * w ^ j := by
  ext m; rw [coeff_nColorMidMultTrivSeries, PowerSeries.coeff_mk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_pow, mul_one, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_card_nColorMidMultiplicityByCount_eq]

/-- At $z = 1$, $\widetilde{\mathcal{O}}_r(1, w, q) = \mathcal{O}_r(1, w, q)$. -/
theorem nColorDivisibleDistinctTrivSeries_one_left_eq_divisible {R : Type*} [CommRing R]
    (r : ℕ) (w : R) :
    nColorDivisibleDistinctTrivSeries r 1 w = nColorDivisibleTrivSeries r 1 w := by
  rw [nColorDivisibleDistinctTrivSeries_one_left, nColorDivisibleTrivSeries_one_left]

/-- **Bivariate specialization identity
$\widetilde{\mathcal{D}}_r(1, w, q) = \widetilde{\mathcal{O}}_r(1, w, q)$** for `1 ≤ r`. -/
theorem nColorRepeatedDistinctTrivSeries_one_left_eq {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (w : R) :
    nColorRepeatedDistinctTrivSeries r 1 w = nColorDivisibleDistinctTrivSeries r 1 w := by
  ext m
  rw [coeff_nColorRepeatedDistinctTrivSeries_eq_coeff_prod hr 1 w le_rfl,
    coeff_nColorDivisibleDistinctTrivSeries_eq_coeff_prod hr 1 w le_rfl]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; simp [oneSubTermUnit_zero]

/-- **Bivariate specialization identity
$\mathcal{T}_r(1, w, q) = \widetilde{\mathcal{O}}_r(1, w, q)$** for `1 ≤ r`. -/
theorem nColorMidMultTrivSeries_one_left_eq {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (w : R) :
    nColorMidMultTrivSeries r 1 w = nColorDivisibleDistinctTrivSeries r 1 w := by
  ext m
  rw [coeff_nColorMidMultTrivSeries_eq_coeff_prod hr 1 w le_rfl,
    coeff_nColorDivisibleDistinctTrivSeries_eq_coeff_prod hr 1 w le_rfl]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; simp [oneSubTermUnit_zero]

/-- At $z = 1$, $\widetilde{\mathcal{O}}_r(1, w, q)$ equals the bivariate Euler product
$\prod_{m=1}^\infty \left(\frac{1 - (1 - w) q^{rm}}{1 - q^m}\right)^m$ for `1 ≤ r`. -/
theorem nColorDivisibleDistinctTrivSeries_one_left_eq_tprod {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    nColorDivisibleDistinctTrivSeries r 1 w =
      ∏' k : ℕ,
        ((1 - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) := by
  rw [nColorDivisibleDistinctTrivSeries_one_left_eq_divisible,
    nColorDivisibleTrivSeries_one_left_eq_tprod hr w]

/-- At $z = 1$, $\widetilde{\mathcal{D}}_r(1, w, q)$ equals the bivariate Euler product
$\prod_{m=1}^\infty \left(\frac{1 - (1 - w) q^{rm}}{1 - q^m}\right)^m$ for `1 ≤ r`. -/
theorem nColorRepeatedDistinctTrivSeries_one_left_eq_tprod {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    nColorRepeatedDistinctTrivSeries r 1 w =
      ∏' k : ℕ,
        ((1 - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) := by
  rw [nColorRepeatedDistinctTrivSeries_one_left_eq hr w,
    nColorDivisibleDistinctTrivSeries_one_left_eq_tprod hr w]

/-- At $z = 1$, $\mathcal{T}_r(1, w, q)$ equals the bivariate Euler product
$\prod_{m=1}^\infty \left(\frac{1 - (1 - w) q^{rm}}{1 - q^m}\right)^m$ for `1 ≤ r`. -/
theorem nColorMidMultTrivSeries_one_left_eq_tprod {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    nColorMidMultTrivSeries r 1 w =
      ∏' k : ℕ,
        ((1 - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) := by
  rw [nColorMidMultTrivSeries_one_left_eq hr w,
    nColorDivisibleDistinctTrivSeries_one_left_eq_tprod hr w]

/-! ### Logarithmic differentiation at $z = 1$ -/

private lemma evalDerivAt_one_double_sum {R : Type*} [CommRing R] (m : ℕ)
    (f : ℕ → ℕ → ℕ) (w : R) :
    evalDerivAt (1 : R)
        (∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          (f j k : Polynomial R) * Polynomial.X ^ k * Polynomial.C w ^ j) =
      ∑ j ∈ Finset.range (m + 1),
        ((∑ k ∈ Finset.range (m + 1), k * f j k : ℕ) : R) * w ^ j := by
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : (f j k : Polynomial R) * Polynomial.X ^ k * Polynomial.C w ^ j =
      Polynomial.C ((f j k : R) * w ^ j) * Polynomial.X ^ k := by
    rw [mul_right_comm, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul]
  rw [hterm, evalDerivAt_leibniz, evalDerivAt_C, zero_mul, zero_add, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, evalDerivAt_X_pow, one_pow, mul_one, Nat.cast_mul]; ring

/-- Evaluating $\left.\frac{\partial}{\partial z}\right|_{z=1}$ on
$\widetilde{\mathcal{O}}_r(z, w, q)$ yields the bivariate distinct-part sum over
`nColorDivisibleSet j r m`. -/
theorem evalDerivSeriesAt_one_nColorDivisibleDistinctTrivSeries {R : Type*} [CommRing R]
    (r : ℕ) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorDivisibleDistinctTrivSeries r Polynomial.X (Polynomial.C w)) =
      PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1),
        ((∑ Λ ∈ nColorDivisibleSet j r m, numDistinctParts Λ : ℕ) : R) * w ^ j := by
  ext m
  rw [coeff_evalDerivSeriesAt, coeff_nColorDivisibleDistinctTrivSeries, PowerSeries.coeff_mk,
    evalDerivAt_one_double_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [sum_mul_card_nColorDivisibleByDistinct_eq]

/-- Evaluating $\left.\frac{\partial}{\partial z}\right|_{z=1}$ on
$\widetilde{\mathcal{D}}_r(z, w, q)$ yields the bivariate distinct-part sum over
`nColorRepeatedSet j r m`. -/
theorem evalDerivSeriesAt_one_nColorRepeatedDistinctTrivSeries {R : Type*} [CommRing R]
    (r : ℕ) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorRepeatedDistinctTrivSeries r Polynomial.X (Polynomial.C w)) =
      PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1),
        ((∑ Λ ∈ nColorRepeatedSet j r m, numDistinctParts Λ : ℕ) : R) * w ^ j := by
  ext m
  rw [coeff_evalDerivSeriesAt, coeff_nColorRepeatedDistinctTrivSeries, PowerSeries.coeff_mk,
    evalDerivAt_one_double_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [sum_mul_card_nColorRepeatedByDistinct_eq]

/-- Evaluating $\left.\frac{\partial}{\partial z}\right|_{z=1}$ on
$\widetilde{\mathcal{D}}_r(z, w, q) - \widetilde{\mathcal{O}}_r(z, w, q)$ produces the bivariate
generating series of $\sum_{\lambda \in \mathcal{D}_{j,r}(m)} \bar{\ell}(\lambda) -
\sum_{\lambda \in \mathcal{O}_{j,r}(m)} \bar{\ell}(\lambda)$. -/
theorem evalDerivSeriesAt_one_repeated_sub_divisible {R : Type*} [CommRing R] (r : ℕ) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorRepeatedDistinctTrivSeries r Polynomial.X (Polynomial.C w) -
          nColorDivisibleDistinctTrivSeries r Polynomial.X (Polynomial.C w)) =
      PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1),
        (((∑ Λ ∈ nColorRepeatedSet j r m, (numDistinctParts Λ : ℤ)) -
          ∑ Λ ∈ nColorDivisibleSet j r m, (numDistinctParts Λ : ℤ) : ℤ) : R) * w ^ j := by
  rw [map_sub, evalDerivSeriesAt_one_nColorRepeatedDistinctTrivSeries,
    evalDerivSeriesAt_one_nColorDivisibleDistinctTrivSeries]
  ext m; simp only [map_sub, PowerSeries.coeff_mk, ← Finset.sum_sub_distrib, ← sub_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl

/-- Real calculus `deriv` bridge at $z = 1$ for each degree-`m` coefficient of
$\widetilde{\mathcal{D}}_r(z, w, q) - \widetilde{\mathcal{O}}_r(z, w, q)$. -/
theorem deriv_real_coeff_repeated_sub_divisible_at_one (r : ℕ) (w : ℝ) (m : ℕ) :
    deriv (fun z : ℝ ↦ PowerSeries.coeff m
        (nColorRepeatedDistinctTrivSeries r z w - nColorDivisibleDistinctTrivSeries r z w)) 1 =
      ∑ j ∈ Finset.range (m + 1),
        (((∑ Λ ∈ nColorRepeatedSet j r m, (numDistinctParts Λ : ℤ)) -
          ∑ Λ ∈ nColorDivisibleSet j r m, (numDistinctParts Λ : ℤ) : ℤ) : ℝ) * w ^ j := by
  have hfun : (fun z : ℝ ↦ PowerSeries.coeff m
        (nColorRepeatedDistinctTrivSeries r z w - nColorDivisibleDistinctTrivSeries r z w)) =
      fun z : ℝ ↦ PowerSeries.coeff m (PowerSeries.map (Polynomial.evalRingHom z)
        (nColorRepeatedDistinctTrivSeries r Polynomial.X (Polynomial.C w) -
          nColorDivisibleDistinctTrivSeries r Polynomial.X (Polynomial.C w))) := by ext z; simp
  rw [hfun, deriv_coeff_map_evalRingHom_real, evalDerivSeriesAt_one_repeated_sub_divisible,
    PowerSeries.coeff_mk]

/-- Evaluating $\left.\frac{\partial}{\partial z}\right|_{z=1}$ on $\mathcal{T}_r(z, w, q)$
produces $\sum_{m=0}^\infty (\sum_{j=0}^m T_{j,r}(m) w^j) q^m$. -/
theorem evalDerivSeriesAt_one_nColorMidMultTrivSeries {R : Type*} [CommRing R] (r : ℕ) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorMidMultTrivSeries r Polynomial.X (Polynomial.C w)) =
      PowerSeries.mk fun m ↦
        ∑ j ∈ Finset.range (m + 1), (nColorMidMultiplicityTotal j r m : R) * w ^ j := by
  ext m
  rw [coeff_evalDerivSeriesAt, coeff_nColorMidMultTrivSeries, PowerSeries.coeff_mk,
    evalDerivAt_one_double_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [sum_mul_card_nColorMidMultiplicityByCount_eq]

/-- Real calculus `deriv` bridge at $z = 1$ for each degree-`m` coefficient of
$\mathcal{T}_r(z, w, q)$. -/
theorem deriv_real_coeff_midMult_at_one (r : ℕ) (w : ℝ) (m : ℕ) :
    deriv (fun z : ℝ ↦ PowerSeries.coeff m (nColorMidMultTrivSeries r z w)) 1 =
      ∑ j ∈ Finset.range (m + 1), (nColorMidMultiplicityTotal j r m : ℝ) * w ^ j := by
  have hfun : (fun z : ℝ ↦ PowerSeries.coeff m (nColorMidMultTrivSeries r z w)) =
      fun z : ℝ ↦ PowerSeries.coeff m (PowerSeries.map (Polynomial.evalRingHom z)
        (nColorMidMultTrivSeries r Polynomial.X (Polynomial.C w))) := by ext z; simp
  rw [hfun, deriv_coeff_map_evalRingHom_real, evalDerivSeriesAt_one_nColorMidMultTrivSeries,
    PowerSeries.coeff_mk]

private lemma evalDerivSeriesAt_logDeriv_oneSubTermUnit {R : Type*} [CommRing R] (a : R)
    (p : Polynomial R) {m : ℕ} (hm : 1 ≤ m) :
    evalDerivSeriesAt a ((oneSubTermUnit p hm : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) *
        (((Units.map (PowerSeries.map (Polynomial.evalRingHom a) :
          (Polynomial R)⟦X⟧ →* R⟦X⟧) (oneSubTermUnit p hm))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      -(PowerSeries.C (evalDerivAt a p) * PowerSeries.X ^ m *
        (((oneSubTermUnit (p.eval a) hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  rw [val_oneSubTermUnit, evalDerivSeriesAt_one_sub_C_mul_X_pow, map_oneSubTermUnit, neg_mul]
  rfl

/-- **Logarithmic derivative of $\widetilde{\mathcal{O}}_r(z, w, q)$ at $z = 1$
(`formalSeriesSum` form)** for `1 ≤ r`. -/
theorem evalDerivSeriesAt_one_divisibleDistinct_eq_formalSeriesSum {R : Type*} [CommRing R]
    {r : ℕ} (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorDivisibleDistinctTrivSeries r Polynomial.X (Polynomial.C w)) =
      nColorDivisibleDistinctTrivSeries r 1 w *
        formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : R⟦X⟧) *
            (PowerSeries.C w * PowerSeries.X ^ (r * (k + 1)) *
                (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) -
              PowerSeries.X ^ (r * (k + 1)) + PowerSeries.X ^ (k + 1))) := by
  let U : ℕ → (Polynomial R)⟦X⟧ˣ := fun k ↦
    ((oneSubTermUnit (1 - Polynomial.C w * Polynomial.X) (Nat.mul_pos hr (by omega : 0 < k + 1)) *
        (oneSubTermUnit (1 - Polynomial.X) (Nat.mul_pos hr (by omega : 0 < k + 1)))⁻¹) *
      (oneSubTermUnit (1 - Polynomial.X) (by omega : 1 ≤ k + 1) *
        (oneSubTermUnit (1 : Polynomial R) (by omega : 1 ≤ k + 1))⁻¹)) ^ (k + 1)
  have hU : ∀ k, PowerSeries.X ^ (k + 1) ∣ (U k : (Polynomial R)⟦X⟧) - 1 := fun k ↦ by
    have hval : (U k : (Polynomial R)⟦X⟧) =
        ((1 - PowerSeries.C (1 - Polynomial.C w * Polynomial.X) *
            PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit (1 - Polynomial.X) (Nat.mul_pos hr (by omega : 0 < k + 1)))⁻¹ :
            (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) ^ (k + 1) *
        ((1 - PowerSeries.C (1 - Polynomial.X) * PowerSeries.X ^ (k + 1)) *
          (((oneSubTermUnit (1 : Polynomial R) (by omega : 1 ≤ k + 1))⁻¹ :
            (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) ^ (k + 1) := by
      simp only [U, Units.val_pow_eq_pow_val, Units.val_mul, val_oneSubTermUnit]
      exact mul_pow _ _ (k + 1)
    rw [hval]
    exact X_pow_dvd_sub_one_mul (dvd_divisibleDistinct_factor1 hr Polynomial.X (Polynomial.C w) k)
      (dvd_divisibleDistinct_factor2 Polynomial.X k)
  have hF : ∀ m N, m ≤ N →
      PowerSeries.coeff m (nColorDivisibleDistinctTrivSeries r Polynomial.X (Polynomial.C w)) =
        PowerSeries.coeff m (∏ k ∈ Finset.range N, (U k : (Polynomial R)⟦X⟧)) :=
    fun m N hm ↦ coeff_nColorDivisibleDistinctTrivSeries_eq_coeff_prod hr _ _ hm
  rw [evalDerivSeriesAt_eq_mul_formalSeriesSum (1 : R) hU hF]
  have hmap : PowerSeries.map (Polynomial.evalRingHom (1 : R))
      (nColorDivisibleDistinctTrivSeries r Polynomial.X (Polynomial.C w)) =
    nColorDivisibleDistinctTrivSeries r 1 w := by simp
  rw [hmap]; congr 2; funext k
  simp only [U]
  rw [evalDerivSeriesAt_logDeriv_pow]; congr 1
  rw [evalDerivSeriesAt_logDeriv_mul, evalDerivSeriesAt_logDeriv_mul,
    evalDerivSeriesAt_logDeriv_mul, evalDerivSeriesAt_logDeriv_inv,
    evalDerivSeriesAt_logDeriv_inv, evalDerivSeriesAt_logDeriv_oneSubTermUnit,
    evalDerivSeriesAt_logDeriv_oneSubTermUnit, evalDerivSeriesAt_logDeriv_oneSubTermUnit,
    evalDerivSeriesAt_logDeriv_oneSubTermUnit]
  have hd1 : evalDerivAt (1 : R) (1 - Polynomial.C w * Polynomial.X) = -w := by
    simp [evalDerivAt_apply]
  have hd2 : evalDerivAt (1 : R) (1 - (Polynomial.X : Polynomial R)) = -1 := by
    simp [evalDerivAt_apply]
  have he1 : (1 - Polynomial.C w * Polynomial.X).eval (1 : R) = 1 - w := by simp
  have he2 : (1 - (Polynomial.X : Polynomial R)).eval (1 : R) = 0 := by simp
  rw [hd1, hd2, evalDerivAt_one]
  simp only [he1, he2, oneSubTermUnit_zero, inv_one, Units.val_one, mul_one, map_neg, map_one,
    map_zero, zero_mul, neg_zero]
  ring

private lemma dvd_divisibleDistinct_logTerm {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (w : R) (k : ℕ) :
    PowerSeries.X ^ (k + 1) ∣
      ((k + 1 : ℕ) : R⟦X⟧) *
        (PowerSeries.C w * PowerSeries.X ^ (r * (k + 1)) *
            (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) -
          PowerSeries.X ^ (r * (k + 1)) + PowerSeries.X ^ (k + 1)) := by
  have hrm : PowerSeries.X ^ (k + 1) ∣ (PowerSeries.X : R⟦X⟧) ^ (r * (k + 1)) :=
    pow_dvd_pow PowerSeries.X (Nat.le_mul_of_pos_left (k + 1) hr)
  exact dvd_mul_of_dvd_right
    (dvd_add (dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrm _) _) hrm) dvd_rfl) _

/-- **Logarithmic derivative of $\widetilde{\mathcal{O}}_r(z, w, q)$ at $z = 1$ (`tsum` form)**
over Hausdorff `R` for `1 ≤ r`. -/
theorem evalDerivSeriesAt_one_divisibleDistinct_eq_tsum {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorDivisibleDistinctTrivSeries r Polynomial.X (Polynomial.C w)) =
      nColorDivisibleDistinctTrivSeries r 1 w *
        ∑' k : ℕ, ((k + 1 : ℕ) : R⟦X⟧) *
          (PowerSeries.C w * PowerSeries.X ^ (r * (k + 1)) *
              (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) -
            PowerSeries.X ^ (r * (k + 1)) + PowerSeries.X ^ (k + 1)) := by
  rw [evalDerivSeriesAt_one_divisibleDistinct_eq_formalSeriesSum hr w,
    formalSeriesSum_eq_tsum (dvd_divisibleDistinct_logTerm hr w)]

/-- **Logarithmic derivative of $\widetilde{\mathcal{D}}_r(z, w, q)$ at $z = 1$
(`formalSeriesSum` form)** for `1 ≤ r`. -/
theorem evalDerivSeriesAt_one_repeatedDistinct_eq_formalSeriesSum {R : Type*} [CommRing R]
    {r : ℕ} (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorRepeatedDistinctTrivSeries r Polynomial.X (Polynomial.C w)) =
      nColorRepeatedDistinctTrivSeries r 1 w *
        formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : R⟦X⟧) *
            ((PowerSeries.X ^ (k + 1) -
                PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1))) *
              (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) := by
  let num : ℕ → (Polynomial R)⟦X⟧ := fun k ↦
    1 - PowerSeries.C (1 - Polynomial.X) * PowerSeries.X ^ (k + 1) -
      PowerSeries.C ((1 - Polynomial.C w) * Polynomial.X) * PowerSeries.X ^ (r * (k + 1))
  have hcc : ∀ k, PowerSeries.constantCoeff (num k) = 1 :=
    fun k ↦ by simp [num, (Nat.mul_pos hr k.succ_pos).ne']
  let N_unit : ℕ → (Polynomial R)⟦X⟧ˣ := fun k ↦ unitOfConstantCoeffOne (num k) (hcc k)
  let U : ℕ → (Polynomial R)⟦X⟧ˣ :=
    fun k ↦ (N_unit k * (oneSubTermUnit (1 : Polynomial R) (Nat.succ_pos k))⁻¹) ^ (k + 1)
  have hU : ∀ k, PowerSeries.X ^ (k + 1) ∣ (U k : (Polynomial R)⟦X⟧) - 1 := fun k ↦ by
    simp only [U, N_unit, Units.val_pow_eq_pow_val, Units.val_mul, val_unitOfConstantCoeffOne]
    exact X_pow_dvd_sub_one_pow
      (X_pow_dvd_sub_one_mul (dvd_repeatedDistinct_num_sub_one hr Polynomial.X (Polynomial.C w) k)
        (X_pow_dvd_val_inv_oneSubTermUnit_sub_one (1 : Polynomial R) (Nat.succ_pos k))) (k + 1)
  have hF : ∀ m N, m ≤ N →
      PowerSeries.coeff m (nColorRepeatedDistinctTrivSeries r Polynomial.X (Polynomial.C w)) =
        PowerSeries.coeff m (∏ k ∈ Finset.range N, (U k : (Polynomial R)⟦X⟧)) := fun m N hm ↦ by
    simp only [U, N_unit, Units.val_pow_eq_pow_val, Units.val_mul, val_unitOfConstantCoeffOne]
    exact coeff_nColorRepeatedDistinctTrivSeries_eq_coeff_prod hr _ _ hm
  rw [evalDerivSeriesAt_eq_mul_formalSeriesSum (1 : R) hU hF]
  have hmap : PowerSeries.map (Polynomial.evalRingHom (1 : R))
      (nColorRepeatedDistinctTrivSeries r Polynomial.X (Polynomial.C w)) =
    nColorRepeatedDistinctTrivSeries r 1 w := by simp
  rw [hmap]; congr 2; funext k
  simp only [U]
  rw [evalDerivSeriesAt_logDeriv_pow]; congr 1
  rw [evalDerivSeriesAt_logDeriv_mul, evalDerivSeriesAt_logDeriv_inv,
    evalDerivSeriesAt_logDeriv_oneSubTermUnit]
  simp only [evalDerivAt_one, map_zero, zero_mul, neg_zero, add_zero]
  have hN_map : Units.map (PowerSeries.map (Polynomial.evalRingHom (1 : R)) :
        (Polynomial R)⟦X⟧ →* R⟦X⟧) (N_unit k) =
      oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos) :=
    map_unitOfConstantCoeffOne_eq (Polynomial.evalRingHom (1 : R)) (num k) (hcc k)
      (by simp [num])
  have hN_deriv : evalDerivSeriesAt (1 : R) (N_unit k : (Polynomial R)⟦X⟧) =
      PowerSeries.X ^ (k + 1) - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1)) := by
    simp only [N_unit, val_unitOfConstantCoeffOne, num]
    have h1 : evalDerivSeriesAt (1 : R) (1 : (Polynomial R)⟦X⟧) = 0 := by
      rw [← map_one (PowerSeries.C (R := Polynomial R)), evalDerivSeriesAt_C, evalDerivAt_one,
        map_zero]
    have hd1 : evalDerivAt (1 : R) (1 - (Polynomial.X : Polynomial R)) = -1 := by
      simp [evalDerivAt_apply]
    have hd2 : evalDerivAt (1 : R) ((1 - Polynomial.C w) * Polynomial.X) = 1 - w := by
      simp [evalDerivAt_apply]
    rw [map_sub, map_sub, h1, evalDerivSeriesAt_C_mul_X_pow, evalDerivSeriesAt_C_mul_X_pow,
      hd1, hd2, map_neg, map_one]; ring
  rw [hN_map, hN_deriv]

private lemma dvd_repeatedDistinct_logTerm {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (w : R) (k : ℕ) :
    PowerSeries.X ^ (k + 1) ∣
      ((k + 1 : ℕ) : R⟦X⟧) *
        ((PowerSeries.X ^ (k + 1) -
            PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_sub dvd_rfl ?_) _) _
  exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (Nat.le_mul_of_pos_left (k + 1) hr)) _

/-- **Logarithmic derivative of $\widetilde{\mathcal{D}}_r(z, w, q)$ at $z = 1$ (`tsum` form)**
over Hausdorff `R` for `1 ≤ r`. -/
theorem evalDerivSeriesAt_one_repeatedDistinct_eq_tsum {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorRepeatedDistinctTrivSeries r Polynomial.X (Polynomial.C w)) =
      nColorRepeatedDistinctTrivSeries r 1 w *
        ∑' k : ℕ, ((k + 1 : ℕ) : R⟦X⟧) *
          ((PowerSeries.X ^ (k + 1) -
              PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1))) *
            (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  rw [evalDerivSeriesAt_one_repeatedDistinct_eq_formalSeriesSum hr w,
    formalSeriesSum_eq_tsum (dvd_repeatedDistinct_logTerm hr w)]

private lemma dvd_beckSecond_kernel_term {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (w : R) (k : ℕ) :
    PowerSeries.X ^ (k + 1) ∣
      ((k + 1 : ℕ) : R⟦X⟧) *
        (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
        (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  have h1 : k + 1 ≤ (r + 1) * (k + 1) := Nat.le_mul_of_pos_left (k + 1) (Nat.succ_pos r)
  have h2 : k + 1 ≤ 2 * r * (k + 1) := Nat.le_mul_of_pos_left (k + 1) (by omega)
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_sub (pow_dvd_pow PowerSeries.X h1) (pow_dvd_pow PowerSeries.X h2)) _)
    _

/-- **Subtracting the logarithmic derivatives of $\widetilde{\mathcal{D}}_r$ and
$\widetilde{\mathcal{O}}_r$ at $z = 1$** for `1 ≤ r`. -/
theorem evalDerivSeriesAt_one_repeated_sub_divisible_eq_formalSeriesSum {R : Type*} [CommRing R]
    {r : ℕ} (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorRepeatedDistinctTrivSeries r Polynomial.X (Polynomial.C w) -
          nColorDivisibleDistinctTrivSeries r Polynomial.X (Polynomial.C w)) =
      PowerSeries.C (1 - w) * nColorDivisibleDistinctTrivSeries r 1 w *
        formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : R⟦X⟧) *
            (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
            (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  let S : ℕ → R⟦X⟧ := fun k ↦ ((k + 1 : ℕ) : R⟦X⟧) *
    (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
    (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hrhs : PowerSeries.C (1 - w) * nColorDivisibleDistinctTrivSeries r 1 w *
        formalSeriesSum S =
      nColorDivisibleDistinctTrivSeries r 1 w * (PowerSeries.C (1 - w) * formalSeriesSum S) := by
    ring
  rw [map_sub, evalDerivSeriesAt_one_repeatedDistinct_eq_formalSeriesSum hr w,
    evalDerivSeriesAt_one_divisibleDistinct_eq_formalSeriesSum hr w,
    nColorRepeatedDistinctTrivSeries_one_left_eq hr w, ← mul_sub, ← formalSeriesSum_sub, hrhs,
    mul_formalSeriesSum_eq_formalSeriesSum_mul (PowerSeries.C (1 - w))
      (dvd_beckSecond_kernel_term hr w)]
  congr 1; congr 1; funext k
  let inv_k : R⟦X⟧ :=
    (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hmul_inv : (1 - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1))) * inv_k = 1 :=
    mul_val_inv_oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos)
  have h1w : PowerSeries.C (1 - w) + PowerSeries.C w = (1 : R⟦X⟧) := by
    rw [← map_add, sub_add_cancel, map_one]
  have hexp1 : (r + 1) * (k + 1) = (k + 1) + r * (k + 1) := by ring
  have hexp2 : 2 * r * (k + 1) = r * (k + 1) + r * (k + 1) := by ring
  change ((k + 1 : ℕ) : R⟦X⟧) *
        ((PowerSeries.X ^ (k + 1) - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1))) *
          inv_k) -
      ((k + 1 : ℕ) : R⟦X⟧) *
        (PowerSeries.C w * PowerSeries.X ^ (r * (k + 1)) * inv_k -
          PowerSeries.X ^ (r * (k + 1)) + PowerSeries.X ^ (k + 1)) =
    PowerSeries.C (1 - w) *
      (((k + 1 : ℕ) : R⟦X⟧) *
        (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) * inv_k)
  rw [hexp1, hexp2, pow_add, pow_add]
  linear_combination
    ((k + 1 : ℕ) : R⟦X⟧) * (PowerSeries.X ^ (k + 1) - PowerSeries.X ^ (r * (k + 1))) *
      hmul_inv -
    ((k + 1 : ℕ) : R⟦X⟧) * PowerSeries.X ^ (r * (k + 1)) * inv_k * h1w

/-- **Bivariate generating-series identity for the distinct-part difference
(`formalSeriesSum` form)** over any commutative ring `R` for `1 ≤ r`. -/
theorem distinctDiff_series_eq_mul_formalSeriesSum {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (w : R) :
    (PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1),
        (((∑ Λ ∈ nColorRepeatedSet j r m, (numDistinctParts Λ : ℤ)) -
          ∑ Λ ∈ nColorDivisibleSet j r m, (numDistinctParts Λ : ℤ) : ℤ) : R) * w ^ j) =
      PowerSeries.C (1 - w) * nColorDivisibleDistinctTrivSeries r 1 w *
        formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : R⟦X⟧) *
            (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
            (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  rw [← evalDerivSeriesAt_one_repeated_sub_divisible r w,
    evalDerivSeriesAt_one_repeated_sub_divisible_eq_formalSeriesSum hr w]

/-- **Bivariate generating-series identity for the distinct-part difference (`tsum` form)** over
Hausdorff `R` for `1 ≤ r`. -/
theorem distinctDiff_tsum_eq_mul_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {r : ℕ} (hr : 1 ≤ r) (w : R) :
    (∑' m : ℕ, PowerSeries.monomial m (∑' j : ℕ,
        (((∑ Λ ∈ nColorRepeatedSet j r m, (numDistinctParts Λ : ℤ)) -
          ∑ Λ ∈ nColorDivisibleSet j r m, (numDistinctParts Λ : ℤ) : ℤ) : R) * w ^ j)) =
      PowerSeries.C (1 - w) * nColorDivisibleDistinctTrivSeries r 1 w *
        ∑' k : ℕ, ((k + 1 : ℕ) : R⟦X⟧) *
          (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
          (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [← bivSeries_eq_tsum _ (fun m j hj ↦ by
      rw [nColorRepeatedSet_eq_empty_of_lt hj, nColorDivisibleSet_eq_empty_of_lt hj]; simp) w,
    distinctDiff_series_eq_mul_formalSeriesSum hr w,
    formalSeriesSum_eq_tsum (dvd_beckSecond_kernel_term hr w)]

/-- **Logarithmic derivative of $\mathcal{T}_r(z, w, q)$ at $z = 1$ (`formalSeriesSum` form)** for
`1 ≤ r`. -/
theorem evalDerivSeriesAt_one_midMult_eq_formalSeriesSum {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorMidMultTrivSeries r Polynomial.X (Polynomial.C w)) =
      nColorMidMultTrivSeries r 1 w *
        formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : R⟦X⟧) * PowerSeries.C w *
            (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
            (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  let num : ℕ → (Polynomial R)⟦X⟧ := fun k ↦
    1 - PowerSeries.C (1 - Polynomial.C w) * PowerSeries.X ^ (r * (k + 1)) -
      PowerSeries.C (Polynomial.C w * (1 - Polynomial.X)) *
        (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1)))
  have hcc : ∀ k, PowerSeries.constantCoeff (num k) = 1 := fun k ↦ by
    have hpos2 : 2 * r * (k + 1) ≠ 0 := (Nat.mul_pos (by omega : 0 < 2 * r) k.succ_pos).ne'
    simp [num, (Nat.mul_pos hr k.succ_pos).ne', (Nat.mul_pos (Nat.succ_pos r) k.succ_pos).ne',
      hpos2]
  let N_unit : ℕ → (Polynomial R)⟦X⟧ˣ := fun k ↦ unitOfConstantCoeffOne (num k) (hcc k)
  let U : ℕ → (Polynomial R)⟦X⟧ˣ :=
    fun k ↦ (N_unit k * (oneSubTermUnit (1 : Polynomial R) (Nat.succ_pos k))⁻¹) ^ (k + 1)
  have hU : ∀ k, PowerSeries.X ^ (k + 1) ∣ (U k : (Polynomial R)⟦X⟧) - 1 := fun k ↦ by
    simp only [U, N_unit, Units.val_pow_eq_pow_val, Units.val_mul, val_unitOfConstantCoeffOne]
    exact X_pow_dvd_sub_one_pow
      (X_pow_dvd_sub_one_mul (dvd_midMult_num_sub_one hr Polynomial.X (Polynomial.C w) k)
        (X_pow_dvd_val_inv_oneSubTermUnit_sub_one (1 : Polynomial R) (Nat.succ_pos k))) (k + 1)
  have hF : ∀ m N, m ≤ N →
      PowerSeries.coeff m (nColorMidMultTrivSeries r Polynomial.X (Polynomial.C w)) =
        PowerSeries.coeff m (∏ k ∈ Finset.range N, (U k : (Polynomial R)⟦X⟧)) := fun m N hm ↦ by
    simp only [U, N_unit, Units.val_pow_eq_pow_val, Units.val_mul, val_unitOfConstantCoeffOne]
    exact coeff_nColorMidMultTrivSeries_eq_coeff_prod hr _ _ hm
  rw [evalDerivSeriesAt_eq_mul_formalSeriesSum (1 : R) hU hF]
  have hmap : PowerSeries.map (Polynomial.evalRingHom (1 : R))
      (nColorMidMultTrivSeries r Polynomial.X (Polynomial.C w)) =
    nColorMidMultTrivSeries r 1 w := by simp
  rw [hmap]; congr 2; funext k
  simp only [U]
  rw [evalDerivSeriesAt_logDeriv_pow, evalDerivSeriesAt_logDeriv_mul,
    evalDerivSeriesAt_logDeriv_inv, evalDerivSeriesAt_logDeriv_oneSubTermUnit, evalDerivAt_one,
    map_zero, zero_mul, zero_mul, neg_zero, neg_zero, add_zero]
  have hN_map : Units.map (PowerSeries.map (Polynomial.evalRingHom (1 : R)) :
        (Polynomial R)⟦X⟧ →* R⟦X⟧) (N_unit k) =
      oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos) :=
    map_unitOfConstantCoeffOne_eq (Polynomial.evalRingHom (1 : R)) (num k) (hcc k)
      (by simp [num])
  have hN_deriv : evalDerivSeriesAt (1 : R) (N_unit k : (Polynomial R)⟦X⟧) =
      PowerSeries.C w *
        (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) := by
    simp only [N_unit, val_unitOfConstantCoeffOne]
    have hnum_eq : num k = 1 -
        PowerSeries.C (1 - Polynomial.C w) * PowerSeries.X ^ (r * (k + 1)) -
        PowerSeries.C (Polynomial.C w * (1 - Polynomial.X)) *
          PowerSeries.X ^ ((r + 1) * (k + 1)) +
        PowerSeries.C (Polynomial.C w * (1 - Polynomial.X)) *
          PowerSeries.X ^ (2 * r * (k + 1)) := by dsimp only [num]; ring
    have h1 : evalDerivSeriesAt (1 : R) (1 : (Polynomial R)⟦X⟧) = 0 := by
      rw [← map_one (PowerSeries.C (R := Polynomial R)), evalDerivSeriesAt_C, evalDerivAt_one,
        map_zero]
    have hd1 : evalDerivAt (1 : R) (1 - Polynomial.C w) = 0 := by
      rw [← Polynomial.C_1, ← Polynomial.C_sub, evalDerivAt_C]
    have hd2 : evalDerivAt (1 : R) (Polynomial.C w * (1 - Polynomial.X)) = -w := by
      simp [evalDerivAt_apply]
    rw [hnum_eq, map_add, map_sub, map_sub, h1, evalDerivSeriesAt_C_mul_X_pow,
      evalDerivSeriesAt_C_mul_X_pow, evalDerivSeriesAt_C_mul_X_pow, hd1, hd2, map_zero, zero_mul,
      map_neg]; ring
  rw [hN_map, hN_deriv]; ring

private lemma dvd_midMult_logTerm {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (w : R) (k : ℕ) :
    PowerSeries.X ^ (k + 1) ∣
      ((k + 1 : ℕ) : R⟦X⟧) * PowerSeries.C w *
        (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
        (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  have h := dvd_mul_of_dvd_right (dvd_beckSecond_kernel_term hr w k) (PowerSeries.C w)
  have heq : PowerSeries.C w * (((k + 1 : ℕ) : R⟦X⟧) *
        (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
        (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) =
      ((k + 1 : ℕ) : R⟦X⟧) * PowerSeries.C w *
        (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
        (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by ring
  rwa [heq] at h

/-- **Logarithmic derivative of $\mathcal{T}_r(z, w, q)$ at $z = 1$ (`tsum` form)** over Hausdorff
`R` for `1 ≤ r`. -/
theorem evalDerivSeriesAt_one_midMult_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    evalDerivSeriesAt (1 : R)
        (nColorMidMultTrivSeries r Polynomial.X (Polynomial.C w)) =
      nColorMidMultTrivSeries r 1 w *
        ∑' k : ℕ, ((k + 1 : ℕ) : R⟦X⟧) * PowerSeries.C w *
          (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
          (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [evalDerivSeriesAt_one_midMult_eq_formalSeriesSum hr w,
    formalSeriesSum_eq_tsum (dvd_midMult_logTerm hr w)]

/-- **Index-shift identity for $T_{j+1,r}(m) - T_{j,r}(m)$**: since $T_{0,r}(m) = 0$ and
$T_{m+1,r}(m) = 0$, multiplying $\sum_{j=0}^m (T_{j+1,r}(m) - T_{j,r}(m)) w^j$ by $w$ equals
$(1 - w) \sum_{j=0}^m T_{j,r}(m) w^j$. -/
theorem mul_sum_midMultiplicityDiff_eq_one_sub_mul_sum {R : Type*} [CommRing R] (r m : ℕ)
    (w : R) :
    w * (∑ j ∈ Finset.range (m + 1),
        (((nColorMidMultiplicityTotal (j + 1) r m : ℤ) -
          (nColorMidMultiplicityTotal j r m : ℤ) : ℤ) : R) * w ^ j) =
      (1 - w) * ∑ j ∈ Finset.range (m + 1), (nColorMidMultiplicityTotal j r m : R) * w ^ j := by
  let g : ℕ → R := fun j ↦ (nColorMidMultiplicityTotal j r m : R) * w ^ j
  have hg0 : g 0 = 0 := by simp [g]
  have hgm1 : g (m + 1) = 0 := by
    simp [g, nColorMidMultiplicityTotal_eq_zero_of_lt (Nat.lt_succ_self m)]
  have hshift : (∑ j ∈ Finset.range (m + 1), g (j + 1)) = ∑ j ∈ Finset.range (m + 1), g j := by
    rw [Finset.sum_range_succ (fun j ↦ g (j + 1)) m, Finset.sum_range_succ' g m, hgm1, hg0]
  have hlhs : w * (∑ j ∈ Finset.range (m + 1),
        (((nColorMidMultiplicityTotal (j + 1) r m : ℤ) -
          (nColorMidMultiplicityTotal j r m : ℤ) : ℤ) : R) * w ^ j) =
      (∑ j ∈ Finset.range (m + 1), g (j + 1)) - w * ∑ j ∈ Finset.range (m + 1), g j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [g]; push_cast; rw [pow_succ]; ring
  rw [hlhs, hshift]; ring

/-- **Bivariate generating-series identity for $T_{j+1,r}(m) - T_{j,r}(m)$
(`formalSeriesSum` form)** over every commutative ring `R` and all `w : R` for `1 ≤ r`. -/
theorem midMultiplicityDiff_series_eq_mul_formalSeriesSum {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (w : R) :
    (PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1),
        (((nColorMidMultiplicityTotal (j + 1) r m : ℤ) -
          (nColorMidMultiplicityTotal j r m : ℤ) : ℤ) : R) * w ^ j) =
      PowerSeries.C (1 - w) * nColorMidMultTrivSeries r 1 w *
        formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : R⟦X⟧) *
            (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
            (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  let W : Polynomial R := Polynomial.X
  have hpoly_mul : PowerSeries.C W *
      (PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1),
        (((nColorMidMultiplicityTotal (j + 1) r m : ℤ) -
          (nColorMidMultiplicityTotal j r m : ℤ) : ℤ) : Polynomial R) * W ^ j) =
    PowerSeries.C W * (PowerSeries.C (1 - W) * nColorMidMultTrivSeries r 1 W *
      formalSeriesSum (fun k ↦ ((k + 1 : ℕ) : (Polynomial R)⟦X⟧) *
        (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
        (((oneSubTermUnit (1 - W) (Nat.mul_pos hr k.succ_pos))⁻¹ :
          (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧))) := by
    have hcoeff_lhs : PowerSeries.C W *
        (PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1),
          (((nColorMidMultiplicityTotal (j + 1) r m : ℤ) -
            (nColorMidMultiplicityTotal j r m : ℤ) : ℤ) : Polynomial R) * W ^ j) =
      PowerSeries.C (1 - W) * evalDerivSeriesAt (1 : Polynomial R)
        (nColorMidMultTrivSeries r Polynomial.X (Polynomial.C W)) := by
      rw [evalDerivSeriesAt_one_nColorMidMultTrivSeries]; ext m
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, mul_sum_midMultiplicityDiff_eq_one_sub_mul_sum]
    rw [hcoeff_lhs, evalDerivSeriesAt_one_midMult_eq_formalSeriesSum hr W]
    have hfac : formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : (Polynomial R)⟦X⟧) * PowerSeries.C W *
            (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
            (((oneSubTermUnit (1 - W) (Nat.mul_pos hr k.succ_pos))⁻¹ :
              (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) =
        PowerSeries.C W * formalSeriesSum (fun k ↦
          ((k + 1 : ℕ) : (Polynomial R)⟦X⟧) *
            (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
            (((oneSubTermUnit (1 - W) (Nat.mul_pos hr k.succ_pos))⁻¹ :
              (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) := by
      rw [mul_formalSeriesSum_eq_formalSeriesSum_mul (PowerSeries.C W)
        (dvd_beckSecond_kernel_term hr W)]
      congr 1; funext k; ring
    rw [hfac]; ring
  have hpoly : (PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1),
        (((nColorMidMultiplicityTotal (j + 1) r m : ℤ) -
          (nColorMidMultiplicityTotal j r m : ℤ) : ℤ) : Polynomial R) * W ^ j) =
      PowerSeries.C (1 - W) * nColorMidMultTrivSeries r 1 W *
        formalSeriesSum (fun k ↦ ((k + 1 : ℕ) : (Polynomial R)⟦X⟧) *
          (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
          (((oneSubTermUnit (1 - W) (Nat.mul_pos hr k.succ_pos))⁻¹ :
            (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) := by
    ext m d
    simpa only [W, PowerSeries.coeff_C_mul, Polynomial.coeff_X_mul] using
      congrArg (fun F : (Polynomial R)⟦X⟧ ↦ (PowerSeries.coeff m F).coeff (d + 1)) hpoly_mul
  have heval := congrArg (PowerSeries.map (Polynomial.evalRingHom w)) hpoly
  have hlhs : PowerSeries.map (Polynomial.evalRingHom w)
      (PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1),
        (((nColorMidMultiplicityTotal (j + 1) r m : ℤ) -
          (nColorMidMultiplicityTotal j r m : ℤ) : ℤ) : Polynomial R) * W ^ j) =
    PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1),
      (((nColorMidMultiplicityTotal (j + 1) r m : ℤ) -
        (nColorMidMultiplicityTotal j r m : ℤ) : ℤ) : R) * w ^ j := by ext m; simp [W]
  rw [hlhs] at heval
  simpa only [W, map_mul, PowerSeries.map_C, map_sub, map_one, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, map_nColorMidMultTrivSeries, map_formalSeriesSum, map_natCast,
    PowerSeries.map_X, map_pow, map_val_inv_oneSubTermUnit] using heval

/-- **Bivariate generating-series identity for $T_{j+1,r}(m) - T_{j,r}(m)$ (`tsum` form)** over
Hausdorff `R` for `1 ≤ r`. -/
theorem midMultiplicityDiff_tsum_eq_mul_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    (∑' m : ℕ, PowerSeries.monomial m (∑' j : ℕ,
        (((nColorMidMultiplicityTotal (j + 1) r m : ℤ) -
          (nColorMidMultiplicityTotal j r m : ℤ) : ℤ) : R) * w ^ j)) =
      PowerSeries.C (1 - w) * nColorMidMultTrivSeries r 1 w *
        ∑' k : ℕ, ((k + 1 : ℕ) : R⟦X⟧) *
          (PowerSeries.X ^ ((r + 1) * (k + 1)) - PowerSeries.X ^ (2 * r * (k + 1))) *
          (((oneSubTermUnit (1 - w) (Nat.mul_pos hr k.succ_pos))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [← bivSeries_eq_tsum _ (fun m j hj ↦ by
      rw [nColorMidMultiplicityTotal_eq_zero_of_lt (by omega : m < j + 1),
        nColorMidMultiplicityTotal_eq_zero_of_lt hj]; simp) w,
    midMultiplicityDiff_series_eq_mul_formalSeriesSum hr w,
    formalSeriesSum_eq_tsum (dvd_beckSecond_kernel_term hr w)]

/-! ### Standalone Analytic Proof of the Second $n$-Color Beck Identity -/

/-- **Bivariate generating-series equality between $T_{j+1,r}(m) - T_{j,r}(m)$ and the
distinct-part difference** over every commutative ring `R` for `1 ≤ r` and `w : R`. -/
theorem midMultiplicityDiff_series_eq_distinctDiff_series {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (w : R) :
    (PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1),
        (((nColorMidMultiplicityTotal (j + 1) r m : ℤ) -
          (nColorMidMultiplicityTotal j r m : ℤ) : ℤ) : R) * w ^ j) =
      PowerSeries.mk fun m ↦ ∑ j ∈ Finset.range (m + 1),
        (((∑ Λ ∈ nColorRepeatedSet j r m, (numDistinctParts Λ : ℤ)) -
          ∑ Λ ∈ nColorDivisibleSet j r m, (numDistinctParts Λ : ℤ) : ℤ) : R) * w ^ j := by
  rw [midMultiplicityDiff_series_eq_mul_formalSeriesSum hr w,
    distinctDiff_series_eq_mul_formalSeriesSum hr w, nColorMidMultTrivSeries_one_left_eq hr w]

/-- **Analytic (generating-function) proof of the second $n$-color Beck-type identity**: for all
`2 ≤ r` and `m, j ≥ 0`,
$$T_{j+1,r}(m) - T_{j,r}(m) =
  \sum_{\lambda \in \mathcal{D}_{j,r}(m)} \bar{\ell}(\lambda) -
  \sum_{\lambda \in \mathcal{O}_{j,r}(m)} \bar{\ell}(\lambda).$$ -/
theorem second_beck_identity_analytic {r : ℕ} (hr : 2 ≤ r) (m j : ℕ) :
    (nColorMidMultiplicityTotal (j + 1) r m : ℤ) - (nColorMidMultiplicityTotal j r m : ℤ) =
      (∑ Λ ∈ nColorRepeatedSet j r m, (numDistinctParts Λ : ℤ)) -
        ∑ Λ ∈ nColorDivisibleSet j r m, (numDistinctParts Λ : ℤ) := by
  by_cases hj : j ≤ m
  · have hser := midMultiplicityDiff_series_eq_distinctDiff_series (by omega : 1 ≤ r)
      (Polynomial.X : Polynomial ℤ)
    have hm := congrArg (fun F : (Polynomial ℤ)⟦X⟧ ↦ (PowerSeries.coeff m F).coeff j) hser
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hm
    simp_rw [← Polynomial.C_eq_intCast] at hm
    rwa [coeff_single_sum_poly m j _ hj, coeff_single_sum_poly m j _ hj] at hm
  · rw [nColorMidMultiplicityTotal_eq_zero_of_lt (by omega : m < j + 1),
      nColorMidMultiplicityTotal_eq_zero_of_lt (by omega : m < j),
      nColorRepeatedSet_eq_empty_of_lt (by omega : m < j),
      nColorDivisibleSet_eq_empty_of_lt (by omega : m < j)]
    simp

end Papers.arxiv_2607_27753
