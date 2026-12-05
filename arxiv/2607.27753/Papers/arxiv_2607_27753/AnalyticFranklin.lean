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

public import Papers.arxiv_2607_27753.GeneratingSeries

/-!
# Trivariate Generating Series $\mathcal{O}_r, \mathcal{D}_r$ and Analytic Franklin Proof

Trivariate and bivariate generating series $\mathcal{O}_r(z, w, q)$ and $\mathcal{D}_r(z, w, q)$
and the generating-function proof of the $n$-color Franklin identity
$|\mathcal{O}_{j,r}(m)| = |\mathcal{D}_{j,r}(m)|$ under standard Lean axioms, formalizing
Section 2 (Analytic Proof) of Cristina Ballantine and Roberto Tauraso, *Franklin's identity for
$n$-color partitions and companion Beck-type identities* (`arXiv:2607.27753v1`).

## Main declarations

- **Trivariate generating series** (`Papers.arxiv_2607_27753`):
  `nColorDivisibleTrivSeries`, `nColorRepeatedTrivSeries`,
  `nColorDivisibleTrivSeries_eq_tsum`, `nColorRepeatedTrivSeries_eq_tsum`,
  `coeff_coeff_coeff_nColorDivisibleTrivSeries`, `coeff_coeff_coeff_nColorRepeatedTrivSeries`.
- **Euler products and $z = 1$ specialization** (`Papers.arxiv_2607_27753`):
  `coeff_nColorDivisibleTrivSeries_eq_coeff_prod`, `hasProd_nColorDivisibleTrivSeries`,
  `nColorDivisibleTrivSeries_eq_tprod`, `coeff_nColorRepeatedTrivSeries_eq_coeff_prod`,
  `hasProd_nColorRepeatedTrivSeries`, `nColorRepeatedTrivSeries_eq_tprod`,
  `nColorDivisibleTrivSeries_one_left`, `nColorRepeatedTrivSeries_one_left`,
  `nColorDivisibleTrivSeries_one_left_eq_tprod`, `nColorRepeatedTrivSeries_one_left_eq_tprod`,
  `nColorDivisibleTrivSeries_one_left_eq`.
- **Analytic proof of Franklin's identity** (`Papers.arxiv_2607_27753`):
  `card_nColorDivisibleSet_eq_card_nColorRepeatedSet_analytic`.

## Source correspondence

Source file: `n_color_Ballantine_Tauraso.tex`
(`arXiv:2607.27753v1`):
- Section 2, Theorem 2.1 and Equation (2) (lines 110--114):
  `Papers.arxiv_2607_27753.card_nColorDivisibleSet_eq_card_nColorRepeatedSet_analytic`.
- Section 2, Analytic proof, trivariate definitions (lines 116--120):
  `Papers.arxiv_2607_27753.nColorDivisibleTrivSeries`,
  `Papers.arxiv_2607_27753.nColorRepeatedTrivSeries`,
  `Papers.arxiv_2607_27753.nColorDivisibleTrivSeries_eq_tsum`,
  `Papers.arxiv_2607_27753.nColorRepeatedTrivSeries_eq_tsum`.
- Section 2, Analytic proof, Euler product expansions (lines 122--135):
  `Papers.arxiv_2607_27753.coeff_nColorDivisibleTrivSeries_eq_coeff_prod`,
  `Papers.arxiv_2607_27753.hasProd_nColorDivisibleTrivSeries`,
  `Papers.arxiv_2607_27753.nColorDivisibleTrivSeries_eq_tprod`,
  `Papers.arxiv_2607_27753.coeff_nColorRepeatedTrivSeries_eq_coeff_prod`,
  `Papers.arxiv_2607_27753.hasProd_nColorRepeatedTrivSeries`,
  `Papers.arxiv_2607_27753.nColorRepeatedTrivSeries_eq_tprod`.
- Section 2, Analytic proof, specialization at $z = 1$ (lines 136--143):
  `Papers.arxiv_2607_27753.nColorDivisibleTrivSeries_one_left`,
  `Papers.arxiv_2607_27753.nColorRepeatedTrivSeries_one_left`,
  `Papers.arxiv_2607_27753.nColorDivisibleTrivSeries_one_left_eq_tprod`,
  `Papers.arxiv_2607_27753.nColorRepeatedTrivSeries_one_left_eq_tprod`,
  `Papers.arxiv_2607_27753.nColorDivisibleTrivSeries_one_left_eq`.
-/

public section

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology Topology

namespace Papers.arxiv_2607_27753

open Combinatorics ColoredPartition

/-- The trivariate generating series $\mathcal{O}_r(z, w, q) \in R\llbracket X \rrbracket$
(with formal indeterminate `X` representing $q$) of `nColorDivisibleByLength j r k m`:
$$\mathcal{O}_r(z, w, q) =
  \sum_{m=0}^\infty \left(\sum_{k=0}^m \sum_{j=0}^m
    |\mathcal{O}_{j,r}(k, m)|\, z^k w^j\right) q^m.$$ -/
noncomputable def nColorDivisibleTrivSeries {R : Type*} [CommRing R] (r : ℕ) (z w : R) :
    R⟦X⟧ :=
  PowerSeries.mk fun m ↦
    ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      ((nColorDivisibleByLength j r k m).card : R) * z ^ k * w ^ j
/-- Definitional unfolding of `nColorDivisibleTrivSeries`. -/
theorem nColorDivisibleTrivSeries_def {R : Type*} [CommRing R] (r : ℕ) (z w : R) :
    nColorDivisibleTrivSeries r z w =
      PowerSeries.mk fun m ↦
        ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          ((nColorDivisibleByLength j r k m).card : R) * z ^ k * w ^ j := by rfl
@[simp, grind =] theorem coeff_nColorDivisibleTrivSeries {R : Type*} [CommRing R] (r : ℕ)
    (z w : R) (m : ℕ) :
    PowerSeries.coeff m (nColorDivisibleTrivSeries r z w) =
      ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        ((nColorDivisibleByLength j r k m).card : R) * z ^ k * w ^ j :=
  PowerSeries.coeff_mk m _
@[simp] theorem map_nColorDivisibleTrivSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : ℕ) (z w : R) :
    PowerSeries.map φ (nColorDivisibleTrivSeries r z w) =
      nColorDivisibleTrivSeries r (φ z) (φ w) := by ext m; simp

/-- Partition-sum expression for the `m`-th coefficient of `nColorDivisibleTrivSeries r z w`. -/
theorem coeff_nColorDivisibleTrivSeries_eq_sum_univ {R : Type*} [CommRing R] (r : ℕ)
    (z w : R) (m : ℕ) :
    PowerSeries.coeff m (nColorDivisibleTrivSeries r z w) =
      ∑ Λ : ColoredPartition id m, z ^ Λ.parts.card * w ^ numDivisibleParts r Λ := by
  rw [coeff_nColorDivisibleTrivSeries]
  have hfilt : ∀ k j, nColorDivisibleByLength j r k m =
      (Finset.univ : Finset (ColoredPartition id m)).filter
        fun Λ ↦ numDivisibleParts r Λ = j ∧ Λ.parts.card = k := fun k j ↦ by ext Λ; simp
  simp_rw [hfilt]
  exact sum_range_double_weight m Finset.univ (fun Λ ↦ Λ.parts.card)
    (numDivisibleParts r) (fun Λ _ ↦ card_parts_le Λ)
    (fun Λ _ ↦ numDivisibleParts_le r Λ) z w

/-- Exact `[z^k w^j q^m]` monomial extraction from `nColorDivisibleTrivSeries` over
`Polynomial (Polynomial R)`. -/
theorem coeff_coeff_coeff_nColorDivisibleTrivSeries {R : Type*} [CommRing R]
    (r m k j : ℕ) :
    ((PowerSeries.coeff m
        (nColorDivisibleTrivSeries r (Polynomial.X : Polynomial (Polynomial R))
          (Polynomial.C Polynomial.X))).coeff k).coeff j =
      ((nColorDivisibleByLength j r k m).card : R) := by
  rw [coeff_nColorDivisibleTrivSeries]
  simpa only [Polynomial.C_eq_natCast] using coeff_coeff_double_sum_poly m k j
    (fun k' j' ↦ ((nColorDivisibleByLength j' r k' m).card : R)) fun hkj ↦ by
      rw [nColorDivisibleByLength_eq_empty_of_lt (by omega), Finset.card_empty, Nat.cast_zero]

/-- Triple `tsum` representation of $\mathcal{O}_r(z, w, q)$:
$$\mathcal{O}_r(z, w, q) =
  \sum_{m=0}^\infty \sum_{k=0}^\infty \sum_{j=0}^\infty
    |\mathcal{O}_{j,r}(k, m)|\, z^k w^j q^m$$
in `R⟦X⟧` over any Hausdorff topological commutative ring `R`. -/
theorem nColorDivisibleTrivSeries_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (r : ℕ) (z w : R) :
    nColorDivisibleTrivSeries r z w =
      ∑' m : ℕ, PowerSeries.monomial m
        (∑' k : ℕ, ∑' j : ℕ, ((nColorDivisibleByLength j r k m).card : R) * z ^ k * w ^ j) :=
  trivSeries_eq_tsum (fun j k m ↦ (nColorDivisibleByLength j r k m).card)
    (fun _ _ hk j ↦ by rw [nColorDivisibleByLength_eq_empty_of_lt_right hk, Finset.card_empty])
    (fun _ _ hj k ↦ by rw [nColorDivisibleByLength_eq_empty_of_lt_left hj, Finset.card_empty])
    z w

/-- The trivariate generating series $\mathcal{D}_r(z, w, q) \in R\llbracket X \rrbracket$
(with formal indeterminate `X` representing $q$) of `nColorRepeatedByLength j r k m`:
$$\mathcal{D}_r(z, w, q) =
  \sum_{m=0}^\infty \left(\sum_{k=0}^m \sum_{j=0}^m
    |\mathcal{D}_{j,r}(k, m)|\, z^k w^j\right) q^m.$$ -/
noncomputable def nColorRepeatedTrivSeries {R : Type*} [CommRing R] (r : ℕ) (z w : R) :
    R⟦X⟧ :=
  PowerSeries.mk fun m ↦
    ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      ((nColorRepeatedByLength j r k m).card : R) * z ^ k * w ^ j
/-- Definitional unfolding of `nColorRepeatedTrivSeries`. -/
theorem nColorRepeatedTrivSeries_def {R : Type*} [CommRing R] (r : ℕ) (z w : R) :
    nColorRepeatedTrivSeries r z w =
      PowerSeries.mk fun m ↦
        ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          ((nColorRepeatedByLength j r k m).card : R) * z ^ k * w ^ j := by rfl
@[simp, grind =] theorem coeff_nColorRepeatedTrivSeries {R : Type*} [CommRing R] (r : ℕ)
    (z w : R) (m : ℕ) :
    PowerSeries.coeff m (nColorRepeatedTrivSeries r z w) =
      ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        ((nColorRepeatedByLength j r k m).card : R) * z ^ k * w ^ j :=
  PowerSeries.coeff_mk m _
@[simp] theorem map_nColorRepeatedTrivSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : ℕ) (z w : R) :
    PowerSeries.map φ (nColorRepeatedTrivSeries r z w) =
      nColorRepeatedTrivSeries r (φ z) (φ w) := by ext m; simp

/-- Partition-sum expression for the `m`-th coefficient of `nColorRepeatedTrivSeries r z w`. -/
theorem coeff_nColorRepeatedTrivSeries_eq_sum_univ {R : Type*} [CommRing R] (r : ℕ)
    (z w : R) (m : ℕ) :
    PowerSeries.coeff m (nColorRepeatedTrivSeries r z w) =
      ∑ Λ : ColoredPartition id m, z ^ Λ.parts.card * w ^ numRepeatedParts r Λ := by
  rw [coeff_nColorRepeatedTrivSeries]
  have hfilt : ∀ k j, nColorRepeatedByLength j r k m =
      (Finset.univ : Finset (ColoredPartition id m)).filter
        fun Λ ↦ numRepeatedParts r Λ = j ∧ Λ.parts.card = k := fun k j ↦ by ext Λ; simp
  simp_rw [hfilt]
  exact sum_range_double_weight m Finset.univ (fun Λ ↦ Λ.parts.card)
    (numRepeatedParts r) (fun Λ _ ↦ card_parts_le Λ)
    (fun Λ _ ↦ numRepeatedParts_le r Λ) z w

/-- Exact `[z^k w^j q^m]` monomial extraction from `nColorRepeatedTrivSeries` over
`Polynomial (Polynomial R)`. -/
theorem coeff_coeff_coeff_nColorRepeatedTrivSeries {R : Type*} [CommRing R]
    (r m k j : ℕ) :
    ((PowerSeries.coeff m
        (nColorRepeatedTrivSeries r (Polynomial.X : Polynomial (Polynomial R))
          (Polynomial.C Polynomial.X))).coeff k).coeff j =
      ((nColorRepeatedByLength j r k m).card : R) := by
  rw [coeff_nColorRepeatedTrivSeries]
  simpa only [Polynomial.C_eq_natCast] using coeff_coeff_double_sum_poly m k j
    (fun k' j' ↦ ((nColorRepeatedByLength j' r k' m).card : R)) fun hkj ↦ by
      rw [nColorRepeatedByLength_eq_empty_of_lt (by omega), Finset.card_empty, Nat.cast_zero]

/-- Triple `tsum` representation of $\mathcal{D}_r(z, w, q)$:
$$\mathcal{D}_r(z, w, q) =
  \sum_{m=0}^\infty \sum_{k=0}^\infty \sum_{j=0}^\infty
    |\mathcal{D}_{j,r}(k, m)|\, z^k w^j q^m$$
in `R⟦X⟧` over any Hausdorff topological commutative ring `R`. -/
theorem nColorRepeatedTrivSeries_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (r : ℕ) (z w : R) :
    nColorRepeatedTrivSeries r z w =
      ∑' m : ℕ, PowerSeries.monomial m
        (∑' k : ℕ, ∑' j : ℕ, ((nColorRepeatedByLength j r k m).card : R) * z ^ k * w ^ j) :=
  trivSeries_eq_tsum (fun j k m ↦ (nColorRepeatedByLength j r k m).card)
    (fun _ _ hk j ↦ by rw [nColorRepeatedByLength_eq_empty_of_lt_right hk, Finset.card_empty])
    (fun _ _ hj k ↦ by rw [nColorRepeatedByLength_eq_empty_of_lt_left hj, Finset.card_empty])
    z w

/-- **Finite-cutoff Euler product for $\mathcal{O}_r(z, w, q)$**: for `1 ≤ r` and `m ≤ N`, the
`m`-th coefficient of `nColorDivisibleTrivSeries r z w` equals the `m`-th coefficient of
$$\prod_{k=0}^{N-1}
  \left((1 - (1 - w) z X^{r(k+1)}) \cdot (1 - z X^{k+1})^{-1}\right)^{k+1}.$$ -/
theorem coeff_nColorDivisibleTrivSeries_eq_coeff_prod {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (z w : R) {m N : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (nColorDivisibleTrivSeries r z w) =
      PowerSeries.coeff m (∏ k ∈ Finset.range N,
        ((1 - PowerSeries.C ((1 - w) * z) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit z (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1)) := by
  let G_div : R⟦X⟧ :=
    (1 - PowerSeries.C ((1 - w) * z) * PowerSeries.X) *
      (((oneSubTermUnit z le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  let G_nondiv : R⟦X⟧ˣ := (oneSubTermUnit z le_rfl)⁻¹
  have hcoeff_div : ∀ i : ℕ, 1 ≤ i → PowerSeries.coeff i G_div = w * z ^ i := fun i hi ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hmul : G_div = (((oneSubTermUnit z le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) -
        PowerSeries.C ((1 - w) * z) * PowerSeries.X *
          (((oneSubTermUnit z le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by dsimp [G_div]; ring
    rw [hmul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_val_inv_oneSubTermUnit, coeff_val_inv_oneSubTermUnit]
    simp only [one_dvd, ite_true, Nat.div_one, pow_add, pow_one]; ring
  have hquot : G_div * ((G_nondiv⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      1 - PowerSeries.C ((1 - w) * z) * PowerSeries.X := by
    dsimp [G_div, G_nondiv]; rw [inv_inv, mul_assoc, Units.inv_mul, mul_one]
  rw [coeff_nColorDivisibleTrivSeries_eq_sum_univ]
  have hpart : ∀ Λ : ColoredPartition id m,
      z ^ Λ.parts.card * w ^ numDivisibleParts r Λ =
        ∏ p ∈ Λ.parts.toFinset,
          if IsBothDivisibleBy r p then
            PowerSeries.coeff (Λ.parts.count p) G_div
          else
            PowerSeries.coeff (Λ.parts.count p) (G_nondiv : R⟦X⟧) := fun Λ ↦ by
    rw [card_parts_eq_sum_toFinset_count Λ, ← Finset.prod_pow_eq_pow_sum,
      numDivisibleParts_def, ← Finset.prod_const,
      Finset.prod_filter (p := IsBothDivisibleBy r) (f := fun _ ↦ w),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpos : 1 ≤ Λ.parts.count p := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
    by_cases hrp : IsBothDivisibleBy r p
    · rw [ite_eq_left hrp, ite_eq_left hrp, hcoeff_div _ hpos, mul_comm]
    · rw [ite_eq_right hrp, ite_eq_right hrp, mul_one]; simp [G_nondiv]
  simp_rw [hpart]
  rw [sum_coloredPartition_divSplit_eq_coeff_prod hr G_div G_nondiv (by simp [G_div])
    (by simp [G_nondiv]) hm]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 1; rw [hquot]
  rw [map_sub, map_one, map_mul, PowerSeries.expand_C, PowerSeries.expand_X,
    expand_one_val_inv_oneSubTermUnit]

/-- **Infinite Euler product for $\mathcal{O}_r(z, w, q)$ (`HasProd` form)**:
$$\mathcal{O}_r(z, w, q) =
  \prod_{m=1}^\infty \left(\frac{1 - (1 - w) z q^{rm}}{1 - z q^m}\right)^m$$
in `PowerSeries.WithPiTopology` for `1 ≤ r`. -/
theorem hasProd_nColorDivisibleTrivSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    {r : ℕ} (hr : 1 ≤ r) (z w : R) :
    HasProd
      (fun k : ℕ ↦
        ((1 - PowerSeries.C ((1 - w) * z) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit z (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1))
      (nColorDivisibleTrivSeries r z w) :=
  hasProd_of_pow_sub_one_dvd
    (fun k ↦ X_pow_dvd_sub_one_pow
      (X_pow_dvd_sub_one_mul
        (X_pow_dvd_one_sub_C_mul_X_pow_sub_one ((1 - w) * z) (Nat.le_mul_of_pos_left (k + 1) hr))
        (X_pow_dvd_val_inv_oneSubTermUnit_sub_one z (Nat.succ_pos k))) (k + 1))
    (fun _ ↦ coeff_nColorDivisibleTrivSeries_eq_coeff_prod hr z w le_rfl)

/-- **Infinite Euler product for $\mathcal{O}_r(z, w, q)$ (`tprod` form)** over any Hausdorff
topological commutative ring `R` for `1 ≤ r`. -/
theorem nColorDivisibleTrivSeries_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {r : ℕ} (hr : 1 ≤ r) (z w : R) :
    nColorDivisibleTrivSeries r z w =
      ∏' k : ℕ,
        ((1 - PowerSeries.C ((1 - w) * z) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit z (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) :=
  (hasProd_nColorDivisibleTrivSeries hr z w).tprod_eq.symm

/-- **Finite-cutoff Euler product for $\mathcal{D}_r(z, w, q)$**: for `1 ≤ r` and `m ≤ N`, the
`m`-th coefficient of `nColorRepeatedTrivSeries r z w` equals the `m`-th coefficient of
$$\prod_{k=0}^{N-1}
  \left((1 - (1 - w) z^r X^{r(k+1)}) \cdot (1 - z X^{k+1})^{-1}\right)^{k+1}.$$ -/
theorem coeff_nColorRepeatedTrivSeries_eq_coeff_prod {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (z w : R) {m N : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (nColorRepeatedTrivSeries r z w) =
      PowerSeries.coeff m (∏ k ∈ Finset.range N,
        ((1 - PowerSeries.C ((1 - w) * z ^ r) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit z (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1)) := by
  let G : R⟦X⟧ :=
    (1 - PowerSeries.C ((1 - w) * z ^ r) * PowerSeries.X ^ r) *
      (((oneSubTermUnit z le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hG_coeff : ∀ i : ℕ, PowerSeries.coeff i G = if r ≤ i then w * z ^ i else z ^ i := by
    intro i
    have hmul : G = (((oneSubTermUnit z le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) -
        PowerSeries.C ((1 - w) * z ^ r) *
          (PowerSeries.X ^ r * (((oneSubTermUnit z le_rfl)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
      dsimp [G]; ring
    rw [hmul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      coeff_val_inv_oneSubTermUnit]
    simp only [one_dvd, ite_true, Nat.div_one]
    by_cases hri : r ≤ i
    · rw [ite_eq_left hri, ite_eq_left hri, coeff_val_inv_oneSubTermUnit,
        ite_eq_left (one_dvd _), Nat.div_one]
      have hpow : z ^ r * z ^ (i - r) = z ^ i := by rw [← pow_add, Nat.add_sub_of_le hri]
      linear_combination -(1 - w) * hpow
    · rw [ite_eq_right hri, ite_eq_right hri, mul_zero, sub_zero]
  have hcc : PowerSeries.constantCoeff G = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG_coeff 0]
    simp [Nat.not_le_of_gt hr]
  rw [coeff_nColorRepeatedTrivSeries_eq_sum_univ]
  have hpart : ∀ Λ : ColoredPartition id m,
      z ^ Λ.parts.card * w ^ numRepeatedParts r Λ =
        ∏ p ∈ Λ.parts.toFinset, PowerSeries.coeff (Λ.parts.count p) G := fun Λ ↦ by
    rw [card_parts_eq_sum_toFinset_count Λ, ← Finset.prod_pow_eq_pow_sum,
      numRepeatedParts_def, ← Finset.prod_const,
      Finset.prod_filter (p := fun p ↦ r ≤ Λ.parts.count p) (f := fun _ ↦ w),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [hG_coeff]
    by_cases hrp : r ≤ Λ.parts.count p
    · rw [ite_eq_left hrp, ite_eq_left hrp, mul_comm]
    · rw [ite_eq_right hrp, ite_eq_right hrp, mul_one]
  simp_rw [hpart]
  rw [sum_coloredPartition_colorIndep_eq_coeff_prod id G hcc hm]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; simp only [id_eq]; congr 1
  dsimp [G]
  rw [map_mul, map_sub, map_one, map_mul, PowerSeries.expand_C, map_pow, PowerSeries.expand_X,
    ← pow_mul, mul_comm (k + 1) r, expand_one_val_inv_oneSubTermUnit]

/-- **Infinite Euler product for $\mathcal{D}_r(z, w, q)$ (`HasProd` form)**:
$$\mathcal{D}_r(z, w, q) =
  \prod_{m=1}^\infty \left(\frac{1 - (1 - w) z^r q^{rm}}{1 - z q^m}\right)^m$$
in `PowerSeries.WithPiTopology` for `1 ≤ r`. -/
theorem hasProd_nColorRepeatedTrivSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    {r : ℕ} (hr : 1 ≤ r) (z w : R) :
    HasProd
      (fun k : ℕ ↦
        ((1 - PowerSeries.C ((1 - w) * z ^ r) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit z (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1))
      (nColorRepeatedTrivSeries r z w) :=
  hasProd_of_pow_sub_one_dvd
    (fun k ↦ X_pow_dvd_sub_one_pow
      (X_pow_dvd_sub_one_mul
        (X_pow_dvd_one_sub_C_mul_X_pow_sub_one ((1 - w) * z ^ r)
          (Nat.le_mul_of_pos_left (k + 1) hr))
        (X_pow_dvd_val_inv_oneSubTermUnit_sub_one z (Nat.succ_pos k))) (k + 1))
    (fun _ ↦ coeff_nColorRepeatedTrivSeries_eq_coeff_prod hr z w le_rfl)

/-- **Infinite Euler product for $\mathcal{D}_r(z, w, q)$ (`tprod` form)** over any Hausdorff
topological commutative ring `R` for `1 ≤ r`. -/
theorem nColorRepeatedTrivSeries_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {r : ℕ} (hr : 1 ≤ r) (z w : R) :
    nColorRepeatedTrivSeries r z w =
      ∏' k : ℕ,
        ((1 - PowerSeries.C ((1 - w) * z ^ r) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit z (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) :=
  (hasProd_nColorRepeatedTrivSeries hr z w).tprod_eq.symm

/-- Specializing $z = 1$ in $\mathcal{O}_r(z, w, q)$ yields the bivariate generating series
$\sum_{m=0}^\infty (\sum_{j=0}^m |\mathcal{O}_{j,r}(m)| w^j) q^m$. -/
theorem nColorDivisibleTrivSeries_one_left {R : Type*} [CommRing R] (r : ℕ) (w : R) :
    nColorDivisibleTrivSeries r 1 w =
      PowerSeries.mk fun m ↦
        ∑ j ∈ Finset.range (m + 1), ((nColorDivisibleSet j r m).card : R) * w ^ j := by
  ext m; rw [coeff_nColorDivisibleTrivSeries, PowerSeries.coeff_mk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_pow, mul_one, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_card_nColorDivisibleByLength_eq]

/-- Specializing $z = 1$ in $\mathcal{D}_r(z, w, q)$ yields the bivariate generating series
$\sum_{m=0}^\infty (\sum_{j=0}^m |\mathcal{D}_{j,r}(m)| w^j) q^m$. -/
theorem nColorRepeatedTrivSeries_one_left {R : Type*} [CommRing R] (r : ℕ) (w : R) :
    nColorRepeatedTrivSeries r 1 w =
      PowerSeries.mk fun m ↦
        ∑ j ∈ Finset.range (m + 1), ((nColorRepeatedSet j r m).card : R) * w ^ j := by
  ext m; rw [coeff_nColorRepeatedTrivSeries, PowerSeries.coeff_mk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_pow, mul_one, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_card_nColorRepeatedByLength_eq]

/-- At $z = 1$, $\mathcal{O}_r(1, w, q)$ equals the bivariate infinite product
$\prod_{m=1}^\infty \left(\frac{1 - (1 - w) q^{rm}}{1 - q^m}\right)^m$ for `1 ≤ r`. -/
theorem nColorDivisibleTrivSeries_one_left_eq_tprod {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    nColorDivisibleTrivSeries r 1 w =
      ∏' k : ℕ,
        ((1 - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) := by
  simpa only [mul_one] using nColorDivisibleTrivSeries_eq_tprod hr (1 : R) w

/-- At $z = 1$, $\mathcal{D}_r(1, w, q)$ equals the bivariate infinite product
$\prod_{m=1}^\infty \left(\frac{1 - (1 - w) q^{rm}}{1 - q^m}\right)^m$ for `1 ≤ r`. -/
theorem nColorRepeatedTrivSeries_one_left_eq_tprod {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {r : ℕ} (hr : 1 ≤ r) (w : R) :
    nColorRepeatedTrivSeries r 1 w =
      ∏' k : ℕ,
        ((1 - PowerSeries.C (1 - w) * PowerSeries.X ^ (r * (k + 1))) *
          (((oneSubTermUnit (1 : R) (Nat.succ_pos k))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ (k + 1) := by
  simpa only [one_pow, mul_one] using nColorRepeatedTrivSeries_eq_tprod hr (1 : R) w

/-- **Bivariate generating-series equality $\mathcal{O}_r(1, w, q) = \mathcal{D}_r(1, w, q)$**:
holds over every commutative ring `R` for all `1 ≤ r` and `w : R`. -/
theorem nColorDivisibleTrivSeries_one_left_eq {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (w : R) :
    nColorDivisibleTrivSeries r 1 w = nColorRepeatedTrivSeries r 1 w := by
  ext m
  rw [coeff_nColorDivisibleTrivSeries_eq_coeff_prod hr 1 w le_rfl,
    coeff_nColorRepeatedTrivSeries_eq_coeff_prod hr 1 w le_rfl]
  simp only [one_pow]

/-- **Analytic (generating-function) proof of the $n$-color Franklin identity**: for all `2 ≤ r`
and `m, j ≥ 0`,
$$|\mathcal{O}_{j,r}(m)| = |\mathcal{D}_{j,r}(m)|.$$ -/
theorem card_nColorDivisibleSet_eq_card_nColorRepeatedSet_analytic {r : ℕ} (hr : 2 ≤ r)
    (m j : ℕ) :
    (nColorDivisibleSet j r m).card = (nColorRepeatedSet j r m).card := by
  by_cases hj : j ≤ m
  · have hser := nColorDivisibleTrivSeries_one_left_eq (by omega : 1 ≤ r)
      (Polynomial.X : Polynomial ℚ)
    have hm := congrArg (fun F : (Polynomial ℚ)⟦X⟧ ↦ (PowerSeries.coeff m F).coeff j) hser
    rw [nColorDivisibleTrivSeries_one_left, nColorRepeatedTrivSeries_one_left,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hm
    simp_rw [← Polynomial.C_eq_natCast] at hm
    rw [coeff_single_sum_poly m j (fun j' ↦ ((nColorDivisibleSet j' r m).card : ℚ)) hj,
      coeff_single_sum_poly m j (fun j' ↦ ((nColorRepeatedSet j' r m).card : ℚ)) hj] at hm
    exact_mod_cast hm
  · rw [nColorDivisibleSet_eq_empty_of_lt (by omega),
      nColorRepeatedSet_eq_empty_of_lt (by omega)]

end Papers.arxiv_2607_27753
